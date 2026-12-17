# Kernel SpecAudit Ledger: `Paper09_MatrixFact.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper09_MatrixFact.lean` |
| Module | `DPTheory.Papers.Paper09_MatrixFact` |
| SHA-256 | `0bce6eae10bc2d31a45d8281c165bea42cdaa95c39e452d3b286acad3234baeb` |
| Line Count | 12,789 |
| Total Local Kernel Declarations | 1,080 |
| User-Visible Declarations | 242 (235 public, 7 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 3 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 47 / 47 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 7 |
| Negative-Control / Anti-Gaming Theorems | 4 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (48)

### `DPTheory.Paper09.frobInner` (`def`, L174)

```lean
def DPTheory.Paper09.frobInner :
{m : Type u_1} → {n : Type u_2} → [Fintype m] → [Fintype n] → Matrix m n ℝ → Matrix m n ℝ → ℝ
:=
fun {m} {n} [Fintype m] [Fintype n] A B => ∑ i, ∑ j, A i j * B i j
```

### `DPTheory.Paper09.frobNormSq` (`def`, L179)

```lean
def DPTheory.Paper09.frobNormSq :
{m : Type u_1} → {n : Type u_2} → [Fintype m] → [Fintype n] → Matrix m n ℝ → ℝ
:=
fun {m} {n} [Fintype m] [Fintype n] A => ∑ i, ∑ j, A i j ^ 2
```

### `DPTheory.Paper09.frobNorm` (`def`, L184)

```lean
def DPTheory.Paper09.frobNorm :
{m : Type u_1} → {n : Type u_2} → [Fintype m] → [Fintype n] → Matrix m n ℝ → ℝ
:=
fun {m} {n} [Fintype m] [Fintype n] A => √(DPTheory.Paper09.frobNormSq A)
```

### `DPTheory.Paper09.rowNormSq` (`def`, L189)

```lean
def DPTheory.Paper09.rowNormSq :
{m : Type u_1} → {n : Type u_2} → [Fintype n] → Matrix m n ℝ → m → ℝ
:=
fun {m} {n} [Fintype n] A i => ∑ j, A i j ^ 2
```

### `DPTheory.Paper09.colNormSq` (`def`, L193)

```lean
def DPTheory.Paper09.colNormSq :
{m : Type u_1} → {n : Type u_2} → [Fintype m] → Matrix m n ℝ → n → ℝ
:=
fun {m} {n} [Fintype m] A j => ∑ i, A i j ^ 2
```

### `DPTheory.Paper09.normTwoToInf` (`def`, L197)

```lean
def DPTheory.Paper09.normTwoToInf :
{m : Type u_1} → {n : Type u_2} → [Fintype m] → [Fintype n] → Matrix m n ℝ → ℝ
:=
fun {m} {n} [Fintype m] [Fintype n] L =>
  √(Finset.fold max 0 (fun i => DPTheory.Paper09.rowNormSq L i) Finset.univ)
```

### `DPTheory.Paper09.normOneToTwo` (`def`, L202)

```lean
def DPTheory.Paper09.normOneToTwo :
{m : Type u_1} → {n : Type u_2} → [Fintype m] → [Fintype n] → Matrix m n ℝ → ℝ
:=
fun {m} {n} [Fintype m] [Fintype n] R =>
  √(Finset.fold max 0 (fun j => DPTheory.Paper09.colNormSq R j) Finset.univ)
```

### `DPTheory.Paper09.rowL1Norm` (`def`, L207)

```lean
def DPTheory.Paper09.rowL1Norm :
{m : Type u_1} → {n : Type u_2} → [Fintype n] → Matrix m n ℝ → m → ℝ
:=
fun {m} {n} [Fintype n] A i => ∑ j, |A i j|
```

### `DPTheory.Paper09.normInfToInf` (`def`, L211)

```lean
def DPTheory.Paper09.normInfToInf :
{m : Type u_1} → {n : Type u_2} → [Fintype m] → [Fintype n] → Matrix m n ℝ → ℝ
:=
fun {m} {n} [Fintype m] [Fintype n] A =>
  Finset.fold max 0 (fun i => DPTheory.Paper09.rowL1Norm A i) Finset.univ
```

### `DPTheory.Paper09.OpNormLe` (`def`, L216)

```lean
def DPTheory.Paper09.OpNormLe :
{m : Type u_1} → {n : Type u_2} → [Fintype m] → [Fintype n] → Matrix m n ℝ → ℝ → Prop
:=
fun {m} {n} [Fintype m] [Fintype n] Z c =>
  0 ≤ c ∧
    ∀ (y : m → ℝ) (x : n → ℝ), |∑ i, ∑ j, y i * Z i j * x j| ≤ c * √(∑ i, y i ^ 2) * √(∑ j, x j ^ 2)
```

### `DPTheory.Paper09.costInf` (`def`, L223)

```lean
def DPTheory.Paper09.costInf :
{T m : ℕ} → Matrix (Fin T) (Fin m) ℝ → Matrix (Fin m) (Fin T) ℝ → ℝ
:=
fun {T m} L R => DPTheory.Paper09.normTwoToInf L * DPTheory.Paper09.normOneToTwo R
```

### `DPTheory.Paper09.costFrob` (`def`, L228)

```lean
def DPTheory.Paper09.costFrob :
{T m : ℕ} → Matrix (Fin T) (Fin m) ℝ → Matrix (Fin m) (Fin T) ℝ → ℝ
:=
fun {T m} L R => 1 / √↑T * DPTheory.Paper09.frobNorm L * DPTheory.Paper09.normOneToTwo R
```

### `DPTheory.Paper09.gamma2` (`def`, L234)

```lean
def DPTheory.Paper09.gamma2 :
{T : ℕ} → Matrix (Fin T) (Fin T) ℝ → ℝ
:=
fun {T} A => sInf {c | ∃ m L R, L * R = A ∧ c = DPTheory.Paper09.costInf L R}
```

### `DPTheory.Paper09.gammaF` (`def`, L239)

```lean
def DPTheory.Paper09.gammaF :
{T : ℕ} → Matrix (Fin T) (Fin T) ℝ → ℝ
:=
fun {T} A => sInf {c | ∃ m L R, L * R = A ∧ c = DPTheory.Paper09.costFrob L R}
```

### `DPTheory.Paper09.prefixSum` (`def`, L624)

```lean
def DPTheory.Paper09.prefixSum :
(T : ℕ) → Matrix (Fin T) (Fin T) ℝ
:=
fun T i j => if ↑j ≤ ↑i then 1 else 0
```

### `DPTheory.Paper09.slidingWindow` (`def`, L628)

```lean
def DPTheory.Paper09.slidingWindow :
(T : ℕ) → ℕ → Matrix (Fin T) (Fin T) ℝ
:=
fun T w i j => if ↑j ≤ ↑i ∧ ↑i - ↑j < w then 1 else 0
```

### `DPTheory.Paper09.interleavedPrefixSum` (`def`, L632)

```lean
def DPTheory.Paper09.interleavedPrefixSum :
(T : ℕ) → ℕ → Matrix (Fin T) (Fin T) ℝ
:=
fun T r i j => if ↑j ≤ ↑i ∧ (↑i - ↑j) % r = 0 then 1 else 0
```

### `DPTheory.Paper09.lowerToeplitz` (`def`, L637)

```lean
def DPTheory.Paper09.lowerToeplitz :
(T : ℕ) → (ℕ → ℝ) → Matrix (Fin T) (Fin T) ℝ
:=
fun T a i j => if ↑j ≤ ↑i then a (↑i - ↑j) else 0
```

### `DPTheory.Paper09.IsBandedLower` (`def`, L641)

```lean
def DPTheory.Paper09.IsBandedLower :
{T : ℕ} → ℕ → Matrix (Fin T) (Fin T) ℝ → Prop
:=
fun {T} b M => ∀ (i j : Fin T), M i j ≠ 0 → ↑j ≤ ↑i ∧ ↑i - ↑j < b
```

### `DPTheory.Paper09.IsCausal` (`def`, L652)

```lean
def DPTheory.Paper09.IsCausal :
{T m_out m_in : ℕ} →
  Matrix (Fin m_out) (Fin m_in) ℝ → (Fin m_out → Fin T) → (Fin m_in → Fin T) → Prop
:=
fun {T m_out m_in} M C_out C_in => ∀ (r : Fin m_out) (c : Fin m_in), C_out r < C_in c → M r c = 0
```

### `DPTheory.Paper09.hankelBlock` (`def`, L660)

```lean
def DPTheory.Paper09.hankelBlock :
{T m_out m_in : ℕ} →
  Matrix (Fin m_out) (Fin m_in) ℝ →
    (C_out : Fin m_out → Fin T) →
      (C_in : Fin m_in → Fin T) →
        (k : Fin (T + 1)) → Matrix { r // ↑k ≤ ↑(C_out r) } { c // ↑(C_in c) < ↑k } ℝ
:=
fun {T m_out m_in} M C_out C_in k r c => M ↑r ↑c
```

### `DPTheory.Paper09.hankelRank` (`def`, L670)

```lean
def DPTheory.Paper09.hankelRank :
{T m_out m_in : ℕ} →
  Matrix (Fin m_out) (Fin m_in) ℝ → (Fin m_out → Fin T) → (Fin m_in → Fin T) → Fin (T + 1) → ℕ
:=
fun {T m_out m_in} M C_out C_in k => (DPTheory.Paper09.hankelBlock M C_out C_in k).rank
```

### `DPTheory.Paper09.qrank` (`def`, L677)

```lean
def DPTheory.Paper09.qrank :
{T m_out m_in : ℕ} → Matrix (Fin m_out) (Fin m_in) ℝ → (Fin m_out → Fin T) → (Fin m_in → Fin T) → ℕ
:=
fun {T m_out m_in} M C_out C_in =>
  Finset.univ.sup fun k => DPTheory.Paper09.hankelRank M C_out C_in k
```

### `DPTheory.Paper09.stateRecursion` (`def`, L718)

```lean
def DPTheory.Paper09.stateRecursion :
{T m_in : ℕ} →
  (dim : Fin (T + 1) → ℕ) →
    (C_in : Fin m_in → Fin T) →
      ((t : Fin T) → Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ) →
        ((t : Fin T) → Matrix (Fin (dim t.succ)) { c // C_in c = t } ℝ) →
          (Fin m_in → ℝ) → (k : ℕ) → (hk : k ≤ T) → Fin (dim ⟨k, ⋯⟩) → ℝ
:=
fun {T m_in} dim C_in F G u x x_1 =>
  Nat.brecOn (motive := fun x => (x_2 : x ≤ T) → Fin (dim ⟨x, ⋯⟩) → ℝ) x
    (DPTheory.Paper09.stateRecursion._f dim C_in F G u) x_1
```

### `DPTheory.Paper09.stateRecursionLin` (`def`, L732)

```lean
def DPTheory.Paper09.stateRecursionLin :
{T m_in : ℕ} →
  (dim : Fin (T + 1) → ℕ) →
    (C_in : Fin m_in → Fin T) →
      ((t : Fin T) → Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ) →
        ((t : Fin T) → Matrix (Fin (dim t.succ)) { c // C_in c = t } ℝ) →
          (k : ℕ) → (hk : k ≤ T) → (Fin m_in → ℝ) →ₗ[ℝ] Fin (dim ⟨k, ⋯⟩) → ℝ
:=
fun {T m_in} dim C_in F G x x_1 =>
  Nat.brecOn (motive := fun x => (x_2 : x ≤ T) → (Fin m_in → ℝ) →ₗ[ℝ] Fin (dim ⟨x, ⋯⟩) → ℝ) x
    (DPTheory.Paper09.stateRecursionLin._f dim C_in F G) x_1
```

### `DPTheory.Paper09.statePropagateLin` (`def`, L762)

```lean
def DPTheory.Paper09.statePropagateLin :
{T : ℕ} →
  (dim : Fin (T + 1) → ℕ) →
    ((t : Fin T) → Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ) →
      (k : ℕ) →
        (hk : k ≤ T) →
          (t : ℕ) → k ≤ t → (ht : t ≤ T) → (Fin (dim ⟨k, ⋯⟩) → ℝ) →ₗ[ℝ] Fin (dim ⟨t, ⋯⟩) → ℝ
:=
fun {T} dim F k hk x x_1 x_2 =>
  Nat.brecOn (motive := fun x =>
    k ≤ x → (x_4 : x ≤ T) → (Fin (dim ⟨k, ⋯⟩) → ℝ) →ₗ[ℝ] Fin (dim ⟨x, ⋯⟩) → ℝ) x
    (DPTheory.Paper09.statePropagateLin._f dim F k hk) x_1 x_2
```

### `DPTheory.Paper09.CausalRealization` (`structure`, L819)

```lean
structure DPTheory.Paper09.CausalRealization : {T m_out m_in : ℕ} →
  Matrix (Fin m_out) (Fin m_in) ℝ → (Fin m_out → Fin T) → (Fin m_in → Fin T) → ℕ → Type where
  .dim : {T m_out m_in : ℕ} →
  {M : Matrix (Fin m_out) (Fin m_in) ℝ} →
    {C_out : Fin m_out → Fin T} →
      {C_in : Fin m_in → Fin T} →
        {s : ℕ} → DPTheory.Paper09.CausalRealization M C_out C_in s → Fin (T + 1) → ℕ
  .dim_zero : ∀ {T m_out m_in : ℕ} {M : Matrix (Fin m_out) (Fin m_in) ℝ} {C_out : Fin m_out → Fin T}
  {C_in : Fin m_in → Fin T} {s : ℕ} (self : DPTheory.Paper09.CausalRealization M C_out C_in s),
  self.dim 0 = 0
  .dim_last : ∀ {T m_out m_in : ℕ} {M : Matrix (Fin m_out) (Fin m_in) ℝ} {C_out : Fin m_out → Fin T}
  {C_in : Fin m_in → Fin T} {s : ℕ} (self : DPTheory.Paper09.CausalRealization M C_out C_in s),
  self.dim (Fin.last T) = 0
  .dim_le : ∀ {T m_out m_in : ℕ} {M : Matrix (Fin m_out) (Fin m_in) ℝ} {C_out : Fin m_out → Fin T}
  {C_in : Fin m_in → Fin T} {s : ℕ} (self : DPTheory.Paper09.CausalRealization M C_out C_in s)
  (k : Fin (T + 1)), self.dim k ≤ s
  .F : {T m_out m_in : ℕ} →
  {M : Matrix (Fin m_out) (Fin m_in) ℝ} →
    {C_out : Fin m_out → Fin T} →
      {C_in : Fin m_in → Fin T} →
        {s : ℕ} →
          (self : DPTheory.Paper09.CausalRealization M C_out C_in s) →
            (t : Fin T) → Matrix (Fin (self.dim t.succ)) (Fin (self.dim t.castSucc)) ℝ
  .G : {T m_out m_in : ℕ} →
  {M : Matrix (Fin m_out) (Fin m_in) ℝ} →
    {C_out : Fin m_out → Fin T} →
      {C_in : Fin m_in → Fin T} →
        {s : ℕ} →
          (self : DPTheory.Paper09.CausalRealization M C_out C_in s) →
            (t : Fin T) → Matrix (Fin (self.dim t.succ)) { c // C_in c = t } ℝ
  .H : {T m_out m_in : ℕ} →
  {M : Matrix (Fin m_out) (Fin m_in) ℝ} →
    {C_out : Fin m_out → Fin T} →
      {C_in : Fin m_in → Fin T} →
        {s : ℕ} →
          (self : DPTheory.Paper09.CausalRealization M C_out C_in s) →
            (t : Fin T) → Matrix { r // C_out r = t } (Fin (self.dim t.castSucc)) ℝ
  .D : {T m_out m_in : ℕ} →
  {M : Matrix (Fin m_out) (Fin m_in) ℝ} →
    {C_out : Fin m_out → Fin T} →
      {C_in : Fin m_in → Fin T} →
        {s : ℕ} →
          DPTheory.Paper09.CausalRealization M C_out C_in s →
            (t : Fin T) → Matrix { r // C_out r = t } { c // C_in c = t } ℝ
  .eval_eq : ∀ {T m_out m_in : ℕ} {M : Matrix (Fin m_out) (Fin m_in) ℝ} {C_out : Fin m_out → Fin T}
  {C_in : Fin m_in → Fin T} {s : ℕ} (self : DPTheory.Paper09.CausalRealization M C_out C_in s)
  (u : Fin m_in → ℝ) (r : Fin m_out),
  M.mulVec u r =
    ((self.H (C_out r)).mulVec
          (DPTheory.Paper09.stateRecursion self.dim C_in self.F self.G u ↑(C_out r) ⋯) +
        (self.D (C_out r)).mulVec fun c => u ↑c)
      ⟨r, ⋯⟩
```

### `DPTheory.Paper09.minStateDim` (`def`, L837)

```lean
def DPTheory.Paper09.minStateDim :
{T m_out m_in : ℕ} → Matrix (Fin m_out) (Fin m_in) ℝ → (Fin m_out → Fin T) → (Fin m_in → Fin T) → ℕ
:=
fun {T m_out m_in} M C_out C_in =>
  sInf {s | Nonempty (DPTheory.Paper09.CausalRealization M C_out C_in s)}
```

### `DPTheory.Paper09.gamma2State` (`def`, L1486)

```lean
def DPTheory.Paper09.gamma2State :
{T : ℕ} → ℕ → Matrix (Fin T) (Fin T) ℝ → ℝ
:=
fun {T} s A =>
  sInf
    {c |
      ∃ m L R C_in,
        L * R = A ∧
          DPTheory.Paper09.IsCausal L id C_in ∧
            DPTheory.Paper09.minStateDim L id C_in ≤ s ∧ c = DPTheory.Paper09.costInf L R}
```

### `DPTheory.Paper09.gammaFState` (`def`, L1493)

```lean
def DPTheory.Paper09.gammaFState :
{T : ℕ} → ℕ → Matrix (Fin T) (Fin T) ℝ → ℝ
:=
fun {T} s A =>
  sInf
    {c |
      ∃ m L R C_in,
        L * R = A ∧
          DPTheory.Paper09.IsCausal L id C_in ∧
            DPTheory.Paper09.minStateDim L id C_in ≤ s ∧ c = DPTheory.Paper09.costFrob L R}
```

### `DPTheory.Paper09.singularValues` (`def`, L1597)

```lean
def DPTheory.Paper09.singularValues :
{m : Type u_1} →
  {n : Type u_2} →
    [inst : Fintype m] → [Fintype n] → [DecidableEq m] → Matrix m n ℝ → Fin (Fintype.card m) → ℝ
:=
fun {m} {n} [Fintype m] [Fintype n] [DecidableEq m] M k => √(⋯.eigenvalues₀ k)
```

### `DPTheory.Paper09.tailSingularSum` (`def`, L1603)

```lean
def DPTheory.Paper09.tailSingularSum :
{m : Type u_1} → {n : Type u_2} → [Fintype m] → [Fintype n] → [DecidableEq m] → Matrix m n ℝ → ℕ → ℝ
:=
fun {m} {n} [Fintype m] [Fintype n] [DecidableEq m] M s =>
  ∑ k, if s ≤ ↑k then DPTheory.Paper09.singularValues M k else 0
```

### `DPTheory.Paper09.tailSingularSqSum` (`def`, L1608)

```lean
def DPTheory.Paper09.tailSingularSqSum :
{m : Type u_1} → {n : Type u_2} → [Fintype m] → [Fintype n] → [DecidableEq m] → Matrix m n ℝ → ℕ → ℝ
:=
fun {m} {n} [Fintype m] [Fintype n] [DecidableEq m] M s =>
  ∑ k, if s ≤ ↑k then DPTheory.Paper09.singularValues M k ^ 2 else 0
```

### `DPTheory.Paper09.centralBinomCoeff` (`def`, L3106)

```lean
def DPTheory.Paper09.centralBinomCoeff :
ℕ → ℝ
:=
fun x => Nat.brecOn x DPTheory.Paper09.centralBinomCoeff._f
```

### `DPTheory.Paper09.prefixSumSqrt` (`def`, L3283)

```lean
def DPTheory.Paper09.prefixSumSqrt :
(T : ℕ) → Matrix (Fin T) (Fin T) ℝ
:=
fun T => DPTheory.Paper09.lowerToeplitz T DPTheory.Paper09.centralBinomCoeff
```

### `DPTheory.Paper09.interleavedSqrt` (`def`, L3339)

```lean
def DPTheory.Paper09.interleavedSqrt :
(T : ℕ) → ℕ → Matrix (Fin T) (Fin T) ℝ
:=
fun T r i j =>
  if ↑j ≤ ↑i ∧ (↑i - ↑j) % r = 0 then DPTheory.Paper09.centralBinomCoeff ((↑i - ↑j) / r) else 0
```

### `DPTheory.Paper09.blockLowerTri` (`def`, L3835)

```lean
def DPTheory.Paper09.blockLowerTri :
(B r : ℕ) → Matrix (Fin (2 * B * r)) (Fin (2 * B * r)) ℝ
:=
fun B r i j => if B * r ≤ ↑i ∧ ↑j < B * r ∧ (↑i - ↑j) % r = 0 then 1 else 0
```

### `DPTheory.Paper09.harmonicWeight` (`def`, L6038)

```lean
def DPTheory.Paper09.harmonicWeight :
ℕ → (ℕ → ℝ) → ℝ
:=
fun T a => ∑ k, a ↑k / (↑↑k + 1)
```

### `DPTheory.Paper09.hilbertWitness` (`def`, L6042)

```lean
def DPTheory.Paper09.hilbertWitness :
(T : ℕ) → Matrix (Fin T) (Fin T) ℝ
:=
fun T r c => if r = c then 1 else 1 / (↑↑r - ↑↑c)
```

### `DPTheory.Paper09.bltImpulse` (`def`, L7348)

```lean
def DPTheory.Paper09.bltImpulse :
ℝ → {s : ℕ} → (Fin s → ℝ) → (Fin s → ℝ) → ℕ → ℝ
:=
fun c_inf {s} v lam x =>
  match x with
  | 0 => c_inf + ∑ j, v j
  | k.succ => ∑ j, v j * lam j ^ (k + 1)
```

### `DPTheory.Paper09.bltSymbol` (`def`, L7356)

```lean
def DPTheory.Paper09.bltSymbol :
ℝ → {s : ℕ} → (Fin s → ℝ) → (Fin s → ℝ) → ℂ → ℂ
:=
fun c_inf {s} v lam z => ↑c_inf + ∑ j, ↑(v j) / (1 - ↑(lam j) * z)
```

### `DPTheory.Paper09.blt_causalRealization` (`def`, L7361)

```lean
def DPTheory.Paper09.blt_causalRealization :
(T : ℕ) →
  (c_inf : ℝ) →
    {s : ℕ} →
      (v lam : Fin s → ℝ) →
        DPTheory.Paper09.CausalRealization
          (DPTheory.Paper09.lowerToeplitz T (DPTheory.Paper09.bltImpulse c_inf v lam)) id id s
:=
fun T c_inf {s} v lam =>
  let dim := fun k => if ↑k = 0 ∨ ↑k = T then 0 else s;
  have hdim_mid := ⋯;
  let F := fun t j₁ j₂ =>
    if h1 : dim t.succ = s then
      if h2 : dim t.castSucc = s then if ↑j₁ = ↑j₂ then lam ⟨↑j₁, ⋯⟩ else 0 else 0
    else 0;
  let G := fun t j x => if h1 : dim t.succ = s then v ⟨↑j, ⋯⟩ * lam ⟨↑j, ⋯⟩ else 0;
  let H := fun x x_1 x_2 => 1;
  let D := fun x x_1 x_2 => DPTheory.Paper09.bltImpulse c_inf v lam 0;
  have hinv := ⋯;
  { dim := dim, dim_zero := ⋯, dim_last := ⋯, dim_le := ⋯, F := F, G := G, H := H, D := D,
    eval_eq := ⋯ }
```

### `DPTheory.Paper09.IsCompletelyMonotone` (`def`, L8320)

```lean
def DPTheory.Paper09.IsCompletelyMonotone :
ℕ → (ℕ → ℝ) → Prop
:=
fun T a =>
  ∃ μ,
    MeasureTheory.IsFiniteMeasure μ ∧
      μ (Set.Icc 0 1)ᶜ = 0 ∧ ∀ k < T, a k = ∫ (lam : ℝ) in Set.Icc 0 1, lam ^ k ∂μ
```

### `DPTheory.Paper09.SingleEntryAdj` (`def`, L11238)

```lean
def DPTheory.Paper09.SingleEntryAdj :
{T : ℕ} → (Fin T → ℝ) → (Fin T → ℝ) → Prop
:=
fun {T} x y => ∃ j, |x j - y j| ≤ 1 ∧ ∀ (i : Fin T), i ≠ j → x i = y i
```

### `DPTheory.Paper09.dpMFEncoderMech` (`def`, L11244)

```lean
def DPTheory.Paper09.dpMFEncoderMech :
{T m : ℕ} → Matrix (Fin m) (Fin T) ℝ → NNReal → (Fin T → ℝ) → MeasureTheory.Measure (Fin m → ℝ)
:=
fun {T m} R v x => MeasureTheory.Measure.pi fun c => ProbabilityTheory.gaussianReal (R.mulVec x c) v
```

### `DPTheory.Paper09.dpMFReleaseMech` (`def`, L11258)

```lean
def DPTheory.Paper09.dpMFReleaseMech :
{T m : ℕ} →
  Matrix (Fin T) (Fin m) ℝ →
    Matrix (Fin m) (Fin T) ℝ → NNReal → (Fin T → ℝ) → MeasureTheory.Measure (Fin T → ℝ)
:=
fun {T m} L R v x =>
  MeasureTheory.Measure.map (fun x => L.mulVec x) (DPTheory.Paper09.dpMFEncoderMech R v x)
```

### `DPTheory.Paper09.calibratedInfRMSE` (`def`, L11304)

```lean
def DPTheory.Paper09.calibratedInfRMSE :
{T m : ℕ} → Matrix (Fin T) (Fin m) ℝ → NNReal → ℝ
:=
fun {T m} L v => √↑v * DPTheory.Paper09.normTwoToInf L
```

### `DPTheory.Paper09.calibratedFrobRMSE` (`def`, L11309)

```lean
def DPTheory.Paper09.calibratedFrobRMSE :
{T m : ℕ} → Matrix (Fin T) (Fin m) ℝ → NNReal → ℝ
:=
fun {T m} L v => √↑v * (1 / √↑T * DPTheory.Paper09.frobNorm L)
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (176)

### `DPTheory.Paper09.fold_max_nonneg` (`theorem`, L244)

```lean
theorem DPTheory.Paper09.fold_max_nonneg :
∀ {α : Type u_1} (s : Finset α) (f : α → ℝ), 0 ≤ Finset.fold max 0 f s
```

### `DPTheory.Paper09.le_fold_max` (`theorem`, L253)

```lean
theorem DPTheory.Paper09.le_fold_max :
∀ {α : Type u_1} {s : Finset α} {f : α → ℝ} {a : α}, a ∈ s → f a ≤ Finset.fold max 0 f s
```

### `DPTheory.Paper09.fold_max_le` (`theorem`, L264)

```lean
theorem DPTheory.Paper09.fold_max_le :
∀ {α : Type u_1} {s : Finset α} {f : α → ℝ} {c : ℝ},
  0 ≤ c → (∀ a ∈ s, f a ≤ c) → Finset.fold max 0 f s ≤ c
```

### `DPTheory.Paper09.frobNormSq_nonneg` (`theorem`, L275)

```lean
theorem DPTheory.Paper09.frobNormSq_nonneg :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (A : Matrix m n ℝ),
  0 ≤ DPTheory.Paper09.frobNormSq A
```

### `DPTheory.Paper09.frobNorm_nonneg` (`theorem`, L279)

```lean
theorem DPTheory.Paper09.frobNorm_nonneg :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (A : Matrix m n ℝ),
  0 ≤ DPTheory.Paper09.frobNorm A
```

### `DPTheory.Paper09.frobNorm_sq` (`theorem`, L283)

```lean
theorem DPTheory.Paper09.frobNorm_sq :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (A : Matrix m n ℝ),
  DPTheory.Paper09.frobNorm A ^ 2 = DPTheory.Paper09.frobNormSq A
```

### `DPTheory.Paper09.frobInner_self` (`theorem`, L287)

```lean
theorem DPTheory.Paper09.frobInner_self :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (A : Matrix m n ℝ),
  DPTheory.Paper09.frobInner A A = DPTheory.Paper09.frobNormSq A
```

### `DPTheory.Paper09.frobInner_comm` (`theorem`, L291)

```lean
theorem DPTheory.Paper09.frobInner_comm :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (A B : Matrix m n ℝ),
  DPTheory.Paper09.frobInner A B = DPTheory.Paper09.frobInner B A
```

### `DPTheory.Paper09.frobInner_add_left` (`theorem`, L295)

```lean
theorem DPTheory.Paper09.frobInner_add_left :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (A B C : Matrix m n ℝ),
  DPTheory.Paper09.frobInner (A + B) C =
    DPTheory.Paper09.frobInner A C + DPTheory.Paper09.frobInner B C
```

### `DPTheory.Paper09.frobInner_sub_left` (`theorem`, L299)

```lean
theorem DPTheory.Paper09.frobInner_sub_left :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (A B C : Matrix m n ℝ),
  DPTheory.Paper09.frobInner (A - B) C =
    DPTheory.Paper09.frobInner A C - DPTheory.Paper09.frobInner B C
```

### `DPTheory.Paper09.frobInner_le_mul` (`theorem`, L303)

```lean
theorem DPTheory.Paper09.frobInner_le_mul :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (A B : Matrix m n ℝ),
  |DPTheory.Paper09.frobInner A B| ≤ DPTheory.Paper09.frobNorm A * DPTheory.Paper09.frobNorm B
```

### `DPTheory.Paper09.rowNormSq_nonneg` (`theorem`, L316)

```lean
theorem DPTheory.Paper09.rowNormSq_nonneg :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype n] (A : Matrix m n ℝ) (i : m),
  0 ≤ DPTheory.Paper09.rowNormSq A i
```

### `DPTheory.Paper09.colNormSq_nonneg` (`theorem`, L320)

```lean
theorem DPTheory.Paper09.colNormSq_nonneg :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] (A : Matrix m n ℝ) (j : n),
  0 ≤ DPTheory.Paper09.colNormSq A j
```

### `DPTheory.Paper09.rowNormSq_le_normTwoToInf_sq` (`theorem`, L324)

```lean
theorem DPTheory.Paper09.rowNormSq_le_normTwoToInf_sq :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (L : Matrix m n ℝ) (i : m),
  DPTheory.Paper09.rowNormSq L i ≤ DPTheory.Paper09.normTwoToInf L ^ 2
```

### `DPTheory.Paper09.colNormSq_le_normOneToTwo_sq` (`theorem`, L331)

```lean
theorem DPTheory.Paper09.colNormSq_le_normOneToTwo_sq :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (R : Matrix m n ℝ) (j : n),
  DPTheory.Paper09.colNormSq R j ≤ DPTheory.Paper09.normOneToTwo R ^ 2
```

### `DPTheory.Paper09.normTwoToInf_nonneg` (`theorem`, L338)

```lean
theorem DPTheory.Paper09.normTwoToInf_nonneg :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (L : Matrix m n ℝ),
  0 ≤ DPTheory.Paper09.normTwoToInf L
```

### `DPTheory.Paper09.normOneToTwo_nonneg` (`theorem`, L342)

```lean
theorem DPTheory.Paper09.normOneToTwo_nonneg :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (R : Matrix m n ℝ),
  0 ≤ DPTheory.Paper09.normOneToTwo R
```

### `DPTheory.Paper09.normInfToInf_nonneg` (`theorem`, L346)

```lean
theorem DPTheory.Paper09.normInfToInf_nonneg :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (A : Matrix m n ℝ),
  0 ≤ DPTheory.Paper09.normInfToInf A
```

### `DPTheory.Paper09.costInf_nonneg` (`theorem`, L350)

```lean
theorem DPTheory.Paper09.costInf_nonneg :
∀ {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
  0 ≤ DPTheory.Paper09.costInf L R
```

### `DPTheory.Paper09.costFrob_nonneg` (`theorem`, L355)

```lean
theorem DPTheory.Paper09.costFrob_nonneg :
∀ {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
  0 ≤ DPTheory.Paper09.costFrob L R
```

### `DPTheory.Paper09.frobNormSq_le_card_mul_normTwoToInf_sq` (`theorem`, L360)

```lean
theorem DPTheory.Paper09.frobNormSq_le_card_mul_normTwoToInf_sq :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (L : Matrix m n ℝ),
  DPTheory.Paper09.frobNormSq L ≤ ↑(Fintype.card m) * DPTheory.Paper09.normTwoToInf L ^ 2
```

### `DPTheory.Paper09.frobNormSq_le_card_mul_normOneToTwo_sq` (`theorem`, L369)

```lean
theorem DPTheory.Paper09.frobNormSq_le_card_mul_normOneToTwo_sq :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (R : Matrix m n ℝ),
  DPTheory.Paper09.frobNormSq R ≤ ↑(Fintype.card n) * DPTheory.Paper09.normOneToTwo R ^ 2
```

### `DPTheory.Paper09.frobNorm_le_sqrt_card_mul_normTwoToInf` (`theorem`, L379)

```lean
theorem DPTheory.Paper09.frobNorm_le_sqrt_card_mul_normTwoToInf :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (L : Matrix m n ℝ),
  DPTheory.Paper09.frobNorm L ≤ √↑(Fintype.card m) * DPTheory.Paper09.normTwoToInf L
```

### `DPTheory.Paper09.frobNorm_le_sqrt_card_mul_normOneToTwo` (`theorem`, L387)

```lean
theorem DPTheory.Paper09.frobNorm_le_sqrt_card_mul_normOneToTwo :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (R : Matrix m n ℝ),
  DPTheory.Paper09.frobNorm R ≤ √↑(Fintype.card n) * DPTheory.Paper09.normOneToTwo R
```

### `DPTheory.Paper09.costFrob_le_costInf` (`theorem`, L395)

```lean
theorem DPTheory.Paper09.costFrob_le_costInf :
∀ {T m : ℕ},
  0 < T →
    ∀ (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
      DPTheory.Paper09.costFrob L R ≤ DPTheory.Paper09.costInf L R
```

### `DPTheory.Paper09.gamma2_bddBelow` (`theorem`, L408)

```lean
theorem DPTheory.Paper09.gamma2_bddBelow :
∀ {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ),
  BddBelow {c | ∃ m L R, L * R = A ∧ c = DPTheory.Paper09.costInf L R}
```

### `DPTheory.Paper09.gamma2_nonempty` (`theorem`, L413)

```lean
theorem DPTheory.Paper09.gamma2_nonempty :
∀ {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ),
  {c | ∃ m L R, L * R = A ∧ c = DPTheory.Paper09.costInf L R}.Nonempty
```

### `DPTheory.Paper09.gammaF_bddBelow` (`theorem`, L418)

```lean
theorem DPTheory.Paper09.gammaF_bddBelow :
∀ {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ),
  BddBelow {c | ∃ m L R, L * R = A ∧ c = DPTheory.Paper09.costFrob L R}
```

### `DPTheory.Paper09.gammaF_nonempty` (`theorem`, L423)

```lean
theorem DPTheory.Paper09.gammaF_nonempty :
∀ {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ),
  {c | ∃ m L R, L * R = A ∧ c = DPTheory.Paper09.costFrob L R}.Nonempty
```

### `DPTheory.Paper09.gamma2_le_costInf` (`theorem`, L428)

```lean
theorem DPTheory.Paper09.gamma2_le_costInf :
∀ {T m : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} (L : Matrix (Fin T) (Fin m) ℝ)
  (R : Matrix (Fin m) (Fin T) ℝ),
  L * R = A → DPTheory.Paper09.gamma2 A ≤ DPTheory.Paper09.costInf L R
```

### `DPTheory.Paper09.le_gamma2` (`theorem`, L433)

```lean
theorem DPTheory.Paper09.le_gamma2 :
∀ {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} {c : ℝ},
  (∀ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
      L * R = A → c ≤ DPTheory.Paper09.costInf L R) →
    c ≤ DPTheory.Paper09.gamma2 A
```

### `DPTheory.Paper09.gamma2_nonneg` (`theorem`, L439)

```lean
theorem DPTheory.Paper09.gamma2_nonneg :
∀ {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ), 0 ≤ DPTheory.Paper09.gamma2 A
```

### `DPTheory.Paper09.gammaF_le_costFrob` (`theorem`, L442)

```lean
theorem DPTheory.Paper09.gammaF_le_costFrob :
∀ {T m : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} (L : Matrix (Fin T) (Fin m) ℝ)
  (R : Matrix (Fin m) (Fin T) ℝ),
  L * R = A → DPTheory.Paper09.gammaF A ≤ DPTheory.Paper09.costFrob L R
```

### `DPTheory.Paper09.le_gammaF` (`theorem`, L447)

```lean
theorem DPTheory.Paper09.le_gammaF :
∀ {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} {c : ℝ},
  (∀ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
      L * R = A → c ≤ DPTheory.Paper09.costFrob L R) →
    c ≤ DPTheory.Paper09.gammaF A
```

### `DPTheory.Paper09.gammaF_nonneg` (`theorem`, L453)

```lean
theorem DPTheory.Paper09.gammaF_nonneg :
∀ {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ), 0 ≤ DPTheory.Paper09.gammaF A
```

### `DPTheory.Paper09.gammaF_le_gamma2` (`theorem`, L456)

```lean
theorem DPTheory.Paper09.gammaF_le_gamma2 :
∀ {T : ℕ},
  0 < T → ∀ (A : Matrix (Fin T) (Fin T) ℝ), DPTheory.Paper09.gammaF A ≤ DPTheory.Paper09.gamma2 A
```

### `DPTheory.Paper09.frobNorm_submatrix_le_sqrt_col_mul_normOneToTwo` (`theorem`, L460)

```lean
theorem DPTheory.Paper09.frobNorm_submatrix_le_sqrt_col_mul_normOneToTwo :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (Δ : Matrix m n ℝ)
  (I : Finset m) (J : Finset n),
  DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val) ≤
    √↑J.card * DPTheory.Paper09.normOneToTwo Δ
```

### `DPTheory.Paper09.frobNorm_submatrix_le_sqrt_row_mul_normInfToInf` (`theorem`, L482)

```lean
theorem DPTheory.Paper09.frobNorm_submatrix_le_sqrt_row_mul_normInfToInf :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (Δ : Matrix m n ℝ)
  (I : Finset m) (J : Finset n),
  DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val) ≤
    √↑I.card * DPTheory.Paper09.normInfToInf Δ
```

### `DPTheory.Paper09.normInfToInf_le_two_mul_of_binary` (`theorem`, L512)

```lean
theorem DPTheory.Paper09.normInfToInf_le_two_mul_of_binary :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] (Δ : Matrix m n ℝ) (B : ℝ),
  0 ≤ B →
    (∀ (x : n → ℝ), (∀ (j : n), x j = 0 ∨ x j = 1) → ∀ (i : m), |Δ.mulVec x i| ≤ B) →
      DPTheory.Paper09.normInfToInf Δ ≤ 2 * B
```

### `DPTheory.Paper09.abs_frobInner_mul_le_of_opNormLe` (`theorem`, L537)

```lean
theorem DPTheory.Paper09.abs_frobInner_mul_le_of_opNormLe :
∀ {m : Type u_1} {r : Type u_2} {n : Type u_3} [inst : Fintype m] [inst_1 : Fintype r]
  [inst_2 : Fintype n] (U : Matrix m r ℝ) (V : Matrix r n ℝ) (W : Matrix m n ℝ) {c : ℝ},
  DPTheory.Paper09.OpNormLe W c →
    |DPTheory.Paper09.frobInner (U * V) W| ≤
      c * DPTheory.Paper09.frobNorm U * DPTheory.Paper09.frobNorm V
```

### `DPTheory.Paper09.frobNorm_le_of_opNormLe` (`theorem`, L589)

```lean
theorem DPTheory.Paper09.frobNorm_le_of_opNormLe :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] [DecidableEq m]
  (W : Matrix m n ℝ) {c : ℝ},
  DPTheory.Paper09.OpNormLe W c → DPTheory.Paper09.frobNorm W ≤ c * √↑(Fintype.card m)
```

### `DPTheory.Paper09.hankelRank_le_qrank` (`theorem`, L683)

```lean
theorem DPTheory.Paper09.hankelRank_le_qrank :
∀ {T m_out m_in : ℕ} (M : Matrix (Fin m_out) (Fin m_in) ℝ) (C_out : Fin m_out → Fin T)
  (C_in : Fin m_in → Fin T) (k : Fin (T + 1)),
  DPTheory.Paper09.hankelRank M C_out C_in k ≤ DPTheory.Paper09.qrank M C_out C_in
```

### `DPTheory.Paper09.qrank_le_iff` (`theorem`, L689)

```lean
theorem DPTheory.Paper09.qrank_le_iff :
∀ {T m_out m_in : ℕ} (M : Matrix (Fin m_out) (Fin m_in) ℝ) (C_out : Fin m_out → Fin T)
  (C_in : Fin m_in → Fin T) (s : ℕ),
  DPTheory.Paper09.qrank M C_out C_in ≤ s ↔
    ∀ (k : Fin (T + 1)), DPTheory.Paper09.hankelRank M C_out C_in k ≤ s
```

### `DPTheory.Paper09.hankelRank_zero` (`theorem`, L695)

```lean
theorem DPTheory.Paper09.hankelRank_zero :
∀ {T m_out m_in : ℕ} (M : Matrix (Fin m_out) (Fin m_in) ℝ) (C_out : Fin m_out → Fin T)
  (C_in : Fin m_in → Fin T), DPTheory.Paper09.hankelRank M C_out C_in 0 = 0
```

### `DPTheory.Paper09.hankelRank_last` (`theorem`, L706)

```lean
theorem DPTheory.Paper09.hankelRank_last :
∀ {T m_out m_in : ℕ} (M : Matrix (Fin m_out) (Fin m_in) ℝ) (C_out : Fin m_out → Fin T)
  (C_in : Fin m_in → Fin T), DPTheory.Paper09.hankelRank M C_out C_in (Fin.last T) = 0
```

### `DPTheory.Paper09.stateRecursionLin_apply` (`theorem`, L747)

```lean
theorem DPTheory.Paper09.stateRecursionLin_apply :
∀ {T m_in : ℕ} (dim : Fin (T + 1) → ℕ) (C_in : Fin m_in → Fin T)
  (F : (t : Fin T) → Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ)
  (G : (t : Fin T) → Matrix (Fin (dim t.succ)) { c // C_in c = t } ℝ) (u : Fin m_in → ℝ) (k : ℕ)
  (hk : k ≤ T),
  (DPTheory.Paper09.stateRecursionLin dim C_in F G k hk) u =
    DPTheory.Paper09.stateRecursion dim C_in F G u k hk
```

### `DPTheory.Paper09.sum_filter_eq_sum_subtype` (`theorem`, L781)

```lean
theorem DPTheory.Paper09.sum_filter_eq_sum_subtype :
∀ {α : Type u_1} {β : Type u_2} [inst : Fintype α] [inst_1 : AddCommMonoid β] (p : α → Prop)
  [inst_2 : DecidablePred p] (f : α → β), ∑ x with p x, f x = ∑ x, f ↑x
```

### `DPTheory.Paper09.stateRecursion_eq_propagate_of_future_zero` (`theorem`, L787)

```lean
theorem DPTheory.Paper09.stateRecursion_eq_propagate_of_future_zero :
∀ {T m_in : ℕ} (dim : Fin (T + 1) → ℕ) (C_in : Fin m_in → Fin T)
  (F : (t : Fin T) → Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ)
  (G : (t : Fin T) → Matrix (Fin (dim t.succ)) { c // C_in c = t } ℝ) (u : Fin m_in → ℝ) (k : ℕ)
  (hk : k ≤ T),
  (∀ (c : Fin m_in), k ≤ ↑(C_in c) → u c = 0) →
    ∀ (t : ℕ) (hkt : k ≤ t) (ht : t ≤ T),
      DPTheory.Paper09.stateRecursion dim C_in F G u t ht =
        (DPTheory.Paper09.statePropagateLin dim F k hk t hkt ht)
          (DPTheory.Paper09.stateRecursion dim C_in F G u k hk)
```

### `DPTheory.Paper09.theorem1_lower_bound` (`theorem`, L847)

```lean
theorem DPTheory.Paper09.theorem1_lower_bound :
∀ {T m_out m_in s : ℕ} {M : Matrix (Fin m_out) (Fin m_in) ℝ} {C_out : Fin m_out → Fin T}
  {C_in : Fin m_in → Fin T} (R : DPTheory.Paper09.CausalRealization M C_out C_in s),
  DPTheory.Paper09.qrank M C_out C_in ≤ s
```

### `DPTheory.Paper09.exists_fullColRank_factorization` (`theorem`, L924)

```lean
theorem DPTheory.Paper09.exists_fullColRank_factorization :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (B : Matrix m n ℝ), ∃ U V U_pinv, U * V = B ∧ U_pinv * U = 1
```

### `DPTheory.Paper09.theorem1_upper_bound` (`theorem`, L995)

```lean
theorem DPTheory.Paper09.theorem1_upper_bound :
∀ {T m_out m_in : ℕ} {M : Matrix (Fin m_out) (Fin m_in) ℝ} {C_out : Fin m_out → Fin T}
  {C_in : Fin m_in → Fin T},
  DPTheory.Paper09.IsCausal M C_out C_in →
    Nonempty (DPTheory.Paper09.CausalRealization M C_out C_in (DPTheory.Paper09.qrank M C_out C_in))
```

### `DPTheory.Paper09.theorem1_minimal_realization` (`theorem`, L1182)

```lean
theorem DPTheory.Paper09.theorem1_minimal_realization :
∀ {T m_out m_in : ℕ} {M : Matrix (Fin m_out) (Fin m_in) ℝ} {C_out : Fin m_out → Fin T}
  {C_in : Fin m_in → Fin T},
  DPTheory.Paper09.IsCausal M C_out C_in →
    DPTheory.Paper09.minStateDim M C_out C_in = DPTheory.Paper09.qrank M C_out C_in
```

### `DPTheory.Paper09.matrix_rank_add_le` (`theorem`, L1197)

```lean
theorem DPTheory.Paper09.matrix_rank_add_le :
∀ {m : Type u_1} {n : Type u_2} [Fintype m] [Fintype n] (A B : Matrix m n ℝ),
  (A + B).rank ≤ A.rank + B.rank
```

### `DPTheory.Paper09.mode1_qrank_le_add` (`theorem`, L1213)

```lean
theorem DPTheory.Paper09.mode1_qrank_le_add :
∀ {T m_out m_mid m_in : ℕ} {L : Matrix (Fin m_out) (Fin m_mid) ℝ}
  {R : Matrix (Fin m_mid) (Fin m_in) ℝ} {C_out : Fin m_out → Fin T} {C_mid : Fin m_mid → Fin T}
  {C_in : Fin m_in → Fin T},
  DPTheory.Paper09.qrank (L * R) C_out C_in ≤
    DPTheory.Paper09.qrank L C_out C_mid + DPTheory.Paper09.qrank R C_mid C_in
```

### `DPTheory.Paper09.isCausal_mul` (`theorem`, L1265)

```lean
theorem DPTheory.Paper09.isCausal_mul :
∀ {T m_out m_mid m_in : ℕ} {L : Matrix (Fin m_out) (Fin m_mid) ℝ}
  {R : Matrix (Fin m_mid) (Fin m_in) ℝ} {C_out : Fin m_out → Fin T} {C_mid : Fin m_mid → Fin T}
  {C_in : Fin m_in → Fin T},
  DPTheory.Paper09.IsCausal L C_out C_mid →
    DPTheory.Paper09.IsCausal R C_mid C_in → DPTheory.Paper09.IsCausal (L * R) C_out C_in
```

### `DPTheory.Paper09.isCausal_inv_of_isCausal` (`theorem`, L1279)

```lean
theorem DPTheory.Paper09.isCausal_inv_of_isCausal :
∀ {T : ℕ} {M N : Matrix (Fin T) (Fin T) ℝ},
  DPTheory.Paper09.IsCausal M id id → M * N = 1 → DPTheory.Paper09.IsCausal N id id
```

### `DPTheory.Paper09.qrank_inv_eq` (`theorem`, L1315)

```lean
theorem DPTheory.Paper09.qrank_inv_eq :
∀ {T : ℕ} {M N : Matrix (Fin T) (Fin T) ℝ},
  DPTheory.Paper09.IsCausal M id id →
    M * N = 1 → N * M = 1 → DPTheory.Paper09.qrank N id id = DPTheory.Paper09.qrank M id id
```

### `DPTheory.Paper09.mode1_minStateDim_le_add` (`theorem`, L1465)

```lean
theorem DPTheory.Paper09.mode1_minStateDim_le_add :
∀ {T m_out m_mid m_in : ℕ} {L : Matrix (Fin m_out) (Fin m_mid) ℝ}
  {R : Matrix (Fin m_mid) (Fin m_in) ℝ} {C_out : Fin m_out → Fin T} {C_mid : Fin m_mid → Fin T}
  {C_in : Fin m_in → Fin T},
  DPTheory.Paper09.IsCausal L C_out C_mid →
    DPTheory.Paper09.IsCausal R C_mid C_in →
      DPTheory.Paper09.minStateDim (L * R) C_out C_in ≤
        DPTheory.Paper09.minStateDim L C_out C_mid + DPTheory.Paper09.minStateDim R C_mid C_in
```

### `DPTheory.Paper09.minStateDim_inv_eq` (`theorem`, L1477)

```lean
theorem DPTheory.Paper09.minStateDim_inv_eq :
∀ {T : ℕ} {M N : Matrix (Fin T) (Fin T) ℝ},
  DPTheory.Paper09.IsCausal M id id →
    M * N = 1 →
      N * M = 1 → DPTheory.Paper09.minStateDim N id id = DPTheory.Paper09.minStateDim M id id
```

### `DPTheory.Paper09.isCausal_one` (`theorem`, L1500)

```lean
theorem DPTheory.Paper09.isCausal_one :
∀ {T : ℕ}, DPTheory.Paper09.IsCausal 1 id id
```

### `DPTheory.Paper09.qrank_one` (`theorem`, L1503)

```lean
theorem DPTheory.Paper09.qrank_one :
∀ {T : ℕ}, DPTheory.Paper09.qrank 1 id id = 0
```

### `DPTheory.Paper09.minStateDim_one` (`theorem`, L1516)

```lean
theorem DPTheory.Paper09.minStateDim_one :
∀ {T : ℕ}, DPTheory.Paper09.minStateDim 1 id id = 0
```

### `DPTheory.Paper09.gamma2State_bddBelow` (`theorem`, L1519)

```lean
theorem DPTheory.Paper09.gamma2State_bddBelow :
∀ {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ),
  BddBelow
    {c |
      ∃ m L R C_in,
        L * R = A ∧
          DPTheory.Paper09.IsCausal L id C_in ∧
            DPTheory.Paper09.minStateDim L id C_in ≤ s ∧ c = DPTheory.Paper09.costInf L R}
```

### `DPTheory.Paper09.gamma2State_nonempty` (`theorem`, L1525)

```lean
theorem DPTheory.Paper09.gamma2State_nonempty :
∀ {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ),
  {c |
      ∃ m L R C_in,
        L * R = A ∧
          DPTheory.Paper09.IsCausal L id C_in ∧
            DPTheory.Paper09.minStateDim L id C_in ≤ s ∧ c = DPTheory.Paper09.costInf L R}.Nonempty
```

### `DPTheory.Paper09.gammaFState_bddBelow` (`theorem`, L1532)

```lean
theorem DPTheory.Paper09.gammaFState_bddBelow :
∀ {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ),
  BddBelow
    {c |
      ∃ m L R C_in,
        L * R = A ∧
          DPTheory.Paper09.IsCausal L id C_in ∧
            DPTheory.Paper09.minStateDim L id C_in ≤ s ∧ c = DPTheory.Paper09.costFrob L R}
```

### `DPTheory.Paper09.gammaFState_nonempty` (`theorem`, L1538)

```lean
theorem DPTheory.Paper09.gammaFState_nonempty :
∀ {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ),
  {c |
      ∃ m L R C_in,
        L * R = A ∧
          DPTheory.Paper09.IsCausal L id C_in ∧
            DPTheory.Paper09.minStateDim L id C_in ≤ s ∧ c = DPTheory.Paper09.costFrob L R}.Nonempty
```

### `DPTheory.Paper09.gamma2State_le_costInf` (`theorem`, L1545)

```lean
theorem DPTheory.Paper09.gamma2State_le_costInf :
∀ {T m s : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} (L : Matrix (Fin T) (Fin m) ℝ)
  (R : Matrix (Fin m) (Fin T) ℝ) (C_in : Fin m → Fin T),
  L * R = A →
    DPTheory.Paper09.IsCausal L id C_in →
      DPTheory.Paper09.minStateDim L id C_in ≤ s →
        DPTheory.Paper09.gamma2State s A ≤ DPTheory.Paper09.costInf L R
```

### `DPTheory.Paper09.le_gamma2State` (`theorem`, L1551)

```lean
theorem DPTheory.Paper09.le_gamma2State :
∀ {T s : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} {c : ℝ},
  (∀ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (C_in : Fin m → Fin T),
      L * R = A →
        DPTheory.Paper09.IsCausal L id C_in →
          DPTheory.Paper09.qrank L id C_in ≤ s → c ≤ DPTheory.Paper09.costInf L R) →
    c ≤ DPTheory.Paper09.gamma2State s A
```

### `DPTheory.Paper09.gammaFState_le_costFrob` (`theorem`, L1561)

```lean
theorem DPTheory.Paper09.gammaFState_le_costFrob :
∀ {T m s : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} (L : Matrix (Fin T) (Fin m) ℝ)
  (R : Matrix (Fin m) (Fin T) ℝ) (C_in : Fin m → Fin T),
  L * R = A →
    DPTheory.Paper09.IsCausal L id C_in →
      DPTheory.Paper09.minStateDim L id C_in ≤ s →
        DPTheory.Paper09.gammaFState s A ≤ DPTheory.Paper09.costFrob L R
```

### `DPTheory.Paper09.le_gammaFState` (`theorem`, L1567)

```lean
theorem DPTheory.Paper09.le_gammaFState :
∀ {T s : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} {c : ℝ},
  (∀ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (C_in : Fin m → Fin T),
      L * R = A →
        DPTheory.Paper09.IsCausal L id C_in →
          DPTheory.Paper09.qrank L id C_in ≤ s → c ≤ DPTheory.Paper09.costFrob L R) →
    c ≤ DPTheory.Paper09.gammaFState s A
```

### `DPTheory.Paper09.gamma2_le_gamma2State` (`theorem`, L1577)

```lean
theorem DPTheory.Paper09.gamma2_le_gamma2State :
∀ {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ),
  DPTheory.Paper09.gamma2 A ≤ DPTheory.Paper09.gamma2State s A
```

### `DPTheory.Paper09.gammaF_le_gammaFState` (`theorem`, L1581)

```lean
theorem DPTheory.Paper09.gammaF_le_gammaFState :
∀ {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ),
  DPTheory.Paper09.gammaF A ≤ DPTheory.Paper09.gammaFState s A
```

### `DPTheory.Paper09.gammaFState_le_gamma2State` (`theorem`, L1585)

```lean
theorem DPTheory.Paper09.gammaFState_le_gamma2State :
∀ {T : ℕ},
  0 < T →
    ∀ (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ),
      DPTheory.Paper09.gammaFState s A ≤ DPTheory.Paper09.gamma2State s A
```

### `DPTheory.Paper09.singularValues_nonneg` (`theorem`, L1613)

```lean
theorem DPTheory.Paper09.singularValues_nonneg :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] [inst_2 : DecidableEq m]
  (M : Matrix m n ℝ) (k : Fin (Fintype.card m)), 0 ≤ DPTheory.Paper09.singularValues M k
```

### `DPTheory.Paper09.singularValues_antitone` (`theorem`, L1618)

```lean
theorem DPTheory.Paper09.singularValues_antitone :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] [inst_2 : DecidableEq m]
  (M : Matrix m n ℝ), Antitone (DPTheory.Paper09.singularValues M)
```

### `DPTheory.Paper09.singularValues_sq` (`theorem`, L1624)

```lean
theorem DPTheory.Paper09.singularValues_sq :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] [inst_2 : DecidableEq m]
  (M : Matrix m n ℝ) (k : Fin (Fintype.card m)),
  DPTheory.Paper09.singularValues M k ^ 2 = ⋯.eigenvalues₀ k
```

### `DPTheory.Paper09.sum_antitone_weighted_ge_tail` (`theorem`, L1636)

```lean
theorem DPTheory.Paper09.sum_antitone_weighted_ge_tail :
∀ {N : ℕ} (α d : Fin N → ℝ) (s : ℕ),
  Antitone α →
    (∀ (k : Fin N), 0 ≤ α k) →
      (∀ (k : Fin N), 0 ≤ d k) →
        (∀ (k : Fin N), d k ≤ 1) →
          ∑ k, (1 - d k) ≤ ↑s → (∑ k, if s ≤ ↑k then α k else 0) ≤ ∑ k, α k * d k
```

### `DPTheory.Paper09.exists_orthProj_annihilator` (`theorem`, L1701)

```lean
theorem DPTheory.Paper09.exists_orthProj_annihilator :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [Fintype n] [inst_2 : DecidableEq m]
  (E : Matrix m n ℝ), ∃ Q, Q.transpose * Q = 1 ∧ (1 - Q * Q.transpose) * E = 0
```

### `DPTheory.Paper09.projection_tail_bounds` (`theorem`, L1767)

```lean
theorem DPTheory.Paper09.projection_tail_bounds :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] [inst_2 : DecidableEq m]
  (M E : Matrix m n ℝ) {s : ℕ},
  E.rank ≤ s →
    DPTheory.Paper09.tailSingularSqSum M s ≤ DPTheory.Paper09.frobNormSq (M - E) ∧
      ∃ W,
        DPTheory.Paper09.OpNormLe W 1 ∧
          DPTheory.Paper09.frobInner E W = 0 ∧
            DPTheory.Paper09.tailSingularSum M s ≤ DPTheory.Paper09.frobInner M W
```

### `DPTheory.Paper09.eckart_young_frob` (`theorem`, L2168)

```lean
theorem DPTheory.Paper09.eckart_young_frob :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] [inst_2 : DecidableEq m]
  (M E : Matrix m n ℝ) {s : ℕ},
  E.rank ≤ s → DPTheory.Paper09.tailSingularSqSum M s ≤ DPTheory.Paper09.frobNormSq (M - E)
```

### `DPTheory.Paper09.per_block_tail_nuclear_bound` (`theorem`, L2175)

```lean
theorem DPTheory.Paper09.per_block_tail_nuclear_bound :
∀ {m : Type u_1} {r : Type u_2} {n : Type u_3} [inst : Fintype m] [inst_1 : Fintype r]
  [inst_2 : Fintype n] [inst_3 : DecidableEq m] (M E Δ : Matrix m n ℝ) (U : Matrix m r ℝ)
  (V : Matrix r n ℝ) {s : ℕ},
  E.rank ≤ s →
    M = E + U * V + Δ →
      DPTheory.Paper09.tailSingularSum M s ≤
        DPTheory.Paper09.frobNorm U * DPTheory.Paper09.frobNorm V +
          √↑(Fintype.card m) * DPTheory.Paper09.frobNorm Δ
```

### `DPTheory.Paper09.block_hankel_master_bound` (`theorem`, L2203)

```lean
theorem DPTheory.Paper09.block_hankel_master_bound :
∀ {T m B s : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) (I : Fin B → Finset (Fin T)),
  (∀ (b : Fin B), (I b).Nonempty) →
    (∀ (b₁ b₂ : Fin B), b₁ < b₂ → ∀ i₁ ∈ I b₁, ∀ i₂ ∈ I b₂, i₁ < i₂) →
      ∀ (J : Finset (Fin T)) (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T),
        DPTheory.Paper09.IsCausal L id C_in →
          DPTheory.Paper09.qrank L id C_in ≤ s →
            ∀ (R : Matrix (Fin m) (Fin T) ℝ),
              have Δ := A - L * R;
              have I_all := Finset.univ.biUnion I;
              ∑ b, DPTheory.Paper09.tailSingularSum (A.submatrix Subtype.val Subtype.val) s ≤
                DPTheory.Paper09.frobNorm (L.submatrix Subtype.val id) *
                    DPTheory.Paper09.frobNorm (R.submatrix id Subtype.val) +
                  √↑I_all.card * DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val)
```

### `DPTheory.Paper09.theorem2_block_hankel_inf` (`theorem`, L2440)

```lean
theorem DPTheory.Paper09.theorem2_block_hankel_inf :
∀ {T m B s : ℕ},
  0 < B →
    ∀ (A : Matrix (Fin T) (Fin T) ℝ) (I : Fin B → Finset (Fin T)),
      (∀ (b : Fin B), (I b).Nonempty) →
        (∀ (b₁ b₂ : Fin B), b₁ < b₂ → ∀ i₁ ∈ I b₁, ∀ i₂ ∈ I b₂, i₁ < i₂) →
          ∀ (J : Finset (Fin T)),
            J.Nonempty →
              ∀ (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T),
                DPTheory.Paper09.IsCausal L id C_in →
                  DPTheory.Paper09.qrank L id C_in ≤ s →
                    ∀ (R : Matrix (Fin m) (Fin T) ℝ) {σ_priv : ℝ},
                      0 < σ_priv →
                        have Δ := A - L * R;
                        have I_all := Finset.univ.biUnion I;
                        have tailSum :=
                          ∑ b,
                            DPTheory.Paper09.tailSingularSum (A.submatrix Subtype.val Subtype.val)
                              s;
                        min 1 σ_priv * (tailSum / √(↑I_all.card * ↑J.card)) ≤
                          σ_priv * DPTheory.Paper09.costInf L R +
                            1 / √↑J.card *
                              DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val)
```

### `DPTheory.Paper09.theorem2_block_hankel_frob` (`theorem`, L2553)

```lean
theorem DPTheory.Paper09.theorem2_block_hankel_frob :
∀ {T m B s : ℕ},
  0 < T →
    ∀ (A : Matrix (Fin T) (Fin T) ℝ) (I : Fin B → Finset (Fin T)),
      (∀ (b : Fin B), (I b).Nonempty) →
        (∀ (b₁ b₂ : Fin B), b₁ < b₂ → ∀ i₁ ∈ I b₁, ∀ i₂ ∈ I b₂, i₁ < i₂) →
          ∀ (J : Finset (Fin T)),
            J.Nonempty →
              ∀ (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T),
                DPTheory.Paper09.IsCausal L id C_in →
                  DPTheory.Paper09.qrank L id C_in ≤ s →
                    ∀ (R : Matrix (Fin m) (Fin T) ℝ) {σ_priv : ℝ},
                      0 < σ_priv →
                        have Δ := A - L * R;
                        have I_all := Finset.univ.biUnion I;
                        have tailSum :=
                          ∑ b,
                            DPTheory.Paper09.tailSingularSum (A.submatrix Subtype.val Subtype.val)
                              s;
                        min 1 σ_priv * (tailSum / √(↑T * ↑J.card)) ≤
                          σ_priv * DPTheory.Paper09.costFrob L R +
                            √(↑I_all.card / (↑T * ↑J.card)) *
                              DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val)
```

### `DPTheory.Paper09.theorem2_block_hankel_moreover` (`theorem`, L2655)

```lean
theorem DPTheory.Paper09.theorem2_block_hankel_moreover :
∀ {T : ℕ} (Δ : Matrix (Fin T) (Fin T) ℝ) (I_all J : Finset (Fin T)),
  J.Nonempty →
    1 / √↑J.card * DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val) ≤
        DPTheory.Paper09.normOneToTwo Δ ∧
      (I_all.card ≤ J.card →
          1 / √↑J.card * DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val) ≤
            DPTheory.Paper09.normInfToInf Δ) ∧
        (I_all.card ≤ J.card →
          ∀ (B_bin : ℝ),
            0 ≤ B_bin →
              (∀ (x : Fin T → ℝ),
                  (∀ (j : Fin T), x j = 0 ∨ x j = 1) → ∀ (i : Fin T), |Δ.mulVec x i| ≤ B_bin) →
                1 / √↑J.card * DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val) ≤
                  2 * B_bin)
```

### `DPTheory.Paper09.theorem2_block_hankel_minStateDim` (`theorem`, L2694)

```lean
theorem DPTheory.Paper09.theorem2_block_hankel_minStateDim :
∀ {T m B s : ℕ},
  0 < T →
    0 < B →
      ∀ (A : Matrix (Fin T) (Fin T) ℝ) (I : Fin B → Finset (Fin T)),
        (∀ (b : Fin B), (I b).Nonempty) →
          (∀ (b₁ b₂ : Fin B), b₁ < b₂ → ∀ i₁ ∈ I b₁, ∀ i₂ ∈ I b₂, i₁ < i₂) →
            ∀ (J : Finset (Fin T)),
              J.Nonempty →
                ∀ (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T),
                  DPTheory.Paper09.IsCausal L id C_in →
                    DPTheory.Paper09.minStateDim L id C_in ≤ s →
                      ∀ (R : Matrix (Fin m) (Fin T) ℝ) {σ_priv : ℝ},
                        0 < σ_priv →
                          have Δ := A - L * R;
                          have I_all := Finset.univ.biUnion I;
                          have tailSum :=
                            ∑ b,
                              DPTheory.Paper09.tailSingularSum (A.submatrix Subtype.val Subtype.val)
                                s;
                          min 1 σ_priv * (tailSum / √(↑I_all.card * ↑J.card)) ≤
                              σ_priv * DPTheory.Paper09.costInf L R +
                                1 / √↑J.card *
                                  DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val) ∧
                            min 1 σ_priv * (tailSum / √(↑T * ↑J.card)) ≤
                              σ_priv * DPTheory.Paper09.costFrob L R +
                                √(↑I_all.card / (↑T * ↑J.card)) *
                                  DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val)
```

### `DPTheory.Paper09.tailSingularSum_of_mul_transpose_eq_smul_one` (`theorem`, L2722)

```lean
theorem DPTheory.Paper09.tailSingularSum_of_mul_transpose_eq_smul_one :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] [inst_2 : DecidableEq m]
  (M : Matrix m n ℝ) {c : ℝ},
  0 ≤ c →
    M * M.transpose = c • 1 →
      ∀ (s : ℕ), DPTheory.Paper09.tailSingularSum M s = ↑(Fintype.card m - s) * √c
```

### `DPTheory.Paper09.theorem3_interleaved_toeplitz` (`theorem`, L2778)

```lean
theorem DPTheory.Paper09.theorem3_interleaved_toeplitz :
∀ {T m r s : ℕ},
  0 < r →
    0 < T / (2 * r) →
      ∀ (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T),
        DPTheory.Paper09.IsCausal L id C_in →
          DPTheory.Paper09.qrank L id C_in ≤ s →
            ∀ (R : Matrix (Fin m) (Fin T) ℝ) {σ_priv : ℝ},
              0 < σ_priv →
                have A := DPTheory.Paper09.interleavedPrefixSum T r;
                have Δ := A - L * R;
                have B := T / (2 * r);
                have T₀ := 2 * B * r;
                have bias :=
                  min (DPTheory.Paper09.normOneToTwo Δ) (DPTheory.Paper09.normInfToInf Δ);
                min 1 σ_priv * max 0 (1 - ↑s / ↑r) * √(↑T₀ / (2 * ↑r)) ≤
                    σ_priv * DPTheory.Paper09.costInf L R + bias ∧
                  √(↑T₀ / ↑T) * (min 1 σ_priv / √2) * max 0 (1 - ↑s / ↑r) * √(↑T₀ / (2 * ↑r)) ≤
                    σ_priv * DPTheory.Paper09.costFrob L R + √(↑T₀ / (2 * ↑T)) * bias
```

### `DPTheory.Paper09.centralBinomCoeff_nonneg` (`theorem`, L3111)

```lean
theorem DPTheory.Paper09.centralBinomCoeff_nonneg :
∀ (k : ℕ), 0 ≤ DPTheory.Paper09.centralBinomCoeff k
```

### `DPTheory.Paper09.centralBinomCoeff_sq_le` (`theorem`, L3118)

```lean
theorem DPTheory.Paper09.centralBinomCoeff_sq_le :
∀ (k : ℕ),
  DPTheory.Paper09.centralBinomCoeff k ^ 2 ≤ 1 / ↑(3 * k + 1) ∧
    DPTheory.Paper09.centralBinomCoeff k ^ 2 ≤ 1 / ↑(2 * k + 1)
```

### `DPTheory.Paper09.centralBinomCoeff_conv` (`theorem`, L3150)

```lean
theorem DPTheory.Paper09.centralBinomCoeff_conv :
∀ (n : ℕ),
  ∑ k ∈ Finset.range (n + 1),
      DPTheory.Paper09.centralBinomCoeff k * DPTheory.Paper09.centralBinomCoeff (n - k) =
    1
```

### `DPTheory.Paper09.sum_centralBinomCoeff_sq_le_log` (`theorem`, L3253)

```lean
theorem DPTheory.Paper09.sum_centralBinomCoeff_sq_le_log :
∀ {n : ℕ},
  1 ≤ n → ∑ k ∈ Finset.range n, DPTheory.Paper09.centralBinomCoeff k ^ 2 ≤ 1 + 1 / 2 * Real.log ↑n
```

### `DPTheory.Paper09.prefixSumSqrt_mul_self` (`theorem`, L3288)

```lean
theorem DPTheory.Paper09.prefixSumSqrt_mul_self :
∀ (T : ℕ),
  DPTheory.Paper09.prefixSumSqrt T * DPTheory.Paper09.prefixSumSqrt T = DPTheory.Paper09.prefixSum T
```

### `DPTheory.Paper09.interleavedSqrt_mul_self` (`theorem`, L3345)

```lean
theorem DPTheory.Paper09.interleavedSqrt_mul_self :
∀ {T r : ℕ},
  0 < r →
    DPTheory.Paper09.interleavedSqrt T r * DPTheory.Paper09.interleavedSqrt T r =
      DPTheory.Paper09.interleavedPrefixSum T r
```

### `DPTheory.Paper09.theorem3_interleaved_unconstrained_upper` (`theorem`, L3441)

```lean
theorem DPTheory.Paper09.theorem3_interleaved_unconstrained_upper :
∀ {T r : ℕ},
  0 < T →
    0 < r →
      have n := (T - 1) / r + 1;
      DPTheory.Paper09.gammaF (DPTheory.Paper09.interleavedPrefixSum T r) ≤
          DPTheory.Paper09.gamma2 (DPTheory.Paper09.interleavedPrefixSum T r) ∧
        DPTheory.Paper09.gamma2 (DPTheory.Paper09.interleavedPrefixSum T r) ≤
            DPTheory.Paper09.costInf (DPTheory.Paper09.interleavedSqrt T r)
              (DPTheory.Paper09.interleavedSqrt T r) ∧
          DPTheory.Paper09.costInf (DPTheory.Paper09.interleavedSqrt T r)
              (DPTheory.Paper09.interleavedSqrt T r) ≤
            1 + 1 / 2 * Real.log ↑n
```

### `DPTheory.Paper09.theorem3_full_separation` (`theorem`, L3557)

```lean
theorem DPTheory.Paper09.theorem3_full_separation :
∀ {T r s : ℕ},
  0 < r →
    0 < T / (2 * r) →
      have A := DPTheory.Paper09.interleavedPrefixSum T r;
      have T₀ := 2 * (T / (2 * r)) * r;
      DPTheory.Paper09.gammaF A ≤ DPTheory.Paper09.gamma2 A ∧
        DPTheory.Paper09.gamma2 A ≤ 1 + 1 / 2 * Real.log ↑((T - 1) / r + 1) ∧
          max 0 (1 - ↑s / ↑r) * √(↑T₀ / (2 * ↑r)) ≤ DPTheory.Paper09.gamma2State s A ∧
            √(↑T₀ / ↑T) * (1 / √2) * max 0 (1 - ↑s / ↑r) * √(↑T₀ / (2 * ↑r)) ≤
              DPTheory.Paper09.gammaFState s A
```

### `DPTheory.Paper09.theorem3_corollary_r_eq_2s` (`theorem`, L3617)

```lean
theorem DPTheory.Paper09.theorem3_corollary_r_eq_2s :
∀ {T s : ℕ},
  1 ≤ s →
    8 * s ≤ T →
      have A := DPTheory.Paper09.interleavedPrefixSum T (2 * s);
      DPTheory.Paper09.gamma2 A ≤ 1 + 1 / 2 * Real.log ↑((T - 1) / (2 * s) + 1) ∧
        1 / (4 * √2) * √(↑T / ↑s) ≤ DPTheory.Paper09.gamma2State s A ∧
          1 / (8 * √2) * √(↑T / ↑s) ≤ DPTheory.Paper09.gammaFState s A
```

### `DPTheory.Paper09.theorem3_corollary_single_matrix` (`theorem`, L3709)

```lean
theorem DPTheory.Paper09.theorem3_corollary_single_matrix :
∀ {T : ℕ},
  1 ≤ ⌊2 ^ √(Real.log ↑T / Real.log 2)⌋₊ →
    4 * ⌊2 ^ √(Real.log ↑T / Real.log 2)⌋₊ ≤ T →
      have r := ⌊2 ^ √(Real.log ↑T / Real.log 2)⌋₊;
      have A := DPTheory.Paper09.interleavedPrefixSum T r;
      DPTheory.Paper09.gamma2 A ≤ 1 + 1 / 2 * Real.log ↑T ∧
        ∀ (s : ℕ),
          2 * s ≤ r →
            1 / 4 * √(↑T / ↑r) ≤ DPTheory.Paper09.gamma2State s A ∧
              1 / 8 * √(↑T / ↑r) ≤ DPTheory.Paper09.gammaFState s A
```

### `DPTheory.Paper09.theorem3_interleaved_toeplitz_minStateDim` (`theorem`, L3799)

```lean
theorem DPTheory.Paper09.theorem3_interleaved_toeplitz_minStateDim :
∀ {T m r s : ℕ},
  0 < r →
    0 < T / (2 * r) →
      ∀ (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T),
        DPTheory.Paper09.IsCausal L id C_in →
          DPTheory.Paper09.minStateDim L id C_in ≤ s →
            ∀ (R : Matrix (Fin m) (Fin T) ℝ) {σ_priv : ℝ},
              0 < σ_priv →
                ∀ {B_bin : ℝ},
                  0 ≤ B_bin →
                    (∀ (x : Fin T → ℝ),
                        (∀ (j : Fin T), x j = 0 ∨ x j = 1) →
                          ∀ (i : Fin T),
                            |(DPTheory.Paper09.interleavedPrefixSum T r - L * R).mulVec x i| ≤
                              B_bin) →
                      have A := DPTheory.Paper09.interleavedPrefixSum T r;
                      have Δ := A - L * R;
                      have T₀ := 2 * (T / (2 * r)) * r;
                      have bias_bin := min (DPTheory.Paper09.normOneToTwo Δ) (2 * B_bin);
                      min 1 σ_priv * max 0 (1 - ↑s / ↑r) * √(↑T₀ / (2 * ↑r)) ≤
                          σ_priv * DPTheory.Paper09.costInf L R + bias_bin ∧
                        √(↑T₀ / ↑T) * (min 1 σ_priv / √2) * max 0 (1 - ↑s / ↑r) *
                            √(↑T₀ / (2 * ↑r)) ≤
                          σ_priv * DPTheory.Paper09.costFrob L R + √(↑T₀ / (2 * ↑T)) * bias_bin
```

### `DPTheory.Paper09.theorem6_part1_block_exact_and_lower` (`theorem`, L3841)

```lean
theorem DPTheory.Paper09.theorem6_part1_block_exact_and_lower :
∀ {B r s : ℕ},
  0 < B →
    0 < r →
      have A := DPTheory.Paper09.blockLowerTri B r;
      DPTheory.Paper09.gamma2 A = 1 ∧
        DPTheory.Paper09.gammaF A = 1 / √2 ∧
          max 0 (1 - ↑s / ↑r) * √↑B ≤ DPTheory.Paper09.gamma2State s A ∧
            1 / √2 * max 0 (1 - ↑s / ↑r) * √↑B ≤ DPTheory.Paper09.gammaFState s A
```

### `DPTheory.Paper09.lemma_C1_slidingWindow_cut_rank_one` (`theorem`, L4267)

```lean
theorem DPTheory.Paper09.lemma_C1_slidingWindow_cut_rank_one :
∀ (T : ℕ) (k : Fin (T + 1)),
  DPTheory.Paper09.hankelRank (DPTheory.Paper09.slidingWindow T 1) id id k = 0
```

### `DPTheory.Paper09.lemma_C1_slidingWindow_cut_rank` (`theorem`, L4280)

```lean
theorem DPTheory.Paper09.lemma_C1_slidingWindow_cut_rank :
∀ {T w : ℕ},
  2 ≤ w →
    w ≤ T →
      ∀ (k : Fin (T + 1)),
        1 ≤ ↑k →
          ↑k ≤ T - 1 →
            DPTheory.Paper09.hankelRank (DPTheory.Paper09.slidingWindow T w) id id k =
              min (min (↑k) (T - ↑k)) (min (w - 1) (T - w + 1))
```

### `DPTheory.Paper09.lemma_C1_slidingWindow_qrank` (`theorem`, L4395)

```lean
theorem DPTheory.Paper09.lemma_C1_slidingWindow_qrank :
∀ {T w : ℕ},
  2 ≤ T →
    1 ≤ w →
      w ≤ T →
        DPTheory.Paper09.qrank (DPTheory.Paper09.slidingWindow T w) id id =
          if w = 1 then 0 else min (w - 1) (T - w + 1)
```

### `DPTheory.Paper09.lemma_C1_slidingWindow_qrank_eq_pred_iff` (`theorem`, L4436)

```lean
theorem DPTheory.Paper09.lemma_C1_slidingWindow_qrank_eq_pred_iff :
∀ {T w : ℕ},
  2 ≤ T →
    1 ≤ w →
      w ≤ T →
        (DPTheory.Paper09.qrank (DPTheory.Paper09.slidingWindow T w) id id = w - 1 ↔ w ≤ T / 2 + 1)
```

### `DPTheory.Paper09.lemma_C1_slidingWindow_8_8` (`theorem`, L4444)

```lean
theorem DPTheory.Paper09.lemma_C1_slidingWindow_8_8 :
DPTheory.Paper09.qrank (DPTheory.Paper09.slidingWindow 8 8) id id = 1
```

### `DPTheory.Paper09.lemma_C1_slidingWindow_8_5` (`theorem`, L4451)

```lean
theorem DPTheory.Paper09.lemma_C1_slidingWindow_8_5 :
DPTheory.Paper09.qrank (DPTheory.Paper09.slidingWindow 8 5) id id = 4
```

### `DPTheory.Paper09.qrank_square_le_half` (`theorem`, L4457)

```lean
theorem DPTheory.Paper09.qrank_square_le_half :
∀ {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ), DPTheory.Paper09.qrank A id id ≤ T / 2
```

### `DPTheory.Paper09.qrank_prefixSum` (`theorem`, L4498)

```lean
theorem DPTheory.Paper09.qrank_prefixSum :
∀ {T : ℕ}, 2 ≤ T → DPTheory.Paper09.qrank (DPTheory.Paper09.prefixSum T) id id = 1
```

### `DPTheory.Paper09.theorem7_banded_qrank_le` (`theorem`, L4511)

```lean
theorem DPTheory.Paper09.theorem7_banded_qrank_le :
∀ {T b : ℕ},
  1 ≤ b →
    ∀ (L : Matrix (Fin T) (Fin T) ℝ),
      DPTheory.Paper09.IsBandedLower b L → DPTheory.Paper09.qrank L id id ≤ b - 1
```

### `DPTheory.Paper09.theorem7_banded_strict_subset_mode2` (`theorem`, L4583)

```lean
theorem DPTheory.Paper09.theorem7_banded_strict_subset_mode2 :
∀ {T b : ℕ},
  2 ≤ b →
    b < T →
      DPTheory.Paper09.IsCausal (DPTheory.Paper09.prefixSum T) id id ∧
        DPTheory.Paper09.qrank (DPTheory.Paper09.prefixSum T) id id ≤ b - 1 ∧
          ¬DPTheory.Paper09.IsBandedLower b (DPTheory.Paper09.prefixSum T)
```

### `DPTheory.Paper09.theorem7_mode1_vs_mode2_feasibility` (`theorem`, L4602)

```lean
theorem DPTheory.Paper09.theorem7_mode1_vs_mode2_feasibility :
∀ {T s : ℕ},
  4 * s + 2 ≤ T →
    have W := DPTheory.Paper09.slidingWindow T (2 * s + 2);
    (∀ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
        (C_mid : Fin m → Fin T),
        L * R = W →
          DPTheory.Paper09.qrank L id C_mid ≤ s → DPTheory.Paper09.qrank R C_mid id ≤ s → False) ∧
      DPTheory.Paper09.IsCausal 1 id id ∧ DPTheory.Paper09.qrank 1 id id ≤ s ∧ 1 * W = W
```

### `DPTheory.Paper09.theorem7_mode1_vs_mode2_causal_classes` (`theorem`, L4641)

```lean
theorem DPTheory.Paper09.theorem7_mode1_vs_mode2_causal_classes :
∀ {T s : ℕ},
  2 * s + 2 ≤ T →
    have W := DPTheory.Paper09.slidingWindow T (s + 2);
    DPTheory.Paper09.IsCausal W id id ∧
      DPTheory.Paper09.qrank 1 id id = 0 ∧ DPTheory.Paper09.qrank W id id = s + 1
```

### `DPTheory.Paper09.theorem7_banded_non_inclusion` (`theorem`, L4669)

```lean
theorem DPTheory.Paper09.theorem7_banded_non_inclusion :
∀ {T w : ℕ},
  2 ≤ w →
    w ≤ T / 2 + 1 →
      have W := DPTheory.Paper09.slidingWindow T w;
      DPTheory.Paper09.IsBandedLower 1 1 ∧
        1 * W = W ∧
          W * 1 = W ∧ DPTheory.Paper09.qrank 1 id id = 0 ∧ DPTheory.Paper09.qrank W id id = w - 1
```

### `DPTheory.Paper09.theorem7_mode2_strict_subset_unconstrained_zero` (`theorem`, L4692)

```lean
theorem DPTheory.Paper09.theorem7_mode2_strict_subset_unconstrained_zero :
∀ {T : ℕ},
  2 ≤ T →
    √↑T ≤ DPTheory.Paper09.gamma2State 0 (DPTheory.Paper09.prefixSum T) ∧
      DPTheory.Paper09.gamma2 (DPTheory.Paper09.prefixSum T) < √↑T
```

### `DPTheory.Paper09.theorem7_mimo_siso_operator_strictness` (`theorem`, L4875)

```lean
theorem DPTheory.Paper09.theorem7_mimo_siso_operator_strictness :
∀ {T s : ℕ},
  s + 2 ≤ T →
    (∃ L C_in,
        DPTheory.Paper09.IsCausal L id C_in ∧ DPTheory.Paper09.minStateDim L id C_in = s + 1) ∧
      (2 * s + 2 ≤ T →
        DPTheory.Paper09.IsCausal (DPTheory.Paper09.slidingWindow T (s + 2)) id id ∧
          DPTheory.Paper09.minStateDim (DPTheory.Paper09.slidingWindow T (s + 2)) id id = s + 1)
```

### `DPTheory.Paper09.theorem7_conditional_mode1_embedding` (`theorem`, L4931)

```lean
theorem DPTheory.Paper09.theorem7_conditional_mode1_embedding :
∀ {T b : ℕ},
  1 ≤ b →
    ∀ {L L_inv R A : Matrix (Fin T) (Fin T) ℝ},
      DPTheory.Paper09.IsBandedLower b L →
        L * L_inv = 1 →
          L_inv * L = 1 →
            L * R = A → DPTheory.Paper09.qrank R id id ≤ b - 1 + DPTheory.Paper09.qrank A id id
```

### `DPTheory.Paper09.theorem7_conditional_mode1_embedding_R` (`theorem`, L4951)

```lean
theorem DPTheory.Paper09.theorem7_conditional_mode1_embedding_R :
∀ {T b : ℕ},
  1 ≤ b →
    ∀ {L R R_inv A : Matrix (Fin T) (Fin T) ℝ},
      DPTheory.Paper09.IsBandedLower b R →
        R * R_inv = 1 →
          R_inv * R = 1 →
            L * R = A → DPTheory.Paper09.qrank L id id ≤ b - 1 + DPTheory.Paper09.qrank A id id
```

### `DPTheory.Paper09.theorem7_partA_bandedL` (`theorem`, L4971)

```lean
theorem DPTheory.Paper09.theorem7_partA_bandedL :
∀ {T b : ℕ},
  1 ≤ b →
    b ≤ T →
      ∀ {L R : Matrix (Fin T) (Fin T) ℝ},
        DPTheory.Paper09.IsBandedLower b L →
          L * R = DPTheory.Paper09.prefixSum T →
            √↑(T / b) ≤ DPTheory.Paper09.costInf L R ∧
              (1 - ↑(b - 1) / ↑T) * √(↑T / ↑b) ≤ DPTheory.Paper09.costFrob L R
```

### `DPTheory.Paper09.theorem7_partA_bandedR` (`theorem`, L5162)

```lean
theorem DPTheory.Paper09.theorem7_partA_bandedR :
∀ {T b : ℕ},
  1 ≤ b →
    b ≤ T →
      ∀ {L R : Matrix (Fin T) (Fin T) ℝ},
        DPTheory.Paper09.IsBandedLower b R →
          L * R = DPTheory.Paper09.prefixSum T →
            √↑(T / b) ≤ DPTheory.Paper09.costInf L R ∧
              1 / √2 * (1 - ↑(b - 1) / ↑T) * √(↑T / ↑b) ≤ DPTheory.Paper09.costFrob L R
```

### `DPTheory.Paper09.matrix_mul_eq_one_comm` (`theorem`, L5355)

```lean
theorem DPTheory.Paper09.matrix_mul_eq_one_comm :
∀ {n : Type u_1} [inst : Fintype n] [inst_1 : DecidableEq n] {A B : Matrix n n ℝ},
  A * B = 1 → B * A = 1
```

### `DPTheory.Paper09.theorem7_partB_mode1_bias_barrier` (`theorem`, L5382)

```lean
theorem DPTheory.Paper09.theorem7_partB_mode1_bias_barrier :
∀ {T m w s_tot : ℕ},
  2 ≤ w →
    2 * w ≤ T →
      2 * s_tot ≤ w - 1 →
        ∀ (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (C_mid : Fin m → Fin T),
          DPTheory.Paper09.qrank L id C_mid + DPTheory.Paper09.qrank R C_mid id ≤ s_tot →
            have Δ := DPTheory.Paper09.slidingWindow T w - L * R;
            1 / (Real.pi * √2) * √(↑(w - 1) / ↑(s_tot + 1)) ≤
              min (DPTheory.Paper09.normOneToTwo Δ) (DPTheory.Paper09.normInfToInf Δ)
```

### `DPTheory.Paper09.theorem7_partB_mode1_bias_barrier_minStateDim` (`theorem`, L6018)

```lean
theorem DPTheory.Paper09.theorem7_partB_mode1_bias_barrier_minStateDim :
∀ {T m w s_tot : ℕ},
  2 ≤ w →
    2 * w ≤ T →
      2 * s_tot ≤ w - 1 →
        ∀ (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (C_mid : Fin m → Fin T),
          DPTheory.Paper09.IsCausal L id C_mid →
            DPTheory.Paper09.IsCausal R C_mid id →
              DPTheory.Paper09.minStateDim L id C_mid + DPTheory.Paper09.minStateDim R C_mid id ≤
                  s_tot →
                have Δ := DPTheory.Paper09.slidingWindow T w - L * R;
                1 / (Real.pi * √2) * √(↑(w - 1) / ↑(s_tot + 1)) ≤
                  min (DPTheory.Paper09.normOneToTwo Δ) (DPTheory.Paper09.normInfToInf Δ)
```

### `DPTheory.Paper09.intervalIntegrable_finset_sum_complex` (`theorem`, L6047)

```lean
theorem DPTheory.Paper09.intervalIntegrable_finset_sum_complex :
∀ {ι : Type u_1} (s : Finset ι) (f : ι → ℝ → ℂ) {a b : ℝ},
  (∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) →
    IntervalIntegrable (fun θ => ∑ i ∈ s, f i θ) MeasureTheory.volume a b
```

### `DPTheory.Paper09.intervalIntegral_finset_sum_complex` (`theorem`, L6059)

```lean
theorem DPTheory.Paper09.intervalIntegral_finset_sum_complex :
∀ {ι : Type u_1} (s : Finset ι) (f : ι → ℝ → ℂ) {a b : ℝ},
  (∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) →
    ∫ (θ : ℝ) in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ (θ : ℝ) in a..b, f i θ
```

### `DPTheory.Paper09.integral_exp_int_mul_I` (`theorem`, L6072)

```lean
theorem DPTheory.Paper09.integral_exp_int_mul_I :
∀ (k : ℤ),
  ∫ (θ : ℝ) in 0..2 * Real.pi, Complex.exp (Complex.I * ↑k * ↑θ) = if k = 0 then 2 * ↑Real.pi else 0
```

### `DPTheory.Paper09.hilbertWitness_fourier` (`theorem`, L6102)

```lean
theorem DPTheory.Paper09.hilbertWitness_fourier :
∀ (k : ℤ),
  1 / (2 * ↑Real.pi) *
      ∫ (θ : ℝ) in 0..2 * Real.pi,
        (1 + Complex.I * (↑Real.pi - ↑θ)) * Complex.exp (-Complex.I * ↑k * ↑θ) =
    if k = 0 then 1 else 1 / ↑k
```

### `DPTheory.Paper09.hilbertWitness_opNorm_le` (`theorem`, L6188)

```lean
theorem DPTheory.Paper09.hilbertWitness_opNorm_le :
∀ (T : ℕ), DPTheory.Paper09.OpNormLe (DPTheory.Paper09.hilbertWitness T) √(1 + Real.pi ^ 2)
```

### `DPTheory.Paper09.frobInner_lowerToeplitz_hilbertWitness_ge` (`theorem`, L6471)

```lean
theorem DPTheory.Paper09.frobInner_lowerToeplitz_hilbertWitness_ge :
∀ {T : ℕ},
  0 < T →
    ∀ (a : ℕ → ℝ),
      (∀ k < T, 0 ≤ a k) →
        (∀ (k : ℕ), k + 1 < T → a (k + 1) ≤ a k) →
          ↑T * DPTheory.Paper09.harmonicWeight T a ≤
            DPTheory.Paper09.frobInner (DPTheory.Paper09.lowerToeplitz T a)
              (DPTheory.Paper09.hilbertWitness T)
```

### `DPTheory.Paper09.theorem4_monotone_lower_bound` (`theorem`, L6702)

```lean
theorem DPTheory.Paper09.theorem4_monotone_lower_bound :
∀ {T m : ℕ},
  0 < T →
    ∀ (a : ℕ → ℝ),
      (∀ k < T, 0 ≤ a k) →
        (∀ (k : ℕ), k + 1 < T → a (k + 1) ≤ a k) →
          ∀ (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
            L * R = DPTheory.Paper09.lowerToeplitz T a →
              DPTheory.Paper09.harmonicWeight T a / √(1 + Real.pi ^ 2) ≤
                  DPTheory.Paper09.costFrob L R ∧
                DPTheory.Paper09.harmonicWeight T a / √(1 + Real.pi ^ 2) ≤
                  DPTheory.Paper09.costInf L R
```

### `DPTheory.Paper09.theorem4_prefixSum_lower_bound` (`theorem`, L6745)

```lean
theorem DPTheory.Paper09.theorem4_prefixSum_lower_bound :
∀ {T m : ℕ},
  0 < T →
    ∀ (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
      L * R = DPTheory.Paper09.prefixSum T →
        (∑ k, 1 / (↑↑k + 1)) / √(1 + Real.pi ^ 2) ≤ DPTheory.Paper09.costFrob L R ∧
          (∑ k, 1 / (↑↑k + 1)) / √(1 + Real.pi ^ 2) ≤ DPTheory.Paper09.costInf L R
```

### `DPTheory.Paper09.stieltjes_kernel_bound` (`theorem`, L6761)

```lean
theorem DPTheory.Paper09.stieltjes_kernel_bound :
∀ {T : ℕ},
  2 ≤ T →
    ∀ {lam θ : ℝ},
      0 ≤ lam →
        lam ≤ 1 →
          |θ| ≤ Real.pi →
            have γ := 1 - 1 / ↑T;
            have lamTilde := min lam γ;
            ‖∑ k, (↑lam * Complex.exp (Complex.I * ↑θ)) ^ ↑k‖ *
                ‖1 - ↑lamTilde * Complex.exp (Complex.I * ↑θ)‖ ≤
              3
```

### `DPTheory.Paper09.quadrant_inequality_sum` (`theorem`, L6933)

```lean
theorem DPTheory.Paper09.quadrant_inequality_sum :
∀ {ι : Type u_1} [inst : Fintype ι] (w : ι → ℂ),
  (∀ (j : ι), 0 ≤ (w j).re) →
    ((∀ (j : ι), 0 ≤ (w j).im) ∨ ∀ (j : ι), (w j).im ≤ 0) → ∑ j, ‖w j‖ ≤ √2 * ‖∑ j, w j‖
```

### `DPTheory.Paper09.stieltjes_envelope_domination` (`theorem`, L6971)

```lean
theorem DPTheory.Paper09.stieltjes_envelope_domination :
∀ {T M : ℕ},
  2 ≤ T →
    ∀ (c lam : Fin M → ℝ),
      (∀ (j : Fin M), 0 ≤ c j) →
        (∀ (j : Fin M), 0 ≤ lam j) →
          (∀ (j : Fin M), lam j ≤ 1) →
            ∀ {θ : ℝ},
              |θ| ≤ Real.pi →
                have γ := 1 - 1 / ↑T;
                have AT := ∑ k, ↑(∑ j, c j * lam j ^ ↑k) * Complex.exp (Complex.I * ↑↑k * ↑θ);
                have F := ∑ j, ↑(c j) / (1 - ↑(min (lam j) γ) * Complex.exp (Complex.I * ↑θ));
                ‖AT‖ ≤ 3 * √2 * ‖F‖
```

### `DPTheory.Paper09.dyadic_pole_error_bound` (`theorem`, L7076)

```lean
theorem DPTheory.Paper09.dyadic_pole_error_bound :
∀ {a b lam : ℝ} {z : ℂ},
  0 ≤ a →
    a < b →
      b < 1 →
        (1 - a) / (1 - b) ≤ √2 →
          a ≤ lam →
            lam ≤ b →
              ‖z‖ = 1 →
                have lamJ := 1 - √((1 - a) * (1 - b));
                ‖(1 - ↑lam * z)⁻¹ - (1 - ↑lamJ * z)⁻¹‖ ≤ (2 ^ (1 / 4) - 1) / ‖1 - ↑lam * z‖
```

### `DPTheory.Paper09.costInf_le_of_truncated_symbol_bounds` (`theorem`, L7174)

```lean
theorem DPTheory.Paper09.costInf_le_of_truncated_symbol_bounds :
∀ {T : ℕ} (ℓ r : ℕ → ℝ) (M : ℝ → ℝ),
  IntervalIntegrable M MeasureTheory.volume 0 (2 * Real.pi) →
    ∀ {C₀ κ_lo κ_up : ℝ},
      0 ≤ C₀ →
        0 < κ_lo →
          0 ≤ κ_up →
            (∀ θ ∈ Set.Icc 0 (2 * Real.pi),
                ‖∑ k, ↑(ℓ ↑k) * Complex.exp (Complex.I * ↑↑k * ↑θ)‖ ^ 2 ≤ κ_up ^ 2 * M θ) →
              (∀ θ ∈ Set.Icc 0 (2 * Real.pi),
                  ‖∑ k, ↑(r ↑k) * Complex.exp (Complex.I * ↑↑k * ↑θ)‖ ^ 2 ≤ (C₀ / κ_lo) ^ 2 * M θ) →
                DPTheory.Paper09.costInf (DPTheory.Paper09.lowerToeplitz T ℓ)
                    (DPTheory.Paper09.lowerToeplitz T r) ≤
                  C₀ * (κ_up / κ_lo) * (1 / (2 * Real.pi) * ∫ (θ : ℝ) in 0..2 * Real.pi, M θ)
```

### `DPTheory.Paper09.blt_minStateDim_le` (`theorem`, L7519)

```lean
theorem DPTheory.Paper09.blt_minStateDim_le :
∀ (T : ℕ) (c_inf : ℝ) {s : ℕ} (v lam : Fin s → ℝ),
  have L_T := DPTheory.Paper09.lowerToeplitz T (DPTheory.Paper09.bltImpulse c_inf v lam);
  DPTheory.Paper09.IsCausal L_T id id ∧
    DPTheory.Paper09.minStateDim L_T id id ≤ s ∧ DPTheory.Paper09.qrank L_T id id ≤ s
```

### `DPTheory.Paper09.bltSymbol_hasSum_and_summable` (`theorem`, L7536)

```lean
theorem DPTheory.Paper09.bltSymbol_hasSum_and_summable :
∀ (c_inf : ℝ) {s : ℕ} (v lam : Fin s → ℝ),
  (∀ (j : Fin s), |lam j| < 1) →
    (Summable fun n => ‖↑(DPTheory.Paper09.bltImpulse c_inf v lam n)‖) ∧
      ∀ (z : ℂ),
        ‖z‖ ≤ 1 →
          HasSum (fun n => ↑(DPTheory.Paper09.bltImpulse c_inf v lam n) * z ^ n)
            (DPTheory.Paper09.bltSymbol c_inf v lam z)
```

### `DPTheory.Paper09.bltSymbol_holomorphic_and_minPhase` (`theorem`, L7594)

```lean
theorem DPTheory.Paper09.bltSymbol_holomorphic_and_minPhase :
∀ {c_inf : ℝ},
  0 < c_inf →
    ∀ {s : ℕ} (v lam : Fin s → ℝ),
      (∀ (j : Fin s), 0 ≤ v j) →
        (∀ (j : Fin s), 0 ≤ lam j) →
          ∀ {γ : ℝ},
            γ < 1 →
              (∀ (j : Fin s), lam j ≤ γ) →
                (∃ ρ,
                    1 < ρ ∧
                      DifferentiableOn ℂ (DPTheory.Paper09.bltSymbol c_inf v lam)
                        (Metric.closedBall 0 ρ)) ∧
                  ∀ z ∈ Metric.closedBall 0 1,
                    c_inf ≤ (DPTheory.Paper09.bltSymbol c_inf v lam z).re ∧
                      DPTheory.Paper09.bltSymbol c_inf v lam z ≠ 0
```

### `DPTheory.Paper09.bessel_ineq_absConv_powerSeries` (`theorem`, L7647)

```lean
theorem DPTheory.Paper09.bessel_ineq_absConv_powerSeries :
∀ {T : ℕ} (c : ℕ → ℂ) (f : ℝ → ℂ),
  (Summable fun n => ‖c n‖) →
    (∀ (θ : ℝ), HasSum (fun n => c n * Complex.exp (Complex.I * ↑n * ↑θ)) (f θ)) →
      Continuous f ∧
        (∀ (k : ℕ),
            ∫ (θ : ℝ) in 0..2 * Real.pi, f θ * Complex.exp (-Complex.I * ↑k * ↑θ) =
              c k * (2 * ↑Real.pi)) ∧
          ∑ k, ‖c ↑k‖ ^ 2 ≤ 1 / (2 * Real.pi) * ∫ (θ : ℝ) in 0..2 * Real.pi, ‖f θ‖ ^ 2
```

### `DPTheory.Paper09.holomorphic_closedBall_powerSeries` (`theorem`, L7839)

```lean
theorem DPTheory.Paper09.holomorphic_closedBall_powerSeries :
∀ {f : ℂ → ℂ} {ρ : ℝ},
  1 < ρ →
    DifferentiableOn ℂ f (Metric.closedBall 0 ρ) →
      ∃ c, (Summable fun n => ‖c n‖) ∧ ∀ (z : ℂ), ‖z‖ ≤ 1 → HasSum (fun n => c n * z ^ n) (f z)
```

### `DPTheory.Paper09.theorem5_asymmetric_spectral_envelope` (`theorem`, L7875)

```lean
theorem DPTheory.Paper09.theorem5_asymmetric_spectral_envelope :
∀ {T : ℕ} (a ℓ : ℕ → ℝ) (L : ℂ → ℂ) {ρ : ℝ},
  1 < ρ →
    DifferentiableOn ℂ L (Metric.closedBall 0 ρ) →
      (∀ z ∈ Metric.closedBall 0 1, L z ≠ 0) →
        (Summable fun n => ‖↑(ℓ n)‖) →
          (∀ (z : ℂ), ‖z‖ ≤ 1 → HasSum (fun n => ↑(ℓ n) * z ^ n) (L z)) →
            ∀ (M : ℝ → ℝ),
              IntervalIntegrable M MeasureTheory.volume 0 (2 * Real.pi) →
                (∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ M θ) →
                  ∀ {C₀ κ_lo κ_up : ℝ},
                    0 ≤ C₀ →
                      0 < κ_lo →
                        0 ≤ κ_up →
                          (∀ θ ∈ Set.Icc 0 (2 * Real.pi),
                              ‖∑ k, ↑(a ↑k) * Complex.exp (Complex.I * ↑↑k * ↑θ)‖ ≤ C₀ * M θ) →
                            (∀ θ ∈ Set.Icc 0 (2 * Real.pi),
                                κ_lo * √(M θ) ≤ ‖L (Complex.exp (Complex.I * ↑θ))‖) →
                              (∀ θ ∈ Set.Icc 0 (2 * Real.pi),
                                  ‖L (Complex.exp (Complex.I * ↑θ))‖ ≤ κ_up * √(M θ)) →
                                ∃ r,
                                  have L_T := DPTheory.Paper09.lowerToeplitz T ℓ;
                                  have R_T := DPTheory.Paper09.lowerToeplitz T r;
                                  have A_T := DPTheory.Paper09.lowerToeplitz T a;
                                  L_T * R_T = A_T ∧
                                    (∃ L_inv,
                                        L_T * L_inv = 1 ∧ L_inv * L_T = 1 ∧ R_T = L_inv * A_T) ∧
                                      DPTheory.Paper09.minStateDim R_T id id ≤
                                          DPTheory.Paper09.minStateDim L_T id id +
                                            DPTheory.Paper09.minStateDim A_T id id ∧
                                        DPTheory.Paper09.costInf L_T R_T ≤
                                          C₀ * (κ_up / κ_lo) *
                                            (1 / (2 * Real.pi) * ∫ (θ : ℝ) in 0..2 * Real.pi, M θ)
```

### `DPTheory.Paper09.isCompletelyMonotone_nonneg_antitone` (`theorem`, L8327)

```lean
theorem DPTheory.Paper09.isCompletelyMonotone_nonneg_antitone :
∀ {T : ℕ} {a : ℕ → ℝ},
  DPTheory.Paper09.IsCompletelyMonotone T a →
    (∀ k < T, 0 ≤ a k) ∧ ∀ (k : ℕ), k + 1 < T → a (k + 1) ≤ a k
```

### `DPTheory.Paper09.isCompletelyMonotone_expDecay` (`theorem`, L8343)

```lean
theorem DPTheory.Paper09.isCompletelyMonotone_expDecay :
∀ (T : ℕ) {β : ℝ}, 0 ≤ β → β ≤ 1 → DPTheory.Paper09.IsCompletelyMonotone T fun k => β ^ k
```

### `DPTheory.Paper09.isCompletelyMonotone_prefixSum` (`theorem`, L8355)

```lean
theorem DPTheory.Paper09.isCompletelyMonotone_prefixSum :
∀ (T : ℕ), DPTheory.Paper09.IsCompletelyMonotone T fun x => 1
```

### `DPTheory.Paper09.isCompletelyMonotone_finite_mixture` (`theorem`, L8359)

```lean
theorem DPTheory.Paper09.isCompletelyMonotone_finite_mixture :
∀ (T M : ℕ) (c lam : Fin M → ℝ),
  (∀ (j : Fin M), 0 ≤ c j) →
    (∀ (j : Fin M), 0 ≤ lam j) →
      (∀ (j : Fin M), lam j ≤ 1) →
        DPTheory.Paper09.IsCompletelyMonotone T fun k => ∑ j, c j * lam j ^ k
```

### `DPTheory.Paper09.single_pole_L1_le` (`theorem`, L8398)

```lean
theorem DPTheory.Paper09.single_pole_L1_le :
∀ {T : ℕ},
  2 ≤ T →
    ∀ {lam : ℝ},
      0 ≤ lam →
        lam ≤ 1 →
          have γ := 1 - 1 / ↑T;
          have r := min lam γ;
          1 / (2 * Real.pi) *
              ∫ (θ : ℝ) in 0..2 * Real.pi, ‖1 - ↑r * Complex.exp (Complex.I * ↑θ)‖⁻¹ ≤
            Real.exp 1 / (Real.exp 1 - 1) * ∑ m, lam ^ ↑m / (↑↑m + 1)
```

### `DPTheory.Paper09.norm_one_sub_mul_exp_equiv` (`theorem`, L8711)

```lean
theorem DPTheory.Paper09.norm_one_sub_mul_exp_equiv :
∀ {r θ : ℝ},
  0 ≤ r →
    r ≤ 1 →
      |θ| ≤ Real.pi →
        1 / 9 * (1 - r + |θ|) ≤ ‖1 - ↑r * Complex.exp (Complex.I * ↑θ)‖ ∧
          ‖1 - ↑r * Complex.exp (Complex.I * ↑θ)‖ ≤ 1 - r + |θ|
```

### `DPTheory.Paper09.quadrant_inequality_setIntegral` (`theorem`, L8781)

```lean
theorem DPTheory.Paper09.quadrant_inequality_setIntegral :
∀ {S : Set ℝ},
  MeasurableSet S →
    ∀ {μ : MeasureTheory.Measure ℝ} {w : ℝ → ℂ},
      MeasureTheory.IntegrableOn w S μ →
        (∀ x ∈ S, 0 ≤ (w x).re) →
          ((∀ x ∈ S, 0 ≤ (w x).im) ∨ ∀ x ∈ S, (w x).im ≤ 0) →
            ∫ (x : ℝ) in S, ‖w x‖ ∂μ ≤ √2 * ‖∫ (x : ℝ) in S, w x ∂μ‖
```

### `DPTheory.Paper09.theorem4_cm_blt_positive` (`theorem`, L9843)

```lean
theorem DPTheory.Paper09.theorem4_cm_blt_positive :
∀ {T : ℕ},
  2 ≤ T →
    ∀ (a : ℕ → ℝ),
      DPTheory.Paper09.IsCompletelyMonotone T a →
        have K := Nat.clog 2 T;
        ∃ c_inf v lam r,
          have L_T := DPTheory.Paper09.lowerToeplitz T (DPTheory.Paper09.bltImpulse c_inf v lam);
          have R_T := DPTheory.Paper09.lowerToeplitz T r;
          have A_T := DPTheory.Paper09.lowerToeplitz T a;
          0 ≤ c_inf ∧
            (∀ (j : Fin K), 0 ≤ v j) ∧
              (∀ (j : Fin K), 0 < lam j ∧ lam j < 1 - 1 / ↑T) ∧
                DPTheory.Paper09.IsCausal L_T id id ∧
                  DPTheory.Paper09.minStateDim L_T id id ≤ K ∧
                    DPTheory.Paper09.minStateDim L_T id id ≤ 2 * K ∧
                      L_T * R_T = A_T ∧
                        DPTheory.Paper09.minStateDim R_T id id ≤
                            DPTheory.Paper09.minStateDim L_T id id +
                              DPTheory.Paper09.minStateDim A_T id id ∧
                          DPTheory.Paper09.harmonicWeight T a / √(1 + Real.pi ^ 2) ≤
                              DPTheory.Paper09.gammaF A_T ∧
                            DPTheory.Paper09.gammaF A_T ≤ DPTheory.Paper09.gamma2 A_T ∧
                              DPTheory.Paper09.gamma2 A_T ≤ DPTheory.Paper09.costInf L_T R_T ∧
                                DPTheory.Paper09.costInf L_T R_T ≤
                                    70000 * DPTheory.Paper09.harmonicWeight T a ∧
                                  DPTheory.Paper09.costInf L_T R_T ≤
                                    70000 * √(1 + Real.pi ^ 2) * DPTheory.Paper09.gammaF A_T
```

### `DPTheory.Paper09.wallis_sin_even_integral` (`theorem`, L10404)

```lean
theorem DPTheory.Paper09.wallis_sin_even_integral :
∀ (k : ℕ),
  2 / Real.pi * ∫ (φ : ℝ) in 0..Real.pi / 2, Real.sin φ ^ (2 * k) =
    DPTheory.Paper09.centralBinomCoeff k
```

### `DPTheory.Paper09.arcsin_beta_sqrt_sq` (`theorem`, L10422)

```lean
theorem DPTheory.Paper09.arcsin_beta_sqrt_sq :
∀ {γ : ℝ},
  0 ≤ γ →
    γ < 1 →
      ∀ {z : ℂ},
        ‖z‖ ≤ 1 →
          have G := ↑(2 / Real.pi) * ∫ (φ : ℝ) in 0..Real.pi / 2, (1 - ↑(γ * Real.sin φ ^ 2) * z)⁻¹;
          G ^ 2 = (1 - ↑γ * z)⁻¹
```

### `DPTheory.Paper09.arcsin_beta_dyadic_blt` (`theorem`, L10537)

```lean
theorem DPTheory.Paper09.arcsin_beta_dyadic_blt :
∀ {W : ℕ},
  2 ≤ W →
    ∀ {γ : ℝ},
      0 < γ →
        γ ≤ 1 - 1 / ↑W →
          have s := 2 * Nat.clog 2 W;
          have eps := √2 * (2 ^ (1 / 4) - 1);
          ∃ v lam,
            (∀ (j : Fin s), 0 ≤ v j) ∧
              (∀ (j : Fin s), 0 < lam j ∧ lam j < γ) ∧
                0 < ∑ j, v j ∧
                  (∃ ρ,
                      1 < ρ ∧
                        DifferentiableOn ℂ (DPTheory.Paper09.bltSymbol 0 v lam)
                          (Metric.closedBall 0 ρ)) ∧
                    (∀ z ∈ Metric.closedBall 0 1, DPTheory.Paper09.bltSymbol 0 v lam z ≠ 0) ∧
                      ∀ (θ : ℝ),
                        (1 - eps) * √‖1 - ↑γ * Complex.exp (Complex.I * ↑θ)‖⁻¹ ≤
                            ‖DPTheory.Paper09.bltSymbol 0 v lam (Complex.exp (Complex.I * ↑θ))‖ ∧
                          ‖DPTheory.Paper09.bltSymbol 0 v lam (Complex.exp (Complex.I * ↑θ))‖ ≤
                            (1 + eps) * √‖1 - ↑γ * Complex.exp (Complex.I * ↑θ)‖⁻¹
```

### `DPTheory.Paper09.theorem4_single_pole_blt_sharp` (`theorem`, L10918)

```lean
theorem DPTheory.Paper09.theorem4_single_pole_blt_sharp :
∀ {T : ℕ},
  2 ≤ T →
    ∀ {β : ℝ},
      0 < β →
        β ≤ 1 →
          have a := fun k => β ^ k;
          have s := 2 * Nat.clog 2 T;
          ∃ v lam r,
            have L_T := DPTheory.Paper09.lowerToeplitz T (DPTheory.Paper09.bltImpulse 0 v lam);
            have R_T := DPTheory.Paper09.lowerToeplitz T r;
            have A_T := DPTheory.Paper09.lowerToeplitz T a;
            (∀ (j : Fin s), 0 ≤ v j) ∧
              (∀ (j : Fin s), 0 < lam j ∧ lam j < 1 - 1 / ↑T) ∧
                DPTheory.Paper09.IsCausal L_T id id ∧
                  DPTheory.Paper09.minStateDim L_T id id ≤ s ∧
                    L_T * R_T = A_T ∧
                      DPTheory.Paper09.minStateDim R_T id id ≤
                          s + DPTheory.Paper09.minStateDim A_T id id ∧
                        DPTheory.Paper09.harmonicWeight T a / √(1 + Real.pi ^ 2) ≤
                            DPTheory.Paper09.gammaF A_T ∧
                          DPTheory.Paper09.gammaF A_T ≤ DPTheory.Paper09.gamma2 A_T ∧
                            DPTheory.Paper09.gamma2 A_T ≤ DPTheory.Paper09.costInf L_T R_T ∧
                              DPTheory.Paper09.costInf L_T R_T ≤
                                  11 * DPTheory.Paper09.harmonicWeight T a ∧
                                DPTheory.Paper09.costInf L_T R_T ≤
                                  374 / 10 * DPTheory.Paper09.gammaF A_T
```

### `DPTheory.Paper09.theorem4_prefixSum_blt_sharp` (`theorem`, L11056)

```lean
theorem DPTheory.Paper09.theorem4_prefixSum_blt_sharp :
∀ {T : ℕ},
  2 ≤ T →
    have s := 2 * Nat.clog 2 T;
    have H_T := ∑ k, 1 / (↑↑k + 1);
    ∃ v lam r,
      have L_T := DPTheory.Paper09.lowerToeplitz T (DPTheory.Paper09.bltImpulse 0 v lam);
      have R_T := DPTheory.Paper09.lowerToeplitz T r;
      (∀ (j : Fin s), 0 ≤ v j) ∧
        (∀ (j : Fin s), 0 < lam j ∧ lam j < 1 - 1 / ↑T) ∧
          DPTheory.Paper09.IsCausal L_T id id ∧
            DPTheory.Paper09.minStateDim L_T id id ≤ s ∧
              DPTheory.Paper09.minStateDim R_T id id ≤ s + 1 ∧
                L_T * R_T = DPTheory.Paper09.prefixSum T ∧
                  H_T / √(1 + Real.pi ^ 2) ≤
                      DPTheory.Paper09.gammaF (DPTheory.Paper09.prefixSum T) ∧
                    DPTheory.Paper09.gammaF (DPTheory.Paper09.prefixSum T) ≤
                        DPTheory.Paper09.gamma2 (DPTheory.Paper09.prefixSum T) ∧
                      DPTheory.Paper09.gamma2 (DPTheory.Paper09.prefixSum T) ≤
                          DPTheory.Paper09.costInf L_T R_T ∧
                        DPTheory.Paper09.costInf L_T R_T ≤ 11 * H_T ∧
                          DPTheory.Paper09.costInf L_T R_T ≤
                            374 / 10 * DPTheory.Paper09.gammaF (DPTheory.Paper09.prefixSum T)
```

### `DPTheory.Paper09.theorem9_slidingWindow_blt` (`theorem`, L11096)

```lean
theorem DPTheory.Paper09.theorem9_slidingWindow_blt :
∀ {T w : ℕ},
  2 ≤ w →
    w ≤ T →
      have s := 2 * Nat.clog 2 w;
      have H_w := ∑ k, 1 / (↑↑k + 1);
      ∃ v lam r,
        have L_T := DPTheory.Paper09.lowerToeplitz T (DPTheory.Paper09.bltImpulse 0 v lam);
        have R_T := DPTheory.Paper09.lowerToeplitz T r;
        (∀ (j : Fin s), 0 ≤ v j) ∧
          (∀ (j : Fin s), 0 < lam j ∧ lam j < 1 - 1 / ↑w) ∧
            DPTheory.Paper09.IsCausal L_T id id ∧
              DPTheory.Paper09.minStateDim L_T id id ≤ s ∧
                L_T * R_T = DPTheory.Paper09.slidingWindow T w ∧
                  DPTheory.Paper09.costInf L_T R_T ≤ 11 * H_w
```

### `DPTheory.Paper09.instIsProbabilityMeasureDpMFEncoderMech` (`theorem`, L11253)

```lean
theorem DPTheory.Paper09.instIsProbabilityMeasureDpMFEncoderMech :
∀ {T m : ℕ} (R : Matrix (Fin m) (Fin T) ℝ) (v : NNReal) (x : Fin T → ℝ),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper09.dpMFEncoderMech R v x)
```

### `DPTheory.Paper09.measurable_mulVec` (`theorem`, L11265)

```lean
theorem DPTheory.Paper09.measurable_mulVec :
∀ {T m : ℕ} (M : Matrix (Fin T) (Fin m) ℝ), Measurable fun z => M.mulVec z
```

### `DPTheory.Paper09.instIsProbabilityMeasureDpMFReleaseMech` (`theorem`, L11271)

```lean
theorem DPTheory.Paper09.instIsProbabilityMeasureDpMFReleaseMech :
∀ {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (v : NNReal)
  (x : Fin T → ℝ), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper09.dpMFReleaseMech L R v x)
```

### `DPTheory.Paper09.dpMFEncoderMech_eq_shift` (`theorem`, L11278)

```lean
theorem DPTheory.Paper09.dpMFEncoderMech_eq_shift :
∀ {T m : ℕ} (R : Matrix (Fin m) (Fin T) ℝ) (v : NNReal) (x : Fin T → ℝ),
  DPTheory.Paper09.dpMFEncoderMech R v x =
    MeasureTheory.Measure.map (fun z => R.mulVec x + z)
      (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v)
```

### `DPTheory.Paper09.dpMFReleaseMech_eq_shift` (`theorem`, L11290)

```lean
theorem DPTheory.Paper09.dpMFReleaseMech_eq_shift :
∀ {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (v : NNReal)
  (x : Fin T → ℝ),
  DPTheory.Paper09.dpMFReleaseMech L R v x =
    MeasureTheory.Measure.map (fun z => (L * R).mulVec x + L.mulVec z)
      (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v)
```

### `DPTheory.Paper09.dpMFReleaseMech_coord_variance` (`theorem`, L11317)

```lean
theorem DPTheory.Paper09.dpMFReleaseMech_coord_variance :
∀ {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (v : NNReal) (i : Fin T),
  ProbabilityTheory.variance (fun z => L.mulVec z i)
      (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v) =
    ↑v * DPTheory.Paper09.rowNormSq L i
```

### `DPTheory.Paper09.dpMFReleaseMech_coord_mse` (`theorem`, L11331)

```lean
theorem DPTheory.Paper09.dpMFReleaseMech_coord_mse :
∀ {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (v : NNReal)
  (x : Fin T → ℝ) (i : Fin T),
  ∫ (y : Fin T → ℝ), (y i - (L * R).mulVec x i) ^ 2 ∂DPTheory.Paper09.dpMFReleaseMech L R v x =
    ↑v * DPTheory.Paper09.rowNormSq L i
```

### `DPTheory.Paper09.dpMFReleaseMech_total_mse` (`theorem`, L11398)

```lean
theorem DPTheory.Paper09.dpMFReleaseMech_total_mse :
∀ {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (v : NNReal)
  (x : Fin T → ℝ),
  ∫ (y : Fin T → ℝ), ∑ i, (y i - (L * R).mulVec x i) ^ 2 ∂DPTheory.Paper09.dpMFReleaseMech L R v x =
    ↑v * DPTheory.Paper09.frobNormSq L
```

### `DPTheory.Paper09.calibratedRMSE_sq_eq_release_mse` (`theorem`, L11449)

```lean
theorem DPTheory.Paper09.calibratedRMSE_sq_eq_release_mse :
∀ {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (v : NNReal)
  (x : Fin T → ℝ),
  DPTheory.Paper09.calibratedInfRMSE L v ^ 2 =
      Finset.fold max 0
        (fun i =>
          ∫ (y : Fin T → ℝ),
            (y i - (L * R).mulVec x i) ^ 2 ∂DPTheory.Paper09.dpMFReleaseMech L R v x)
        Finset.univ ∧
    (0 < T →
      DPTheory.Paper09.calibratedFrobRMSE L v ^ 2 =
        1 / ↑T *
          ∫ (y : Fin T → ℝ),
            ∑ i, (y i - (L * R).mulVec x i) ^ 2 ∂DPTheory.Paper09.dpMFReleaseMech L R v x)
```

### `DPTheory.Paper09.lintegral_pi_prod` (`theorem`, L11483)

```lean
theorem DPTheory.Paper09.lintegral_pi_prod :
∀ {m : ℕ} (μ : Fin m → MeasureTheory.Measure ℝ) [∀ (c : Fin m), MeasureTheory.SigmaFinite (μ c)]
  (f : Fin m → ℝ → ENNReal),
  (∀ (c : Fin m), Measurable (f c)) →
    ∫⁻ (z : Fin m → ℝ), ∏ c, f c (z c) ∂MeasureTheory.Measure.pi μ = ∏ c, ∫⁻ (x : ℝ), f c x ∂μ c
```

### `DPTheory.Paper09.pi_withDensity_eq` (`theorem`, L11523)

```lean
theorem DPTheory.Paper09.pi_withDensity_eq :
∀ {m : ℕ} (ν : Fin m → MeasureTheory.Measure ℝ) [∀ (c : Fin m), MeasureTheory.SigmaFinite (ν c)]
  (f : Fin m → ℝ → ENNReal),
  (∀ (c : Fin m), Measurable (f c)) →
    ∀ [∀ (c : Fin m), MeasureTheory.SigmaFinite ((ν c).withDensity (f c))],
      (MeasureTheory.Measure.pi fun c => (ν c).withDensity (f c)) =
        (MeasureTheory.Measure.pi ν).withDensity fun z => ∏ c, f c (z c)
```

### `DPTheory.Paper09.renyiDiv_pi_gaussianReal` (`theorem`, L11552)

```lean
theorem DPTheory.Paper09.renyiDiv_pi_gaussianReal :
∀ {m : ℕ} {r : ℝ},
  1 < r →
    ∀ (μ ν : Fin m → ℝ) {v : NNReal},
      v ≠ 0 →
        DPTheory.renyiDiv r
            (MeasureTheory.Measure.pi fun c => ProbabilityTheory.gaussianReal (μ c) v)
            (MeasureTheory.Measure.pi fun c => ProbabilityTheory.gaussianReal (ν c) v) =
          ENNReal.ofReal ((r * ∑ c, (μ c - ν c) ^ 2) / (2 * ↑v))
```

### `DPTheory.Paper09.dpMFEncoderMech_probZCDP` (`theorem`, L11678)

```lean
theorem DPTheory.Paper09.dpMFEncoderMech_probZCDP :
∀ {T m : ℕ} (R : Matrix (Fin m) (Fin T) ℝ) {v : NNReal},
  v ≠ 0 →
    ∀ {ρ : ℝ},
      0 < ρ →
        DPTheory.Paper09.normOneToTwo R ^ 2 / (2 * ρ) ≤ ↑v →
          DPTheory.ProbZCDP (DPTheory.Paper09.dpMFEncoderMech R v) DPTheory.Paper09.SingleEntryAdj ρ
```

### `DPTheory.Paper09.dpMFEncoderMech_zcdp_tight` (`theorem`, L11716)

```lean
theorem DPTheory.Paper09.dpMFEncoderMech_zcdp_tight :
∀ {T m : ℕ} (R : Matrix (Fin m) (Fin T) ℝ) {v : NNReal},
  v ≠ 0 →
    ∀ {ρ : ℝ},
      0 < ρ →
        DPTheory.ZCDP (DPTheory.Paper09.dpMFEncoderMech R v) DPTheory.Paper09.SingleEntryAdj ρ →
          DPTheory.Paper09.normOneToTwo R ^ 2 / (2 * ρ) ≤ ↑v
```

### `DPTheory.Paper09.renyiDiv_map_le` (`theorem`, L11744)

```lean
theorem DPTheory.Paper09.renyiDiv_map_le :
∀ {β : Type u_1} {γ : Type u_2} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ] {r : ℝ},
  1 < r →
    ∀ (μ ν : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure μ]
      [MeasureTheory.IsProbabilityMeasure ν] {f : β → γ},
      Measurable f →
        DPTheory.renyiDiv r (MeasureTheory.Measure.map f μ) (MeasureTheory.Measure.map f ν) ≤
          DPTheory.renyiDiv r μ ν
```

### `DPTheory.Paper09.zcdp_postprocess_map` (`theorem`, L11908)

```lean
theorem DPTheory.Paper09.zcdp_postprocess_map :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ρ : ℝ},
  DPTheory.ZCDP M Adj ρ →
    ∀ {f : β → γ}, Measurable f → DPTheory.ZCDP (fun x => MeasureTheory.Measure.map f (M x)) Adj ρ
```

### `DPTheory.Paper09.dpMFReleaseMech_probZCDP_of_encoder` (`theorem`, L11916)

```lean
theorem DPTheory.Paper09.dpMFReleaseMech_probZCDP_of_encoder :
∀ {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) {v : NNReal},
  v ≠ 0 →
    ∀ {ρ : ℝ},
      0 < ρ →
        DPTheory.Paper09.normOneToTwo R ^ 2 / (2 * ρ) ≤ ↑v →
          DPTheory.ProbZCDP (DPTheory.Paper09.dpMFReleaseMech L R v) DPTheory.Paper09.SingleEntryAdj
            ρ
```

### `DPTheory.Paper09.pi_gaussianReal_map_isometry` (`theorem`, L11927)

```lean
theorem DPTheory.Paper09.pi_gaussianReal_map_isometry :
∀ {m d : ℕ} (Q : Matrix (Fin m) (Fin d) ℝ),
  Q.transpose * Q = 1 →
    ∀ (v : NNReal),
      MeasureTheory.Measure.map (fun x => Q.transpose.mulVec x)
          (MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v) =
        MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 v
```

### `DPTheory.Paper09.dpMFReleaseMech_zcdp_exists_projected_encoder` (`theorem`, L12022)

```lean
theorem DPTheory.Paper09.dpMFReleaseMech_zcdp_exists_projected_encoder :
∀ {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) {v : NNReal},
  v ≠ 0 →
    ∀ {ρ : ℝ},
      0 < ρ →
        DPTheory.ZCDP (DPTheory.Paper09.dpMFReleaseMech L R v) DPTheory.Paper09.SingleEntryAdj ρ →
          ∃ R', L * R' = L * R ∧ DPTheory.Paper09.normOneToTwo R' ^ 2 / (2 * ρ) ≤ ↑v
```

### `DPTheory.Paper09.dpMF_zcdp_monotone_lower_bound` (`theorem`, L12249)

```lean
theorem DPTheory.Paper09.dpMF_zcdp_monotone_lower_bound :
∀ {T m : ℕ},
  0 < T →
    ∀ (a : ℕ → ℝ),
      (∀ k < T, 0 ≤ a k) →
        (∀ (k : ℕ), k + 1 < T → a (k + 1) ≤ a k) →
          ∀ (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
            L * R = DPTheory.Paper09.lowerToeplitz T a →
              ∀ {v : NNReal} {ρ : ℝ},
                0 < ρ →
                  DPTheory.ZCDP (DPTheory.Paper09.dpMFReleaseMech L R v)
                      DPTheory.Paper09.SingleEntryAdj ρ →
                    DPTheory.Paper09.harmonicWeight T a / √(2 * ρ * (1 + Real.pi ^ 2)) ≤
                        DPTheory.Paper09.calibratedFrobRMSE L v ∧
                      DPTheory.Paper09.harmonicWeight T a / √(2 * ρ * (1 + Real.pi ^ 2)) ≤
                        DPTheory.Paper09.calibratedInfRMSE L v
```

### `DPTheory.Paper09.dpMF_zcdp_interleaved_toeplitz_lower_bound` (`theorem`, L12307)

```lean
theorem DPTheory.Paper09.dpMF_zcdp_interleaved_toeplitz_lower_bound :
∀ {T m r s : ℕ},
  0 < r →
    0 < T / (2 * r) →
      ∀ (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T),
        DPTheory.Paper09.IsCausal L id C_in →
          DPTheory.Paper09.minStateDim L id C_in ≤ s →
            ∀ (R : Matrix (Fin m) (Fin T) ℝ) {v : NNReal} {ρ : ℝ},
              0 < ρ →
                DPTheory.ZCDP (DPTheory.Paper09.dpMFReleaseMech L R v)
                    DPTheory.Paper09.SingleEntryAdj ρ →
                  have A := DPTheory.Paper09.interleavedPrefixSum T r;
                  have Δ := A - L * R;
                  have T₀ := 2 * (T / (2 * r)) * r;
                  have bias :=
                    min (DPTheory.Paper09.normOneToTwo Δ) (DPTheory.Paper09.normInfToInf Δ);
                  min 1 (1 / √(2 * ρ)) * max 0 (1 - ↑s / ↑r) * √(↑T₀ / (2 * ↑r)) ≤
                      DPTheory.Paper09.calibratedInfRMSE L v + bias ∧
                    √(↑T₀ / ↑T) * (min 1 (1 / √(2 * ρ)) / √2) * max 0 (1 - ↑s / ↑r) *
                        √(↑T₀ / (2 * ↑r)) ≤
                      DPTheory.Paper09.calibratedFrobRMSE L v + √(↑T₀ / (2 * ↑T)) * bias
```

## 3. Compiled Non-Vacuity Witnesses (7)

### `DPTheory.Paper09.witness_theorem1_minimal_realization` (`theorem`, L12377)

```lean
theorem DPTheory.Paper09.witness_theorem1_minimal_realization :
DPTheory.Paper09.IsCausal (DPTheory.Paper09.prefixSum 4) id id ∧
  DPTheory.Paper09.minStateDim (DPTheory.Paper09.prefixSum 4) id id =
      DPTheory.Paper09.qrank (DPTheory.Paper09.prefixSum 4) id id ∧
    DPTheory.Paper09.minStateDim (DPTheory.Paper09.prefixSum 4) id id = 1 ∧
      DPTheory.Paper09.IsCausal (DPTheory.Paper09.slidingWindow 8 5) id id ∧
        DPTheory.Paper09.minStateDim (DPTheory.Paper09.slidingWindow 8 5) id id =
            DPTheory.Paper09.qrank (DPTheory.Paper09.slidingWindow 8 5) id id ∧
          DPTheory.Paper09.minStateDim (DPTheory.Paper09.slidingWindow 8 5) id id = 4
```

### `DPTheory.Paper09.witness_theorem2_block_hankel` (`theorem`, L12397)

```lean
theorem DPTheory.Paper09.witness_theorem2_block_hankel :
have A := DPTheory.Paper09.prefixSum 4;
have I := fun b => if ↑b = 0 then {2} else {3};
have J := {0, 1};
have L := 1;
have R := 1;
have Δ := A - L * R;
have I_all := Finset.univ.biUnion I;
have tailSum := ∑ b, DPTheory.Paper09.tailSingularSum (A.submatrix Subtype.val Subtype.val) 0;
DPTheory.Paper09.IsCausal L id id ∧
  DPTheory.Paper09.minStateDim L id id = 0 ∧
    min 1 1 * (tailSum / √(↑I_all.card * ↑J.card)) ≤
        1 * DPTheory.Paper09.costInf L R +
          1 / √↑J.card * DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val) ∧
      min 1 1 * (tailSum / √(4 * ↑J.card)) ≤
        1 * DPTheory.Paper09.costFrob L R +
          √(↑I_all.card / (4 * ↑J.card)) *
            DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val)
```

### `DPTheory.Paper09.witness_theorem3_separation` (`theorem`, L12448)

```lean
theorem DPTheory.Paper09.witness_theorem3_separation :
have A := DPTheory.Paper09.interleavedPrefixSum 8 2;
DPTheory.Paper09.gammaF A ≤ DPTheory.Paper09.gamma2 A ∧
  DPTheory.Paper09.gamma2 A ≤ 1 + 1 / 2 * Real.log ↑((8 - 1) / 2 + 1) ∧
    1 / (4 * √2) * √(8 / 1) ≤ DPTheory.Paper09.gamma2State 1 A ∧
      1 / (8 * √2) * √(8 / 1) ≤ DPTheory.Paper09.gammaFState 1 A
```

### `DPTheory.Paper09.witness_theorem4_cm_and_prefixSum_blt` (`theorem`, L12462)

```lean
theorem DPTheory.Paper09.witness_theorem4_cm_and_prefixSum_blt :
(DPTheory.Paper09.IsCompletelyMonotone 4 fun x => 1) ∧
  ((∑ k, 1 / (↑↑k + 1)) / √(1 + Real.pi ^ 2) ≤
        DPTheory.Paper09.costFrob (DPTheory.Paper09.prefixSum 4) 1 ∧
      DPTheory.Paper09.costFrob (DPTheory.Paper09.prefixSum 4) 1 ≤
        DPTheory.Paper09.costInf (DPTheory.Paper09.prefixSum 4) 1) ∧
    (∃ v lam r,
        have L_T := DPTheory.Paper09.lowerToeplitz 4 (DPTheory.Paper09.bltImpulse 0 v lam);
        have R_T := DPTheory.Paper09.lowerToeplitz 4 r;
        (∀ (j : Fin 4), 0 ≤ v j) ∧
          (∀ (j : Fin 4), 0 < lam j ∧ lam j < 1 - 1 / 4) ∧
            DPTheory.Paper09.IsCausal L_T id id ∧
              DPTheory.Paper09.minStateDim L_T id id ≤ 4 ∧
                DPTheory.Paper09.minStateDim R_T id id ≤ 5 ∧
                  L_T * R_T = DPTheory.Paper09.prefixSum 4 ∧
                    DPTheory.Paper09.costInf L_T R_T ≤ 11 * ∑ k, 1 / (↑↑k + 1) ∧
                      DPTheory.Paper09.costInf L_T R_T ≤
                        374 / 10 * DPTheory.Paper09.gammaF (DPTheory.Paper09.prefixSum 4)) ∧
      ∃ c_inf v lam r,
        have L_T := DPTheory.Paper09.lowerToeplitz 4 (DPTheory.Paper09.bltImpulse c_inf v lam);
        have R_T := DPTheory.Paper09.lowerToeplitz 4 r;
        0 ≤ c_inf ∧
          DPTheory.Paper09.minStateDim L_T id id ≤ 2 ∧
            (L_T * R_T = DPTheory.Paper09.lowerToeplitz 4 fun x => 1) ∧
              DPTheory.Paper09.costInf L_T R_T ≤
                70000 * DPTheory.Paper09.harmonicWeight 4 fun x => 1
```

### `DPTheory.Paper09.witness_theorem5_asymmetric_spectral_envelope` (`theorem`, L12509)

```lean
theorem DPTheory.Paper09.witness_theorem5_asymmetric_spectral_envelope :
have a := fun k => (1 / 2) ^ k;
have ℓ := fun k => if k = 0 then 1 else 0;
∃ r,
  have L_T := DPTheory.Paper09.lowerToeplitz 4 ℓ;
  have R_T := DPTheory.Paper09.lowerToeplitz 4 r;
  have A_T := DPTheory.Paper09.lowerToeplitz 4 a;
  L_T * R_T = A_T ∧
    (∃ L_inv, L_T * L_inv = 1 ∧ L_inv * L_T = 1 ∧ R_T = L_inv * A_T) ∧
      DPTheory.Paper09.minStateDim R_T id id ≤
          DPTheory.Paper09.minStateDim L_T id id + DPTheory.Paper09.minStateDim A_T id id ∧
        DPTheory.Paper09.costInf L_T R_T ≤ 2
```

### `DPTheory.Paper09.witness_theorems6_7_9` (`theorem`, L12565)

```lean
theorem DPTheory.Paper09.witness_theorems6_7_9 :
(DPTheory.Paper09.gamma2 (DPTheory.Paper09.blockLowerTri 2 2) = 1 ∧
    DPTheory.Paper09.gammaF (DPTheory.Paper09.blockLowerTri 2 2) = 1 / √2) ∧
  (DPTheory.Paper09.IsCausal (DPTheory.Paper09.prefixSum 4) id id ∧
      DPTheory.Paper09.qrank (DPTheory.Paper09.prefixSum 4) id id ≤ 1 ∧
        ¬DPTheory.Paper09.IsBandedLower 2 (DPTheory.Paper09.prefixSum 4)) ∧
    ∃ v lam r,
      have L_T := DPTheory.Paper09.lowerToeplitz 8 (DPTheory.Paper09.bltImpulse 0 v lam);
      have R_T := DPTheory.Paper09.lowerToeplitz 8 r;
      DPTheory.Paper09.minStateDim L_T id id ≤ 4 ∧
        L_T * R_T = DPTheory.Paper09.slidingWindow 8 4 ∧
          DPTheory.Paper09.costInf L_T R_T ≤ 11 * ∑ k, 1 / (↑↑k + 1)
```

### `DPTheory.Paper09.witness_dpMFReleaseMech_zcdp_mse_and_lower_bounds` (`theorem`, L12586)

```lean
theorem DPTheory.Paper09.witness_dpMFReleaseMech_zcdp_mse_and_lower_bounds :
∀ (x : Fin 4 → ℝ),
  DPTheory.ProbZCDP (DPTheory.Paper09.dpMFReleaseMech (DPTheory.Paper09.prefixSum 4) 1 1)
      DPTheory.Paper09.SingleEntryAdj (1 / 2) ∧
    ∫ (y : Fin 4 → ℝ),
          ∑ i,
            (y i - (DPTheory.Paper09.prefixSum 4 * 1).mulVec x i) ^
              2 ∂DPTheory.Paper09.dpMFReleaseMech (DPTheory.Paper09.prefixSum 4) 1 1 x =
        10 ∧
      ((DPTheory.Paper09.harmonicWeight 4 fun x => 1) / √(2 * (1 / 2) * (1 + Real.pi ^ 2)) ≤
            DPTheory.Paper09.calibratedFrobRMSE (DPTheory.Paper09.prefixSum 4) 1 ∧
          (DPTheory.Paper09.harmonicWeight 4 fun x => 1) / √(2 * (1 / 2) * (1 + Real.pi ^ 2)) ≤
            DPTheory.Paper09.calibratedInfRMSE (DPTheory.Paper09.prefixSum 4) 1) ∧
        have Δ := DPTheory.Paper09.interleavedPrefixSum 4 2 - 1 * 1;
        have bias := min (DPTheory.Paper09.normOneToTwo Δ) (DPTheory.Paper09.normInfToInf Δ);
        min 1 (1 / √(2 * (1 / 2))) * max 0 (1 - 0 / 2) * √(↑(2 * (4 / (2 * 2)) * 2) / (2 * 2)) ≤
          DPTheory.Paper09.calibratedInfRMSE 1 1 + bias
```

## 4. Negative-Control / Anti-Gaming Theorems (4)

### `DPTheory.Paper09.dpMFEncoderMech_zcdp_zero_var` (`theorem`, L12174)

```lean
theorem DPTheory.Paper09.dpMFEncoderMech_zcdp_zero_var :
∀ {T m : ℕ} (R : Matrix (Fin m) (Fin T) ℝ) {ρ : ℝ},
  DPTheory.ZCDP (DPTheory.Paper09.dpMFEncoderMech R 0) DPTheory.Paper09.SingleEntryAdj ρ → R = 0
```

### `DPTheory.Paper09.dpMFReleaseMech_zcdp_zero_var` (`theorem`, L12211)

```lean
theorem DPTheory.Paper09.dpMFReleaseMech_zcdp_zero_var :
∀ {T m : ℕ} (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) {ρ : ℝ},
  DPTheory.ZCDP (DPTheory.Paper09.dpMFReleaseMech L R 0) DPTheory.Paper09.SingleEntryAdj ρ →
    L * R = 0
```

### `DPTheory.Paper09.zero_measure_not_probZCDP` (`theorem`, L12647)

```lean
theorem DPTheory.Paper09.zero_measure_not_probZCDP :
∀ {α : Type u_1} {β : Type u_2} [Nonempty α] [inst : MeasurableSpace β] (Adj : α → α → Prop)
  (ρ : ℝ), ¬DPTheory.ProbZCDP (fun x => 0) Adj ρ
```

### `DPTheory.Paper09.unnoised_prefixSum_fails_zcdp` (`theorem`, L12658)

```lean
theorem DPTheory.Paper09.unnoised_prefixSum_fails_zcdp :
∀ (ρ : ℝ),
  ¬DPTheory.ZCDP (DPTheory.Paper09.dpMFReleaseMech (DPTheory.Paper09.prefixSum 4) 1 0)
      DPTheory.Paper09.SingleEntryAdj ρ
```

## 5. Index of Remaining Public Declarations (0)

_None._
