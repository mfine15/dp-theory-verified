# Kernel SpecAudit Ledger: `Paper09_MatrixFact.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing.

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper09_MatrixFact.lean` |
| Module | `DPTheory.Papers.Paper09_MatrixFact` |
| SHA-256 | `d5938302721a8908b3436eb4a7ca43b2df2b13e565ba7c017d175c4fba03433a` |
| Line Count | 12,483 |
| Total Local Kernel Declarations | 1,049 |
| User-Visible Declarations | 233 (226 public, 7 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 3 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Compiled Non-Vacuity Witnesses | 0 |
| Negative-Control / Anti-Gaming Theorems | 2 |
| Witness / Neg-Control Gate | **FLAG: MISSING WITNESSES** |

## 1. Key Domain / Privacy / Mechanism Definitions (15)

### `DPTheory.Paper09.OpNormLe` (`def`, L216)

```lean
def DPTheory.Paper09.OpNormLe :
{m : Type u_1} → {n : Type u_2} → [Fintype m] → [Fintype n] → Matrix m n ℝ → ℝ → Prop
:=
fun {m} {n} [Fintype m] [Fintype n] Z c =>
  0 ≤ c ∧
    ∀ (y : m → ℝ) (x : n → ℝ), |∑ i, ∑ j, y i * Z i j * x j| ≤ c * √(∑ i, y i ^ 2) * √(∑ j, x j ^ 2)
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

### `DPTheory.Paper09.CausalRealization` (`structure`, L819)

```lean
structure DPTheory.Paper09.CausalRealization : {T m_out m_in : ℕ} →
  Matrix (Fin m_out) (Fin m_in) ℝ → (Fin m_out → Fin T) → (Fin m_in → Fin T) → ℕ → Type
  -- kernel-elaborated fields:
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
  (M *ᵥ u) r =
    (self.H (C_out r) *ᵥ
          DPTheory.Paper09.stateRecursion self.dim C_in self.F self.G u ↑(C_out r) ⋯ +
        self.D (C_out r) *ᵥ fun c => u ↑c)
      ⟨r, ⋯⟩
```

### `DPTheory.Paper09.blockLowerTri` (`def`, L3835)

```lean
def DPTheory.Paper09.blockLowerTri :
(B r : ℕ) → Matrix (Fin (2 * B * r)) (Fin (2 * B * r)) ℝ
:=
fun B r i j => if B * r ≤ ↑i ∧ ↑j < B * r ∧ (↑i - ↑j) % r = 0 then 1 else 0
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
{T m : ℕ} → Matrix (Fin m) (Fin T) ℝ → ℝ≥0 → (Fin T → ℝ) → MeasureTheory.Measure (Fin m → ℝ)
:=
fun {T m} R v x => MeasureTheory.Measure.pi fun c => ProbabilityTheory.gaussianReal ((R *ᵥ x) c) v
```

### `DPTheory.Paper09.dpMFReleaseMech` (`def`, L11258)

```lean
def DPTheory.Paper09.dpMFReleaseMech :
{T m : ℕ} →
  Matrix (Fin T) (Fin m) ℝ →
    Matrix (Fin m) (Fin T) ℝ → ℝ≥0 → (Fin T → ℝ) → MeasureTheory.Measure (Fin T → ℝ)
:=
fun {T m} L R v x =>
  MeasureTheory.Measure.map (fun x => L *ᵥ x) (DPTheory.Paper09.dpMFEncoderMech R v x)
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (24)

### `DPTheory.Paper09.theorem1_lower_bound` (`theorem`, L847)

```lean
theorem DPTheory.Paper09.theorem1_lower_bound :
∀ {T m_out m_in s : ℕ} {M : Matrix (Fin m_out) (Fin m_in) ℝ} {C_out : Fin m_out → Fin T}
  {C_in : Fin m_in → Fin T} (R : DPTheory.Paper09.CausalRealization M C_out C_in s),
  DPTheory.Paper09.qrank M C_out C_in ≤ s
```

### `DPTheory.Paper09.theorem1_upper_bound` (`theorem`, L995)

```lean
theorem DPTheory.Paper09.theorem1_upper_bound :
∀ {T m_out m_in : ℕ} {M : Matrix (Fin m_out) (Fin m_in) ℝ} {C_out : Fin m_out → Fin T}
  {C_in : Fin m_in → Fin T},
  DPTheory.Paper09.IsCausal M C_out C_in →
    Nonempty (DPTheory.Paper09.CausalRealization M C_out C_in (DPTheory.Paper09.qrank M C_out C_in))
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
                        min 1 σ_priv * (tailSum / √(↑(#I_all) * ↑(#J))) ≤
                          σ_priv * DPTheory.Paper09.costInf L R +
                            1 / √↑(#J) *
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
                        min 1 σ_priv * (tailSum / √(↑T * ↑(#J))) ≤
                          σ_priv * DPTheory.Paper09.costFrob L R +
                            √(↑(#I_all) / (↑T * ↑(#J))) *
                              DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val)
```

### `DPTheory.Paper09.theorem2_block_hankel_moreover` (`theorem`, L2655)

```lean
theorem DPTheory.Paper09.theorem2_block_hankel_moreover :
∀ {T : ℕ} (Δ : Matrix (Fin T) (Fin T) ℝ) (I_all J : Finset (Fin T)),
  J.Nonempty →
    1 / √↑(#J) * DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val) ≤
        DPTheory.Paper09.normOneToTwo Δ ∧
      (#I_all ≤ #J →
          1 / √↑(#J) * DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val) ≤
            DPTheory.Paper09.normInfToInf Δ) ∧
        (#I_all ≤ #J →
          ∀ (B_bin : ℝ),
            0 ≤ B_bin →
              (∀ (x : Fin T → ℝ),
                  (∀ (j : Fin T), x j = 0 ∨ x j = 1) → ∀ (i : Fin T), |(Δ *ᵥ x) i| ≤ B_bin) →
                1 / √↑(#J) * DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val) ≤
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
                          min 1 σ_priv * (tailSum / √(↑(#I_all) * ↑(#J))) ≤
                              σ_priv * DPTheory.Paper09.costInf L R +
                                1 / √↑(#J) *
                                  DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val) ∧
                            min 1 σ_priv * (tailSum / √(↑T * ↑(#J))) ≤
                              σ_priv * DPTheory.Paper09.costFrob L R +
                                √(↑(#I_all) / (↑T * ↑(#J))) *
                                  DPTheory.Paper09.frobNorm (Δ.submatrix Subtype.val Subtype.val)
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
                            |((DPTheory.Paper09.interleavedPrefixSum T r - L * R) *ᵥ x) i| ≤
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
              IntervalIntegrable M ℙ 0 (2 * Real.pi) →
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

## 3. Compiled Non-Vacuity Witnesses (0)

**NONE FOUND IN KERNEL ENVIRONMENT — FLAGGED FOR SPECAUDIT WITNESS-ADDITION PASS.**

## 4. Negative-Control / Anti-Gaming Theorems (2)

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

## 5. Index of Remaining Public Declarations (185)

| Line | Kind | Declaration |
|---:|---|---|
| L174 | `def` | `DPTheory.Paper09.frobInner` |
| L179 | `def` | `DPTheory.Paper09.frobNormSq` |
| L184 | `def` | `DPTheory.Paper09.frobNorm` |
| L189 | `def` | `DPTheory.Paper09.rowNormSq` |
| L193 | `def` | `DPTheory.Paper09.colNormSq` |
| L197 | `def` | `DPTheory.Paper09.normTwoToInf` |
| L202 | `def` | `DPTheory.Paper09.normOneToTwo` |
| L207 | `def` | `DPTheory.Paper09.rowL1Norm` |
| L211 | `def` | `DPTheory.Paper09.normInfToInf` |
| L223 | `def` | `DPTheory.Paper09.costInf` |
| L228 | `def` | `DPTheory.Paper09.costFrob` |
| L234 | `def` | `DPTheory.Paper09.gamma2` |
| L239 | `def` | `DPTheory.Paper09.gammaF` |
| L244 | `theorem` | `DPTheory.Paper09.fold_max_nonneg` |
| L253 | `theorem` | `DPTheory.Paper09.le_fold_max` |
| L264 | `theorem` | `DPTheory.Paper09.fold_max_le` |
| L275 | `theorem` | `DPTheory.Paper09.frobNormSq_nonneg` |
| L279 | `theorem` | `DPTheory.Paper09.frobNorm_nonneg` |
| L283 | `theorem` | `DPTheory.Paper09.frobNorm_sq` |
| L287 | `theorem` | `DPTheory.Paper09.frobInner_self` |
| L291 | `theorem` | `DPTheory.Paper09.frobInner_comm` |
| L295 | `theorem` | `DPTheory.Paper09.frobInner_add_left` |
| L299 | `theorem` | `DPTheory.Paper09.frobInner_sub_left` |
| L303 | `theorem` | `DPTheory.Paper09.frobInner_le_mul` |
| L316 | `theorem` | `DPTheory.Paper09.rowNormSq_nonneg` |
| L320 | `theorem` | `DPTheory.Paper09.colNormSq_nonneg` |
| L324 | `theorem` | `DPTheory.Paper09.rowNormSq_le_normTwoToInf_sq` |
| L331 | `theorem` | `DPTheory.Paper09.colNormSq_le_normOneToTwo_sq` |
| L338 | `theorem` | `DPTheory.Paper09.normTwoToInf_nonneg` |
| L342 | `theorem` | `DPTheory.Paper09.normOneToTwo_nonneg` |
| L346 | `theorem` | `DPTheory.Paper09.normInfToInf_nonneg` |
| L350 | `theorem` | `DPTheory.Paper09.costInf_nonneg` |
| L355 | `theorem` | `DPTheory.Paper09.costFrob_nonneg` |
| L360 | `theorem` | `DPTheory.Paper09.frobNormSq_le_card_mul_normTwoToInf_sq` |
| L369 | `theorem` | `DPTheory.Paper09.frobNormSq_le_card_mul_normOneToTwo_sq` |
| L379 | `theorem` | `DPTheory.Paper09.frobNorm_le_sqrt_card_mul_normTwoToInf` |
| L387 | `theorem` | `DPTheory.Paper09.frobNorm_le_sqrt_card_mul_normOneToTwo` |
| L395 | `theorem` | `DPTheory.Paper09.costFrob_le_costInf` |
| L408 | `theorem` | `DPTheory.Paper09.gamma2_bddBelow` |
| L413 | `theorem` | `DPTheory.Paper09.gamma2_nonempty` |
| L418 | `theorem` | `DPTheory.Paper09.gammaF_bddBelow` |
| L423 | `theorem` | `DPTheory.Paper09.gammaF_nonempty` |
| L428 | `theorem` | `DPTheory.Paper09.gamma2_le_costInf` |
| L433 | `theorem` | `DPTheory.Paper09.le_gamma2` |
| L439 | `theorem` | `DPTheory.Paper09.gamma2_nonneg` |
| L442 | `theorem` | `DPTheory.Paper09.gammaF_le_costFrob` |
| L447 | `theorem` | `DPTheory.Paper09.le_gammaF` |
| L453 | `theorem` | `DPTheory.Paper09.gammaF_nonneg` |
| L456 | `theorem` | `DPTheory.Paper09.gammaF_le_gamma2` |
| L460 | `theorem` | `DPTheory.Paper09.frobNorm_submatrix_le_sqrt_col_mul_normOneToTwo` |
| L482 | `theorem` | `DPTheory.Paper09.frobNorm_submatrix_le_sqrt_row_mul_normInfToInf` |
| L512 | `theorem` | `DPTheory.Paper09.normInfToInf_le_two_mul_of_binary` |
| L537 | `theorem` | `DPTheory.Paper09.abs_frobInner_mul_le_of_opNormLe` |
| L589 | `theorem` | `DPTheory.Paper09.frobNorm_le_of_opNormLe` |
| L624 | `def` | `DPTheory.Paper09.prefixSum` |
| L628 | `def` | `DPTheory.Paper09.slidingWindow` |
| L683 | `theorem` | `DPTheory.Paper09.hankelRank_le_qrank` |
| L689 | `theorem` | `DPTheory.Paper09.qrank_le_iff` |
| L695 | `theorem` | `DPTheory.Paper09.hankelRank_zero` |
| L706 | `theorem` | `DPTheory.Paper09.hankelRank_last` |
| L718 | `def` | `DPTheory.Paper09.stateRecursion` |
| L732 | `def` | `DPTheory.Paper09.stateRecursionLin` |
| L747 | `theorem` | `DPTheory.Paper09.stateRecursionLin_apply` |
| L762 | `def` | `DPTheory.Paper09.statePropagateLin` |
| L781 | `theorem` | `DPTheory.Paper09.sum_filter_eq_sum_subtype` |
| L787 | `theorem` | `DPTheory.Paper09.stateRecursion_eq_propagate_of_future_zero` |
| L837 | `def` | `DPTheory.Paper09.minStateDim` |
| L924 | `theorem` | `DPTheory.Paper09.exists_fullColRank_factorization` |
| L1182 | `theorem` | `DPTheory.Paper09.theorem1_minimal_realization` |
| L1197 | `theorem` | `DPTheory.Paper09.matrix_rank_add_le` |
| L1213 | `theorem` | `DPTheory.Paper09.mode1_qrank_le_add` |
| L1265 | `theorem` | `DPTheory.Paper09.isCausal_mul` |
| L1279 | `theorem` | `DPTheory.Paper09.isCausal_inv_of_isCausal` |
| L1315 | `theorem` | `DPTheory.Paper09.qrank_inv_eq` |
| L1465 | `theorem` | `DPTheory.Paper09.mode1_minStateDim_le_add` |
| L1477 | `theorem` | `DPTheory.Paper09.minStateDim_inv_eq` |
| L1486 | `def` | `DPTheory.Paper09.gamma2State` |
| L1493 | `def` | `DPTheory.Paper09.gammaFState` |
| L1500 | `theorem` | `DPTheory.Paper09.isCausal_one` |
| L1503 | `theorem` | `DPTheory.Paper09.qrank_one` |
| L1516 | `theorem` | `DPTheory.Paper09.minStateDim_one` |
| L1519 | `theorem` | `DPTheory.Paper09.gamma2State_bddBelow` |
| L1525 | `theorem` | `DPTheory.Paper09.gamma2State_nonempty` |
| L1532 | `theorem` | `DPTheory.Paper09.gammaFState_bddBelow` |
| L1538 | `theorem` | `DPTheory.Paper09.gammaFState_nonempty` |
| L1545 | `theorem` | `DPTheory.Paper09.gamma2State_le_costInf` |
| L1551 | `theorem` | `DPTheory.Paper09.le_gamma2State` |
| L1561 | `theorem` | `DPTheory.Paper09.gammaFState_le_costFrob` |
| L1567 | `theorem` | `DPTheory.Paper09.le_gammaFState` |
| L1577 | `theorem` | `DPTheory.Paper09.gamma2_le_gamma2State` |
| L1581 | `theorem` | `DPTheory.Paper09.gammaF_le_gammaFState` |
| L1585 | `theorem` | `DPTheory.Paper09.gammaFState_le_gamma2State` |
| L1597 | `def` | `DPTheory.Paper09.singularValues` |
| L1603 | `def` | `DPTheory.Paper09.tailSingularSum` |
| L1608 | `def` | `DPTheory.Paper09.tailSingularSqSum` |
| L1613 | `theorem` | `DPTheory.Paper09.singularValues_nonneg` |
| L1618 | `theorem` | `DPTheory.Paper09.singularValues_antitone` |
| L1624 | `theorem` | `DPTheory.Paper09.singularValues_sq` |
| L1636 | `theorem` | `DPTheory.Paper09.sum_antitone_weighted_ge_tail` |
| L1701 | `theorem` | `DPTheory.Paper09.exists_orthProj_annihilator` |
| L1767 | `theorem` | `DPTheory.Paper09.projection_tail_bounds` |
| L2168 | `theorem` | `DPTheory.Paper09.eckart_young_frob` |
| L2175 | `theorem` | `DPTheory.Paper09.per_block_tail_nuclear_bound` |
| L2203 | `theorem` | `DPTheory.Paper09.block_hankel_master_bound` |
| L2722 | `theorem` | `DPTheory.Paper09.tailSingularSum_of_mul_transpose_eq_smul_one` |
| L3106 | `def` | `DPTheory.Paper09.centralBinomCoeff` |
| L3111 | `theorem` | `DPTheory.Paper09.centralBinomCoeff_nonneg` |
| L3118 | `theorem` | `DPTheory.Paper09.centralBinomCoeff_sq_le` |
| L3150 | `theorem` | `DPTheory.Paper09.centralBinomCoeff_conv` |
| L3253 | `theorem` | `DPTheory.Paper09.sum_centralBinomCoeff_sq_le_log` |
| L3283 | `def` | `DPTheory.Paper09.prefixSumSqrt` |
| L3288 | `theorem` | `DPTheory.Paper09.prefixSumSqrt_mul_self` |
| L3339 | `def` | `DPTheory.Paper09.interleavedSqrt` |
| L3345 | `theorem` | `DPTheory.Paper09.interleavedSqrt_mul_self` |
| L4267 | `theorem` | `DPTheory.Paper09.lemma_C1_slidingWindow_cut_rank_one` |
| L4280 | `theorem` | `DPTheory.Paper09.lemma_C1_slidingWindow_cut_rank` |
| L4395 | `theorem` | `DPTheory.Paper09.lemma_C1_slidingWindow_qrank` |
| L4436 | `theorem` | `DPTheory.Paper09.lemma_C1_slidingWindow_qrank_eq_pred_iff` |
| L4444 | `theorem` | `DPTheory.Paper09.lemma_C1_slidingWindow_8_8` |
| L4451 | `theorem` | `DPTheory.Paper09.lemma_C1_slidingWindow_8_5` |
| L4457 | `theorem` | `DPTheory.Paper09.qrank_square_le_half` |
| L4498 | `theorem` | `DPTheory.Paper09.qrank_prefixSum` |
| L4511 | `theorem` | `DPTheory.Paper09.theorem7_banded_qrank_le` |
| L4583 | `theorem` | `DPTheory.Paper09.theorem7_banded_strict_subset_mode2` |
| L4641 | `theorem` | `DPTheory.Paper09.theorem7_mode1_vs_mode2_causal_classes` |
| L4669 | `theorem` | `DPTheory.Paper09.theorem7_banded_non_inclusion` |
| L4692 | `theorem` | `DPTheory.Paper09.theorem7_mode2_strict_subset_unconstrained_zero` |
| L4931 | `theorem` | `DPTheory.Paper09.theorem7_conditional_mode1_embedding` |
| L4951 | `theorem` | `DPTheory.Paper09.theorem7_conditional_mode1_embedding_R` |
| L4971 | `theorem` | `DPTheory.Paper09.theorem7_partA_bandedL` |
| L5162 | `theorem` | `DPTheory.Paper09.theorem7_partA_bandedR` |
| L5355 | `theorem` | `DPTheory.Paper09.matrix_mul_eq_one_comm` |
| L6038 | `def` | `DPTheory.Paper09.harmonicWeight` |
| L6042 | `def` | `DPTheory.Paper09.hilbertWitness` |
| L6047 | `theorem` | `DPTheory.Paper09.intervalIntegrable_finset_sum_complex` |
| L6059 | `theorem` | `DPTheory.Paper09.intervalIntegral_finset_sum_complex` |
| L6072 | `theorem` | `DPTheory.Paper09.integral_exp_int_mul_I` |
| L6102 | `theorem` | `DPTheory.Paper09.hilbertWitness_fourier` |
| L6188 | `theorem` | `DPTheory.Paper09.hilbertWitness_opNorm_le` |
| L6471 | `theorem` | `DPTheory.Paper09.frobInner_lowerToeplitz_hilbertWitness_ge` |
| L6761 | `theorem` | `DPTheory.Paper09.stieltjes_kernel_bound` |
| L6933 | `theorem` | `DPTheory.Paper09.quadrant_inequality_sum` |
| L6971 | `theorem` | `DPTheory.Paper09.stieltjes_envelope_domination` |
| L7076 | `theorem` | `DPTheory.Paper09.dyadic_pole_error_bound` |
| L7174 | `theorem` | `DPTheory.Paper09.costInf_le_of_truncated_symbol_bounds` |
| L7348 | `def` | `DPTheory.Paper09.bltImpulse` |
| L7356 | `def` | `DPTheory.Paper09.bltSymbol` |
| L7519 | `theorem` | `DPTheory.Paper09.blt_minStateDim_le` |
| L7536 | `theorem` | `DPTheory.Paper09.bltSymbol_hasSum_and_summable` |
| L7594 | `theorem` | `DPTheory.Paper09.bltSymbol_holomorphic_and_minPhase` |
| L7647 | `theorem` | `DPTheory.Paper09.bessel_ineq_absConv_powerSeries` |
| L7839 | `theorem` | `DPTheory.Paper09.holomorphic_closedBall_powerSeries` |
| L8327 | `theorem` | `DPTheory.Paper09.isCompletelyMonotone_nonneg_antitone` |
| L8343 | `theorem` | `DPTheory.Paper09.isCompletelyMonotone_expDecay` |
| L8355 | `theorem` | `DPTheory.Paper09.isCompletelyMonotone_prefixSum` |
| L8359 | `theorem` | `DPTheory.Paper09.isCompletelyMonotone_finite_mixture` |
| L8398 | `theorem` | `DPTheory.Paper09.single_pole_L1_le` |
| L8711 | `theorem` | `DPTheory.Paper09.norm_one_sub_mul_exp_equiv` |
| L8781 | `theorem` | `DPTheory.Paper09.quadrant_inequality_setIntegral` |
| L10404 | `theorem` | `DPTheory.Paper09.wallis_sin_even_integral` |
| L10422 | `theorem` | `DPTheory.Paper09.arcsin_beta_sqrt_sq` |
| L10537 | `theorem` | `DPTheory.Paper09.arcsin_beta_dyadic_blt` |
| L11253 | `theorem` | `DPTheory.Paper09.instIsProbabilityMeasureDpMFEncoderMech` |
| L11265 | `theorem` | `DPTheory.Paper09.measurable_mulVec` |
| L11271 | `theorem` | `DPTheory.Paper09.instIsProbabilityMeasureDpMFReleaseMech` |
| L11278 | `theorem` | `DPTheory.Paper09.dpMFEncoderMech_eq_shift` |
| L11290 | `theorem` | `DPTheory.Paper09.dpMFReleaseMech_eq_shift` |
| L11304 | `def` | `DPTheory.Paper09.calibratedInfRMSE` |
| L11309 | `def` | `DPTheory.Paper09.calibratedFrobRMSE` |
| L11317 | `theorem` | `DPTheory.Paper09.dpMFReleaseMech_coord_variance` |
| L11331 | `theorem` | `DPTheory.Paper09.dpMFReleaseMech_coord_mse` |
| L11398 | `theorem` | `DPTheory.Paper09.dpMFReleaseMech_total_mse` |
| L11449 | `theorem` | `DPTheory.Paper09.calibratedRMSE_sq_eq_release_mse` |
| L11483 | `theorem` | `DPTheory.Paper09.lintegral_pi_prod` |
| L11523 | `theorem` | `DPTheory.Paper09.pi_withDensity_eq` |
| L11552 | `theorem` | `DPTheory.Paper09.renyiDiv_pi_gaussianReal` |
| L11678 | `theorem` | `DPTheory.Paper09.dpMFEncoderMech_probZCDP` |
| L11716 | `theorem` | `DPTheory.Paper09.dpMFEncoderMech_zcdp_tight` |
| L11744 | `theorem` | `DPTheory.Paper09.renyiDiv_map_le` |
| L11908 | `theorem` | `DPTheory.Paper09.zcdp_postprocess_map` |
| L11916 | `theorem` | `DPTheory.Paper09.dpMFReleaseMech_probZCDP_of_encoder` |
| L11927 | `theorem` | `DPTheory.Paper09.pi_gaussianReal_map_isometry` |
| L12022 | `theorem` | `DPTheory.Paper09.dpMFReleaseMech_zcdp_exists_projected_encoder` |
| L12249 | `theorem` | `DPTheory.Paper09.dpMF_zcdp_monotone_lower_bound` |
| L12307 | `theorem` | `DPTheory.Paper09.dpMF_zcdp_interleaved_toeplitz_lower_bound` |
