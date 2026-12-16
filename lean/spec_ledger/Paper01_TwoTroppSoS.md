# Kernel SpecAudit Ledger: `Paper01_TwoTroppSoS.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper01_TwoTroppSoS.lean` |
| Module | `DPTheory.Papers.Paper01_TwoTroppSoS` |
| SHA-256 | `f31718e8a311dec20514b59c2079bc588e38e46047de32b4b0e7ae73623a10ed` |
| Line Count | 12,253 |
| Total Local Kernel Declarations | 937 |
| User-Visible Declarations | 329 (329 public, 0 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 66 / 66 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 5 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (68)

### `DPTheory.Paper01.ScopeSet` (`abbrev`, L138)

```lean
abbrev DPTheory.Paper01.ScopeSet :
ℕ → ℕ → Type
:=
fun d k => { U // 1 ≤ U.card ∧ U.card ≤ k }
```

### `DPTheory.Paper01.MomentIdx` (`abbrev`, L141)

```lean
abbrev DPTheory.Paper01.MomentIdx :
ℕ → ℕ → Type
:=
fun d ℓ => { S // S.card ≤ ℓ }
```

### `DPTheory.Paper01.HalfScope` (`abbrev`, L144)

```lean
abbrev DPTheory.Paper01.HalfScope :
ℕ → ℕ → Type
:=
fun d r => DPTheory.Paper01.MomentIdx d r
```

### `DPTheory.Paper01.hCard` (`def`, L147)

```lean
def DPTheory.Paper01.hCard :
ℕ → ℕ → ℕ
:=
fun d r => Fintype.card (DPTheory.Paper01.HalfScope d r)
```

### `DPTheory.Paper01.IsProbDist` (`def`, L150)

```lean
def DPTheory.Paper01.IsProbDist :
{α : Type u_1} → [Fintype α] → (α → ℝ) → Prop
:=
fun {α} [Fintype α] W => (∀ (x : α), 0 ≤ W x) ∧ ∑ x, W x = 1
```

### `DPTheory.Paper01.InKSoS` (`def`, L154)

```lean
def DPTheory.Paper01.InKSoS :
(d k : ℕ) → ℕ → (DPTheory.Paper01.ScopeSet d k → ℝ) → Prop
:=
fun d k ℓ Y =>
  ∃ M,
    M.PosSemidef ∧
      M ⟨∅, ⋯⟩ ⟨∅, ⋯⟩ = 1 ∧
        (∀ (I J I' J' : DPTheory.Paper01.MomentIdx d ℓ),
            symmDiff ↑I ↑J = symmDiff ↑I' ↑J' → M I J = M I' J') ∧
          ∀ (U : DPTheory.Paper01.ScopeSet d k) (I J : DPTheory.Paper01.MomentIdx d ℓ),
            symmDiff ↑I ↑J = ↑U → Y U = M I J
```

### `DPTheory.Paper01.stdGaussianMeasure` (`def`, L165)

```lean
def DPTheory.Paper01.stdGaussianMeasure :
(ι : Type u_1) → [Fintype ι] → MeasureTheory.Measure (ι → ℝ)
:=
fun ι [Fintype ι] => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.Paper01.matrixVarianceParam` (`def`, L173)

```lean
def DPTheory.Paper01.matrixVarianceParam :
{ι : Type u_1} →
  {ι₁ : Type u_2} →
    {ι₂ : Type u_3} →
      [Fintype ι] →
        [Fintype ι₁] → [Fintype ι₂] → [DecidableEq ι₁] → [DecidableEq ι₂] → (ι → Matrix ι₁ ι₂ ℝ) → ℝ
:=
fun {ι} {ι₁} {ι₂} [Fintype ι] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] B =>
  max ‖∑ i, B i * (B i).transpose‖ ‖∑ i, (B i).transpose * B i‖
```

### `DPTheory.Paper01.GrothendieckBound` (`structure`, L182)

```lean
structure DPTheory.Paper01.GrothendieckBound : Prop where
  .exists_const : DPTheory.Paper01.GrothendieckBound →
  ∃ K_G,
    0 ≤ K_G ∧
      K_G < 1.783 ∧
        ∀ {ι₁ ι₂ N : Type} [inst : Fintype ι₁] [inst_1 : Fintype ι₂] [inst_2 : Fintype N]
          (A : ι₁ → ι₂ → ℝ) (u : ι₁ → N → ℝ) (v : ι₂ → N → ℝ),
          (∀ (i : ι₁), ∑ k, u i k ^ 2 = 1) →
            (∀ (j : ι₂), ∑ k, v j k ^ 2 = 1) →
              ∃ x z,
                ∑ i, ∑ j, A i j * ∑ k, u i k * v j k ≤
                  K_G *
                    ∑ i, ∑ j, (A i j * if x i = true then 1 else -1) * if z j = true then 1 else -1
```

### `DPTheory.Paper01.TroppMGS` (`structure`, L198)

```lean
structure DPTheory.Paper01.TroppMGS : Prop where
  .bound : DPTheory.Paper01.TroppMGS →
  ∀ {ι ι₁ ι₂ : Type} [inst : Fintype ι] [inst_1 : Fintype ι₁] [inst_2 : Fintype ι₂]
    [inst_3 : DecidableEq ι₁] [inst_4 : DecidableEq ι₂],
    2 ≤ Fintype.card ι₁ + Fintype.card ι₂ →
      ∀ (B : ι → Matrix ι₁ ι₂ ℝ),
        ∫ (g : ι → ℝ), ‖∑ i, g i • B i‖ ∂DPTheory.Paper01.stdGaussianMeasure ι ≤
          √(2 * DPTheory.Paper01.matrixVarianceParam B *
              Real.log (↑(Fintype.card ι₁) + ↑(Fintype.card ι₂)))
```

### `DPTheory.Paper01.BorellTIS` (`structure`, L211)

```lean
structure DPTheory.Paper01.BorellTIS : Prop where
  .tail : DPTheory.Paper01.BorellTIS →
  ∀ {ι : Type} [inst : Fintype ι] (F : (ι → ℝ) → ℝ) {L s : ℝ},
    0 < L →
      0 ≤ s →
        (∀ (g g' : ι → ℝ), |F g - F g'| ≤ L * √(∑ i, (g i - g' i) ^ 2)) →
          (DPTheory.Paper01.stdGaussianMeasure ι).real
              {g | F g - ∫ (g' : ι → ℝ), F g' ∂DPTheory.Paper01.stdGaussianMeasure ι ≥ s} ≤
            Real.exp (-s ^ 2 / (2 * L ^ 2))
```

### `DPTheory.Paper01.EncTriple` (`abbrev`, L938)

```lean
abbrev DPTheory.Paper01.EncTriple :
ℕ → ℕ → Type
:=
fun d r => Fin d × DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r
```

### `DPTheory.Paper01.encodeScope` (`def`, L941)

```lean
def DPTheory.Paper01.encodeScope :
(d r : ℕ) → DPTheory.Paper01.ScopeSet d (2 * r + 1) → DPTheory.Paper01.EncTriple d r
:=
fun d r U =>
  let a := (↑U).min' ⋯;
  let L := ((↑U).erase a).sort fun x1 x2 => x1 ≤ x2;
  have b := ⟨(List.take r L).toFinset, ⋯⟩;
  have c := ⟨(List.drop r L).toFinset, ⋯⟩;
  (a, b, c)
```

### `DPTheory.Paper01.extWeight` (`def`, L1044)

```lean
def DPTheory.Paper01.extWeight :
{d r : ℕ} → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → DPTheory.Paper01.EncTriple d r → ℝ
:=
fun {d r} W e => if h : ∃ U, DPTheory.Paper01.encodeScope d r U = e then W h.choose else 0
```

### `DPTheory.Paper01.peelThreshold` (`def`, L1086)

```lean
def DPTheory.Paper01.peelThreshold :
ℕ → ℕ → ℝ
:=
fun d r => 1 / (↑(DPTheory.Paper01.hCard d r) * √↑d)
```

### `DPTheory.Paper01.regFloor` (`def`, L1090)

```lean
def DPTheory.Paper01.regFloor :
ℕ → ℕ → ℝ
:=
fun d r => ↑d / ↑(DPTheory.Paper01.hCard d r) ^ 2
```

### `DPTheory.Paper01.margAB` (`def`, L1106)

```lean
def DPTheory.Paper01.margAB :
{d r : ℕ} → (DPTheory.Paper01.EncTriple d r → ℝ) → Fin d → DPTheory.Paper01.HalfScope d r → ℝ
:=
fun {d r} W_E a b => ∑ c, W_E (a, b, c)
```

### `DPTheory.Paper01.margAC` (`def`, L1110)

```lean
def DPTheory.Paper01.margAC :
{d r : ℕ} → (DPTheory.Paper01.EncTriple d r → ℝ) → Fin d → DPTheory.Paper01.HalfScope d r → ℝ
:=
fun {d r} W_E a c => ∑ b, W_E (a, b, c)
```

### `DPTheory.Paper01.heavyAB` (`def`, L1113)

```lean
def DPTheory.Paper01.heavyAB :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → Finset (Fin d × DPTheory.Paper01.HalfScope d r)
:=
fun {d r} W =>
  {p |
    DPTheory.Paper01.peelThreshold d r <
      DPTheory.Paper01.margAB (DPTheory.Paper01.extWeight W) p.1 p.2}
```

### `DPTheory.Paper01.heavyAC` (`def`, L1119)

```lean
def DPTheory.Paper01.heavyAC :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → Finset (Fin d × DPTheory.Paper01.HalfScope d r)
:=
fun {d r} W =>
  {p |
    DPTheory.Paper01.peelThreshold d r <
      DPTheory.Paper01.margAC (DPTheory.Paper01.extWeight W) p.1 p.2}
```

### `DPTheory.Paper01.remSet` (`def`, L1212)

```lean
def DPTheory.Paper01.remSet :
{d r : ℕ} → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → Finset (DPTheory.Paper01.EncTriple d r)
:=
fun {d r} W =>
  {e | (e.1, e.2.1) ∉ DPTheory.Paper01.heavyAB W ∧ (e.1, e.2.2) ∉ DPTheory.Paper01.heavyAC W}
```

### `DPTheory.Paper01.sosSupOn` (`def`, L1216)

```lean
def DPTheory.Paper01.sosSupOn :
{d r : ℕ} →
  Finset (DPTheory.Paper01.EncTriple d r) →
    (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → (DPTheory.Paper01.EncTriple d r → ℝ) → ℝ
:=
fun {d r} S W g =>
  sSup
    {v |
      ∃ Y,
        DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y ∧
          v =
            ∑ U,
              if DPTheory.Paper01.encodeScope d r U ∈ S then
                √(W U) * g (DPTheory.Paper01.encodeScope d r U) * Y U
              else 0}
```

### `DPTheory.Paper01.regWeight` (`def`, L1949)

```lean
def DPTheory.Paper01.regWeight :
{d r : ℕ} → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → DPTheory.Paper01.EncTriple d r → ℝ
:=
fun {d r} W e => if e ∈ DPTheory.Paper01.remSet W then DPTheory.Paper01.extWeight W e else 0
```

### `DPTheory.Paper01.sliceWeight` (`def`, L2004)

```lean
def DPTheory.Paper01.sliceWeight :
{d r : ℕ} → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → Fin d → ℝ
:=
fun {d r} W a => ∑ b, ∑ c, DPTheory.Paper01.regWeight W (a, b, c)
```

### `DPTheory.Paper01.shiftedAlpha` (`def`, L2008)

```lean
def DPTheory.Paper01.shiftedAlpha :
{d r : ℕ} → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → Fin d → ℝ
:=
fun {d r} W a => DPTheory.Paper01.sliceWeight W a + 1 / ↑d
```

### `DPTheory.Paper01.varProxyV1` (`def`, L2451)

```lean
def DPTheory.Paper01.varProxyV1 :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r → ℝ
:=
fun {d r} W p =>
  ∑ a,
    DPTheory.Paper01.margAB (DPTheory.Paper01.regWeight W) a p.1 *
        DPTheory.Paper01.margAB (DPTheory.Paper01.regWeight W) a p.2 /
      DPTheory.Paper01.shiftedAlpha W a ^ 2
```

### `DPTheory.Paper01.varProxyV2` (`def`, L2458)

```lean
def DPTheory.Paper01.varProxyV2 :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r → ℝ
:=
fun {d r} W q =>
  ∑ a,
    DPTheory.Paper01.margAC (DPTheory.Paper01.regWeight W) a q.1 *
        DPTheory.Paper01.margAC (DPTheory.Paper01.regWeight W) a q.2 /
      DPTheory.Paper01.shiftedAlpha W a ^ 2
```

### `DPTheory.Paper01.precondU` (`def`, L2463)

```lean
def DPTheory.Paper01.precondU :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r → ℝ
:=
fun {d r} W p => DPTheory.Paper01.varProxyV1 W p + DPTheory.Paper01.regFloor d r
```

### `DPTheory.Paper01.precondV` (`def`, L2467)

```lean
def DPTheory.Paper01.precondV :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r → ℝ
:=
fun {d r} W q => DPTheory.Paper01.varProxyV2 W q + DPTheory.Paper01.regFloor d r
```

### `DPTheory.Paper01.Mij` (`def`, L3076)

```lean
def DPTheory.Paper01.Mij :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    DPTheory.Paper01.EncTriple d r →
      DPTheory.Paper01.EncTriple d r →
        Matrix (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
          (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r) ℝ
:=
fun {d r} W i j p q =>
  if i.1 = j.1 ∧ p = (i.2.1, j.2.1) ∧ q = (i.2.2, j.2.2) then
    √(DPTheory.Paper01.regWeight W i * DPTheory.Paper01.regWeight W j) /
      (DPTheory.Paper01.shiftedAlpha W i.1 *
        √(DPTheory.Paper01.precondU W p * DPTheory.Paper01.precondV W q))
  else 0
```

### `DPTheory.Paper01.RmatJ` (`def`, L3555)

```lean
def DPTheory.Paper01.RmatJ :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    DPTheory.Paper01.EncTriple d r →
      Matrix (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
        (DPTheory.Paper01.EncTriple d r ×
          DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
        ℝ
:=
fun {d r} W j p x =>
  match x with
  | (i, q) => DPTheory.Paper01.Mij W i j p q
```

### `DPTheory.Paper01.CmatJ` (`def`, L3560)

```lean
def DPTheory.Paper01.CmatJ :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    DPTheory.Paper01.EncTriple d r →
      Matrix
        (DPTheory.Paper01.EncTriple d r ×
          DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
        (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r) ℝ
:=
fun {d r} W j x q =>
  match x with
  | (i, p) => DPTheory.Paper01.Mij W i j p q
```

### `DPTheory.Paper01.Mcol` (`def`, L3592)

```lean
def DPTheory.Paper01.Mcol :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    Matrix
      (DPTheory.Paper01.EncTriple d r ×
        DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
      (DPTheory.Paper01.EncTriple d r ×
        DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
      ℝ
:=
fun {d r} W x x_1 =>
  match x with
  | (i, p) =>
    match x_1 with
    | (j, q) => DPTheory.Paper01.Mij W i j p q
```

### `DPTheory.Paper01.Mrow` (`def`, L3598)

```lean
def DPTheory.Paper01.Mrow :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    Matrix
      (DPTheory.Paper01.EncTriple d r ×
        DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
      (DPTheory.Paper01.EncTriple d r ×
        DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
      ℝ
:=
fun {d r} W x x_1 =>
  match x with
  | (j, p) =>
    match x_1 with
    | (i, q) => DPTheory.Paper01.Mij W i j p q
```

### `DPTheory.Paper01.sosWidth` (`def`, L4841)

```lean
def DPTheory.Paper01.sosWidth :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → ℝ
:=
fun {d r} W g =>
  sSup {v | ∃ Y, DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y ∧ v = ∑ U, √(W U) * g U * Y U}
```

### `DPTheory.Paper01.rademacherSign` (`def`, L5037)

```lean
def DPTheory.Paper01.rademacherSign :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.Paper01.rademacherPMF` (`def`, L5049)

```lean
def DPTheory.Paper01.rademacherPMF :
(m : ℕ) → PMF (Fin m → Bool)
:=
fun m => PMF.ofFintype (fun x => (2 ^ m)⁻¹) ⋯
```

### `DPTheory.Paper01.rademacherMeasure` (`def`, L5056)

```lean
def DPTheory.Paper01.rademacherMeasure :
(m : ℕ) → MeasureTheory.Measure (Fin m → Bool)
:=
fun m => (DPTheory.Paper01.rademacherPMF m).toMeasure
```

### `DPTheory.Paper01.xorZ` (`def`, L5093)

```lean
def DPTheory.Paper01.xorZ :
{d r m : ℕ} → (Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) → (Fin m → ℝ) → ℝ
:=
fun {d r m} e c =>
  sSup {v | ∃ Y, DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y ∧ v = ∑ j, c j * Y (e j)}
```

### `DPTheory.Paper01.xorVal` (`def`, L5100)

```lean
def DPTheory.Paper01.xorVal :
{d r m : ℕ} → (Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) → (Fin m → Bool) → ℝ
:=
fun {d r m} e ξ =>
  1 / 2 +
    sSup
        {v |
          ∃ y,
            v =
              ∑ j,
                DPTheory.Paper01.rademacherSign (ξ j) *
                  ∏ i ∈ ↑(e j), if y i = true then 1 else -1} /
      (2 * ↑m)
```

### `DPTheory.Paper01.xorAlg` (`def`, L5203)

```lean
def DPTheory.Paper01.xorAlg :
{d r m : ℕ} → (Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) → (Fin m → Bool) → ℝ
:=
fun {d r m} e ξ =>
  1 / 2 + (DPTheory.Paper01.xorZ e fun j => DPTheory.Paper01.rademacherSign (ξ j)) / (2 * ↑m)
```

### `DPTheory.Paper01.scopeWeight` (`def`, L5872)

```lean
def DPTheory.Paper01.scopeWeight :
{d r m : ℕ} →
  (Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) → DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ
:=
fun {d r m} e U => ↑{j | e j = U}.card / ↑m
```

### `DPTheory.Paper01.rowSign` (`def`, L7554)

```lean
def DPTheory.Paper01.rowSign :
{d : ℕ} → (Fin d → Bool) → Fin d → ℝ
:=
fun {d} x i => if x i = true then 1 else -1
```

### `DPTheory.Paper01.empiricalParity` (`def`, L7558)

```lean
def DPTheory.Paper01.empiricalParity :
{n d k : ℕ} → (Fin n → Fin d → Bool) → DPTheory.Paper01.ScopeSet d k → ℝ
:=
fun {n d k} D U => 1 / ↑n * ∑ t, ∏ i ∈ ↑U, DPTheory.Paper01.rowSign (D t) i
```

### `DPTheory.Paper01.marginalQuery` (`def`, L7632)

```lean
def DPTheory.Paper01.marginalQuery :
{n d : ℕ} → (Fin n → Fin d → Bool) → Finset (Fin d) → (Fin d → Bool) → ℝ
:=
fun {n d} D S b => 1 / ↑n * ∑ t, if ∀ j ∈ S, D t j = b j then 1 else 0
```

### `DPTheory.Paper01.fourierMarginal` (`def`, L7637)

```lean
def DPTheory.Paper01.fourierMarginal :
{d k : ℕ} →
  (DPTheory.Paper01.ScopeSet d k → ℝ) → (S : Finset (Fin d)) → S.card ≤ k → (Fin d → Bool) → ℝ
:=
fun {d k} T S _hS b =>
  1 / 2 ^ S.card *
    (1 +
      ∑ U ∈ S.powerset.erase ∅,
        if hU : 1 ≤ U.card ∧ U.card ≤ k then (∏ j ∈ U, DPTheory.Paper01.rowSign b j) * T ⟨U, hU⟩
        else 0)
```

### `DPTheory.Paper01.rampLoss` (`def`, L7766)

```lean
def DPTheory.Paper01.rampLoss :
ℝ → ℝ → ℝ → ℝ
:=
fun α T_hat μ => max 0 (min 1 ((|T_hat - μ| - α / 2) / (α / 4)))
```

### `DPTheory.Paper01.IsMedian` (`def`, L8196)

```lean
def DPTheory.Paper01.IsMedian :
{T : ℕ} → (Fin T → ℝ) → ℝ → Prop
:=
fun {T} x v => T ≤ 2 * {t | x t ≤ v}.card ∧ T ≤ 2 * {t | v ≤ x t}.card
```

### `DPTheory.Paper01.orderStat` (`def`, L8246)

```lean
def DPTheory.Paper01.orderStat :
{T : ℕ} → (k : ℕ) → 1 ≤ k → k ≤ T → (Fin T → ℝ) → ℝ
:=
fun {T} k hk1 hkT x => (Finset.powersetCard k Finset.univ).attach.inf' ⋯ fun S => (↑S).sup' ⋯ x
```

### `DPTheory.Paper01.coordMedian` (`def`, L8322)

```lean
def DPTheory.Paper01.coordMedian :
{T : ℕ} → 1 ≤ T → (Fin T → ℝ) → ℝ
:=
fun {T} hT x =>
  (DPTheory.Paper01.orderStat ((T + 1) / 2) ⋯ ⋯ x + DPTheory.Paper01.orderStat (T / 2 + 1) ⋯ ⋯ x) /
    2
```

### `DPTheory.Paper01.projObj` (`def`, L8599)

```lean
def DPTheory.Paper01.projObj :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
      (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → ℝ
:=
fun {d r} W_hat T_tilde Y => ∑ U, if W_hat U > 0 then W_hat U * (Y U - T_tilde U) ^ 2 else 0
```

### `DPTheory.Paper01.inKSoSDenseSeq` (`def`, L8629)

```lean
def DPTheory.Paper01.inKSoSDenseSeq :
(d r : ℕ) → ℕ → { Y // DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y }
:=
fun d r => ⋯.choose
```

### `DPTheory.Paper01.sosProj` (`def`, L8657)

```lean
def DPTheory.Paper01.sosProj :
{d r S : ℕ} →
  (α : ℝ) →
    0 < α →
      (Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)) →
        (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ
:=
fun {d r S} α hα u T_tilde => ↑(DPTheory.Paper01.inKSoSDenseSeq d r (Nat.find ⋯))
```

### `DPTheory.Paper01.boostW` (`def`, L8741)

```lean
def DPTheory.Paper01.boostW :
ℕ → ℕ → ℝ
:=
fun d r =>
  14 * ↑d ^ (1 / 4) *
    √(↑(DPTheory.Paper01.hCard d r) * Real.log (2 * ↑(DPTheory.Paper01.hCard d r)))
```

### `DPTheory.Paper01.boostT` (`def`, L8745)

```lean
def DPTheory.Paper01.boostT :
ℕ → ℕ → ℕ
:=
fun d r => ⌈11 * Real.log ↑(Fintype.card (DPTheory.Paper01.ScopeSet d (2 * r + 1)))⌉₊
```

### `DPTheory.Paper01.boostS` (`def`, L8749)

```lean
def DPTheory.Paper01.boostS :
ℕ → ℕ → ℝ → ℝ → ℕ
:=
fun d r α β =>
  ⌈5 * 10 ^ 5 *
      (DPTheory.Paper01.boostW d r ^ 2 / α ^ 2 +
        Real.log (4 * ↑(DPTheory.Paper01.boostT d r) / (β / 2)))⌉₊
```

### `DPTheory.Paper01.boostNPriv` (`def`, L8753)

```lean
def DPTheory.Paper01.boostNPriv :
ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun d r ε δ α β =>
  32 * √↑(DPTheory.Paper01.boostS d r α β) * ↑(DPTheory.Paper01.boostT d r) ^ (3 / 2) *
      √(Real.log (1 / (δ / 2))) /
    (ε * α)
```

### `DPTheory.Paper01.boostSigma0` (`def`, L8758)

```lean
def DPTheory.Paper01.boostSigma0 :
ℕ → ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun d r n ε δ => 8 * √(↑(DPTheory.Paper01.boostT d r) * Real.log (1 / (δ / 2))) / (ε * ↑n)
```

### `DPTheory.Paper01.RoundOut` (`abbrev`, L8878)

```lean
abbrev DPTheory.Paper01.RoundOut :
ℕ → ℕ → ℕ → Type
:=
fun d r S =>
  (Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)) × (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
```

### `DPTheory.Paper01.roundScore` (`def`, L8882)

```lean
def DPTheory.Paper01.roundScore :
{n d r S : ℕ} →
  ℕ →
    (α : ℝ) →
      0 < α →
        {t : ℕ} →
          (Fin t → DPTheory.Paper01.RoundOut d r S) →
            (Fin n → Fin d → Bool) → DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ
:=
fun {n d r S} T α hα {t} hist D U =>
  ∑ s with ↑s < T,
    DPTheory.Paper01.rampLoss α (DPTheory.Paper01.sosProj α hα (hist s).1 (hist s).2 U)
      (DPTheory.Paper01.empiricalParity D U)
```

### `DPTheory.Paper01.roundQueryPMF` (`def`, L8890)

```lean
def DPTheory.Paper01.roundQueryPMF :
{n d r S : ℕ} →
  2 ≤ d →
    1 ≤ r →
      ℕ →
        (α : ℝ) →
          0 < α →
            {t : ℕ} →
              (Fin t → DPTheory.Paper01.RoundOut d r S) →
                (Fin n → Fin d → Bool) → PMF (DPTheory.Paper01.ScopeSet d (2 * r + 1))
:=
fun {n d r S} hd _hr T α hα {t} hist D =>
  DPTheory.expMechPMF (DPTheory.Paper01.roundScore T α hα hist) (8 * ↑T / (α * ↑n))
    (8 * ↑T / (α * ↑n)) D
```

### `DPTheory.Paper01.weightedGaussMeasure` (`def`, L8900)

```lean
def DPTheory.Paper01.weightedGaussMeasure :
{n d r S : ℕ} →
  ℝ →
    (Fin n → Fin d → Bool) →
      (Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)) →
        MeasureTheory.Measure (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
:=
fun {n d r S} σ₀ D u =>
  MeasureTheory.Measure.pi fun U =>
    if 0 < DPTheory.Paper01.scopeWeight u U then
      ProbabilityTheory.gaussianReal (DPTheory.Paper01.empiricalParity D U)
        (σ₀ ^ 2 / DPTheory.Paper01.scopeWeight u U).toNNReal
    else ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.Paper01.weightedGaussKernel` (`def`, L8923)

```lean
def DPTheory.Paper01.weightedGaussKernel :
{n d r S : ℕ} →
  ℝ →
    (Fin n → Fin d → Bool) →
      ProbabilityTheory.Kernel (Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1))
        (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
:=
fun {n d r S} σ₀ D => { toFun := DPTheory.Paper01.weightedGaussMeasure σ₀ D, measurable' := ⋯ }
```

### `DPTheory.Paper01.boostRoundKernel` (`def`, L9003)

```lean
def DPTheory.Paper01.boostRoundKernel :
{n d r S : ℕ} →
  2 ≤ d →
    1 ≤ r →
      ℕ →
        (α : ℝ) →
          0 < α →
            ℝ →
              (t : ℕ) →
                (Fin n → Fin d → Bool) →
                  ProbabilityTheory.Kernel (Fin t → DPTheory.Paper01.RoundOut d r S)
                    (DPTheory.Paper01.RoundOut d r S)
:=
fun {n d r S} hd hr T α hα σ₀ t D =>
  {
    toFun := fun hist =>
      (MeasureTheory.Measure.pi fun x =>
            (DPTheory.Paper01.roundQueryPMF hd hr T α hα hist D).toMeasure).compProd
        (DPTheory.Paper01.weightedGaussKernel σ₀ D),
    measurable' := ⋯ }
```

### `DPTheory.Paper01.boostingTranscript` (`def`, L9081)

```lean
def DPTheory.Paper01.boostingTranscript :
(d r n : ℕ) →
  2 ≤ d →
    1 ≤ r →
      ℝ →
        ℝ →
          (α β : ℝ) →
            0 < α →
              (Fin n → Fin d → Bool) →
                MeasureTheory.Measure
                  (Fin (DPTheory.Paper01.boostT d r) →
                    DPTheory.Paper01.RoundOut d r (DPTheory.Paper01.boostS d r α β))
:=
fun d r n hd hr ε δ α β hα0 D =>
  DPTheory.adaptivePi
    (fun t E =>
      DPTheory.Paper01.boostRoundKernel hd hr (DPTheory.Paper01.boostT d r) α hα0
        (DPTheory.Paper01.boostSigma0 d r n ε δ) t E)
    (DPTheory.Paper01.boostT d r) D
```

### `DPTheory.Paper01.boostingPostprocess` (`def`, L9193)

```lean
def DPTheory.Paper01.boostingPostprocess :
{d r S : ℕ} →
  (T : ℕ) →
    1 ≤ T →
      (α : ℝ) →
        0 < α →
          (Fin T → DPTheory.Paper01.RoundOut d r S) → DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ
:=
fun {d r S} T hT α hα tr U =>
  DPTheory.Paper01.coordMedian hT fun t => DPTheory.Paper01.sosProj α hα (tr t).1 (tr t).2 U
```

### `DPTheory.Paper01.boostingMech` (`def`, L9209)

```lean
def DPTheory.Paper01.boostingMech :
(d r n : ℕ) →
  2 ≤ d →
    1 ≤ r →
      ℝ →
        ℝ →
          (α : ℝ) →
            ℝ →
              0 < α →
                (Fin n → Fin d → Bool) →
                  MeasureTheory.Measure (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
:=
fun d r n hd hr ε δ α β hα0 D =>
  if ↑n < DPTheory.Paper01.boostNPriv d r ε δ α β then MeasureTheory.Measure.dirac fun x => 0
  else
    MeasureTheory.Measure.map
      (DPTheory.Paper01.boostingPostprocess (DPTheory.Paper01.boostT d r) ⋯ α hα0)
      (DPTheory.Paper01.boostingTranscript d r n hd hr ε δ α β hα0 D)
```

### `DPTheory.Paper01.genGap` (`def`, L10175)

```lean
def DPTheory.Paper01.genGap :
{n d r S : ℕ} →
  (Fin n → Fin d → Bool) →
    ℝ →
      PMF (DPTheory.Paper01.ScopeSet d (2 * r + 1)) →
        (Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)) → ℝ
:=
fun {n d r S} D α W u =>
  sSup
    {v |
      ∃ Y,
        DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y ∧
          v =
            ∑ U,
                (W U).toReal *
                  DPTheory.Paper01.rampLoss α (Y U) (DPTheory.Paper01.empiricalParity D U) -
              1 / ↑S *
                ∑ i,
                  DPTheory.Paper01.rampLoss α (Y (u i)) (DPTheory.Paper01.empiricalParity D (u i))}
```

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (20)

### `DPTheory.Paper01.contraction1_row_variance` (`theorem`, L3707)

```lean
theorem DPTheory.Paper01.contraction1_row_variance :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ‖∑ i, ∑ j, DPTheory.Paper01.Mij W i j * (DPTheory.Paper01.Mij W i j).transpose‖ ≤
            1 / DPTheory.Paper01.regFloor d r
```

### `DPTheory.Paper01.contraction2_col_variance` (`theorem`, L3843)

```lean
theorem DPTheory.Paper01.contraction2_col_variance :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ‖∑ i, ∑ j, (DPTheory.Paper01.Mij W i j).transpose * DPTheory.Paper01.Mij W i j‖ ≤
            1 / DPTheory.Paper01.regFloor d r
```

### `DPTheory.Paper01.contraction3_mixed_col_norm` (`theorem`, L4004)

```lean
theorem DPTheory.Paper01.contraction3_mixed_col_norm :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ‖DPTheory.Paper01.Mcol W‖ ^ 2 ≤ 1 / DPTheory.Paper01.regFloor d r ∧
            ‖∑ j, DPTheory.Paper01.CmatJ W j * (DPTheory.Paper01.CmatJ W j).transpose‖ ≤
              1 / DPTheory.Paper01.regFloor d r
```

### `DPTheory.Paper01.contraction4_mixed_row_norm` (`theorem`, L4267)

```lean
theorem DPTheory.Paper01.contraction4_mixed_row_norm :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ‖DPTheory.Paper01.Mrow W‖ ^ 2 ≤ 1 / DPTheory.Paper01.regFloor d r ∧
            ‖∑ j, (DPTheory.Paper01.RmatJ W j).transpose * DPTheory.Paper01.RmatJ W j‖ ≤
              1 / DPTheory.Paper01.regFloor d r
```

### `DPTheory.Paper01.theorem1_uniform_weighted_sos_width` (`theorem`, L4855)

```lean
theorem DPTheory.Paper01.theorem1_uniform_weighted_sos_width :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          DPTheory.Paper01.GrothendieckBound →
            DPTheory.Paper01.TroppMGS →
              ∫ (g : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
                  DPTheory.Paper01.sosWidth W
                    g ∂DPTheory.Paper01.stdGaussianMeasure
                    (DPTheory.Paper01.ScopeSet d (2 * r + 1)) ≤
                14 * ↑d ^ (1 / 4) *
                  √(↑(DPTheory.Paper01.hCard d r) * Real.log (2 * ↑(DPTheory.Paper01.hCard d r)))
```

### `DPTheory.Paper01.theorem1_k3_bound` (`theorem`, L4954)

```lean
theorem DPTheory.Paper01.theorem1_k3_bound :
∀ {d : ℕ},
  2 ≤ d →
    ∀ {W : DPTheory.Paper01.ScopeSet d 3 → ℝ},
      DPTheory.Paper01.IsProbDist W →
        DPTheory.Paper01.GrothendieckBound →
          DPTheory.Paper01.TroppMGS →
            ∫ (g : DPTheory.Paper01.ScopeSet d 3 → ℝ),
                DPTheory.Paper01.sosWidth W
                  g ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.ScopeSet d 3) ≤
              20 * ↑d ^ (3 / 4) * √(Real.log (2 * ↑d))
```

### `DPTheory.Paper01.corollary1_semirandom_odd_k_xor` (`theorem`, L6411)

```lean
theorem DPTheory.Paper01.corollary1_semirandom_odd_k_xor :
∀ {d r m : ℕ},
  2 ≤ d →
    1 ≤ r →
      1 ≤ m →
        ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) {ε δ_fail : ℝ},
          0 < ε →
            0 < δ_fail →
              δ_fail < 1 →
                (196 * Real.pi * √↑d * ↑(DPTheory.Paper01.hCard d r) *
                          Real.log (2 * ↑(DPTheory.Paper01.hCard d r)) +
                        4 * Real.log (1 / δ_fail)) /
                      ε ^ 2 ≤
                    ↑m →
                  DPTheory.Paper01.GrothendieckBound →
                    DPTheory.Paper01.TroppMGS →
                      (∀ (ξ : Fin m → Bool),
                          DPTheory.Paper01.xorVal e ξ ≤ DPTheory.Paper01.xorAlg e ξ) ∧
                        1 - δ_fail ≤
                            (DPTheory.Paper01.rademacherMeasure m).real
                              {ξ | DPTheory.Paper01.xorAlg e ξ ≤ 1 / 2 + ε / 2} ∧
                          ∀ (algHat : (Fin m → Bool) → ℝ),
                            (∀ (ξ : Fin m → Bool),
                                DPTheory.Paper01.xorAlg e ξ ≤ algHat ξ ∧
                                  algHat ξ ≤ DPTheory.Paper01.xorAlg e ξ + ε / 2) →
                              (∀ (ξ : Fin m → Bool), DPTheory.Paper01.xorVal e ξ ≤ algHat ξ) ∧
                                1 - δ_fail ≤
                                  (DPTheory.Paper01.rademacherMeasure m).real
                                    {ξ | algHat ξ ≤ 1 / 2 + ε}
```

### `DPTheory.Paper01.corollary1_k3_bound` (`theorem`, L6538)

```lean
theorem DPTheory.Paper01.corollary1_k3_bound :
∀ {d m : ℕ},
  2 ≤ d →
    1 ≤ m →
      ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d 3) {ε δ_fail : ℝ},
        0 < ε →
          0 < δ_fail →
            δ_fail < 1 →
              (400 * Real.pi * ↑d ^ (3 / 2) * Real.log (2 * ↑d) + 4 * Real.log (1 / δ_fail)) /
                    ε ^ 2 ≤
                  ↑m →
                DPTheory.Paper01.GrothendieckBound →
                  DPTheory.Paper01.TroppMGS →
                    (∀ (ξ : Fin m → Bool),
                        DPTheory.Paper01.xorVal e ξ ≤ DPTheory.Paper01.xorAlg e ξ) ∧
                      1 - δ_fail ≤
                          (DPTheory.Paper01.rademacherMeasure m).real
                            {ξ | DPTheory.Paper01.xorAlg e ξ ≤ 1 / 2 + ε / 2} ∧
                        ∀ (algHat : (Fin m → Bool) → ℝ),
                          (∀ (ξ : Fin m → Bool),
                              DPTheory.Paper01.xorAlg e ξ ≤ algHat ξ ∧
                                algHat ξ ≤ DPTheory.Paper01.xorAlg e ξ + ε / 2) →
                            (∀ (ξ : Fin m → Bool), DPTheory.Paper01.xorVal e ξ ≤ algHat ξ) ∧
                              1 - δ_fail ≤
                                (DPTheory.Paper01.rademacherMeasure m).real
                                  {ξ | algHat ξ ≤ 1 / 2 + ε}
```

### `DPTheory.Paper01.zcdp_to_approxDP` (`theorem`, L6614)

```lean
theorem DPTheory.Paper01.zcdp_to_approxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ρ δ' : ℝ} [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)],
  0 < ρ →
    0 < δ' →
      δ' < 1 → DPTheory.ZCDP M Adj ρ → DPTheory.ApproxDP M Adj (ρ + 2 * √(ρ * Real.log (1 / δ'))) δ'
```

### `DPTheory.Paper01.pureDP_to_zcdp_pmf` (`theorem`, L6754)

```lean
theorem DPTheory.Paper01.pureDP_to_zcdp_pmf :
∀ {α : Type u_1} {Ω : Type u_2} [Fintype Ω] [inst : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  {P : α → PMF Ω} {Adj : α → α → Prop} {ε₀ : ℝ},
  (∀ (x y : α), Adj x y → Adj y x) →
    0 ≤ ε₀ →
      DPTheory.PureDP (fun x => (P x).toMeasure) Adj ε₀ →
        DPTheory.ZCDP (fun x => (P x).toMeasure) Adj (ε₀ ^ 2 / 2)
```

### `DPTheory.Paper01.approxDP_of_tvProb` (`theorem`, L7202)

```lean
theorem DPTheory.Paper01.approxDP_of_tvProb :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M M' : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ε δ' τ : ℝ} [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)]
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M' x)],
  0 ≤ δ' →
    0 ≤ τ →
      DPTheory.ApproxDP M Adj ε δ' →
        (∀ (x : α), DPTheory.tvProb (M x) (M' x) ≤ τ) →
          DPTheory.ApproxDP M' Adj ε (δ' + (1 + Real.exp ε) * τ)
```

### `DPTheory.Paper01.queryDraw_pureDP_and_zcdp` (`theorem`, L7823)

```lean
theorem DPTheory.Paper01.queryDraw_pureDP_and_zcdp :
∀ {n d k T : ℕ},
  1 ≤ n →
    ∀ (hd : 1 ≤ d) (hk : 1 ≤ k),
      1 ≤ T →
        ∀ {α : ℝ},
          0 < α →
            ∀ prevCount ≤ T,
              ∀ (prevHat : Fin prevCount → DPTheory.Paper01.ScopeSet d k → ℝ),
                have score := fun D U =>
                  ∑ s,
                    DPTheory.Paper01.rampLoss α (prevHat s U)
                      (DPTheory.Paper01.empiricalParity D U);
                have Δ := 8 * ↑T / (α * ↑n);
                DPTheory.PureDP (fun D => (DPTheory.expMechPMF score Δ Δ D).toMeasure)
                    DPTheory.HammingAdj (8 * ↑T / (α * ↑n)) ∧
                  DPTheory.ZCDP (fun D => (DPTheory.expMechPMF score Δ Δ D).toMeasure)
                    DPTheory.HammingAdj (32 * ↑T ^ 2 / (α ^ 2 * ↑n ^ 2))
```

### `DPTheory.Paper01.theorem2_zcdp_budget_and_approxDP_conversion` (`theorem`, L7933)

```lean
theorem DPTheory.Paper01.theorem2_zcdp_budget_and_approxDP_conversion :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {Adj : α → α → Prop}
  {M M_rd : α → MeasureTheory.Measure β} [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)]
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M_rd x)] {S T n : ℕ},
  1 ≤ S →
    1 ≤ T →
      1 ≤ n →
        ∀ {ε δ α_err : ℝ},
          0 < ε →
            ε ≤ 1 →
              0 < δ →
                δ < 1 / 2 →
                  0 < α_err →
                    32 * √↑S * ↑T ^ (3 / 2) * √(Real.log (1 / (δ / 2))) / (ε * α_err) ≤ ↑n →
                      DPTheory.ZCDP M Adj
                          (↑S * ↑T * (32 * ↑T ^ 2 / (α_err ^ 2 * ↑n ^ 2)) +
                            ↑T *
                              (2 /
                                ((8 * √(↑T * Real.log (1 / (δ / 2))) / (ε * ↑n)) ^ 2 * ↑n ^ 2))) →
                        (∀ (x : α), DPTheory.tvProb (M x) (M_rd x) ≤ δ / (2 * (1 + Real.exp ε))) →
                          have δ' := δ / 2;
                          have σ₀ := 8 * √(↑T * Real.log (1 / δ')) / (ε * ↑n);
                          have ρ_tot :=
                            ↑S * ↑T * (32 * ↑T ^ 2 / (α_err ^ 2 * ↑n ^ 2)) +
                              ↑T * (2 / (σ₀ ^ 2 * ↑n ^ 2));
                          ρ_tot ≤ ε ^ 2 / (16 * Real.log (1 / δ')) ∧
                            DPTheory.ApproxDP M Adj ε (δ / 2) ∧ DPTheory.ApproxDP M_rd Adj ε δ
```

### `DPTheory.Paper01.theorem2_boosting_median_accuracy` (`theorem`, L8359)

```lean
theorem DPTheory.Paper01.theorem2_boosting_median_accuracy :
∀ {n d k T : ℕ},
  1 ≤ n →
    2 ≤ Fintype.card (DPTheory.Paper01.ScopeSet d k) →
      ∀ (D : Fin n → Fin d → Bool) {α : ℝ},
        0 < α →
          11 * Real.log ↑(Fintype.card (DPTheory.Paper01.ScopeSet d k)) ≤ ↑T →
            ∀ (That : Fin T → DPTheory.Paper01.ScopeSet d k → ℝ),
              (∀ (t : Fin T),
                  have s := fun U =>
                    ∑ j with ↑j < ↑t,
                      DPTheory.Paper01.rampLoss α (That j U) (DPTheory.Paper01.empiricalParity D U);
                  have Z := ∑ U, Real.exp (1 / 2 * s U);
                  ∑ U,
                      Real.exp (1 / 2 * s U) / Z *
                        DPTheory.Paper01.rampLoss α (That t U)
                          (DPTheory.Paper01.empiricalParity D U) ≤
                    1 / 4) →
                (∀ (U : DPTheory.Paper01.ScopeSet d k),
                    ↑{t | α < |That t U - DPTheory.Paper01.empiricalParity D U|}.card < ↑T / 2) ∧
                  ∀ (Tbar : DPTheory.Paper01.ScopeSet d k → ℝ),
                    (∀ (U : DPTheory.Paper01.ScopeSet d k),
                        DPTheory.Paper01.IsMedian (fun t => That t U) (Tbar U)) →
                      (∀ (U : DPTheory.Paper01.ScopeSet d k),
                          |Tbar U - DPTheory.Paper01.empiricalParity D U| ≤ α) ∧
                        (∀ (S : Finset (Fin d)) (hS : S.card ≤ k) (b : Fin d → Bool),
                            |DPTheory.Paper01.fourierMarginal Tbar S hS b -
                                  DPTheory.Paper01.marginalQuery D S b| ≤
                              α) ∧
                          ∀ (S : Finset (Fin d)),
                            S.Nonempty →
                              ∀ (hS : S.card ≤ k) (b : Fin d → Bool),
                                |DPTheory.Paper01.fourierMarginal Tbar S hS b -
                                      DPTheory.Paper01.marginalQuery D S b| <
                                  α
```

### `DPTheory.Paper01.boostingMech_approxDP` (`theorem`, L9234)

```lean
theorem DPTheory.Paper01.boostingMech_approxDP :
∀ {d r n : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r),
  1 ≤ n →
    ∀ {ε δ α β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 / 2 →
              ∀ (hα0 : 0 < α),
                α ≤ 1 →
                  0 < β →
                    β < 1 / 2 →
                      DPTheory.ApproxDP (DPTheory.Paper01.boostingMech d r n hd hr ε δ α β hα0)
                          DPTheory.HammingAdj ε (δ / 2) ∧
                        DPTheory.ApproxDP (DPTheory.Paper01.boostingMech d r n hd hr ε δ α β hα0)
                          DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper01.rademacher_contraction_sup_aux` (`theorem`, L10020)

```lean
theorem DPTheory.Paper01.rademacher_contraction_sup_aux :
∀ {Q : Type u_1} (K : Set (Q → ℝ)),
  K.Nonempty →
    (∀ Y ∈ K, ∀ (q : Q), |Y q| ≤ 1) →
      ∀ {L : ℝ},
        0 ≤ L →
          ∀ (m : ℕ) (u : Fin m → Q) (φ : Fin m → ℝ → ℝ),
            (∀ (i : Fin m) (x y : ℝ), |φ i x - φ i y| ≤ L * |x - y|) →
              ∀ (a : (Q → ℝ) → ℝ) {M_a : ℝ},
                (∀ Y ∈ K, |a Y| ≤ M_a) →
                  1 / 2 ^ m *
                      ∑ ξ,
                        sSup
                          {v |
                            ∃ Y ∈ K,
                              v =
                                a Y + ∑ i, DPTheory.Paper01.rademacherSign (ξ i) * φ i (Y (u i))} ≤
                    1 / 2 ^ m *
                      ∑ ξ,
                        sSup
                          {v |
                            ∃ Y ∈ K,
                              v = a Y + ∑ i, DPTheory.Paper01.rademacherSign (ξ i) * (L * Y (u i))}
```

### `DPTheory.Paper01.boostingMech_accuracy` (`theorem`, L10811)

```lean
theorem DPTheory.Paper01.boostingMech_accuracy :
∀ {d r n : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r),
  1 ≤ n →
    ∀ {ε δ α β : ℝ},
      0 < ε →
        0 < δ →
          δ < 1 / 2 →
            ∀ (hα0 : 0 < α),
              α ≤ 1 →
                0 < β →
                  β < 1 / 2 →
                    DPTheory.Paper01.boostNPriv d r ε δ α β ≤ ↑n →
                      1600 * √(↑(DPTheory.Paper01.boostT d r) * Real.log (1 / (δ / 2))) *
                              (DPTheory.Paper01.boostW d r +
                                √(2 * Real.log (4 * ↑(DPTheory.Paper01.boostT d r) / (β / 2)))) /
                            (ε * α ^ 2) ≤
                          ↑n →
                        DPTheory.Paper01.GrothendieckBound →
                          DPTheory.Paper01.TroppMGS →
                            DPTheory.Paper01.BorellTIS →
                              ∀ (D : Fin n → Fin d → Bool),
                                1 - β / 2 ≤
                                  (DPTheory.Paper01.boostingMech d r n hd hr ε δ α β hα0 D).real
                                    {Tbar |
                                      (∀ (U : DPTheory.Paper01.ScopeSet d (2 * r + 1)),
                                          |Tbar U - DPTheory.Paper01.empiricalParity D U| ≤ α) ∧
                                        ∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ 2 * r + 1)
                                          (b : Fin d → Bool),
                                          |DPTheory.Paper01.fourierMarginal Tbar S_q hS_q b -
                                                DPTheory.Paper01.marginalQuery D S_q b| ≤
                                            α}
```

### `DPTheory.Paper01.theorem2_odd_k_marginals` (`theorem`, L11285)

```lean
theorem DPTheory.Paper01.theorem2_odd_k_marginals :
∀ {d r n : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r),
  1 ≤ n →
    ∀ {ε δ α β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 / 2 →
              ∀ (hα0 : 0 < α),
                α ≤ 1 →
                  0 < β →
                    β < 1 / 2 →
                      DPTheory.Paper01.GrothendieckBound →
                        DPTheory.Paper01.TroppMGS →
                          DPTheory.Paper01.BorellTIS →
                            let k := 2 * r + 1;
                            DPTheory.ApproxDP
                                (DPTheory.Paper01.boostingMech d r n hd hr ε δ α β hα0)
                                DPTheory.HammingAdj ε δ ∧
                              (3 * 10 ^ 7 * √(Real.log (1 / δ)) / (ε * α ^ 2) *
                                    (↑k ^ (3 / 2) * ↑d ^ (1 / 4) *
                                          √(↑(DPTheory.Paper01.hCard d r) *
                                              Real.log (2 * ↑(DPTheory.Paper01.hCard d r))) *
                                        Real.log (2 * ↑d) ^ (3 / 2) +
                                      (α * ↑k ^ (3 / 2) * Real.log (2 * ↑d) ^ (3 / 2) +
                                          √(↑k * Real.log (2 * ↑d))) *
                                        √(Real.log (96 * ↑k * Real.log (2 * ↑d) / β))) ≤
                                  ↑n →
                                ∀ (D : Fin n → Fin d → Bool),
                                  1 - β ≤
                                    (DPTheory.Paper01.boostingMech d r n hd hr ε δ α β hα0 D).real
                                      {Tbar |
                                        (∀ (U : DPTheory.Paper01.ScopeSet d k),
                                            |Tbar U - DPTheory.Paper01.empiricalParity D U| ≤ α) ∧
                                          ∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ k)
                                            (b : Fin d → Bool),
                                            |DPTheory.Paper01.fourierMarginal Tbar S_q hS_q b -
                                                  DPTheory.Paper01.marginalQuery D S_q b| ≤
                                              α})
```

### `DPTheory.Paper01.theorem2_vadhan_7_9` (`theorem`, L11448)

```lean
theorem DPTheory.Paper01.theorem2_vadhan_7_9 :
∀ {d n : ℕ} (hd : 2 ≤ d),
  1 ≤ n →
    ∀ {ε δ α β : ℝ},
      0 < ε →
        ε ≤ 1 →
          0 < δ →
            δ < 1 / 2 →
              ∀ (hα0 : 0 < α),
                α ≤ 1 →
                  0 < β →
                    β < 1 / 2 →
                      DPTheory.Paper01.GrothendieckBound →
                        DPTheory.Paper01.TroppMGS →
                          DPTheory.Paper01.BorellTIS →
                            DPTheory.ApproxDP (DPTheory.Paper01.boostingMech d 1 n hd ⋯ ε δ α β hα0)
                                DPTheory.HammingAdj ε δ ∧
                              (2 * 10 ^ 8 * √(Real.log (1 / δ)) / (ε * α ^ 2) *
                                    (↑d ^ (3 / 4) * Real.log (2 * ↑d) ^ 2 +
                                      (α * Real.log (2 * ↑d) ^ (3 / 2) + √(Real.log (2 * ↑d))) *
                                        √(Real.log (288 * Real.log (2 * ↑d) / β))) ≤
                                  ↑n →
                                ∀ (D : Fin n → Fin d → Bool),
                                  1 - β ≤
                                    (DPTheory.Paper01.boostingMech d 1 n hd ⋯ ε δ α β hα0 D).real
                                      {Tbar |
                                        (∀ (U : DPTheory.Paper01.ScopeSet d 3),
                                            |Tbar U - DPTheory.Paper01.empiricalParity D U| ≤ α) ∧
                                          ∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ 3)
                                            (b : Fin d → Bool),
                                            |DPTheory.Paper01.fourierMarginal Tbar S_q hS_q b -
                                                  DPTheory.Paper01.marginalQuery D S_q b| ≤
                                              α})
```

### `DPTheory.Paper01.theorem2_vadhan_7_9_sublinear_o_d` (`theorem`, L11593)

```lean
theorem DPTheory.Paper01.theorem2_vadhan_7_9_sublinear_o_d :
DPTheory.Paper01.GrothendieckBound →
  DPTheory.Paper01.TroppMGS →
    DPTheory.Paper01.BorellTIS →
      have δ := fun d => Real.exp (-Real.log ↑d ^ 2);
      let α := fun d => ↑d ^ (-1 / 10);
      have β := fun d => 1 / ↑d ^ 2;
      ∃ n,
        (∀ (d : ℕ) (hd : 3 ≤ d),
            1 ≤ n d ∧
              have hα0 := ⋯;
              DPTheory.ApproxDP
                  (DPTheory.Paper01.boostingMech d 1 (n d) ⋯ ⋯ 1 (δ d) (α d) (β d) hα0)
                  DPTheory.HammingAdj 1 (δ d) ∧
                ∀ (D : Fin (n d) → Fin d → Bool),
                  1 - β d ≤
                    (DPTheory.Paper01.boostingMech d 1 (n d) ⋯ ⋯ 1 (δ d) (α d) (β d) hα0 D).real
                      {Tbar |
                        (∀ (U : DPTheory.Paper01.ScopeSet d 3),
                            |Tbar U - DPTheory.Paper01.empiricalParity D U| ≤ α d) ∧
                          ∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ 3) (b : Fin d → Bool),
                            |DPTheory.Paper01.fourierMarginal Tbar S_q hS_q b -
                                  DPTheory.Paper01.marginalQuery D S_q b| ≤
                              α d}) ∧
          Filter.Tendsto (fun d => ↑(n d) / ↑d) Filter.atTop (nhds 0)
```

## 3. Compiled Non-Vacuity Witnesses (5)

### `DPTheory.Paper01.witness_theorem1_k3_d2` (`theorem`, L11841)

```lean
theorem DPTheory.Paper01.witness_theorem1_k3_d2 :
DPTheory.Paper01.GrothendieckBound →
  DPTheory.Paper01.TroppMGS →
    have W := fun x => (↑(Fintype.card (DPTheory.Paper01.ScopeSet 2 3)))⁻¹;
    have D₀ := fun x x_1 => true;
    DPTheory.Paper01.IsProbDist W ∧
      DPTheory.Paper01.InKSoS 2 3 2 (DPTheory.Paper01.empiricalParity D₀) ∧
        ∫ (g : DPTheory.Paper01.ScopeSet 2 3 → ℝ),
            DPTheory.Paper01.sosWidth W
              g ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.ScopeSet 2 3) ≤
          20 * 2 ^ (3 / 4) * √(Real.log (2 * 2))
```

### `DPTheory.Paper01.witness_corollary1_k3_concrete` (`theorem`, L11865)

```lean
theorem DPTheory.Paper01.witness_corollary1_k3_concrete :
DPTheory.Paper01.GrothendieckBound →
  DPTheory.Paper01.TroppMGS →
    have e := fun x => ⟨{0, 1}, ⋯⟩;
    (∀ (ξ : Fin 25000 → Bool), DPTheory.Paper01.xorVal e ξ ≤ DPTheory.Paper01.xorAlg e ξ) ∧
      1 - 1 / 2 ≤
        (DPTheory.Paper01.rademacherMeasure 25000).real
          {ξ | DPTheory.Paper01.xorAlg e ξ ≤ 1 / 2 + 1 / 2}
```

### `DPTheory.Paper01.witness_boostingMech_probApproxDP_unconditional` (`theorem`, L11905)

```lean
theorem DPTheory.Paper01.witness_boostingMech_probApproxDP_unconditional :
DPTheory.ProbApproxDP (DPTheory.Paper01.boostingMech 2 1 1 ⋯ ⋯ 1 (1 / 4) 1 (1 / 4) ⋯)
  DPTheory.HammingAdj 1 (1 / 4)
```

### `DPTheory.Paper01.witness_theorem2_vadhan_7_9_concrete` (`theorem`, L11922)

```lean
theorem DPTheory.Paper01.witness_theorem2_vadhan_7_9_concrete :
DPTheory.Paper01.GrothendieckBound →
  DPTheory.Paper01.TroppMGS →
    DPTheory.Paper01.BorellTIS →
      have n := 10 ^ 12;
      DPTheory.ProbApproxDP (DPTheory.Paper01.boostingMech 2 1 n ⋯ ⋯ 1 (1 / 4) 1 (1 / 4) ⋯)
          DPTheory.HammingAdj 1 (1 / 4) ∧
        ∀ (D : Fin n → Fin 2 → Bool),
          1 - 1 / 4 ≤
            (DPTheory.Paper01.boostingMech 2 1 n ⋯ ⋯ 1 (1 / 4) 1 (1 / 4) ⋯ D).real
              {Tbar |
                (∀ (U : DPTheory.Paper01.ScopeSet 2 3),
                    |Tbar U - DPTheory.Paper01.empiricalParity D U| ≤ 1) ∧
                  ∀ (S_q : Finset (Fin 2)) (hS_q : S_q.card ≤ 3) (b : Fin 2 → Bool),
                    |DPTheory.Paper01.fourierMarginal Tbar S_q hS_q b -
                          DPTheory.Paper01.marginalQuery D S_q b| ≤
                      1}
```

### `DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial` (`theorem`, L12073)

```lean
theorem DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial :
DPTheory.Paper01.GrothendieckBound →
  DPTheory.Paper01.TroppMGS →
    DPTheory.Paper01.BorellTIS →
      have U := ⟨Finset.univ, DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial._proof_1⟩;
      have W := fun V => if V = U then 1 else 0;
      have e := fun x => U;
      have n := 10 ^ 14;
      have D₀ := fun x x_1 => true;
      let α := 1 / 4;
      have accurate := fun D Y =>
        ∀ (V : DPTheory.Paper01.ScopeSet 3 3), |Y V - DPTheory.Paper01.empiricalParity D V| ≤ α;
      have M :=
        DPTheory.Paper01.boostingMech 3 1 n
          DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial._proof_2 ⋯ 1 (1 / 4) α (1 / 4)
          DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial._proof_3;
      (↑U).card = 3 ∧
        DPTheory.Paper01.IsProbDist W ∧
          DPTheory.Paper01.InKSoS 3 3 2 (DPTheory.Paper01.empiricalParity D₀) ∧
            ∫ (g : DPTheory.Paper01.ScopeSet 3 3 → ℝ),
                  DPTheory.Paper01.sosWidth W
                    g ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.ScopeSet 3 3) ≤
                20 * 3 ^ (3 / 4) * √(Real.log (2 * 3)) ∧
              (∀ (ξ : Fin 2000000 → Bool),
                  DPTheory.Paper01.xorVal e ξ ≤ DPTheory.Paper01.xorAlg e ξ) ∧
                1 - 1 / 4 ≤
                    (DPTheory.Paper01.rademacherMeasure 2000000).real
                      {ξ | DPTheory.Paper01.xorAlg e ξ ≤ 1 / 2 + α / 2} ∧
                  α < 1 / 2 ∧
                    |0 - DPTheory.Paper01.empiricalParity D₀ U| = 1 ∧
                      α < |0 - DPTheory.Paper01.empiricalParity D₀ U| ∧
                        ¬accurate D₀ 0 ∧
                          DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 (1 / 4) ∧
                            ∀ (D : Fin n → Fin 3 → Bool),
                              1 - 1 / 4 ≤
                                (M D).real
                                  {Y |
                                    accurate D Y ∧
                                      ∀ (S : Finset (Fin 3)) (hS : S.card ≤ 3) (b : Fin 3 → Bool),
                                        |DPTheory.Paper01.fourierMarginal Y S hS b -
                                              DPTheory.Paper01.marginalQuery D S b| ≤
                                          α}
```

## 4. Negative-Control / Anti-Gaming Theorems (3)

### `DPTheory.Paper01.neg_ctrl_zero_measure_not_probApproxDP_or_probZCDP` (`theorem`, L12005)

```lean
theorem DPTheory.Paper01.neg_ctrl_zero_measure_not_probApproxDP_or_probZCDP :
∀ (ε δ ρ : ℝ),
  have M0 := fun x => 0;
  DPTheory.ApproxDP M0 DPTheory.HammingAdj ε δ ∧
    ¬DPTheory.ProbApproxDP M0 DPTheory.HammingAdj ε δ ∧ ¬DPTheory.ProbZCDP M0 DPTheory.HammingAdj ρ
```

### `DPTheory.Paper01.neg_ctrl_deterministic_empiricalParity_not_approxDP` (`theorem`, L12022)

```lean
theorem DPTheory.Paper01.neg_ctrl_deterministic_empiricalParity_not_approxDP :
have M_det := fun D => MeasureTheory.Measure.dirac (DPTheory.Paper01.empiricalParity D);
∀ (ε δ : ℝ),
  δ < 1 →
    ¬DPTheory.ApproxDP M_det DPTheory.HammingAdj ε δ ∧
      ¬DPTheory.ProbApproxDP M_det DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper01.neg_ctrl_outOfBounds_not_inKSoS` (`theorem`, L12063)

```lean
theorem DPTheory.Paper01.neg_ctrl_outOfBounds_not_inKSoS :
¬DPTheory.Paper01.InKSoS 2 3 2 fun x => 2
```

## 5. Index of Remaining Public Declarations (233)

| Line | Kind | Declaration |
|---:|---|---|
| L169 | `theorem` | `DPTheory.Paper01.instIsProbabilityMeasureStdGaussian` |
| L229 | `theorem` | `DPTheory.Paper01.hCard_eq_sum_choose` |
| L251 | `theorem` | `DPTheory.Paper01.hCard_one` |
| L256 | `theorem` | `DPTheory.Paper01.hCard_ge_add_one` |
| L269 | `theorem` | `DPTheory.Paper01.hCard_bounds` |
| L290 | `theorem` | `DPTheory.Paper01.moment_diag_eq_one` |
| L298 | `theorem` | `DPTheory.Paper01.posSemidef_abs_entry_le` |
| L337 | `theorem` | `DPTheory.Paper01.exists_split_of_card_le_two_mul` |
| L370 | `theorem` | `DPTheory.Paper01.inKSoS_zero` |
| L397 | `theorem` | `DPTheory.Paper01.inKSoS_abs_le_one` |
| L407 | `theorem` | `DPTheory.Paper01.prod_symmDiff_of_sq_eq_one` |
| L440 | `theorem` | `DPTheory.Paper01.inKSoS_boolean` |
| L467 | `theorem` | `DPTheory.Paper01.inKSoS_convex_finset` |
| L504 | `theorem` | `DPTheory.Paper01.posSemidef_gram_factorization` |
| L536 | `theorem` | `DPTheory.Paper01.posSemidef_frobenius_inner_nonneg` |
| L568 | `theorem` | `DPTheory.Paper01.integral_exp_linear_stdGaussian` |
| L585 | `theorem` | `DPTheory.Paper01.integrable_exp_linear_stdGaussian` |
| L596 | `theorem` | `DPTheory.Paper01.integrable_sum_finset` |
| L610 | `theorem` | `DPTheory.Paper01.integral_sum_finset` |
| L624 | `theorem` | `DPTheory.Paper01.integrable_coord_stdGaussian` |
| L632 | `theorem` | `DPTheory.Paper01.integrable_coord_sq_stdGaussian` |
| L641 | `theorem` | `DPTheory.Paper01.integrable_coord_mul_stdGaussian` |
| L651 | `theorem` | `DPTheory.Paper01.integral_coord_stdGaussian` |
| L659 | `theorem` | `DPTheory.Paper01.integral_coord_sq_stdGaussian` |
| L671 | `theorem` | `DPTheory.Paper01.integral_coord_mul_stdGaussian` |
| L695 | `theorem` | `DPTheory.Paper01.integrable_of_linear_growth_stdGaussian` |
| L707 | `theorem` | `DPTheory.Paper01.integrable_of_quad_growth_stdGaussian` |
| L719 | `theorem` | `DPTheory.Paper01.continuous_finset_sup'` |
| L742 | `theorem` | `DPTheory.Paper01.gaussian_max_bound` |
| L892 | `theorem` | `DPTheory.Paper01.map_precomp_stdGaussian` |
| L960 | `theorem` | `DPTheory.Paper01.encodeScope_props` |
| L1008 | `theorem` | `DPTheory.Paper01.encodeScope_injective` |
| L1016 | `theorem` | `DPTheory.Paper01.encodeScope_symmDiff` |
| L1049 | `theorem` | `DPTheory.Paper01.extWeight_encodeScope` |
| L1058 | `theorem` | `DPTheory.Paper01.extWeight_of_not_mem_range` |
| L1064 | `theorem` | `DPTheory.Paper01.extWeight_nonneg` |
| L1072 | `theorem` | `DPTheory.Paper01.sum_extWeight_eq_one` |
| L1094 | `theorem` | `DPTheory.Paper01.peelThreshold_pos` |
| L1100 | `theorem` | `DPTheory.Paper01.regFloor_pos` |
| L1124 | `theorem` | `DPTheory.Paper01.card_heavyAB_lt` |
| L1163 | `theorem` | `DPTheory.Paper01.card_heavyAC_lt` |
| L1203 | `def` | `DPTheory.Paper01.peelSetAB` |
| L1208 | `def` | `DPTheory.Paper01.peelSetAC` |
| L1224 | `theorem` | `DPTheory.Paper01.sosSupOn_nonempty` |
| L1230 | `theorem` | `DPTheory.Paper01.sosSupOn_bddAbove` |
| L1249 | `theorem` | `DPTheory.Paper01.sosSupOn_nonneg` |
| L1254 | `theorem` | `DPTheory.Paper01.sosSupOn_le` |
| L1262 | `theorem` | `DPTheory.Paper01.le_sosSupOn` |
| L1270 | `theorem` | `DPTheory.Paper01.continuous_sosSupOn` |
| L1327 | `theorem` | `DPTheory.Paper01.integrable_sosSupOn` |
| L1355 | `theorem` | `DPTheory.Paper01.sosSupOn_partition_le` |
| L1383 | `theorem` | `DPTheory.Paper01.two_mul_KG_sqrt_log_two_lt_three` |
| L1398 | `theorem` | `DPTheory.Paper01.peelAB_expectation_bound` |
| L1676 | `theorem` | `DPTheory.Paper01.peelAC_expectation_bound` |
| L1954 | `theorem` | `DPTheory.Paper01.regWeight_nonneg` |
| L1962 | `theorem` | `DPTheory.Paper01.regWeight_regularity` |
| L2011 | `theorem` | `DPTheory.Paper01.sliceWeight_nonneg` |
| L2015 | `theorem` | `DPTheory.Paper01.sum_sliceWeight_le_one` |
| L2020 | `theorem` | `DPTheory.Paper01.shiftedAlpha_bounds` |
| L2034 | `def` | `DPTheory.Paper01.Nmat` |
| L2044 | `def` | `DPTheory.Paper01.ENmat` |
| L2050 | `theorem` | `DPTheory.Paper01.integral_Nmat_eq_ENmat` |
| L2106 | `def` | `DPTheory.Paper01.symmDiffHalf` |
| L2119 | `theorem` | `DPTheory.Paper01.weighted_sos_cauchy_schwarz` |
| L2396 | `theorem` | `DPTheory.Paper01.mean_contribution_eq_and_le` |
| L2471 | `theorem` | `DPTheory.Paper01.varProxyV1_nonneg` |
| L2478 | `theorem` | `DPTheory.Paper01.varProxyV2_nonneg` |
| L2485 | `theorem` | `DPTheory.Paper01.precondU_ge_regFloor` |
| L2489 | `theorem` | `DPTheory.Paper01.precondV_ge_regFloor` |
| L2493 | `theorem` | `DPTheory.Paper01.precondU_pos` |
| L2498 | `theorem` | `DPTheory.Paper01.precondV_pos` |
| L2503 | `theorem` | `DPTheory.Paper01.trace_precond_le` |
| L2559 | `def` | `DPTheory.Paper01.Xmat` |
| L2566 | `def` | `DPTheory.Paper01.EXmat` |
| L2570 | `def` | `DPTheory.Paper01.deltaX` |
| L2575 | `theorem` | `DPTheory.Paper01.block_congruence_posSemidef` |
| L2706 | `theorem` | `DPTheory.Paper01.step3_pointwise_Z_sq_bound` |
| L2838 | `def` | `DPTheory.Paper01.rot45` |
| L2842 | `def` | `DPTheory.Paper01.rot45LM` |
| L2850 | `theorem` | `DPTheory.Paper01.rot45_involutive` |
| L2862 | `theorem` | `DPTheory.Paper01.rot45_continuous` |
| L2866 | `theorem` | `DPTheory.Paper01.rot45_measurable` |
| L2868 | `theorem` | `DPTheory.Paper01.map_rot45_volume` |
| L2915 | `theorem` | `DPTheory.Paper01.gaussianPDF_rot45_inv` |
| L2944 | `theorem` | `DPTheory.Paper01.map_rot45_gaussian2` |
| L2992 | `def` | `DPTheory.Paper01.rot45Vec` |
| L2996 | `theorem` | `DPTheory.Paper01.rot45Vec_involutive` |
| L3002 | `def` | `DPTheory.Paper01.rot45VecEquiv` |
| L3025 | `theorem` | `DPTheory.Paper01.measurePreserving_rot45Vec_stdGaussian` |
| L3048 | `theorem` | `DPTheory.Paper01.integrable_sum_finset_vec` |
| L3061 | `theorem` | `DPTheory.Paper01.integral_sum_finset_vec` |
| L3088 | `theorem` | `DPTheory.Paper01.Xmat_eq_sum_Mij` |
| L3147 | `theorem` | `DPTheory.Paper01.Xmat_rotation_decoupling` |
| L3188 | `theorem` | `DPTheory.Paper01.integrable_Xmat_diag` |
| L3199 | `theorem` | `DPTheory.Paper01.integral_Xmat_diag` |
| L3273 | `theorem` | `DPTheory.Paper01.integrable_Xmat_prod` |
| L3288 | `theorem` | `DPTheory.Paper01.integrable_deltaX_norm` |
| L3294 | `theorem` | `DPTheory.Paper01.step4_jensen_decoupling_bound` |
| L3370 | `theorem` | `DPTheory.Paper01.l2_opNorm_le_of_sum_sq_le` |
| L3398 | `theorem` | `DPTheory.Paper01.l2_opNorm_transpose_mul` |
| L3407 | `theorem` | `DPTheory.Paper01.l2_opNorm_mul_transpose` |
| L3416 | `theorem` | `DPTheory.Paper01.l2_opNorm_fromBlocks_diag` |
| L3531 | `theorem` | `DPTheory.Paper01.l2_opNorm_diagonal_le` |
| L3549 | `def` | `DPTheory.Paper01.Hmat` |
| L3565 | `def` | `DPTheory.Paper01.Rmat` |
| L3570 | `def` | `DPTheory.Paper01.Cmat` |
| L3575 | `def` | `DPTheory.Paper01.YmatJ` |
| L3584 | `def` | `DPTheory.Paper01.Ymat` |
| L3604 | `theorem` | `DPTheory.Paper01.Xmat_eq_sum_Hmat` |
| L3614 | `theorem` | `DPTheory.Paper01.sum_Hmat_mul_transpose` |
| L3620 | `theorem` | `DPTheory.Paper01.sum_Hmat_transpose_mul` |
| L3626 | `theorem` | `DPTheory.Paper01.matrixVarianceParam_Hmat_eq` |
| L3641 | `theorem` | `DPTheory.Paper01.Ymat_eq_sum_YmatJ` |
| L3647 | `theorem` | `DPTheory.Paper01.sum_YmatJ_mul_transpose` |
| L3657 | `theorem` | `DPTheory.Paper01.sum_YmatJ_transpose_mul` |
| L3667 | `theorem` | `DPTheory.Paper01.sum_RmatJ_mul_transpose_eq` |
| L3681 | `theorem` | `DPTheory.Paper01.sum_CmatJ_transpose_mul_eq` |
| L3695 | `theorem` | `DPTheory.Paper01.sum_CmatJ_mul_transpose_eq_Mcol` |
| L3701 | `theorem` | `DPTheory.Paper01.sum_RmatJ_transpose_mul_eq_Mrow` |
| L3975 | `theorem` | `DPTheory.Paper01.Mcol_rank1_block_formula` |
| L4251 | `theorem` | `DPTheory.Paper01.Mrow_rank1_block_formula` |
| L4513 | `theorem` | `DPTheory.Paper01.matrixVarianceParam_YmatJ_le` |
| L4547 | `theorem` | `DPTheory.Paper01.log_dim_first_tropp` |
| L4564 | `theorem` | `DPTheory.Paper01.log_dim_second_tropp` |
| L4605 | `theorem` | `DPTheory.Paper01.step4_decoupled_X_expectation_bound` |
| L4729 | `theorem` | `DPTheory.Paper01.sq_integral_le_integral_sq` |
| L4754 | `theorem` | `DPTheory.Paper01.step4_remSet_expectation_bound` |
| L4849 | `theorem` | `DPTheory.Paper01.sosWidth_comp_encode` |
| L5040 | `theorem` | `DPTheory.Paper01.rademacherSign_abs` |
| L5043 | `theorem` | `DPTheory.Paper01.rademacherSign_sq` |
| L5046 | `theorem` | `DPTheory.Paper01.rademacherSign_not` |
| L5060 | `theorem` | `DPTheory.Paper01.instIsProbabilityMeasureRademacher` |
| L5064 | `theorem` | `DPTheory.Paper01.integral_rademacherMeasure` |
| L5077 | `theorem` | `DPTheory.Paper01.rademacherMeasure_real_setOf` |
| L5109 | `theorem` | `DPTheory.Paper01.xorSatFraction_eq` |
| L5136 | `theorem` | `DPTheory.Paper01.xorVal_eq_max_sat_fraction` |
| L5208 | `theorem` | `DPTheory.Paper01.xorZ_nonempty` |
| L5214 | `theorem` | `DPTheory.Paper01.xorZ_bddAbove` |
| L5228 | `theorem` | `DPTheory.Paper01.le_xorZ` |
| L5233 | `theorem` | `DPTheory.Paper01.xorZ_le` |
| L5238 | `theorem` | `DPTheory.Paper01.xorZ_nonneg` |
| L5242 | `theorem` | `DPTheory.Paper01.abs_xorZ_sub_le` |
| L5272 | `theorem` | `DPTheory.Paper01.continuous_xorZ` |
| L5301 | `theorem` | `DPTheory.Paper01.integrable_xorZ_stdGaussian` |
| L5318 | `theorem` | `DPTheory.Paper01.xorVal_le_xorAlg` |
| L5342 | `theorem` | `DPTheory.Paper01.integral_abs_gaussianReal` |
| L5428 | `theorem` | `DPTheory.Paper01.measurePreserving_signFlip_stdGaussian` |
| L5445 | `theorem` | `DPTheory.Paper01.rademacher_to_gaussian_comparison` |
| L5607 | `theorem` | `DPTheory.Paper01.map_sum_fin_stdGaussian` |
| L5653 | `theorem` | `DPTheory.Paper01.map_sum_stdGaussian` |
| L5676 | `theorem` | `DPTheory.Paper01.map_grouped_stdGaussian` |
| L5877 | `theorem` | `DPTheory.Paper01.isProbDist_scopeWeight` |
| L5895 | `theorem` | `DPTheory.Paper01.gaussian_grouping_eq_sosWidth` |
| L6122 | `theorem` | `DPTheory.Paper01.rademacher_xorZ_expectation_bound` |
| L6150 | `theorem` | `DPTheory.Paper01.cosh_le_exp_half_sq` |
| L6224 | `theorem` | `DPTheory.Paper01.mcdiarmid_mgf_rademacher` |
| L6364 | `theorem` | `DPTheory.Paper01.mcdiarmid_rademacher` |
| L6995 | `theorem` | `DPTheory.Paper01.lintegral_pi_fin_prod` |
| L7025 | `theorem` | `DPTheory.Paper01.lintegral_pi_fintype_prod` |
| L7051 | `theorem` | `DPTheory.Paper01.renyiDiv_pi_gaussianReal` |
| L7240 | `theorem` | `DPTheory.Paper01.renyiDiv_le_iff_moment_le` |
| L7305 | `theorem` | `DPTheory.Paper01.renyiDiv_map_measurableEquiv` |
| L7350 | `theorem` | `DPTheory.Paper01.zcdp_postprocess_measurableEquiv` |
| L7360 | `theorem` | `DPTheory.Paper01.rdp_adaptive_compProd` |
| L7435 | `theorem` | `DPTheory.Paper01.zcdp_adaptive_compProd` |
| L7455 | `def` | `DPTheory.Paper01.measurableEquivFinSnoc` |
| L7470 | `theorem` | `DPTheory.Paper01.zcdp_pi_comp` |
| L7530 | `theorem` | `DPTheory.Paper01.zcdp_adaptive_pi` |
| L7564 | `theorem` | `DPTheory.Paper01.inKSoS_empiricalParity` |
| L7583 | `theorem` | `DPTheory.Paper01.empiricalParity_hamming_sens` |
| L7646 | `theorem` | `DPTheory.Paper01.marginalQuery_eq_fourier` |
| L7701 | `theorem` | `DPTheory.Paper01.marginalQuery_error_of_parity_error` |
| L7770 | `theorem` | `DPTheory.Paper01.rampLoss_bounds` |
| L7796 | `theorem` | `DPTheory.Paper01.rampLoss_lipschitz` |
| L7877 | `theorem` | `DPTheory.Paper01.weighted_gaussian_zcdp` |
| L8040 | `theorem` | `DPTheory.Paper01.weighted_sos_projection_optimality` |
| L8124 | `theorem` | `DPTheory.Paper01.exp_le_linear_unit` |
| L8134 | `theorem` | `DPTheory.Paper01.boosting_step_constant` |
| L8151 | `theorem` | `DPTheory.Paper01.empirical_ramp_loss_le_eighth` |
| L8202 | `theorem` | `DPTheory.Paper01.IsMedian.abs_sub_le` |
| L8225 | `theorem` | `DPTheory.Paper01.continuous_finset_inf'` |
| L8254 | `theorem` | `DPTheory.Paper01.continuous_orderStat` |
| L8260 | `theorem` | `DPTheory.Paper01.orderStat_mono` |
| L8274 | `theorem` | `DPTheory.Paper01.orderStat_le_count` |
| L8289 | `theorem` | `DPTheory.Paper01.orderStat_ge_count` |
| L8328 | `theorem` | `DPTheory.Paper01.continuous_coordMedian` |
| L8332 | `theorem` | `DPTheory.Paper01.coordMedian_isMedian` |
| L8547 | `theorem` | `DPTheory.Paper01.card_scopeSet_ge_two` |
| L8564 | `theorem` | `DPTheory.Paper01.card_scopeSet_le_pow` |
| L8603 | `theorem` | `DPTheory.Paper01.projObj_nonneg` |
| L8611 | `theorem` | `DPTheory.Paper01.continuous_projObj_left` |
| L8620 | `theorem` | `DPTheory.Paper01.continuous_projObj_right` |
| L8637 | `theorem` | `DPTheory.Paper01.inKSoSDenseSeq_dense` |
| L8644 | `theorem` | `DPTheory.Paper01.exists_sosProj_idx` |
| L8666 | `theorem` | `DPTheory.Paper01.sosProj_mem` |
| L8671 | `theorem` | `DPTheory.Paper01.sosProj_approx_opt` |
| L8699 | `theorem` | `DPTheory.Paper01.measurable_sosProj_snd` |
| L8725 | `theorem` | `DPTheory.Paper01.measurable_sosProj` |
| L8762 | `theorem` | `DPTheory.Paper01.boostW_gt_38` |
| L8802 | `theorem` | `DPTheory.Paper01.boostT_ge_one` |
| L8811 | `theorem` | `DPTheory.Paper01.boostT_le_bound` |
| L8845 | `theorem` | `DPTheory.Paper01.boostS_bounds` |
| L8912 | `theorem` | `DPTheory.Paper01.instIsProbabilityMeasureWeightedGauss` |
| L8929 | `theorem` | `DPTheory.Paper01.instIsMarkovKernelWeightedGauss` |
| L8934 | `theorem` | `DPTheory.Paper01.weightedGaussMeasure_zcdp` |
| L9071 | `theorem` | `DPTheory.Paper01.instIsMarkovKernelBoostRound` |
| L9092 | `theorem` | `DPTheory.Paper01.instIsProbabilityMeasureBoostingTranscript` |
| L9098 | `theorem` | `DPTheory.Paper01.boostingTranscript_zcdp` |
| L9199 | `theorem` | `DPTheory.Paper01.measurable_boostingPostprocess` |
| L9224 | `theorem` | `DPTheory.Paper01.instIsProbabilityMeasureBoostingMech` |
| L9283 | `theorem` | `DPTheory.Paper01.sosWidth_lipschitz_l2` |
| L9354 | `theorem` | `DPTheory.Paper01.sosWidth_neg_expectation_eq` |
| L9374 | `def` | `DPTheory.Paper01.weightedGaussMap` |
| L9385 | `theorem` | `DPTheory.Paper01.measurable_weightedGaussMap` |
| L9395 | `theorem` | `DPTheory.Paper01.map_weightedGaussMap_stdGaussian` |
| L9427 | `theorem` | `DPTheory.Paper01.step1_empirical_ramp_loss_tail` |
| L9586 | `theorem` | `DPTheory.Paper01.finset_variance_le_quarter_range` |
| L9622 | `theorem` | `DPTheory.Paper01.hoeffding_lemma_finite` |
| L9732 | `theorem` | `DPTheory.Paper01.sum_pmf_toReal_eq_one` |
| L9741 | `theorem` | `DPTheory.Paper01.sum_pi_pmf_weights` |
| L9748 | `theorem` | `DPTheory.Paper01.integral_pi_pmf` |
| L9762 | `theorem` | `DPTheory.Paper01.measureReal_pi_pmf` |
| L9776 | `theorem` | `DPTheory.Paper01.mcdiarmid_mgf_pmf_pi` |
| L9923 | `theorem` | `DPTheory.Paper01.mcdiarmid_pmf_pi` |
| L9964 | `theorem` | `DPTheory.Paper01.ledoux_talagrand_one_step` |
| L10183 | `theorem` | `DPTheory.Paper01.genGap_bddAbove` |
| L10199 | `theorem` | `DPTheory.Paper01.avg_eq_sum_scopeWeight` |
| L10219 | `theorem` | `DPTheory.Paper01.genGap_expectation_bound` |
| L10546 | `theorem` | `DPTheory.Paper01.step2_generalization_tail` |
| L10670 | `theorem` | `DPTheory.Paper01.adaptivePi_union_bound` |
| L10783 | `theorem` | `DPTheory.Paper01.roundQueryPMF_toReal_eq` |
| L11102 | `theorem` | `DPTheory.Paper01.boost_thresholds_of_sharp_bound` |
| L11228 | `theorem` | `DPTheory.Paper01.boostW_k3_le` |
