# Kernel SpecAudit Ledger: `Paper01_TwoTroppSoS.lean`

> Auto-generated directly from Lean 4.37.0 kernel `ConstantInfo` via `scripts/dump_spec_env.lean` (`Lean.PrettyPrinter.ppExpr`). Zero source comments, zero docstrings, zero prose paraphrasing. Section 1 includes full transitive local `def`/`structure`/`inductive`/`abbrev` closure for all headline theorems, witnesses, and negative controls (no definition cap).

## 0. Kernel Integrity & Axiom Metrics

| Kernel Metric | Value |
|---|---|
| File | `DPTheory/Papers/Paper01_TwoTroppSoS.lean` |
| Module | `DPTheory.Papers.Paper01_TwoTroppSoS` |
| SHA-256 | `6b595261da7ced21397482d8dcc331c52eefb110281b3a5cb70fd3f705ce63da` |
| Line Count | 13,461 |
| Total Local Kernel Declarations | 1,083 |
| User-Visible Declarations | 409 (338 public, 71 private) |
| Transitive Axioms Union | `Classical.choice`, `Quot.sound`, `propext` (OK ⊆ {propext, Classical.choice, Quot.sound}) |
| `sorry` (`sorryAx`) | 0 |
| Custom `axiom` | 0 |
| `opaque` | 0 |
| `unsafe` (user / compiler `ctorIdx._impl`) | 0 / 0 |
| `partial` (user / compiler `_unsafe_rec`) | 0 / 0 |
| `extern` | 0 |
| `implemented_by` (user / compiler `ctorIdx`) | 0 / 0 |
| Headline Transitive Local Defs Included | 84 / 84 (0 omitted) |
| Compiled Non-Vacuity Witnesses | 6 |
| Negative-Control / Anti-Gaming Theorems | 3 |
| Witness / Neg-Control Gate | **PASS (Witness + NegCtrl)** |

## 1. Key Definitions & Transitive Headline Dependencies (84)

### `DPTheory.Paper01.ScopeSet` (`abbrev`, L148)

```lean
abbrev DPTheory.Paper01.ScopeSet :
ℕ → ℕ → Type
:=
fun d k => { U // 1 ≤ U.card ∧ U.card ≤ k }
```

### `DPTheory.Paper01.MomentIdx` (`abbrev`, L151)

```lean
abbrev DPTheory.Paper01.MomentIdx :
ℕ → ℕ → Type
:=
fun d ℓ => { S // S.card ≤ ℓ }
```

### `DPTheory.Paper01.HalfScope` (`abbrev`, L154)

```lean
abbrev DPTheory.Paper01.HalfScope :
ℕ → ℕ → Type
:=
fun d r => DPTheory.Paper01.MomentIdx d r
```

### `DPTheory.Paper01.hCard` (`def`, L157)

```lean
def DPTheory.Paper01.hCard :
ℕ → ℕ → ℕ
:=
fun d r => Fintype.card (DPTheory.Paper01.HalfScope d r)
```

### `DPTheory.Paper01.IsProbDist` (`def`, L160)

```lean
def DPTheory.Paper01.IsProbDist :
{α : Type u_1} → [Fintype α] → (α → ℝ) → Prop
:=
fun {α} [Fintype α] W => (∀ (x : α), 0 ≤ W x) ∧ ∑ x, W x = 1
```

### `DPTheory.Paper01.InKSoS` (`def`, L164)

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

### `DPTheory.Paper01.stdGaussianMeasure` (`def`, L175)

```lean
def DPTheory.Paper01.stdGaussianMeasure :
(ι : Type u_1) → [Fintype ι] → MeasureTheory.Measure (ι → ℝ)
:=
fun ι [Fintype ι] => MeasureTheory.Measure.pi fun x => ProbabilityTheory.gaussianReal 0 1
```

### `DPTheory.Paper01.matrixVarianceParam` (`def`, L183)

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

### `DPTheory.Paper01.GrothendieckBound` (`structure`, L192)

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

### `DPTheory.Paper01.TroppMGS` (`structure`, L208)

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

### `DPTheory.Paper01.BorellTIS` (`structure`, L221)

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

### `DPTheory.Paper01.EncTriple` (`abbrev`, L948)

```lean
abbrev DPTheory.Paper01.EncTriple :
ℕ → ℕ → Type
:=
fun d r => Fin d × DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r
```

### `DPTheory.Paper01.encodeScope` (`def`, L951)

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

### `DPTheory.Paper01.extWeight` (`def`, L1054)

```lean
def DPTheory.Paper01.extWeight :
{d r : ℕ} → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → DPTheory.Paper01.EncTriple d r → ℝ
:=
fun {d r} W e => if h : ∃ U, DPTheory.Paper01.encodeScope d r U = e then W h.choose else 0
```

### `DPTheory.Paper01.peelThreshold` (`def`, L1096)

```lean
def DPTheory.Paper01.peelThreshold :
ℕ → ℕ → ℝ
:=
fun d r => 1 / (↑(DPTheory.Paper01.hCard d r) * √↑d)
```

### `DPTheory.Paper01.regFloor` (`def`, L1100)

```lean
def DPTheory.Paper01.regFloor :
ℕ → ℕ → ℝ
:=
fun d r => ↑d / ↑(DPTheory.Paper01.hCard d r) ^ 2
```

### `DPTheory.Paper01.margAB` (`def`, L1116)

```lean
def DPTheory.Paper01.margAB :
{d r : ℕ} → (DPTheory.Paper01.EncTriple d r → ℝ) → Fin d → DPTheory.Paper01.HalfScope d r → ℝ
:=
fun {d r} W_E a b => ∑ c, W_E (a, b, c)
```

### `DPTheory.Paper01.margAC` (`def`, L1120)

```lean
def DPTheory.Paper01.margAC :
{d r : ℕ} → (DPTheory.Paper01.EncTriple d r → ℝ) → Fin d → DPTheory.Paper01.HalfScope d r → ℝ
:=
fun {d r} W_E a c => ∑ b, W_E (a, b, c)
```

### `DPTheory.Paper01.heavyAB` (`def`, L1123)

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

### `DPTheory.Paper01.heavyAC` (`def`, L1129)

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

### `DPTheory.Paper01.peelSetAB` (`def`, L1213)

```lean
def DPTheory.Paper01.peelSetAB :
{d r : ℕ} → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → Finset (DPTheory.Paper01.EncTriple d r)
:=
fun {d r} W => {e | (e.1, e.2.1) ∈ DPTheory.Paper01.heavyAB W}
```

### `DPTheory.Paper01.peelSetAC` (`def`, L1218)

```lean
def DPTheory.Paper01.peelSetAC :
{d r : ℕ} → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → Finset (DPTheory.Paper01.EncTriple d r)
:=
fun {d r} W =>
  {e | (e.1, e.2.1) ∉ DPTheory.Paper01.heavyAB W ∧ (e.1, e.2.2) ∈ DPTheory.Paper01.heavyAC W}
```

### `DPTheory.Paper01.remSet` (`def`, L1222)

```lean
def DPTheory.Paper01.remSet :
{d r : ℕ} → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → Finset (DPTheory.Paper01.EncTriple d r)
:=
fun {d r} W =>
  {e | (e.1, e.2.1) ∉ DPTheory.Paper01.heavyAB W ∧ (e.1, e.2.2) ∉ DPTheory.Paper01.heavyAC W}
```

### `DPTheory.Paper01.sosSupOn` (`def`, L1226)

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

### `DPTheory.Paper01.regWeight` (`def`, L1959)

```lean
def DPTheory.Paper01.regWeight :
{d r : ℕ} → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → DPTheory.Paper01.EncTriple d r → ℝ
:=
fun {d r} W e => if e ∈ DPTheory.Paper01.remSet W then DPTheory.Paper01.extWeight W e else 0
```

### `DPTheory.Paper01.sliceWeight` (`def`, L2014)

```lean
def DPTheory.Paper01.sliceWeight :
{d r : ℕ} → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → Fin d → ℝ
:=
fun {d r} W a => ∑ b, ∑ c, DPTheory.Paper01.regWeight W (a, b, c)
```

### `DPTheory.Paper01.shiftedAlpha` (`def`, L2018)

```lean
def DPTheory.Paper01.shiftedAlpha :
{d r : ℕ} → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → Fin d → ℝ
:=
fun {d r} W a => DPTheory.Paper01.sliceWeight W a + 1 / ↑d
```

### `DPTheory.Paper01.Nmat` (`def`, L2044)

```lean
def DPTheory.Paper01.Nmat :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    (DPTheory.Paper01.EncTriple d r → ℝ) →
      (DPTheory.Paper01.EncTriple d r → ℝ) →
        Matrix (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
          (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r) ℝ
:=
fun {d r} W g f p q =>
  ∑ a,
    1 / DPTheory.Paper01.shiftedAlpha W a *
        (√(DPTheory.Paper01.regWeight W (a, p.1, q.1)) * g (a, p.1, q.1)) *
      (√(DPTheory.Paper01.regWeight W (a, p.2, q.2)) * f (a, p.2, q.2))
```

### `DPTheory.Paper01.ENmat` (`def`, L2054)

```lean
def DPTheory.Paper01.ENmat :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    Matrix (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
      (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r) ℝ
:=
fun {d r} W p q =>
  if p.1 = p.2 ∧ q.1 = q.2 then
    ∑ a, DPTheory.Paper01.regWeight W (a, p.1, q.1) / DPTheory.Paper01.shiftedAlpha W a
  else 0
```

### `DPTheory.Paper01.symmDiffHalf` (`def`, L2116)

```lean
def DPTheory.Paper01.symmDiffHalf :
{d r : ℕ} →
  DPTheory.Paper01.HalfScope d r →
    DPTheory.Paper01.HalfScope d r → DPTheory.Paper01.MomentIdx d (2 * r)
:=
fun {d r} b₁ b₂ => ⟨symmDiff ↑b₁ ↑b₂, ⋯⟩
```

### `DPTheory.Paper01.varProxyV1` (`def`, L2461)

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

### `DPTheory.Paper01.varProxyV2` (`def`, L2468)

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

### `DPTheory.Paper01.precondU` (`def`, L2473)

```lean
def DPTheory.Paper01.precondU :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r → ℝ
:=
fun {d r} W p => DPTheory.Paper01.varProxyV1 W p + DPTheory.Paper01.regFloor d r
```

### `DPTheory.Paper01.precondV` (`def`, L2477)

```lean
def DPTheory.Paper01.precondV :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r → ℝ
:=
fun {d r} W q => DPTheory.Paper01.varProxyV2 W q + DPTheory.Paper01.regFloor d r
```

### `DPTheory.Paper01.Xmat` (`def`, L2569)

```lean
def DPTheory.Paper01.Xmat :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    (DPTheory.Paper01.EncTriple d r → ℝ) →
      (DPTheory.Paper01.EncTriple d r → ℝ) →
        Matrix (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
          (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r) ℝ
:=
fun {d r} W g f p q =>
  DPTheory.Paper01.Nmat W g f p q /
    (√(DPTheory.Paper01.precondU W p) * √(DPTheory.Paper01.precondV W q))
```

### `DPTheory.Paper01.EXmat` (`def`, L2576)

```lean
def DPTheory.Paper01.EXmat :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    Matrix (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
      (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r) ℝ
:=
fun {d r} W p q =>
  DPTheory.Paper01.ENmat W p q /
    (√(DPTheory.Paper01.precondU W p) * √(DPTheory.Paper01.precondV W q))
```

### `DPTheory.Paper01.deltaX` (`def`, L2580)

```lean
def DPTheory.Paper01.deltaX :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    (DPTheory.Paper01.EncTriple d r → ℝ) →
      Matrix (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
        (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r) ℝ
:=
fun {d r} W g => DPTheory.Paper01.Xmat W g g - DPTheory.Paper01.EXmat W
```

### `DPTheory.Paper01.rot45` (`def`, L2848)

```lean
def DPTheory.Paper01.rot45 :
ℝ × ℝ → ℝ × ℝ
:=
fun p => ((p.1 + p.2) / √2, (p.1 - p.2) / √2)
```

### `DPTheory.Paper01.rot45Vec` (`def`, L3002)

```lean
def DPTheory.Paper01.rot45Vec :
{ι : Type u_1} → (ι → ℝ) × (ι → ℝ) → (ι → ℝ) × (ι → ℝ)
:=
fun {ι} p => (fun i => (p.1 i + p.2 i) / √2, fun i => (p.1 i - p.2 i) / √2)
```

### `DPTheory.Paper01.Mij` (`def`, L3086)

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

### `DPTheory.Paper01.Hmat` (`def`, L3559)

```lean
def DPTheory.Paper01.Hmat :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    (DPTheory.Paper01.EncTriple d r → ℝ) →
      DPTheory.Paper01.EncTriple d r →
        Matrix (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
          (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r) ℝ
:=
fun {d r} W t i => ∑ j, t j • DPTheory.Paper01.Mij W i j
```

### `DPTheory.Paper01.RmatJ` (`def`, L3565)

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

### `DPTheory.Paper01.CmatJ` (`def`, L3570)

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

### `DPTheory.Paper01.Rmat` (`def`, L3575)

```lean
def DPTheory.Paper01.Rmat :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    (DPTheory.Paper01.EncTriple d r → ℝ) →
      Matrix (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
        (DPTheory.Paper01.EncTriple d r ×
          DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
        ℝ
:=
fun {d r} W t p x =>
  match x with
  | (i, q) => DPTheory.Paper01.Hmat W t i p q
```

### `DPTheory.Paper01.Cmat` (`def`, L3580)

```lean
def DPTheory.Paper01.Cmat :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    (DPTheory.Paper01.EncTriple d r → ℝ) →
      Matrix
        (DPTheory.Paper01.EncTriple d r ×
          DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
        (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r) ℝ
:=
fun {d r} W t x q =>
  match x with
  | (i, p) => DPTheory.Paper01.Hmat W t i p q
```

### `DPTheory.Paper01.YmatJ` (`def`, L3585)

```lean
def DPTheory.Paper01.YmatJ :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    DPTheory.Paper01.EncTriple d r →
      Matrix
        (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r ⊕
          DPTheory.Paper01.EncTriple d r ×
            DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
        (DPTheory.Paper01.EncTriple d r ×
            DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r ⊕
          DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
        ℝ
:=
fun {d r} W j => Matrix.fromBlocks (DPTheory.Paper01.RmatJ W j) 0 0 (DPTheory.Paper01.CmatJ W j)
```

### `DPTheory.Paper01.Ymat` (`def`, L3594)

```lean
def DPTheory.Paper01.Ymat :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    (DPTheory.Paper01.EncTriple d r → ℝ) →
      Matrix
        (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r ⊕
          DPTheory.Paper01.EncTriple d r ×
            DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
        (DPTheory.Paper01.EncTriple d r ×
            DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r ⊕
          DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)
        ℝ
:=
fun {d r} W t => Matrix.fromBlocks (DPTheory.Paper01.Rmat W t) 0 0 (DPTheory.Paper01.Cmat W t)
```

### `DPTheory.Paper01.Mcol` (`def`, L3602)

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

### `DPTheory.Paper01.Mrow` (`def`, L3608)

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

### `DPTheory.Paper01.sosWidth` (`def`, L4851)

```lean
def DPTheory.Paper01.sosWidth :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → ℝ
:=
fun {d r} W g =>
  sSup {v | ∃ Y, DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y ∧ v = ∑ U, √(W U) * g U * Y U}
```

### `DPTheory.Paper01.rademacherSign` (`def`, L5047)

```lean
def DPTheory.Paper01.rademacherSign :
Bool → ℝ
:=
fun b => if b = true then 1 else -1
```

### `DPTheory.Paper01.rademacherPMF` (`def`, L5059)

```lean
def DPTheory.Paper01.rademacherPMF :
(m : ℕ) → PMF (Fin m → Bool)
:=
fun m => PMF.ofFintype (fun x => (2 ^ m)⁻¹) ⋯
```

### `DPTheory.Paper01.rademacherMeasure` (`def`, L5066)

```lean
def DPTheory.Paper01.rademacherMeasure :
(m : ℕ) → MeasureTheory.Measure (Fin m → Bool)
:=
fun m => (DPTheory.Paper01.rademacherPMF m).toMeasure
```

### `DPTheory.Paper01.xorZ` (`def`, L5103)

```lean
def DPTheory.Paper01.xorZ :
{d r m : ℕ} → (Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) → (Fin m → ℝ) → ℝ
:=
fun {d r m} e c =>
  sSup {v | ∃ Y, DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y ∧ v = ∑ j, c j * Y (e j)}
```

### `DPTheory.Paper01.xorVal` (`def`, L5110)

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

### `DPTheory.Paper01.xorAlg` (`def`, L5213)

```lean
def DPTheory.Paper01.xorAlg :
{d r m : ℕ} → (Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) → (Fin m → Bool) → ℝ
:=
fun {d r m} e ξ =>
  1 / 2 + (DPTheory.Paper01.xorZ e fun j => DPTheory.Paper01.rademacherSign (ξ j)) / (2 * ↑m)
```

### `DPTheory.Paper01.scopeWeight` (`def`, L5882)

```lean
def DPTheory.Paper01.scopeWeight :
{d r m : ℕ} →
  (Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) → DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ
:=
fun {d r m} e U => ↑{j | e j = U}.card / ↑m
```

### `DPTheory.Paper01.rowSign` (`def`, L7564)

```lean
def DPTheory.Paper01.rowSign :
{d : ℕ} → (Fin d → Bool) → Fin d → ℝ
:=
fun {d} x i => if x i = true then 1 else -1
```

### `DPTheory.Paper01.empiricalParity` (`def`, L7568)

```lean
def DPTheory.Paper01.empiricalParity :
{n d k : ℕ} → (Fin n → Fin d → Bool) → DPTheory.Paper01.ScopeSet d k → ℝ
:=
fun {n d k} D U => 1 / ↑n * ∑ t, ∏ i ∈ ↑U, DPTheory.Paper01.rowSign (D t) i
```

### `DPTheory.Paper01.marginalQuery` (`def`, L7642)

```lean
def DPTheory.Paper01.marginalQuery :
{n d : ℕ} → (Fin n → Fin d → Bool) → Finset (Fin d) → (Fin d → Bool) → ℝ
:=
fun {n d} D S b => 1 / ↑n * ∑ t, if ∀ j ∈ S, D t j = b j then 1 else 0
```

### `DPTheory.Paper01.fourierMarginal` (`def`, L7647)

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

### `DPTheory.Paper01.rampLoss` (`def`, L7776)

```lean
def DPTheory.Paper01.rampLoss :
ℝ → ℝ → ℝ → ℝ
:=
fun α T_hat μ => max 0 (min 1 ((|T_hat - μ| - α / 2) / (α / 4)))
```

### `DPTheory.Paper01.IsMedian` (`def`, L8206)

```lean
def DPTheory.Paper01.IsMedian :
{T : ℕ} → (Fin T → ℝ) → ℝ → Prop
:=
fun {T} x v => T ≤ 2 * {t | x t ≤ v}.card ∧ T ≤ 2 * {t | v ≤ x t}.card
```

### `DPTheory.Paper01.orderStat` (`def`, L8256)

```lean
def DPTheory.Paper01.orderStat :
{T : ℕ} → (k : ℕ) → 1 ≤ k → k ≤ T → (Fin T → ℝ) → ℝ
:=
fun {T} k hk1 hkT x => (Finset.powersetCard k Finset.univ).attach.inf' ⋯ fun S => (↑S).sup' ⋯ x
```

### `DPTheory.Paper01.coordMedian` (`def`, L8332)

```lean
def DPTheory.Paper01.coordMedian :
{T : ℕ} → 1 ≤ T → (Fin T → ℝ) → ℝ
:=
fun {T} hT x =>
  (DPTheory.Paper01.orderStat ((T + 1) / 2) ⋯ ⋯ x + DPTheory.Paper01.orderStat (T / 2 + 1) ⋯ ⋯ x) /
    2
```

### `DPTheory.Paper01.projObj` (`def`, L8609)

```lean
def DPTheory.Paper01.projObj :
{d r : ℕ} →
  (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
    (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) →
      (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → ℝ
:=
fun {d r} W_hat T_tilde Y => ∑ U, if W_hat U > 0 then W_hat U * (Y U - T_tilde U) ^ 2 else 0
```

### `DPTheory.Paper01.inKSoSDenseSeq` (`def`, L8639)

```lean
def DPTheory.Paper01.inKSoSDenseSeq :
(d r : ℕ) → ℕ → { Y // DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y }
:=
fun d r => ⋯.choose
```

### `DPTheory.Paper01.sosProj` (`def`, L8667)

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

### `DPTheory.Paper01.boostW` (`def`, L8751)

```lean
def DPTheory.Paper01.boostW :
ℕ → ℕ → ℝ
:=
fun d r =>
  14 * ↑d ^ (1 / 4) *
    √(↑(DPTheory.Paper01.hCard d r) * Real.log (2 * ↑(DPTheory.Paper01.hCard d r)))
```

### `DPTheory.Paper01.boostT` (`def`, L8755)

```lean
def DPTheory.Paper01.boostT :
ℕ → ℕ → ℕ
:=
fun d r => ⌈11 * Real.log ↑(Fintype.card (DPTheory.Paper01.ScopeSet d (2 * r + 1)))⌉₊
```

### `DPTheory.Paper01.boostS` (`def`, L8759)

```lean
def DPTheory.Paper01.boostS :
ℕ → ℕ → ℝ → ℝ → ℕ
:=
fun d r α β =>
  ⌈5 * 10 ^ 5 *
      (DPTheory.Paper01.boostW d r ^ 2 / α ^ 2 +
        Real.log (4 * ↑(DPTheory.Paper01.boostT d r) / (β / 2)))⌉₊
```

### `DPTheory.Paper01.boostNPriv` (`def`, L8763)

```lean
def DPTheory.Paper01.boostNPriv :
ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
:=
fun d r ε δ α β =>
  32 * √↑(DPTheory.Paper01.boostS d r α β) * ↑(DPTheory.Paper01.boostT d r) ^ (3 / 2) *
      √(Real.log (1 / (δ / 2))) /
    (ε * α)
```

### `DPTheory.Paper01.boostSigma0` (`def`, L8768)

```lean
def DPTheory.Paper01.boostSigma0 :
ℕ → ℕ → ℕ → ℝ → ℝ → ℝ
:=
fun d r n ε δ => 8 * √(↑(DPTheory.Paper01.boostT d r) * Real.log (1 / (δ / 2))) / (ε * ↑n)
```

### `DPTheory.Paper01.RoundOut` (`abbrev`, L8888)

```lean
abbrev DPTheory.Paper01.RoundOut :
ℕ → ℕ → ℕ → Type
:=
fun d r S =>
  (Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)) × (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
```

### `DPTheory.Paper01.roundScore` (`def`, L8892)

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

### `DPTheory.Paper01.roundQueryPMF` (`def`, L8900)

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

### `DPTheory.Paper01.weightedGaussMeasure` (`def`, L8910)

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

### `DPTheory.Paper01.weightedGaussKernel` (`def`, L8933)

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

### `DPTheory.Paper01.boostRoundKernel` (`def`, L9013)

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

### `DPTheory.Paper01.boostingTranscript` (`def`, L9091)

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

### `DPTheory.Paper01.boostingPostprocess` (`def`, L9203)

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

### `DPTheory.Paper01.boostingMech` (`def`, L9219)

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

### `DPTheory.Paper01.weightedGaussMap` (`def`, L9384)

```lean
def DPTheory.Paper01.weightedGaussMap :
{n d r S : ℕ} →
  ℝ →
    (Fin n → Fin d → Bool) →
      (Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)) →
        (DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) → DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ
:=
fun {n d r S} σ₀ D u g U =>
  if 0 < DPTheory.Paper01.scopeWeight u U then
    DPTheory.Paper01.empiricalParity D U + σ₀ / √(DPTheory.Paper01.scopeWeight u U) * g U
  else g U
```

### `DPTheory.Paper01.genGap` (`def`, L10185)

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

## 2. Headline Theorems / Lemmas / Propositions / Corollaries (242)

### `DPTheory.Paper01.instIsProbabilityMeasureStdGaussian` (`theorem`, L179)

```lean
theorem DPTheory.Paper01.instIsProbabilityMeasureStdGaussian :
∀ (ι : Type u_1) [inst : Fintype ι],
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper01.stdGaussianMeasure ι)
```

### `DPTheory.Paper01.hCard_eq_sum_choose` (`theorem`, L239)

```lean
theorem DPTheory.Paper01.hCard_eq_sum_choose :
∀ (d r : ℕ), DPTheory.Paper01.hCard d r = ∑ j ∈ Finset.range (r + 1), d.choose j
```

### `DPTheory.Paper01.hCard_one` (`theorem`, L261)

```lean
theorem DPTheory.Paper01.hCard_one :
∀ (d : ℕ), DPTheory.Paper01.hCard d 1 = d + 1
```

### `DPTheory.Paper01.hCard_ge_add_one` (`theorem`, L266)

```lean
theorem DPTheory.Paper01.hCard_ge_add_one :
∀ {d r : ℕ}, 1 ≤ r → d + 1 ≤ DPTheory.Paper01.hCard d r
```

### `DPTheory.Paper01.hCard_bounds` (`theorem`, L279)

```lean
theorem DPTheory.Paper01.hCard_bounds :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      3 ≤ DPTheory.Paper01.hCard d r ∧
        d < DPTheory.Paper01.hCard d r ∧ 1 < Real.log (2 * ↑(DPTheory.Paper01.hCard d r))
```

### `DPTheory.Paper01.moment_diag_eq_one` (`theorem`, L300)

```lean
theorem DPTheory.Paper01.moment_diag_eq_one :
∀ {d ℓ : ℕ} {M : Matrix (DPTheory.Paper01.MomentIdx d ℓ) (DPTheory.Paper01.MomentIdx d ℓ) ℝ},
  M ⟨∅, ⋯⟩ ⟨∅, ⋯⟩ = 1 →
    (∀ (I J I' J' : DPTheory.Paper01.MomentIdx d ℓ),
        symmDiff ↑I ↑J = symmDiff ↑I' ↑J' → M I J = M I' J') →
      ∀ (I : DPTheory.Paper01.MomentIdx d ℓ), M I I = 1
```

### `DPTheory.Paper01.posSemidef_abs_entry_le` (`theorem`, L308)

```lean
theorem DPTheory.Paper01.posSemidef_abs_entry_le :
∀ {N : Type u_1} [Fintype N] [DecidableEq N] {M : Matrix N N ℝ},
  M.PosSemidef → ∀ (i j : N), |M i j| ≤ (M i i + M j j) / 2
```

### `DPTheory.Paper01.exists_split_of_card_le_two_mul` (`theorem`, L347)

```lean
theorem DPTheory.Paper01.exists_split_of_card_le_two_mul :
∀ {d ℓ : ℕ} (U : Finset (Fin d)), U.card ≤ 2 * ℓ → ∃ I J, symmDiff ↑I ↑J = U
```

### `DPTheory.Paper01.inKSoS_zero` (`theorem`, L380)

```lean
theorem DPTheory.Paper01.inKSoS_zero :
∀ (d k ℓ : ℕ), DPTheory.Paper01.InKSoS d k ℓ 0
```

### `DPTheory.Paper01.inKSoS_abs_le_one` (`theorem`, L407)

```lean
theorem DPTheory.Paper01.inKSoS_abs_le_one :
∀ {d k ℓ : ℕ},
  k ≤ 2 * ℓ →
    ∀ {Y : DPTheory.Paper01.ScopeSet d k → ℝ},
      DPTheory.Paper01.InKSoS d k ℓ Y → ∀ (U : DPTheory.Paper01.ScopeSet d k), |Y U| ≤ 1
```

### `DPTheory.Paper01.prod_symmDiff_of_sq_eq_one` (`theorem`, L417)

```lean
theorem DPTheory.Paper01.prod_symmDiff_of_sq_eq_one :
∀ {d : ℕ} {y : Fin d → ℝ},
  (∀ (i : Fin d), y i ^ 2 = 1) →
    ∀ (I J : Finset (Fin d)), (∏ i ∈ I, y i) * ∏ j ∈ J, y j = ∏ i ∈ symmDiff I J, y i
```

### `DPTheory.Paper01.inKSoS_boolean` (`theorem`, L450)

```lean
theorem DPTheory.Paper01.inKSoS_boolean :
∀ {d k ℓ : ℕ} {y : Fin d → ℝ},
  (∀ (i : Fin d), y i ^ 2 = 1) → DPTheory.Paper01.InKSoS d k ℓ fun U => ∏ i ∈ ↑U, y i
```

### `DPTheory.Paper01.inKSoS_convex_finset` (`theorem`, L477)

```lean
theorem DPTheory.Paper01.inKSoS_convex_finset :
∀ {d k ℓ : ℕ} {ι : Type u_1} (s : Finset ι) (w : ι → ℝ),
  (∀ i ∈ s, 0 ≤ w i) →
    ∑ i ∈ s, w i = 1 →
      ∀ (Y : ι → DPTheory.Paper01.ScopeSet d k → ℝ),
        (∀ i ∈ s, DPTheory.Paper01.InKSoS d k ℓ (Y i)) →
          DPTheory.Paper01.InKSoS d k ℓ fun U => ∑ i ∈ s, w i * Y i U
```

### `DPTheory.Paper01.posSemidef_gram_factorization` (`theorem`, L514)

```lean
theorem DPTheory.Paper01.posSemidef_gram_factorization :
∀ {N : Type u_1} [inst : Fintype N] [DecidableEq N] {M : Matrix N N ℝ},
  M.PosSemidef → ∃ B, ∀ (i j : N), M i j = ∑ k, B i k * B j k
```

### `DPTheory.Paper01.posSemidef_frobenius_inner_nonneg` (`theorem`, L546)

```lean
theorem DPTheory.Paper01.posSemidef_frobenius_inner_nonneg :
∀ {N : Type u_1} [inst : Fintype N] [DecidableEq N] {A B : Matrix N N ℝ},
  A.PosSemidef → B.PosSemidef → 0 ≤ ∑ i, ∑ j, A i j * B i j
```

### `DPTheory.Paper01.integral_exp_linear_stdGaussian` (`theorem`, L578)

```lean
theorem DPTheory.Paper01.integral_exp_linear_stdGaussian :
∀ {ι : Type u_1} [inst : Fintype ι] (a : ι → ℝ),
  ∫ (g : ι → ℝ), Real.exp (∑ i, a i * g i) ∂DPTheory.Paper01.stdGaussianMeasure ι =
    Real.exp ((∑ i, a i ^ 2) / 2)
```

### `DPTheory.Paper01.integrable_exp_linear_stdGaussian` (`theorem`, L595)

```lean
theorem DPTheory.Paper01.integrable_exp_linear_stdGaussian :
∀ {ι : Type u_1} [inst : Fintype ι] (a : ι → ℝ),
  MeasureTheory.Integrable (fun g => Real.exp (∑ i, a i * g i))
    (DPTheory.Paper01.stdGaussianMeasure ι)
```

### `DPTheory.Paper01.integrable_sum_finset` (`theorem`, L606)

```lean
theorem DPTheory.Paper01.integrable_sum_finset :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] {μ : MeasureTheory.Measure α}
  (s : Finset β) {f : β → α → ℝ},
  (∀ i ∈ s, MeasureTheory.Integrable (f i) μ) → MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) μ
```

### `DPTheory.Paper01.integral_sum_finset` (`theorem`, L620)

```lean
theorem DPTheory.Paper01.integral_sum_finset :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace α] {μ : MeasureTheory.Measure α}
  (s : Finset β) {f : β → α → ℝ},
  (∀ i ∈ s, MeasureTheory.Integrable (f i) μ) →
    ∫ (x : α), ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ (x : α), f i x ∂μ
```

### `DPTheory.Paper01.integrable_coord_stdGaussian` (`theorem`, L634)

```lean
theorem DPTheory.Paper01.integrable_coord_stdGaussian :
∀ {ι : Type u_1} [inst : Fintype ι] (i : ι),
  MeasureTheory.Integrable (fun g => g i) (DPTheory.Paper01.stdGaussianMeasure ι)
```

### `DPTheory.Paper01.integrable_coord_sq_stdGaussian` (`theorem`, L642)

```lean
theorem DPTheory.Paper01.integrable_coord_sq_stdGaussian :
∀ {ι : Type u_1} [inst : Fintype ι] (i : ι),
  MeasureTheory.Integrable (fun g => g i ^ 2) (DPTheory.Paper01.stdGaussianMeasure ι)
```

### `DPTheory.Paper01.integrable_coord_mul_stdGaussian` (`theorem`, L651)

```lean
theorem DPTheory.Paper01.integrable_coord_mul_stdGaussian :
∀ {ι : Type u_1} [inst : Fintype ι] (i j : ι),
  MeasureTheory.Integrable (fun g => g i * g j) (DPTheory.Paper01.stdGaussianMeasure ι)
```

### `DPTheory.Paper01.integral_coord_stdGaussian` (`theorem`, L661)

```lean
theorem DPTheory.Paper01.integral_coord_stdGaussian :
∀ {ι : Type u_1} [inst : Fintype ι] (i : ι),
  ∫ (g : ι → ℝ), g i ∂DPTheory.Paper01.stdGaussianMeasure ι = 0
```

### `DPTheory.Paper01.integral_coord_sq_stdGaussian` (`theorem`, L669)

```lean
theorem DPTheory.Paper01.integral_coord_sq_stdGaussian :
∀ {ι : Type u_1} [inst : Fintype ι] (i : ι),
  ∫ (g : ι → ℝ), g i ^ 2 ∂DPTheory.Paper01.stdGaussianMeasure ι = 1
```

### `DPTheory.Paper01.integral_coord_mul_stdGaussian` (`theorem`, L681)

```lean
theorem DPTheory.Paper01.integral_coord_mul_stdGaussian :
∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] (i j : ι),
  ∫ (g : ι → ℝ), g i * g j ∂DPTheory.Paper01.stdGaussianMeasure ι = if i = j then 1 else 0
```

### `DPTheory.Paper01.integrable_of_linear_growth_stdGaussian` (`theorem`, L705)

```lean
theorem DPTheory.Paper01.integrable_of_linear_growth_stdGaussian :
∀ {ι : Type u_1} [inst : Fintype ι] {f : (ι → ℝ) → ℝ},
  Continuous f →
    ∀ {C D : ℝ},
      (∀ (g : ι → ℝ), ‖f g‖ ≤ C * ∑ i, |g i| + D) →
        MeasureTheory.Integrable f (DPTheory.Paper01.stdGaussianMeasure ι)
```

### `DPTheory.Paper01.integrable_of_quad_growth_stdGaussian` (`theorem`, L717)

```lean
theorem DPTheory.Paper01.integrable_of_quad_growth_stdGaussian :
∀ {ι : Type u_1} [inst : Fintype ι] {f : (ι → ℝ) → ℝ},
  Continuous f →
    ∀ {C D : ℝ},
      (∀ (g : ι → ℝ), ‖f g‖ ≤ C * ∑ i, g i ^ 2 + D) →
        MeasureTheory.Integrable f (DPTheory.Paper01.stdGaussianMeasure ι)
```

### `DPTheory.Paper01.continuous_finset_sup'` (`theorem`, L729)

```lean
theorem DPTheory.Paper01.continuous_finset_sup' :
∀ {α : Type u_1} {X : Type u_2} [inst : TopologicalSpace X] (S : Finset α) (hS : S.Nonempty)
  (f : α → X → ℝ), (∀ k ∈ S, Continuous (f k)) → Continuous fun x => S.sup' hS fun k => f k x
```

### `DPTheory.Paper01.gaussian_max_bound` (`theorem`, L752)

```lean
theorem DPTheory.Paper01.gaussian_max_bound :
∀ {α : Type u_1} {ι : Type u_2} [inst : Fintype ι] (S : Finset α) (hS : S.Nonempty) (a : α → ι → ℝ)
  {σ : ℝ},
  0 ≤ σ →
    (∀ k ∈ S, ∑ i, a k i ^ 2 ≤ σ ^ 2) →
      ∫ (g : ι → ℝ), S.sup' hS fun k => ∑ i, a k i * g i ∂DPTheory.Paper01.stdGaussianMeasure ι ≤
        σ * √(2 * Real.log ↑S.card)
```

### `DPTheory.Paper01.map_precomp_stdGaussian` (`theorem`, L902)

```lean
theorem DPTheory.Paper01.map_precomp_stdGaussian :
∀ {α : Type u_1} {β : Type u_2} [inst : Fintype α] [inst_1 : Fintype β] [DecidableEq β] {φ : α → β},
  Function.Injective φ →
    MeasureTheory.Measure.map (fun g => g ∘ φ) (DPTheory.Paper01.stdGaussianMeasure β) =
      DPTheory.Paper01.stdGaussianMeasure α
```

### `DPTheory.Paper01.encodeScope_props` (`theorem`, L970)

```lean
theorem DPTheory.Paper01.encodeScope_props :
∀ (d r : ℕ) (U : DPTheory.Paper01.ScopeSet d (2 * r + 1)),
  have e := DPTheory.Paper01.encodeScope d r U;
  Disjoint {e.1} ↑e.2.1 ∧
    Disjoint {e.1} ↑e.2.2 ∧ Disjoint ↑e.2.1 ↑e.2.2 ∧ insert e.1 (↑e.2.1 ∪ ↑e.2.2) = ↑U
```

### `DPTheory.Paper01.encodeScope_injective` (`theorem`, L1018)

```lean
theorem DPTheory.Paper01.encodeScope_injective :
∀ (d r : ℕ), Function.Injective (DPTheory.Paper01.encodeScope d r)
```

### `DPTheory.Paper01.encodeScope_symmDiff` (`theorem`, L1026)

```lean
theorem DPTheory.Paper01.encodeScope_symmDiff :
∀ (d r : ℕ) (U : DPTheory.Paper01.ScopeSet d (2 * r + 1)),
  have e := DPTheory.Paper01.encodeScope d r U;
  symmDiff {e.1} (symmDiff ↑e.2.1 ↑e.2.2) = ↑U ∧
    symmDiff (insert e.1 ↑e.2.1) ↑e.2.2 = ↑U ∧ symmDiff (insert e.1 ↑e.2.2) ↑e.2.1 = ↑U
```

### `DPTheory.Paper01.extWeight_encodeScope` (`theorem`, L1059)

```lean
theorem DPTheory.Paper01.extWeight_encodeScope :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
  (U : DPTheory.Paper01.ScopeSet d (2 * r + 1)),
  DPTheory.Paper01.extWeight W (DPTheory.Paper01.encodeScope d r U) = W U
```

### `DPTheory.Paper01.extWeight_of_not_mem_range` (`theorem`, L1068)

```lean
theorem DPTheory.Paper01.extWeight_of_not_mem_range :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) {e : DPTheory.Paper01.EncTriple d r},
  (¬∃ U, DPTheory.Paper01.encodeScope d r U = e) → DPTheory.Paper01.extWeight W e = 0
```

### `DPTheory.Paper01.extWeight_nonneg` (`theorem`, L1074)

```lean
theorem DPTheory.Paper01.extWeight_nonneg :
∀ {d r : ℕ} {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  DPTheory.Paper01.IsProbDist W →
    ∀ (e : DPTheory.Paper01.EncTriple d r), 0 ≤ DPTheory.Paper01.extWeight W e
```

### `DPTheory.Paper01.sum_extWeight_eq_one` (`theorem`, L1082)

```lean
theorem DPTheory.Paper01.sum_extWeight_eq_one :
∀ {d r : ℕ} {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  DPTheory.Paper01.IsProbDist W → ∑ e, DPTheory.Paper01.extWeight W e = 1
```

### `DPTheory.Paper01.peelThreshold_pos` (`theorem`, L1104)

```lean
theorem DPTheory.Paper01.peelThreshold_pos :
∀ {d r : ℕ}, 2 ≤ d → 1 ≤ r → 0 < DPTheory.Paper01.peelThreshold d r
```

### `DPTheory.Paper01.regFloor_pos` (`theorem`, L1110)

```lean
theorem DPTheory.Paper01.regFloor_pos :
∀ {d r : ℕ}, 2 ≤ d → 1 ≤ r → 0 < DPTheory.Paper01.regFloor d r
```

### `DPTheory.Paper01.card_heavyAB_lt` (`theorem`, L1134)

```lean
theorem DPTheory.Paper01.card_heavyAB_lt :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ↑(DPTheory.Paper01.heavyAB W).card < ↑(DPTheory.Paper01.hCard d r) * √↑d
```

### `DPTheory.Paper01.card_heavyAC_lt` (`theorem`, L1173)

```lean
theorem DPTheory.Paper01.card_heavyAC_lt :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ↑(DPTheory.Paper01.heavyAC W).card < ↑(DPTheory.Paper01.hCard d r) * √↑d
```

### `DPTheory.Paper01.sosSupOn_nonempty` (`theorem`, L1234)

```lean
theorem DPTheory.Paper01.sosSupOn_nonempty :
∀ {d r : ℕ} (S : Finset (DPTheory.Paper01.EncTriple d r))
  (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) (g : DPTheory.Paper01.EncTriple d r → ℝ),
  {v |
      ∃ Y,
        DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y ∧
          v =
            ∑ U,
              if DPTheory.Paper01.encodeScope d r U ∈ S then
                √(W U) * g (DPTheory.Paper01.encodeScope d r U) * Y U
              else 0}.Nonempty
```

### `DPTheory.Paper01.sosSupOn_bddAbove` (`theorem`, L1240)

```lean
theorem DPTheory.Paper01.sosSupOn_bddAbove :
∀ {d r : ℕ},
  1 ≤ r →
    ∀ (S : Finset (DPTheory.Paper01.EncTriple d r))
      (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) (g : DPTheory.Paper01.EncTriple d r → ℝ),
      BddAbove
        {v |
          ∃ Y,
            DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y ∧
              v =
                ∑ U,
                  if DPTheory.Paper01.encodeScope d r U ∈ S then
                    √(W U) * g (DPTheory.Paper01.encodeScope d r U) * Y U
                  else 0}
```

### `DPTheory.Paper01.sosSupOn_nonneg` (`theorem`, L1259)

```lean
theorem DPTheory.Paper01.sosSupOn_nonneg :
∀ {d r : ℕ},
  1 ≤ r →
    ∀ (S : Finset (DPTheory.Paper01.EncTriple d r))
      (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) (g : DPTheory.Paper01.EncTriple d r → ℝ),
      0 ≤ DPTheory.Paper01.sosSupOn S W g
```

### `DPTheory.Paper01.sosSupOn_le` (`theorem`, L1264)

```lean
theorem DPTheory.Paper01.sosSupOn_le :
∀ {d r : ℕ} (S : Finset (DPTheory.Paper01.EncTriple d r))
  (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) (g : DPTheory.Paper01.EncTriple d r → ℝ)
  {B : ℝ},
  (∀ (Y : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
      DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y →
        (∑ U,
            if DPTheory.Paper01.encodeScope d r U ∈ S then
              √(W U) * g (DPTheory.Paper01.encodeScope d r U) * Y U
            else 0) ≤
          B) →
    DPTheory.Paper01.sosSupOn S W g ≤ B
```

### `DPTheory.Paper01.le_sosSupOn` (`theorem`, L1272)

```lean
theorem DPTheory.Paper01.le_sosSupOn :
∀ {d r : ℕ},
  1 ≤ r →
    ∀ (S : Finset (DPTheory.Paper01.EncTriple d r))
      (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) (g : DPTheory.Paper01.EncTriple d r → ℝ)
      {Y : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
      DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y →
        (∑ U,
            if DPTheory.Paper01.encodeScope d r U ∈ S then
              √(W U) * g (DPTheory.Paper01.encodeScope d r U) * Y U
            else 0) ≤
          DPTheory.Paper01.sosSupOn S W g
```

### `DPTheory.Paper01.continuous_sosSupOn` (`theorem`, L1280)

```lean
theorem DPTheory.Paper01.continuous_sosSupOn :
∀ {d r : ℕ},
  1 ≤ r →
    ∀ (S : Finset (DPTheory.Paper01.EncTriple d r))
      (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ), Continuous (DPTheory.Paper01.sosSupOn S W)
```

### `DPTheory.Paper01.integrable_sosSupOn` (`theorem`, L1337)

```lean
theorem DPTheory.Paper01.integrable_sosSupOn :
∀ {d r : ℕ},
  1 ≤ r →
    ∀ (S : Finset (DPTheory.Paper01.EncTriple d r))
      (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
      MeasureTheory.Integrable (DPTheory.Paper01.sosSupOn S W)
        (DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r))
```

### `DPTheory.Paper01.sosSupOn_partition_le` (`theorem`, L1365)

```lean
theorem DPTheory.Paper01.sosSupOn_partition_le :
∀ {d r : ℕ},
  1 ≤ r →
    ∀ (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ) (g : DPTheory.Paper01.EncTriple d r → ℝ),
      DPTheory.Paper01.sosSupOn Finset.univ W g ≤
        DPTheory.Paper01.sosSupOn (DPTheory.Paper01.peelSetAB W) W g +
            DPTheory.Paper01.sosSupOn (DPTheory.Paper01.peelSetAC W) W g +
          DPTheory.Paper01.sosSupOn (DPTheory.Paper01.remSet W) W g
```

### `DPTheory.Paper01.two_mul_KG_sqrt_log_two_lt_three` (`theorem`, L1393)

```lean
theorem DPTheory.Paper01.two_mul_KG_sqrt_log_two_lt_three :
∀ {K_G : ℝ}, 0 ≤ K_G → K_G < 1.783 → 2 * K_G * √(Real.log 2) < 3
```

### `DPTheory.Paper01.peelAB_expectation_bound` (`theorem`, L1408)

```lean
theorem DPTheory.Paper01.peelAB_expectation_bound :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          DPTheory.Paper01.GrothendieckBound →
            ∫ (g : DPTheory.Paper01.EncTriple d r → ℝ),
                DPTheory.Paper01.sosSupOn (DPTheory.Paper01.peelSetAB W) W
                  g ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r) <
              3 * ↑d ^ (1 / 4) * √↑(DPTheory.Paper01.hCard d r)
```

### `DPTheory.Paper01.peelAC_expectation_bound` (`theorem`, L1686)

```lean
theorem DPTheory.Paper01.peelAC_expectation_bound :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          DPTheory.Paper01.GrothendieckBound →
            ∫ (g : DPTheory.Paper01.EncTriple d r → ℝ),
                DPTheory.Paper01.sosSupOn (DPTheory.Paper01.peelSetAC W) W
                  g ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r) <
              3 * ↑d ^ (1 / 4) * √↑(DPTheory.Paper01.hCard d r)
```

### `DPTheory.Paper01.regWeight_nonneg` (`theorem`, L1964)

```lean
theorem DPTheory.Paper01.regWeight_nonneg :
∀ {d r : ℕ} {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  DPTheory.Paper01.IsProbDist W →
    ∀ (e : DPTheory.Paper01.EncTriple d r), 0 ≤ DPTheory.Paper01.regWeight W e
```

### `DPTheory.Paper01.regWeight_regularity` (`theorem`, L1972)

```lean
theorem DPTheory.Paper01.regWeight_regularity :
∀ {d r : ℕ} {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  DPTheory.Paper01.IsProbDist W →
    ∑ e, DPTheory.Paper01.regWeight W e ≤ 1 ∧
      (∀ (a : Fin d) (b : DPTheory.Paper01.HalfScope d r),
          DPTheory.Paper01.margAB (DPTheory.Paper01.regWeight W) a b ≤
            DPTheory.Paper01.peelThreshold d r) ∧
        ∀ (a : Fin d) (c : DPTheory.Paper01.HalfScope d r),
          DPTheory.Paper01.margAC (DPTheory.Paper01.regWeight W) a c ≤
            DPTheory.Paper01.peelThreshold d r
```

### `DPTheory.Paper01.sliceWeight_nonneg` (`theorem`, L2021)

```lean
theorem DPTheory.Paper01.sliceWeight_nonneg :
∀ {d r : ℕ} {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  DPTheory.Paper01.IsProbDist W → ∀ (a : Fin d), 0 ≤ DPTheory.Paper01.sliceWeight W a
```

### `DPTheory.Paper01.sum_sliceWeight_le_one` (`theorem`, L2025)

```lean
theorem DPTheory.Paper01.sum_sliceWeight_le_one :
∀ {d r : ℕ} {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  DPTheory.Paper01.IsProbDist W → ∑ a, DPTheory.Paper01.sliceWeight W a ≤ 1
```

### `DPTheory.Paper01.shiftedAlpha_bounds` (`theorem`, L2030)

```lean
theorem DPTheory.Paper01.shiftedAlpha_bounds :
∀ {d r : ℕ},
  2 ≤ d →
    ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
      DPTheory.Paper01.IsProbDist W →
        (∀ (a : Fin d), DPTheory.Paper01.sliceWeight W a ≤ DPTheory.Paper01.shiftedAlpha W a) ∧
          (∀ (a : Fin d), 1 / ↑d ≤ DPTheory.Paper01.shiftedAlpha W a) ∧
            (∀ (a : Fin d), 0 < DPTheory.Paper01.shiftedAlpha W a) ∧
              ∑ a, DPTheory.Paper01.shiftedAlpha W a ≤ 2
```

### `DPTheory.Paper01.integral_Nmat_eq_ENmat` (`theorem`, L2060)

```lean
theorem DPTheory.Paper01.integral_Nmat_eq_ENmat :
∀ {d r : ℕ} {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  DPTheory.Paper01.IsProbDist W →
    ∀ (p q : DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r),
      ∫ (g : DPTheory.Paper01.EncTriple d r → ℝ),
          DPTheory.Paper01.Nmat W g g p
            q ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r) =
        DPTheory.Paper01.ENmat W p q
```

### `DPTheory.Paper01.weighted_sos_cauchy_schwarz` (`theorem`, L2129)

```lean
theorem DPTheory.Paper01.weighted_sos_cauchy_schwarz :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ∀ (g : DPTheory.Paper01.EncTriple d r → ℝ)
            {Y : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ}
            {M :
              Matrix (DPTheory.Paper01.MomentIdx d (2 * r)) (DPTheory.Paper01.MomentIdx d (2 * r))
                ℝ},
            M.PosSemidef →
              M ⟨∅, ⋯⟩ ⟨∅, ⋯⟩ = 1 →
                (∀ (I J I' J' : DPTheory.Paper01.MomentIdx d (2 * r)),
                    symmDiff ↑I ↑J = symmDiff ↑I' ↑J' → M I J = M I' J') →
                  (∀ (U : DPTheory.Paper01.ScopeSet d (2 * r + 1))
                      (I J : DPTheory.Paper01.MomentIdx d (2 * r)),
                      symmDiff ↑I ↑J = ↑U → Y U = M I J) →
                    (∑ U,
                          if DPTheory.Paper01.encodeScope d r U ∈ DPTheory.Paper01.remSet W then
                            √(W U) * g (DPTheory.Paper01.encodeScope d r U) * Y U
                          else 0) ^
                        2 ≤
                      2 *
                        ∑ p,
                          ∑ q,
                            DPTheory.Paper01.Nmat W g g p q *
                              M (DPTheory.Paper01.symmDiffHalf p.1 p.2)
                                (DPTheory.Paper01.symmDiffHalf q.1 q.2)
```

### `DPTheory.Paper01.mean_contribution_eq_and_le` (`theorem`, L2406)

```lean
theorem DPTheory.Paper01.mean_contribution_eq_and_le :
∀ {d r : ℕ},
  2 ≤ d →
    ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
      DPTheory.Paper01.IsProbDist W →
        ∀
          {M :
            Matrix (DPTheory.Paper01.MomentIdx d (2 * r)) (DPTheory.Paper01.MomentIdx d (2 * r)) ℝ},
          M ⟨∅, ⋯⟩ ⟨∅, ⋯⟩ = 1 →
            (∀ (I J I' J' : DPTheory.Paper01.MomentIdx d (2 * r)),
                symmDiff ↑I ↑J = symmDiff ↑I' ↑J' → M I J = M I' J') →
              2 *
                    ∑ p,
                      ∑ q,
                        DPTheory.Paper01.ENmat W p q *
                          M (DPTheory.Paper01.symmDiffHalf p.1 p.2)
                            (DPTheory.Paper01.symmDiffHalf q.1 q.2) =
                  2 * ∑ a, DPTheory.Paper01.sliceWeight W a / DPTheory.Paper01.shiftedAlpha W a ∧
                2 * ∑ a, DPTheory.Paper01.sliceWeight W a / DPTheory.Paper01.shiftedAlpha W a ≤
                  2 * ↑d
```

### `DPTheory.Paper01.varProxyV1_nonneg` (`theorem`, L2481)

```lean
theorem DPTheory.Paper01.varProxyV1_nonneg :
∀ {d r : ℕ} {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  DPTheory.Paper01.IsProbDist W →
    ∀ (p : DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r),
      0 ≤ DPTheory.Paper01.varProxyV1 W p
```

### `DPTheory.Paper01.varProxyV2_nonneg` (`theorem`, L2488)

```lean
theorem DPTheory.Paper01.varProxyV2_nonneg :
∀ {d r : ℕ} {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  DPTheory.Paper01.IsProbDist W →
    ∀ (q : DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r),
      0 ≤ DPTheory.Paper01.varProxyV2 W q
```

### `DPTheory.Paper01.precondU_ge_regFloor` (`theorem`, L2495)

```lean
theorem DPTheory.Paper01.precondU_ge_regFloor :
∀ {d r : ℕ} {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  DPTheory.Paper01.IsProbDist W →
    ∀ (p : DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r),
      DPTheory.Paper01.regFloor d r ≤ DPTheory.Paper01.precondU W p
```

### `DPTheory.Paper01.precondV_ge_regFloor` (`theorem`, L2499)

```lean
theorem DPTheory.Paper01.precondV_ge_regFloor :
∀ {d r : ℕ} {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  DPTheory.Paper01.IsProbDist W →
    ∀ (q : DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r),
      DPTheory.Paper01.regFloor d r ≤ DPTheory.Paper01.precondV W q
```

### `DPTheory.Paper01.precondU_pos` (`theorem`, L2503)

```lean
theorem DPTheory.Paper01.precondU_pos :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ∀ (p : DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r),
            0 < DPTheory.Paper01.precondU W p
```

### `DPTheory.Paper01.precondV_pos` (`theorem`, L2508)

```lean
theorem DPTheory.Paper01.precondV_pos :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ∀ (q : DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r),
            0 < DPTheory.Paper01.precondV W q
```

### `DPTheory.Paper01.trace_precond_le` (`theorem`, L2513)

```lean
theorem DPTheory.Paper01.trace_precond_le :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ∑ p, DPTheory.Paper01.precondU W p ≤ 2 * ↑d ∧ ∑ q, DPTheory.Paper01.precondV W q ≤ 2 * ↑d
```

### `DPTheory.Paper01.block_congruence_posSemidef` (`theorem`, L2585)

```lean
theorem DPTheory.Paper01.block_congruence_posSemidef :
∀ {ι₁ : Type u_1} {ι₂ : Type u_2} [inst : Fintype ι₁] [inst_1 : Fintype ι₂]
  [inst_2 : DecidableEq ι₁] [inst_3 : DecidableEq ι₂] (u : ι₁ → ℝ) (v : ι₂ → ℝ),
  (∀ (i : ι₁), 0 ≤ u i) →
    (∀ (j : ι₂), 0 ≤ v j) →
      ∀ (ΔX : Matrix ι₁ ι₂ ℝ),
        have γ := ‖ΔX‖;
        have ΔN := fun i j => √(u i) * ΔX i j * √(v j);
        (Matrix.fromBlocks (Matrix.diagonal fun i => γ * u i) (-ΔN) (-ΔN.transpose)
            (Matrix.diagonal fun j => γ * v j)).PosSemidef
```

### `DPTheory.Paper01.step3_pointwise_Z_sq_bound` (`theorem`, L2716)

```lean
theorem DPTheory.Paper01.step3_pointwise_Z_sq_bound :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ∀ (g : DPTheory.Paper01.EncTriple d r → ℝ),
            DPTheory.Paper01.sosSupOn (DPTheory.Paper01.remSet W) W g ^ 2 ≤
                2 * ∑ a, DPTheory.Paper01.sliceWeight W a / DPTheory.Paper01.shiftedAlpha W a +
                  4 * ↑d * ‖DPTheory.Paper01.deltaX W g‖ ∧
              2 * ∑ a, DPTheory.Paper01.sliceWeight W a / DPTheory.Paper01.shiftedAlpha W a +
                  4 * ↑d * ‖DPTheory.Paper01.deltaX W g‖ ≤
                2 * ↑d + 4 * ↑d * ‖DPTheory.Paper01.deltaX W g‖
```

### `DPTheory.Paper01.rot45_involutive` (`theorem`, L2860)

```lean
theorem DPTheory.Paper01.rot45_involutive :
Function.Involutive DPTheory.Paper01.rot45
```

### `DPTheory.Paper01.rot45_continuous` (`theorem`, L2872)

```lean
theorem DPTheory.Paper01.rot45_continuous :
Continuous DPTheory.Paper01.rot45
```

### `DPTheory.Paper01.rot45_measurable` (`theorem`, L2876)

```lean
theorem DPTheory.Paper01.rot45_measurable :
Measurable DPTheory.Paper01.rot45
```

### `DPTheory.Paper01.map_rot45_volume` (`theorem`, L2878)

```lean
theorem DPTheory.Paper01.map_rot45_volume :
MeasureTheory.Measure.map DPTheory.Paper01.rot45 MeasureTheory.volume = MeasureTheory.volume
```

### `DPTheory.Paper01.gaussianPDF_rot45_inv` (`theorem`, L2925)

```lean
theorem DPTheory.Paper01.gaussianPDF_rot45_inv :
∀ (p : ℝ × ℝ),
  ProbabilityTheory.gaussianPDF 0 1 (DPTheory.Paper01.rot45 p).1 *
      ProbabilityTheory.gaussianPDF 0 1 (DPTheory.Paper01.rot45 p).2 =
    ProbabilityTheory.gaussianPDF 0 1 p.1 * ProbabilityTheory.gaussianPDF 0 1 p.2
```

### `DPTheory.Paper01.map_rot45_gaussian2` (`theorem`, L2954)

```lean
theorem DPTheory.Paper01.map_rot45_gaussian2 :
MeasureTheory.Measure.map DPTheory.Paper01.rot45
    ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) =
  (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)
```

### `DPTheory.Paper01.rot45Vec_involutive` (`theorem`, L3006)

```lean
theorem DPTheory.Paper01.rot45Vec_involutive :
∀ {ι : Type u_1}, Function.Involutive DPTheory.Paper01.rot45Vec
```

### `DPTheory.Paper01.measurePreserving_rot45Vec_stdGaussian` (`theorem`, L3035)

```lean
theorem DPTheory.Paper01.measurePreserving_rot45Vec_stdGaussian :
∀ (ι : Type u_1) [inst : Fintype ι],
  MeasureTheory.MeasurePreserving DPTheory.Paper01.rot45Vec
    ((DPTheory.Paper01.stdGaussianMeasure ι).prod (DPTheory.Paper01.stdGaussianMeasure ι))
    ((DPTheory.Paper01.stdGaussianMeasure ι).prod (DPTheory.Paper01.stdGaussianMeasure ι))
```

### `DPTheory.Paper01.integrable_sum_finset_vec` (`theorem`, L3058)

```lean
theorem DPTheory.Paper01.integrable_sum_finset_vec :
∀ {Ω : Type u_1} {ι : Type u_2} {E : Type u_3} [inst : MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} [inst_1 : NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
  (s : Finset ι) {f : ι → Ω → E},
  (∀ i ∈ s, MeasureTheory.Integrable (f i) μ) → MeasureTheory.Integrable (fun ω => ∑ i ∈ s, f i ω) μ
```

### `DPTheory.Paper01.integral_sum_finset_vec` (`theorem`, L3071)

```lean
theorem DPTheory.Paper01.integral_sum_finset_vec :
∀ {Ω : Type u_1} {ι : Type u_2} {E : Type u_3} [inst : MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℝ E]
  [DecidableEq ι] (s : Finset ι) {f : ι → Ω → E},
  (∀ i ∈ s, MeasureTheory.Integrable (f i) μ) →
    ∫ (ω : Ω), ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ (ω : Ω), f i ω ∂μ
```

### `DPTheory.Paper01.Xmat_eq_sum_Mij` (`theorem`, L3098)

```lean
theorem DPTheory.Paper01.Xmat_eq_sum_Mij :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ∀ (s t : DPTheory.Paper01.EncTriple d r → ℝ),
            DPTheory.Paper01.Xmat W s t = ∑ i, ∑ j, (s i * t j) • DPTheory.Paper01.Mij W i j
```

### `DPTheory.Paper01.Xmat_rotation_decoupling` (`theorem`, L3157)

```lean
theorem DPTheory.Paper01.Xmat_rotation_decoupling :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
  (g g' : DPTheory.Paper01.EncTriple d r → ℝ),
  have st := DPTheory.Paper01.rot45Vec (g, g');
  DPTheory.Paper01.Xmat W g g - DPTheory.Paper01.Xmat W g' g' =
    DPTheory.Paper01.Xmat W st.1 st.2 + DPTheory.Paper01.Xmat W st.2 st.1
```

### `DPTheory.Paper01.integrable_Xmat_diag` (`theorem`, L3198)

```lean
theorem DPTheory.Paper01.integrable_Xmat_diag :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          MeasureTheory.Integrable (fun g => DPTheory.Paper01.Xmat W g g)
            (DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r))
```

### `DPTheory.Paper01.integral_Xmat_diag` (`theorem`, L3209)

```lean
theorem DPTheory.Paper01.integral_Xmat_diag :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ∫ (g : DPTheory.Paper01.EncTriple d r → ℝ),
              DPTheory.Paper01.Xmat W g
                g ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r) =
            DPTheory.Paper01.EXmat W
```

### `DPTheory.Paper01.integrable_Xmat_prod` (`theorem`, L3283)

```lean
theorem DPTheory.Paper01.integrable_Xmat_prod :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          MeasureTheory.Integrable (fun p => DPTheory.Paper01.Xmat W p.1 p.2)
            ((DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r)).prod
              (DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r)))
```

### `DPTheory.Paper01.integrable_deltaX_norm` (`theorem`, L3298)

```lean
theorem DPTheory.Paper01.integrable_deltaX_norm :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          MeasureTheory.Integrable (fun g => ‖DPTheory.Paper01.deltaX W g‖)
            (DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r))
```

### `DPTheory.Paper01.step4_jensen_decoupling_bound` (`theorem`, L3304)

```lean
theorem DPTheory.Paper01.step4_jensen_decoupling_bound :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ∫ (g : DPTheory.Paper01.EncTriple d r → ℝ),
              ‖DPTheory.Paper01.deltaX W
                  g‖ ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r) ≤
            2 *
              ∫ (p : (DPTheory.Paper01.EncTriple d r → ℝ) × (DPTheory.Paper01.EncTriple d r → ℝ)),
                ‖DPTheory.Paper01.Xmat W p.1
                    p.2‖ ∂(DPTheory.Paper01.stdGaussianMeasure
                      (DPTheory.Paper01.EncTriple d r)).prod
                  (DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r))
```

### `DPTheory.Paper01.l2_opNorm_le_of_sum_sq_le` (`theorem`, L3380)

```lean
theorem DPTheory.Paper01.l2_opNorm_le_of_sum_sq_le :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] [DecidableEq m]
  [inst_3 : DecidableEq n] (A : Matrix m n ℝ) {C : ℝ},
  0 ≤ C → (∀ (x : n → ℝ), ∑ i, (∑ j, A i j * x j) ^ 2 ≤ C ^ 2 * ∑ j, x j ^ 2) → ‖A‖ ≤ C
```

### `DPTheory.Paper01.l2_opNorm_transpose_mul` (`theorem`, L3408)

```lean
theorem DPTheory.Paper01.l2_opNorm_transpose_mul :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] [DecidableEq m]
  [inst_3 : DecidableEq n] (A : Matrix m n ℝ), ‖A.transpose * A‖ = ‖A‖ ^ 2
```

### `DPTheory.Paper01.l2_opNorm_mul_transpose` (`theorem`, L3417)

```lean
theorem DPTheory.Paper01.l2_opNorm_mul_transpose :
∀ {m : Type u_1} {n : Type u_2} [inst : Fintype m] [inst_1 : Fintype n] [inst_2 : DecidableEq m]
  [inst_3 : DecidableEq n] (A : Matrix m n ℝ), ‖A * A.transpose‖ = ‖A‖ ^ 2
```

### `DPTheory.Paper01.l2_opNorm_fromBlocks_diag` (`theorem`, L3426)

```lean
theorem DPTheory.Paper01.l2_opNorm_fromBlocks_diag :
∀ {m₁ : Type u_1} {m₂ : Type u_2} {n₁ : Type u_3} {n₂ : Type u_4} [inst : Fintype m₁]
  [inst_1 : Fintype m₂] [inst_2 : Fintype n₁] [inst_3 : Fintype n₂] [DecidableEq m₁]
  [DecidableEq m₂] [inst_6 : DecidableEq n₁] [inst_7 : DecidableEq n₂] (A : Matrix m₁ n₁ ℝ)
  (B : Matrix m₂ n₂ ℝ), ‖Matrix.fromBlocks A 0 0 B‖ = max ‖A‖ ‖B‖
```

### `DPTheory.Paper01.l2_opNorm_diagonal_le` (`theorem`, L3541)

```lean
theorem DPTheory.Paper01.l2_opNorm_diagonal_le :
∀ {m : Type u_1} [inst : Fintype m] [inst_1 : DecidableEq m] (D : Matrix m m ℝ) {C : ℝ},
  0 ≤ C → (∀ (i j : m), i ≠ j → D i j = 0) → (∀ (i : m), 0 ≤ D i i ∧ D i i ≤ C) → ‖D‖ ≤ C
```

### `DPTheory.Paper01.Xmat_eq_sum_Hmat` (`theorem`, L3614)

```lean
theorem DPTheory.Paper01.Xmat_eq_sum_Hmat :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ∀ (s t : DPTheory.Paper01.EncTriple d r → ℝ),
            DPTheory.Paper01.Xmat W s t = ∑ i, s i • DPTheory.Paper01.Hmat W t i
```

### `DPTheory.Paper01.sum_Hmat_mul_transpose` (`theorem`, L3624)

```lean
theorem DPTheory.Paper01.sum_Hmat_mul_transpose :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
  (t : DPTheory.Paper01.EncTriple d r → ℝ),
  ∑ i, DPTheory.Paper01.Hmat W t i * (DPTheory.Paper01.Hmat W t i).transpose =
    DPTheory.Paper01.Rmat W t * (DPTheory.Paper01.Rmat W t).transpose
```

### `DPTheory.Paper01.sum_Hmat_transpose_mul` (`theorem`, L3630)

```lean
theorem DPTheory.Paper01.sum_Hmat_transpose_mul :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
  (t : DPTheory.Paper01.EncTriple d r → ℝ),
  ∑ i, (DPTheory.Paper01.Hmat W t i).transpose * DPTheory.Paper01.Hmat W t i =
    (DPTheory.Paper01.Cmat W t).transpose * DPTheory.Paper01.Cmat W t
```

### `DPTheory.Paper01.matrixVarianceParam_Hmat_eq` (`theorem`, L3636)

```lean
theorem DPTheory.Paper01.matrixVarianceParam_Hmat_eq :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
  (t : DPTheory.Paper01.EncTriple d r → ℝ),
  DPTheory.Paper01.matrixVarianceParam (DPTheory.Paper01.Hmat W t) = ‖DPTheory.Paper01.Ymat W t‖ ^ 2
```

### `DPTheory.Paper01.Ymat_eq_sum_YmatJ` (`theorem`, L3651)

```lean
theorem DPTheory.Paper01.Ymat_eq_sum_YmatJ :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
  (t : DPTheory.Paper01.EncTriple d r → ℝ),
  DPTheory.Paper01.Ymat W t = ∑ j, t j • DPTheory.Paper01.YmatJ W j
```

### `DPTheory.Paper01.sum_YmatJ_mul_transpose` (`theorem`, L3657)

```lean
theorem DPTheory.Paper01.sum_YmatJ_mul_transpose :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
  ∑ j, DPTheory.Paper01.YmatJ W j * (DPTheory.Paper01.YmatJ W j).transpose =
    Matrix.fromBlocks (∑ j, DPTheory.Paper01.RmatJ W j * (DPTheory.Paper01.RmatJ W j).transpose) 0 0
      (∑ j, DPTheory.Paper01.CmatJ W j * (DPTheory.Paper01.CmatJ W j).transpose)
```

### `DPTheory.Paper01.sum_YmatJ_transpose_mul` (`theorem`, L3667)

```lean
theorem DPTheory.Paper01.sum_YmatJ_transpose_mul :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
  ∑ j, (DPTheory.Paper01.YmatJ W j).transpose * DPTheory.Paper01.YmatJ W j =
    Matrix.fromBlocks (∑ j, (DPTheory.Paper01.RmatJ W j).transpose * DPTheory.Paper01.RmatJ W j) 0 0
      (∑ j, (DPTheory.Paper01.CmatJ W j).transpose * DPTheory.Paper01.CmatJ W j)
```

### `DPTheory.Paper01.sum_RmatJ_mul_transpose_eq` (`theorem`, L3677)

```lean
theorem DPTheory.Paper01.sum_RmatJ_mul_transpose_eq :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
  ∑ j, DPTheory.Paper01.RmatJ W j * (DPTheory.Paper01.RmatJ W j).transpose =
    ∑ i, ∑ j, DPTheory.Paper01.Mij W i j * (DPTheory.Paper01.Mij W i j).transpose
```

### `DPTheory.Paper01.sum_CmatJ_transpose_mul_eq` (`theorem`, L3691)

```lean
theorem DPTheory.Paper01.sum_CmatJ_transpose_mul_eq :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
  ∑ j, (DPTheory.Paper01.CmatJ W j).transpose * DPTheory.Paper01.CmatJ W j =
    ∑ i, ∑ j, (DPTheory.Paper01.Mij W i j).transpose * DPTheory.Paper01.Mij W i j
```

### `DPTheory.Paper01.sum_CmatJ_mul_transpose_eq_Mcol` (`theorem`, L3705)

```lean
theorem DPTheory.Paper01.sum_CmatJ_mul_transpose_eq_Mcol :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
  ∑ j, DPTheory.Paper01.CmatJ W j * (DPTheory.Paper01.CmatJ W j).transpose =
    DPTheory.Paper01.Mcol W * (DPTheory.Paper01.Mcol W).transpose
```

### `DPTheory.Paper01.sum_RmatJ_transpose_mul_eq_Mrow` (`theorem`, L3711)

```lean
theorem DPTheory.Paper01.sum_RmatJ_transpose_mul_eq_Mrow :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
  ∑ j, (DPTheory.Paper01.RmatJ W j).transpose * DPTheory.Paper01.RmatJ W j =
    (DPTheory.Paper01.Mrow W).transpose * DPTheory.Paper01.Mrow W
```

### `DPTheory.Paper01.contraction1_row_variance` (`theorem`, L3717)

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

### `DPTheory.Paper01.contraction2_col_variance` (`theorem`, L3853)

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

### `DPTheory.Paper01.Mcol_rank1_block_formula` (`theorem`, L3985)

```lean
theorem DPTheory.Paper01.Mcol_rank1_block_formula :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ∀ (a a' : Fin d) (b b' b₁ b₂ c c' c₁ c₂ : DPTheory.Paper01.HalfScope d r),
            DPTheory.Paper01.Mcol W ((a, b, c), b₁, b₂) ((a', b', c'), c₁, c₂) =
              if a = a' ∧ b₁ = b ∧ b₂ = b' ∧ c₁ = c ∧ c₂ = c' then
                1 / DPTheory.Paper01.shiftedAlpha W a *
                    (√(DPTheory.Paper01.regWeight W (a, b, c)) /
                      √(DPTheory.Paper01.precondU W (b, b'))) *
                  (√(DPTheory.Paper01.regWeight W (a, b', c')) /
                    √(DPTheory.Paper01.precondV W (c, c')))
              else 0
```

### `DPTheory.Paper01.contraction3_mixed_col_norm` (`theorem`, L4014)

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

### `DPTheory.Paper01.Mrow_rank1_block_formula` (`theorem`, L4261)

```lean
theorem DPTheory.Paper01.Mrow_rank1_block_formula :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ∀ (a' a : Fin d) (b' b b₁ b₂ c' c c₁ c₂ : DPTheory.Paper01.HalfScope d r),
            DPTheory.Paper01.Mrow W ((a', b', c'), b₁, b₂) ((a, b, c), c₁, c₂) =
              if a = a' ∧ b₁ = b ∧ b₂ = b' ∧ c₁ = c ∧ c₂ = c' then
                1 / DPTheory.Paper01.shiftedAlpha W a *
                    (√(DPTheory.Paper01.regWeight W (a, b', c')) /
                      √(DPTheory.Paper01.precondU W (b, b'))) *
                  (√(DPTheory.Paper01.regWeight W (a, b, c)) /
                    √(DPTheory.Paper01.precondV W (c, c')))
              else 0
```

### `DPTheory.Paper01.contraction4_mixed_row_norm` (`theorem`, L4277)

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

### `DPTheory.Paper01.matrixVarianceParam_YmatJ_le` (`theorem`, L4523)

```lean
theorem DPTheory.Paper01.matrixVarianceParam_YmatJ_le :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          DPTheory.Paper01.matrixVarianceParam (DPTheory.Paper01.YmatJ W) ≤
            1 / DPTheory.Paper01.regFloor d r
```

### `DPTheory.Paper01.log_dim_first_tropp` (`theorem`, L4557)

```lean
theorem DPTheory.Paper01.log_dim_first_tropp :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      Real.log
          ↑(Fintype.card (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r) +
              Fintype.card (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)) ≤
        2 * Real.log (2 * ↑(DPTheory.Paper01.hCard d r))
```

### `DPTheory.Paper01.log_dim_second_tropp` (`theorem`, L4574)

```lean
theorem DPTheory.Paper01.log_dim_second_tropp :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      Real.log
          ↑(Fintype.card
                (DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r ⊕
                  DPTheory.Paper01.EncTriple d r ×
                    DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r) +
              Fintype.card
                (DPTheory.Paper01.EncTriple d r ×
                    DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r ⊕
                  DPTheory.Paper01.HalfScope d r × DPTheory.Paper01.HalfScope d r)) ≤
        5 * Real.log (2 * ↑(DPTheory.Paper01.hCard d r))
```

### `DPTheory.Paper01.step4_decoupled_X_expectation_bound` (`theorem`, L4615)

```lean
theorem DPTheory.Paper01.step4_decoupled_X_expectation_bound :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          DPTheory.Paper01.TroppMGS →
            ∫ (p : (DPTheory.Paper01.EncTriple d r → ℝ) × (DPTheory.Paper01.EncTriple d r → ℝ)),
                ‖DPTheory.Paper01.Xmat W p.1
                    p.2‖ ∂(DPTheory.Paper01.stdGaussianMeasure
                      (DPTheory.Paper01.EncTriple d r)).prod
                  (DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r)) ≤
              √40 * ↑(DPTheory.Paper01.hCard d r) * Real.log (2 * ↑(DPTheory.Paper01.hCard d r)) /
                √↑d
```

### `DPTheory.Paper01.sq_integral_le_integral_sq` (`theorem`, L4739)

```lean
theorem DPTheory.Paper01.sq_integral_le_integral_sq :
∀ {Ω : Type u_1} [inst : MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ] {f : Ω → ℝ},
  MeasureTheory.Integrable f μ →
    MeasureTheory.Integrable (fun ω => f ω ^ 2) μ → (∫ (ω : Ω), f ω ∂μ) ^ 2 ≤ ∫ (ω : Ω), f ω ^ 2 ∂μ
```

### `DPTheory.Paper01.step4_remSet_expectation_bound` (`theorem`, L4764)

```lean
theorem DPTheory.Paper01.step4_remSet_expectation_bound :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          DPTheory.Paper01.TroppMGS →
            ∫ (g : DPTheory.Paper01.EncTriple d r → ℝ),
                DPTheory.Paper01.sosSupOn (DPTheory.Paper01.remSet W) W
                  g ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.EncTriple d r) ≤
              8 * ↑d ^ (1 / 4) *
                √(↑(DPTheory.Paper01.hCard d r) * Real.log (2 * ↑(DPTheory.Paper01.hCard d r)))
```

### `DPTheory.Paper01.sosWidth_comp_encode` (`theorem`, L4859)

```lean
theorem DPTheory.Paper01.sosWidth_comp_encode :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
  (g : DPTheory.Paper01.EncTriple d r → ℝ),
  (DPTheory.Paper01.sosWidth W fun U => g (DPTheory.Paper01.encodeScope d r U)) =
    DPTheory.Paper01.sosSupOn Finset.univ W g
```

### `DPTheory.Paper01.theorem1_uniform_weighted_sos_width` (`theorem`, L4865)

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

### `DPTheory.Paper01.theorem1_k3_bound` (`theorem`, L4964)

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

### `DPTheory.Paper01.rademacherSign_abs` (`theorem`, L5050)

```lean
theorem DPTheory.Paper01.rademacherSign_abs :
∀ (b : Bool), |DPTheory.Paper01.rademacherSign b| = 1
```

### `DPTheory.Paper01.rademacherSign_sq` (`theorem`, L5053)

```lean
theorem DPTheory.Paper01.rademacherSign_sq :
∀ (b : Bool), DPTheory.Paper01.rademacherSign b ^ 2 = 1
```

### `DPTheory.Paper01.rademacherSign_not` (`theorem`, L5056)

```lean
theorem DPTheory.Paper01.rademacherSign_not :
∀ (b : Bool), (DPTheory.Paper01.rademacherSign !b) = -DPTheory.Paper01.rademacherSign b
```

### `DPTheory.Paper01.instIsProbabilityMeasureRademacher` (`theorem`, L5070)

```lean
theorem DPTheory.Paper01.instIsProbabilityMeasureRademacher :
∀ (m : ℕ), MeasureTheory.IsProbabilityMeasure (DPTheory.Paper01.rademacherMeasure m)
```

### `DPTheory.Paper01.integral_rademacherMeasure` (`theorem`, L5074)

```lean
theorem DPTheory.Paper01.integral_rademacherMeasure :
∀ (m : ℕ) (f : (Fin m → Bool) → ℝ),
  ∫ (ξ : Fin m → Bool), f ξ ∂DPTheory.Paper01.rademacherMeasure m = 1 / 2 ^ m * ∑ ξ, f ξ
```

### `DPTheory.Paper01.rademacherMeasure_real_setOf` (`theorem`, L5087)

```lean
theorem DPTheory.Paper01.rademacherMeasure_real_setOf :
∀ (m : ℕ) (P : (Fin m → Bool) → Prop),
  (DPTheory.Paper01.rademacherMeasure m).real {ξ | P ξ} =
    ↑(Finset.filter P Finset.univ).card / 2 ^ m
```

### `DPTheory.Paper01.xorSatFraction_eq` (`theorem`, L5119)

```lean
theorem DPTheory.Paper01.xorSatFraction_eq :
∀ {d r m : ℕ},
  1 ≤ m →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) (ξ : Fin m → Bool) (y : Fin d → Bool),
      (1 / ↑m *
          ∑ j,
            if
                (∏ i ∈ ↑(e j), if y i = true then 1 else -1) =
                  DPTheory.Paper01.rademacherSign (ξ j) then
              1
            else 0) =
        1 / 2 +
          (∑ j,
              DPTheory.Paper01.rademacherSign (ξ j) * ∏ i ∈ ↑(e j), if y i = true then 1 else -1) /
            (2 * ↑m)
```

### `DPTheory.Paper01.xorVal_eq_max_sat_fraction` (`theorem`, L5146)

```lean
theorem DPTheory.Paper01.xorVal_eq_max_sat_fraction :
∀ {d r m : ℕ},
  1 ≤ m →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) (ξ : Fin m → Bool),
      DPTheory.Paper01.xorVal e ξ =
        sSup
          {v |
            ∃ y,
              v =
                1 / ↑m *
                  ∑ j,
                    if
                        (∏ i ∈ ↑(e j), if y i = true then 1 else -1) =
                          DPTheory.Paper01.rademacherSign (ξ j) then
                      1
                    else 0}
```

### `DPTheory.Paper01.xorZ_nonempty` (`theorem`, L5218)

```lean
theorem DPTheory.Paper01.xorZ_nonempty :
∀ {d r m : ℕ},
  1 ≤ r →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) (c : Fin m → ℝ),
      {v | ∃ Y, DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y ∧ v = ∑ j, c j * Y (e j)}.Nonempty
```

### `DPTheory.Paper01.xorZ_bddAbove` (`theorem`, L5224)

```lean
theorem DPTheory.Paper01.xorZ_bddAbove :
∀ {d r m : ℕ},
  1 ≤ r →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) (c : Fin m → ℝ),
      BddAbove {v | ∃ Y, DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y ∧ v = ∑ j, c j * Y (e j)}
```

### `DPTheory.Paper01.le_xorZ` (`theorem`, L5238)

```lean
theorem DPTheory.Paper01.le_xorZ :
∀ {d r m : ℕ},
  1 ≤ r →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) (c : Fin m → ℝ)
      {Y : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
      DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y →
        ∑ j, c j * Y (e j) ≤ DPTheory.Paper01.xorZ e c
```

### `DPTheory.Paper01.xorZ_le` (`theorem`, L5243)

```lean
theorem DPTheory.Paper01.xorZ_le :
∀ {d r m : ℕ},
  1 ≤ r →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) (c : Fin m → ℝ) {B : ℝ},
      (∀ (Y : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
          DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y → ∑ j, c j * Y (e j) ≤ B) →
        DPTheory.Paper01.xorZ e c ≤ B
```

### `DPTheory.Paper01.xorZ_nonneg` (`theorem`, L5248)

```lean
theorem DPTheory.Paper01.xorZ_nonneg :
∀ {d r m : ℕ},
  1 ≤ r →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) (c : Fin m → ℝ),
      0 ≤ DPTheory.Paper01.xorZ e c
```

### `DPTheory.Paper01.abs_xorZ_sub_le` (`theorem`, L5252)

```lean
theorem DPTheory.Paper01.abs_xorZ_sub_le :
∀ {d r m : ℕ},
  1 ≤ r →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) (c c' : Fin m → ℝ),
      |DPTheory.Paper01.xorZ e c - DPTheory.Paper01.xorZ e c'| ≤ ∑ j, |c j - c' j|
```

### `DPTheory.Paper01.continuous_xorZ` (`theorem`, L5282)

```lean
theorem DPTheory.Paper01.continuous_xorZ :
∀ {d r m : ℕ},
  1 ≤ r →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)), Continuous (DPTheory.Paper01.xorZ e)
```

### `DPTheory.Paper01.integrable_xorZ_stdGaussian` (`theorem`, L5311)

```lean
theorem DPTheory.Paper01.integrable_xorZ_stdGaussian :
∀ {d r m : ℕ},
  1 ≤ r →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)),
      MeasureTheory.Integrable (DPTheory.Paper01.xorZ e)
        (DPTheory.Paper01.stdGaussianMeasure (Fin m))
```

### `DPTheory.Paper01.xorVal_le_xorAlg` (`theorem`, L5328)

```lean
theorem DPTheory.Paper01.xorVal_le_xorAlg :
∀ {d r m : ℕ},
  1 ≤ r →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)) (ξ : Fin m → Bool),
      DPTheory.Paper01.xorVal e ξ ≤ DPTheory.Paper01.xorAlg e ξ
```

### `DPTheory.Paper01.integral_abs_gaussianReal` (`theorem`, L5352)

```lean
theorem DPTheory.Paper01.integral_abs_gaussianReal :
∫ (x : ℝ), |x| ∂ProbabilityTheory.gaussianReal 0 1 = √(2 / Real.pi)
```

### `DPTheory.Paper01.measurePreserving_signFlip_stdGaussian` (`theorem`, L5438)

```lean
theorem DPTheory.Paper01.measurePreserving_signFlip_stdGaussian :
∀ {ι : Type u_1} [inst : Fintype ι] (ξ : ι → Bool),
  MeasureTheory.MeasurePreserving (fun g i => DPTheory.Paper01.rademacherSign (ξ i) * g i)
    (DPTheory.Paper01.stdGaussianMeasure ι) (DPTheory.Paper01.stdGaussianMeasure ι)
```

### `DPTheory.Paper01.rademacher_to_gaussian_comparison` (`theorem`, L5455)

```lean
theorem DPTheory.Paper01.rademacher_to_gaussian_comparison :
∀ {d r m : ℕ},
  1 ≤ r →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)),
      ∫ (ξ : Fin m → Bool),
          DPTheory.Paper01.xorZ e fun j =>
            DPTheory.Paper01.rademacherSign (ξ j) ∂DPTheory.Paper01.rademacherMeasure m ≤
        √(Real.pi / 2) *
          ∫ (g : Fin m → ℝ), DPTheory.Paper01.xorZ e g ∂DPTheory.Paper01.stdGaussianMeasure (Fin m)
```

### `DPTheory.Paper01.map_sum_fin_stdGaussian` (`theorem`, L5617)

```lean
theorem DPTheory.Paper01.map_sum_fin_stdGaussian :
∀ (n : ℕ),
  MeasureTheory.Measure.map (fun g => ∑ j, g j) (DPTheory.Paper01.stdGaussianMeasure (Fin n)) =
    ProbabilityTheory.gaussianReal 0 ↑n
```

### `DPTheory.Paper01.map_sum_stdGaussian` (`theorem`, L5663)

```lean
theorem DPTheory.Paper01.map_sum_stdGaussian :
∀ (α : Type u_1) [inst : Fintype α],
  MeasureTheory.Measure.map (fun g => ∑ j, g j) (DPTheory.Paper01.stdGaussianMeasure α) =
    ProbabilityTheory.gaussianReal 0 ↑(Fintype.card α)
```

### `DPTheory.Paper01.map_grouped_stdGaussian` (`theorem`, L5686)

```lean
theorem DPTheory.Paper01.map_grouped_stdGaussian :
∀ {ι : Type u_1} [Fintype ι] [inst : DecidableEq ι] {m : ℕ} (e : Fin m → ι) (S : Finset ι),
  MeasureTheory.Measure.map (fun g u => ∑ j, if e ↑j = ↑u then g j else 0)
      (DPTheory.Paper01.stdGaussianMeasure { j // e j ∈ S }) =
    MeasureTheory.Measure.pi fun u => ProbabilityTheory.gaussianReal 0 ↑{j | e j = ↑u}.card
```

### `DPTheory.Paper01.isProbDist_scopeWeight` (`theorem`, L5887)

```lean
theorem DPTheory.Paper01.isProbDist_scopeWeight :
∀ {d r m : ℕ},
  1 ≤ m →
    ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)),
      DPTheory.Paper01.IsProbDist (DPTheory.Paper01.scopeWeight e)
```

### `DPTheory.Paper01.gaussian_grouping_eq_sosWidth` (`theorem`, L5905)

```lean
theorem DPTheory.Paper01.gaussian_grouping_eq_sosWidth :
∀ {d r m : ℕ},
  1 ≤ r →
    1 ≤ m →
      ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)),
        ∫ (g : Fin m → ℝ), DPTheory.Paper01.xorZ e g ∂DPTheory.Paper01.stdGaussianMeasure (Fin m) =
          √↑m *
            ∫ (g' : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
              DPTheory.Paper01.sosWidth (DPTheory.Paper01.scopeWeight e)
                g' ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.ScopeSet d (2 * r + 1))
```

### `DPTheory.Paper01.rademacher_xorZ_expectation_bound` (`theorem`, L6132)

```lean
theorem DPTheory.Paper01.rademacher_xorZ_expectation_bound :
∀ {d r m : ℕ},
  2 ≤ d →
    1 ≤ r →
      1 ≤ m →
        ∀ (e : Fin m → DPTheory.Paper01.ScopeSet d (2 * r + 1)),
          DPTheory.Paper01.GrothendieckBound →
            DPTheory.Paper01.TroppMGS →
              ∫ (ξ : Fin m → Bool),
                  DPTheory.Paper01.xorZ e fun j =>
                    DPTheory.Paper01.rademacherSign (ξ j) ∂DPTheory.Paper01.rademacherMeasure m ≤
                14 * √(Real.pi / 2) * ↑d ^ (1 / 4) *
                    √(↑(DPTheory.Paper01.hCard d r) *
                        Real.log (2 * ↑(DPTheory.Paper01.hCard d r))) *
                  √↑m
```

### `DPTheory.Paper01.cosh_le_exp_half_sq` (`theorem`, L6160)

```lean
theorem DPTheory.Paper01.cosh_le_exp_half_sq :
∀ (x : ℝ), (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2)
```

### `DPTheory.Paper01.mcdiarmid_mgf_rademacher` (`theorem`, L6234)

```lean
theorem DPTheory.Paper01.mcdiarmid_mgf_rademacher :
∀ (m : ℕ) (f : (Fin m → Bool) → ℝ) {c : ℝ},
  0 ≤ c →
    (∀ (ξ : Fin m → Bool) (j : Fin m), |f ξ - f (Function.update ξ j !ξ j)| ≤ c) →
      ∀ (t : ℝ),
        1 / 2 ^ m * ∑ ξ, Real.exp (t * (f ξ - 1 / 2 ^ m * ∑ ξ', f ξ')) ≤
          Real.exp (t ^ 2 * ↑m * c ^ 2 / 8)
```

### `DPTheory.Paper01.mcdiarmid_rademacher` (`theorem`, L6374)

```lean
theorem DPTheory.Paper01.mcdiarmid_rademacher :
∀ {m : ℕ},
  1 ≤ m →
    ∀ (f : (Fin m → Bool) → ℝ) {c : ℝ},
      0 < c →
        (∀ (ξ : Fin m → Bool) (j : Fin m), |f ξ - f (Function.update ξ j !ξ j)| ≤ c) →
          ∀ {s : ℝ},
            0 ≤ s →
              (DPTheory.Paper01.rademacherMeasure m).real
                  {ξ |
                    f ξ - ∫ (ξ' : Fin m → Bool), f ξ' ∂DPTheory.Paper01.rademacherMeasure m ≥ s} ≤
                Real.exp (-2 * s ^ 2 / (↑m * c ^ 2))
```

### `DPTheory.Paper01.corollary1_semirandom_odd_k_xor` (`theorem`, L6421)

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

### `DPTheory.Paper01.corollary1_k3_bound` (`theorem`, L6548)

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

### `DPTheory.Paper01.zcdp_to_approxDP` (`theorem`, L6624)

```lean
theorem DPTheory.Paper01.zcdp_to_approxDP :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] {M : α → MeasureTheory.Measure β}
  {Adj : α → α → Prop} {ρ δ' : ℝ} [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)],
  0 < ρ →
    0 < δ' →
      δ' < 1 → DPTheory.ZCDP M Adj ρ → DPTheory.ApproxDP M Adj (ρ + 2 * √(ρ * Real.log (1 / δ'))) δ'
```

### `DPTheory.Paper01.pureDP_to_zcdp_pmf` (`theorem`, L6764)

```lean
theorem DPTheory.Paper01.pureDP_to_zcdp_pmf :
∀ {α : Type u_1} {Ω : Type u_2} [Fintype Ω] [inst : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  {P : α → PMF Ω} {Adj : α → α → Prop} {ε₀ : ℝ},
  (∀ (x y : α), Adj x y → Adj y x) →
    0 ≤ ε₀ →
      DPTheory.PureDP (fun x => (P x).toMeasure) Adj ε₀ →
        DPTheory.ZCDP (fun x => (P x).toMeasure) Adj (ε₀ ^ 2 / 2)
```

### `DPTheory.Paper01.lintegral_pi_fin_prod` (`theorem`, L7005)

```lean
theorem DPTheory.Paper01.lintegral_pi_fin_prod :
∀ (n : ℕ) (μ : Fin n → MeasureTheory.Measure ℝ)
  [∀ (i : Fin n), MeasureTheory.IsProbabilityMeasure (μ i)] (f : Fin n → ℝ → ENNReal),
  (∀ (i : Fin n), Measurable (f i)) →
    ∫⁻ (x : Fin n → ℝ), ∏ i, f i (x i) ∂MeasureTheory.Measure.pi μ = ∏ i, ∫⁻ (y : ℝ), f i y ∂μ i
```

### `DPTheory.Paper01.lintegral_pi_fintype_prod` (`theorem`, L7035)

```lean
theorem DPTheory.Paper01.lintegral_pi_fintype_prod :
∀ {ι : Type u_1} [inst : Fintype ι] (μ : ι → MeasureTheory.Measure ℝ)
  [∀ (i : ι), MeasureTheory.IsProbabilityMeasure (μ i)] (f : ι → ℝ → ENNReal),
  (∀ (i : ι), Measurable (f i)) →
    ∫⁻ (x : ι → ℝ), ∏ i, f i (x i) ∂MeasureTheory.Measure.pi μ = ∏ i, ∫⁻ (y : ℝ), f i y ∂μ i
```

### `DPTheory.Paper01.renyiDiv_pi_gaussianReal` (`theorem`, L7061)

```lean
theorem DPTheory.Paper01.renyiDiv_pi_gaussianReal :
∀ {ι : Type u_1} [inst : Fintype ι] {r : ℝ},
  1 < r →
    ∀ (μ₁ μ₂ : ι → ℝ) (v : ι → NNReal),
      (∀ (i : ι), v i ≠ 0) →
        DPTheory.renyiDiv r
            (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (μ₁ i) (v i))
            (MeasureTheory.Measure.pi fun i => ProbabilityTheory.gaussianReal (μ₂ i) (v i)) =
          ENNReal.ofReal (∑ i, r * (μ₁ i - μ₂ i) ^ 2 / (2 * ↑(v i)))
```

### `DPTheory.Paper01.approxDP_of_tvProb` (`theorem`, L7212)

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

### `DPTheory.Paper01.renyiDiv_le_iff_moment_le` (`theorem`, L7250)

```lean
theorem DPTheory.Paper01.renyiDiv_le_iff_moment_le :
∀ {β : Type u_1} [inst : MeasurableSpace β] {μ ν : MeasureTheory.Measure β}
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν] {r ε : ℝ},
  1 < r →
    0 ≤ ε →
      (DPTheory.renyiDiv r μ ν ≤ ENNReal.ofReal ε ↔
        μ.AbsolutelyContinuous ν ∧
          ∫⁻ (x : β), μ.rnDeriv ν x ^ r ∂ν ≤ ENNReal.ofReal (Real.exp ((r - 1) * ε)))
```

### `DPTheory.Paper01.renyiDiv_map_measurableEquiv` (`theorem`, L7315)

```lean
theorem DPTheory.Paper01.renyiDiv_map_measurableEquiv :
∀ {β : Type u_1} {γ : Type u_2} [inst : MeasurableSpace β] [inst_1 : MeasurableSpace γ] (e : β ≃ᵐ γ)
  (r : ℝ) (μ ν : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure μ]
  [MeasureTheory.IsProbabilityMeasure ν],
  DPTheory.renyiDiv r (MeasureTheory.Measure.map (⇑e) μ) (MeasureTheory.Measure.map (⇑e) ν) =
    DPTheory.renyiDiv r μ ν
```

### `DPTheory.Paper01.zcdp_postprocess_measurableEquiv` (`theorem`, L7360)

```lean
theorem DPTheory.Paper01.zcdp_postprocess_measurableEquiv :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] {M : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ρ : ℝ} (e : β ≃ᵐ γ),
  DPTheory.ZCDP M Adj ρ → DPTheory.ZCDP (fun x => MeasureTheory.Measure.map (⇑e) (M x)) Adj ρ
```

### `DPTheory.Paper01.rdp_adaptive_compProd` (`theorem`, L7370)

```lean
theorem DPTheory.Paper01.rdp_adaptive_compProd :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] [MeasurableSpace.CountableOrCountablyGenerated β γ]
  {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M₁ x)] {κ₂ : α → ProbabilityTheory.Kernel β γ}
  [∀ (x : α), ProbabilityTheory.IsMarkovKernel (κ₂ x)] {r ε₁ ε₂ : ℝ},
  0 ≤ ε₁ →
    0 ≤ ε₂ →
      DPTheory.RDP M₁ Adj r ε₁ →
        (∀ (b : β), DPTheory.RDP (fun x => (κ₂ x) b) Adj r ε₂) →
          DPTheory.RDP (fun x => (M₁ x).compProd (κ₂ x)) Adj r (ε₁ + ε₂)
```

### `DPTheory.Paper01.zcdp_adaptive_compProd` (`theorem`, L7445)

```lean
theorem DPTheory.Paper01.zcdp_adaptive_compProd :
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} [inst : MeasurableSpace β]
  [inst_1 : MeasurableSpace γ] [MeasurableSpace.CountableOrCountablyGenerated β γ]
  {Adj : α → α → Prop} {M₁ : α → MeasureTheory.Measure β}
  [∀ (x : α), MeasureTheory.IsProbabilityMeasure (M₁ x)] {κ₂ : α → ProbabilityTheory.Kernel β γ}
  [∀ (x : α), ProbabilityTheory.IsMarkovKernel (κ₂ x)] {ρ₁ ρ₂ : ℝ},
  0 ≤ ρ₁ →
    0 ≤ ρ₂ →
      DPTheory.ZCDP M₁ Adj ρ₁ →
        (∀ (b : β), DPTheory.ZCDP (fun x => (κ₂ x) b) Adj ρ₂) →
          DPTheory.ZCDP (fun x => (M₁ x).compProd (κ₂ x)) Adj (ρ₁ + ρ₂)
```

### `DPTheory.Paper01.zcdp_pi_comp` (`theorem`, L7480)

```lean
theorem DPTheory.Paper01.zcdp_pi_comp :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] [MeasurableSpace.CountablyGenerated β]
  {Adj : α → α → Prop} {S : ℕ} {M : Fin S → α → MeasureTheory.Measure β}
  [∀ (j : Fin S) (x : α), MeasureTheory.IsProbabilityMeasure (M j x)] {ρ : Fin S → ℝ},
  (∀ (j : Fin S), 0 ≤ ρ j) →
    (∀ (j : Fin S), DPTheory.ZCDP (M j) Adj (ρ j)) →
      DPTheory.ZCDP (fun x => MeasureTheory.Measure.pi fun j => M j x) Adj (∑ j, ρ j)
```

### `DPTheory.Paper01.zcdp_adaptive_pi` (`theorem`, L7540)

```lean
theorem DPTheory.Paper01.zcdp_adaptive_pi :
∀ {α : Type u_1} {β : Type u_2} [inst : MeasurableSpace β] [MeasurableSpace.CountablyGenerated β]
  {Adj : α → α → Prop} {κ : (j : ℕ) → α → ProbabilityTheory.Kernel (Fin j → β) β}
  [∀ (j : ℕ) (x : α), ProbabilityTheory.IsMarkovKernel (κ j x)] {ρ : ℕ → ℝ},
  (∀ (j : ℕ), 0 ≤ ρ j) →
    (∀ (j : ℕ) (h : Fin j → β), DPTheory.ZCDP (fun x => (κ j x) h) Adj (ρ j)) →
      ∀ (T : ℕ), DPTheory.ZCDP (DPTheory.adaptivePi κ T) Adj (∑ j, ρ ↑j)
```

### `DPTheory.Paper01.inKSoS_empiricalParity` (`theorem`, L7574)

```lean
theorem DPTheory.Paper01.inKSoS_empiricalParity :
∀ {n d k ℓ : ℕ},
  1 ≤ n →
    ∀ (D : Fin n → Fin d → Bool), DPTheory.Paper01.InKSoS d k ℓ (DPTheory.Paper01.empiricalParity D)
```

### `DPTheory.Paper01.empiricalParity_hamming_sens` (`theorem`, L7593)

```lean
theorem DPTheory.Paper01.empiricalParity_hamming_sens :
∀ {n d k : ℕ},
  1 ≤ n →
    ∀ {D D' : Fin n → Fin d → Bool},
      DPTheory.HammingAdj D D' →
        ∀ (U : DPTheory.Paper01.ScopeSet d k),
          |DPTheory.Paper01.empiricalParity D U - DPTheory.Paper01.empiricalParity D' U| ≤ 2 / ↑n
```

### `DPTheory.Paper01.marginalQuery_eq_fourier` (`theorem`, L7656)

```lean
theorem DPTheory.Paper01.marginalQuery_eq_fourier :
∀ {n d k : ℕ},
  1 ≤ n →
    ∀ (D : Fin n → Fin d → Bool) (S : Finset (Fin d)) (hS : S.card ≤ k) (b : Fin d → Bool),
      DPTheory.Paper01.marginalQuery D S b =
        DPTheory.Paper01.fourierMarginal (DPTheory.Paper01.empiricalParity D) S hS b
```

### `DPTheory.Paper01.marginalQuery_error_of_parity_error` (`theorem`, L7711)

```lean
theorem DPTheory.Paper01.marginalQuery_error_of_parity_error :
∀ {n d k : ℕ},
  1 ≤ n →
    ∀ (D : Fin n → Fin d → Bool) (Tbar : DPTheory.Paper01.ScopeSet d k → ℝ) {α : ℝ},
      0 < α →
        (∀ (U : DPTheory.Paper01.ScopeSet d k),
            |Tbar U - DPTheory.Paper01.empiricalParity D U| ≤ α) →
          ∀ (S : Finset (Fin d)),
            S.Nonempty →
              ∀ (hS : S.card ≤ k) (b : Fin d → Bool),
                |DPTheory.Paper01.fourierMarginal Tbar S hS b -
                        DPTheory.Paper01.marginalQuery D S b| ≤
                    (1 - 1 / 2 ^ S.card) * α ∧
                  |DPTheory.Paper01.fourierMarginal Tbar S hS b -
                        DPTheory.Paper01.marginalQuery D S b| <
                    α
```

### `DPTheory.Paper01.rampLoss_bounds` (`theorem`, L7780)

```lean
theorem DPTheory.Paper01.rampLoss_bounds :
∀ {α : ℝ},
  0 < α →
    ∀ (T_hat μ : ℝ),
      0 ≤ DPTheory.Paper01.rampLoss α T_hat μ ∧
        DPTheory.Paper01.rampLoss α T_hat μ ≤ 1 ∧
          (α < |T_hat - μ| → DPTheory.Paper01.rampLoss α T_hat μ = 1) ∧
            DPTheory.Paper01.rampLoss α T_hat μ ≤ 4 / α ^ 2 * (T_hat - μ) ^ 2
```

### `DPTheory.Paper01.rampLoss_lipschitz` (`theorem`, L7806)

```lean
theorem DPTheory.Paper01.rampLoss_lipschitz :
∀ {α : ℝ},
  0 < α →
    ∀ (T_hat μ₁ μ₂ : ℝ),
      |DPTheory.Paper01.rampLoss α T_hat μ₁ - DPTheory.Paper01.rampLoss α T_hat μ₂| ≤
        4 / α * |μ₁ - μ₂|
```

### `DPTheory.Paper01.queryDraw_pureDP_and_zcdp` (`theorem`, L7833)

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

### `DPTheory.Paper01.weighted_gaussian_zcdp` (`theorem`, L7887)

```lean
theorem DPTheory.Paper01.weighted_gaussian_zcdp :
∀ {n d k : ℕ},
  1 ≤ n →
    ∀ {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (supp : Finset (DPTheory.Paper01.ScopeSet d k))
      (W_hat : DPTheory.Paper01.ScopeSet d k → ℝ) (hW_pos : ∀ U ∈ supp, 0 < W_hat U),
      ∑ U ∈ supp, W_hat U ≤ 1 →
        have v := fun U => Nonneg.mk (σ₀ ^ 2 / W_hat ↑U) ⋯;
        DPTheory.ZCDP
          (fun D =>
            MeasureTheory.Measure.pi fun U =>
              ProbabilityTheory.gaussianReal (DPTheory.Paper01.empiricalParity D ↑U) (v U))
          DPTheory.HammingAdj (2 / (σ₀ ^ 2 * ↑n ^ 2))
```

### `DPTheory.Paper01.theorem2_zcdp_budget_and_approxDP_conversion` (`theorem`, L7943)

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

### `DPTheory.Paper01.weighted_sos_projection_optimality` (`theorem`, L8050)

```lean
theorem DPTheory.Paper01.weighted_sos_projection_optimality :
∀ {n d r : ℕ},
  1 ≤ n →
    1 ≤ r →
      ∀ (D : Fin n → Fin d → Bool) (W_hat : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
        (∀ (U : DPTheory.Paper01.ScopeSet d (2 * r + 1)), 0 ≤ W_hat U) →
          ∀ {σ₀ α : ℝ},
            0 ≤ σ₀ →
              ∀ (g T_hat : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
                DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) T_hat →
                  (∑ U,
                        if W_hat U > 0 then
                          W_hat U *
                            (T_hat U - DPTheory.Paper01.empiricalParity D U -
                                σ₀ / √(W_hat U) * g U) ^
                              2
                        else 0) ≤
                      (∑ U, if W_hat U > 0 then W_hat U * (-(σ₀ / √(W_hat U) * g U)) ^ 2 else 0) +
                        α ^ 2 / 100 →
                    ∑ U, W_hat U * (T_hat U - DPTheory.Paper01.empiricalParity D U) ^ 2 ≤
                      2 * σ₀ *
                          (DPTheory.Paper01.sosWidth W_hat g +
                            DPTheory.Paper01.sosWidth W_hat (-g)) +
                        α ^ 2 / 100
```

### `DPTheory.Paper01.exp_le_linear_unit` (`theorem`, L8134)

```lean
theorem DPTheory.Paper01.exp_le_linear_unit :
∀ (η : ℝ) {z : ℝ}, 0 ≤ z → z ≤ 1 → Real.exp (η * z) ≤ 1 + (Real.exp η - 1) * z
```

### `DPTheory.Paper01.boosting_step_constant` (`theorem`, L8144)

```lean
theorem DPTheory.Paper01.boosting_step_constant :
1 + (Real.exp (1 / 2) - 1) / 4 ≤ Real.exp 0.1503
```

### `DPTheory.Paper01.empirical_ramp_loss_le_eighth` (`theorem`, L8161)

```lean
theorem DPTheory.Paper01.empirical_ramp_loss_le_eighth :
∀ {n d k : ℕ},
  1 ≤ n →
    ∀ (D : Fin n → Fin d → Bool) (W_hat : DPTheory.Paper01.ScopeSet d k → ℝ),
      (∀ (U : DPTheory.Paper01.ScopeSet d k), 0 ≤ W_hat U) →
        ∀ (T_hat : DPTheory.Paper01.ScopeSet d k → ℝ) {ε δ' β' α W_k : ℝ} {T : ℕ},
          1 ≤ T →
            0 < ε →
              0 < Real.log (1 / δ') →
                0 < α →
                  0 ≤ W_k →
                    0 ≤ Real.log (4 * ↑T / β') →
                      1600 * √(↑T * Real.log (1 / δ')) * (W_k + √(2 * Real.log (4 * ↑T / β'))) /
                            (ε * α ^ 2) ≤
                          ↑n →
                        ∑ U, W_hat U * (T_hat U - DPTheory.Paper01.empiricalParity D U) ^ 2 ≤
                            4 * (8 * √(↑T * Real.log (1 / δ')) / (ε * ↑n)) *
                                (W_k + √(2 * Real.log (4 * ↑T / β'))) +
                              α ^ 2 / 100 →
                          ∑ U,
                              W_hat U *
                                DPTheory.Paper01.rampLoss α (T_hat U)
                                  (DPTheory.Paper01.empiricalParity D U) ≤
                            1 / 8
```

### `DPTheory.Paper01.IsMedian.abs_sub_le` (`theorem`, L8212)

```lean
theorem DPTheory.Paper01.IsMedian.abs_sub_le :
∀ {T : ℕ} {x : Fin T → ℝ} {v μ α : ℝ},
  DPTheory.Paper01.IsMedian x v → ↑{t | α < |x t - μ|}.card < ↑T / 2 → |v - μ| ≤ α
```

### `DPTheory.Paper01.continuous_finset_inf'` (`theorem`, L8235)

```lean
theorem DPTheory.Paper01.continuous_finset_inf' :
∀ {α : Type u_1} {X : Type u_2} [inst : TopologicalSpace X] (S : Finset α) (hS : S.Nonempty)
  (f : α → X → ℝ), (∀ k ∈ S, Continuous (f k)) → Continuous fun x => S.inf' hS fun k => f k x
```

### `DPTheory.Paper01.continuous_orderStat` (`theorem`, L8264)

```lean
theorem DPTheory.Paper01.continuous_orderStat :
∀ {T : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkT : k ≤ T), Continuous (DPTheory.Paper01.orderStat k hk1 hkT)
```

### `DPTheory.Paper01.orderStat_mono` (`theorem`, L8270)

```lean
theorem DPTheory.Paper01.orderStat_mono :
∀ {T k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (h12 : k₁ ≤ k₂) (hk2 : k₂ ≤ T) (x : Fin T → ℝ),
  DPTheory.Paper01.orderStat k₁ hk1 ⋯ x ≤ DPTheory.Paper01.orderStat k₂ ⋯ hk2 x
```

### `DPTheory.Paper01.orderStat_le_count` (`theorem`, L8284)

```lean
theorem DPTheory.Paper01.orderStat_le_count :
∀ {T : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkT : k ≤ T) (x : Fin T → ℝ),
  k ≤ {t | x t ≤ DPTheory.Paper01.orderStat k hk1 hkT x}.card
```

### `DPTheory.Paper01.orderStat_ge_count` (`theorem`, L8299)

```lean
theorem DPTheory.Paper01.orderStat_ge_count :
∀ {T : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkT : k ≤ T) (x : Fin T → ℝ),
  T - k + 1 ≤ {t | DPTheory.Paper01.orderStat k hk1 hkT x ≤ x t}.card
```

### `DPTheory.Paper01.continuous_coordMedian` (`theorem`, L8338)

```lean
theorem DPTheory.Paper01.continuous_coordMedian :
∀ {T : ℕ} (hT : 1 ≤ T), Continuous (DPTheory.Paper01.coordMedian hT)
```

### `DPTheory.Paper01.coordMedian_isMedian` (`theorem`, L8342)

```lean
theorem DPTheory.Paper01.coordMedian_isMedian :
∀ {T : ℕ} (hT : 1 ≤ T) (x : Fin T → ℝ),
  DPTheory.Paper01.IsMedian x (DPTheory.Paper01.coordMedian hT x)
```

### `DPTheory.Paper01.theorem2_boosting_median_accuracy` (`theorem`, L8369)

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

### `DPTheory.Paper01.card_scopeSet_ge_two` (`theorem`, L8557)

```lean
theorem DPTheory.Paper01.card_scopeSet_ge_two :
∀ {d k : ℕ}, 2 ≤ d → 1 ≤ k → 2 ≤ Fintype.card (DPTheory.Paper01.ScopeSet d k)
```

### `DPTheory.Paper01.card_scopeSet_le_pow` (`theorem`, L8574)

```lean
theorem DPTheory.Paper01.card_scopeSet_le_pow :
∀ {d k : ℕ}, 1 ≤ k → Fintype.card (DPTheory.Paper01.ScopeSet d k) ≤ d ^ k
```

### `DPTheory.Paper01.projObj_nonneg` (`theorem`, L8613)

```lean
theorem DPTheory.Paper01.projObj_nonneg :
∀ {d r : ℕ} {W_hat : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  (∀ (U : DPTheory.Paper01.ScopeSet d (2 * r + 1)), 0 ≤ W_hat U) →
    ∀ (T_tilde Y : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
      0 ≤ DPTheory.Paper01.projObj W_hat T_tilde Y
```

### `DPTheory.Paper01.continuous_projObj_left` (`theorem`, L8621)

```lean
theorem DPTheory.Paper01.continuous_projObj_left :
∀ {d r : ℕ} (W_hat Y : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
  Continuous fun T_tilde => DPTheory.Paper01.projObj W_hat T_tilde Y
```

### `DPTheory.Paper01.continuous_projObj_right` (`theorem`, L8630)

```lean
theorem DPTheory.Paper01.continuous_projObj_right :
∀ {d r : ℕ} (W_hat T_tilde : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
  Continuous fun Y => DPTheory.Paper01.projObj W_hat T_tilde Y
```

### `DPTheory.Paper01.inKSoSDenseSeq_dense` (`theorem`, L8647)

```lean
theorem DPTheory.Paper01.inKSoSDenseSeq_dense :
∀ (d r : ℕ), DenseRange (DPTheory.Paper01.inKSoSDenseSeq d r)
```

### `DPTheory.Paper01.exists_sosProj_idx` (`theorem`, L8654)

```lean
theorem DPTheory.Paper01.exists_sosProj_idx :
∀ {d r S : ℕ} (α : ℝ),
  0 < α →
    ∀ (u : Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1))
      (T_tilde : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
      ∃ j,
        DPTheory.Paper01.projObj (DPTheory.Paper01.scopeWeight u) T_tilde
            ↑(DPTheory.Paper01.inKSoSDenseSeq d r j) <
          (⨅ k,
              DPTheory.Paper01.projObj (DPTheory.Paper01.scopeWeight u) T_tilde
                ↑(DPTheory.Paper01.inKSoSDenseSeq d r k)) +
            α ^ 2 / 100
```

### `DPTheory.Paper01.sosProj_mem` (`theorem`, L8676)

```lean
theorem DPTheory.Paper01.sosProj_mem :
∀ {d r S : ℕ} (α : ℝ) (hα : 0 < α) (u : Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1))
  (T_tilde : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
  DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) (DPTheory.Paper01.sosProj α hα u T_tilde)
```

### `DPTheory.Paper01.sosProj_approx_opt` (`theorem`, L8681)

```lean
theorem DPTheory.Paper01.sosProj_approx_opt :
∀ {d r S : ℕ} (α : ℝ) (hα : 0 < α) (u : Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1))
  (T_tilde : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ)
  {Y : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
  DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y →
    DPTheory.Paper01.projObj (DPTheory.Paper01.scopeWeight u) T_tilde
        (DPTheory.Paper01.sosProj α hα u T_tilde) ≤
      DPTheory.Paper01.projObj (DPTheory.Paper01.scopeWeight u) T_tilde Y + α ^ 2 / 100
```

### `DPTheory.Paper01.measurable_sosProj_snd` (`theorem`, L8709)

```lean
theorem DPTheory.Paper01.measurable_sosProj_snd :
∀ {d r S : ℕ} (α : ℝ) (hα : 0 < α) (u : Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)),
  Measurable (DPTheory.Paper01.sosProj α hα u)
```

### `DPTheory.Paper01.measurable_sosProj` (`theorem`, L8735)

```lean
theorem DPTheory.Paper01.measurable_sosProj :
∀ {d r S : ℕ} (α : ℝ) (hα : 0 < α), Measurable fun p => DPTheory.Paper01.sosProj α hα p.1 p.2
```

### `DPTheory.Paper01.boostW_gt_38` (`theorem`, L8772)

```lean
theorem DPTheory.Paper01.boostW_gt_38 :
∀ {d r : ℕ}, 2 ≤ d → 1 ≤ r → 38 < DPTheory.Paper01.boostW d r
```

### `DPTheory.Paper01.boostT_ge_one` (`theorem`, L8812)

```lean
theorem DPTheory.Paper01.boostT_ge_one :
∀ {d r : ℕ}, 2 ≤ d → 1 ≤ r → 1 ≤ DPTheory.Paper01.boostT d r
```

### `DPTheory.Paper01.boostT_le_bound` (`theorem`, L8821)

```lean
theorem DPTheory.Paper01.boostT_le_bound :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      11 * Real.log ↑(Fintype.card (DPTheory.Paper01.ScopeSet d (2 * r + 1))) ≤
          ↑(DPTheory.Paper01.boostT d r) ∧
        ↑(DPTheory.Paper01.boostT d r) ≤ 12 * ↑(2 * r + 1) * Real.log (2 * ↑d)
```

### `DPTheory.Paper01.boostS_bounds` (`theorem`, L8855)

```lean
theorem DPTheory.Paper01.boostS_bounds :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {α β : ℝ},
        0 < α →
          α ≤ 1 →
            0 < β →
              β < 1 / 2 →
                1 ≤ DPTheory.Paper01.boostS d r α β ∧
                  5 * 10 ^ 5 *
                        (DPTheory.Paper01.boostW d r ^ 2 / α ^ 2 +
                          Real.log (4 * ↑(DPTheory.Paper01.boostT d r) / (β / 2))) ≤
                      ↑(DPTheory.Paper01.boostS d r α β) ∧
                    ↑(DPTheory.Paper01.boostS d r α β) ≤
                      6 * 10 ^ 5 *
                        (DPTheory.Paper01.boostW d r ^ 2 / α ^ 2 +
                          Real.log (4 * ↑(DPTheory.Paper01.boostT d r) / (β / 2)))
```

### `DPTheory.Paper01.instIsProbabilityMeasureWeightedGauss` (`theorem`, L8922)

```lean
theorem DPTheory.Paper01.instIsProbabilityMeasureWeightedGauss :
∀ {n d r S : ℕ} (σ₀ : ℝ) (D : Fin n → Fin d → Bool)
  (u : Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper01.weightedGaussMeasure σ₀ D u)
```

### `DPTheory.Paper01.instIsMarkovKernelWeightedGauss` (`theorem`, L8939)

```lean
theorem DPTheory.Paper01.instIsMarkovKernelWeightedGauss :
∀ {n d r S : ℕ} (σ₀ : ℝ) (D : Fin n → Fin d → Bool),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper01.weightedGaussKernel σ₀ D)
```

### `DPTheory.Paper01.weightedGaussMeasure_zcdp` (`theorem`, L8944)

```lean
theorem DPTheory.Paper01.weightedGaussMeasure_zcdp :
∀ {n d r S : ℕ},
  1 ≤ n →
    1 ≤ S →
      ∀ {σ₀ : ℝ},
        0 < σ₀ →
          ∀ (u : Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)),
            DPTheory.ZCDP (fun D => DPTheory.Paper01.weightedGaussMeasure σ₀ D u)
              DPTheory.HammingAdj (2 / (σ₀ ^ 2 * ↑n ^ 2))
```

### `DPTheory.Paper01.instIsMarkovKernelBoostRound` (`theorem`, L9081)

```lean
theorem DPTheory.Paper01.instIsMarkovKernelBoostRound :
∀ {n d r S : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (T : ℕ) (α : ℝ) (hα : 0 < α) (σ₀ : ℝ) (t : ℕ)
  (D : Fin n → Fin d → Bool),
  ProbabilityTheory.IsMarkovKernel (DPTheory.Paper01.boostRoundKernel hd hr T α hα σ₀ t D)
```

### `DPTheory.Paper01.instIsProbabilityMeasureBoostingTranscript` (`theorem`, L9102)

```lean
theorem DPTheory.Paper01.instIsProbabilityMeasureBoostingTranscript :
∀ (d r n : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (ε δ α β : ℝ) (hα0 : 0 < α) (D : Fin n → Fin d → Bool),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper01.boostingTranscript d r n hd hr ε δ α β hα0 D)
```

### `DPTheory.Paper01.boostingTranscript_zcdp` (`theorem`, L9108)

```lean
theorem DPTheory.Paper01.boostingTranscript_zcdp :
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
                    have T := DPTheory.Paper01.boostT d r;
                    have S := DPTheory.Paper01.boostS d r α β;
                    have σ₀ := DPTheory.Paper01.boostSigma0 d r n ε δ;
                    DPTheory.ZCDP (DPTheory.Paper01.boostingTranscript d r n hd hr ε δ α β hα0)
                      DPTheory.HammingAdj
                      (↑S * ↑T * (32 * ↑T ^ 2 / (α ^ 2 * ↑n ^ 2)) + ↑T * (2 / (σ₀ ^ 2 * ↑n ^ 2)))
```

### `DPTheory.Paper01.measurable_boostingPostprocess` (`theorem`, L9209)

```lean
theorem DPTheory.Paper01.measurable_boostingPostprocess :
∀ {d r S : ℕ} (T : ℕ) (hT : 1 ≤ T) (α : ℝ) (hα : 0 < α),
  Measurable (DPTheory.Paper01.boostingPostprocess T hT α hα)
```

### `DPTheory.Paper01.instIsProbabilityMeasureBoostingMech` (`theorem`, L9234)

```lean
theorem DPTheory.Paper01.instIsProbabilityMeasureBoostingMech :
∀ (d r n : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (ε δ α β : ℝ) (hα0 : 0 < α) (D : Fin n → Fin d → Bool),
  MeasureTheory.IsProbabilityMeasure (DPTheory.Paper01.boostingMech d r n hd hr ε δ α β hα0 D)
```

### `DPTheory.Paper01.boostingMech_approxDP` (`theorem`, L9244)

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

### `DPTheory.Paper01.sosWidth_lipschitz_l2` (`theorem`, L9293)

```lean
theorem DPTheory.Paper01.sosWidth_lipschitz_l2 :
∀ {d r : ℕ},
  1 ≤ r →
    ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
      DPTheory.Paper01.IsProbDist W →
        ∀ (g g' : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
          |DPTheory.Paper01.sosWidth W g - DPTheory.Paper01.sosWidth W g'| ≤
            1 * √(∑ U, (g U - g' U) ^ 2)
```

### `DPTheory.Paper01.sosWidth_neg_expectation_eq` (`theorem`, L9364)

```lean
theorem DPTheory.Paper01.sosWidth_neg_expectation_eq :
∀ {d r : ℕ} (W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
  ∫ (g : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
      DPTheory.Paper01.sosWidth W
        (-g) ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.ScopeSet d (2 * r + 1)) =
    ∫ (g : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
      DPTheory.Paper01.sosWidth W
        g ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.ScopeSet d (2 * r + 1))
```

### `DPTheory.Paper01.measurable_weightedGaussMap` (`theorem`, L9395)

```lean
theorem DPTheory.Paper01.measurable_weightedGaussMap :
∀ {n d r S : ℕ} (σ₀ : ℝ) (D : Fin n → Fin d → Bool)
  (u : Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)),
  Measurable (DPTheory.Paper01.weightedGaussMap σ₀ D u)
```

### `DPTheory.Paper01.map_weightedGaussMap_stdGaussian` (`theorem`, L9405)

```lean
theorem DPTheory.Paper01.map_weightedGaussMap_stdGaussian :
∀ {n d r S : ℕ} {σ₀ : ℝ},
  0 < σ₀ →
    ∀ (D : Fin n → Fin d → Bool) (u : Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)),
      MeasureTheory.Measure.map (DPTheory.Paper01.weightedGaussMap σ₀ D u)
          (DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.ScopeSet d (2 * r + 1))) =
        DPTheory.Paper01.weightedGaussMeasure σ₀ D u
```

### `DPTheory.Paper01.step1_empirical_ramp_loss_tail` (`theorem`, L9437)

```lean
theorem DPTheory.Paper01.step1_empirical_ramp_loss_tail :
∀ {n d r S T : ℕ},
  2 ≤ d →
    1 ≤ r →
      1 ≤ n →
        1 ≤ S →
          1 ≤ T →
            ∀ (D : Fin n → Fin d → Bool) (u : Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1))
              {ε δ α β : ℝ},
              0 < ε →
                0 < δ →
                  δ < 1 / 2 →
                    ∀ (hα : 0 < α),
                      0 < β →
                        β < 1 / 2 →
                          1600 * √(↑T * Real.log (1 / (δ / 2))) *
                                  (DPTheory.Paper01.boostW d r +
                                    √(2 * Real.log (4 * ↑T / (β / 2)))) /
                                (ε * α ^ 2) ≤
                              ↑n →
                            DPTheory.Paper01.GrothendieckBound →
                              DPTheory.Paper01.TroppMGS →
                                DPTheory.Paper01.BorellTIS →
                                  have σ₀ := 8 * √(↑T * Real.log (1 / (δ / 2))) / (ε * ↑n);
                                  (DPTheory.Paper01.weightedGaussMeasure σ₀ D u)
                                      {T_tilde |
                                        1 / 8 <
                                          ∑ U,
                                            DPTheory.Paper01.scopeWeight u U *
                                              DPTheory.Paper01.rampLoss α
                                                (DPTheory.Paper01.sosProj α hα u T_tilde U)
                                                (DPTheory.Paper01.empiricalParity D U)} ≤
                                    ENNReal.ofReal (β / 2 / (2 * ↑T))
```

### `DPTheory.Paper01.finset_variance_le_quarter_range` (`theorem`, L9596)

```lean
theorem DPTheory.Paper01.finset_variance_le_quarter_range :
∀ {Q : Type u_1} [inst : Fintype Q] (p X : Q → ℝ),
  (∀ (q : Q), 0 ≤ p q) →
    ∑ q, p q = 1 →
      ∀ {a b : ℝ},
        (∀ (q : Q), a ≤ X q ∧ X q ≤ b) → ∑ q, p q * X q ^ 2 - (∑ q, p q * X q) ^ 2 ≤ (b - a) ^ 2 / 4
```

### `DPTheory.Paper01.hoeffding_lemma_finite` (`theorem`, L9632)

```lean
theorem DPTheory.Paper01.hoeffding_lemma_finite :
∀ {Q : Type u_1} [inst : Fintype Q] (w X : Q → ℝ),
  (∀ (q : Q), 0 ≤ w q) →
    ∑ q, w q = 1 →
      ∑ q, w q * X q = 0 →
        ∀ {a b : ℝ},
          (∀ (q : Q), a ≤ X q ∧ X q ≤ b) →
            ∀ (t : ℝ), ∑ q, w q * Real.exp (t * X q) ≤ Real.exp (t ^ 2 * (b - a) ^ 2 / 8)
```

### `DPTheory.Paper01.sum_pmf_toReal_eq_one` (`theorem`, L9742)

```lean
theorem DPTheory.Paper01.sum_pmf_toReal_eq_one :
∀ {Q : Type u_1} [inst : Fintype Q] (W : PMF Q), ∑ q, (W q).toReal = 1
```

### `DPTheory.Paper01.sum_pi_pmf_weights` (`theorem`, L9751)

```lean
theorem DPTheory.Paper01.sum_pi_pmf_weights :
∀ {Q : Type u_1} [inst : Fintype Q] (W : PMF Q) (S : ℕ), ∑ u, ∏ i, (W (u i)).toReal = 1
```

### `DPTheory.Paper01.integral_pi_pmf` (`theorem`, L9758)

```lean
theorem DPTheory.Paper01.integral_pi_pmf :
∀ {Q : Type u_1} [inst : Fintype Q] [inst_1 : MeasurableSpace Q] [DiscreteMeasurableSpace Q]
  (W : PMF Q) (S : ℕ) (f : (Fin S → Q) → ℝ),
  (∫ (u : Fin S → Q), f u ∂MeasureTheory.Measure.pi fun x => W.toMeasure) =
    ∑ u, (∏ i, (W (u i)).toReal) * f u
```

### `DPTheory.Paper01.measureReal_pi_pmf` (`theorem`, L9772)

```lean
theorem DPTheory.Paper01.measureReal_pi_pmf :
∀ {Q : Type u_1} [inst : Fintype Q] [inst_1 : MeasurableSpace Q] [DiscreteMeasurableSpace Q]
  (W : PMF Q) (S : ℕ) (P : (Fin S → Q) → Prop),
  (MeasureTheory.Measure.pi fun x => W.toMeasure).real {u | P u} =
    ∑ u with P u, ∏ i, (W (u i)).toReal
```

### `DPTheory.Paper01.mcdiarmid_mgf_pmf_pi` (`theorem`, L9786)

```lean
theorem DPTheory.Paper01.mcdiarmid_mgf_pmf_pi :
∀ {Q : Type u_1} [inst : Fintype Q] [Nonempty Q] (W : PMF Q) (S : ℕ) (f : (Fin S → Q) → ℝ) {c : ℝ},
  0 ≤ c →
    (∀ (u : Fin S → Q) (j : Fin S) (q : Q), |f u - f (Function.update u j q)| ≤ c) →
      ∀ (t : ℝ),
        ∑ u,
            (∏ i, (W (u i)).toReal) * Real.exp (t * (f u - ∑ u', (∏ i, (W (u' i)).toReal) * f u')) ≤
          Real.exp (t ^ 2 * ↑S * c ^ 2 / 8)
```

### `DPTheory.Paper01.mcdiarmid_pmf_pi` (`theorem`, L9933)

```lean
theorem DPTheory.Paper01.mcdiarmid_pmf_pi :
∀ {Q : Type u_1} [Fintype Q] [Nonempty Q] [inst : MeasurableSpace Q] [DiscreteMeasurableSpace Q]
  (W : PMF Q) {S : ℕ},
  1 ≤ S →
    ∀ (f : (Fin S → Q) → ℝ) {c : ℝ},
      0 < c →
        (∀ (u : Fin S → Q) (j : Fin S) (q : Q), |f u - f (Function.update u j q)| ≤ c) →
          ∀ {s : ℝ},
            0 ≤ s →
              (MeasureTheory.Measure.pi fun x => W.toMeasure).real
                  {u |
                    (f u -
                        ∫ (u' : Fin S → Q), f u' ∂MeasureTheory.Measure.pi fun x => W.toMeasure) ≥
                      s} ≤
                Real.exp (-2 * s ^ 2 / (↑S * c ^ 2))
```

### `DPTheory.Paper01.ledoux_talagrand_one_step` (`theorem`, L9974)

```lean
theorem DPTheory.Paper01.ledoux_talagrand_one_step :
∀ {Q : Type u_1} (K : Set (Q → ℝ)),
  K.Nonempty →
    ∀ (u₀ : Q) (a : (Q → ℝ) → ℝ) {M_a : ℝ},
      (∀ Y ∈ K, |a Y| ≤ M_a) →
        ∀ (φ : ℝ → ℝ) {L : ℝ},
          0 ≤ L →
            (∀ (x y : ℝ), |φ x - φ y| ≤ L * |x - y|) →
              (∀ Y ∈ K, |Y u₀| ≤ 1) →
                sSup {v | ∃ Y ∈ K, v = a Y + φ (Y u₀)} + sSup {v | ∃ Y ∈ K, v = a Y - φ (Y u₀)} ≤
                  sSup {v | ∃ Y ∈ K, v = a Y + L * Y u₀} + sSup {v | ∃ Y ∈ K, v = a Y - L * Y u₀}
```

### `DPTheory.Paper01.rademacher_contraction_sup_aux` (`theorem`, L10030)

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

### `DPTheory.Paper01.genGap_bddAbove` (`theorem`, L10193)

```lean
theorem DPTheory.Paper01.genGap_bddAbove :
∀ {n d r S : ℕ},
  1 ≤ S →
    ∀ (D : Fin n → Fin d → Bool) {α : ℝ},
      0 < α →
        ∀ (W : PMF (DPTheory.Paper01.ScopeSet d (2 * r + 1)))
          (u : Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)),
          BddAbove
            {v |
              ∃ Y,
                DPTheory.Paper01.InKSoS d (2 * r + 1) (2 * r) Y ∧
                  v =
                    ∑ U,
                        (W U).toReal *
                          DPTheory.Paper01.rampLoss α (Y U) (DPTheory.Paper01.empiricalParity D U) -
                      1 / ↑S *
                        ∑ i,
                          DPTheory.Paper01.rampLoss α (Y (u i))
                            (DPTheory.Paper01.empiricalParity D (u i))}
```

### `DPTheory.Paper01.avg_eq_sum_scopeWeight` (`theorem`, L10209)

```lean
theorem DPTheory.Paper01.avg_eq_sum_scopeWeight :
∀ {d r S : ℕ} (u : Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1))
  (f : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
  1 / ↑S * ∑ i, f (u i) = ∑ U, DPTheory.Paper01.scopeWeight u U * f U
```

### `DPTheory.Paper01.genGap_expectation_bound` (`theorem`, L10229)

```lean
theorem DPTheory.Paper01.genGap_expectation_bound :
∀ {n d r S : ℕ},
  2 ≤ d →
    1 ≤ r →
      1 ≤ S →
        ∀ (D : Fin n → Fin d → Bool) {α : ℝ},
          0 < α →
            ∀ (W : PMF (DPTheory.Paper01.ScopeSet d (2 * r + 1))),
              DPTheory.Paper01.GrothendieckBound →
                DPTheory.Paper01.TroppMGS →
                  (∫ (u : Fin S → DPTheory.Paper01.ScopeSet d (2 * r + 1)),
                      DPTheory.Paper01.genGap D α W
                        u ∂MeasureTheory.Measure.pi fun x => W.toMeasure) ≤
                    8 * √(Real.pi / 2) * DPTheory.Paper01.boostW d r / (α * √↑S)
```

### `DPTheory.Paper01.step2_generalization_tail` (`theorem`, L10556)

```lean
theorem DPTheory.Paper01.step2_generalization_tail :
∀ {n d r S T : ℕ},
  2 ≤ d →
    1 ≤ r →
      1 ≤ S →
        1 ≤ T →
          ∀ (D : Fin n → Fin d → Bool) (W : PMF (DPTheory.Paper01.ScopeSet d (2 * r + 1)))
            {α β : ℝ},
            0 < α →
              0 < β →
                β < 1 / 2 →
                  5 * 10 ^ 5 *
                        (DPTheory.Paper01.boostW d r ^ 2 / α ^ 2 + Real.log (4 * ↑T / (β / 2))) ≤
                      ↑S →
                    DPTheory.Paper01.GrothendieckBound →
                      DPTheory.Paper01.TroppMGS →
                        (MeasureTheory.Measure.pi fun x => W.toMeasure)
                            {u | 1 / 8 < DPTheory.Paper01.genGap D α W u} ≤
                          ENNReal.ofReal (β / 2 / (2 * ↑T))
```

### `DPTheory.Paper01.adaptivePi_union_bound` (`theorem`, L10680)

```lean
theorem DPTheory.Paper01.adaptivePi_union_bound :
∀ {β : Type u_1} [inst : MeasurableSpace β] (κ : (j : ℕ) → ProbabilityTheory.Kernel (Fin j → β) β)
  [∀ (j : ℕ), ProbabilityTheory.IsMarkovKernel (κ j)] (Bad : (j : ℕ) → (Fin j → β) → β → Prop),
  (∀ (j : ℕ), MeasurableSet {q | Bad j q.1 q.2}) →
    ∀ (p : ENNReal) (T : ℕ),
      (∀ j < T, ∀ (hist : Fin j → β), ((κ j) hist) {y | Bad j hist y} ≤ p) →
        (DPTheory.adaptivePi (fun j x => κ j) T ())
            {tr | ∃ j, Bad (↑j) (fun s => tr ⟨↑s, ⋯⟩) (tr j)} ≤
          ↑T * p
```

### `DPTheory.Paper01.roundQueryPMF_toReal_eq` (`theorem`, L10793)

```lean
theorem DPTheory.Paper01.roundQueryPMF_toReal_eq :
∀ {n d r S T t : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r),
  1 ≤ n →
    1 ≤ T →
      t < T →
        ∀ {α : ℝ} (hα : 0 < α) (hist : Fin t → DPTheory.Paper01.RoundOut d r S)
          (D : Fin n → Fin d → Bool) (U : DPTheory.Paper01.ScopeSet d (2 * r + 1)),
          ((DPTheory.Paper01.roundQueryPMF hd hr T α hα hist D) U).toReal =
            Real.exp
                (1 / 2 *
                  ∑ s,
                    DPTheory.Paper01.rampLoss α
                      (DPTheory.Paper01.sosProj α hα (hist s).1 (hist s).2 U)
                      (DPTheory.Paper01.empiricalParity D U)) /
              ∑ U',
                Real.exp
                  (1 / 2 *
                    ∑ s,
                      DPTheory.Paper01.rampLoss α
                        (DPTheory.Paper01.sosProj α hα (hist s).1 (hist s).2 U')
                        (DPTheory.Paper01.empiricalParity D U'))
```

### `DPTheory.Paper01.boostingMech_accuracy` (`theorem`, L10821)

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

### `DPTheory.Paper01.boost_thresholds_of_sharp_bound` (`theorem`, L11112)

```lean
theorem DPTheory.Paper01.boost_thresholds_of_sharp_bound :
∀ {d r n : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {ε δ α β : ℝ},
        0 < ε →
          0 < δ →
            δ < 1 / 2 →
              0 < α →
                α ≤ 1 →
                  0 < β →
                    β < 1 / 2 →
                      32 * √(6 * 10 ^ 5) * √(Real.log (1 / (δ / 2))) / (ε * α ^ 2) *
                            (DPTheory.Paper01.boostW d r *
                                ↑(DPTheory.Paper01.boostT d r) ^ (3 / 2) +
                              (α * ↑(DPTheory.Paper01.boostT d r) ^ (3 / 2) +
                                  √↑(DPTheory.Paper01.boostT d r)) *
                                √(Real.log (4 * ↑(DPTheory.Paper01.boostT d r) / (β / 2)))) ≤
                          ↑n →
                        DPTheory.Paper01.boostNPriv d r ε δ α β ≤ ↑n ∧
                          1600 * √(↑(DPTheory.Paper01.boostT d r) * Real.log (1 / (δ / 2))) *
                                (DPTheory.Paper01.boostW d r +
                                  √(2 * Real.log (4 * ↑(DPTheory.Paper01.boostT d r) / (β / 2)))) /
                              (ε * α ^ 2) ≤
                            ↑n
```

### `DPTheory.Paper01.boostW_k3_le` (`theorem`, L11238)

```lean
theorem DPTheory.Paper01.boostW_k3_le :
∀ {d : ℕ}, 2 ≤ d → DPTheory.Paper01.boostW d 1 ≤ 20 * ↑d ^ (3 / 4) * √(Real.log (2 * ↑d))
```

### `DPTheory.Paper01.theorem2_odd_k_marginals` (`theorem`, L11295)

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

### `DPTheory.Paper01.theorem2_vadhan_7_9` (`theorem`, L11458)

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

### `DPTheory.Paper01.theorem2_vadhan_7_9_sublinear_o_d` (`theorem`, L11603)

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

### `DPTheory.Paper01.borellTIS_unconditional` (`theorem`, L12422)

```lean
theorem DPTheory.Paper01.borellTIS_unconditional :
DPTheory.Paper01.BorellTIS
```

### `DPTheory.Paper01.grothendieckBound_unconditional` (`theorem`, L12743)

```lean
theorem DPTheory.Paper01.grothendieckBound_unconditional :
DPTheory.Paper01.GrothendieckBound
```

### `DPTheory.Paper01.troppMGS_unconditional` (`theorem`, L13230)

```lean
theorem DPTheory.Paper01.troppMGS_unconditional :
DPTheory.Paper01.TroppMGS
```

### `DPTheory.Paper01.theorem1_unconditional` (`theorem`, L13242)

```lean
theorem DPTheory.Paper01.theorem1_unconditional :
∀ {d r : ℕ},
  2 ≤ d →
    1 ≤ r →
      ∀ {W : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ},
        DPTheory.Paper01.IsProbDist W →
          ∫ (g : DPTheory.Paper01.ScopeSet d (2 * r + 1) → ℝ),
              DPTheory.Paper01.sosWidth W
                g ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.ScopeSet d (2 * r + 1)) ≤
            14 * ↑d ^ (1 / 4) *
              √(↑(DPTheory.Paper01.hCard d r) * Real.log (2 * ↑(DPTheory.Paper01.hCard d r)))
```

### `DPTheory.Paper01.corollary1_semirandom_odd_k_xor_unconditional` (`theorem`, L13252)

```lean
theorem DPTheory.Paper01.corollary1_semirandom_odd_k_xor_unconditional :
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
                              (DPTheory.Paper01.rademacherMeasure m).real {ξ | algHat ξ ≤ 1 / 2 + ε}
```

### `DPTheory.Paper01.theorem2_odd_k_marginals_unconditional` (`theorem`, L13268)

```lean
theorem DPTheory.Paper01.theorem2_odd_k_marginals_unconditional :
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
                      let k := 2 * r + 1;
                      DPTheory.ApproxDP (DPTheory.Paper01.boostingMech d r n hd hr ε δ α β hα0)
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

### `DPTheory.Paper01.theorem2_vadhan_7_9_unconditional` (`theorem`, L13291)

```lean
theorem DPTheory.Paper01.theorem2_vadhan_7_9_unconditional :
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

### `DPTheory.Paper01.theorem2_vadhan_7_9_sublinear_o_d_unconditional` (`theorem`, L13310)

```lean
theorem DPTheory.Paper01.theorem2_vadhan_7_9_sublinear_o_d_unconditional :
have δ := fun d => Real.exp (-Real.log ↑d ^ 2);
let α := fun d => ↑d ^ (-1 / 10);
have β := fun d => 1 / ↑d ^ 2;
∃ n,
  (∀ (d : ℕ) (hd : 3 ≤ d),
      1 ≤ n d ∧
        have hα0 := ⋯;
        DPTheory.ApproxDP (DPTheory.Paper01.boostingMech d 1 (n d) ⋯ ⋯ 1 (δ d) (α d) (β d) hα0)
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

## 3. Compiled Non-Vacuity Witnesses (6)

### `DPTheory.Paper01.witness_theorem1_k3_d2` (`theorem`, L11851)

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

### `DPTheory.Paper01.witness_corollary1_k3_concrete` (`theorem`, L11875)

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

### `DPTheory.Paper01.witness_boostingMech_probApproxDP_unconditional` (`theorem`, L11915)

```lean
theorem DPTheory.Paper01.witness_boostingMech_probApproxDP_unconditional :
DPTheory.ProbApproxDP (DPTheory.Paper01.boostingMech 2 1 1 ⋯ ⋯ 1 (1 / 4) 1 (1 / 4) ⋯)
  DPTheory.HammingAdj 1 (1 / 4)
```

### `DPTheory.Paper01.witness_theorem2_vadhan_7_9_concrete` (`theorem`, L11932)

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

### `DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial` (`theorem`, L12083)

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

### `DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial_unconditional` (`theorem`, L13332)

```lean
theorem DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial_unconditional :
have U := ⟨Finset.univ, DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial._proof_1⟩;
have W := fun V => if V = U then 1 else 0;
have e := fun x => U;
have n := 10 ^ 14;
have D₀ := fun x x_1 => true;
let α := 1 / 4;
have accurate := fun D Y =>
  ∀ (V : DPTheory.Paper01.ScopeSet 3 3), |Y V - DPTheory.Paper01.empiricalParity D V| ≤ α;
have M :=
  DPTheory.Paper01.boostingMech 3 1 n DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial._proof_2 ⋯
    1 (1 / 4) α (1 / 4) DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial._proof_3;
(↑U).card = 3 ∧
  DPTheory.Paper01.IsProbDist W ∧
    DPTheory.Paper01.InKSoS 3 3 2 (DPTheory.Paper01.empiricalParity D₀) ∧
      ∫ (g : DPTheory.Paper01.ScopeSet 3 3 → ℝ),
            DPTheory.Paper01.sosWidth W
              g ∂DPTheory.Paper01.stdGaussianMeasure (DPTheory.Paper01.ScopeSet 3 3) ≤
          20 * 3 ^ (3 / 4) * √(Real.log (2 * 3)) ∧
        (∀ (ξ : Fin 2000000 → Bool), DPTheory.Paper01.xorVal e ξ ≤ DPTheory.Paper01.xorAlg e ξ) ∧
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

### `DPTheory.Paper01.neg_ctrl_zero_measure_not_probApproxDP_or_probZCDP` (`theorem`, L12015)

```lean
theorem DPTheory.Paper01.neg_ctrl_zero_measure_not_probApproxDP_or_probZCDP :
∀ (ε δ ρ : ℝ),
  have M0 := fun x => 0;
  DPTheory.ApproxDP M0 DPTheory.HammingAdj ε δ ∧
    ¬DPTheory.ProbApproxDP M0 DPTheory.HammingAdj ε δ ∧ ¬DPTheory.ProbZCDP M0 DPTheory.HammingAdj ρ
```

### `DPTheory.Paper01.neg_ctrl_deterministic_empiricalParity_not_approxDP` (`theorem`, L12032)

```lean
theorem DPTheory.Paper01.neg_ctrl_deterministic_empiricalParity_not_approxDP :
have M_det := fun D => MeasureTheory.Measure.dirac (DPTheory.Paper01.empiricalParity D);
∀ (ε δ : ℝ),
  δ < 1 →
    ¬DPTheory.ApproxDP M_det DPTheory.HammingAdj ε δ ∧
      ¬DPTheory.ProbApproxDP M_det DPTheory.HammingAdj ε δ
```

### `DPTheory.Paper01.neg_ctrl_outOfBounds_not_inKSoS` (`theorem`, L12073)

```lean
theorem DPTheory.Paper01.neg_ctrl_outOfBounds_not_inKSoS :
¬DPTheory.Paper01.InKSoS 2 3 2 fun x => 2
```

## 5. Index of Remaining Public Declarations (3)

| Line | Kind | Declaration |
|---:|---|---|
| L2852 | `def` | `DPTheory.Paper01.rot45LM` |
| L3012 | `def` | `DPTheory.Paper01.rot45VecEquiv` |
| L7465 | `def` | `DPTheory.Paper01.measurableEquivFinSnoc` |
