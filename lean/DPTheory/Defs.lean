/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Core Definitions of Differential Privacy (`DPTheory.Defs`)

This module defines the foundational mathematical objects for Differential Privacy in Lean 4,
built directly on Mathlib's `MeasureTheory.Measure`, `ProbabilityTheory.IsProbabilityMeasure`,
and `PMF`:

* **Adjacency & Hamming distance**: general `Adj : α → α → Prop`, `HammingDist` / `HammingAdj`
  (aliased as `SubstAdj`) on fixed-size datasets `Fin n → X`, variable-size add/remove adjacency
  `AddRemoveAdj` on `Multiset X`, and inductive `k`-step paths `AdjChain`.
* **Pairwise `(ε, δ)`-indistinguishability, Pure DP, and Approximate DP**:
  `EpsDeltaClose`, `ApproxDP`, and `PureDP` for measure-valued mechanisms (plus probability-guarded
  `ProbPureDP` / `ProbApproxDP` with nonnegative budgets), `pureDP_iff_approxDP_zero`, and the
  discrete `PMF` pointwise characterization `pureDP_pmf_iff`.
* **Layer-cake expectation lifting**: `lintegral_le_of_measure_le_mul_add`,
  `lintegral_le_of_measure_le_mul`, and `integral_le_of_approxDP_pair`, lifting `(ε, δ)`-DP
  from measurable events to `[0, 1]`-valued measurable functions.
* **Hypothesis-testing `f`-DP**: Neyman–Pearson tradeoff function `tradeoffFn P Q t`,
  `IsValidTradeoff`, `FDP`, `ProbFDP`, `epsDeltaTradeoff`, `epsDeltaSymTradeoff`, convexity and
  mixture bounds (`tradeoffFn_convexOn`, `tradeoffFn_convex_comb_ge`), Markov-kernel data
  processing (`tradeoffFn_le_bind`), and the exact equivalence between `(ε, δ)`-DP and
  `f_{ε,δ}`-DP (`approxDP_iff_fdp`, `approxDP_iff_sym_fdp`).
* **Rényi divergence, RDP, and zCDP**: measure-theoretic `renyiDiv` via Radon–Nikodym
  derivatives, discrete `PMF` specialization, `RDP` (enforcing `1 < r`), `ZCDP`, and
  probability-guarded `ProbRDP` / `ProbZCDP`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace DPTheory

/-! ### Adjacency Relations and Hamming Distance -/

section Adjacency

variable {n : ℕ} {X : Type*} [DecidableEq X]

/-- Hamming distance between two fixed-size datasets `x, y : Fin n → X`,
wrapping Mathlib's `hammingDist`. -/
def HammingDist (x y : Fin n → X) : ℕ :=
  hammingDist x y

@[simp]
lemma HammingDist_self (x : Fin n → X) : HammingDist x x = 0 :=
  hammingDist_self x

lemma HammingDist_comm (x y : Fin n → X) : HammingDist x y = HammingDist y x :=
  hammingDist_comm x y

lemma HammingDist_triangle (x y z : Fin n → X) :
    HammingDist x z ≤ HammingDist x y + HammingDist y z :=
  hammingDist_triangle x y z

@[simp]
lemma HammingDist_eq_zero {x y : Fin n → X} : HammingDist x y = 0 ↔ x = y :=
  hammingDist_eq_zero

/-- Substitution adjacency on `Fin n → X`: datasets differing in at most one coordinate. -/
def HammingAdj (x y : Fin n → X) : Prop :=
  HammingDist x y ≤ 1

/-- Alias for substitution adjacency on fixed-size datasets `Fin n → X`. -/
abbrev SubstAdj (x y : Fin n → X) : Prop :=
  HammingAdj x y

lemma hammingAdj_refl (x : Fin n → X) : HammingAdj x x := by
  simp [HammingAdj]

lemma hammingAdj_symm {x y : Fin n → X} (h : HammingAdj x y) : HammingAdj y x := by
  simpa [HammingAdj, HammingDist_comm] using h

lemma hammingAdj_update (x : Fin n → X) (i : Fin n) (v : X) :
    HammingAdj x (Function.update x i v) := by
  unfold HammingAdj HammingDist hammingDist
  have hsub : Finset.univ.filter (fun j => x j ≠ Function.update x i v j) ⊆ {i} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
    by_contra hji
    exact hj (by simp [Function.update_of_ne hji])
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Add/remove adjacency on variable-size datasets represented as `Multiset X`:
two datasets are adjacent if they are equal or differ by inserting/deleting a single record. -/
def AddRemoveAdj {Y : Type*} (s t : Multiset Y) : Prop :=
  s = t ∨ (∃ a, s = a ::ₘ t) ∨ (∃ a, t = a ::ₘ s)

lemma addRemoveAdj_refl {Y : Type*} (s : Multiset Y) : AddRemoveAdj s s :=
  Or.inl rfl

lemma addRemoveAdj_symm {Y : Type*} {s t : Multiset Y} (h : AddRemoveAdj s t) :
    AddRemoveAdj t s := by
  rcases h with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)

lemma addRemoveAdj_cons {Y : Type*} (a : Y) (s : Multiset Y) :
    AddRemoveAdj (a ::ₘ s) s :=
  Or.inr (Or.inl ⟨a, rfl⟩)

lemma addRemoveAdj_cons_right {Y : Type*} (a : Y) (s : Multiset Y) :
    AddRemoveAdj s (a ::ₘ s) :=
  Or.inr (Or.inr ⟨a, rfl⟩)

/-- Inductive `k`-step chain along an adjacency relation `Adj`. -/
inductive AdjChain {α : Type*} (Adj : α → α → Prop) : ℕ → α → α → Prop
  | refl (x : α) : AdjChain Adj 0 x x
  | step {k : ℕ} {x y z : α} : Adj x y → AdjChain Adj k y z → AdjChain Adj (k + 1) x z

lemma AdjChain.single {α : Type*} {Adj : α → α → Prop} {x y : α} (h : Adj x y) :
    AdjChain Adj 1 x y :=
  AdjChain.step h (AdjChain.refl y)

lemma AdjChain.trans {α : Type*} {Adj : α → α → Prop} {k₁ k₂ : ℕ} {x y z : α}
    (h₁ : AdjChain Adj k₁ x y) (h₂ : AdjChain Adj k₂ y z) :
    AdjChain Adj (k₁ + k₂) x z := by
  induction h₁ with
  | refl _ => simpa using h₂
  | @step m a b c hab _ ih =>
    rw [Nat.add_right_comm]
    exact AdjChain.step hab (ih h₂)

lemma AdjChain.mono {α : Type*} {Adj : α → α → Prop} (hrefl : ∀ x, Adj x x)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {x y : α} (h : AdjChain Adj k₁ x y) :
    AdjChain Adj k₂ x y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (ih (Nat.le_add_right k₁ d)).trans (AdjChain.single (hrefl y))

lemma AdjChain.symm {α : Type*} {Adj : α → α → Prop} (hsymm : ∀ x y, Adj x y → Adj y x)
    {k : ℕ} {x y : α} (h : AdjChain Adj k x y) : AdjChain Adj k y x := by
  induction h with
  | refl a => exact AdjChain.refl a
  | @step m a b c hab _ ih =>
    have h1 : AdjChain Adj (m + 1) c a := ih.trans (AdjChain.single (hsymm a b hab))
    exact h1

/-- Any two datasets at Hamming distance at most `k` are joined by a `k`-step `HammingAdj` chain. -/
theorem adjChain_hammingAdj_of_hammingDist_le :
    ∀ {k : ℕ} {x y : Fin n → X}, HammingDist x y ≤ k → AdjChain HammingAdj k x y := by
  intro k
  induction k with
  | zero =>
    intro x y h
    have hxy : x = y := HammingDist_eq_zero.mp (Nat.le_zero.mp h)
    subst hxy
    exact AdjChain.refl x
  | succ k ih =>
    intro x y h
    by_cases hxy : x = y
    · subst hxy
      exact AdjChain.step (hammingAdj_refl x) (ih (by simp))
    · have hpos : 0 < HammingDist x y := by
        exact Nat.pos_of_ne_zero (mt HammingDist_eq_zero.mp hxy)
      have hne : (Finset.univ.filter (fun i => x i ≠ y i)).Nonempty :=
        Finset.card_pos.mp hpos
      obtain ⟨i, hi⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let z : Fin n → X := Function.update x i (y i)
      have hxz : HammingAdj x z := hammingAdj_update x i (y i)
      have hfilt :
          Finset.univ.filter (fun j => z j ≠ y j) =
            (Finset.univ.filter (fun j => x j ≠ y j)).erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, z]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      have hdz : HammingDist z y = HammingDist x y - 1 := by
        unfold HammingDist hammingDist
        rw [hfilt, Finset.card_erase_of_mem]
        simp [hi]
      have hzk : HammingDist z y ≤ k := by omega
      exact AdjChain.step hxz (ih hzk)

/-- Replacing one record in a multiset is a 2-step `AddRemoveAdj` chain (remove then insert). -/
lemma adjChain_addRemoveAdj_replace {Y : Type*} (a b : Y) (s : Multiset Y) :
    AdjChain AddRemoveAdj 2 (a ::ₘ s) (b ::ₘ s) :=
  AdjChain.step (addRemoveAdj_cons a s) (AdjChain.single (addRemoveAdj_cons_right b s))

end Adjacency

/-! ### Measure-Theoretic Pure and Approximate Differential Privacy -/

section CoreDP

variable {α β : Type*} [MeasurableSpace β]

/-- Pairwise `(ε, δ)`-indistinguishability (directed): for every measurable event `s`,
`μ s ≤ exp(ε) * ν s + δ` (in `ℝ≥0∞`, where `ENNReal.ofReal δ` clamps negative `δ` to `0`).

**Caution**: This low-level inequality operates on arbitrary `Measure β`. For meaningful privacy
semantics, `μ` and `ν` should be probability measures (`IsProbabilityMeasure`), with `0 ≤ δ`
(and `δ < 1` for nontriviality). -/
def EpsDeltaClose (μ ν : Measure β) (ε δ : ℝ) : Prop :=
  ∀ s, MeasurableSet s → μ s ≤ ENNReal.ofReal (Real.exp ε) * ν s + ENNReal.ofReal δ

/-- `(ε, δ)`-Approximate Differential Privacy for a measure-valued mechanism `M`
with respect to an adjacency relation `Adj`.

**Caution**: This predicate does not enforce `IsProbabilityMeasure (M x)` or `0 ≤ δ` (negative
`δ` is clamped to `0` by `ENNReal.ofReal`, making `ApproxDP M Adj ε δ ↔ PureDP M Adj ε` for
`δ ≤ 0`; non-probability or scaled measures such as the zero measure can satisfy the inequality
trivially). For bundled probability-measure certificates with nonnegative budgets, use
`ProbApproxDP`. -/
def ApproxDP (M : α → Measure β) (Adj : α → α → Prop) (ε δ : ℝ) : Prop :=
  ∀ x y, Adj x y → EpsDeltaClose (M x) (M y) ε δ

/-- `ε`-Pure Differential Privacy for a measure-valued mechanism `M`
with respect to an adjacency relation `Adj`.

**Caution**: This predicate does not enforce `IsProbabilityMeasure (M x)` (e.g., the zero measure
satisfies `PureDP` for every `ε`). For bundled probability-measure certificates with `0 ≤ ε`,
use `ProbPureDP`. -/
def PureDP (M : α → Measure β) (Adj : α → α → Prop) (ε : ℝ) : Prop :=
  ∀ x y, Adj x y → ∀ s, MeasurableSet s →
    M x s ≤ ENNReal.ofReal (Real.exp ε) * M y s

/-- Probability-guarded `ε`-Pure Differential Privacy with `0 ≤ ε` and probability outputs. -/
def ProbPureDP (M : α → Measure β) (Adj : α → α → Prop) (ε : ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (M x)) ∧ 0 ≤ ε ∧ PureDP M Adj ε

/-- Probability-guarded `(ε, δ)`-Approximate Differential Privacy with `0 ≤ ε`, `0 ≤ δ`, and
probability outputs. -/
def ProbApproxDP (M : α → Measure β) (Adj : α → α → Prop) (ε δ : ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (M x)) ∧ 0 ≤ ε ∧ 0 ≤ δ ∧ ApproxDP M Adj ε δ

lemma approxDP_iff_epsDeltaClose {M : α → Measure β} {Adj : α → α → Prop} {ε δ : ℝ} :
    ApproxDP M Adj ε δ ↔ ∀ x y, Adj x y → EpsDeltaClose (M x) (M y) ε δ :=
  Iff.rfl

/-- Pure `ε`-DP is identically equivalent to `(ε, 0)`-approximate DP. -/
theorem pureDP_iff_approxDP_zero {M : α → Measure β} {Adj : α → α → Prop} {ε : ℝ} :
    PureDP M Adj ε ↔ ApproxDP M Adj ε 0 := by
  simp [PureDP, ApproxDP, EpsDeltaClose]

/-- Every `ε`-PureDP mechanism satisfies `(ε, δ)`-ApproxDP (note that `ENNReal.ofReal δ` clamps
negative `δ` to `0`; for real-valued interpretations use `0 ≤ δ` or `ProbPureDP.toProbApproxDP`). -/
theorem PureDP.approxDP {M : α → Measure β} {Adj : α → α → Prop} {ε δ : ℝ}
    (h : PureDP M Adj ε) : ApproxDP M Adj ε δ := by
  intro x y hxy s hs
  exact (h x y hxy s hs).trans le_self_add

theorem ProbPureDP.toProbApproxDP {M : α → Measure β} {Adj : α → α → Prop} {ε δ : ℝ}
    (h : ProbPureDP M Adj ε) (hδ : 0 ≤ δ) : ProbApproxDP M Adj ε δ :=
  ⟨h.1, h.2.1, hδ, h.2.2.approxDP⟩

/-- General `ℝ≥0∞` transitivity of affine measure bounds through an intermediate law `ν`. -/
theorem measure_le_mul_add_trans {μ ν ξ : Measure β} {a b c d : ℝ≥0∞}
    (h₁ : ∀ s, MeasurableSet s → μ s ≤ a * ν s + b)
    (h₂ : ∀ s, MeasurableSet s → ν s ≤ c * ξ s + d) :
    ∀ s, MeasurableSet s → μ s ≤ (a * c) * ξ s + (a * d + b) := by
  intro s hs
  calc
    μ s ≤ a * (c * ξ s + d) + b := (h₁ s hs).trans (by gcongr; exact h₂ s hs)
    _ = (a * c) * ξ s + (a * d + b) := by ring

lemma EpsDeltaClose.refl (μ : Measure β) {ε δ : ℝ} (hε : 0 ≤ ε) :
    EpsDeltaClose μ μ ε δ := by
  intro s _
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
  calc
    μ s = 1 * μ s := (one_mul _).symm
    _ ≤ ENNReal.ofReal (Real.exp ε) * μ s := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp ε) * μ s + ENNReal.ofReal δ := le_self_add

lemma EpsDeltaClose.mono {μ ν : Measure β} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : EpsDeltaClose μ ν ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    EpsDeltaClose μ ν ε₂ δ₂ := by
  intro s hs
  refine (h s hs).trans ?_
  gcongr

/-- Heterogeneous pairwise transitivity through an intermediate measure `ν` (e.g. `S → S₀ → S'`):
`(ε₁, δ₁)`-closeness followed by `(ε₂, δ₂)`-closeness yields `(ε₁ + ε₂, exp(ε₁) * δ₂ + δ₁)`. -/
theorem EpsDeltaClose.trans {μ ν ξ : Measure β} {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : EpsDeltaClose μ ν ε₁ δ₁) (h₂ : EpsDeltaClose ν ξ ε₂ δ₂) :
    EpsDeltaClose μ ξ (ε₁ + ε₂) (Real.exp ε₁ * δ₂ + δ₁) := by
  intro s hs
  have h := measure_le_mul_add_trans h₁ h₂ s hs
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε₁), ← Real.exp_add,
      ← ENNReal.ofReal_mul (Real.exp_nonneg ε₁),
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg ε₁) hδ₂) hδ₁] at h
  exact h

/-- Deterministic post-processing for pairwise `EpsDeltaClose`. -/
theorem EpsDeltaClose.map {γ : Type*} [MeasurableSpace γ] {μ ν : Measure β} {ε δ : ℝ}
    (h : EpsDeltaClose μ ν ε δ) {f : β → γ} (hf : Measurable f) :
    EpsDeltaClose (μ.map f) (ν.map f) ε δ := by
  intro s hs
  rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
  exact h (f ⁻¹' s) (hf hs)

lemma approxDP_toReal {M : α → Measure β} {Adj : α → α → Prop} {ε δ : ℝ}
    (h : ApproxDP M Adj ε δ) (hδ : 0 ≤ δ)
    {x y : α} (hxy : Adj x y) [IsFiniteMeasure (M x)] [IsFiniteMeasure (M y)]
    {s : Set β} (hs : MeasurableSet s) :
    (M x s).toReal ≤ Real.exp ε * (M y s).toReal + δ := by
  have hle := h x y hxy s hs
  have h1 : ENNReal.ofReal (Real.exp ε) * M y s + ENNReal.ofReal δ ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.ofReal_ne_top⟩
  have htr := ENNReal.toReal_mono h1 hle
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε),
    ENNReal.toReal_ofReal hδ] at htr
  exact htr

/-! #### Layer-Cake Expectation Lifting -/

/-- **Layer-cake lifting lemma for `(ε, δ)`-DP** (in `ℝ≥0∞`):
if `μ s ≤ c * ν s + d` for all measurable sets `s` (with `c ≠ ⊤`), then for every measurable
function `f : β → ℝ≥0∞` bounded by `1`, `∫⁻ x, f x ∂μ ≤ c * ∫⁻ x, f x ∂ν + d`. -/
theorem lintegral_le_of_measure_le_mul_add {μ ν : Measure β} {c d : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ s, MeasurableSet s → μ s ≤ c * ν s + d)
    {f : β → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂μ ≤ c * ∫⁻ x, f x ∂ν + d := by
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hf.aemeasurable,
      lintegral_eq_lintegral_measure_ofReal_le ν hf.aemeasurable]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      by_cases h1 : t ≤ 1
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact not_lt.mpr ht1.2 ht2
  have hzero : ∀ (m : Measure β), ∫⁻ t in Ioi (1 : ℝ), m {x | ENNReal.ofReal t ≤ f x} = 0 := by
    intro m
    refine setLIntegral_eq_zero measurableSet_Ioi ?_
    intro t ht
    have hemp : {x | ENNReal.ofReal t ≤ f x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have h1t : (1 : ℝ≥0∞) < ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one ht)).mpr ht
      exact lt_of_le_of_lt (hf1 x) h1t
    change m {x | ENNReal.ofReal t ≤ f x} = 0
    rw [hemp, measure_empty]
  have hrew : ∀ (m : Measure β),
      ∫⁻ t in Ioi (0 : ℝ), m {x | ENNReal.ofReal t ≤ f x} =
        ∫⁻ t in Ioc (0 : ℝ) 1, m {x | ENNReal.ofReal t ≤ f x} := by
    intro m
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj, hzero m, add_zero]
  rw [hrew μ, hrew ν]
  have hstep :
      ∫⁻ t in Ioc (0 : ℝ) 1, μ {x | ENNReal.ofReal t ≤ f x} ≤
        ∫⁻ t in Ioc (0 : ℝ) 1, (c * ν {x | ENNReal.ofReal t ≤ f x} + d) := by
    refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
    exact h _ (measurableSet_le measurable_const hf)
  calc
    ∫⁻ t in Ioc (0 : ℝ) 1, μ {x | ENNReal.ofReal t ≤ f x}
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, (c * ν {x | ENNReal.ofReal t ≤ f x} + d) := hstep
    _ = (∫⁻ t in Ioc (0 : ℝ) 1, c * ν {x | ENNReal.ofReal t ≤ f x}) +
          ∫⁻ _ in Ioc (0 : ℝ) 1, d :=
        lintegral_add_right _ measurable_const
    _ = c * (∫⁻ t in Ioc (0 : ℝ) 1, ν {x | ENNReal.ofReal t ≤ f x}) +
          d * volume (Ioc (0 : ℝ) 1) := by
        rw [lintegral_const_mul' c _ hc, setLIntegral_const]
    _ = c * (∫⁻ t in Ioc (0 : ℝ) 1, ν {x | ENNReal.ofReal t ≤ f x}) + d := by
        simp [Real.volume_Ioc]

/-- Layer-cake lifting for `PureDP` (holds for ANY nonnegative measurable function `f : β → ℝ≥0∞`,
without any upper bound). -/
theorem lintegral_le_of_measure_le_mul {μ ν : Measure β} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ s, MeasurableSet s → μ s ≤ c * ν s)
    {f : β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ ≤ c * ∫⁻ x, f x ∂ν := by
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hf.aemeasurable,
      lintegral_eq_lintegral_measure_ofReal_le ν hf.aemeasurable]
  calc
    ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t ≤ f x}
      ≤ ∫⁻ t in Ioi (0 : ℝ), c * ν {x | ENNReal.ofReal t ≤ f x} :=
        setLIntegral_mono' measurableSet_Ioi fun t _ =>
          h _ (measurableSet_le measurable_const hf)
    _ = c * ∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t ≤ f x} :=
        lintegral_const_mul' c _ hc

/-- Real-valued Bochner integral lifting of `(ε, δ)`-DP to measurable tests `φ : β → [0, 1]`. -/
theorem integral_le_of_approxDP_pair {μ ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ s, MeasurableSet s → μ s ≤ ENNReal.ofReal (Real.exp ε) * ν s + ENNReal.ofReal δ)
    {φ : β → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
    ∫ x, φ x ∂μ ≤ Real.exp ε * ∫ x, φ x ∂ν + δ := by
  have hle := lintegral_le_of_measure_le_mul_add (c := ENNReal.ofReal (Real.exp ε))
    (d := ENNReal.ofReal δ) ENNReal.ofReal_ne_top h
    (f := fun x => ENNReal.ofReal (φ x)) hφm.ennreal_ofReal
    (fun x => ENNReal.ofReal_le_one.mpr (hφ1 x))
  have hint_μ : Integrable φ μ :=
    Integrable.of_bound hφm.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 x)]; exact hφ1 x)
  have hint_ν : Integrable φ ν :=
    Integrable.of_bound hφm.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 x)]; exact hφ1 x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_μ (ae_of_all _ hφ0),
      ← ofReal_integral_eq_lintegral_ofReal hint_ν (ae_of_all _ hφ0),
      ← ENNReal.ofReal_mul (Real.exp_nonneg ε),
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg ε) (integral_nonneg hφ0)) hδ] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg (Real.exp_nonneg ε) (integral_nonneg hφ0)) hδ)).mp hle

/-- Randomized post-processing for pairwise `EpsDeltaClose` under a Markov kernel. -/
theorem EpsDeltaClose.bind {γ : Type*} [MeasurableSpace γ] {μ ν : Measure β} {ε δ : ℝ}
    (h : EpsDeltaClose μ ν ε δ) {K : β → Measure γ} (hK : Measurable K)
    [∀ b, IsProbabilityMeasure (K b)] :
    EpsDeltaClose (μ.bind K) (ν.bind K) ε δ := by
  intro s hs
  rw [Measure.bind_apply hs hK.aemeasurable, Measure.bind_apply hs hK.aemeasurable]
  refine lintegral_le_of_measure_le_mul_add ENNReal.ofReal_ne_top h
    ((Measure.measurable_coe hs).comp hK) (fun _ => ?_)
  exact (measure_mono (subset_univ s)).trans_eq measure_univ

/-- Independent product composition for pairwise `EpsDeltaClose` on probability measures,
achieving `(ε₁ + ε₂, δ₁ + δ₂)`. -/
theorem EpsDeltaClose.prod {γ : Type*} [MeasurableSpace γ]
    {μ₁ ν₁ : Measure β} {μ₂ ν₂ : Measure γ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂]
    {ε₁ ε₂ δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : EpsDeltaClose μ₁ ν₁ ε₁ δ₁) (h₂ : EpsDeltaClose μ₂ ν₂ ε₂ δ₂) :
    EpsDeltaClose (μ₁.prod μ₂) (ν₁.prod ν₂) (ε₁ + ε₂) (δ₁ + δ₂) := by
  intro S hS
  rw [Measure.prod_apply hS, Measure.prod_apply hS]
  let fx : β → ℝ≥0∞ := fun b => μ₂ (Prod.mk b ⁻¹' S)
  let fy : β → ℝ≥0∞ := fun b => ν₂ (Prod.mk b ⁻¹' S)
  let u : β → ℝ≥0∞ := fun b => min (fx b) (ENNReal.ofReal (Real.exp ε₂) * fy b)
  have hfx_m : Measurable fx := measurable_measure_prodMk_left hS
  have hfy_m : Measurable fy := measurable_measure_prodMk_left hS
  have hu_m : Measurable u := hfx_m.min (measurable_const.mul hfy_m)
  have hu_le1 : ∀ b, u b ≤ 1 := fun b =>
    (min_le_left _ _).trans ((measure_mono (subset_univ _)).trans_eq measure_univ)
  have hpoint : ∀ b, fx b ≤ u b + ENNReal.ofReal δ₂ := by
    intro b
    have hb := h₂ (Prod.mk b ⁻¹' S) (measurable_prodMk_left hS)
    rcases le_total (fx b) (ENNReal.ofReal (Real.exp ε₂) * fy b) with hle | hge
    · simp only [u, min_eq_left hle]; exact le_self_add
    · simp only [u, min_eq_right hge]; exact hb
  calc
    ∫⁻ b, fx b ∂μ₁
      ≤ ∫⁻ b, (u b + ENNReal.ofReal δ₂) ∂μ₁ := lintegral_mono hpoint
    _ = (∫⁻ b, u b ∂μ₁) + ENNReal.ofReal δ₂ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ (ENNReal.ofReal (Real.exp ε₁) * (∫⁻ b, u b ∂ν₁) + ENNReal.ofReal δ₁) +
          ENNReal.ofReal δ₂ := by
        gcongr
        exact lintegral_le_of_measure_le_mul_add ENNReal.ofReal_ne_top h₁ hu_m hu_le1
    _ ≤ ENNReal.ofReal (Real.exp ε₁) *
          (∫⁻ b, ENNReal.ofReal (Real.exp ε₂) * fy b ∂ν₁) +
          (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂) := by
        rw [add_assoc]
        gcongr
        exact min_le_right _ _
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * (∫⁻ b, fy b ∂ν₁) +
          ENNReal.ofReal (δ₁ + δ₂) := by
        rw [lintegral_const_mul _ hfy_m, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_nonneg ε₁), ← Real.exp_add,
            ← ENNReal.ofReal_add hδ₁ hδ₂]

end CoreDP

/-! ### Discrete `PMF` Specialization -/

section PMFDP

variable {α β : Type*}

/-- Pointwise `ε`-pure DP for a `PMF`-valued mechanism. -/
def PureDPPMF (M : α → PMF β) (Adj : α → α → Prop) (ε : ℝ) : Prop :=
  ∀ x y, Adj x y → ∀ b, M x b ≤ ENNReal.ofReal (Real.exp ε) * M y b

/-- Equivalence between measure-theoretic `PureDP` on `PMF.toMeasure` and pointwise `PureDPPMF`. -/
theorem pureDP_pmf_iff [MeasurableSpace β] [MeasurableSingletonClass β]
    {M : α → PMF β} {Adj : α → α → Prop} {ε : ℝ} :
    PureDP (fun x => (M x).toMeasure) Adj ε ↔ PureDPPMF M Adj ε := by
  constructor
  · intro h x y hxy b
    have hs := h x y hxy {b} (measurableSet_singleton b)
    simpa [PMF.toMeasure_apply_singleton] using hs
  · intro h x y hxy s hs
    rw [PMF.toMeasure_apply _ hs, PMF.toMeasure_apply _ hs, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun b => ?_
    by_cases hb : b ∈ s
    · simp only [Set.indicator_of_mem hb]
      exact h x y hxy b
    · simp [Set.indicator_of_notMem hb]

/-- Convenience constructor: prove `PureDP` for a `PMF` mechanism from real-valued densities. -/
theorem pureDP_pmf_of_real {M : α → PMF β} [MeasurableSpace β] [MeasurableSingletonClass β]
    {Adj : α → α → Prop} {ε : ℝ}
    (h : ∀ x y, Adj x y → ∀ b, (M x b).toReal ≤ Real.exp ε * (M y b).toReal) :
    PureDP (fun x => (M x).toMeasure) Adj ε := by
  rw [pureDP_pmf_iff]
  intro x y hxy b
  have h1 := ENNReal.ofReal_le_ofReal (h x y hxy b)
  rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ENNReal.ofReal_mul (Real.exp_nonneg ε),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] at h1
  exact h1

end PMFDP

/-! ### Tradeoff Function and `f`-Differential Privacy -/

section FDP

variable {α β : Type*} [MeasurableSpace β]

/-- The Neyman–Pearson tradeoff function `T(P, Q)(t)` between two measures `P` and `Q`:
the infimum Type II error `1 - ∫ φ dQ` over all measurable randomized tests `φ : β → [0, 1]`
with Type I error `∫ φ dP ≤ t`.

**Caution**: Meaningful only when `P` and `Q` are probability measures (`IsProbabilityMeasure`);
for infinite measures Lean's Bochner integral assigns `0` to non-integrable tests, which can make
`tradeoffFn` identically `1`. -/
noncomputable def tradeoffFn (P Q : Measure β) (t : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ φ : β → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
    ∫ x, φ x ∂P ≤ t ∧ r = 1 - ∫ x, φ x ∂Q }

/-- Weak testing lower-bound predicate on `[0, 1]`. It permits an endpoint jump at zero.
Use `IsContinuousTradeoff` for the exact continuous tradeoff-curve predicate. -/
def IsValidTradeoff (f : ℝ → ℝ) : Prop :=
  AntitoneOn f (Icc (0 : ℝ) 1) ∧ ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ 1 - t

/-- The exact continuous tradeoff-curve predicate, including continuity at both endpoints. -/
def IsContinuousTradeoff (f : ℝ → ℝ) : Prop :=
  IsValidTradeoff f ∧ ContinuousOn f (Set.Icc 0 1)

/-- Negative control: the jump from one at zero to zero everywhere else is a weak testing
lower bound, but it skips the intermediate value `1/2`. -/
theorem discontinuousZeroOne_valid_not_continuous :
    let f : ℝ → ℝ := fun t => if t = 0 then 1 else 0
    IsValidTradeoff f ∧ ¬ IsContinuousTradeoff f := by
  intro f
  have hn (t : ℝ) : 0 ≤ f t := by unfold f; split <;> norm_num
  refine ⟨⟨?_, ⟨convex_Icc _ _, ?_⟩, ?_⟩, ?_⟩
  · intro x hx y _ hxy
    by_cases hy : y = 0
    · rw [le_antisymm (hxy.trans_eq hy) hx.1, hy]
    · simpa [f, hy] using hn x
  · intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    by_cases h : a * x + b * y = 0
    · have hax : a * x = 0 := by linarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1]
      have hby : b * y = 0 := by linarith [mul_nonneg ha hx.1]
      have ha' : a * f x = a := by
        rcases mul_eq_zero.mp hax with e | e <;> simp [e, f]
      have hb' : b * f y = b := by
        rcases mul_eq_zero.mp hby with e | e <;> simp [e, f]
      rw [h, ha', hb', hab]
      simp [f]
    · rw [show f (a * x + b * y) = 0 by simp [f, h]]
      exact add_nonneg (mul_nonneg ha (hn x)) (mul_nonneg hb (hn y))
  · intro t ht
    refine ⟨hn t, ?_⟩
    by_cases h : t = 0
    · simp [f, h]
    · simpa [f, h] using sub_nonneg.mpr ht.2
  · intro hc
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one hc.2
      (show (1 / 2 : ℝ) ∈ Icc (f 1) (f 0) by norm_num [f])
    unfold f at ht
    split at ht <;> norm_num at ht

/-- The asymmetric hockey-stick tradeoff lower bound `max(0, 1 - δ - e^ε α)`. -/
noncomputable def epsDeltaTradeoff (ε δ t : ℝ) : ℝ :=
  max 0 (1 - δ - Real.exp ε * t)

/-- The symmetric Dong–Roth–Su `(ε, δ)`-DP tradeoff function
`f_{ε,δ}(α) = max(0, 1 - δ - e^ε α, e^{-ε}(1 - δ - α))`. -/
noncomputable def epsDeltaSymTradeoff (ε δ t : ℝ) : ℝ :=
  max (max 0 (1 - δ - Real.exp ε * t)) (Real.exp (-ε) * (1 - δ - t))

/-- `f`-Differential Privacy (Dong–Roth–Su 2022): for every adjacent pair `(x, y)` and
significance level `t ∈ [0, 1]`, `T(M y, M x)(t) ≥ f(t)`.

**Caution**: Does not enforce `IsProbabilityMeasure (M x)` or `IsValidTradeoff f`. For full
probability-guarded `f`-DP certificates, use `ProbFDP`. -/
def FDP (M : α → Measure β) (Adj : α → α → Prop) (f : ℝ → ℝ) : Prop :=
  ∀ x y, Adj x y → ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ tradeoffFn (M y) (M x) t

/-- Probability-guarded `f`-Differential Privacy with probability outputs and a valid tradeoff
function `IsValidTradeoff f`. -/
def ProbFDP (M : α → Measure β) (Adj : α → α → Prop) (f : ℝ → ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (M x)) ∧ IsValidTradeoff f ∧ FDP M Adj f

/-- Probability-guarded `f`-DP with a continuous tradeoff curve. -/
def ProbContinuousFDP (M : α → Measure β) (Adj : α → α → Prop) (f : ℝ → ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (M x)) ∧ IsContinuousTradeoff f ∧ FDP M Adj f

theorem ProbContinuousFDP.toProbFDP {M : α → Measure β} {Adj : α → α → Prop} {f : ℝ → ℝ}
    (h : ProbContinuousFDP M Adj f) : ProbFDP M Adj f :=
  ⟨h.1, h.2.1.1, h.2.2⟩

private lemma tradeoffSet_nonempty (P Q : Measure β) {t : ℝ} (ht : 0 ≤ t) :
    { r : ℝ | ∃ φ : β → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∫ x, φ x ∂P ≤ t ∧ r = 1 - ∫ x, φ x ∂Q }.Nonempty := by
  refine ⟨1, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · simpa using ht
  · simp

private lemma tradeoffSet_bddBelow (P Q : Measure β) [IsProbabilityMeasure Q] (t : ℝ) :
    BddBelow { r : ℝ | ∃ φ : β → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      ∫ x, φ x ∂P ≤ t ∧ r = 1 - ∫ x, φ x ∂Q } := by
  refine ⟨0, ?_⟩
  rintro r ⟨φ, hφm, hφ01, -, rfl⟩
  have hint : Integrable φ Q :=
    Integrable.of_bound hφm.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]; exact (hφ01 x).2)
  have hle : ∫ x, φ x ∂Q ≤ 1 := by
    calc
      ∫ x, φ x ∂Q ≤ ∫ _, (1 : ℝ) ∂Q := integral_mono hint (integrable_const 1) (fun x => (hφ01 x).2)
      _ = 1 := by simp
  linarith

/-- Monotonicity (antitonicity): increasing the allowed Type I error `t` can only decrease
the minimum Type II error `T(P, Q)(t)`. -/
theorem tradeoffFn_antitone (P Q : Measure β) [IsProbabilityMeasure Q]
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h : t₁ ≤ t₂) :
    tradeoffFn P Q t₂ ≤ tradeoffFn P Q t₁ := by
  unfold tradeoffFn
  refine csInf_le_csInf (tradeoffSet_bddBelow P Q t₂) (tradeoffSet_nonempty P Q ht₁) ?_
  rintro r ⟨φ, hφm, hφ01, hφP, rfl⟩
  exact ⟨φ, hφm, hφ01, hφP.trans h, rfl⟩

theorem tradeoffFn_nonneg (P Q : Measure β) [IsProbabilityMeasure Q] {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tradeoffFn P Q t := by
  unfold tradeoffFn
  refine le_csInf (tradeoffSet_nonempty P Q ht) ?_
  rintro r ⟨φ, hφm, hφ01, -, rfl⟩
  have hint : Integrable φ Q :=
    Integrable.of_bound hφm.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]; exact (hφ01 x).2)
  have hle : ∫ x, φ x ∂Q ≤ 1 := by
    calc
      ∫ x, φ x ∂Q ≤ ∫ _, (1 : ℝ) ∂Q := integral_mono hint (integrable_const 1) (fun x => (hφ01 x).2)
      _ = 1 := by simp
  linarith

theorem tradeoffFn_le_one (P Q : Measure β) [IsProbabilityMeasure Q] {t : ℝ} (ht : 0 ≤ t) :
    tradeoffFn P Q t ≤ 1 := by
  unfold tradeoffFn
  refine csInf_le (tradeoffSet_bddBelow P Q t) ?_
  exact ⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, by simpa using ht, by simp⟩

/-- Perfect indistinguishability: `T(P, P)(t) = 1 - t` for `t ∈ [0, 1]`. -/
theorem tradeoffFn_self (P : Measure β) [IsProbabilityMeasure P] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tradeoffFn P P t = 1 - t := by
  apply le_antisymm
  · unfold tradeoffFn
    refine csInf_le (tradeoffSet_bddBelow P P t) ?_
    refine ⟨fun _ => t, measurable_const, fun _ => ht, ?_, ?_⟩
    · simp
    · simp
  · unfold tradeoffFn
    refine le_csInf (tradeoffSet_nonempty P P ht.1) ?_
    rintro r ⟨φ, _, _, hφP, rfl⟩
    linarith

/-- Data processing inequality for tradeoff functions under deterministic measurable maps. -/
theorem tradeoffFn_le_map {γ : Type*} [MeasurableSpace γ]
    (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : β → γ} (hg : Measurable g) {t : ℝ} (ht : 0 ≤ t) :
    tradeoffFn P Q t ≤ tradeoffFn (P.map g) (Q.map g) t := by
  have : IsProbabilityMeasure (Q.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ]; simp⟩
  unfold tradeoffFn
  refine le_csInf (tradeoffSet_nonempty (P.map g) (Q.map g) ht) ?_
  rintro r ⟨ψ, hψm, hψ01, hψP, rfl⟩
  have h1 : ∫ x, ψ (g x) ∂P = ∫ y, ψ y ∂(P.map g) :=
    (integral_map hg.aemeasurable hψm.aestronglyMeasurable).symm
  have h2 : ∫ x, ψ (g x) ∂Q = ∫ y, ψ y ∂(Q.map g) :=
    (integral_map hg.aemeasurable hψm.aestronglyMeasurable).symm
  refine csInf_le (tradeoffSet_bddBelow P Q t) ?_
  exact ⟨ψ ∘ g, hψm.comp hg, fun x => hψ01 (g x), by simpa [Function.comp, h1] using hψP,
    by simp [Function.comp, h2]⟩

/-- Constant randomized test `φ ≡ t` yields `T(P, Q)(t) ≤ 1 - t` for probability measures. -/
theorem tradeoffFn_le_one_sub (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tradeoffFn P Q t ≤ 1 - t := by
  unfold tradeoffFn
  refine csInf_le (tradeoffSet_bddBelow P Q t) ?_
  exact ⟨fun _ => t, measurable_const, fun _ => ht, by simp, by simp⟩

/-- Convexity of the Neyman–Pearson tradeoff function on `[0, 1]`:
for any probability measures `P, Q`, `tradeoffFn P Q` is convex on `[0, 1]`. -/
theorem tradeoffFn_convexOn (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (tradeoffFn P Q) := by
  refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab => ?_⟩
  have hmem_comb : a * t₁ + b * t₂ ∈ Icc (0 : ℝ) 1 :=
    convex_Icc (0 : ℝ) 1 ht₁ ht₂ ha hb hab
  -- For any two feasible tests φ₁ (at t₁) and φ₂ (at t₂), a * φ₁ + b * φ₂ is feasible at a*t₁+b*t₂.
  have hpair : ∀ r₁ ∈ { r : ℝ | ∃ φ : β → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        ∫ x, φ x ∂P ≤ t₁ ∧ r = 1 - ∫ x, φ x ∂Q },
      ∀ r₂ ∈ { r : ℝ | ∃ φ : β → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        ∫ x, φ x ∂P ≤ t₂ ∧ r = 1 - ∫ x, φ x ∂Q },
      tradeoffFn P Q (a * t₁ + b * t₂) ≤ a * r₁ + b * r₂ := by
    rintro r₁ ⟨φ₁, hφ₁m, hφ₁01, hφ₁P, rfl⟩ r₂ ⟨φ₂, hφ₂m, hφ₂01, hφ₂P, rfl⟩
    let φ : β → ℝ := fun x => a * φ₁ x + b * φ₂ x
    have hφm : Measurable φ := (measurable_const.mul hφ₁m).add (measurable_const.mul hφ₂m)
    have hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => by
      dsimp only [φ]
      constructor
      · exact add_nonneg (mul_nonneg ha (hφ₁01 x).1) (mul_nonneg hb (hφ₂01 x).1)
      · calc a * φ₁ x + b * φ₂ x ≤ a * 1 + b * 1 := by
              gcongr
              · exact (hφ₁01 x).2
              · exact (hφ₂01 x).2
          _ = 1 := by linarith
    have hint1P : Integrable φ₁ P :=
      Integrable.of_bound hφ₁m.aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ₁01 x).1]; exact (hφ₁01 x).2)
    have hint2P : Integrable φ₂ P :=
      Integrable.of_bound hφ₂m.aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ₂01 x).1]; exact (hφ₂01 x).2)
    have hint1Q : Integrable φ₁ Q :=
      Integrable.of_bound hφ₁m.aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ₁01 x).1]; exact (hφ₁01 x).2)
    have hint2Q : Integrable φ₂ Q :=
      Integrable.of_bound hφ₂m.aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ₂01 x).1]; exact (hφ₂01 x).2)
    have hφP : ∫ x, φ x ∂P ≤ a * t₁ + b * t₂ := by
      dsimp only [φ]
      rw [integral_add (hint1P.const_mul a) (hint2P.const_mul b),
          integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hφ₁P ha) (mul_le_mul_of_nonneg_left hφ₂P hb)
    have hφQ : 1 - ∫ x, φ x ∂Q = a * (1 - ∫ x, φ₁ x ∂Q) + b * (1 - ∫ x, φ₂ x ∂Q) := by
      dsimp only [φ]
      rw [integral_add (hint1Q.const_mul a) (hint2Q.const_mul b),
          integral_const_mul, integral_const_mul]
      linear_combination -(1 : ℝ) * hab
    unfold tradeoffFn
    exact csInf_le (tradeoffSet_bddBelow P Q (a * t₁ + b * t₂))
      ⟨φ, hφm, hφ01, hφP, hφQ.symm⟩
  -- Take infimum over r₂ then r₁.
  have hstep1 : ∀ r₁ ∈ { r : ℝ | ∃ φ : β → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        ∫ x, φ x ∂P ≤ t₁ ∧ r = 1 - ∫ x, φ x ∂Q },
      tradeoffFn P Q (a * t₁ + b * t₂) ≤ a * r₁ + b * tradeoffFn P Q t₂ := by
    intro r₁ hr₁
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain ⟨r₂, hr₂⟩ := tradeoffSet_nonempty P Q ht₂.1
      simpa using hpair r₁ hr₁ r₂ hr₂
    · have hle : (tradeoffFn P Q (a * t₁ + b * t₂) - a * r₁) / b ≤ tradeoffFn P Q t₂ := by
        refine le_csInf (tradeoffSet_nonempty P Q ht₂.1) fun r₂ hr₂ => ?_
        rw [div_le_iff₀ hb_pos]
        linarith [hpair r₁ hr₁ r₂ hr₂]
      have := (div_le_iff₀ hb_pos).mp hle
      linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain ⟨r₁, hr₁⟩ := tradeoffSet_nonempty P Q ht₁.1
    simpa [smul_eq_mul] using hstep1 r₁ hr₁
  · have hle : (tradeoffFn P Q (a * t₁ + b * t₂) - b * tradeoffFn P Q t₂) / a ≤
        tradeoffFn P Q t₁ := by
      refine le_csInf (tradeoffSet_nonempty P Q ht₁.1) fun r₁ hr₁ => ?_
      rw [div_le_iff₀ ha_pos]
      linarith [hstep1 r₁ hr₁]
    have := (div_le_iff₀ ha_pos).mp hle
    simpa [smul_eq_mul] using (by linarith : tradeoffFn P Q (a * t₁ + b * t₂) ≤
      a * tradeoffFn P Q t₁ + b * tradeoffFn P Q t₂)

/-- Every Neyman–Pearson tradeoff function between probability measures is a valid tradeoff
function (`IsValidTradeoff`). -/
theorem isValidTradeoff_tradeoffFn (P Q : Measure β) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : IsValidTradeoff (tradeoffFn P Q) :=
  ⟨fun _ ht₁ _ _ h => tradeoffFn_antitone P Q ht₁.1 h,
   tradeoffFn_convexOn P Q,
   fun _ ht => ⟨tradeoffFn_nonneg P Q ht.1, tradeoffFn_le_one_sub P Q ht⟩⟩

/-- **Markov-kernel data processing for tradeoff functions**: randomized post-processing
`K : β → Measure γ` (with probability outputs) cannot decrease the tradeoff function. -/
theorem tradeoffFn_le_bind {γ : Type*} [MeasurableSpace γ]
    (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {K : β → Measure γ} (hK : Measurable K) [∀ b, IsProbabilityMeasure (K b)]
    {t : ℝ} (ht : 0 ≤ t) :
    tradeoffFn P Q t ≤ tradeoffFn (P.bind K) (Q.bind K) t := by
  have : IsProbabilityMeasure (P.bind K) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]; simp⟩
  have : IsProbabilityMeasure (Q.bind K) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]; simp⟩
  unfold tradeoffFn
  refine le_csInf (tradeoffSet_nonempty (P.bind K) (Q.bind K) ht) ?_
  rintro r ⟨ψ, hψm, hψ01, hψP, rfl⟩
  let φ : β → ℝ := fun b => (∫⁻ c, ENNReal.ofReal (ψ c) ∂(K b)).toReal
  have hφm : Measurable φ :=
    ((Measure.measurable_lintegral hψm.ennreal_ofReal).comp hK).ennreal_toReal
  have hlint_le1 : ∀ b, ∫⁻ c, ENNReal.ofReal (ψ c) ∂(K b) ≤ 1 := fun b => by
    calc
      ∫⁻ c, ENNReal.ofReal (ψ c) ∂(K b)
        ≤ ∫⁻ _c, (1 : ℝ≥0∞) ∂(K b) := lintegral_mono fun c => ENNReal.ofReal_le_one.mpr (hψ01 c).2
      _ = 1 := by simp
  have hφ01 : ∀ b, 0 ≤ φ b ∧ φ b ≤ 1 := fun b => by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hlint_le1 b))
      ENNReal.one_ne_top).mpr (hlint_le1 b) |>.trans_eq ENNReal.toReal_one
  have hint_eq : ∀ (μ : Measure β) [IsProbabilityMeasure μ],
      ∫ b, φ b ∂μ = ∫ c, ψ c ∂(μ.bind K) := by
    intro μ _
    have : IsProbabilityMeasure (μ.bind K) :=
      ⟨by rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]; simp⟩
    have hint_φ : Integrable φ μ :=
      Integrable.of_bound hφm.aestronglyMeasurable 1
        (ae_of_all _ fun b => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 b).1]; exact (hφ01 b).2)
    have hint_ψ : Integrable ψ (μ.bind K) :=
      Integrable.of_bound hψm.aestronglyMeasurable 1
        (ae_of_all _ fun c => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ01 c).1]; exact (hψ01 c).2)
    have hof : ENNReal.ofReal (∫ b, φ b ∂μ) = ENNReal.ofReal (∫ c, ψ c ∂(μ.bind K)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_φ (ae_of_all _ fun b => (hφ01 b).1),
          ofReal_integral_eq_lintegral_ofReal hint_ψ (ae_of_all _ fun c => (hψ01 c).1),
          Measure.lintegral_bind hK.aemeasurable hψm.ennreal_ofReal.aemeasurable]
      refine lintegral_congr fun b => ?_
      exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hlint_le1 b))
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun b => (hφ01 b).1)
      (integral_nonneg fun c => (hψ01 c).1)).mp hof
  refine csInf_le (tradeoffSet_bddBelow P Q t) ?_
  exact ⟨φ, hφm, hφ01, by rwa [hint_eq P], by rw [hint_eq Q]⟩

/-- **Convex-combination / mixture lower bound for tradeoff functions**:
if `f` is antitone and convex on `[0, 1]` and lower-bounds both `T(P₁, Q₁)` and `T(P₂, Q₂)`,
then `f` lower-bounds the tradeoff function of any mixture
`w • P₁ + (1 - w) • P₂` vs `w • Q₁ + (1 - w) • Q₂` for `w ∈ [0, 1]`. -/
theorem tradeoffFn_convex_comb_ge
    (P₁ Q₁ P₂ Q₂ : Measure β)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    {f : ℝ → ℝ} (hanti : AntitoneOn f (Icc (0 : ℝ) 1)) (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ tradeoffFn P₁ Q₁ t)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ tradeoffFn P₂ Q₂ t)
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f t ≤ tradeoffFn (ENNReal.ofReal w • P₁ + ENNReal.ofReal (1 - w) • P₂)
      (ENNReal.ofReal w • Q₁ + ENNReal.ofReal (1 - w) • Q₂) t := by
  have hw0 : 0 ≤ w := hw.1
  have h1w0 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  let P : Measure β := ENNReal.ofReal w • P₁ + ENNReal.ofReal (1 - w) • P₂
  let Q : Measure β := ENNReal.ofReal w • Q₁ + ENNReal.ofReal (1 - w) • Q₂
  unfold tradeoffFn
  refine le_csInf (tradeoffSet_nonempty P Q ht.1) ?_
  rintro r ⟨φ, hφm, hφ01, hφP, rfl⟩
  have hint : ∀ (μ : Measure β) [IsProbabilityMeasure μ], Integrable φ μ := fun μ _ =>
    Integrable.of_bound hφm.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]; exact (hφ01 x).2)
  have hint_mix : ∀ (μ₁ μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      ∫ x, φ x ∂(ENNReal.ofReal w • μ₁ + ENNReal.ofReal (1 - w) • μ₂) =
        w * ∫ x, φ x ∂μ₁ + (1 - w) * ∫ x, φ x ∂μ₂ := by
    intro μ₁ μ₂ _ _
    have : IsFiniteMeasure (ENNReal.ofReal w • μ₁) := ⟨by simp⟩
    have : IsFiniteMeasure (ENNReal.ofReal (1 - w) • μ₂) := ⟨by simp⟩
    have h1i : Integrable φ (ENNReal.ofReal w • μ₁) := (hint μ₁).smul_measure ENNReal.ofReal_ne_top
    have h2i : Integrable φ (ENNReal.ofReal (1 - w) • μ₂) :=
      (hint μ₂).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h1i h2i, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal h1w0, smul_eq_mul, smul_eq_mul]
  let t₁ : ℝ := ∫ x, φ x ∂P₁
  let t₂ : ℝ := ∫ x, φ x ∂P₂
  have ht1_mem : t₁ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun x => (hφ01 x).1, ?_⟩
    calc t₁ ≤ ∫ _, (1 : ℝ) ∂P₁ := integral_mono (hint P₁) (integrable_const 1) fun x => (hφ01 x).2
      _ = 1 := by simp
  have ht2_mem : t₂ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun x => (hφ01 x).1, ?_⟩
    calc t₂ ≤ ∫ _, (1 : ℝ) ∂P₂ := integral_mono (hint P₂) (integrable_const 1) fun x => (hφ01 x).2
      _ = 1 := by simp
  have hcomb_mem : w * t₁ + (1 - w) * t₂ ∈ Icc (0 : ℝ) 1 :=
    convex_Icc (0 : ℝ) 1 ht1_mem ht2_mem hw0 h1w0 (by ring)
  have hcomb_le : w * t₁ + (1 - w) * t₂ ≤ t := by
    simpa [P, hint_mix P₁ P₂, t₁, t₂] using hφP
  have hq1 : f t₁ ≤ 1 - ∫ x, φ x ∂Q₁ :=
    (h₁ t₁ ht1_mem).trans (csInf_le (tradeoffSet_bddBelow P₁ Q₁ t₁) ⟨φ, hφm, hφ01, le_rfl, rfl⟩)
  have hq2 : f t₂ ≤ 1 - ∫ x, φ x ∂Q₂ :=
    (h₂ t₂ ht2_mem).trans (csInf_le (tradeoffSet_bddBelow P₂ Q₂ t₂) ⟨φ, hφm, hφ01, le_rfl, rfl⟩)
  have hQ_eq : 1 - ∫ x, φ x ∂Q = w * (1 - ∫ x, φ x ∂Q₁) + (1 - w) * (1 - ∫ x, φ x ∂Q₂) := by
    dsimp only [Q]
    rw [hint_mix Q₁ Q₂]
    ring
  rw [hQ_eq]
  calc
    f t ≤ f (w * t₁ + (1 - w) * t₂) := hanti hcomb_mem ht hcomb_le
    _ ≤ w * f t₁ + (1 - w) * f t₂ := by
        simpa [smul_eq_mul] using hconv.2 ht1_mem ht2_mem hw0 h1w0 (by ring)
    _ ≤ w * (1 - ∫ x, φ x ∂Q₁) + (1 - w) * (1 - ∫ x, φ x ∂Q₂) :=
        add_le_add (mul_le_mul_of_nonneg_left hq1 hw0) (mul_le_mul_of_nonneg_left hq2 h1w0)

/-- **Exact pairwise characterization**: for probability measures `P, Q` and `δ ≥ 0`,
`Q(E) ≤ e^ε P(E) + δ` for all measurable `E` if and only if
`T(P, Q)(t) ≥ max(0, 1 - δ - e^ε t)` for all `t ∈ [0, 1]`. -/
theorem approxDP_pair_iff_tradeoffFn (P Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ s, MeasurableSet s → Q s ≤ ENNReal.ofReal (Real.exp ε) * P s + ENNReal.ofReal δ) ↔
      (∀ t ∈ Icc (0 : ℝ) 1, epsDeltaTradeoff ε δ t ≤ tradeoffFn P Q t) := by
  constructor
  · intro h t ht
    unfold epsDeltaTradeoff
    refine max_le (tradeoffFn_nonneg P Q ht.1) ?_
    unfold tradeoffFn
    refine le_csInf (tradeoffSet_nonempty P Q ht.1) ?_
    rintro r ⟨φ, hφm, hφ01, hφP, rfl⟩
    have hQ := integral_le_of_approxDP_pair hδ h hφm (fun x => (hφ01 x).1) (fun x => (hφ01 x).2)
    have hexp : Real.exp ε * ∫ x, φ x ∂P ≤ Real.exp ε * t :=
      mul_le_mul_of_nonneg_left hφP (Real.exp_nonneg ε)
    linarith
  · intro h s hs
    let φ : β → ℝ := s.indicator (fun _ => (1 : ℝ))
    have hφm : Measurable φ := measurable_const.indicator hs
    have hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := by
      intro x
      by_cases hx : x ∈ s <;> simp [φ, hx]
    have hφP : ∫ x, φ x ∂P = (P s).toReal := by
      simp [φ, integral_indicator hs, measureReal_def]
    have hφQ : ∫ x, φ x ∂Q = (Q s).toReal := by
      simp [φ, integral_indicator hs, measureReal_def]
    have ht : (P s).toReal ∈ Icc (0 : ℝ) 1 := by
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      have hle : P s ≤ 1 := (measure_mono (subset_univ s)).trans_eq measure_univ
      exact (ENNReal.toReal_le_toReal (measure_ne_top P s) ENNReal.one_ne_top).mpr hle |>.trans_eq
        ENNReal.toReal_one
    have hT := h (P s).toReal ht
    have hmem : 1 - (Q s).toReal ∈
        { r : ℝ | ∃ ψ : β → ℝ, Measurable ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
          ∫ x, ψ x ∂P ≤ (P s).toReal ∧ r = 1 - ∫ x, ψ x ∂Q } :=
      ⟨φ, hφm, hφ01, le_of_eq hφP, by rw [hφQ]⟩
    have hle1 : tradeoffFn P Q (P s).toReal ≤ 1 - (Q s).toReal :=
      csInf_le (tradeoffSet_bddBelow P Q (P s).toReal) hmem
    have hle2 : 1 - δ - Real.exp ε * (P s).toReal ≤ 1 - (Q s).toReal :=
      (le_max_right 0 _).trans (hT.trans hle1)
    have hreal : (Q s).toReal ≤ Real.exp ε * (P s).toReal + δ := by linarith
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_toReal (measure_ne_top Q s),
        ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg ε) ENNReal.toReal_nonneg) hδ,
        ENNReal.ofReal_mul (Real.exp_nonneg ε),
        ENNReal.ofReal_toReal (measure_ne_top P s)] at hof
    exact hof

/-- Exact `(ε, δ)`-DP ↔ `f`-DP characterization with `epsDeltaTradeoff`. -/
theorem approxDP_iff_fdp {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {ε δ : ℝ} (hδ : 0 ≤ δ) :
    ApproxDP M Adj ε δ ↔ FDP M Adj (epsDeltaTradeoff ε δ) := by
  constructor
  · intro h x y hxy
    exact (approxDP_pair_iff_tradeoffFn (M y) (M x) hδ).mp (h x y hxy)
  · intro h x y hxy
    exact (approxDP_pair_iff_tradeoffFn (M y) (M x) hδ).mpr (h x y hxy)

/-- Exact Dong–Roth–Su `(ε, δ)`-DP ↔ symmetric `f_{ε,δ}`-DP characterization for symmetric
adjacency relations `Adj`. -/
theorem approxDP_iff_sym_fdp {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} (hsymm : ∀ x y, Adj x y → Adj y x) {ε δ : ℝ} (hδ : 0 ≤ δ) :
    ApproxDP M Adj ε δ ↔ FDP M Adj (epsDeltaSymTradeoff ε δ) := by
  constructor
  · intro h x y hxy t ht
    unfold epsDeltaSymTradeoff
    refine max_le ((approxDP_iff_fdp hδ).mp h x y hxy t ht) ?_
    unfold tradeoffFn
    refine le_csInf (tradeoffSet_nonempty (M y) (M x) ht.1) ?_
    rintro r ⟨φ, hφm, hφ01, hφP, rfl⟩
    let ψ : β → ℝ := fun z => 1 - φ z
    have hψm : Measurable ψ := measurable_const.sub hφm
    have hψ0 : ∀ z, 0 ≤ ψ z := fun z => by dsimp [ψ]; linarith [(hφ01 z).2]
    have hψ1 : ∀ z, ψ z ≤ 1 := fun z => by dsimp [ψ]; linarith [(hφ01 z).1]
    have hint_φy : Integrable φ (M y) :=
      Integrable.of_bound hφm.aestronglyMeasurable 1
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 z).1]; exact (hφ01 z).2)
    have hint_φx : Integrable φ (M x) :=
      Integrable.of_bound hφm.aestronglyMeasurable 1
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 z).1]; exact (hφ01 z).2)
    have hψy : ∫ z, ψ z ∂(M y) = 1 - ∫ z, φ z ∂(M y) := by
      dsimp [ψ]
      rw [integral_sub (integrable_const 1) hint_φy]
      simp
    have hψx : ∫ z, ψ z ∂(M x) = 1 - ∫ z, φ z ∂(M x) := by
      dsimp [ψ]
      rw [integral_sub (integrable_const 1) hint_φx]
      simp
    have hdp := integral_le_of_approxDP_pair hδ (h y x (hsymm x y hxy)) hψm hψ0 hψ1
    rw [hψy, hψx] at hdp
    have hstep : 1 - δ - t ≤ Real.exp ε * (1 - ∫ z, φ z ∂(M x)) := by linarith
    calc
      Real.exp (-ε) * (1 - δ - t)
        ≤ Real.exp (-ε) * (Real.exp ε * (1 - ∫ z, φ z ∂(M x))) :=
          mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg (-ε))
      _ = (Real.exp (-ε) * Real.exp ε) * (1 - ∫ z, φ z ∂(M x)) := by ring
      _ = 1 - ∫ z, φ z ∂(M x) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · intro h
    rw [approxDP_iff_fdp hδ]
    intro x y hxy t ht
    exact (le_max_left _ _).trans (h x y hxy t ht)

end FDP

/-! ### Rényi Divergence, RDP, and zCDP -/

section RenyiZCDP

variable {α β : Type*} [MeasurableSpace β]

open scoped Classical in
/-- Measure-theoretic Rényi divergence of order `r > 1` between measures `μ` and `ν`,
defined as `(r - 1)⁻¹ * log (∫ (dμ/dν)^r dν)` when `μ ≪ ν` and the integral is finite,
and `∞` otherwise.

**Caution**: Outside its domain `r ≤ 1`, `renyiDiv` returns the dummy value `0`. Do NOT use
`renyiDiv` directly at `r ≤ 1`; `RDP` and `ZCDP` explicitly enforce `1 < r`. Furthermore,
Rényi divergence is intended for probability measures (`IsProbabilityMeasure`); scaling
non-probability measures by a constant `c < 1` artificially lowers the moment integral. -/
noncomputable def renyiDiv (r : ℝ) (μ ν : Measure β) : ℝ≥0∞ :=
  if 1 < r then
    if μ ≪ ν then
      let I := ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν
      if I = ⊤ then ⊤ else ENNReal.ofReal ((r - 1)⁻¹ * Real.log I.toReal)
    else ⊤
  else 0

lemma renyiDiv_of_ac {r : ℝ} (hr : 1 < r) {μ ν : Measure β} (hμν : μ ≪ ν)
    (hI : ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν ≠ ⊤) :
    renyiDiv r μ ν =
      ENNReal.ofReal ((r - 1)⁻¹ * Real.log (∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν).toReal) := by
  simp [renyiDiv, hr, hμν, hI]

lemma renyiDiv_of_not_ac {r : ℝ} (hr : 1 < r) {μ ν : Measure β} (h : ¬ μ ≪ ν) :
    renyiDiv r μ ν = ⊤ := by
  simp [renyiDiv, hr, h]

@[simp]
lemma renyiDiv_self (r : ℝ) (μ : Measure β) [IsProbabilityMeasure μ] :
    renyiDiv r μ μ = 0 := by
  by_cases hr : 1 < r
  · have hI : ∫⁻ x, (μ.rnDeriv μ x) ^ r ∂μ = 1 := by
      have hae : (fun x => (μ.rnDeriv μ x) ^ r) =ᵐ[μ] fun _ => (1 : ℝ≥0∞) := by
        filter_upwards [μ.rnDeriv_self] with x hx
        simp [hx]
      rw [lintegral_congr_ae hae]
      simp
    rw [renyiDiv_of_ac hr Measure.AbsolutelyContinuous.rfl (by simp [hI]), hI]
    simp
  · simp [renyiDiv, hr]

open scoped Classical in
/-- Discrete Rényi divergence formula for `PMF`s on a `Fintype` (or general `tsum` form). -/
noncomputable def renyiDivPMF (r : ℝ) (p q : PMF β) : ℝ≥0∞ :=
  if 1 < r then
    if ∀ b, q b = 0 → p b = 0 then
      let I := ∑' b, (p b / q b) ^ r * q b
      if I = ⊤ then ⊤ else ENNReal.ofReal ((r - 1)⁻¹ * Real.log I.toReal)
    else ⊤
  else 0

/-- Lebesgue integral against `p.toMeasure` equals the `tsum` weighted by `p`. -/
lemma lintegral_pmf_toMeasure [DiscreteMeasurableSpace β] (p : PMF β) (f : β → ℝ≥0∞) :
    ∫⁻ x, f x ∂p.toMeasure = ∑' x, f x * p x := by
  rw [← p.restrict_toMeasure_support,
      lintegral_countable f p.support_countable]
  have h1 :
      (∑' x : p.support, f x * p.toMeasure {(x : β)}) = ∑' x : p.support, f x * p x := by
    refine tsum_congr fun x => ?_
    rw [p.toMeasure_apply_singleton x (measurableSet_singleton _)]
  rw [h1]
  refine tsum_subtype_eq_of_support_subset (f := fun x : β => f x * p x) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx
  exact (p.mem_support_iff x).mpr hx.2

/-- Measure-theoretic `renyiDiv` on `PMF.toMeasure` agrees identically with `renyiDivPMF`
on discrete measurable spaces (`DiscreteMeasurableSpace β`). -/
theorem renyiDiv_pmf_eq [DiscreteMeasurableSpace β] (r : ℝ) (p q : PMF β) :
    renyiDiv r p.toMeasure q.toMeasure = renyiDivPMF r p q := by
  by_cases hr : 1 < r
  · have hac_iff : p.toMeasure ≪ q.toMeasure ↔ ∀ b, q b = 0 → p b = 0 := by
      constructor
      · intro h b hb
        have hq0 : q.toMeasure {b} = 0 := by simp [PMF.toMeasure_apply_singleton, hb]
        have hp0 := h hq0
        simpa [PMF.toMeasure_apply_singleton] using hp0
      · intro h s hs
        rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete] at hs ⊢
        rw [tsum_eq_zero_iff] at hs ⊢
        intro b
        have hb := hs b
        by_cases hbs : b ∈ s
        · simp only [Set.indicator_of_mem hbs] at hb ⊢
          exact h b hb
        · simp [Set.indicator_of_notMem hbs]
    by_cases hac : ∀ b, q b = 0 → p b = 0
    · have hμν : p.toMeasure ≪ q.toMeasure := hac_iff.mpr hac
      have hwd : p.toMeasure = q.toMeasure.withDensity (fun b => p b / q b) := by
        ext s hs
        rw [withDensity_apply _ hs, PMF.toMeasure_apply _ hs,
            ← lintegral_indicator hs, lintegral_pmf_toMeasure]
        refine tsum_congr fun b => ?_
        by_cases hbs : b ∈ s
        · simp only [Set.indicator_of_mem hbs]
          by_cases hq0 : q b = 0
          · simp [hq0, hac b hq0]
          · exact (ENNReal.div_mul_cancel hq0 (q.apply_ne_top b)).symm
        · simp [Set.indicator_of_notMem hbs]
      have hrn : (p.toMeasure).rnDeriv q.toMeasure =ᵐ[q.toMeasure] fun b => p b / q b := by
        rw [hwd]
        exact Measure.rnDeriv_withDensity q.toMeasure (Measurable.of_discrete)
      have hI :
          ∫⁻ x, ((p.toMeasure).rnDeriv q.toMeasure x) ^ r ∂q.toMeasure =
            ∑' b, (p b / q b) ^ r * q b := by
        calc
          ∫⁻ x, ((p.toMeasure).rnDeriv q.toMeasure x) ^ r ∂q.toMeasure
            = ∫⁻ x, (p x / q x) ^ r ∂q.toMeasure :=
              lintegral_congr_ae (hrn.mono fun x hx => by simp [hx])
          _ = ∑' b, (p b / q b) ^ r * q b := lintegral_pmf_toMeasure q _
      simp only [renyiDiv, renyiDivPMF, hr, ↓reduceIte, hμν, hI]
      rw [ite_eq_left hac]
    · have hnot : ¬ p.toMeasure ≪ q.toMeasure := fun h => hac (hac_iff.mp h)
      simp only [renyiDiv, renyiDivPMF, hr, ↓reduceIte, hnot]
      rw [ite_eq_right hac]
  · simp only [renyiDiv, renyiDivPMF, hr, ↓reduceIte]

/-- `(r, ε)`-Rényi Differential Privacy (Mironov 2017): requires order `1 < r` and
`D_r(M(x) ‖ M(y)) ≤ ε` for every adjacent pair `(x, y)`.

**Caution**: `ENNReal.ofReal ε` clamps negative `ε` to `0`, and this raw predicate does not
enforce `IsProbabilityMeasure (M x)` (scaling non-probability measures can distort Rényi
divergences). For probability-guarded certificates with `0 ≤ ε`, use `ProbRDP`. -/
def RDP (M : α → Measure β) (Adj : α → α → Prop) (r ε : ℝ) : Prop :=
  1 < r ∧ ∀ x y, Adj x y → renyiDiv r (M x) (M y) ≤ ENNReal.ofReal ε

/-- `ρ`-Zero-Concentrated Differential Privacy (Bun–Steinke 2016):
for every adjacent pair `(x, y)` and every Rényi order `r > 1`, `D_r(M(x) ‖ M(y)) ≤ r * ρ`.

**Caution**: `ENNReal.ofReal (r * ρ)` clamps negative `ρ` to `0`, and this raw predicate does
not enforce `IsProbabilityMeasure (M x)`. For probability-guarded certificates with `0 ≤ ρ`,
use `ProbZCDP`. -/
def ZCDP (M : α → Measure β) (Adj : α → α → Prop) (ρ : ℝ) : Prop :=
  ∀ x y, Adj x y → ∀ r : ℝ, 1 < r → renyiDiv r (M x) (M y) ≤ ENNReal.ofReal (r * ρ)

/-- Probability-guarded `(r, ε)`-RDP with `0 ≤ ε` and probability-measure outputs. -/
def ProbRDP (M : α → Measure β) (Adj : α → α → Prop) (r ε : ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (M x)) ∧ 0 ≤ ε ∧ RDP M Adj r ε

/-- Probability-guarded `ρ`-zCDP with `0 ≤ ρ` and probability-measure outputs. -/
def ProbZCDP (M : α → Measure β) (Adj : α → α → Prop) (ρ : ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (M x)) ∧ 0 ≤ ρ ∧ ZCDP M Adj ρ

theorem zcdp_iff_forall_rdp {M : α → Measure β} {Adj : α → α → Prop} {ρ : ℝ} :
    ZCDP M Adj ρ ↔ ∀ r : ℝ, 1 < r → RDP M Adj r (r * ρ) := by
  constructor
  · intro h r hr; exact ⟨hr, fun x y hxy => h x y hxy r hr⟩
  · intro h x y hxy r hr; exact (h r hr).2 x y hxy

end RenyiZCDP

end DPTheory
