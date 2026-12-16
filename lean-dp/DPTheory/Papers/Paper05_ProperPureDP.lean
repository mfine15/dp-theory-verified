/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.ProductMeasure
meta import Lean.Util.CollectAxioms

/-!
# Paper 5: Proper vs. Improper Pure-DP PAC Learning — The Universal Double-Logarithmic Floor

This file formalizes the proper-vs-improper pure-DP PAC learning theory of **Open Problem #05**
(`sources/prob05_book.tex`, Sections 2, 3.1, 3.2, and parts of Appendix A and Table 1) on top of
the audited `DPTheory` stack:

1. **PAC Learning & Fractional Cover Bridge (§2, Proposition 2.1(2) lower-bound reduction)**:
   Finitely supported distributions `FinDist`, error balls `errorBall`, i.i.d. sample distributions
   `sampleMeasure` (with exact finite-sum evaluation `lintegral_sampleMeasure_of_measurableSingleton`
   requiring no measurability on the learner), pure-DP PAC learners `IsPureDPPACLearner` /
   `IsProperPureDPPACLearner` directly on `DPTheory.PureDP` and `DPTheory.HammingAdj`, and the
   reduction to fractional covers `IsPureDPPACLearner.to_fracCover` via
   `DPTheory.PureDP.event_lower_bound_avg`.
2. **Boolean-Cube Walsh–Fourier Orthogonality, Parseval, and Dual-VC Bounds (§3.1, Lemma 3.3 &
   Appendix A, Theorem A.1 for `α < 1/4`)**:
   Walsh characters `walshChar` on `Fin m → Bool`, exact orthogonality (`walshChar_orthogonality`),
   dual orthogonality (`walshChar_dual_orthogonality`), exact Parseval's identity
   (`parseval_boolCube`), the direct Rademacher–Parseval dual-VC bound (`parseval_dual_vc_bound`),
   and the sharpened `α < 1/4` exact-constant bound (`sharp_dual_vc_bound_lt_quarter`).
3. **Pairwise Column Separation, Probabilistic Sauer–Shelah Packing, and Primal VC Bound
   (§3.1, Lemma 3.1, Theorem 3.2, Eq. (1))**:
   `pairwise_column_separation`, `dual_vc_packing_bound` (combining `Measure.pi` with Mathlib's
   Sauer–Shelah lemma to achieve leading coefficient `1` on `ln(1 / δ)`), `primal_vc_bound` via
   binary entropy `binEntNat`, and `dual_vc_packing_bound_class` (the `|C|` half of Theorem 3.2).
4. **Universal Double-Logarithmic Floor, Complete Infinite-Class Dichotomy, and Countable-Hypothesis
   Impossibility (§3.2, Theorem 3.4(1)–(2) & Proposition 3.5; Appendix A, Corollary A.2(1) for
   `α < 1/4`)**:
   `universal_double_log_floor_domain`, `universal_double_log_floor_domain_lt_quarter`,
   `universal_double_log_floor_cover` (exact paper constant `C̃_α` and leading constant `1` on
   `ln ln |C|`), `universal_double_log_floor_cover_lt_quarter`, `universal_double_log_floor_cover_set`,
   `universal_double_log_floor_pureDP`, `IsFracCover.finite`, `proper_pureDP_implies_finite`,
   `finite_admits_proper_pureDP` (achieving the optimal `⌈ln(|C|/β) / (α(1 - e^{-ε/2}))⌉` rate),
   `infinite_class_dichotomy` (without `[Nonempty X]`), and `countable_hypothesis_impossible`
   (without any side condition on `H`, via `measurableSingletonClass_of_countable`).
5. **Proper-vs-Improper Separation Witness (`POINT_N`, `POINT X`, & `POINT_ℕ`, §1, §3, Table 1)**:
   `point_proper_pureDP_lower_bound` (`Ω(log N / ε)`), `point_improper_pureDP_upper_bound_any`
   (constructive `O_{α,β,ε}(1)` improper learner over an arbitrary discrete domain `X` via
   `Measure.infinitePi` and `DPTheory.expMechPMF`, including `POINT ℕ`),
   `point_improper_pureDP_upper_bound` (specialization to `POINT (Fin N)`),
   `proper_vs_improper_separation` (with explicit `Ω(log N / ε)` vs. `O(1)` rate),
   `point_nat_not_properly_learnable`, and `point_nat_separation` (both halves on `POINT ℕ`).

## Scope and Deviations from `sources/prob05_book.tex`

**Not formalized in this file:**
- `Cov`, `PRDim`, and `DRDim` as infimum definitions; Proposition 2.1(1), (3), (4), and the
  upper-bound direction of Proposition 2.1(2). Instead, all fractional-cover theorems hold for every
  feasible pair `(μ, δ)` satisfying `IsFracCover`, which directly implies the infimum bounds.
- Theorem 3.4(3) (leading-order sharpness via `C_N = POINT_N ∪ H_1`), Theorem 3.6 (uniform
  `(2 + o(1))` proper derandomization), and Theorem 3.7 (accuracy-threshold phase transition).
- All of Section 4 (complemented forests, high-girth expanders, and locality barriers).
- Appendix A Theorem A.1 for `α ≥ 1/4` (`κ(α) = 3 / (4 (1 - 2α)²)`), Corollary A.2(2), and
  Appendices B–E.

**Constant deviations from `sources/prob05_book.tex`:**
- **Theorem 3.2 (`dual_vc_packing_bound` & `dual_vc_packing_bound_class`):** Because we use the
  probabilistic Sauer–Shelah method instead of Haussler's packing lemma, we prove
  `ln |F| ≤ d* · (k' + ln(2k' + 4 ln 2 + 2) + ln 2 + 1)` and
  `ln |C| ≤ d · d* · (k' + ln(2k' + 4 ln 2 + 2) + ln 2 + 2)` where `k' = ln(1 / δ)`. This restores
  the exact leading coefficient `1` on `k'`, leaving an extra `ln(2k' + 4 ln 2 + 2) - (1 + ln 2)`
  term relative to the paper's `d* · (k' + 2 + 2 ln 2)` and `d · d* · (k' + 3 + 2 ln 2)`.
- **Theorem 3.4(1) floors (`universal_double_log_floor_domain`, `universal_double_log_floor_cover`,
  `universal_double_log_floor_pureDP`):** Using the coefficient-1 packing bound removes the
  asymptotic `ln 2` penalty completely and achieves the paper's exact constant
  `C̃_α = ln(1 / ((1 - 2α)² (ln 2 - binEntNat α)))`. The inner log arguments are
  `L_X + ln(2 L_X + 4 ln 2 + 2) + ln 2 + 1` (vs. the paper's `L_X + 2 + 2 ln 2`) and
  `L + (ln(2 L + 4 ln 2 + 2) + ln 2 + 2) / 2` (vs. the paper's `L + 2.2`), which agree with the
  paper's lower bounds up to `o(1)` as `|F|, |C| → ∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace DPTheory.Paper05

/-! ### Section 1: Finitely Supported Distributions, Error Balls, and Pure-DP PAC Learning -/

section PACDefinitions

/-- A finitely supported probability distribution on a domain `X`. -/
structure FinDist (X : Type*) where
  /-- Finite support set containing all points of positive probability. -/
  supp : Finset X
  /-- Pointwise probability mass function. -/
  weight : X → ℝ
  /-- All weights are nonnegative. -/
  weight_nonneg : ∀ x, 0 ≤ weight x
  /-- Weights vanish outside `supp`. -/
  weight_eq_zero_of_notMem : ∀ x, x ∉ supp → weight x = 0
  /-- Total probability mass equals `1`. -/
  sum_weight : ∑ x ∈ supp, weight x = 1

namespace FinDist

/-- Point-mass (Dirac) distribution at `x₀ : X`. -/
noncomputable def dirac {X : Type*} [DecidableEq X] (x₀ : X) : FinDist X where
  supp := {x₀}
  weight := fun x => if x = x₀ then 1 else 0
  weight_nonneg := fun x => by split_ifs <;> positivity
  weight_eq_zero_of_notMem := fun x hx => by
    simp only [Finset.mem_singleton] at hx
    simp [hx]
  sum_weight := by simp

/-- Equal-weight two-point distribution `½ δ_{x₁} + ½ δ_{x₂}` for `x₁ ≠ x₂`. -/
noncomputable def twoPoint {X : Type*} [DecidableEq X] (x₁ x₂ : X) (hne : x₁ ≠ x₂) : FinDist X where
  supp := {x₁, x₂}
  weight := fun x => if x = x₁ ∨ x = x₂ then (1 / 2 : ℝ) else 0
  weight_nonneg := fun x => by split_ifs <;> positivity
  weight_eq_zero_of_notMem := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2]
  sum_weight := by
    rw [Finset.sum_pair hne]
    norm_num

/-- Uniform distribution on a nonempty finite set `S : Finset X`. -/
noncomputable def uniform {X : Type*} [DecidableEq X] (S : Finset X) (hS : S.Nonempty) :
    FinDist X where
  supp := S
  weight := fun x => if x ∈ S then (S.card : ℝ)⁻¹ else 0
  weight_nonneg := fun x => by split_ifs <;> positivity
  weight_eq_zero_of_notMem := fun x hx => by simp [hx]
  sum_weight := by
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
    calc
      ∑ x ∈ S, (if x ∈ S then (S.card : ℝ)⁻¹ else 0)
        = ∑ _x ∈ S, (S.card : ℝ)⁻¹ := Finset.sum_congr rfl fun x hx => by simp [hx]
      _ = (S.card : ℝ) * (S.card : ℝ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ hpos

end FinDist

/-- True classification error `Pr_{x ~ D}[h(x) ≠ c(x)]` of hypothesis `h` against concept `c`. -/
noncomputable def trueErr {X : Type*} (D : FinDist X) (c h : X → Bool) : ℝ :=
  ∑ x ∈ D.supp, D.weight x * if h x ≠ c x then 1 else 0

lemma trueErr_nonneg {X : Type*} (D : FinDist X) (c h : X → Bool) :
    0 ≤ trueErr D c h := by
  unfold trueErr
  refine Finset.sum_nonneg fun x _ => mul_nonneg (D.weight_nonneg x) ?_
  split_ifs <;> norm_num

lemma trueErr_le_one {X : Type*} (D : FinDist X) (c h : X → Bool) :
    trueErr D c h ≤ 1 := by
  unfold trueErr
  calc
    ∑ x ∈ D.supp, D.weight x * (if h x ≠ c x then (1 : ℝ) else 0)
      ≤ ∑ x ∈ D.supp, D.weight x * 1 := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (D.weight_nonneg x)
        split_ifs <;> norm_num
    _ = ∑ x ∈ D.supp, D.weight x := by simp
    _ = 1 := D.sum_weight

lemma trueErr_self {X : Type*} (D : FinDist X) (c : X → Bool) :
    trueErr D c c = 0 := by
  simp [trueErr]

lemma trueErr_comm {X : Type*} (D : FinDist X) (c h : X → Bool) :
    trueErr D c h = trueErr D h c := by
  unfold trueErr
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hxc : h x = c x
  · simp [hxc]
  · simp [hxc, Ne.symm hxc]

lemma trueErr_triangle {X : Type*} (D : FinDist X) (c₁ c₂ h : X → Bool) :
    trueErr D c₁ c₂ ≤ trueErr D c₁ h + trueErr D c₂ h := by
  unfold trueErr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (D.weight_nonneg x)
  cases c₁ x <;> cases c₂ x <;> cases h x <;> norm_num

lemma trueErr_dirac {X : Type*} [DecidableEq X] (x₀ : X) (c h : X → Bool) :
    trueErr (FinDist.dirac x₀) c h = if h x₀ ≠ c x₀ then 1 else 0 := by
  simp [trueErr, FinDist.dirac]

lemma trueErr_twoPoint {X : Type*} [DecidableEq X] {x₁ x₂ : X} (hne : x₁ ≠ x₂)
    (c h : X → Bool) :
    trueErr (FinDist.twoPoint x₁ x₂ hne) c h =
      (1 / 2 : ℝ) * (if h x₁ ≠ c x₁ then 1 else 0) +
      (1 / 2 : ℝ) * (if h x₂ ≠ c x₂ then 1 else 0) := by
  simp [trueErr, FinDist.twoPoint, Finset.sum_pair hne]

lemma trueErr_uniform {X : Type*} [DecidableEq X] (S : Finset X) (hS : S.Nonempty)
    (c h : X → Bool) :
    trueErr (FinDist.uniform S hS) c h =
      (S.card : ℝ)⁻¹ * ∑ x ∈ S, if h x ≠ c x then (1 : ℝ) else 0 := by
  unfold trueErr FinDist.uniform
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [hx]

/-- True error `h ↦ trueErr D c h` is measurable for the product σ-algebra on `X → Bool`. -/
lemma measurable_trueErr {X : Type*} (D : FinDist X) (c : X → Bool) :
    Measurable (fun h : X → Bool => trueErr D c h) := by
  unfold trueErr
  refine Finset.measurable_sum D.supp fun x _ => Measurable.const_mul ?_ (D.weight x)
  have h1 : Measurable (fun b : Bool => if b ≠ c x then (1 : ℝ) else 0) :=
    measurable_of_countable _
  exact h1.comp (measurable_pi_apply x)

/-- The `α`-error ball `B_α(c, D; H) := {h ∈ H | err_{D,c}(h) ≤ α}` inside hypothesis space `H`. -/
def errorBall {X : Type*} (H : Set (X → Bool)) (D : FinDist X) (c : X → Bool) (α : ℝ) :
    Set ↥H :=
  {h : ↥H | trueErr D c h.val ≤ α}

lemma measurableSet_errorBall {X : Type*} (H : Set (X → Bool)) (D : FinDist X)
    (c : X → Bool) (α : ℝ) :
    MeasurableSet (errorBall H D c α) := by
  have hm : Measurable (fun h : ↥H => trueErr D c h.val) :=
    (measurable_trueErr D c).comp measurable_subtypeVal
  exact measurableSet_le hm measurable_const

/-- The `n`-fold i.i.d. labeled sample distribution `(D, c)^n` on `Fin n → X × Bool`. -/
noncomputable def sampleMeasure {X : Type*} [MeasurableSpace X]
    (D : FinDist X) (c : X → Bool) (n : ℕ) : Measure (Fin n → X × Bool) :=
  Measure.sum fun f : Fin n → D.supp =>
    ENNReal.ofReal (∏ i : Fin n, D.weight (f i).1) •
      Measure.dirac (fun i => ((f i).1, c (f i).1))

lemma prod_weight_nonneg {X : Type*} (D : FinDist X) {n : ℕ} (f : Fin n → D.supp) :
    0 ≤ ∏ i : Fin n, D.weight (f i).1 :=
  Finset.prod_nonneg fun i _ => D.weight_nonneg (f i).1

lemma sum_prod_weight {X : Type*} (D : FinDist X) (n : ℕ) :
    ∑ f : Fin n → D.supp, ∏ i : Fin n, D.weight (f i).1 = 1 := by
  have h := (Fintype.prod_sum (fun (_ : Fin n) (x : D.supp) => D.weight x.1)).symm
  rw [h]
  have h1 : ∑ x : D.supp, D.weight x.1 = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach D.supp D.weight]
    exact D.sum_weight
  rw [Finset.prod_const, h1, one_pow]

instance instIsProbabilityMeasureSampleMeasure {X : Type*} [MeasurableSpace X]
    (D : FinDist X) (c : X → Bool) (n : ℕ) :
    IsProbabilityMeasure (sampleMeasure D c n) where
  measure_univ := by
    unfold sampleMeasure
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ => prod_weight_nonneg D f),
      sum_prod_weight, ENNReal.ofReal_one]

lemma lintegral_sampleMeasure {X : Type*} [MeasurableSpace X]
    (D : FinDist X) (c : X → Bool) (n : ℕ) {F : (Fin n → X × Bool) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ S, F S ∂(sampleMeasure D c n) =
      ∑ f : Fin n → D.supp,
        ENNReal.ofReal (∏ i : Fin n, D.weight (f i).1) * F (fun i => ((f i).1, c (f i).1)) := by
  unfold sampleMeasure
  rw [lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hF]

/-- When `X` has measurable singletons, integration against `sampleMeasure D c n` equals the
exact finite sum for **every** integrand `F`, without requiring `Measurable F`. -/
lemma lintegral_sampleMeasure_of_measurableSingleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X]
    (D : FinDist X) (c : X → Bool) (n : ℕ) (F : (Fin n → X × Bool) → ℝ≥0∞) :
    ∫⁻ S, F S ∂(sampleMeasure D c n) =
      ∑ f : Fin n → D.supp,
        ENNReal.ofReal (∏ i : Fin n, D.weight (f i).1) * F (fun i => ((f i).1, c (f i).1)) := by
  unfold sampleMeasure
  rw [lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac]

lemma sampleMeasure_apply {X : Type*} [MeasurableSpace X]
    (D : FinDist X) (c : X → Bool) (n : ℕ) {E : Set (Fin n → X × Bool)}
    (hE : MeasurableSet E) :
    sampleMeasure D c n E =
      ∑ f : Fin n → D.supp,
        ENNReal.ofReal (∏ i : Fin n, D.weight (f i).1) *
          E.indicator (1 : (Fin n → X × Bool) → ℝ≥0∞) (fun i => ((f i).1, c (f i).1)) := by
  unfold sampleMeasure
  rw [Measure.sum_apply _ hE, tsum_fintype]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]

/-- A pure `ε`-DP `(α, β)`-PAC learner for concept class `C` outputting in hypothesis space `H`
using `n` labeled samples, built directly on `DPTheory.PureDP` and `DPTheory.HammingAdj`.

Notes on the accuracy clause:
- Accuracy is quantified over all finitely supported distributions `D : FinDist X`, matching
  `D ∈ Δ(X)` in §2 of `sources/prob05_book.tex`. This strengthens all lower bounds; for upper
  bounds on an infinite domain `X`, it is weaker than standard PAC learning over arbitrary
  probability measures on `X`.
- Because `S ↦ A S E` is not required to be measurable, `∫⁻` is in general a lower Lebesgue
  integral. Whenever `[MeasurableSingletonClass X]` holds (e.g., on any discrete domain),
  `lintegral_sampleMeasure_of_measurableSingleton` shows that the integral equals the exact
  finite expectation over `(D, c)^n` for every `A`. -/
def IsPureDPPACLearner {X : Type*} [DecidableEq X] [MeasurableSpace X]
    (C H : Set (X → Bool)) (n : ℕ) (ε α β : ℝ)
    (A : (Fin n → X × Bool) → Measure ↥H) : Prop :=
  (∀ S, IsProbabilityMeasure (A S)) ∧
  PureDP A HammingAdj ε ∧
  ∀ c ∈ C, ∀ D : FinDist X,
    ENNReal.ofReal (1 - β) ≤ ∫⁻ S, A S (errorBall H D c α) ∂(sampleMeasure D c n)

/-- A **proper** pure `ε`-DP `(α, β)`-PAC learner outputs hypotheses inside `C` itself. -/
abbrev IsProperPureDPPACLearner {X : Type*} [DecidableEq X] [MeasurableSpace X]
    (C : Set (X → Bool)) (n : ℕ) (ε α β : ℝ)
    (A : (Fin n → X × Bool) → Measure ↥C) : Prop :=
  IsPureDPPACLearner C C n ε α β A

/-- A `δ`-fractional `α`-cover of concept class `C` by a probability measure `μ` on `H`:
every error ball `B_α(c, D; H)` has `μ`-measure at least `δ`. -/
def IsFracCover {X : Type*} (C H : Set (X → Bool)) (α δ : ℝ) (μ : Measure ↥H) : Prop :=
  IsProbabilityMeasure μ ∧
  ∀ c ∈ C, ∀ D : FinDist X, ENNReal.ofReal δ ≤ μ (errorBall H D c α)

/-- **Proposition 2.1(2) (Pure-DP PAC → Fractional Cover Reduction)**:
For any pure `ε`-DP `(α, β)`-PAC learner `A` using `n` samples and any base dataset `S₀`,
the output distribution `μ := A S₀` is a `((1 - β) * exp(-n * ε))`-fractional `α`-cover of `C`.
Directly invokes `DPTheory.PureDP.event_lower_bound_avg`. -/
theorem IsPureDPPACLearner.to_fracCover {X : Type*} [DecidableEq X] [MeasurableSpace X]
    {C H : Set (X → Bool)} {n : ℕ} {ε α β : ℝ}
    {A : (Fin n → X × Bool) → Measure ↥H}
    (hA : IsPureDPPACLearner C H n ε α β A) (S₀ : Fin n → X × Bool) :
    IsFracCover C H α ((1 - β) * Real.exp (-((n : ℝ) * ε))) (A S₀) := by
  refine ⟨hA.1 S₀, fun c hc D => ?_⟩
  have hacc := hA.2.2 c hc D
  have havg := PureDP.event_lower_bound_avg hA.2.1 (sampleMeasure D c n) S₀
    (measurableSet_errorBall H D c α)
  have hle : ENNReal.ofReal (1 - β) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * A S₀ (errorBall H D c α) :=
    hacc.trans havg
  have hmul :
      ENNReal.ofReal (Real.exp (-((n : ℝ) * ε))) * ENNReal.ofReal (1 - β) ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) * ε))) *
        (ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * A S₀ (errorBall H D c α)) := by
    gcongr
  rw [← mul_assoc] at hmul
  have hcancel :
      ENNReal.ofReal (Real.exp (-((n : ℝ) * ε))) * ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  rw [hcancel, one_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm] at hmul
  exact hmul

end PACDefinitions

/-! ### Section 2: Boolean-Cube Walsh–Fourier Orthogonality, Parseval, and Dual-VC Bounds -/

section WalshFourier

lemma signBool_mul_self (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> norm_num [signBool]

lemma signBool_sq (b : Bool) : (signBool b) ^ 2 = 1 := by
  cases b <;> norm_num [signBool]

lemma signBool_not (b : Bool) : signBool (!b) = -signBool b := by
  cases b <;> norm_num [signBool]

lemma signBool_mul_eq_one_sub_two_ne (b₁ b₂ : Bool) :
    signBool b₁ * signBool b₂ = 1 - 2 * if b₁ ≠ b₂ then (1 : ℝ) else 0 := by
  cases b₁ <;> cases b₂ <;> norm_num [signBool]

/-- Walsh character `χ_S(z) = ∏_{i ∈ S} signBool (z i)` on the Boolean cube `Fin m → Bool`.
Note: `DPTheory.signBool` sends `false ↦ -1, true ↦ +1`, the opposite sign convention from
`sources/prob05_book.tex` (`z_i = 1 - 2 c_i(x)`). This is harmless because both `f_h(z)` and
`z_i` negate simultaneously, leaving their product `1 - 2 · 1[h(x_z) ≠ c_i(x_z)]` identical. -/
def walshChar {m : ℕ} (S : Finset (Fin m)) (z : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, signBool (z i)

@[simp]
lemma walshChar_empty {m : ℕ} (z : Fin m → Bool) : walshChar (∅ : Finset (Fin m)) z = 1 := by
  simp [walshChar]

@[simp]
lemma walshChar_singleton {m : ℕ} (i : Fin m) (z : Fin m → Bool) :
    walshChar {i} z = signBool (z i) := by
  simp [walshChar]

/-- Pointwise multiplication of Walsh characters corresponds to symmetric difference of supports. -/
lemma walshChar_mul {m : ℕ} (S T : Finset (Fin m)) (z : Fin m → Bool) :
    walshChar S z * walshChar T z = walshChar (symmDiff S T) z := by
  unfold walshChar
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]
    exact (Finset.sdiff_union_inter T S).symm
  have hST : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hdisj1 : Disjoint (S \ T) (S ∩ T) := Finset.sdiff_disjoint.mono_right Finset.inter_subset_right
  have hdisj2 : Disjoint (T \ S) (S ∩ T) := Finset.sdiff_disjoint.mono_right Finset.inter_subset_left
  have hprodS : ∏ x ∈ S, signBool (z x) =
      (∏ x ∈ S \ T, signBool (z x)) * ∏ x ∈ S ∩ T, signBool (z x) := by
    rw [← Finset.prod_union hdisj1, ← hS]
  have hprodT : ∏ x ∈ T, signBool (z x) =
      (∏ x ∈ T \ S, signBool (z x)) * ∏ x ∈ S ∩ T, signBool (z x) := by
    rw [← Finset.prod_union hdisj2, ← hT]
  rw [hST, Finset.prod_union disjoint_sdiff_sdiff, hprodS, hprodT]
  have hsq : (∏ i ∈ S ∩ T, signBool (z i)) * (∏ i ∈ S ∩ T, signBool (z i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => signBool_mul_self (z i)
  calc
    (∏ x ∈ S \ T, signBool (z x)) * (∏ x ∈ S ∩ T, signBool (z x)) *
      ((∏ x ∈ T \ S, signBool (z x)) * (∏ x ∈ S ∩ T, signBool (z x)))
      = (∏ x ∈ S \ T, signBool (z x)) * (∏ x ∈ T \ S, signBool (z x)) *
          ((∏ x ∈ S ∩ T, signBool (z x)) * (∏ x ∈ S ∩ T, signBool (z x))) := by ring
    _ = (∏ x ∈ S \ T, signBool (z x)) * (∏ x ∈ T \ S, signBool (z x)) * 1 := by rw [hsq]
    _ = (∏ x ∈ S \ T, signBool (z x)) * (∏ x ∈ T \ S, signBool (z x)) := mul_one _

/-- Sum of a Walsh character over the Boolean cube `Fin m → Bool`. -/
lemma walshChar_sum_eq {m : ℕ} (S : Finset (Fin m)) :
    ∑ z : Fin m → Bool, walshChar S z = if S = ∅ then (2 ^ m : ℝ) else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp
  · simp only [hS, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hS
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun z => Function.update z i₀ (!z i₀)
        invFun := fun z => Function.update z i₀ (!z i₀)
        left_inv := fun z => by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj]
        right_inv := fun z => by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj] }
    have hneg : ∀ z : Fin m → Bool, walshChar S (flip z) = -walshChar S z := by
      intro z
      unfold walshChar
      rw [← Finset.mul_prod_erase S _ hi₀, ← Finset.mul_prod_erase S _ hi₀]
      have hrest :
          ∏ x ∈ S.erase i₀, signBool (flip z x) = ∏ x ∈ S.erase i₀, signBool (z x) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
        simp [flip, hji]
      have hhead : signBool (flip z i₀) = -signBool (z i₀) := by
        simp [flip, signBool_not]
      rw [hrest, hhead, neg_mul]
    have hsum : ∑ z : Fin m → Bool, walshChar S (flip z) = ∑ z : Fin m → Bool, walshChar S z :=
      Equiv.sum_comp flip (fun z => walshChar S z)
    have hsum_neg : ∑ z : Fin m → Bool, walshChar S (flip z) =
        -∑ z : Fin m → Bool, walshChar S z := by
      simp_rw [hneg, Finset.sum_neg_distrib]
    linarith

/-- **Walsh Character Orthogonality on `Fin m → Bool`**. -/
theorem walshChar_orthogonality {m : ℕ} (S T : Finset (Fin m)) :
    ∑ z : Fin m → Bool, walshChar S z * walshChar T z = if S = T then (2 ^ m : ℝ) else 0 := by
  simp_rw [walshChar_mul]
  rw [walshChar_sum_eq]
  have hiff : symmDiff S T = ∅ ↔ S = T := by
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
  simp [hiff]

/-- **Dual Walsh Orthogonality**: summing `χ_S(z) χ_S(z')` over all subsets `S ⊆ Fin m`. -/
theorem walshChar_dual_orthogonality {m : ℕ} (z z' : Fin m → Bool) :
    ∑ S : Finset (Fin m), walshChar S z * walshChar S z' = if z = z' then (2 ^ m : ℝ) else 0 := by
  have hprod :
      ∏ i : Fin m, (1 + signBool (z i) * signBool (z' i)) =
        ∑ S : Finset (Fin m), walshChar S z * walshChar S z' := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold walshChar
    rw [Finset.prod_mul_distrib]
  rw [← hprod]
  by_cases hzz : z = z'
  · subst hzz
    simp only [↓reduceIte]
    calc
      ∏ i : Fin m, (1 + signBool (z i) * signBool (z i))
        = ∏ _i : Fin m, (2 : ℝ) := Finset.prod_congr rfl fun i _ => by
            rw [signBool_mul_self]; norm_num
      _ = (2 ^ m : ℝ) := by simp
  · simp only [hzz, ↓reduceIte]
    have hex : ∃ i : Fin m, z i ≠ z' i := Function.ne_iff.mp hzz
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hz : z i₀ <;> cases hz' : z' i₀ <;> simp_all [signBool]

/-- Walsh–Fourier coefficient `f̂(S) = 2^{-m} ∑_z f(z) χ_S(z)` on `Fin m → Bool`. -/
noncomputable def fourierCoeff {m : ℕ} (f : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  (2 ^ m : ℝ)⁻¹ * ∑ z : Fin m → Bool, f z * walshChar S z

/-- **Exact Parseval's Identity on the Boolean Cube `Fin m → Bool`**. -/
theorem parseval_boolCube {m : ℕ} (f : (Fin m → Bool) → ℝ) :
    ∑ S : Finset (Fin m), (fourierCoeff f S) ^ 2 =
      (2 ^ m : ℝ)⁻¹ * ∑ z : Fin m → Bool, (f z) ^ 2 := by
  have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
  calc
    ∑ S : Finset (Fin m), (fourierCoeff f S) ^ 2
      = ∑ S : Finset (Fin m),
          ((2 ^ m : ℝ)⁻¹ * (2 ^ m : ℝ)⁻¹) *
            ((∑ z : Fin m → Bool, f z * walshChar S z) *
             (∑ z' : Fin m → Bool, f z' * walshChar S z')) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        unfold fourierCoeff
        ring
    _ = ((2 ^ m : ℝ)⁻¹ * (2 ^ m : ℝ)⁻¹) *
          ∑ S : Finset (Fin m),
            ∑ z : Fin m → Bool, ∑ z' : Fin m → Bool,
              (f z * f z') * (walshChar S z * walshChar S z') := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring
    _ = ((2 ^ m : ℝ)⁻¹ * (2 ^ m : ℝ)⁻¹) *
          ∑ z : Fin m → Bool, ∑ z' : Fin m → Bool,
            (f z * f z') * ∑ S : Finset (Fin m), walshChar S z * walshChar S z' := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [Finset.mul_sum]
    _ = ((2 ^ m : ℝ)⁻¹ * (2 ^ m : ℝ)⁻¹) *
          ∑ z : Fin m → Bool, (f z * f z) * (2 ^ m : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        simp_rw [walshChar_dual_orthogonality]
        simp
    _ = (2 ^ m : ℝ)⁻¹ * ∑ z : Fin m → Bool, (f z) ^ 2 := by
        rw [← Finset.sum_mul]
        have hsq : ∀ z : Fin m → Bool, f z * f z = (f z) ^ 2 := fun z => (sq (f z)).symm
        simp_rw [hsq]
        field_simp [h2m_ne]

/-- **Degree-1 Parseval / Bessel Inequality**: for any `f : (Fin m → Bool) → ℝ` with `f(z)² ≤ 1`,
`∑_{i=1}^m f̂({i})² ≤ 1`. -/
theorem degreeOne_parseval_le {m : ℕ} (f : (Fin m → Bool) → ℝ)
    (hf : ∀ z, (f z) ^ 2 ≤ 1) :
    ∑ i : Fin m, (fourierCoeff f {i}) ^ 2 ≤ 1 := by
  have hinj : Function.Injective (fun i : Fin m => ({i} : Finset (Fin m))) :=
    Finset.singleton_injective
  have h1 :
      ∑ i : Fin m, (fourierCoeff f {i}) ^ 2 ≤ ∑ S : Finset (Fin m), (fourierCoeff f S) ^ 2 := by
    calc
      ∑ i : Fin m, (fourierCoeff f {i}) ^ 2
        = ∑ S ∈ Finset.univ.image (fun i : Fin m => ({i} : Finset (Fin m))),
            (fourierCoeff f S) ^ 2 :=
          (Finset.sum_image (f := fun S : Finset (Fin m) => (fourierCoeff f S) ^ 2)
            fun a _ b _ hab => hinj hab).symm
      _ ≤ ∑ S : Finset (Fin m), (fourierCoeff f S) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun S => sq_nonneg _
  have h2 : (2 ^ m : ℝ)⁻¹ * ∑ z : Fin m → Bool, (f z) ^ 2 ≤ 1 := by
    have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
    calc
      (2 ^ m : ℝ)⁻¹ * ∑ z : Fin m → Bool, (f z) ^ 2
        ≤ (2 ^ m : ℝ)⁻¹ * ∑ _z : Fin m → Bool, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hf z) (by positivity)
      _ = (2 ^ m : ℝ)⁻¹ * (2 ^ m : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ h2m_ne
  exact h1.trans (parseval_boolCube f ▸ h2)

/-- `DualShatters C m` means `m` concepts `c₁, ..., c_m ∈ C` are shattered by the domain `X`:
every bit pattern `z : Fin m → Bool` is realized at some domain point `x_z ∈ X`. -/
def DualShatters {X : Type*} (C : Set (X → Bool)) (m : ℕ) : Prop :=
  ∃ c : Fin m → (X → Bool), (∀ i, c i ∈ C) ∧ ∀ z : Fin m → Bool, ∃ x : X, ∀ i, c i x = z i

/-- Degree-1 Walsh–Fourier coefficient equals `1 - 2 * err_{D, c_i}(h)` on the uniform cube
distribution `D = Unif({x_z})`. -/
lemma fourierCoeff_singleton_eq_one_sub_two_err {X : Type*} [DecidableEq X] {m : ℕ}
    (c : Fin m → (X → Bool)) (x : (Fin m → Bool) → X)
    (hx : ∀ z i, c i (x z) = z i) (h : X → Bool) (i : Fin m) :
    let S_X : Finset X := Finset.univ.image x
    let hne : S_X.Nonempty := (Finset.univ_nonempty (α := Fin m → Bool)).image x
    fourierCoeff (fun z => signBool (h (x z))) {i} =
      1 - 2 * trueErr (FinDist.uniform S_X hne) (c i) h := by
  intro S_X hne
  have hx_inj : Function.Injective x := by
    intro z₁ z₂ hxeq
    funext j
    rw [← hx z₁ j, ← hx z₂ j, hxeq]
  have hcard : (S_X.card : ℝ) = (2 ^ m : ℝ) := by
    have h1 : S_X.card = Fintype.card (Fin m → Bool) := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ]
    rw [h1]
    simp
  have herr :
      trueErr (FinDist.uniform S_X hne) (c i) h =
        (2 ^ m : ℝ)⁻¹ * ∑ z : Fin m → Bool, if h (x z) ≠ z i then (1 : ℝ) else 0 := by
    rw [trueErr_uniform, hcard]
    congr 1
    rw [Finset.sum_image (fun a _ b _ hab => hx_inj hab)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hx z i]
  rw [herr]
  unfold fourierCoeff
  simp_rw [walshChar_singleton, signBool_mul_eq_one_sub_two_ne]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum1 : (∑ _z : Fin m → Bool, (1 : ℝ)) = (2 ^ m : ℝ) := by
    simp
  rw [hsum1, mul_sub]
  have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ h2m_ne]
  ring

/-- **Lemma 3.3 (Direct Rademacher–Parseval Bound on Dual VC Dimension)**:
For any (finite or infinite) concept class `C`, hypothesis space `H`, accuracy `α < 1/2`, and
`δ`-fractional `α`-cover `μ` on `H`, every dual-shattered set of size `m` obeys
`m * δ ≤ 1 / (1 - 2 α)²`. -/
theorem parseval_dual_vc_bound {X : Type*} [DecidableEq X]
    {C H : Set (X → Bool)} {α δ : ℝ} {μ : Measure ↥H}
    (hcov : IsFracCover C H α δ μ) (hα : α < 1 / 2)
    {m : ℕ} (hshat : DualShatters C m) :
    (m : ℝ) * δ ≤ 1 / (1 - 2 * α) ^ 2 := by
  classical
  have : IsProbabilityMeasure μ := hcov.1
  have hpos : 0 < 1 - 2 * α := by linarith
  have hsq_pos : 0 < (1 - 2 * α) ^ 2 := sq_pos_of_pos hpos
  obtain ⟨c, hcC, hreal⟩ := hshat
  choose x hx using hreal
  let S_X : Finset X := Finset.univ.image x
  have hne : S_X.Nonempty := (Finset.univ_nonempty (α := Fin m → Bool)).image x
  let D : FinDist X := FinDist.uniform S_X hne
  -- Pointwise Parseval count bound: for every h ∈ H, at most 1 / (1 - 2α)^2 balls contain h.
  have hpoint : ∀ h : ↥H,
      ∑ i : Fin m, (errorBall H D (c i) α).indicator (1 : ↥H → ℝ≥0∞) h ≤
        ENNReal.ofReal (1 / (1 - 2 * α) ^ 2) := by
    intro h
    have hreal_pt :
        (1 - 2 * α) ^ 2 *
            (∑ i : Fin m, if h ∈ errorBall H D (c i) α then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.mul_sum]
      calc
        ∑ i : Fin m, (1 - 2 * α) ^ 2 * (if h ∈ errorBall H D (c i) α then (1 : ℝ) else 0)
          ≤ ∑ i : Fin m, (fourierCoeff (fun z => signBool (h.val (x z))) {i}) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : h ∈ errorBall H D (c i) α
            · simp only [hi, ↓reduceIte, mul_one]
              have herr : trueErr D (c i) h.val ≤ α := hi
              have hfc : fourierCoeff (fun z => signBool (h.val (x z))) {i} =
                  1 - 2 * trueErr D (c i) h.val :=
                fourierCoeff_singleton_eq_one_sub_two_err c x hx h.val i
              rw [hfc]
              have hge : 1 - 2 * α ≤ 1 - 2 * trueErr D (c i) h.val := by linarith
              exact sq_le_sq' (by linarith) hge
            · simp only [hi, ↓reduceIte, mul_zero]
              exact sq_nonneg _
        _ ≤ 1 := degreeOne_parseval_le _ fun z => by rw [signBool_sq]
    have hcnt_le :
        (∑ i : Fin m, if h ∈ errorBall H D (c i) α then (1 : ℝ) else 0) ≤
          1 / (1 - 2 * α) ^ 2 := by
      rw [le_div_iff₀ hsq_pos, mul_comm]
      exact hreal_pt
    have hsum_eq :
        ∑ i : Fin m, (errorBall H D (c i) α).indicator (1 : ↥H → ℝ≥0∞) h =
          ENNReal.ofReal (∑ i : Fin m, if h ∈ errorBall H D (c i) α then (1 : ℝ) else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by split_ifs <;> norm_num)]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : h ∈ errorBall H D (c i) α
      · simp [hi]
      · simp [hi]
    rw [hsum_eq]
    exact ENNReal.ofReal_le_ofReal hcnt_le
  -- Integrate the pointwise bound over h ~ μ.
  have hint_le :
      ∑ i : Fin m, μ (errorBall H D (c i) α) ≤ ENNReal.ofReal (1 / (1 - 2 * α) ^ 2) := by
    calc
      ∑ i : Fin m, μ (errorBall H D (c i) α)
        = ∑ i : Fin m, ∫⁻ h, (errorBall H D (c i) α).indicator (1 : ↥H → ℝ≥0∞) h ∂μ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_indicator_one (measurableSet_errorBall H D (c i) α)]
      _ = ∫⁻ h, (∑ i : Fin m, (errorBall H D (c i) α).indicator (1 : ↥H → ℝ≥0∞) h) ∂μ := by
          have hts := lintegral_tsum (μ := μ) (f := fun (i : Fin m) (h : ↥H) =>
            (errorBall H D (c i) α).indicator (1 : ↥H → ℝ≥0∞) h)
            (fun i => (measurable_one.indicator (measurableSet_errorBall H D (c i) α)).aemeasurable)
          simp_rw [tsum_fintype] at hts
          exact hts.symm
      _ ≤ ∫⁻ _h, ENNReal.ofReal (1 / (1 - 2 * α) ^ 2) ∂μ := lintegral_mono hpoint
      _ = ENNReal.ofReal (1 / (1 - 2 * α) ^ 2) := by simp
  have hlow : ENNReal.ofReal ((m : ℝ) * δ) ≤ ∑ i : Fin m, μ (errorBall H D (c i) α) := by
    calc
      ENNReal.ofReal ((m : ℝ) * δ)
        = (m : ℝ≥0∞) * ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ _i : Fin m, ENNReal.ofReal δ := by simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, μ (errorBall H D (c i) α) :=
          Finset.sum_le_sum fun i _ => hcov.2 (c i) (hcC i) D
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlow.trans hint_le)

/-- **Appendix A, Theorem A.1 (`α < 1/4` exact constant `κ(α) = 1`)**:
When `α < 1/4`, the balls `B_α(c_i, D; H)` on the shattered Boolean cube are pairwise disjoint,
sharpening `parseval_dual_vc_bound` to `m * δ ≤ 1` with NO `(1 - 2α)^{-2}` loss. -/
theorem sharp_dual_vc_bound_lt_quarter {X : Type*} [DecidableEq X]
    {C H : Set (X → Bool)} {α δ : ℝ} {μ : Measure ↥H}
    (hcov : IsFracCover C H α δ μ) (hα : α < 1 / 4)
    {m : ℕ} (hshat : DualShatters C m) :
    (m : ℝ) * δ ≤ 1 := by
  have : IsProbabilityMeasure μ := hcov.1
  obtain ⟨c, hcC, hreal⟩ := hshat
  choose x hx using hreal
  let S_X : Finset X := Finset.univ.image x
  have hne : S_X.Nonempty := (Finset.univ_nonempty (α := Fin m → Bool)).image x
  let D : FinDist X := FinDist.uniform S_X hne
  have hdist : ∀ i j : Fin m, i ≠ j → trueErr D (c i) (c j) = 1 / 2 := by
    intro i j hij
    have hfc := fourierCoeff_singleton_eq_one_sub_two_err c x hx (c j) i
    have hzero : fourierCoeff (fun z => signBool (c j (x z))) {i} = 0 := by
      unfold fourierCoeff
      have hrew :
          ∑ z : Fin m → Bool, signBool (c j (x z)) * walshChar {i} z =
            ∑ z : Fin m → Bool, walshChar {j} z * walshChar {i} z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        simp [hx z j, walshChar_singleton]
      have hne_s : ({j} : Finset (Fin m)) ≠ {i} := by
        simpa [Finset.singleton_inj] using hij.symm
      rw [hrew, walshChar_orthogonality]
      simp [hne_s]
    linarith
  have hdisj : Pairwise fun i j : Fin m =>
      Disjoint (errorBall H D (c i) α) (errorBall H D (c j) α) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro h hi hj
    have htri := trueErr_triangle D (c i) (c j) h.val
    rw [hdist i j hij] at htri
    have hi' : trueErr D (c i) h.val ≤ α := hi
    have hj' : trueErr D (c j) h.val ≤ α := hj
    linarith
  have hsum_le : ∑ i : Fin m, μ (errorBall H D (c i) α) ≤ 1 := by
    have hunion : μ (⋃ i : Fin m, errorBall H D (c i) α) =
        ∑ i : Fin m, μ (errorBall H D (c i) α) := by
      rw [measure_iUnion hdisj (fun i => measurableSet_errorBall H D (c i) α), tsum_fintype]
    rw [← hunion]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hlow : ENNReal.ofReal ((m : ℝ) * δ) ≤ ∑ i : Fin m, μ (errorBall H D (c i) α) := by
    calc
      ENNReal.ofReal ((m : ℝ) * δ)
        = (m : ℝ≥0∞) * ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ _i : Fin m, ENNReal.ofReal δ := by simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, μ (errorBall H D (c i) α) :=
          Finset.sum_le_sum fun i _ => hcov.2 (c i) (hcC i) D
  have hstep : ENNReal.ofReal ((m : ℝ) * δ) ≤ ENNReal.ofReal 1 := by
    simpa [ENNReal.ofReal_one] using hlow.trans hsum_le
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hstep

/-- **Direct Pure-DP Dual-VC Bound**: connects `parseval_dual_vc_bound` directly to
`DPTheory.PureDP` PAC learners via `IsPureDPPACLearner.to_fracCover`. -/
theorem pureDP_dual_vc_bound {X : Type*} [DecidableEq X] [MeasurableSpace X] [Nonempty X]
    {C H : Set (X → Bool)} {n : ℕ} {ε α β : ℝ}
    {A : (Fin n → X × Bool) → Measure ↥H}
    (hA : IsPureDPPACLearner C H n ε α β A) (hα : α < 1 / 2) (hβ : β < 1)
    {m : ℕ} (hshat : DualShatters C m) :
    (m : ℝ) ≤ Real.exp ((n : ℝ) * ε) / ((1 - β) * (1 - 2 * α) ^ 2) := by
  let x₀ : X := Classical.arbitrary X
  let S₀ : Fin n → X × Bool := fun _ => (x₀, false)
  have hcov := hA.to_fracCover S₀
  have hbound := parseval_dual_vc_bound hcov hα hshat
  have h1β : 0 < 1 - β := by linarith
  have h2α : 0 < (1 - 2 * α) ^ 2 := sq_pos_of_pos (by linarith)
  have hexp_pos : 0 < Real.exp (-((n : ℝ) * ε)) := Real.exp_pos _
  rw [le_div_iff₀ (mul_pos h1β h2α)]
  have h1 : (m : ℝ) * (1 - β) * Real.exp (-((n : ℝ) * ε)) * (1 - 2 * α) ^ 2 ≤ 1 := by
    have := (le_div_iff₀ h2α).mp hbound
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg ((n : ℝ) * ε))
  calc
    (m : ℝ) * ((1 - β) * (1 - 2 * α) ^ 2)
      = (m : ℝ) * (1 - β) * (Real.exp (-((n : ℝ) * ε)) * Real.exp ((n : ℝ) * ε)) *
          (1 - 2 * α) ^ 2 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        ring
    _ = ((m : ℝ) * (1 - β) * Real.exp (-((n : ℝ) * ε)) * (1 - 2 * α) ^ 2) *
          Real.exp ((n : ℝ) * ε) := by ring
    _ ≤ 1 * Real.exp ((n : ℝ) * ε) := h2
    _ = Real.exp ((n : ℝ) * ε) := one_mul _

end WalshFourier

/-! ### Section 3: Pairwise Column Separation, Dual-VC Packing Bound, and Primal VC Bound -/

section PackingAndPrimalVC

/-- Measurability of the separating set `{c' ∈ C | c'(x₁) ≠ c'(x₂)}`. -/
lemma measurableSet_sep {X : Type*} (C : Set (X → Bool)) (x₁ x₂ : X) :
    MeasurableSet {c' : ↥C | c'.val x₁ ≠ c'.val x₂} := by
  have h1 : Measurable (fun c' : ↥C => c'.val x₁) :=
    (measurable_pi_apply x₁).comp measurable_subtypeVal
  have h2 : Measurable (fun c' : ↥C => c'.val x₂) :=
    (measurable_pi_apply x₂).comp measurable_subtypeVal
  have hpair : Measurable (fun c' : ↥C => (c'.val x₁, c'.val x₂)) := h1.prodMk h2
  have hne : Measurable (fun p : Bool × Bool => decide (p.1 ≠ p.2)) := measurable_of_countable _
  have heq : {c' : ↥C | c'.val x₁ ≠ c'.val x₂} = (fun c' : ↥C => decide (c'.val x₁ ≠ c'.val x₂)) ⁻¹' {true} := by
    ext c'; simp
  rw [heq]
  exact (hne.comp hpair) (MeasurableSet.singleton true)

/-- **Lemma 3.1 (Pairwise Column Separation)**:
Any proper `δ`-fractional `α`-cover (`α < 1/2`) separates every pair of `C`-distinguishable
points with probability at least `δ`. -/
theorem pairwise_column_separation {X : Type*} [DecidableEq X]
    {C : Set (X → Bool)} {α δ : ℝ} {μ : Measure ↥C}
    (hcov : IsFracCover C C α δ μ) (hα : α < 1 / 2)
    {x₁ x₂ : X} (hsep : ∃ c ∈ C, c x₁ ≠ c x₂) :
    ENNReal.ofReal δ ≤ μ {c' : ↥C | c'.val x₁ ≠ c'.val x₂} := by
  obtain ⟨c, hcC, hc_ne⟩ := hsep
  have hxne : x₁ ≠ x₂ := fun h => hc_ne (by rw [h])
  let D : FinDist X := FinDist.twoPoint x₁ x₂ hxne
  have hsub : errorBall C D c α ⊆ {c' : ↥C | c'.val x₁ ≠ c'.val x₂} := by
    intro c' hc'
    show c'.val x₁ ≠ c'.val x₂
    intro heq
    have herr : trueErr D c c'.val = 1 / 2 := by
      rw [trueErr_twoPoint hxne, heq]
      cases hc1 : c x₁ <;> cases hc2 : c x₂ <;> cases hcp : c'.val x₂ <;> simp_all
    have hle : trueErr D c c'.val ≤ α := hc'
    linarith
  exact (hcov.2 c hcC D).trans (measure_mono hsub)

/-- Elementary Sauer–Shelah binomial sum bound:
`∑_{j ≤ d} C(k, j) ≤ (e * k / d)^d` for `1 ≤ d ≤ k`. -/
lemma sum_choose_le_exp_pow {k d : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) :
    ((∑ j ∈ Finset.Iic d, k.choose j : ℕ) : ℝ) ≤ (Real.exp 1 * (k : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := hd.trans hdk
    positivity
  set p : ℝ := (d : ℝ) / (k : ℝ) with hp_def
  have hp_pos : 0 < p := div_pos hd_pos hk_pos
  have hp_le1 : p ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hdk)
  have hstep1 :
      p ^ d * ((∑ j ∈ Finset.Iic d, k.choose j : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.Iic d, (k.choose j : ℝ) * p ^ j := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjd : j ≤ d := Finset.mem_Iic.mp hj
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp_pos.le hp_le1 hjd) (Nat.cast_nonneg _)
  have hstep2 :
      ∑ j ∈ Finset.Iic d, (k.choose j : ℝ) * p ^ j ≤ (p + 1) ^ k := by
    have hsub : Finset.Iic d ⊆ Finset.range (k + 1) := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Iic.mp hj).trans hdk))
    have hbin : (p + 1) ^ k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * p ^ j := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    rw [hbin]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
  have hstep3 : (p + 1) ^ k ≤ (Real.exp 1) ^ d := by
    calc
      (p + 1) ^ k ≤ (Real.exp p) ^ k :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp p) k
      _ = Real.exp ((k : ℝ) * p) := (Real.exp_natCast_mul k p).symm
      _ = Real.exp (d : ℝ) := by
        congr 1
        rw [hp_def]
        field_simp [hk_pos.ne']
      _ = (Real.exp 1) ^ d := by
        rw [← Real.exp_natCast_mul, mul_one]
  have hprod : p ^ d * ((∑ j ∈ Finset.Iic d, k.choose j : ℕ) : ℝ) ≤ (Real.exp 1) ^ d :=
    hstep1.trans (hstep2.trans hstep3)
  have hpd_pos : 0 < p ^ d := pow_pos hp_pos d
  calc
    ((∑ j ∈ Finset.Iic d, k.choose j : ℕ) : ℝ)
      ≤ (Real.exp 1) ^ d / p ^ d := (le_div_iff₀' hpd_pos).mpr hprod
    _ = (Real.exp 1 / p) ^ d := (div_pow _ _ _).symm
    _ = (Real.exp 1 * (k : ℝ) / (d : ℝ)) ^ d := by
      congr 1
      rw [hp_def]
      field_simp [hd_pos.ne', hk_pos.ne']

/-- **Theorem 3.2, Effective-Domain Half (Dual-VC Packing Bound via Probabilistic Sauer–Shelah)**:
If `μ` is a proper `δ`-fractional `α`-cover of `C` (`α < 1/2`, `0 < δ ≤ 1`), `d* ≥ 1` upper-bounds
the dual VC dimension of `C`, and `F : Finset X` is any finite set of pairwise `C`-distinguishable
domain points, then
`ln |F| ≤ d* * (k' + ln(2 k' + 4 ln 2 + 2) + ln 2 + 1)` where `k' = ln(1 / δ)`.
This achieves leading coefficient `1` on `k'`, leaving an extra `ln(2 k' + 4 ln 2 + 2) - (1 + ln 2)`
relative to `d* * (k' + 2 + 2 ln 2)` in Theorem 3.2 of `sources/prob05_book.tex` (which uses
Haussler's packing lemma). -/
theorem dual_vc_packing_bound {X : Type*} [DecidableEq X]
    {C : Set (X → Bool)} {α δ : ℝ} {μ : Measure ↥C}
    (hcov : IsFracCover C C α δ μ) (hα : α < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {dstar : ℕ} (hdstar : 1 ≤ dstar) (hdual : ∀ m, DualShatters C m → m ≤ dstar)
    (F : Finset X) (hF : ∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ∃ c ∈ C, c x₁ ≠ c x₂) :
    Real.log (F.card : ℝ) ≤ (dstar : ℝ) *
      (Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) +
        Real.log 2 + 1) := by
  classical
  have : IsProbabilityMeasure μ := hcov.1
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL0 : 0 ≤ Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) :=
    Real.log_nonneg (by linarith)
  by_cases hcard : F.card ≤ 1
  · have hlog_le : Real.log (F.card : ℝ) ≤ 0 := by
      interval_cases h : F.card <;> simp
    exact hlog_le.trans (by positivity)
  · push Not at hcard
    -- Now 2 ≤ F.card.
    set N : ℕ := F.card with hN_def
    have hN2 : 2 ≤ N := hcard
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    set k : ℕ := Nat.ceil ((2 / δ) * Real.log (N : ℝ)) with hk_def
    have hk_ge : (2 / δ) * Real.log (N : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_pos : 0 < k := by
      have : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge
      exact_mod_cast this
    have hk_lt : (k : ℝ) < (2 / δ) * Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    -- Product measure μ^k on Fin k → ↥C.
    let μk : Measure (Fin k → ↥C) := Measure.pi (fun _ : Fin k => μ)
    -- Bad event for a 2-element subset p = {x₁, x₂} ⊆ F: all k concepts fail to separate p.
    let badSet : Finset X → Set (Fin k → ↥C) :=
      fun p => {tuple | ∀ j : Fin k, ∀ x₁ ∈ p, ∀ x₂ ∈ p, (tuple j).val x₁ = (tuple j).val x₂}
    have hbad_le : ∀ p ∈ F.powersetCard 2, μk (badSet p) ≤ ENNReal.ofReal ((1 - δ) ^ k) := by
      intro p hp
      rw [Finset.mem_powersetCard] at hp
      obtain ⟨x₁, x₂, hne, rfl⟩ := Finset.card_eq_two.mp hp.2
      have hx₁ : x₁ ∈ F := hp.1 (by simp)
      have hx₂ : x₂ ∈ F := hp.1 (by simp)
      have hbad_eq :
          badSet {x₁, x₂} = Set.univ.pi (fun _ : Fin k => {c' : ↥C | c'.val x₁ = c'.val x₂}) := by
        ext tuple
        simp only [badSet, Set.mem_ofPred_eq, Set.mem_univ_pi]
        constructor
        · intro h j
          exact h j x₁ (by simp) x₂ (by simp)
        · intro h j y₁ hy₁ y₂ hy₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂
          rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl
          · rfl
          · exact h j
          · exact (h j).symm
          · rfl
      rw [hbad_eq, Measure.pi_pi]
      have hsep_ge : ENNReal.ofReal δ ≤ μ {c' : ↥C | c'.val x₁ ≠ c'.val x₂} :=
        pairwise_column_separation hcov hα (hF x₁ hx₁ x₂ hx₂ hne)
      have heq_compl :
          {c' : ↥C | c'.val x₁ = c'.val x₂} = ({c' : ↥C | c'.val x₁ ≠ c'.val x₂})ᶜ := by
        ext c'; simp
      have hagree_le : μ {c' : ↥C | c'.val x₁ = c'.val x₂} ≤ ENNReal.ofReal (1 - δ) := by
        rw [heq_compl, prob_compl_eq_one_sub (measurableSet_sep C x₁ x₂),
          ENNReal.ofReal_sub 1 hδ0.le, ENNReal.ofReal_one]
        exact tsub_le_tsub_left hsep_ge 1
      calc
        ∏ _j : Fin k, μ {c' : ↥C | c'.val x₁ = c'.val x₂}
          ≤ ∏ _j : Fin k, ENNReal.ofReal (1 - δ) :=
            Finset.prod_le_prod fun _ _ => hagree_le
        _ = (ENNReal.ofReal (1 - δ)) ^ k := by simp
        _ = ENNReal.ofReal ((1 - δ) ^ k) := (ENNReal.ofReal_pow (by linarith) k).symm
    -- Union bound over all C(N, 2) unordered pairs in F.
    have hunion_lt : μk (⋃ p ∈ F.powersetCard 2, badSet p) < 1 := by
      have hsub :
          μk (⋃ p ∈ F.powersetCard 2, badSet p) ≤
            ∑ p ∈ F.powersetCard 2, μk (badSet p) :=
        measure_biUnion_finset_le _ _
      have hsum :
          ∑ p ∈ F.powersetCard 2, μk (badSet p) ≤
            ENNReal.ofReal ((N.choose 2 : ℝ) * (1 - δ) ^ k) := by
        calc
          ∑ p ∈ F.powersetCard 2, μk (badSet p)
            ≤ ∑ _p ∈ F.powersetCard 2, ENNReal.ofReal ((1 - δ) ^ k) := Finset.sum_le_sum hbad_le
          _ = ((F.powersetCard 2).card : ℝ≥0∞) * ENNReal.ofReal ((1 - δ) ^ k) := by
              simp [nsmul_eq_mul]
          _ = (N.choose 2 : ℝ≥0∞) * ENNReal.ofReal ((1 - δ) ^ k) := by
              rw [Finset.card_powersetCard, ← hN_def]
          _ = ENNReal.ofReal ((N.choose 2 : ℝ) * (1 - δ) ^ k) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      have hreal_lt : (N.choose 2 : ℝ) * (1 - δ) ^ k < 1 := by
        have hch : (N.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
          rw [Nat.choose_two_right]
          have hmul : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
          have hdiv : ((N * (N - 1) / 2 : ℕ) : ℝ) ≤ ((N * (N - 1) : ℕ) : ℝ) / 2 :=
            Nat.cast_div_le
          have hcast : ((N * (N - 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
            rw [sq]
            exact_mod_cast hmul
          linarith
        have hpow : (1 - δ) ^ k ≤ ((N : ℝ) ^ 2)⁻¹ := by
          calc
            (1 - δ) ^ k ≤ (Real.exp (-δ)) ^ k :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-δ)]) k
            _ = Real.exp (-((k : ℝ) * δ)) := by
              rw [← Real.exp_natCast_mul]
              congr 1; ring
            _ ≤ Real.exp (-(2 * Real.log (N : ℝ))) := by
              refine Real.exp_le_exp.mpr ?_
              have hkd : 2 * Real.log (N : ℝ) ≤ (k : ℝ) * δ := by
                have hmul := mul_le_mul_of_nonneg_right hk_ge hδ0.le
                rw [mul_right_comm, div_mul_cancel₀ _ hδ0.ne'] at hmul
                exact hmul
              linarith
            _ = ((N : ℝ) ^ 2)⁻¹ := by
              rw [Real.exp_neg,
                show (2 : ℝ) * Real.log (N : ℝ) = ((2 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num,
                Real.exp_natCast_mul, Real.exp_log hN_pos]
        have hNsq_ne : (N : ℝ) ^ 2 ≠ 0 := by positivity
        calc
          (N.choose 2 : ℝ) * (1 - δ) ^ k
            ≤ ((N : ℝ) ^ 2 / 2) * ((N : ℝ) ^ 2)⁻¹ :=
              mul_le_mul hch hpow (pow_nonneg (by linarith) k) (by positivity)
          _ = 1 / 2 := by field_simp [hNsq_ne]
          _ < 1 := by norm_num
      calc
        μk (⋃ p ∈ F.powersetCard 2, badSet p)
          ≤ ENNReal.ofReal ((N.choose 2 : ℝ) * (1 - δ) ^ k) := hsub.trans hsum
        _ < ENNReal.ofReal 1 :=
            (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hreal_lt
        _ = 1 := ENNReal.ofReal_one
    -- Therefore some tuple : Fin k → ↥C separates every distinct pair in F.
    have hex : ∃ tuple : Fin k → ↥C, tuple ∉ ⋃ p ∈ F.powersetCard 2, badSet p := by
      by_contra hall
      push Not at hall
      have huniv : (⋃ p ∈ F.powersetCard 2, badSet p) = Set.univ :=
        Set.eq_univ_of_forall hall
      rw [huniv, measure_univ] at hunion_lt
      exact lt_irrefl 1 hunion_lt
    obtain ⟨tuple, htuple⟩ := hex
    -- Define the trace of each x ∈ F on the k sampled concepts.
    let trace : X → Finset (Fin k) := fun x => Finset.univ.filter fun j => (tuple j).val x = true
    have htrace_inj : Set.InjOn trace (F : Set X) := by
      intro x₁ hx₁ x₂ hx₂ heq
      by_contra hne
      have hmem : ({x₁, x₂} : Finset X) ∈ F.powersetCard 2 := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hne⟩
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have hnot : tuple ∉ badSet {x₁, x₂} := fun hb =>
        htuple (Set.mem_biUnion hmem hb)
      simp only [badSet, Set.mem_ofPred_eq, not_forall] at hnot
      obtain ⟨j, y₁, hy₁, y₂, hy₂, hneq⟩ := hnot
      have hj_eq : (tuple j).val x₁ = (tuple j).val x₂ := by
        have hiff : j ∈ trace x₁ ↔ j ∈ trace x₂ := by rw [heq]
        simp only [trace, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
        cases h1 : (tuple j).val x₁ <;> cases h2 : (tuple j).val x₂ <;> simp_all
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂
      rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl
      · exact hneq rfl
      · exact hneq hj_eq
      · exact hneq hj_eq.symm
      · exact hneq rfl
    let 𝒜 : Finset (Finset (Fin k)) := F.image trace
    have h𝒜_card : 𝒜.card = N := Finset.card_image_of_injOn htrace_inj
    -- Bound 𝒜.vcDim ≤ dstar via dual shattering.
    have h𝒜_vc : 𝒜.vcDim ≤ dstar := by
      unfold Finset.vcDim
      refine Finset.sup_le fun S hS => ?_
      have hshat : 𝒜.Shatters S := Finset.mem_shatterer.mp hS
      let m := S.card
      let e : Fin m ≃ ↥S := S.equivFin.symm
      have hdual_m : DualShatters C m := by
        refine ⟨fun i => (tuple (e i).1).val, fun i => (tuple (e i).1).2, fun z => ?_⟩
        let T : Finset (Fin k) := S.filter fun j => ∃ hj : j ∈ S, z (e.symm ⟨j, hj⟩) = true
        have hTS : T ⊆ S := Finset.filter_subset _ _
        obtain ⟨u, hu𝒜, huS⟩ := hshat hTS
        obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hu𝒜
        refine ⟨x, fun i => ?_⟩
        have hmemS : (e i).1 ∈ S := (e i).2
        have hiff1 : (tuple (e i).1).val x = true ↔ (e i).1 ∈ S ∩ trace x := by
          simp [trace, hmemS]
        have hiff2 : (e i).1 ∈ T ↔ z i = true := by
          simp only [T, Finset.mem_filter, hmemS, true_and, exists_prop, e.symm_apply_apply]
        rw [huS] at hiff1
        have hiff := hiff1.trans hiff2
        cases h1 : (tuple (e i).1).val x <;> cases h2 : z i <;> simp_all
      exact hdual m hdual_m
    -- Apply Mathlib's Sauer–Shelah lemma!
    have hN_le_sum : N ≤ ∑ j ∈ Finset.Iic dstar, k.choose j := by
      calc
        N = 𝒜.card := h𝒜_card.symm
        _ ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
        _ ≤ ∑ j ∈ Finset.Iic 𝒜.vcDim, (Fintype.card (Fin k)).choose j :=
            Finset.card_shatterer_le_sum_vcDim
        _ = ∑ j ∈ Finset.Iic 𝒜.vcDim, k.choose j := by simp
        _ ≤ ∑ j ∈ Finset.Iic dstar, k.choose j :=
            Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr h𝒜_vc)
    -- Case split: k ≤ dstar vs dstar < k.
    by_cases hkd : k ≤ dstar
    · have hN_le_pow : N ≤ 2 ^ dstar := by
        calc
          N ≤ ∑ j ∈ Finset.Iic dstar, k.choose j := hN_le_sum
          _ = ∑ j ∈ Finset.range (k + 1), k.choose j := by
              refine (Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)).symm
              · exact Finset.mem_Iic.mpr ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hkd)
              · exact Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (fun hle => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))))
          _ = 2 ^ k := Nat.sum_range_choose k
          _ ≤ 2 ^ dstar := Nat.pow_le_pow_right (by norm_num) hkd
      have hlog : Real.log (N : ℝ) ≤ (dstar : ℝ) * Real.log 2 := by
        have hcast : (N : ℝ) ≤ (2 : ℝ) ^ dstar := by exact_mod_cast hN_le_pow
        calc
          Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ dstar) := Real.log_le_log hN_pos hcast
          _ = (dstar : ℝ) * Real.log 2 := Real.log_pow 2 dstar
      have hd_nn : (0 : ℝ) ≤ (dstar : ℝ) := Nat.cast_nonneg dstar
      refine hlog.trans (mul_le_mul_of_nonneg_left ?_ hd_nn)
      linarith
    · push Not at hkd
      have hN_pow : (N : ℝ) ≤ (Real.exp 1 * (k : ℝ) / (dstar : ℝ)) ^ dstar := by
        have hcast : (N : ℝ) ≤ ((∑ j ∈ Finset.Iic dstar, k.choose j : ℕ) : ℝ) := by
          exact_mod_cast hN_le_sum
        exact hcast.trans (sum_choose_le_exp_pow hdstar hkd.le)
      have hd_pos : (0 : ℝ) < (dstar : ℝ) := by positivity
      set u : ℝ := Real.log (N : ℝ) / (dstar : ℝ) with hu_def
      have hu_pos : 0 < u := div_pos hlogN_pos hd_pos
      have hbase_le :
          Real.exp 1 * (k : ℝ) / (dstar : ℝ) ≤ (2 * Real.exp 1 / δ) * (u + 1) := by
        have hk_bound : (k : ℝ) ≤ (2 / δ) * ((dstar : ℝ) * u) + 1 := by
          have hdu : (dstar : ℝ) * u = Real.log (N : ℝ) := mul_div_cancel₀ _ hd_pos.ne'
          rw [hdu]
          exact hk_lt.le
        have h1_le : (1 : ℝ) / (dstar : ℝ) ≤ 2 / δ := by
          have h1 : (1 : ℝ) / (dstar : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hdstar)
          have h2 : (1 : ℝ) ≤ 2 / δ := (one_le_div hδ0).mpr (by linarith)
          exact h1.trans h2
        calc
          Real.exp 1 * (k : ℝ) / (dstar : ℝ)
            ≤ Real.exp 1 * ((2 / δ) * ((dstar : ℝ) * u) + 1) / (dstar : ℝ) := by gcongr
          _ = (2 * Real.exp 1 / δ) * u + Real.exp 1 * (1 / (dstar : ℝ)) := by
              field_simp [hd_pos.ne', hδ0.ne']
          _ ≤ (2 * Real.exp 1 / δ) * u + Real.exp 1 * (2 / δ) := by
              gcongr
          _ = (2 * Real.exp 1 / δ) * (u + 1) := by ring
      have hN_pow2 : (N : ℝ) ≤ ((2 * Real.exp 1 / δ) * (u + 1)) ^ dstar :=
        hN_pow.trans (pow_le_pow_left₀ (by positivity) hbase_le dstar)
      have hlogN_le :
          Real.log (N : ℝ) ≤ (dstar : ℝ) * Real.log ((2 * Real.exp 1 / δ) * (u + 1)) := by
        calc
          Real.log (N : ℝ) ≤ Real.log (((2 * Real.exp 1 / δ) * (u + 1)) ^ dstar) :=
            Real.log_le_log hN_pos hN_pow2
          _ = (dstar : ℝ) * Real.log ((2 * Real.exp 1 / δ) * (u + 1)) := Real.log_pow _ dstar
      have hu_le : u ≤ Real.log (2 * Real.exp 1 / δ) + Real.log (u + 1) := by
        have h1 : u ≤ Real.log ((2 * Real.exp 1 / δ) * (u + 1)) := by
          rw [hu_def, div_le_iff₀ hd_pos, mul_comm]
          exact hlogN_le
        rwa [Real.log_mul (by positivity) (by positivity)] at h1
      have hlog_u1 : Real.log (u + 1) ≤ u / 2 + Real.log 2 - 1 / 2 := by
        have h := Real.log_le_sub_one_of_pos (show 0 < (u + 1) / 2 by positivity)
        rw [Real.log_div (by positivity) (by norm_num)] at h
        linarith
      have hlog_const : Real.log (2 * Real.exp 1 / δ) = Real.log 2 + 1 + Real.log (1 / δ) := by
        have hrew : 2 * Real.exp 1 / δ = (2 * Real.exp 1) * (1 / δ) := by ring
        rw [hrew, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
      have hu_final : u ≤ 2 * Real.log (1 / δ) + 4 * Real.log 2 + 1 := by linarith
      have hmono := Real.log_le_log (by positivity : 0 < u + 1)
        (by linarith : u + 1 ≤ 2 * Real.log (1 / δ) + 4 * Real.log 2 + 2)
      have hu_sharp :
          u ≤ Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) +
            Real.log 2 + 1 := by linarith
      have := mul_le_mul_of_nonneg_left hu_sharp hd_pos.le
      rwa [hu_def, mul_div_cancel₀ _ hd_pos.ne'] at this

/-- Binary entropy in natural logarithms: `h_e(α) = -α ln α - (1 - α) ln(1 - α) = H₂(α) ln 2`. -/
noncomputable def binEntNat (α : ℝ) : ℝ :=
  -(α * Real.log α + (1 - α) * Real.log (1 - α))

/-- Exact identity relating `ln 2 - binEntNat α` to the KL divergence `KL(Bern(α) ‖ Bern(1/2))`
via `DPTheory.Information`'s `klFun`, yielding `0 < ln 2 - binEntNat α` for `α ∈ (0, 1/2)`. -/
lemma log_two_sub_binEntNat_pos {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    0 < Real.log 2 - binEntNat α := by
  have h1α : 0 < 1 - α := by linarith
  have hid :
      Real.log 2 - binEntNat α =
        (1 / 2 : ℝ) * InformationTheory.klFun (2 * α) +
        (1 / 2 : ℝ) * InformationTheory.klFun (2 * (1 - α)) := by
    unfold binEntNat InformationTheory.klFun
    rw [Real.log_mul (by norm_num) hα0.ne', Real.log_mul (by norm_num) h1α.ne']
    ring
  rw [hid]
  have h1_raw : 3 * (2 * α - 1) ^ 2 ≤ (2 * (2 * α) + 4) * InformationTheory.klFun (2 * α) :=
    three_mul_sq_le_klFun (by positivity)
  have h2_raw : 3 * (2 * (1 - α) - 1) ^ 2 ≤
      (2 * (2 * (1 - α)) + 4) * InformationTheory.klFun (2 * (1 - α)) :=
    three_mul_sq_le_klFun (by positivity)
  have h1_pos : 0 < InformationTheory.klFun (2 * α) := by
    have hne : 2 * α - 1 ≠ 0 := by linarith
    have hsq : 0 < (2 * α - 1) ^ 2 := sq_pos_of_ne_zero hne
    have hden : 0 < 2 * (2 * α) + 4 := by positivity
    nlinarith
  have h2_nn : 0 ≤ InformationTheory.klFun (2 * (1 - α)) := by
    have hsq : 0 ≤ (2 * (1 - α) - 1) ^ 2 := sq_nonneg _
    have hden : 0 < 2 * (2 * (1 - α)) + 4 := by positivity
    nlinarith
  linarith

/-- Binomial tail bound via binary entropy:
`∑_{j ≤ ⌊α d⌋} C(d, j) ≤ exp(d * binEntNat α)` for `α ∈ (0, 1/2)`. -/
lemma sum_choose_le_exp_binEntNat {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) (d : ℕ) :
    ((∑ j ∈ Finset.Iic (Nat.floor (α * (d : ℝ))), d.choose j : ℕ) : ℝ) ≤
      Real.exp ((d : ℝ) * binEntNat α) := by
  have h1α : 0 < 1 - α := by linarith
  have hlog_lt : Real.log α < Real.log (1 - α) := Real.log_lt_log hα0 (by linarith)
  have hfloor_le : Nat.floor (α * (d : ℝ)) ≤ d := by
    refine Nat.floor_le_of_le ?_
    have : α * (d : ℝ) ≤ 1 * (d : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d)
    linarith
  have hterm : ∀ j ∈ Finset.Iic (Nat.floor (α * (d : ℝ))),
      Real.exp (-((d : ℝ) * binEntNat α)) ≤ α ^ j * (1 - α) ^ (d - j) := by
    intro j hj
    have hj_fl : j ≤ Nat.floor (α * (d : ℝ)) := Finset.mem_Iic.mp hj
    have hjd : j ≤ d := hj_fl.trans hfloor_le
    have hj_real : (j : ℝ) ≤ α * (d : ℝ) :=
      (Nat.cast_le.mpr hj_fl).trans (Nat.floor_le (by positivity))
    have hpow_eq :
        α ^ j * (1 - α) ^ (d - j) =
          Real.exp ((j : ℝ) * Real.log α + ((d : ℝ) - (j : ℝ)) * Real.log (1 - α)) := by
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hα0]
      congr 1
      have hcast : ((d : ℝ) - (j : ℝ)) = ((d - j : ℕ) : ℝ) := (Nat.cast_sub hjd).symm
      rw [hcast, Real.exp_natCast_mul, Real.exp_log h1α]
    rw [hpow_eq]
    refine Real.exp_le_exp.mpr ?_
    unfold binEntNat
    have hdiff : 0 ≤ (α * (d : ℝ) - (j : ℝ)) * (Real.log (1 - α) - Real.log α) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hprod :
      Real.exp (-((d : ℝ) * binEntNat α)) *
        ((∑ j ∈ Finset.Iic (Nat.floor (α * (d : ℝ))), d.choose j : ℕ) : ℝ) ≤ 1 := by
    calc
      Real.exp (-((d : ℝ) * binEntNat α)) *
          ((∑ j ∈ Finset.Iic (Nat.floor (α * (d : ℝ))), d.choose j : ℕ) : ℝ)
        = ∑ j ∈ Finset.Iic (Nat.floor (α * (d : ℝ))),
            (d.choose j : ℝ) * Real.exp (-((d : ℝ) * binEntNat α)) := by
          rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ ≤ ∑ j ∈ Finset.Iic (Nat.floor (α * (d : ℝ))),
            (d.choose j : ℝ) * (α ^ j * (1 - α) ^ (d - j)) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (d + 1),
            (d.choose j : ℝ) * (α ^ j * (1 - α) ^ (d - j)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => by positivity)
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Iic.mp hj).trans hfloor_le))
      _ = (α + (1 - α)) ^ d := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 1 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg ((d : ℝ) * binEntNat α))
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- `PrimalShatters C S` means the concept class `C` realizes all `2^|S|` labelings of `S`. -/
def PrimalShatters {X : Type*} (C : Set (X → Bool)) (S : Finset X) : Prop :=
  ∀ f : ↥S → Bool, ∃ c ∈ C, ∀ x : ↥S, c x.1 = f x

/-- **Primal VC Bound (Paper 5, Eq. (1))**:
If `μ` is a `δ`-fractional `α`-cover of `C` (`0 < α < 1/2`, `0 < δ ≤ 1`) and `C` shatters `S`,
then `|S| ≤ ln(1 / δ) / (ln 2 - binEntNat α)`. -/
theorem primal_vc_bound {X : Type*} [DecidableEq X]
    {C H : Set (X → Bool)} {α δ : ℝ} {μ : Measure ↥H}
    (hcov : IsFracCover C H α δ μ) (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {S : Finset X} (hshat : PrimalShatters C S) :
    (S.card : ℝ) ≤ Real.log (1 / δ) / (Real.log 2 - binEntNat α) := by
  classical
  have : IsProbabilityMeasure μ := hcov.1
  have hgap : 0 < Real.log 2 - binEntNat α := log_two_sub_binEntNat_pos hα0 hαhalf
  by_cases hS : S.Nonempty
  · choose c hcC hcf using hshat
    let D : FinDist X := FinDist.uniform S hS
    set d : ℕ := S.card with hd_def
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have : 0 < S.card := Finset.card_pos.mpr hS
      positivity
    -- Pointwise count bound: every h ∈ H lies in at most ∑_{j ≤ ⌊α d⌋} C(d, j) balls.
    have hpoint : ∀ h : ↥H,
        ∑ f : ↥S → Bool, (errorBall H D (c f) α).indicator (1 : ↥H → ℝ≥0∞) h ≤
          ENNReal.ofReal (Real.exp ((d : ℝ) * binEntNat α)) := by
      intro h
      let goodF : Finset (↥S → Bool) := Finset.univ.filter fun f => h ∈ errorBall H D (c f) α
      have hcard_good : goodF.card ≤ ∑ j ∈ Finset.Iic (Nat.floor (α * (d : ℝ))), d.choose j := by
        let diffSet : (↥S → Bool) → Finset ↥S :=
          fun f => Finset.univ.filter fun x : ↥S => h.val x.1 ≠ f x
        have hdiff_inj : Function.Injective diffSet := by
          intro f₁ f₂ heq
          funext x
          have hiff : x ∈ diffSet f₁ ↔ x ∈ diffSet f₂ := by rw [heq]
          simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
          cases h1 : f₁ x <;> cases h2 : f₂ x <;> cases hh : h.val x.1 <;> simp_all
        let target : Finset (Finset ↥S) :=
          (Finset.Iic (Nat.floor (α * (d : ℝ)))).biUnion fun j => Finset.univ.powersetCard j
        have hsub : goodF.image diffSet ⊆ target := by
          intro T hT
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hT
          have herr : trueErr D (c f) h.val ≤ α := (Finset.mem_filter.mp hf).2
          have herr_eq : trueErr D (c f) h.val = (d : ℝ)⁻¹ * ((diffSet f).card : ℝ) := by
            rw [trueErr_uniform, ← hd_def]
            congr 1
            have h1 :
                (∑ x ∈ S, if h.val x ≠ c f x then (1 : ℝ) else 0) =
                  ∑ x : ↥S, if h.val x.1 ≠ f x then (1 : ℝ) else 0 := by
              rw [← Finset.sum_attach S]
              refine Finset.sum_congr rfl fun x _ => by rw [hcf f x]
            rw [h1, Finset.sum_boole]
          have hle_real : ((diffSet f).card : ℝ) ≤ α * (d : ℝ) := by
            rw [herr_eq, inv_mul_le_iff₀ hd_pos, mul_comm] at herr
            exact herr
          have hle_fl : (diffSet f).card ≤ Nat.floor (α * (d : ℝ)) :=
            Nat.le_floor hle_real
          exact Finset.mem_biUnion.mpr ⟨(diffSet f).card, Finset.mem_Iic.mpr hle_fl,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
        calc
          goodF.card = (goodF.image diffSet).card :=
            (Finset.card_image_of_injective goodF hdiff_inj).symm
          _ ≤ target.card := Finset.card_le_card hsub
          _ ≤ ∑ j ∈ Finset.Iic (Nat.floor (α * (d : ℝ))),
                (Finset.univ.powersetCard j : Finset (Finset ↥S)).card := Finset.card_biUnion_le
          _ = ∑ j ∈ Finset.Iic (Nat.floor (α * (d : ℝ))), d.choose j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, ← hd_def]
      have hsum_eq :
          ∑ f : ↥S → Bool, (errorBall H D (c f) α).indicator (1 : ↥H → ℝ≥0∞) h =
            (goodF.card : ℝ≥0∞) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf : h ∈ errorBall H D (c f) α <;> simp [hf]
      rw [hsum_eq, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcast : (goodF.card : ℝ) ≤
          ((∑ j ∈ Finset.Iic (Nat.floor (α * (d : ℝ))), d.choose j : ℕ) : ℝ) := by
        exact_mod_cast hcard_good
      exact hcast.trans (sum_choose_le_exp_binEntNat hα0 hαhalf d)
    -- Integrate over h ~ μ.
    have hint_le :
        ∑ f : ↥S → Bool, μ (errorBall H D (c f) α) ≤
          ENNReal.ofReal (Real.exp ((d : ℝ) * binEntNat α)) := by
      calc
        ∑ f : ↥S → Bool, μ (errorBall H D (c f) α)
          = ∑ f : ↥S → Bool, ∫⁻ h, (errorBall H D (c f) α).indicator (1 : ↥H → ℝ≥0∞) h ∂μ := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [lintegral_indicator_one (measurableSet_errorBall H D (c f) α)]
        _ = ∫⁻ h, (∑ f : ↥S → Bool, (errorBall H D (c f) α).indicator (1 : ↥H → ℝ≥0∞) h) ∂μ := by
            have hts := lintegral_tsum (μ := μ) (f := fun (f : ↥S → Bool) (h : ↥H) =>
              (errorBall H D (c f) α).indicator (1 : ↥H → ℝ≥0∞) h)
              (fun f => (measurable_one.indicator (measurableSet_errorBall H D (c f) α)).aemeasurable)
            simp_rw [tsum_fintype] at hts
            exact hts.symm
        _ ≤ ∫⁻ _h, ENNReal.ofReal (Real.exp ((d : ℝ) * binEntNat α)) ∂μ := lintegral_mono hpoint
        _ = ENNReal.ofReal (Real.exp ((d : ℝ) * binEntNat α)) := by simp
    have hlow :
        ENNReal.ofReal ((2 : ℝ) ^ d * δ) ≤ ∑ f : ↥S → Bool, μ (errorBall H D (c f) α) := by
      have hcard_fun : Fintype.card (↥S → Bool) = 2 ^ d := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hd_def]
      calc
        ENNReal.ofReal ((2 : ℝ) ^ d * δ)
          = (2 ^ d : ℝ≥0∞) * ENNReal.ofReal δ := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
              ENNReal.ofReal_ofNat]
        _ = ∑ _f : ↥S → Bool, ENNReal.ofReal δ := by
            rw [Finset.sum_const, Finset.card_univ, hcard_fun, nsmul_eq_mul]
            norm_cast
        _ ≤ ∑ f : ↥S → Bool, μ (errorBall H D (c f) α) :=
            Finset.sum_le_sum fun f _ => hcov.2 (c f) (hcC f) D
    have hreal : (2 : ℝ) ^ d * δ ≤ Real.exp ((d : ℝ) * binEntNat α) :=
      (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp (hlow.trans hint_le)
    have hlog := Real.log_le_log (by positivity) hreal
    rw [Real.log_mul (by positivity) hδ0.ne', Real.log_pow, Real.log_exp] at hlog
    have hlogδ : Real.log δ = -Real.log (1 / δ) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [hlogδ] at hlog
    rw [le_div_iff₀ hgap]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [Finset.card_empty, Nat.cast_zero]
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    exact div_nonneg hlogδ_nn hgap.le

/-- **Theorem 3.2, Concept-Class Half (Dual-VC × Primal-VC Packing Bound on `|C|`)**:
If `μ` is a proper `δ`-fractional `α`-cover of a finite concept class `C` (`α < 1/2`, `0 < δ ≤ 1`),
`d ≥ 1` upper-bounds the primal VC dimension of `C`, and `d* ≥ 1` upper-bounds the dual VC
dimension of `C`, then
`ln |C| ≤ d * d* * (k' + ln(2 k' + 4 ln 2 + 2) + ln 2 + 2)` where `k' = ln(1 / δ)`.
Equivalently, `ln(1 / δ) ≥ ln |C| / (d * d*) - (ln(2 k' + 4 ln 2 + 2) + ln 2 + 2)`.
As in `dual_vc_packing_bound`, this achieves leading coefficient `1` on `k'`, differing from
Theorem 3.2 of `sources/prob05_book.tex` (`d * d* * (k' + 3 + 2 ln 2)`) by
`ln(2 k' + 4 ln 2 + 2) - (1 + ln 2)` due to using probabilistic Sauer–Shelah instead of Haussler's
packing lemma. -/
theorem dual_vc_packing_bound_class {X : Type*} [DecidableEq X]
    (C : Finset (X → Bool))
    {α δ : ℝ} {μ : Measure ↥(C : Set (X → Bool))}
    (hcov : IsFracCover (C : Set (X → Bool)) (C : Set (X → Bool)) α δ μ)
    (hα : α < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {d dstar : ℕ} (hd : 1 ≤ d) (hdstar : 1 ≤ dstar)
    (hprimal : ∀ S : Finset X, PrimalShatters (C : Set (X → Bool)) S → S.card ≤ d)
    (hdual : ∀ m, DualShatters (C : Set (X → Bool)) m → m ≤ dstar) :
    Real.log (C.card : ℝ) ≤
      (d : ℝ) * (dstar : ℝ) *
        (Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) +
          Real.log 2 + 2) := by
  classical
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL0 : 0 ≤ Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) :=
    Real.log_nonneg (by linarith)
  by_cases hcard : C.card ≤ 1
  · have hlog_le : Real.log (C.card : ℝ) ≤ 0 := by
      interval_cases h : C.card <;> simp
    exact hlog_le.trans (by positivity)
  · push Not at hcard
    -- Step 1: Extract a finite set F of pairwise C-distinguishable representatives separating C.
    let sig : X → (↥C → Bool) := fun x c => c.1 x
    let sigRange : Finset (↥C → Bool) := (Set.range sig).toFinset
    let rep : (↥C → Bool) → X := fun s =>
      if h : ∃ x : X, sig x = s then Classical.choose h else
        Classical.choose (show ∃ x : X, True from by
          obtain ⟨c₁, _, c₂, _, hne⟩ := Finset.one_lt_card.mp hcard
          obtain ⟨x, _⟩ := Function.ne_iff.mp hne
          exact ⟨x, trivial⟩)
    have hrep_spec : ∀ s ∈ sigRange, sig (rep s) = s := by
      intro s hs
      have hex : ∃ x : X, sig x = s := Set.mem_toFinset.mp hs
      simp only [rep, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    let F : Finset X := sigRange.image rep
    have hF_dist : ∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ∃ c ∈ (C : Set (X → Bool)), c x₁ ≠ c x₂ := by
      intro x₁ hx₁ x₂ hx₂ hne
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hx₂
      have hsne : s₁ ≠ s₂ := fun h => hne (by rw [h])
      obtain ⟨c, hcne⟩ := Function.ne_iff.mp hsne
      refine ⟨c.1, c.2, ?_⟩
      have h1 : c.1 (rep s₁) = s₁ c := congrFun (hrep_spec s₁ hs₁) c
      have h2 : c.1 (rep s₂) = s₂ c := congrFun (hrep_spec s₂ hs₂) c
      rw [h1, h2]
      exact hcne
    -- Step 2: Embed C into Finset ↥F via c ↦ {x ∈ F | c x = true}.
    let restrict : (X → Bool) → Finset ↥F :=
      fun c => Finset.univ.filter fun x : ↥F => c x.1 = true
    have hrest_inj : Set.InjOn restrict (C : Set (X → Bool)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      funext x
      let s : ↥C → Bool := sig x
      have hs : s ∈ sigRange := Set.mem_toFinset.mpr ⟨x, rfl⟩
      have hmemF : rep s ∈ F := Finset.mem_image.mpr ⟨s, hs, rfl⟩
      have h1 : c₁ (rep s) = c₁ x := congrFun (hrep_spec s hs) ⟨c₁, hc₁⟩
      have h2 : c₂ (rep s) = c₂ x := congrFun (hrep_spec s hs) ⟨c₂, hc₂⟩
      have hiff : (⟨rep s, hmemF⟩ : ↥F) ∈ restrict c₁ ↔ (⟨rep s, hmemF⟩ : ↥F) ∈ restrict c₂ := by
        rw [heq]
      simp only [restrict, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      rw [← h1, ← h2]
      cases ha : c₁ (rep s) <;> cases hb : c₂ (rep s) <;> simp_all
    let ℬ : Finset (Finset ↥F) := C.image restrict
    have hℬ_card : ℬ.card = C.card := Finset.card_image_of_injOn hrest_inj
    set d₀ : ℕ := ℬ.vcDim with hd₀_def
    have hℬ_ne : ℬ.Nonempty := Finset.card_pos.mp (by omega)
    have hshat_ne : ℬ.shatterer.Nonempty :=
      ⟨∅, Finset.mem_shatterer.mpr (Finset.shatters_empty.mpr hℬ_ne)⟩
    obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_mem_eq_sup' hshat_ne Finset.card
    have hS₀_card : S₀.card = d₀ := by
      rw [hd₀_def, Finset.vcDim]
      have hsup : ℬ.shatterer.sup Finset.card = ℬ.shatterer.sup' hshat_ne Finset.card :=
        (Finset.sup'_eq_sup hshat_ne Finset.card).symm
      rw [hsup, hS₀_max]
    have hd₀_ge1 : 1 ≤ d₀ := by
      by_contra hd0
      have hd_eq0 : d₀ = 0 := by omega
      have hle1 : C.card ≤ 1 := by
        calc
          C.card = ℬ.card := hℬ_card.symm
          _ ≤ ℬ.shatterer.card := Finset.card_le_card_shatterer ℬ
          _ ≤ ∑ j ∈ Finset.Iic ℬ.vcDim, (Fintype.card ↥F).choose j :=
              Finset.card_shatterer_le_sum_vcDim
          _ = ∑ j ∈ Finset.Iic 0, F.card.choose j := by rw [← hd₀_def, hd_eq0, Fintype.card_coe]
          _ = 1 := by simp
      omega
    have hd₀_le_F : d₀ ≤ F.card := by
      rw [← hS₀_card]
      calc
        S₀.card ≤ (Finset.univ : Finset ↥F).card := Finset.card_le_card (Finset.subset_univ _)
        _ = F.card := by simp
    have hS₀_primal : PrimalShatters (C : Set (X → Bool)) (S₀.image Subtype.val) := by
      have hS₀_shat : ℬ.Shatters S₀ := Finset.mem_shatterer.mp hS₀_mem
      intro f
      let T : Finset ↥F :=
        S₀.filter fun x => ∃ hx : x ∈ S₀, f ⟨x.1, Finset.mem_image_of_mem _ hx⟩ = true
      have hTS₀ : T ⊆ S₀ := Finset.filter_subset _ S₀
      obtain ⟨u, huℬ, huS⟩ := hS₀_shat hTS₀
      obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp huℬ
      refine ⟨c, hcC, fun y => ?_⟩
      obtain ⟨x, hxS, hxy⟩ := Finset.mem_image.mp y.2
      have hy_eq : y = ⟨x.1, Finset.mem_image_of_mem _ hxS⟩ := Subtype.ext hxy.symm
      rw [hy_eq]
      have hiff1 : c x.1 = true ↔ x ∈ S₀ ∩ restrict c := by simp [restrict, hxS]
      have hiff2 : x ∈ T ↔ f ⟨x.1, Finset.mem_image_of_mem _ hxS⟩ = true := by simp [T, hxS]
      rw [huS] at hiff1
      have hiff := hiff1.trans hiff2
      cases h1 : c x.1 <;> cases h2 : f ⟨x.1, Finset.mem_image_of_mem _ hxS⟩ <;> simp_all
    have hd₀_le_d : d₀ ≤ d := by
      have hcard_img : (S₀.image Subtype.val).card = d₀ := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hS₀_card]
      simpa [hcard_img] using hprimal (S₀.image Subtype.val) hS₀_primal
    -- Step 3: Sauer–Shelah on C over F, then combine with dual_vc_packing_bound.
    have hC_sauer : (C.card : ℝ) ≤ (Real.exp 1 * (F.card : ℝ) / (d₀ : ℝ)) ^ d₀ := by
      have hnat : C.card ≤ ∑ j ∈ Finset.Iic d₀, F.card.choose j := by
        calc
          C.card = ℬ.card := hℬ_card.symm
          _ ≤ ℬ.shatterer.card := Finset.card_le_card_shatterer ℬ
          _ ≤ ∑ j ∈ Finset.Iic ℬ.vcDim, (Fintype.card ↥F).choose j :=
              Finset.card_shatterer_le_sum_vcDim
          _ = ∑ j ∈ Finset.Iic d₀, F.card.choose j := by rw [← hd₀_def, Fintype.card_coe]
      have hcast : (C.card : ℝ) ≤ ((∑ j ∈ Finset.Iic d₀, F.card.choose j : ℕ) : ℝ) := by
        exact_mod_cast hnat
      exact hcast.trans (sum_choose_le_exp_pow hd₀_ge1 hd₀_le_F)
    have hF_ge1 : 1 ≤ F.card := hd₀_ge1.trans hd₀_le_F
    have hF_pos : (0 : ℝ) < (F.card : ℝ) := by positivity
    have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
    have hC_pos : (0 : ℝ) < (C.card : ℝ) := by positivity
    have hlogC_le_d₀ : Real.log (C.card : ℝ) ≤ (d₀ : ℝ) * (Real.log (F.card : ℝ) + 1) := by
      have hlog := Real.log_le_log hC_pos hC_sauer
      rw [Real.log_pow, Real.log_div (by positivity) hd₀_pos.ne',
        Real.log_mul (Real.exp_pos 1).ne' hF_pos.ne', Real.log_exp] at hlog
      have hlogd₀_nn : 0 ≤ Real.log (d₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hd₀_ge1)
      nlinarith
    have hlogF_nn : 0 ≤ Real.log (F.card : ℝ) := Real.log_nonneg (by exact_mod_cast hF_ge1)
    have hlogC_le_d : Real.log (C.card : ℝ) ≤ (d : ℝ) * (Real.log (F.card : ℝ) + 1) :=
      hlogC_le_d₀.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd₀_le_d) (by linarith))
    have hpack := dual_vc_packing_bound hcov hα hδ0 hδ1 hdstar hdual F hF_dist
    have hdstar_ge1R : (1 : ℝ) ≤ (dstar : ℝ) := by exact_mod_cast hdstar
    have hlogF_plus1 :
        Real.log (F.card : ℝ) + 1 ≤
          (dstar : ℝ) *
            (Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) +
              Real.log 2 + 2) := by
      linarith
    calc
      Real.log (C.card : ℝ)
        ≤ (d : ℝ) * (Real.log (F.card : ℝ) + 1) := hlogC_le_d
      _ ≤ (d : ℝ) * ((dstar : ℝ) *
            (Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) +
              Real.log 2 + 2)) :=
          mul_le_mul_of_nonneg_left hlogF_plus1 (Nat.cast_nonneg d)
      _ = (d : ℝ) * (dstar : ℝ) *
            (Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) +
              Real.log 2 + 2) := by ring

end PackingAndPrimalVC

/-! ### Section 4: Universal Double-Logarithmic Floor, Infinite-Class Necessity, and Countable-Hypothesis Impossibility -/

section DoubleLogFloor

/-- Helper: `Real.exp 1 < 3`, proved elementarily via `1 - 1/6 ≤ exp(-1/6)` and `(6/5)^6 < 3`. -/
lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 6 : ℝ))
    linarith
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have h3 : Real.exp 1 ≤ (6 / 5 : ℝ) ^ (6 : ℕ) := by
    calc
      Real.exp 1 = Real.exp (((6 : ℕ) : ℝ) * (1 / 6 : ℝ)) := by norm_num
      _ = (Real.exp (1 / 6 : ℝ)) ^ (6 : ℕ) := Real.exp_natCast_mul 6 (1 / 6)
      _ ≤ (6 / 5 : ℝ) ^ (6 : ℕ) := pow_le_pow_left₀ (Real.exp_nonneg _) h2 6
  linarith [show ((6 / 5 : ℝ) ^ (6 : ℕ)) < 3 by norm_num]

/-- Helper: `2 < Real.exp 1`, proved elementarily via `3/2 ≤ exp(1/2)` and `(3/2)^2 = 9/4 > 2`. -/
lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have h2 : (3 / 2 : ℝ) ^ (2 : ℕ) ≤ Real.exp 1 := by
    calc
      (3 / 2 : ℝ) ^ (2 : ℕ) ≤ (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h1 2
      _ = Real.exp (((2 : ℕ) : ℝ) * (1 / 2 : ℝ)) := (Real.exp_natCast_mul 2 (1 / 2)).symm
      _ = Real.exp 1 := by norm_num
  linarith [show (2 : ℝ) < (3 / 2 : ℝ) ^ (2 : ℕ) by norm_num]

/-- Helper: `1 < Real.log 3`, hence `0 < Real.log (Real.log n)` for all `n ≥ 3`. -/
lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three

/-- Helper: `1 / 2 < Real.log 2` (so `Real.log 2 + 1 / 2 > 1`). -/
lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp 1 < 4 := lt_trans exp_one_lt_three (by norm_num)
  have hlog : (1 : ℝ) < Real.log 4 := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) hexp
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  linarith

/-- Helper: `Real.log 2 < 1` (since `2 < e`). -/
lemma log_two_lt_one : Real.log 2 < 1 := by
  calc
    Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) two_lt_exp_one
    _ = 1 := Real.log_exp 1

/-- Helper: `0 < binEntNat α` for `α ∈ (0, 1)`. -/
lemma binEntNat_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < binEntNat α := by
  unfold binEntNat
  have h1 : Real.log α < 0 := Real.log_neg hα0 hα1
  have h2 : Real.log (1 - α) < 0 := Real.log_neg (by linarith) (by linarith)
  have h3 : α * Real.log α < 0 := mul_neg_of_pos_of_neg hα0 h1
  have h4 : (1 - α) * Real.log (1 - α) < 0 := mul_neg_of_pos_of_neg (by linarith) h2
  linarith

/-- **Theorem 3.4(1), Effective-Domain Version**:
For any proper `δ`-fractional `α`-cover `μ` of `C` (`α ∈ (0, 1/2)`, `δ ∈ (0, 1]`) and any finite
set `F` of pairwise `C`-distinguishable points with `|F| ≥ 3`, letting `k' := ln(1/δ)` and
`L_X := ln ln |F|`,
`k' ≥ L_X - ln(L_X + ln(2 L_X + 4 ln 2 + 2) + ln 2 + 1) - 2 ln(1 / (1 - 2α))`.
Using the coefficient-1 packing bound `dual_vc_packing_bound` eliminates the asymptotic `ln 2`
penalty and agrees with Theorem 3.4(1) of `sources/prob05_book.tex` up to `o(1)` as `|F| → ∞`. -/
theorem universal_double_log_floor_domain {X : Type*} [DecidableEq X]
    {C : Set (X → Bool)} {α δ : ℝ} {μ : Measure ↥C}
    (hcov : IsFracCover C C α δ μ) (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (F : Finset X) (hF3 : 3 ≤ F.card)
    (hF : ∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ∃ c ∈ C, c x₁ ≠ c x₂) :
    let k' := Real.log (1 / δ)
    let L_X := Real.log (Real.log (F.card : ℝ))
    L_X - Real.log (L_X + Real.log (2 * L_X + 4 * Real.log 2 + 2) + Real.log 2 + 1) -
        2 * Real.log (1 / (1 - 2 * α)) ≤ k' := by
  intro k' L_X
  have h12α : 0 < 1 - 2 * α := by linarith
  have h12α_lt1 : 1 - 2 * α < 1 := by linarith
  have hsq_pos : 0 < (1 - 2 * α) ^ 2 := sq_pos_of_pos h12α
  have hsq_lt1 : (1 - 2 * α) ^ 2 < 1 := by nlinarith
  have hk'_nn : 0 ≤ k' := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hexp_k' : Real.exp k' = 1 / δ := Real.exp_log (by positivity)
  have hlogF_gt1 : 1 < Real.log (F.card : ℝ) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hF3))
  have hLX_pos : 0 < L_X := Real.log_pos hlogF_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinner_k'_nn : 0 ≤ Real.log (2 * k' + 4 * Real.log 2 + 2) := Real.log_nonneg (by linarith)
  have hinner_LX_nn : 0 ≤ Real.log (2 * L_X + 4 * Real.log 2 + 2) := Real.log_nonneg (by linarith)
  -- Dual VC bound from Parseval.
  set dstar : ℕ := Nat.floor (1 / ((1 - 2 * α) ^ 2 * δ)) with hdstar_def
  have hdstar_ge1 : 1 ≤ dstar := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div (mul_pos hsq_pos hδ0)]
    nlinarith
  have hdstar_le : (dstar : ℝ) ≤ 1 / ((1 - 2 * α) ^ 2 * δ) := Nat.floor_le (by positivity)
  have hdual : ∀ m, DualShatters C m → m ≤ dstar := by
    intro m hm
    refine Nat.le_floor ?_
    have hparse := parseval_dual_vc_bound hcov hαhalf hm
    rw [le_div_iff₀ (mul_pos hsq_pos hδ0)]
    have h1 := (le_div_iff₀ hsq_pos).mp hparse
    linarith
  have hpack := dual_vc_packing_bound hcov hαhalf hδ0 hδ1 hdstar_ge1 hdual F hF
  set φ : ℝ → ℝ := fun t => t + Real.log (2 * t + 4 * Real.log 2 + 2) + Real.log 2 + 1
  have hφk'_pos : 0 < φ k' := by dsimp [φ]; linarith
  have hlogF_le :
      Real.log (F.card : ℝ) ≤ (1 / (1 - 2 * α) ^ 2) * φ k' * Real.exp k' := by
    have h1 : (dstar : ℝ) * φ k' ≤ (1 / ((1 - 2 * α) ^ 2 * δ)) * φ k' :=
      mul_le_mul_of_nonneg_right hdstar_le hφk'_pos.le
    have h2 : (1 / ((1 - 2 * α) ^ 2 * δ)) * φ k' =
        (1 / (1 - 2 * α) ^ 2) * φ k' * Real.exp k' := by
      rw [hexp_k']
      field_simp [hsq_pos.ne', hδ0.ne']
    exact hpack.trans (h1.trans_eq h2)
  have hlog_ineq : L_X ≤ k' + Real.log (φ k') + 2 * Real.log (1 / (1 - 2 * α)) := by
    have hlog := Real.log_le_log (by linarith) hlogF_le
    rw [Real.log_mul (by positivity) (Real.exp_pos k').ne',
      Real.log_mul (by positivity) hφk'_pos.ne', Real.log_exp] at hlog
    have hlog_div :
        Real.log (1 / (1 - 2 * α) ^ 2) = 2 * Real.log (1 / (1 - 2 * α)) := by
      rw [show (1 : ℝ) / (1 - 2 * α) ^ 2 = (1 / (1 - 2 * α)) ^ (2 : ℕ) by
            field_simp [h12α.ne'],
        Real.log_pow]
      norm_num
    rw [hlog_div] at hlog
    linarith
  have hlog_12α_pos : 0 < Real.log (1 / (1 - 2 * α)) :=
    Real.log_pos ((one_lt_div h12α).mpr h12α_lt1)
  have hlog_LX_pos : 0 < Real.log (φ L_X) := by
    refine Real.log_pos ?_
    dsimp [φ]
    linarith
  by_cases hcmp : L_X ≤ k'
  · linarith
  · push Not at hcmp
    have hφ_le : φ k' ≤ φ L_X := by
      dsimp [φ]
      have h1 : Real.log (2 * k' + 4 * Real.log 2 + 2) ≤ Real.log (2 * L_X + 4 * Real.log 2 + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    have hmono : Real.log (φ k') ≤ Real.log (φ L_X) := Real.log_le_log hφk'_pos hφ_le
    linarith

/-- **Appendix A, Corollary A.2(1), Sharpened Effective-Domain Floor for `α < 1/4`**:
Using `sharp_dual_vc_bound_lt_quarter`, the `2 ln(1 / (1 - 2α))` penalty vanishes completely. -/
theorem universal_double_log_floor_domain_lt_quarter {X : Type*} [DecidableEq X]
    {C : Set (X → Bool)} {α δ : ℝ} {μ : Measure ↥C}
    (hcov : IsFracCover C C α δ μ) (hα : α < 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (F : Finset X) (hF3 : 3 ≤ F.card)
    (hF : ∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ∃ c ∈ C, c x₁ ≠ c x₂) :
    let k' := Real.log (1 / δ)
    let L_X := Real.log (Real.log (F.card : ℝ))
    L_X - Real.log (L_X + Real.log (2 * L_X + 4 * Real.log 2 + 2) + Real.log 2 + 1) ≤ k' := by
  intro k' L_X
  have hαhalf : α < 1 / 2 := by linarith
  have hk'_nn : 0 ≤ k' := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hexp_k' : Real.exp k' = 1 / δ := Real.exp_log (by positivity)
  have hlogF_gt1 : 1 < Real.log (F.card : ℝ) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hF3))
  have hLX_pos : 0 < L_X := Real.log_pos hlogF_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinner_k'_nn : 0 ≤ Real.log (2 * k' + 4 * Real.log 2 + 2) := Real.log_nonneg (by linarith)
  have hinner_LX_nn : 0 ≤ Real.log (2 * L_X + 4 * Real.log 2 + 2) := Real.log_nonneg (by linarith)
  set dstar : ℕ := Nat.floor (1 / δ) with hdstar_def
  have hdstar_ge1 : 1 ≤ dstar := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div hδ0]
    exact hδ1
  have hdstar_le : (dstar : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
  have hdual : ∀ m, DualShatters C m → m ≤ dstar := by
    intro m hm
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hδ0]
    exact sharp_dual_vc_bound_lt_quarter hcov hα hm
  have hpack := dual_vc_packing_bound hcov hαhalf hδ0 hδ1 hdstar_ge1 hdual F hF
  set φ : ℝ → ℝ := fun t => t + Real.log (2 * t + 4 * Real.log 2 + 2) + Real.log 2 + 1
  have hφk'_pos : 0 < φ k' := by dsimp [φ]; linarith
  have hlogF_le : Real.log (F.card : ℝ) ≤ φ k' * Real.exp k' := by
    have h1 : (dstar : ℝ) * φ k' ≤ (1 / δ) * φ k' :=
      mul_le_mul_of_nonneg_right hdstar_le hφk'_pos.le
    have h2 : (1 / δ) * φ k' = φ k' * Real.exp k' := by rw [hexp_k']; ring
    exact hpack.trans (h1.trans_eq h2)
  have hlog_ineq : L_X ≤ k' + Real.log (φ k') := by
    have hlog := Real.log_le_log (by linarith) hlogF_le
    rw [Real.log_mul hφk'_pos.ne' (Real.exp_pos k').ne', Real.log_exp] at hlog
    linarith
  have hlog_LX_pos : 0 < Real.log (φ L_X) := by
    refine Real.log_pos ?_
    dsimp [φ]
    linarith
  by_cases hcmp : L_X ≤ k'
  · linarith
  · push Not at hcmp
    have hφ_le : φ k' ≤ φ L_X := by
      dsimp [φ]
      have h1 : Real.log (2 * k' + 4 * Real.log 2 + 2) ≤ Real.log (2 * L_X + 4 * Real.log 2 + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    have hmono : Real.log (φ k') ≤ Real.log (φ L_X) := Real.log_le_log hφk'_pos hφ_le
    linarith

/-- Helper: any concept class `C` with `2 ≤ |C|` shatters some singleton `{x}`. -/
private lemma exists_primalShatters_singleton_of_two_le {X : Type*} [DecidableEq X]
    (C : Finset (X → Bool)) (hC2 : 2 ≤ C.card) :
    ∃ x : X, PrimalShatters (C : Set (X → Bool)) {x} := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  refine ⟨x, fun f => ?_⟩
  by_cases hfx : f ⟨x, Finset.mem_singleton_self x⟩ = c₁ x
  · refine ⟨c₁, Finset.mem_coe.mpr hc₁, fun y => ?_⟩
    have hy : y = ⟨x, Finset.mem_singleton_self x⟩ := Subtype.ext (Finset.mem_singleton.mp y.2)
    rw [hy, hfx]
  · refine ⟨c₂, Finset.mem_coe.mpr hc₂, fun y => ?_⟩
    have hy : y = ⟨x, Finset.mem_singleton_self x⟩ := Subtype.ext (Finset.mem_singleton.mp y.2)
    rw [hy]
    cases hc1 : c₁ x <;> cases hc2 : c₂ x <;> cases hf : f ⟨x, Finset.mem_singleton_self x⟩ <;> simp_all

/-- **Theorem 3.4(1) (Universal Double-Logarithmic Floor on Concept Class Size `|C|`, Exact Leading
Constant `1` and Exact Paper Constant `C̃_α`)**:
For any finite concept class `C` with `|C| ≥ 3`, `α ∈ (0, 1/2)`, `δ ∈ (0, 1]`, and proper
`δ`-fractional `α`-cover `μ` on `C`, letting `k' := ln(1/δ)`, `L := ln ln |C|`, and
`C̃_α := ln (1 / ((1 - 2α)² (ln 2 - binEntNat α)))`:
`L - 2 * ln(L + (ln(2 L + 4 ln 2 + 2) + ln 2 + 2) / 2) - C̃_α ≤ k'`.
This matches the exact constant `C̃_α` of Theorem 3.4(1) in `sources/prob05_book.tex` (with zero
asymptotic `ln 2` loss) and agrees with it up to `o(1)` as `|C| → ∞`. -/
theorem universal_double_log_floor_cover {X : Type*} [DecidableEq X]
    (C : Finset (X → Bool)) (hC3 : 3 ≤ C.card)
    {α δ : ℝ} {μ : Measure ↥(C : Set (X → Bool))}
    (hcov : IsFracCover (C : Set (X → Bool)) (C : Set (X → Bool)) α δ μ)
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let k' := Real.log (1 / δ)
    let L := Real.log (Real.log (C.card : ℝ))
    let C_α := Real.log (1 / ((1 - 2 * α) ^ 2 * (Real.log 2 - binEntNat α)))
    L - 2 * Real.log (L + (Real.log (2 * L + 4 * Real.log 2 + 2) + Real.log 2 + 2) / 2) - C_α ≤ k' := by
  classical
  intro k' L C_α
  have h12α : 0 < 1 - 2 * α := by linarith
  have hsq_pos : 0 < (1 - 2 * α) ^ 2 := sq_pos_of_pos h12α
  have hsq_lt1 : (1 - 2 * α) ^ 2 < 1 := by nlinarith
  have hgap : 0 < Real.log 2 - binEntNat α := log_two_sub_binEntNat_pos hα0 hαhalf
  have hgap_lt1 : Real.log 2 - binEntNat α < 1 := by
    have := log_two_lt_one
    have := binEntNat_pos hα0 (by linarith)
    linarith
  have hk'_nn : 0 ≤ k' := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hexp_k' : Real.exp k' = 1 / δ := Real.exp_log (by positivity)
  have hlogC_gt1 : 1 < Real.log (C.card : ℝ) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hC3))
  have hL_pos : 0 < L := Real.log_pos hlogC_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinner_k'_nn : 0 ≤ Real.log (2 * k' + 4 * Real.log 2 + 2) := Real.log_nonneg (by linarith)
  have hinner_L_nn : 0 ≤ Real.log (2 * L + 4 * Real.log 2 + 2) := Real.log_nonneg (by linarith)
  -- Primal VC bound on d.
  set d : ℕ := Nat.floor (k' / (Real.log 2 - binEntNat α)) with hd_def
  have hprimal : ∀ S : Finset X, PrimalShatters (C : Set (X → Bool)) S → S.card ≤ d := by
    intro S hS
    exact Nat.le_floor (primal_vc_bound hcov hα0 hαhalf hδ0 hδ1 hS)
  have hd_ge1 : 1 ≤ d := by
    obtain ⟨x, hx⟩ := exists_primalShatters_singleton_of_two_le C (by omega)
    simpa using hprimal {x} hx
  have hd_le : (d : ℝ) ≤ k' / (Real.log 2 - binEntNat α) := Nat.floor_le (by positivity)
  -- Dual VC bound on dstar from Parseval.
  set dstar : ℕ := Nat.floor (1 / ((1 - 2 * α) ^ 2 * δ)) with hdstar_def
  have hdstar_ge1 : 1 ≤ dstar := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div (mul_pos hsq_pos hδ0)]
    nlinarith
  have hdstar_le : (dstar : ℝ) ≤ 1 / ((1 - 2 * α) ^ 2 * δ) := Nat.floor_le (by positivity)
  have hdual : ∀ m, DualShatters (C : Set (X → Bool)) m → m ≤ dstar := by
    intro m hm
    refine Nat.le_floor ?_
    have hparse := parseval_dual_vc_bound hcov hαhalf hm
    rw [le_div_iff₀ (mul_pos hsq_pos hδ0)]
    have h1 := (le_div_iff₀ hsq_pos).mp hparse
    linarith
  -- Apply Theorem 3.2 (concept-class half) directly.
  have hpack := dual_vc_packing_bound_class C hcov hαhalf hδ0 hδ1 hd_ge1 hdstar_ge1 hprimal hdual
  set A : ℝ → ℝ := fun t => Real.log (2 * t + 4 * Real.log 2 + 2) + Real.log 2 + 2
  set g : ℝ → ℝ := fun t => t + A t / 2
  have hAk'_pos : 0 < A k' := by dsimp [A]; linarith
  have hgk'_pos : 0 < g k' := by dsimp [g]; linarith
  have hlogC_le_final :
      Real.log (C.card : ℝ) ≤
        (1 / ((1 - 2 * α) ^ 2 * (Real.log 2 - binEntNat α))) * (g k') ^ 2 * Real.exp k' := by
    have hddstar :
        (d : ℝ) * (dstar : ℝ) ≤
          (k' / (Real.log 2 - binEntNat α)) * (1 / ((1 - 2 * α) ^ 2 * δ)) :=
      mul_le_mul hd_le hdstar_le (Nat.cast_nonneg dstar) (by positivity)
    have h1 :
        Real.log (C.card : ℝ) ≤
          ((k' / (Real.log 2 - binEntNat α)) * (1 / ((1 - 2 * α) ^ 2 * δ))) * (k' + A k') := by
      have hstep := mul_le_mul_of_nonneg_right hddstar (show 0 ≤ k' + A k' by linarith)
      have hpack' : Real.log (C.card : ℝ) ≤ (d : ℝ) * (dstar : ℝ) * (k' + A k') := by
        simpa only [k', A, add_assoc] using hpack
      exact hpack'.trans hstep
    have hamgm : k' * (k' + A k') ≤ (g k') ^ 2 := by
      dsimp [g]
      nlinarith [sq_nonneg (A k' / 2)]
    have h2 :
        ((k' / (Real.log 2 - binEntNat α)) * (1 / ((1 - 2 * α) ^ 2 * δ))) * (k' + A k') =
          (1 / ((1 - 2 * α) ^ 2 * (Real.log 2 - binEntNat α))) *
            (k' * (k' + A k')) * Real.exp k' := by
      rw [hexp_k']
      field_simp [hgap.ne', hsq_pos.ne', hδ0.ne']
    have h3 :
        (1 / ((1 - 2 * α) ^ 2 * (Real.log 2 - binEntNat α))) *
            (k' * (k' + A k')) * Real.exp k' ≤
          (1 / ((1 - 2 * α) ^ 2 * (Real.log 2 - binEntNat α))) *
            (g k') ^ 2 * Real.exp k' := by gcongr
    exact h1.trans (h2 ▸ h3)
  -- Take logs and perform the case split L ≤ k' vs k' < L.
  have hL_le : L ≤ k' + 2 * Real.log (g k') + C_α := by
    have hlog := Real.log_le_log (by linarith) hlogC_le_final
    rw [Real.log_mul (by positivity) (Real.exp_pos k').ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog
    have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2cast] at hlog
    linarith
  have hCα_pos : 0 < C_α := by
    refine Real.log_pos ?_
    rw [one_lt_div (mul_pos hsq_pos hgap)]
    nlinarith
  have hlogL_pos : 0 < Real.log (g L) := by
    refine Real.log_pos ?_
    dsimp [g, A]
    linarith
  by_cases hcmp : L ≤ k'
  · linarith
  · push Not at hcmp
    have hg_le : g k' ≤ g L := by
      dsimp [g, A]
      have h1 : Real.log (2 * k' + 4 * Real.log 2 + 2) ≤ Real.log (2 * L + 4 * Real.log 2 + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    have hmono : Real.log (g k') ≤ Real.log (g L) := Real.log_le_log hgk'_pos hg_le
    linarith

/-- **Appendix A, Corollary A.2(1), Sharpened `|C|` Floor for `α < 1/4`**:
Using `sharp_dual_vc_bound_lt_quarter`, the `(1 - 2α)^{-2}` factor vanishes completely from `C̃_α`,
leaving `C_α = ln(1 / (ln 2 - binEntNat α))`. -/
theorem universal_double_log_floor_cover_lt_quarter {X : Type*} [DecidableEq X]
    (C : Finset (X → Bool)) (hC3 : 3 ≤ C.card)
    {α δ : ℝ} {μ : Measure ↥(C : Set (X → Bool))}
    (hcov : IsFracCover (C : Set (X → Bool)) (C : Set (X → Bool)) α δ μ)
    (hα0 : 0 < α) (hα : α < 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let k' := Real.log (1 / δ)
    let L := Real.log (Real.log (C.card : ℝ))
    let C_α := Real.log (1 / (Real.log 2 - binEntNat α))
    L - 2 * Real.log (L + (Real.log (2 * L + 4 * Real.log 2 + 2) + Real.log 2 + 2) / 2) - C_α ≤ k' := by
  classical
  intro k' L C_α
  have hαhalf : α < 1 / 2 := by linarith
  have hgap : 0 < Real.log 2 - binEntNat α := log_two_sub_binEntNat_pos hα0 hαhalf
  have hgap_lt1 : Real.log 2 - binEntNat α < 1 := by
    have := log_two_lt_one
    have := binEntNat_pos hα0 (by linarith)
    linarith
  have hk'_nn : 0 ≤ k' := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hexp_k' : Real.exp k' = 1 / δ := Real.exp_log (by positivity)
  have hlogC_gt1 : 1 < Real.log (C.card : ℝ) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hC3))
  have hL_pos : 0 < L := Real.log_pos hlogC_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinner_k'_nn : 0 ≤ Real.log (2 * k' + 4 * Real.log 2 + 2) := Real.log_nonneg (by linarith)
  have hinner_L_nn : 0 ≤ Real.log (2 * L + 4 * Real.log 2 + 2) := Real.log_nonneg (by linarith)
  set d : ℕ := Nat.floor (k' / (Real.log 2 - binEntNat α)) with hd_def
  have hprimal : ∀ S : Finset X, PrimalShatters (C : Set (X → Bool)) S → S.card ≤ d := by
    intro S hS
    exact Nat.le_floor (primal_vc_bound hcov hα0 hαhalf hδ0 hδ1 hS)
  have hd_ge1 : 1 ≤ d := by
    obtain ⟨x, hx⟩ := exists_primalShatters_singleton_of_two_le C (by omega)
    simpa using hprimal {x} hx
  have hd_le : (d : ℝ) ≤ k' / (Real.log 2 - binEntNat α) := Nat.floor_le (by positivity)
  set dstar : ℕ := Nat.floor (1 / δ) with hdstar_def
  have hdstar_ge1 : 1 ≤ dstar := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div hδ0]
    exact hδ1
  have hdstar_le : (dstar : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
  have hdual : ∀ m, DualShatters (C : Set (X → Bool)) m → m ≤ dstar := by
    intro m hm
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hδ0]
    exact sharp_dual_vc_bound_lt_quarter hcov hα hm
  have hpack := dual_vc_packing_bound_class C hcov hαhalf hδ0 hδ1 hd_ge1 hdstar_ge1 hprimal hdual
  set A : ℝ → ℝ := fun t => Real.log (2 * t + 4 * Real.log 2 + 2) + Real.log 2 + 2
  set g : ℝ → ℝ := fun t => t + A t / 2
  have hAk'_pos : 0 < A k' := by dsimp [A]; linarith
  have hgk'_pos : 0 < g k' := by dsimp [g]; linarith
  have hlogC_le_final :
      Real.log (C.card : ℝ) ≤
        (1 / (Real.log 2 - binEntNat α)) * (g k') ^ 2 * Real.exp k' := by
    have hddstar :
        (d : ℝ) * (dstar : ℝ) ≤ (k' / (Real.log 2 - binEntNat α)) * (1 / δ) :=
      mul_le_mul hd_le hdstar_le (Nat.cast_nonneg dstar) (by positivity)
    have h1 :
        Real.log (C.card : ℝ) ≤
          ((k' / (Real.log 2 - binEntNat α)) * (1 / δ)) * (k' + A k') := by
      have hstep := mul_le_mul_of_nonneg_right hddstar (show 0 ≤ k' + A k' by linarith)
      have hpack' : Real.log (C.card : ℝ) ≤ (d : ℝ) * (dstar : ℝ) * (k' + A k') := by
        simpa only [k', A, add_assoc] using hpack
      exact hpack'.trans hstep
    have hamgm : k' * (k' + A k') ≤ (g k') ^ 2 := by
      dsimp [g]
      nlinarith [sq_nonneg (A k' / 2)]
    have h2 :
        ((k' / (Real.log 2 - binEntNat α)) * (1 / δ)) * (k' + A k') =
          (1 / (Real.log 2 - binEntNat α)) * (k' * (k' + A k')) * Real.exp k' := by
      rw [hexp_k']
      field_simp [hgap.ne', hδ0.ne']
    have h3 :
        (1 / (Real.log 2 - binEntNat α)) * (k' * (k' + A k')) * Real.exp k' ≤
          (1 / (Real.log 2 - binEntNat α)) * (g k') ^ 2 * Real.exp k' := by gcongr
    exact h1.trans (h2 ▸ h3)
  have hL_le : L ≤ k' + 2 * Real.log (g k') + C_α := by
    have hlog := Real.log_le_log (by linarith) hlogC_le_final
    rw [Real.log_mul (by positivity) (Real.exp_pos k').ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog
    have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2cast] at hlog
    linarith
  have hCα_pos : 0 < C_α := by
    refine Real.log_pos ?_
    rw [one_lt_div hgap]
    exact hgap_lt1
  have hlogL_pos : 0 < Real.log (g L) := by
    refine Real.log_pos ?_
    dsimp [g, A]
    linarith
  by_cases hcmp : L ≤ k'
  · linarith
  · push Not at hcmp
    have hg_le : g k' ≤ g L := by
      dsimp [g, A]
      have h1 : Real.log (2 * k' + 4 * Real.log 2 + 2) ≤ Real.log (2 * L + 4 * Real.log 2 + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    have hmono : Real.log (g k') ≤ Real.log (g L) := Real.log_le_log hgk'_pos hg_le
    linarith

/-- **Cover-Level Finiteness**:
Any concept class `C ⊆ {0,1}^X` (over any domain `X`, empty, countable, or uncountable) that
admits a proper `δ`-fractional `α`-cover with `α < 1/2` and `0 < δ ≤ 1` is finite. -/
theorem IsFracCover.finite {X : Type*} [DecidableEq X]
    {C : Set (X → Bool)} {α δ : ℝ} {μ : Measure ↥C}
    (hcov : IsFracCover C C α δ μ) (hαhalf : α < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    C.Finite := by
  classical
  have h12α : 0 < 1 - 2 * α := by linarith
  have hsq_pos : 0 < (1 - 2 * α) ^ 2 := sq_pos_of_pos h12α
  set dstar : ℕ := max 1 (Nat.floor (1 / ((1 - 2 * α) ^ 2 * δ))) with hdstar_def
  have hdstar_ge1 : 1 ≤ dstar := le_max_left _ _
  have hdual : ∀ m, DualShatters C m → m ≤ dstar := by
    intro m hm
    refine le_trans ?_ (le_max_right 1 _)
    refine Nat.le_floor ?_
    have hparse := parseval_dual_vc_bound hcov hαhalf hm
    rw [le_div_iff₀ (mul_pos hsq_pos hδ0)]
    have h1 := (le_div_iff₀ hsq_pos).mp hparse
    linarith
  -- Uniform bound B on the size of any pairwise C-distinguishable finite subset of X.
  let B : ℕ := Nat.floor (Real.exp ((dstar : ℝ) *
    (Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) +
      Real.log 2 + 1)))
  -- Consider the signature map sig : X → (↥C → Bool).
  let sig : X → (↥C → Bool) := fun x c => c.1 x
  have hrange_fin : (Set.range sig).Finite := by
    by_contra hinf
    obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s₀, hs₀⟩ := hS_ne
    obtain ⟨x₀, _⟩ := hS_sub hs₀
    let rep : (↥C → Bool) → X := fun s =>
      if h : ∃ x : X, sig x = s then Classical.choose h else x₀
    have hrep_spec : ∀ s ∈ S, sig (rep s) = s := by
      intro s hs
      have hex : ∃ x : X, sig x = s := hS_sub hs
      simp only [rep, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hrep_inj : Set.InjOn rep (S : Set (↥C → Bool)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      rw [← hrep_spec s₁ hs₁, ← hrep_spec s₂ hs₂, heq]
    let F : Finset X := S.image rep
    have hF_card : F.card = B + 1 := (Finset.card_image_of_injOn hrep_inj).trans hS_card
    have hF_dist : ∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≠ x₂ → ∃ c ∈ C, c x₁ ≠ c x₂ := by
      intro x₁ hx₁ x₂ hx₂ hne
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hx₂
      have hsne : s₁ ≠ s₂ := fun h => hne (by rw [h])
      obtain ⟨c, hcne⟩ := Function.ne_iff.mp hsne
      refine ⟨c.1, c.2, ?_⟩
      have h1 : c.1 (rep s₁) = s₁ c := congrFun (hrep_spec s₁ hs₁) c
      have h2 : c.1 (rep s₂) = s₂ c := congrFun (hrep_spec s₂ hs₂) c
      rw [h1, h2]
      exact hcne
    have hpack := dual_vc_packing_bound hcov hαhalf hδ0 hδ1 hdstar_ge1 hdual F hF_dist
    have hF_pos : (0 : ℝ) < (F.card : ℝ) := by rw [hF_card]; positivity
    have hexp_le : (F.card : ℝ) ≤
        Real.exp ((dstar : ℝ) *
          (Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) +
            Real.log 2 + 1)) := by
      calc
        (F.card : ℝ) = Real.exp (Real.log (F.card : ℝ)) := (Real.exp_log hF_pos).symm
        _ ≤ Real.exp ((dstar : ℝ) *
              (Real.log (1 / δ) + Real.log (2 * Real.log (1 / δ) + 4 * Real.log 2 + 2) +
                Real.log 2 + 1)) :=
            Real.exp_le_exp.mpr hpack
    have hF_le_B : F.card ≤ B := Nat.le_floor hexp_le
    omega
  -- Now C injects into ↥(Set.range sig) → Bool, which is finite.
  have : Finite ↥(Set.range sig) := hrange_fin.to_subtype
  let evalOnRange : ↥C → (↥(Set.range sig) → Bool) := fun c s => s.1 c
  have heval_inj : Function.Injective evalOnRange := by
    intro c₁ c₂ heq
    apply Subtype.ext
    funext x
    exact congrFun heq ⟨sig x, ⟨x, rfl⟩⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective evalOnRange heval_inj)

/-- **Theorem 3.4(1) Extended to Arbitrary `C : Set (X → Bool)`**:
Combining `IsFracCover.finite` with `universal_double_log_floor_cover`, any set `C` (not assumed
finite a priori) admitting a proper `δ`-fractional `α`-cover is automatically finite and obeys
the universal double-logarithmic floor on `(hcov.finite hαhalf hδ0 hδ1).toFinset`. -/
theorem universal_double_log_floor_cover_set {X : Type*} [DecidableEq X]
    {C : Set (X → Bool)} {α δ : ℝ} {μ : Measure ↥C}
    (hcov : IsFracCover C C α δ μ)
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hC3 : 3 ≤ (hcov.finite hαhalf hδ0 hδ1).toFinset.card) :
    let k' := Real.log (1 / δ)
    let L := Real.log (Real.log ((hcov.finite hαhalf hδ0 hδ1).toFinset.card : ℝ))
    let C_α := Real.log (1 / ((1 - 2 * α) ^ 2 * (Real.log 2 - binEntNat α)))
    L - 2 * Real.log (L + (Real.log (2 * L + 4 * Real.log 2 + 2) + Real.log 2 + 2) / 2) - C_α ≤ k' := by
  classical
  have hfin : C.Finite := hcov.finite hαhalf hδ0 hδ1
  set Cfin : Finset (X → Bool) := hfin.toFinset
  have hCeq : (Cfin : Set (X → Bool)) = C := hfin.coe_toFinset
  have hAux : ∀ {S : Set (X → Bool)} (_ : (Cfin : Set (X → Bool)) = S)
      {ν : Measure ↥S} (_ : IsFracCover S S α δ ν),
      let k' := Real.log (1 / δ)
      let L := Real.log (Real.log (Cfin.card : ℝ))
      let C_α := Real.log (1 / ((1 - 2 * α) ^ 2 * (Real.log 2 - binEntNat α)))
      L - 2 * Real.log (L + (Real.log (2 * L + 4 * Real.log 2 + 2) + Real.log 2 + 2) / 2) - C_α ≤ k' := by
    rintro _ rfl ν hν
    exact universal_double_log_floor_cover Cfin hC3 hν hα0 hαhalf hδ0 hδ1
  exact hAux hCeq hcov

/-- **Flagship Theorem 3.4(1) for Pure-DP PAC Learners (Direct `DPTheory.PureDP` Form)**:
For any finite concept class `C` with `|C| ≥ 3`, accuracy `α ∈ (0, 1/2)`, failure `β ∈ [0, 1)`,
privacy `ε ≥ 0`, and ANY proper `ε`-DP `(α, β)`-PAC learner `A` using `n` samples:
`n * ε + ln(1 / (1 - β)) ≥ L - 2 ln(L + (ln(2 L + 4 ln 2 + 2) + ln 2 + 2) / 2) - C̃_α`,
with exact leading constant `1` on `L = ln ln |C|` and exact paper constant `C̃_α`. -/
theorem universal_double_log_floor_pureDP {X : Type*} [DecidableEq X] [MeasurableSpace X]
    [Nonempty X]
    (C : Finset (X → Bool)) (hC3 : 3 ≤ C.card)
    {n : ℕ} {ε α β : ℝ}
    {A : (Fin n → X × Bool) → Measure ↥(C : Set (X → Bool))}
    (hA : IsProperPureDPPACLearner (C : Set (X → Bool)) n ε α β A)
    (hε : 0 ≤ ε) (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let L := Real.log (Real.log (C.card : ℝ))
    let C_α := Real.log (1 / ((1 - 2 * α) ^ 2 * (Real.log 2 - binEntNat α)))
    L - 2 * Real.log (L + (Real.log (2 * L + 4 * Real.log 2 + 2) + Real.log 2 + 2) / 2) - C_α ≤
      (n : ℝ) * ε + Real.log (1 / (1 - β)) := by
  let x₀ : X := Classical.arbitrary X
  let S₀ : Fin n → X × Bool := fun _ => (x₀, false)
  have hcov := hA.to_fracCover S₀
  set δ : ℝ := (1 - β) * Real.exp (-((n : ℝ) * ε)) with hδ_def
  have h1β : 0 < 1 - β := by linarith
  have hδ0 : 0 < δ := mul_pos h1β (Real.exp_pos _)
  have hδ1 : δ ≤ 1 := by
    have hexp_le1 : Real.exp (-((n : ℝ) * ε)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have h1β_le1 : 1 - β ≤ 1 := by linarith
    nlinarith [Real.exp_nonneg (-((n : ℝ) * ε))]
  have hfloor := universal_double_log_floor_cover C hC3 hcov hα0 hαhalf hδ0 hδ1
  have hlogδ : Real.log (1 / δ) = (n : ℝ) * ε + Real.log (1 / (1 - β)) := by
    rw [hδ_def, show 1 / ((1 - β) * Real.exp (-((n : ℝ) * ε))) =
        Real.exp ((n : ℝ) * ε) * (1 / (1 - β)) by
      rw [Real.exp_neg]; field_simp [h1β.ne', (Real.exp_pos ((n : ℝ) * ε)).ne']]
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  simpa only [hlogδ] using hfloor

/-- **Theorem 3.4(2), Necessity Direction (Proper Pure-DP Learnability Forces `|C| < ∞`)**:
For any (empty, countable, or uncountable) domain `X` and concept class `C ⊆ {0,1}^X`, if `C`
admits a proper `ε`-DP `(α, β)`-PAC learner (`α < 1/2`, `β ∈ [0, 1)`, `ε ≥ 0`), then `C` is finite. -/
theorem proper_pureDP_implies_finite {X : Type*} [DecidableEq X] [MeasurableSpace X]
    {C : Set (X → Bool)} {n : ℕ} {ε α β : ℝ}
    {A : (Fin n → X × Bool) → Measure ↥C}
    (hA : IsProperPureDPPACLearner C n ε α β A)
    (hε : 0 ≤ ε) (hαhalf : α < 1 / 2) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    C.Finite := by
  by_cases hX : Nonempty X
  · let x₀ : X := Classical.choice hX
    let S₀ : Fin n → X × Bool := fun _ => (x₀, false)
    have hcov := hA.to_fracCover S₀
    set δ : ℝ := (1 - β) * Real.exp (-((n : ℝ) * ε)) with hδ_def
    have h1β : 0 < 1 - β := by linarith
    have hδ0 : 0 < δ := mul_pos h1β (Real.exp_pos _)
    have hδ1 : δ ≤ 1 := by
      have hexp_le1 : Real.exp (-((n : ℝ) * ε)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [Real.exp_nonneg (-((n : ℝ) * ε))]
    exact hcov.finite hαhalf hδ0 hδ1
  · have : IsEmpty X := not_nonempty_iff.mp hX
    exact Set.toFinite C

/-- Every countable hypothesis space `H ⊆ (X → Bool)` automatically has measurable singletons
under the subspace product σ-algebra (even when `X` is uncountable), since each singleton `{h}`
is a countable intersection of single-coordinate evaluation events separating `h` from every
`h' ∈ H \ {h}`. -/
theorem measurableSingletonClass_of_countable {X : Type*} {H : Set (X → Bool)}
    (hH : H.Countable) : MeasurableSingletonClass ↥H := by
  classical
  have : Countable ↥H := hH.to_subtype
  refine ⟨fun h => ?_⟩
  have hex : ∀ h' : ↥H, h' ≠ h → ∃ x, h'.1 x ≠ h.1 x := fun h' hne =>
    Function.ne_iff.mp fun e => hne (Subtype.ext e)
  have heq : ({h} : Set ↥H) =
      ⋂ h' : ↥H, if hne : h' ≠ h then {g : ↥H | g.1 (hex h' hne).choose = h.1 (hex h' hne).choose}
        else Set.univ := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · rintro rfl h'
      split_ifs <;> simp
    · intro hg
      by_contra hne
      have := hg g
      split_ifs at this
      · exact (hex g hne).choose_spec this
      · contradiction
  rw [heq]
  refine MeasurableSet.iInter fun h' => ?_
  split_ifs with hne
  · exact ((measurable_pi_apply _).comp measurable_subtypeVal) (measurableSet_singleton _)
  · exact MeasurableSet.univ

/-- **Proposition 3.5 (Impossibility over Countable Hypothesis Spaces; Extending BNSV15 Thm 7.2)**:
If `C ⊆ {0,1}^X` is infinite (over any domain `X`, countable or uncountable) and `H ⊆ {0,1}^X` is
countable, then NO pure `ε`-DP `(α, β)`-PAC learner outputting in `H` can learn `C`. -/
theorem countable_hypothesis_impossible {X : Type*} [DecidableEq X] [MeasurableSpace X]
    {C H : Set (X → Bool)} (hC_inf : C.Infinite) (hH_cnt : H.Countable)
    {n : ℕ} {ε α β : ℝ}
    {A : (Fin n → X × Bool) → Measure ↥H}
    (hA : IsPureDPPACLearner C H n ε α β A)
    (hαhalf : α < 1 / 2) (hβ1 : β < 1) : False := by
  classical
  have hX : Nonempty X := by
    by_contra hne
    have : IsEmpty X := not_nonempty_iff.mp hne
    exact hC_inf (Set.toFinite C)
  have : MeasurableSingletonClass ↥H := measurableSingletonClass_of_countable hH_cnt
  let x₀ : X := Classical.choice hX
  let S₀ : Fin n → X × Bool := fun _ => (x₀, false)
  have hcov := hA.to_fracCover S₀
  have : IsProbabilityMeasure (A S₀) := hcov.1
  set δ : ℝ := (1 - β) * Real.exp (-((n : ℝ) * ε)) with hδ_def
  have hδ0 : 0 < δ := mul_pos (by linarith) (Real.exp_pos _)
  have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ0
  -- Since H is countable, A S₀ is atomic: ∑' h : ↥H, A S₀ {h} = 1.
  have : Countable ↥H := hH_cnt.to_subtype
  have htsum_one : ∑' h : ↥H, A S₀ {h} = 1 := by
    have hunion : (⋃ h : ↥H, ({h} : Set ↥H)) = Set.univ := by
      ext h; simp
    have hdisj : Pairwise fun h₁ h₂ : ↥H => Disjoint ({h₁} : Set ↥H) {h₂} := fun h₁ h₂ hne =>
      Set.disjoint_singleton.mpr hne
    rw [← measure_iUnion hdisj (fun h => MeasurableSet.singleton h), hunion, measure_univ]
  -- Pick a finite subset H₀ : Finset ↥H with A S₀ H₀ > 1 - δ.
  have hlt_one : 1 - ENNReal.ofReal δ < ∑' h : ↥H, A S₀ {h} := by
    rw [htsum_one]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ_pos.ne'
  rw [tsum_eq_iSup_sum] at hlt_one
  obtain ⟨H₀, hH₀_gt⟩ := lt_iSup_iff.mp hlt_one
  have hH₀_meas : A S₀ (H₀ : Set ↥H) = ∑ h ∈ H₀, A S₀ {h} := by
    have hbi : (H₀ : Set ↥H) = ⋃ h ∈ H₀, ({h} : Set ↥H) := by
      ext h
      exact ⟨fun hh => Set.mem_biUnion hh rfl,
        fun hh => by rcases Set.mem_iUnion₂.mp hh with ⟨h', hh', rfl⟩; exact hh'⟩
    rw [hbi, measure_biUnion_finset (fun h₁ _ h₂ _ hne => Set.disjoint_singleton.mpr hne)
      (fun h _ => MeasurableSet.singleton h)]
  have hcompl_lt : A S₀ (H₀ : Set ↥H)ᶜ < ENNReal.ofReal δ := by
    rw [prob_compl_eq_one_sub (Finset.measurableSet H₀), hH₀_meas]
    have hH₀_le1 : ∑ h ∈ H₀, A S₀ {h} ≤ 1 := by
      rw [← hH₀_meas]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hH₀_ne_top : (∑ h ∈ H₀, A S₀ {h}) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hH₀_le1
    have htoReal : (1 - ∑ h ∈ H₀, A S₀ {h}).toReal < (ENNReal.ofReal δ).toReal := by
      rw [ENNReal.toReal_sub_of_le hH₀_le1 ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_ofReal hδ0.le]
      have hgt_real : (1 - ENNReal.ofReal δ).toReal < (∑ h ∈ H₀, A S₀ {h}).toReal :=
        ENNReal.toReal_strict_mono hH₀_ne_top hH₀_gt
      by_cases hδ1 : δ ≤ 1
      · have hle1 : ENNReal.ofReal δ ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hδ1
        rw [ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one,
          ENNReal.toReal_ofReal hδ0.le] at hgt_real
        linarith
      · push Not at hδ1
        have hnn : 0 ≤ (∑ h ∈ H₀, A S₀ {h}).toReal := ENNReal.toReal_nonneg
        linarith
    exact (ENNReal.toReal_lt_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top)
      ENNReal.ofReal_ne_top).mp htoReal
  -- Every two C-distinguishable points are separated by some h ∈ H₀.
  have hH₀_sep : ∀ x₁ x₂ : X, (∃ c ∈ C, c x₁ ≠ c x₂) → ∃ h ∈ H₀, h.1 x₁ ≠ h.1 x₂ := by
    intro x₁ x₂ ⟨c, hcC, hcne⟩
    have hxne : x₁ ≠ x₂ := fun h => hcne (by rw [h])
    let D : FinDist X := FinDist.twoPoint x₁ x₂ hxne
    have hball_ge : ENNReal.ofReal δ ≤ A S₀ (errorBall H D c α) := hcov.2 c hcC D
    have hnot_sub : ¬ errorBall H D c α ⊆ (H₀ : Set ↥H)ᶜ := fun hsub =>
      not_lt_of_ge (hball_ge.trans (measure_mono hsub)) hcompl_lt
    rw [Set.not_subset] at hnot_sub
    obtain ⟨h, hh_ball, hh_not_compl⟩ := hnot_sub
    have hh_mem : h ∈ H₀ := by
      simpa using hh_not_compl
    refine ⟨h, hh_mem, ?_⟩
    intro heq
    have herr : trueErr D c h.1 = 1 / 2 := by
      rw [trueErr_twoPoint hxne, heq]
      cases hc1 : c x₁ <;> cases hc2 : c x₂ <;> cases hh1 : h.1 x₂
      all_goals simp [hc1, hc2] at hcne
      all_goals norm_num
    have hle : trueErr D c h.1 ≤ α := hh_ball
    linarith
  -- Therefore C injects into (Set.range (fun x => fun h : ↥H₀ => h.1 x)) → Bool, which is finite!
  let sigH : X → (↥H₀ → Bool) := fun x h => h.1.1 x
  let evalH : ↥C → (↥(Set.range sigH) → Bool) := fun c s => c.1 (Classical.choose s.2)
  have hevalH_inj : Function.Injective evalH := by
    intro c₁ c₂ heq
    apply Subtype.ext
    funext x
    let s : ↥(Set.range sigH) := ⟨sigH x, ⟨x, rfl⟩⟩
    let x' : X := Classical.choose s.2
    have hx'_eq : sigH x' = sigH x := Classical.choose_spec s.2
    have hsame_c : ∀ c ∈ C, c x' = c x := by
      intro c hc
      by_contra hne
      obtain ⟨h, hhH₀, hhne⟩ := hH₀_sep x' x ⟨c, hc, hne⟩
      exact hhne (congrFun hx'_eq ⟨h, hhH₀⟩)
    have h1 : c₁.1 x' = c₁.1 x := hsame_c c₁.1 c₁.2
    have h2 : c₂.1 x' = c₂.1 x := hsame_c c₂.1 c₂.2
    have h3 : c₁.1 x' = c₂.1 x' := congrFun heq s
    rw [← h1, ← h2, h3]
  have : Finite ↥(Set.range sigH) := Set.toFinite (Set.range sigH)
  have hC_fin : C.Finite := Set.finite_coe_iff.mp (Finite.of_injective evalH hevalH_inj)
  exact hC_inf hC_fin

end DoubleLogFloor

/-! ### Section 5: Constructive Exponential-Mechanism Learners, Complete Dichotomy, and `POINT_N` Separation -/

section SeparationWitness

/-- Number of empirical errors of hypothesis `h` on labeled dataset `S : Fin n → X × Bool`. -/
def empErrCount {X : Type*} {n : ℕ} (S : Fin n → X × Bool) (h : X → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => h (S i).1 ≠ (S i).2).card

/-- Empirical classification error of `h` on labeled dataset `S : Fin n → X × Bool`. -/
noncomputable def empErr {X : Type*} {n : ℕ} (S : Fin n → X × Bool) (h : X → Bool) : ℝ :=
  (n : ℝ)⁻¹ * (empErrCount S h : ℝ)

/-- Adjacent datasets under `HammingAdj` change `empErrCount` by at most `1`. -/
lemma empErrCount_sensitivity {X : Type*} [DecidableEq X] {n : ℕ}
    {S S' : Fin n → X × Bool} (hadj : HammingAdj S S') (h : X → Bool) :
    |(empErrCount S h : ℝ) - (empErrCount S' h : ℝ)| ≤ 1 := by
  let A : Finset (Fin n) := Finset.univ.filter fun i => h (S i).1 ≠ (S i).2
  let B : Finset (Fin n) := Finset.univ.filter fun i => h (S' i).1 ≠ (S' i).2
  have hAB : A.card ≤ B.card + 1 := by
    have hdiff : A \ B ⊆ Finset.univ.filter fun i => S i ≠ S' i := by
      intro i hi
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro heq
      rw [heq] at hi
      exact hi.2 hi.1
    have hdiff_le : (A \ B).card ≤ 1 := (Finset.card_le_card hdiff).trans hadj
    have hsub : A ⊆ (A \ B) ∪ B := fun i hi => by
      by_cases hb : i ∈ B
      · exact Finset.mem_union_right _ hb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hb⟩)
    calc
      A.card ≤ ((A \ B) ∪ B).card := Finset.card_le_card hsub
      _ ≤ (A \ B).card + B.card := Finset.card_union_le _ _
      _ ≤ 1 + B.card := Nat.add_le_add_right hdiff_le B.card
      _ = B.card + 1 := Nat.add_comm 1 B.card
  have hBA : B.card ≤ A.card + 1 := by
    have hadj' : HammingAdj S' S := hammingAdj_symm hadj
    have hdiff : B \ A ⊆ Finset.univ.filter fun i => S' i ≠ S i := by
      intro i hi
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro heq
      rw [heq] at hi
      exact hi.2 hi.1
    have hdiff_le : (B \ A).card ≤ 1 := (Finset.card_le_card hdiff).trans hadj'
    have hsub : B ⊆ (B \ A) ∪ A := fun i hi => by
      by_cases ha : i ∈ A
      · exact Finset.mem_union_right _ ha
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, ha⟩)
    calc
      B.card ≤ ((B \ A) ∪ A).card := Finset.card_le_card hsub
      _ ≤ (B \ A).card + A.card := Finset.card_union_le _ _
      _ ≤ 1 + A.card := Nat.add_le_add_right hdiff_le A.card
      _ = A.card + 1 := Nat.add_comm 1 A.card
  have h1 : (A.card : ℝ) ≤ (B.card : ℝ) + 1 := by exact_mod_cast hAB
  have h2 : (B.card : ℝ) ≤ (A.card : ℝ) + 1 := by exact_mod_cast hBA
  show |(A.card : ℝ) - (B.card : ℝ)| ≤ 1
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Measurability of `empErrCount S h` as a function of the dataset `S : Fin n → X × Bool`. -/
lemma measurable_empErrCount {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {n : ℕ} (h : X → Bool) :
    Measurable (fun S : Fin n → X × Bool => empErrCount S h) := by
  have heq :
      (fun S : Fin n → X × Bool => empErrCount S h) =
        fun S => ∑ i : Fin n, if h (S i).1 ≠ (S i).2 then (1 : ℕ) else 0 := by
    funext S
    rw [empErrCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  have hfst : Measurable (fun S : Fin n → X × Bool => h (S i).1) :=
    Measurable.of_discrete.comp (measurable_fst.comp (measurable_pi_apply i))
  have hsnd : Measurable (fun S : Fin n → X × Bool => (S i).2) :=
    measurable_snd.comp (measurable_pi_apply i)
  have hpair : Measurable (fun S : Fin n → X × Bool => (h (S i).1, (S i).2)) :=
    hfst.prodMk hsnd
  exact (Measurable.of_discrete (f := fun p : Bool × Bool => if p.1 ≠ p.2 then (1 : ℕ) else 0)).comp hpair

lemma measurable_empErr {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {n : ℕ} (h : X → Bool) :
    Measurable (fun S : Fin n → X × Bool => empErr S h) :=
  ((measurable_from_top.comp (measurable_empErrCount h)).const_mul (n : ℝ)⁻¹)

/-- **Chebyshev Concentration for Empirical Error under `sampleMeasure D c n`**:
For `1 ≤ n` and `0 < t`,
`Pr_{S ~ (D, c)^n}[ |empErr S h - trueErr D c h| ≥ t ] ≤ 1 / (n * t²)`. -/
lemma sampleMeasure_chebyshev_empErr {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (D : FinDist X) (c h : X → Bool) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    sampleMeasure D c n {S | t ≤ |empErr S h - trueErr D c h|} ≤
      ENNReal.ofReal (1 / ((n : ℝ) * t ^ 2)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmeas_bad : MeasurableSet {S : Fin n → X × Bool | t ≤ |empErr S h - trueErr D c h|} := by
    have hm : Measurable (fun S : Fin n → X × Bool => |empErr S h - trueErr D c h|) :=
      continuous_abs.measurable.comp ((measurable_empErr h).sub measurable_const)
    exact measurableSet_le measurable_const hm
  let ind : X → ℝ := fun x => if h x ≠ c x then 1 else 0
  set p : ℝ := trueErr D c h with hp_def
  let Z : X → ℝ := fun x => ind x - p
  have hsum_w : ∑ x : D.supp, D.weight x.1 = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach D.supp D.weight]
    exact D.sum_weight
  have hmean : ∑ x : D.supp, D.weight x.1 * Z x.1 = 0 := by
    calc
      ∑ x : D.supp, D.weight x.1 * Z x.1
        = (∑ x : D.supp, D.weight x.1 * ind x.1) - p * ∑ x : D.supp, D.weight x.1 := by
          simp_rw [Z, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ = trueErr D c h - p * 1 := by
          rw [hsum_w]
          congr 1
          unfold trueErr ind
          rw [Finset.univ_eq_attach, Finset.sum_attach D.supp (fun x => D.weight x * if h x ≠ c x then 1 else 0)]
      _ = 0 := by rw [hp_def]; ring
  have hvar : ∑ x : D.supp, D.weight x.1 * (Z x.1) ^ 2 ≤ 1 := by
    have hZsq : ∀ x : X, (Z x) ^ 2 ≤ 1 := by
      intro x
      have hp0 : 0 ≤ p := trueErr_nonneg D c h
      have hp1 : p ≤ 1 := trueErr_le_one D c h
      have hind0 : 0 ≤ ind x := by unfold ind; split_ifs <;> norm_num
      have hind1 : ind x ≤ 1 := by unfold ind; split_ifs <;> norm_num
      have habs : |Z x| ≤ 1 := abs_le.mpr ⟨by unfold Z; linarith, by unfold Z; linarith⟩
      nlinarith [sq_abs (Z x)]
    calc
      ∑ x : D.supp, D.weight x.1 * (Z x.1) ^ 2
        ≤ ∑ x : D.supp, D.weight x.1 * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hZsq x.1) (D.weight_nonneg x.1)
      _ = 1 := by simpa using hsum_w
  -- Second moment of ∑ i, Z (f i) under the product weights is at most n.
  have hsec_mom :
      ∑ f : Fin n → D.supp, (∏ k : Fin n, D.weight (f k).1) * (∑ i : Fin n, Z (f i).1) ^ 2 ≤
        (n : ℝ) := by
    have hexpand :
        ∑ f : Fin n → D.supp, (∏ k : Fin n, D.weight (f k).1) * (∑ i : Fin n, Z (f i).1) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n,
            ∑ f : Fin n → D.supp, (∏ k : Fin n, D.weight (f k).1) * (Z (f i).1 * Z (f j).1) := by
      calc
        ∑ f : Fin n → D.supp, (∏ k : Fin n, D.weight (f k).1) * (∑ i : Fin n, Z (f i).1) ^ 2
          = ∑ f : Fin n → D.supp, ∑ i : Fin n, ∑ j : Fin n,
              (∏ k : Fin n, D.weight (f k).1) * (Z (f i).1 * Z (f j).1) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ i : Fin n, ∑ f : Fin n → D.supp, ∑ j : Fin n,
              (∏ k : Fin n, D.weight (f k).1) * (Z (f i).1 * Z (f j).1) := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ f : Fin n → D.supp,
              (∏ k : Fin n, D.weight (f k).1) * (Z (f i).1 * Z (f j).1) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hexpand]
    have hpair : ∀ i j : Fin n,
        ∑ f : Fin n → D.supp, (∏ k : Fin n, D.weight (f k).1) * (Z (f i).1 * Z (f j).1) =
          if i = j then ∑ x : D.supp, D.weight x.1 * (Z x.1) ^ 2 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        let g : Fin n → D.supp → ℝ := fun k x =>
          if k = i then D.weight x.1 * (Z x.1) ^ 2 else D.weight x.1
        have hfg : ∀ f : Fin n → D.supp,
            (∏ k : Fin n, D.weight (f k).1) * (Z (f i).1 * Z (f i).1) = ∏ k : Fin n, g k (f k) := by
          intro f
          rw [← Finset.mul_prod_erase Finset.univ (fun k => g k (f k)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun k => D.weight (f k).1) (Finset.mem_univ i)]
          have hrest :
              ∏ k ∈ Finset.univ.erase i, g k (f k) =
                ∏ k ∈ Finset.univ.erase i, D.weight (f k).1 := by
            refine Finset.prod_congr rfl fun k hk => ?_
            simp [g, Finset.ne_of_mem_erase hk]
          rw [hrest]
          simp only [g, ↓reduceIte, sq]
          ring
        simp_rw [hfg]
        rw [(Fintype.prod_sum g).symm]
        rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ x : D.supp, g k x) (Finset.mem_univ i)]
        have hrest1 : ∏ k ∈ Finset.univ.erase i, ∑ x : D.supp, g k x = 1 := by
          refine Finset.prod_eq_one fun k hk => ?_
          have hki : k ≠ i := Finset.ne_of_mem_erase hk
          simp only [g, hki, ↓reduceIte]
          exact hsum_w
        rw [hrest1, mul_one]
        simp only [g, ↓reduceIte]
      · simp only [hij, ↓reduceIte]
        let g : Fin n → D.supp → ℝ := fun k x =>
          if k = i then D.weight x.1 * Z x.1
          else if k = j then D.weight x.1 * Z x.1
          else D.weight x.1
        have hfg : ∀ f : Fin n → D.supp,
            (∏ k : Fin n, D.weight (f k).1) * (Z (f i).1 * Z (f j).1) = ∏ k : Fin n, g k (f k) := by
          intro f
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase Finset.univ (fun k => g k (f k)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => g k (f k)) hj_mem,
            ← Finset.mul_prod_erase Finset.univ (fun k => D.weight (f k).1) (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => D.weight (f k).1) hj_mem]
          have hrest :
              ∏ k ∈ (Finset.univ.erase i).erase j, g k (f k) =
                ∏ k ∈ (Finset.univ.erase i).erase j, D.weight (f k).1 := by
            refine Finset.prod_congr rfl fun k hk => ?_
            have hkj : k ≠ j := Finset.ne_of_mem_erase hk
            have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [g, hki, hkj]
          rw [hrest]
          simp only [g, ↓reduceIte, Ne.symm hij]
          ring
        simp_rw [hfg]
        rw [(Fintype.prod_sum g).symm]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [g, ↓reduceIte]
        exact hmean
    simp_rw [hpair]
    calc
      ∑ i : Fin n, ∑ j : Fin n, (if i = j then ∑ x : D.supp, D.weight x.1 * (Z x.1) ^ 2 else 0)
        = ∑ _i : Fin n, ∑ x : D.supp, D.weight x.1 * (Z x.1) ^ 2 := by simp
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => hvar
      _ = (n : ℝ) := by simp
  -- Apply Markov on the finite sum.
  have hmarkov :
      ∑ f : Fin n → D.supp,
        (∏ k : Fin n, D.weight (f k).1) *
          (if t ≤ |empErr (fun i => ((f i).1, c (f i).1)) h - p| then (1 : ℝ) else 0) ≤
        1 / ((n : ℝ) * t ^ 2) := by
    have hmul_le :
        ((n : ℝ) * t) ^ 2 *
          ∑ f : Fin n → D.supp,
            (∏ k : Fin n, D.weight (f k).1) *
              (if t ≤ |empErr (fun i => ((f i).1, c (f i).1)) h - p| then (1 : ℝ) else 0) ≤
          (n : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun f _ => ?_).trans hsec_mom
      have hw_nn : 0 ≤ ∏ k : Fin n, D.weight (f k).1 := prod_weight_nonneg D f
      by_cases hbad : t ≤ |empErr (fun i => ((f i).1, c (f i).1)) h - p|
      · simp only [hbad, ↓reduceIte, mul_one]
        have hdiff_eq :
            empErr (fun i => ((f i).1, c (f i).1)) h - p =
              (n : ℝ)⁻¹ * ∑ i : Fin n, Z (f i).1 := by
          unfold empErr empErrCount
          have hcnt :
              ((Finset.univ.filter fun i : Fin n => h (f i).1 ≠ c (f i).1).card : ℝ) =
                ∑ i : Fin n, ind (f i).1 := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => by simp [ind]
          rw [hcnt]
          have hsumZ : ∑ i : Fin n, Z (f i).1 = (∑ i : Fin n, ind (f i).1) - (n : ℝ) * p := by
            simp [Z, Finset.sum_sub_distrib]
          rw [hsumZ]
          field_simp [hn_pos.ne']
        have hnt_le : (n : ℝ) * t ≤ |∑ i : Fin n, Z (f i).1| := by
          rw [hdiff_eq, abs_mul, abs_inv, abs_of_pos hn_pos] at hbad
          have := mul_le_mul_of_nonneg_left hbad hn_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
        have hsq_le : ((n : ℝ) * t) ^ 2 ≤ (∑ i : Fin n, Z (f i).1) ^ 2 := by
          calc
            ((n : ℝ) * t) ^ 2 ≤ |∑ i : Fin n, Z (f i).1| ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg (∑ i : Fin n, Z (f i).1), mul_pos hn_pos ht]) hnt_le
            _ = (∑ i : Fin n, Z (f i).1) ^ 2 := sq_abs _
        nlinarith
      · simp only [hbad, ↓reduceIte, mul_zero]
        exact mul_nonneg hw_nn (sq_nonneg _)
    have hden_pos : 0 < ((n : ℝ) * t) ^ 2 := sq_pos_of_pos (mul_pos hn_pos ht)
    have hdiv := (le_div_iff₀' hden_pos).mpr hmul_le
    have hsimp : (n : ℝ) / ((n : ℝ) * t) ^ 2 = 1 / ((n : ℝ) * t ^ 2) := by
      field_simp [hn_pos.ne', ht.ne']
    exact hdiv.trans_eq hsimp
  rw [sampleMeasure_apply D c n hmeas_bad]
  have hsum_eq :
      ∑ f : Fin n → D.supp,
        ENNReal.ofReal (∏ i : Fin n, D.weight (f i).1) *
          ({S : Fin n → X × Bool | t ≤ |empErr S h - p|}).indicator 1 (fun i => ((f i).1, c (f i).1)) =
      ENNReal.ofReal (∑ f : Fin n → D.supp,
        (∏ k : Fin n, D.weight (f k).1) *
          (if t ≤ |empErr (fun i => ((f i).1, c (f i).1)) h - p| then (1 : ℝ) else 0)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun f _ => mul_nonneg (prod_weight_nonneg D f) (by split_ifs <;> norm_num))]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hbad : t ≤ |empErr (fun i => ((f i).1, c (f i).1)) h - p|
    · simp [hbad]
    · simp [hbad]
  rw [hsum_eq]
  exact ENNReal.ofReal_le_ofReal hmarkov

/-- Unnormalized negative empirical error score for the Exponential Mechanism over a finite
hypothesis family `hyps : Ω → (X → Bool)`. Sensitivity under `HammingAdj` is at most `1`. -/
noncomputable def negEmpErrScore {X Ω : Type*} {n : ℕ} (hyps : Ω → (X → Bool))
    (S : Fin n → X × Bool) (ω : Ω) : ℝ :=
  -(empErrCount S (hyps ω) : ℝ)

/-- Exponential Mechanism (`DPTheory.expMechPMF`) selecting from a finite hypothesis family
`hyps : Ω → (X → Bool)` with sensitivity `Δ = 1`. -/
noncomputable def expMechHypPMF {X Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (hyps : Ω → (X → Bool)) (ε : ℝ) (S : Fin n → X × Bool) : PMF Ω :=
  expMechPMF (negEmpErrScore hyps) 1 ε S

/-- Privacy of `expMechHypPMF`: direct application of `DPTheory.expMechPMF_pureDP`. -/
theorem expMechHypPMF_pureDP {X Ω : Type*} [DecidableEq X] [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}
    (hyps : Ω → (X → Bool)) {ε : ℝ} (hε : 0 ≤ ε) :
    PureDP (fun S : Fin n → X × Bool => (expMechHypPMF hyps ε S).toMeasure) HammingAdj ε := by
  refine expMechPMF_pureDP (u := negEmpErrScore hyps) zero_lt_one hε ?_
  intro S S' hadj ω
  unfold negEmpErrScore
  have h := empErrCount_sensitivity hadj (hyps ω)
  rw [show -(empErrCount S (hyps ω) : ℝ) - -(empErrCount S' (hyps ω) : ℝ) =
    -((empErrCount S (hyps ω) : ℝ) - (empErrCount S' (hyps ω) : ℝ)) by ring, abs_neg]
  exact h

/-- **Reusable Utility Bound for `expMechHypPMF`**:
If some `ω_good : Ω` achieves `trueErr D c (hyps ω_good) ≤ α - 3 * γ` (`γ > 0`), then under
`S ~ (D, c)^n` (`n ≥ 1`), the expected probability of outputting `ω` with `trueErr D c (hyps ω) > α`
is at most `|Ω| / (n * γ²) + |Ω| * exp(-ε * n * γ / 2)`. -/
theorem expMechHypPMF_bad_prob_le {X Ω : Type*} [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [DiscreteMeasurableSpace Ω]
    (hyps : Ω → (X → Bool)) (D : FinDist X) (c : X → Bool)
    {n : ℕ} (hn : 1 ≤ n) {ε α γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 < γ)
    (hgood : ∃ ω_good : Ω, trueErr D c (hyps ω_good) ≤ α - 3 * γ) :
    ∫⁻ S, (expMechHypPMF hyps ε S).toMeasure {ω : Ω | α < trueErr D c (hyps ω)}
        ∂(sampleMeasure D c n) ≤
      ENNReal.ofReal ((Fintype.card Ω : ℝ) / ((n : ℝ) * γ ^ 2) +
        (Fintype.card Ω : ℝ) * Real.exp (-(ε * ((n : ℝ) * γ) / 2))) := by
  classical
  obtain ⟨ω_good, hω_good⟩ := hgood
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let badSample : Set (Fin n → X × Bool) :=
    ⋃ ω : Ω, {S : Fin n → X × Bool | γ ≤ |empErr S (hyps ω) - trueErr D c (hyps ω)|}
  have hmeas_bad_each : ∀ ω : Ω,
      MeasurableSet {S : Fin n → X × Bool | γ ≤ |empErr S (hyps ω) - trueErr D c (hyps ω)|} := by
    intro ω
    have hm : Measurable (fun S : Fin n → X × Bool => |empErr S (hyps ω) - trueErr D c (hyps ω)|) :=
      continuous_abs.measurable.comp ((measurable_empErr (hyps ω)).sub measurable_const)
    exact measurableSet_le measurable_const hm
  have hmeas_badSample : MeasurableSet badSample := MeasurableSet.iUnion hmeas_bad_each
  -- Probability of badSample is at most |Ω| / (n * γ^2).
  have hbadSample_le :
      sampleMeasure D c n badSample ≤ ENNReal.ofReal ((Fintype.card Ω : ℝ) / ((n : ℝ) * γ ^ 2)) := by
    calc
      sampleMeasure D c n badSample
        ≤ ∑' ω : Ω, sampleMeasure D c n
            {S : Fin n → X × Bool | γ ≤ |empErr S (hyps ω) - trueErr D c (hyps ω)|} :=
          measure_iUnion_le _
      _ = ∑ ω : Ω, sampleMeasure D c n
            {S : Fin n → X × Bool | γ ≤ |empErr S (hyps ω) - trueErr D c (hyps ω)|} :=
          tsum_fintype _
      _ ≤ ∑ _ω : Ω, ENNReal.ofReal (1 / ((n : ℝ) * γ ^ 2)) :=
          Finset.sum_le_sum fun ω _ => sampleMeasure_chebyshev_empErr D c (hyps ω) hn hγ
      _ = (Fintype.card Ω : ℝ≥0∞) * ENNReal.ofReal (1 / ((n : ℝ) * γ ^ 2)) := by
          simp [nsmul_eq_mul]
      _ = ENNReal.ofReal ((Fintype.card Ω : ℝ) / ((n : ℝ) * γ ^ 2)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
  -- On good samples (S ∉ badSample), expMechPMF_utility_tail bounds the bad-hypothesis probability.
  have hgoodSample_bound : ∀ S : Fin n → X × Bool, S ∉ badSample →
      (expMechHypPMF hyps ε S).toMeasure {ω : Ω | α < trueErr D c (hyps ω)} ≤
        ENNReal.ofReal ((Fintype.card Ω : ℝ) * Real.exp (-(ε * ((n : ℝ) * γ) / 2))) := by
    intro S hS
    have hconc : ∀ ω : Ω, |empErr S (hyps ω) - trueErr D c (hyps ω)| < γ := by
      intro ω
      by_contra hge
      push Not at hge
      exact hS (Set.mem_iUnion.mpr ⟨ω, hge⟩)
    have hsub :
        {ω : Ω | α < trueErr D c (hyps ω)} ⊆
          {ω : Ω | negEmpErrScore hyps S ω ≤ optScore (negEmpErrScore hyps) S - (n : ℝ) * γ} := by
      intro ω hω
      show negEmpErrScore hyps S ω ≤ optScore (negEmpErrScore hyps) S - (n : ℝ) * γ
      have hopt_ge : negEmpErrScore hyps S ω_good ≤ optScore (negEmpErrScore hyps) S :=
        Finset.le_sup' (f := negEmpErrScore hyps S) (Finset.mem_univ ω_good)
      have hgood_emp : empErr S (hyps ω_good) < α - 2 * γ := by
        have h1 := (abs_lt.mp (hconc ω_good)).2
        linarith
      have hbad_emp : α - γ < empErr S (hyps ω) := by
        have h1 := (abs_lt.mp (hconc ω)).1
        have hω' : α < trueErr D c (hyps ω) := hω
        linarith
      have hscore_eq : ∀ ω' : Ω, negEmpErrScore hyps S ω' = -((n : ℝ) * empErr S (hyps ω')) := by
        intro ω'
        unfold negEmpErrScore empErr
        field_simp [hn_pos.ne']
      rw [hscore_eq ω]
      have hscore_good : -((n : ℝ) * (α - 2 * γ)) < negEmpErrScore hyps S ω_good := by
        rw [hscore_eq ω_good]
        nlinarith
      have hscore_bad : -((n : ℝ) * empErr S (hyps ω)) < -((n : ℝ) * (α - γ)) := by nlinarith
      nlinarith
    have htail := expMechPMF_utility_tail (negEmpErrScore hyps) zero_lt_one hε S ((n : ℝ) * γ)
    have h2 : ε * ((n : ℝ) * γ) / (2 * 1) = ε * ((n : ℝ) * γ) / 2 := by ring
    rw [h2] at htail
    exact (measure_mono hsub).trans htail
  -- Pointwise bound by badSample.indicator 1 + tail bound, then integrate.
  set tailB : ℝ := (Fintype.card Ω : ℝ) * Real.exp (-(ε * ((n : ℝ) * γ) / 2)) with htailB_def
  have hpt : ∀ S : Fin n → X × Bool,
      (expMechHypPMF hyps ε S).toMeasure {ω : Ω | α < trueErr D c (hyps ω)} ≤
        badSample.indicator (1 : (Fin n → X × Bool) → ℝ≥0∞) S + ENNReal.ofReal tailB := by
    intro S
    by_cases hS : S ∈ badSample
    · rw [Set.indicator_of_mem hS]
      have hle1 : (expMechHypPMF hyps ε S).toMeasure {ω : Ω | α < trueErr D c (hyps ω)} ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      exact hle1.trans le_self_add
    · rw [Set.indicator_of_notMem hS, zero_add]
      exact hgoodSample_bound S hS
  calc
    ∫⁻ S, (expMechHypPMF hyps ε S).toMeasure {ω : Ω | α < trueErr D c (hyps ω)}
        ∂(sampleMeasure D c n)
      ≤ ∫⁻ S, (badSample.indicator (1 : (Fin n → X × Bool) → ℝ≥0∞) S + ENNReal.ofReal tailB)
          ∂(sampleMeasure D c n) := lintegral_mono hpt
    _ = (∫⁻ S, badSample.indicator (1 : (Fin n → X × Bool) → ℝ≥0∞) S ∂(sampleMeasure D c n)) +
          ∫⁻ _S, ENNReal.ofReal tailB ∂(sampleMeasure D c n) :=
        lintegral_add_right _ measurable_const
    _ = sampleMeasure D c n badSample + ENNReal.ofReal tailB := by
        rw [lintegral_indicator_one hmeas_badSample, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal ((Fintype.card Ω : ℝ) / ((n : ℝ) * γ ^ 2)) + ENNReal.ofReal tailB := by
        gcongr
    _ = ENNReal.ofReal ((Fintype.card Ω : ℝ) / ((n : ℝ) * γ ^ 2) + tailB) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- **Theorem 3.4(2), Sufficiency Direction (Optimal Proper Pure-DP PAC Learner via
`DPTheory.expMechPMF`)**:
Every finite nonempty concept class `C` admits a proper `ε`-DP `(α, β)`-PAC learner using
`n = ⌈ln(|C| / β) / (α (1 - exp(-ε / 2)))⌉` samples (`O((ln |C| + ln(1 / β)) / (α ε))` for bounded
`ε`), matching the paper's optimal logarithmic dependence on `|C|`. -/
theorem finite_admits_proper_pureDP {X : Type*} [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X]
    (C : Finset (X → Bool)) (hC_ne : C.Nonempty)
    {ε α β : ℝ} (hε : 0 < ε) (hα0 : 0 < α) (hβ0 : 0 < β) :
    let n : ℕ := Nat.ceil (Real.log ((C.card : ℝ) / β) / (α * (1 - Real.exp (-(ε / 2)))))
    ∃ A : (Fin n → X × Bool) → Measure ↥(C : Set (X → Bool)),
      IsProperPureDPPACLearner (C : Set (X → Bool)) n ε α β A := by
  classical
  intro n
  have hC_pos : 0 < C.card := Finset.card_pos.mpr hC_ne
  have : NeZero C.card := ⟨hC_pos.ne'⟩
  let eC : Fin C.card ≃ ↥C := C.equivFin.symm
  let hypsC : Fin C.card → (X → Bool) := fun i => (eC i).1
  let toSetC : Fin C.card → ↥(C : Set (X → Bool)) :=
    fun i => ⟨(eC i).1, Finset.mem_coe.mpr (eC i).2⟩
  have hη_pos : 0 < 1 - Real.exp (-(ε / 2)) := by
    have : Real.exp (-(ε / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hη_le1 : 1 - Real.exp (-(ε / 2)) ≤ 1 := by linarith [Real.exp_pos (-(ε / 2))]
  have hM_pos : (0 : ℝ) < (C.card : ℝ) := by positivity
  have hmeas_toSetC : Measurable toSetC := Measurable.of_discrete
  let A : (Fin n → X × Bool) → Measure ↥(C : Set (X → Bool)) :=
    fun S => Measure.map toSetC (expMechHypPMF hypsC ε S).toMeasure
  have hprob : ∀ S, IsProbabilityMeasure (A S) := fun S =>
    ⟨by rw [Measure.map_apply hmeas_toSetC MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨A, hprob, PureDP.postprocess_map (expMechHypPMF_pureDP hypsC hε.le) hmeas_toSetC, ?_⟩
  intro c hc D
  have hc_fin : c ∈ C := Finset.mem_coe.mp hc
  let i_c : Fin C.card := eC.symm ⟨c, hc_fin⟩
  have hic_eq : hypsC i_c = c := by simp [hypsC, i_c]
  set B : Set ↥(C : Set (X → Bool)) := errorBall (C : Set (X → Bool)) D c α with hB_def
  have hBm : MeasurableSet B := measurableSet_errorBall _ _ _ _
  -- On every dataset S labeled by c, c has 0 empirical errors so the partition function is ≥ 1.
  have hpmf_le : ∀ (f : Fin n → D.supp) (ω : Fin C.card),
      let S : Fin n → X × Bool := fun i => ((f i).1, c (f i).1)
      expMechHypPMF hypsC ε S ω ≤
        ENNReal.ofReal (Real.exp (-(ε / 2) * (empErrCount S (hypsC ω) : ℝ))) := by
    intro f ω S
    unfold expMechHypPMF expMechPMF boltzmannPMF
    simp only [PMF.ofFintype_apply]
    refine ENNReal.ofReal_le_ofReal ?_
    have hZ_ge1 : (1 : ℝ) ≤ expPartition (ε / (2 * 1)) (negEmpErrScore hypsC) S := by
      unfold expPartition
      have hterm_c : Real.exp (ε / (2 * 1) * negEmpErrScore hypsC S i_c) = 1 := by
        have hcnt0 : empErrCount S (hypsC i_c) = 0 := by
          simp [empErrCount, S, hic_eq]
        simp [negEmpErrScore, hcnt0]
      calc
        (1 : ℝ) = Real.exp (ε / (2 * 1) * negEmpErrScore hypsC S i_c) := hterm_c.symm
        _ ≤ ∑ ω' : Fin C.card, Real.exp (ε / (2 * 1) * negEmpErrScore hypsC S ω') :=
            Finset.single_le_sum
              (f := fun ω' : Fin C.card => Real.exp (ε / (2 * 1) * negEmpErrScore hypsC S ω'))
              (fun ω' _ => Real.exp_nonneg _) (Finset.mem_univ i_c)
    have hnum_eq :
        Real.exp (ε / (2 * 1) * negEmpErrScore hypsC S ω) =
          Real.exp (-(ε / 2) * (empErrCount S (hypsC ω) : ℝ)) := by
      unfold negEmpErrScore
      congr 1
      ring
    rw [hnum_eq]
    exact div_le_self (Real.exp_nonneg _) hZ_ge1
  -- Exact MGF calculation for a single hypothesis h under S ~ (D, c)^n.
  have hmgf : ∀ h : X → Bool,
      ∑ f : Fin n → D.supp,
        (∏ i : Fin n, D.weight (f i).1) *
          Real.exp (-(ε / 2) * (empErrCount (fun i => ((f i).1, c (f i).1)) h : ℝ)) =
        (1 - trueErr D c h * (1 - Real.exp (-(ε / 2)))) ^ n := by
    intro h
    have hprod_eq : ∀ f : Fin n → D.supp,
        (∏ i : Fin n, D.weight (f i).1) *
            Real.exp (-(ε / 2) * (empErrCount (fun i => ((f i).1, c (f i).1)) h : ℝ)) =
          ∏ i : Fin n, (D.weight (f i).1 *
            Real.exp (-(ε / 2) * if h (f i).1 ≠ c (f i).1 then (1 : ℝ) else 0)) := by
      intro f
      have hcnt :
          (empErrCount (fun i => ((f i).1, c (f i).1)) h : ℝ) =
            ∑ i : Fin n, if h (f i).1 ≠ c (f i).1 then (1 : ℝ) else 0 := by
        unfold empErrCount
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [hcnt, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp_rw [hprod_eq]
    rw [(Fintype.prod_sum (fun (_ : Fin n) (x : D.supp) =>
      D.weight x.1 * Real.exp (-(ε / 2) * if h x.1 ≠ c x.1 then (1 : ℝ) else 0))).symm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hinner :
        ∑ x : D.supp,
            D.weight x.1 * Real.exp (-(ε / 2) * if h x.1 ≠ c x.1 then (1 : ℝ) else 0) =
          ∑ x ∈ D.supp,
            (D.weight x - D.weight x * (if h x ≠ c x then (1 : ℝ) else 0) *
              (1 - Real.exp (-(ε / 2)))) := by
      rw [Finset.univ_eq_attach,
        Finset.sum_attach D.supp (fun x =>
          D.weight x * Real.exp (-(ε / 2) * if h x ≠ c x then (1 : ℝ) else 0))]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : h x ≠ c x
      · simp [hx]; ring
      · simp [hx]
    rw [hinner, Finset.sum_sub_distrib, D.sum_weight, ← Finset.sum_mul]
    rfl
  -- Expected complement probability ≤ |C| * exp(-n * α * (1 - exp(-ε / 2))) ≤ β.
  have hbad_β : ∫⁻ S, A S Bᶜ ∂(sampleMeasure D c n) ≤ ENNReal.ofReal β := by
    rw [lintegral_sampleMeasure_of_measurableSingleton]
    have hrewrite : ∀ f : Fin n → D.supp,
        A (fun i => ((f i).1, c (f i).1)) Bᶜ =
          ∑ ω : Fin C.card,
            if α < trueErr D c (hypsC ω) then
              expMechHypPMF hypsC ε (fun i => ((f i).1, c (f i).1)) ω
            else 0 := by
      intro f
      rw [Measure.map_apply hmeas_toSetC hBm.compl, PMF.toMeasure_apply_fintype]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hω : α < trueErr D c (hypsC ω)
      · have hmem : toSetC ω ∉ B := by simp [hB_def, errorBall, toSetC, hypsC, hω]
        simp [hω, hmem]
      · have hmem : toSetC ω ∈ B := by
          simp only [hB_def, errorBall, Set.mem_ofPred_eq, toSetC]
          linarith
        simp [hω, hmem]
    simp_rw [hrewrite, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm_ω : ∀ ω : Fin C.card,
        ∑ f : Fin n → D.supp,
          ENNReal.ofReal (∏ i : Fin n, D.weight (f i).1) *
            (if α < trueErr D c (hypsC ω) then
              expMechHypPMF hypsC ε (fun i => ((f i).1, c (f i).1)) ω
            else 0) ≤
          ENNReal.ofReal (Real.exp (-((n : ℝ) * (α * (1 - Real.exp (-(ε / 2))))))) := by
      intro ω
      by_cases hω : α < trueErr D c (hypsC ω)
      · simp only [hω, ↓reduceIte]
        have hstep1 :
            ∑ f : Fin n → D.supp,
              ENNReal.ofReal (∏ i : Fin n, D.weight (f i).1) *
                expMechHypPMF hypsC ε (fun i => ((f i).1, c (f i).1)) ω ≤
              ENNReal.ofReal (∑ f : Fin n → D.supp,
                (∏ i : Fin n, D.weight (f i).1) *
                  Real.exp (-(ε / 2) *
                    (empErrCount (fun i => ((f i).1, c (f i).1)) (hypsC ω) : ℝ))) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun f _ =>
            mul_nonneg (prod_weight_nonneg D f) (Real.exp_nonneg _))]
          refine Finset.sum_le_sum fun f _ => ?_
          rw [ENNReal.ofReal_mul (prod_weight_nonneg D f)]
          exact mul_le_mul_right (hpmf_le f ω) _
        refine hstep1.trans ?_
        rw [hmgf (hypsC ω)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hp_le1 : trueErr D c (hypsC ω) ≤ 1 := trueErr_le_one D c (hypsC ω)
        have hbase_nn : 0 ≤ 1 - trueErr D c (hypsC ω) * (1 - Real.exp (-(ε / 2))) := by
          have : trueErr D c (hypsC ω) * (1 - Real.exp (-(ε / 2))) ≤ 1 * 1 :=
            mul_le_mul hp_le1 hη_le1 hη_pos.le zero_le_one
          linarith
        have hbase_le :
            1 - trueErr D c (hypsC ω) * (1 - Real.exp (-(ε / 2))) ≤
              Real.exp (-(α * (1 - Real.exp (-(ε / 2))))) := by
          have h1 : 1 - trueErr D c (hypsC ω) * (1 - Real.exp (-(ε / 2))) ≤
              1 - α * (1 - Real.exp (-(ε / 2))) := by
            have := mul_le_mul_of_nonneg_right hω.le hη_pos.le
            linarith
          exact h1.trans (by linarith [Real.add_one_le_exp (-(α * (1 - Real.exp (-(ε / 2)))))])
        calc
          (1 - trueErr D c (hypsC ω) * (1 - Real.exp (-(ε / 2)))) ^ n
            ≤ (Real.exp (-(α * (1 - Real.exp (-(ε / 2)))))) ^ n :=
              pow_le_pow_left₀ hbase_nn hbase_le n
          _ = Real.exp (-((n : ℝ) * (α * (1 - Real.exp (-(ε / 2)))))) := by
              rw [← Real.exp_natCast_mul]
              congr 1; ring
      · simp only [hω, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        exact zero_le
    calc
      ∑ ω : Fin C.card, ∑ f : Fin n → D.supp,
          ENNReal.ofReal (∏ i : Fin n, D.weight (f i).1) *
            (if α < trueErr D c (hypsC ω) then
              expMechHypPMF hypsC ε (fun i => ((f i).1, c (f i).1)) ω
            else 0)
        ≤ ∑ _ω : Fin C.card,
            ENNReal.ofReal (Real.exp (-((n : ℝ) * (α * (1 - Real.exp (-(ε / 2))))))) :=
          Finset.sum_le_sum fun ω _ => hterm_ω ω
      _ = ENNReal.ofReal ((C.card : ℝ) *
            Real.exp (-((n : ℝ) * (α * (1 - Real.exp (-(ε / 2))))))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal β := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hn_ge :
              Real.log ((C.card : ℝ) / β) / (α * (1 - Real.exp (-(ε / 2)))) ≤ (n : ℝ) :=
            Nat.le_ceil _
          have harg : Real.log ((C.card : ℝ) / β) ≤ (n : ℝ) * (α * (1 - Real.exp (-(ε / 2)))) := by
            have := mul_le_mul_of_nonneg_right hn_ge (mul_pos hα0 hη_pos).le
            rwa [div_mul_cancel₀ _ (mul_pos hα0 hη_pos).ne'] at this
          have hexp :
              Real.exp (-((n : ℝ) * (α * (1 - Real.exp (-(ε / 2)))))) ≤ β / (C.card : ℝ) := by
            calc
              Real.exp (-((n : ℝ) * (α * (1 - Real.exp (-(ε / 2))))))
                ≤ Real.exp (-Real.log ((C.card : ℝ) / β)) := Real.exp_le_exp.mpr (by linarith)
              _ = ((C.card : ℝ) / β)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
              _ = β / (C.card : ℝ) := inv_div _ _
          calc
            (C.card : ℝ) * Real.exp (-((n : ℝ) * (α * (1 - Real.exp (-(ε / 2))))))
              ≤ (C.card : ℝ) * (β / (C.card : ℝ)) := mul_le_mul_of_nonneg_left hexp hM_pos.le
            _ = β := mul_div_cancel₀ β hM_pos.ne'
  -- Convert complement upper bound to errorBall lower bound via exact finite sum.
  have hsum_one :
      (∫⁻ S, A S B ∂(sampleMeasure D c n)) + (∫⁻ S, A S Bᶜ ∂(sampleMeasure D c n)) = 1 := by
    have h1 : ∀ S : Fin n → X × Bool, A S B + A S Bᶜ = 1 := fun S => by
      have := hprob S
      rw [measure_add_measure_compl hBm, measure_univ]
    have h2 : ∫⁻ _S, (1 : ℝ≥0∞) ∂(sampleMeasure D c n) = 1 := by simp
    rw [← h2, lintegral_sampleMeasure_of_measurableSingleton,
      lintegral_sampleMeasure_of_measurableSingleton,
      lintegral_sampleMeasure_of_measurableSingleton, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← mul_add, h1]
  have hbad_ne_top : (∫⁻ S, A S Bᶜ ∂(sampleMeasure D c n)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbad_β
  rw [ENNReal.eq_sub_of_add_eq hbad_ne_top hsum_one, ENNReal.ofReal_sub 1 hβ0.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hbad_β 1

/-- **Theorem 3.4(2) (Complete Infinite-Class Dichotomy)**:
A nonempty concept class `C ⊆ {0,1}^X` (over any discrete domain `X`, empty, countable, or
uncountable) admits a proper pure `ε`-DP `(α, β)`-PAC learner (for any `α ∈ (0, 1/2)`,
`β ∈ (0, 1)`, `ε > 0`) **if and only if** `C` is finite. -/
theorem infinite_class_dichotomy {X : Type*} [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X]
    (C : Set (X → Bool)) (hC_ne : C.Nonempty)
    {ε α β : ℝ} (hε : 0 < ε) (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∃ (n : ℕ) (A : (Fin n → X × Bool) → Measure ↥C),
      IsProperPureDPPACLearner C n ε α β A) ↔ C.Finite := by
  constructor
  · rintro ⟨n, A, hA⟩
    exact proper_pureDP_implies_finite hA hε.le hαhalf hβ0.le hβ1
  · intro hC_fin
    let Cfin : Finset (X → Bool) := hC_fin.toFinset
    have hCeq : (Cfin : Set (X → Bool)) = C := Set.Finite.coe_toFinset hC_fin
    have hCfin_ne : Cfin.Nonempty := by
      obtain ⟨c, hc⟩ := hC_ne
      exact ⟨c, (Set.Finite.mem_toFinset hC_fin).mpr hc⟩
    rw [← hCeq]
    exact ⟨_, finite_admits_proper_pureDP Cfin hCfin_ne hε hα0 hβ0⟩

/-! #### Concrete Proper-vs-Improper Separation Witness: `POINT_N`, `POINT X`, and `POINT_ℕ` -/

/-- Point function `1_a : X → Bool` evaluating to `true` only at `a`. -/
def pointConcept {X : Type*} [DecidableEq X] (a : X) : X → Bool :=
  fun x => decide (x = a)

/-- The class `POINT(X) := {1_a | a ∈ X}` of point functions on domain `X`. -/
def POINT (X : Type*) [DecidableEq X] : Set (X → Bool) :=
  Set.range pointConcept

lemma pointConcept_injective {X : Type*} [DecidableEq X] :
    Function.Injective (pointConcept (X := X)) := by
  intro a b hab
  have h := congrFun hab a
  simpa [pointConcept] using h

/-- **Proper Pure-DP Lower Bound on `POINT_N` (`Ω(log N / ε)`)**:
Every proper `ε`-DP `(α, β)`-PAC learner for `POINT (Fin N)` using `n` samples satisfies
`N * (1 - β) ≤ exp(n * ε)`, i.e., `n * ε ≥ ln N - ln(1 / (1 - β))`. -/
theorem point_proper_pureDP_lower_bound {N n : ℕ} (hN : 1 ≤ N) {ε α β : ℝ}
    {A : (Fin n → Fin N × Bool) → Measure ↥(POINT (Fin N))}
    (hA : IsProperPureDPPACLearner (POINT (Fin N)) n ε α β A)
    (hα : α < 1) (hβ : β < 1) :
    (N : ℝ) * (1 - β) ≤ Real.exp ((n : ℝ) * ε) ∧
    Real.log (N : ℝ) - Real.log (1 / (1 - β)) ≤ (n : ℝ) * ε := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let S₀ : Fin n → Fin N × Bool := fun _ => (⟨0, hN⟩, false)
  have hcov := hA.to_fracCover S₀
  have : IsProbabilityMeasure (A S₀) := hcov.1
  let E : Fin N → Set ↥(POINT (Fin N)) :=
    fun a => errorBall (POINT (Fin N)) (FinDist.dirac a) (pointConcept a) α
  have hdisj : Pairwise fun a b : Fin N => Disjoint (E a) (E b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro c hca hcb
    obtain ⟨x, hx⟩ := c.2
    have hta : trueErr (FinDist.dirac a) (pointConcept a) c.1 ≤ α := hca
    have htb : trueErr (FinDist.dirac b) (pointConcept b) c.1 ≤ α := hcb
    rw [trueErr_dirac, ← hx] at hta htb
    have hxa : x = a := by
      by_contra hne
      have h1 : (if pointConcept x a ≠ pointConcept a a then (1 : ℝ) else 0) = 1 := by
        simp [pointConcept, Ne.symm hne]
      linarith
    have hxb : x = b := by
      by_contra hne
      have h1 : (if pointConcept x b ≠ pointConcept b b then (1 : ℝ) else 0) = 1 := by
        simp [pointConcept, Ne.symm hne]
      linarith
    exact hab (hxa.symm.trans hxb)
  have hsum_le : ∑ a : Fin N, A S₀ (E a) ≤ 1 := by
    have hunion : A S₀ (⋃ a : Fin N, E a) = ∑ a : Fin N, A S₀ (E a) := by
      rw [measure_iUnion hdisj (fun a => measurableSet_errorBall _ _ _ _), tsum_fintype]
    rw [← hunion]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hlow :
      ENNReal.ofReal ((N : ℝ) * ((1 - β) * Real.exp (-((n : ℝ) * ε)))) ≤
        ∑ a : Fin N, A S₀ (E a) := by
    calc
      ENNReal.ofReal ((N : ℝ) * ((1 - β) * Real.exp (-((n : ℝ) * ε))))
        = (N : ℝ≥0∞) * ENNReal.ofReal ((1 - β) * Real.exp (-((n : ℝ) * ε))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ _a : Fin N, ENNReal.ofReal ((1 - β) * Real.exp (-((n : ℝ) * ε))) := by
          simp [nsmul_eq_mul]
      _ ≤ ∑ a : Fin N, A S₀ (E a) :=
          Finset.sum_le_sum fun a _ => hcov.2 (pointConcept a) ⟨a, rfl⟩ (FinDist.dirac a)
  have hreal_step : (N : ℝ) * ((1 - β) * Real.exp (-((n : ℝ) * ε))) ≤ 1 := by
    have hle1 : ENNReal.ofReal ((N : ℝ) * ((1 - β) * Real.exp (-((n : ℝ) * ε)))) ≤
        ENNReal.ofReal 1 := by
      simpa [ENNReal.ofReal_one] using hlow.trans hsum_le
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle1
  have hmain : (N : ℝ) * (1 - β) ≤ Real.exp ((n : ℝ) * ε) := by
    have hmul := mul_le_mul_of_nonneg_right hreal_step (Real.exp_nonneg ((n : ℝ) * ε))
    calc
      (N : ℝ) * (1 - β)
        = (N : ℝ) * ((1 - β) * (Real.exp (-((n : ℝ) * ε)) * Real.exp ((n : ℝ) * ε))) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = (N : ℝ) * ((1 - β) * Real.exp (-((n : ℝ) * ε))) * Real.exp ((n : ℝ) * ε) := by ring
      _ ≤ 1 * Real.exp ((n : ℝ) * ε) := hmul
      _ = Real.exp ((n : ℝ) * ε) := one_mul _
  refine ⟨hmain, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1β : 0 < 1 - β := by linarith
  have hlog := Real.log_le_log (mul_pos hN_pos h1β) hmain
  rw [Real.log_mul hN_pos.ne' h1β.ne', Real.log_exp] at hlog
  have hinv : Real.log (1 / (1 - β)) = -Real.log (1 - β) := by
    rw [one_div, Real.log_inv]
  linarith

/-- Hash-bucket hypothesis `h_{g, r}(x) := [g(x) = r]` on an arbitrary domain `X`. -/
def hashHyp {X : Type*} {m : ℕ} (g : X → Fin m) (r : Fin m) : X → Bool :=
  fun x => decide (g x = r)

/-- Uniform probability measure on `Fin m` (`m ≠ 0`). -/
noncomputable def unifFin (m : ℕ) [NeZero m] : Measure (Fin m) :=
  (m : ℝ≥0∞)⁻¹ • Measure.count

instance instIsProbabilityMeasureUnifFin (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (unifFin m) := ⟨by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp [unifFin, ENNReal.inv_mul_cancel hm0 (ENNReal.natCast_ne_top m)]⟩

/-- Product uniform measure on random hash functions `g : X → Fin m` over an arbitrary domain `X`. -/
noncomputable def hashMeasure (X : Type*) (m : ℕ) [NeZero m] : Measure (X → Fin m) :=
  Measure.infinitePi fun _ : X => unifFin m

instance instIsProbabilityMeasureHashMeasure (X : Type*) (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (hashMeasure X m) := by
  unfold hashMeasure; infer_instance

/-- Exact collision probability `Pr_{g ~ hashMeasure X m}[g x = g a] = 1 / m` for `x ≠ a`. -/
lemma hashMeasure_collision {X : Type*} [DecidableEq X] {m : ℕ} [NeZero m]
    {a x : X} (hxa : x ≠ a) :
    hashMeasure X m {g | g x = g a} = (m : ℝ≥0∞)⁻¹ := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hU : {g : X → Fin m | g x = g a} =
      ⋃ r : Fin m, Set.pi (({x, a} : Finset X) : Set X) (fun _ => ({r} : Set (Fin m))) := by
    ext g; simp [eq_comm]
  have hd : Pairwise fun r s : Fin m => Disjoint
      (Set.pi (({x, a} : Finset X) : Set X) (fun _ => ({r} : Set (Fin m))))
      (Set.pi (({x, a} : Finset X) : Set X) (fun _ => ({s} : Set (Fin m)))) := by
    intro r s hrs
    rw [Set.disjoint_left]
    intro g h1 h2
    have e1 : g x = r := by simpa using h1 x (by simp)
    have e2 : g x = s := by simpa using h2 x (by simp)
    exact hrs (e1.symm.trans e2)
  have hmeas : ∀ r : Fin m, MeasurableSet
      (Set.pi (({x, a} : Finset X) : Set X) (fun _ => ({r} : Set (Fin m)))) := fun r =>
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _
  have hs : ∀ r : Fin m, unifFin m {r} = (m : ℝ≥0∞)⁻¹ := fun r => by simp [unifFin]
  rw [hU, measure_iUnion hd hmeas, tsum_fintype]
  have hpi : ∀ r : Fin m, hashMeasure X m
      (Set.pi (({x, a} : Finset X) : Set X) (fun _ => ({r} : Set (Fin m)))) =
      (m : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)⁻¹ := by
    intro r
    unfold hashMeasure
    rw [Measure.infinitePi_pi (μ := fun _ : X => unifFin m) (s := {x, a}) (t := fun _ => {r})
      (fun _ _ => measurableSet_singleton _), Finset.prod_pair hxa, hs]
  simp_rw [hpi]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top m), one_mul]

private lemma lintegral_finset_sum_of_measurable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self _ _)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private def toUnivHyp {X : Type*} (h : X → Bool) : ↥(Set.univ : Set (X → Bool)) :=
  ⟨h, Set.mem_univ h⟩

private lemma measurable_hashHyp {X : Type*} {m : ℕ} (r : Fin m) :
    Measurable fun g : X → Fin m => toUnivHyp (hashHyp g r) := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun x => ?_)
  exact (Measurable.of_discrete (f := fun s : Fin m => decide (s = r))).comp (measurable_pi_apply x)

/-- Per-hash Exponential Mechanism kernel over `m` hash buckets on an arbitrary domain `X`. -/
private noncomputable def hashExpKernel {X : Type*} {m n : ℕ} [NeZero m]
    (ε : ℝ) (S : Fin n → X × Bool) (g : X → Fin m) :
    Measure ↥(Set.univ : Set (X → Bool)) :=
  Measure.map (fun r => toUnivHyp (hashHyp g r)) (expMechHypPMF (hashHyp g) ε S).toMeasure

private instance instIsProbabilityMeasureHashExpKernel {X : Type*} {m n : ℕ} [NeZero m]
    (ε : ℝ) (S : Fin n → X × Bool) (g : X → Fin m) :
    IsProbabilityMeasure (hashExpKernel ε S g) :=
  ⟨by rw [hashExpKernel, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma measurable_empErrCount_hash {X : Type*} {m n : ℕ}
    (S : Fin n → X × Bool) (r : Fin m) :
    Measurable fun g : X → Fin m => empErrCount S (hashHyp g r) := by
  have : (fun g : X → Fin m => empErrCount S (hashHyp g r)) =
      fun g => ∑ i : Fin n, if decide (g (S i).1 = r) ≠ (S i).2 then (1 : ℕ) else 0 := by
    funext g
    rw [empErrCount, Finset.card_eq_sum_ones, Finset.sum_filter]; rfl
  rw [this]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Measurable.of_discrete
    (f := fun s : Fin m => if decide (s = r) ≠ (S i).2 then (1 : ℕ) else 0)).comp
      (measurable_pi_apply _)

private lemma measurable_hashExpKernel {X : Type*} {m n : ℕ} [NeZero m]
    (ε : ℝ) (S : Fin n → X × Bool) :
    Measurable (hashExpKernel (X := X) (m := m) ε S) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have hw : ∀ r : Fin m, Measurable fun g : X → Fin m =>
      Real.exp (ε / (2 * 1) * negEmpErrScore (hashHyp g) S r) := fun r =>
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp
        (measurable_empErrCount_hash S r)).neg))
  have hrew : (fun g : X → Fin m => hashExpKernel ε S g E) =
      fun g => ∑ r : Fin m, (({g | toUnivHyp (hashHyp g r) ∈ E} : Set (X → Fin m)).indicator
        (fun g => expMechHypPMF (hashHyp g) ε S r) g) := by
    funext g
    rw [hashExpKernel, Measure.map_apply Measurable.of_discrete hE, PMF.toMeasure_apply_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : toUnivHyp (hashHyp g r) ∈ E <;> simp [hr, Set.indicator]
  rw [hrew]
  refine Finset.measurable_sum _ fun r _ => Measurable.indicator ?_ (measurable_hashHyp r hE)
  unfold expMechHypPMF expMechPMF boltzmannPMF
  simp only [PMF.ofFintype_apply]
  refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
  · exact hw r
  · show Measurable fun g : X → Fin m =>
      expPartition (ε / (2 * 1)) (negEmpErrScore (hashHyp g)) S
    unfold expPartition
    exact Finset.measurable_sum _ fun r' _ => hw r'

/-- **Constructive `O_{α,β,ε}(1)` Improper Pure-DP PAC Learner for `POINT X` on ANY Discrete Domain**:
A single sample complexity `n₀(α, β, ε)` works uniformly for every discrete domain `X` (finite,
countably infinite such as `ℕ`, or uncountable), using `Measure.infinitePi` to sample a random
hash `g : X → Fin m` followed by `DPTheory.expMechPMF` over the `m` hash buckets. -/
theorem point_improper_pureDP_upper_bound_any {ε α β : ℝ}
    (hε : 0 < ε) (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ n₀ : ℕ, ∀ (X : Type*) [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X],
      ∃ A : (Fin n₀ → X × Bool) → Measure ↥(Set.univ : Set (X → Bool)),
        IsPureDPPACLearner (POINT X) Set.univ n₀ ε α β A := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (12 / (α * β)))
  have hm1R : (1 : ℝ) ≤ m := (le_max_left _ _).trans hm
  have hm_ge : 12 / (α * β) ≤ (m : ℝ) := (le_max_right _ _).trans hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm1R
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := by linarith
  let γ : ℝ := α / 4
  have hγ : 0 < γ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (max (3 * (m : ℝ) / (β * γ ^ 2))
    ((2 / (ε * γ)) * Real.log (3 * (m : ℝ) / β))))
  have hn1R : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by exact_mod_cast hn1R
  have hn_pos : (0 : ℝ) < n := by linarith
  have ha : 3 * (m : ℝ) / (β * γ ^ 2) ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hb : (2 / (ε * γ)) * Real.log (3 * (m : ℝ) / β) ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hterm1 : (m : ℝ) / ((n : ℝ) * γ ^ 2) ≤ β / 3 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at ha
    nlinarith
  have hterm2 : (m : ℝ) * Real.exp (-(ε * ((n : ℝ) * γ) / 2)) ≤ β / 3 := by
    have h1 : Real.log (3 * (m : ℝ) / β) ≤ ε * ((n : ℝ) * γ) / 2 := by
      have := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ε * γ / 2)
      have e : ε * γ / 2 * ((2 / (ε * γ)) * Real.log (3 * (m : ℝ) / β)) =
        Real.log (3 * (m : ℝ) / β) := by field_simp
      linarith
    have h2 : Real.exp (-(ε * ((n : ℝ) * γ) / 2)) ≤ β / (3 * m) := by
      calc _ ≤ Real.exp (-Real.log (3 * (m : ℝ) / β)) := Real.exp_le_exp.mpr (by linarith)
        _ = (3 * (m : ℝ) / β)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = _ := by rw [inv_div]
    calc _ ≤ (m : ℝ) * (β / (3 * m)) := mul_le_mul_of_nonneg_left h2 hm_pos.le
      _ = β / 3 := by field_simp
  refine ⟨n, fun X _ _ _ => ⟨fun S => (hashMeasure X m).bind (hashExpKernel ε S), ?_, ?_, ?_⟩⟩
  · intro S
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ (measurable_hashExpKernel ε S).aemeasurable]
    simp
  · intro S S' hadj E hE
    simp only
    rw [Measure.bind_apply hE (measurable_hashExpKernel ε S).aemeasurable,
      Measure.bind_apply hE (measurable_hashExpKernel ε S').aemeasurable,
      ← lintegral_const_mul _ (show Measurable fun g : X → Fin m => hashExpKernel ε S' g E from
        (Measure.measurable_coe hE).comp (measurable_hashExpKernel ε S'))]
    exact lintegral_mono fun g => PureDP.postprocess_map
      (expMechHypPMF_pureDP (hashHyp g) hε.le) Measurable.of_discrete S S' hadj E hE
  · rintro c ⟨a, rfl⟩ D
    set B := errorBall Set.univ D (pointConcept a) α with hB
    have hBm : MeasurableSet B := measurableSet_errorBall _ _ _ _
    let err : (X → Fin m) → ℝ := fun g => trueErr D (pointConcept a) (hashHyp g (g a))
    let bad : Set (X → Fin m) := {g | ENNReal.ofReal (α / 4) ≤ ENNReal.ofReal (err g)}
    have hsetm : ∀ x : X, MeasurableSet {g : X → Fin m | g x = g a} := fun x =>
      measurableSet_eq_fun (measurable_pi_apply x) (measurable_pi_apply a)
    have herr_eq : ∀ g, ENNReal.ofReal (err g) ≤ ∑ x ∈ D.supp, ENNReal.ofReal (D.weight x) *
        (if x = a then 0 else ({g : X → Fin m | g x = g a}).indicator 1 g) := by
      intro g
      simp only [err, trueErr]
      rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (D.weight_nonneg x)
        (by split_ifs <;> norm_num))]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [ENNReal.ofReal_mul (D.weight_nonneg x)]
      gcongr
      by_cases hxa : x = a
      · subst hxa; simp [hashHyp, pointConcept]
      · by_cases hg : g x = g a <;> simp [hashHyp, pointConcept, hxa, hg]
    have hErrInt : ∫⁻ g, ENNReal.ofReal (err g) ∂(hashMeasure X m) ≤ (m : ℝ≥0∞)⁻¹ := by
      refine (lintegral_mono herr_eq).trans ?_
      rw [lintegral_finset_sum_of_measurable]
      · calc _ ≤ ∑ x ∈ D.supp, ENNReal.ofReal (D.weight x) * (m : ℝ≥0∞)⁻¹ := by
              refine Finset.sum_le_sum fun x _ => ?_
              by_cases hxa : x = a
              · simp [hxa]
              · simp only [hxa, ↓reduceIte]
                rw [lintegral_const_mul _ (measurable_one.indicator (hsetm x)),
                  lintegral_indicator_one (hsetm x), hashMeasure_collision hxa]
          _ = (m : ℝ≥0∞)⁻¹ := by
              rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
                (fun x _ => D.weight_nonneg x), D.sum_weight, ENNReal.ofReal_one, one_mul]
      · intro x _
        by_cases hxa : x = a
        · simp [hxa]
        · simp only [hxa, ↓reduceIte]
          exact (measurable_one.indicator (hsetm x)).const_mul _
    have herrm : Measurable err := by
      show Measurable fun g : X → Fin m =>
        ∑ x ∈ D.supp, D.weight x * if hashHyp g (g a) x ≠ pointConcept a x then (1 : ℝ) else 0
      refine Finset.measurable_sum _ fun x _ => Measurable.const_mul ?_ _
      have hp : Measurable fun g : X → Fin m => (g x, g a) :=
        (measurable_pi_apply x).prodMk (measurable_pi_apply a)
      exact (Measurable.of_discrete (f := fun p : Fin m × Fin m =>
        if decide (p.1 = p.2) ≠ pointConcept a x then (1 : ℝ) else 0)).comp hp
    have hbadm : MeasurableSet bad :=
      measurableSet_le measurable_const (ENNReal.measurable_ofReal.comp herrm)
    have hbad : hashMeasure X m bad ≤ ENNReal.ofReal (β / 3) := by
      have hmk := mul_meas_ge_le_lintegral₀ (μ := hashMeasure X m)
        (ENNReal.measurable_ofReal.comp herrm).aemeasurable (ENNReal.ofReal (α / 4))
      have h1 : ENNReal.ofReal (α / 4) * hashMeasure X m bad ≤ ENNReal.ofReal (α / 4 * (β / 3)) := by
        refine hmk.trans (hErrInt.trans ?_)
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hm_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_le_comm₀ hm_pos (by positivity)]
        refine le_trans (le_of_eq ?_) hm_ge
        field_simp; norm_num
      rw [ENNReal.ofReal_mul (by positivity)] at h1
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top).mp h1
    have hgood : ∀ g, g ∉ bad →
        ∫⁻ S, hashExpKernel ε S g Bᶜ ∂(sampleMeasure D (pointConcept a) n) ≤
          ENNReal.ofReal (2 * β / 3) := by
      intro g hg
      have hlt : err g ≤ α - 3 * γ := by
        by_contra hcon
        refine hg (ENNReal.ofReal_le_ofReal ?_)
        have : α - 3 * γ = α / 4 := by simp only [γ]; ring
        linarith [not_le.mp hcon]
      have h := expMechHypPMF_bad_prob_le (α := α) (hashHyp g) D (pointConcept a) hn1 hε.le hγ
        ⟨g a, hlt⟩
      have hpre : ∀ S : Fin n → X × Bool, hashExpKernel ε S g Bᶜ =
          (expMechHypPMF (hashHyp g) ε S).toMeasure
            {r : Fin m | α < trueErr D (pointConcept a) (hashHyp g r)} := by
        intro S
        rw [hashExpKernel, Measure.map_apply Measurable.of_discrete hBm.compl]
        congr 1; ext r; simp [hB, errorBall, toUnivHyp]
      simp_rw [hpre]
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [Fintype.card_fin]
      linarith
    have hfail :
        ∫⁻ S, (hashMeasure X m).bind (hashExpKernel ε S) Bᶜ ∂(sampleMeasure D (pointConcept a) n) ≤
          ENNReal.ofReal β := by
      have hcm : ∀ S : Fin n → X × Bool, Measurable fun g : X → Fin m => hashExpKernel ε S g Bᶜ :=
        fun S => (Measure.measurable_coe hBm.compl).comp (measurable_hashExpKernel ε S)
      calc _ = ∫⁻ g, ∫⁻ S, hashExpKernel ε S g Bᶜ
              ∂(sampleMeasure D (pointConcept a) n) ∂(hashMeasure X m) := by
            simp_rw [lintegral_sampleMeasure_of_measurableSingleton]
            rw [lintegral_finset_sum_of_measurable _ fun f _ => (hcm _).const_mul _]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [lintegral_const_mul _ (hcm _),
              Measure.bind_apply hBm.compl (measurable_hashExpKernel ε _).aemeasurable]
        _ ≤ ∫⁻ g, (bad.indicator 1 g + ENNReal.ofReal (2 * β / 3)) ∂(hashMeasure X m) := by
            refine lintegral_mono fun g => ?_
            by_cases hg : g ∈ bad
            · simp only [hg, Set.indicator_of_mem, Pi.one_apply]
              refine le_trans ?_ le_self_add
              refine (lintegral_mono fun S => prob_le_one).trans ?_
              simp
            · simp only [hg, not_false_eq_true, Set.indicator_of_notMem, zero_add]
              exact hgood g hg
        _ = hashMeasure X m bad + ENNReal.ofReal (2 * β / 3) := by
            rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hbadm]; simp
        _ ≤ ENNReal.ofReal (β / 3) + ENNReal.ofReal (2 * β / 3) := by gcongr
        _ = ENNReal.ofReal β := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hprob : ∀ S : Fin n → X × Bool,
        IsProbabilityMeasure ((hashMeasure X m).bind (hashExpKernel ε S)) := by
      intro S
      refine ⟨?_⟩
      rw [Measure.bind_apply MeasurableSet.univ (measurable_hashExpKernel ε S).aemeasurable]
      simp
    have hone :
        ∫⁻ S, (hashMeasure X m).bind (hashExpKernel ε S) B ∂(sampleMeasure D (pointConcept a) n) +
        ∫⁻ S, (hashMeasure X m).bind (hashExpKernel ε S) Bᶜ ∂(sampleMeasure D (pointConcept a) n) =
          1 := by
      have h1 : ∀ S : Fin n → X × Bool,
          (hashMeasure X m).bind (hashExpKernel ε S) B +
          (hashMeasure X m).bind (hashExpKernel ε S) Bᶜ = 1 := fun S => by
        have := hprob S
        rw [measure_add_measure_compl hBm, measure_univ]
      have h2 : ∫⁻ _S, (1 : ℝ≥0∞) ∂(sampleMeasure D (pointConcept a) n) = 1 := by simp
      rw [← h2, lintegral_sampleMeasure_of_measurableSingleton,
        lintegral_sampleMeasure_of_measurableSingleton,
        lintegral_sampleMeasure_of_measurableSingleton, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← mul_add, h1]
    have hne :
        ∫⁻ S, (hashMeasure X m).bind (hashExpKernel ε S) Bᶜ
          ∂(sampleMeasure D (pointConcept a) n) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfail
    rw [ENNReal.eq_sub_of_add_eq hne hone, ENNReal.ofReal_sub 1 hβ0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hfail 1

/-- **Constructive `O_{α,β,ε}(1)` Improper Pure-DP PAC Learner for `POINT_N` (Sample Complexity
Completely Independent of `N`)**:
Direct specialization of `point_improper_pureDP_upper_bound_any` to `X = Fin N`. -/
theorem point_improper_pureDP_upper_bound {ε α β : ℝ}
    (hε : 0 < ε) (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ n₀ : ℕ, ∀ N : ℕ, 1 ≤ N →
      ∃ A : (Fin n₀ → Fin N × Bool) → Measure ↥(Set.univ : Set (Fin N → Bool)),
        IsPureDPPACLearner (POINT (Fin N)) Set.univ n₀ ε α β A := by
  obtain ⟨n₀, h⟩ := point_improper_pureDP_upper_bound_any hε hα0 hβ0 hβ1
  exact ⟨n₀, fun N _ => h (Fin N)⟩

/-- **Proper-vs-Improper Separation Witness (`O(1)` vs. `Ω(log N / ε)` Exponential Gap on `POINT_N`)**:
For every `α ∈ (0, 1/2)`, `β ∈ (0, 1)`, `ε > 0`, there is a constant `n₀` such that:
1. For EVERY `N ≥ 1`, `POINT (Fin N)` is improperly `ε`-DP `(α, β)`-PAC learnable with `n₀`
   samples, whereas every proper learner satisfies `ln N - ln(1 / (1 - β)) ≤ n * ε`; and
2. In particular, for every target threshold `M : ℝ`, some `N ≥ 1` requires strictly more than `M`
   proper samples while remaining improperly learnable with `n₀` samples. -/
theorem proper_vs_improper_separation {ε α β : ℝ}
    (hε : 0 < ε) (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ n₀ : ℕ,
      (∀ N : ℕ, 1 ≤ N →
        (∃ A : (Fin n₀ → Fin N × Bool) → Measure ↥(Set.univ : Set (Fin N → Bool)),
          IsPureDPPACLearner (POINT (Fin N)) Set.univ n₀ ε α β A) ∧
        (∀ (n : ℕ) (A : (Fin n → Fin N × Bool) → Measure ↥(POINT (Fin N))),
          IsProperPureDPPACLearner (POINT (Fin N)) n ε α β A →
            Real.log (N : ℝ) - Real.log (1 / (1 - β)) ≤ (n : ℝ) * ε)) ∧
      (∀ M : ℝ, ∃ N : ℕ, 1 ≤ N ∧
        (∃ A : (Fin n₀ → Fin N × Bool) → Measure ↥(Set.univ : Set (Fin N → Bool)),
          IsPureDPPACLearner (POINT (Fin N)) Set.univ n₀ ε α β A) ∧
        (∀ (n : ℕ) (A : (Fin n → Fin N × Bool) → Measure ↥(POINT (Fin N))),
          IsProperPureDPPACLearner (POINT (Fin N)) n ε α β A → M < (n : ℝ))) := by
  obtain ⟨n₀, hupper⟩ := point_improper_pureDP_upper_bound hε hα0 hβ0 hβ1
  refine ⟨n₀, fun N hN => ⟨hupper N hN, fun n A hA =>
      (point_proper_pureDP_lower_bound hN hA (by linarith) hβ1).2⟩, fun M => ?_⟩
  let N : ℕ := Nat.ceil (Real.exp (M * ε + Real.log (1 / (1 - β)))) + 1
  have hN1 : 1 ≤ N := by omega
  refine ⟨N, hN1, hupper N hN1, fun n A hA => ?_⟩
  have hlow := (point_proper_pureDP_lower_bound hN1 hA (by linarith) hβ1).2
  have hN_gt : Real.exp (M * ε + Real.log (1 / (1 - β))) < (N : ℝ) := by
    have h1 : Real.exp (M * ε + Real.log (1 / (1 - β))) ≤
        (Nat.ceil (Real.exp (M * ε + Real.log (1 / (1 - β)))) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (M * ε + Real.log (1 / (1 - β)))) : ℝ) < (N : ℝ) := by
      exact_mod_cast Nat.lt_succ_self _
    exact lt_of_le_of_lt h1 h2
  have hlogN_gt : M * ε + Real.log (1 / (1 - β)) < Real.log (N : ℝ) := by
    calc
      M * ε + Real.log (1 / (1 - β))
        = Real.log (Real.exp (M * ε + Real.log (1 / (1 - β)))) := (Real.log_exp _).symm
      _ < Real.log (N : ℝ) := Real.log_lt_log (Real.exp_pos _) hN_gt
  have hlt : M * ε < (n : ℝ) * ε := by linarith
  exact lt_of_mul_lt_mul_right hlt hε.le

/-- **Infinite Proper Impossibility on `POINT ℕ`**:
`POINT ℕ` admits NO proper `ε`-DP `(α, β)`-PAC learner at any nontrivial `(ε, α, β)`. -/
theorem point_nat_not_properly_learnable {ε α β : ℝ}
    (hε : 0 ≤ ε) (hαhalf : α < 1 / 2) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ¬ ∃ (n : ℕ) (A : (Fin n → ℕ × Bool) → Measure ↥(POINT ℕ)),
        IsProperPureDPPACLearner (POINT ℕ) n ε α β A := by
  rintro ⟨n, A, hA⟩
  have hfin : (POINT ℕ).Finite := proper_pureDP_implies_finite hA hε hαhalf hβ0 hβ1
  have hinf : (POINT ℕ).Infinite := Set.infinite_range_of_injective pointConcept_injective
  exact hinf hfin

/-- **Infinite-Class Proper-vs-Improper Separation on `POINT ℕ` (Abstract, Theorem 3.4(2), Table 1)**:
On the single infinite class `POINT ℕ`, pure `ε`-DP `(α, β)`-PAC learning succeeds improperly over
`{0,1}^ℕ` with finite sample complexity, yet is impossible properly for every sample size `n`. -/
theorem point_nat_separation {ε α β : ℝ}
    (hε : 0 < ε) (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∃ (n : ℕ) (A : (Fin n → ℕ × Bool) → Measure ↥(Set.univ : Set (ℕ → Bool))),
      IsPureDPPACLearner (POINT ℕ) Set.univ n ε α β A) ∧
    ¬ ∃ (n : ℕ) (A : (Fin n → ℕ × Bool) → Measure ↥(POINT ℕ)),
      IsProperPureDPPACLearner (POINT ℕ) n ε α β A := by
  obtain ⟨n, h⟩ := point_improper_pureDP_upper_bound_any hε hα0 hβ0 hβ1
  exact ⟨⟨n, h ℕ⟩, point_nat_not_properly_learnable hε.le hαhalf hβ0.le hβ1⟩

end SeparationWitness

/-! ### SpecAudit Witnesses & Negative Controls -/

section SpecAuditWitnesses

/-- **Concrete Non-Vacuity Witness 1 (Theorem 3.4(1) `universal_double_log_floor_pureDP` +
`finite_admits_proper_pureDP` on `Fin 2 → Bool`, `|C| = 4`)**:
Constructs an actual compiled proper `1`-DP `(1/4, 1/4)`-PAC learner `A` for the full 4-concept
class `C = Finset.univ : Finset (Fin 2 → Bool)` via `finite_admits_proper_pureDP` and feeds that
exact learner directly into `universal_double_log_floor_pureDP`, certifying that all hypotheses
of the flagship double-logarithmic floor are jointly satisfiable. -/
theorem witness_universal_double_log_floor_pureDP_concrete :
    let C : Finset (Fin 2 → Bool) := Finset.univ
    let n : ℕ := Nat.ceil (Real.log ((C.card : ℝ) / (1 / 4 : ℝ)) /
      ((1 / 4 : ℝ) * (1 - Real.exp (-(1 / 2 : ℝ)))))
    C.card = 4 ∧
      ∃ A : (Fin n → Fin 2 × Bool) → Measure ↥(C : Set (Fin 2 → Bool)),
        IsProperPureDPPACLearner (C : Set (Fin 2 → Bool)) n 1 (1 / 4) (1 / 4) A ∧
        let L := Real.log (Real.log (4 : ℝ))
        let C_α := Real.log (1 / ((1 - 2 * (1 / 4 : ℝ)) ^ 2 * (Real.log 2 - binEntNat (1 / 4))))
        L - 2 * Real.log (L + (Real.log (2 * L + 4 * Real.log 2 + 2) + Real.log 2 + 2) / 2) - C_α ≤
          (n : ℝ) * 1 + Real.log (1 / (1 - (1 / 4 : ℝ))) := by
  intro C n
  have hcard : C.card = 4 := by decide
  obtain ⟨A, hA⟩ := finite_admits_proper_pureDP C Finset.univ_nonempty
    (ε := 1) (α := 1 / 4) (β := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hfloor := universal_double_log_floor_pureDP C (by omega) hA
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcard, A, hA, by simpa [n, hcard] using hfloor⟩

/-- **Concrete Non-Vacuity Witness 2 (`POINT (Fin 4)` Proper Upper + Lower Bounds Simultaneously)**:
Constructs a proper `1`-DP `(1/4, 1/4)`-PAC learner for `POINT (Fin 4)` via
`finite_admits_proper_pureDP` and feeds it directly into `point_proper_pureDP_lower_bound`,
simultaneously verifying proper learnability and the matching `Ω(log N / ε)` lower bound
`4 * (3/4) ≤ exp(n)` and `log 4 - log (4/3) ≤ n`. -/
theorem witness_point4_proper_upper_and_lower :
    let Cfin : Finset (Fin 4 → Bool) := Finset.univ.image pointConcept
    let n : ℕ := Nat.ceil (Real.log ((Cfin.card : ℝ) / (1 / 4 : ℝ)) /
      ((1 / 4 : ℝ) * (1 - Real.exp (-(1 / 2 : ℝ)))))
    ∃ A : (Fin n → Fin 4 × Bool) → Measure ↥(POINT (Fin 4)),
      IsProperPureDPPACLearner (POINT (Fin 4)) n 1 (1 / 4) (1 / 4) A ∧
      (4 : ℝ) * (1 - 1 / 4) ≤ Real.exp ((n : ℝ) * 1) ∧
      Real.log (4 : ℝ) - Real.log (1 / (1 - (1 / 4 : ℝ))) ≤ (n : ℝ) * 1 := by
  intro Cfin n
  have hCeq : (Cfin : Set (Fin 4 → Bool)) = POINT (Fin 4) := by
    ext f
    simp [Cfin, POINT]
  have hne : Cfin.Nonempty := (Finset.univ_nonempty (α := Fin 4)).image pointConcept
  obtain ⟨A₀, hA₀⟩ := finite_admits_proper_pureDP Cfin hne
    (ε := 1) (α := 1 / 4) (β := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hAux : ∀ {S : Set (Fin 4 → Bool)} (_ : (Cfin : Set (Fin 4 → Bool)) = S)
      (A : (Fin n → Fin 4 × Bool) → Measure ↥(Cfin : Set (Fin 4 → Bool))),
      IsProperPureDPPACLearner (Cfin : Set (Fin 4 → Bool)) n 1 (1 / 4) (1 / 4) A →
      ∃ A' : (Fin n → Fin 4 × Bool) → Measure ↥S,
        IsProperPureDPPACLearner S n 1 (1 / 4) (1 / 4) A' := by
    rintro _ rfl A hA
    exact ⟨A, hA⟩
  obtain ⟨A, hA⟩ := hAux hCeq A₀ hA₀
  have hlb := point_proper_pureDP_lower_bound (N := 4) (by omega) hA (by norm_num) (by norm_num)
  exact ⟨A, hA, hlb.1, hlb.2⟩

/-- **Concrete Non-Vacuity Witness 3 (`point_nat_separation` + `infinite_class_dichotomy` at `ε=1, α=β=1/4`)**:
Instantiates the infinite-class proper-vs-improper separation on `POINT ℕ` and both directions of
`infinite_class_dichotomy` at concrete parameters `ε = 1, α = 1/4, β = 1/4`. -/
theorem witness_point_nat_separation_and_dichotomy_concrete :
    (∃ (n : ℕ) (A : (Fin n → ℕ × Bool) → Measure ↥(Set.univ : Set (ℕ → Bool))),
      IsPureDPPACLearner (POINT ℕ) Set.univ n 1 (1 / 4) (1 / 4) A) ∧
    (¬ ∃ (n : ℕ) (A : (Fin n → ℕ × Bool) → Measure ↥(POINT ℕ)),
      IsProperPureDPPACLearner (POINT ℕ) n 1 (1 / 4) (1 / 4) A) ∧
    (∃ (n : ℕ) (A : (Fin n → Fin 2 × Bool) → Measure ↥(POINT (Fin 2))),
      IsProperPureDPPACLearner (POINT (Fin 2)) n 1 (1 / 4) (1 / 4) A) := by
  have hsep := point_nat_separation (ε := 1) (α := 1 / 4) (β := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hne : (POINT (Fin 2)).Nonempty := ⟨pointConcept 0, 0, rfl⟩
  have hfin : (POINT (Fin 2)).Finite := Set.toFinite _
  have hdic := (infinite_class_dichotomy (POINT (Fin 2)) hne
    (ε := 1) (α := 1 / 4) (β := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr hfin
  exact ⟨hsep.1, hsep.2, hdic⟩

/-- **Anti-Gaming Negative Control 1 (Zero Measure Fails Probability-Guarded DP, PAC Learner, & Fractional Cover)**:
The zero measure `fun _ => 0` trivially satisfies raw `PureDP` for every `ε`, yet is rejected by
`DPTheory.ProbPureDP`, `IsProperPureDPPACLearner`, and `IsFracCover`. -/
theorem neg_ctrl_zero_measure_not_learner_or_cover (ε α β δ : ℝ) :
    let M0 : (Fin 1 → Fin 2 × Bool) → Measure ↥(POINT (Fin 2)) := fun _ => 0
    PureDP M0 HammingAdj ε ∧
      ¬ DPTheory.ProbPureDP M0 HammingAdj ε ∧
      ¬ IsProperPureDPPACLearner (POINT (Fin 2)) 1 ε α β M0 ∧
      ¬ IsFracCover (POINT (Fin 2)) (POINT (Fin 2)) α δ (0 : Measure ↥(POINT (Fin 2))) := by
  intro M0
  have hnot_prob : ¬ IsProbabilityMeasure (0 : Measure ↥(POINT (Fin 2))) := by
    intro h
    have := h.measure_univ
    simp at this
  refine ⟨fun _ _ _ _ _ => by simp [M0], ?_, ?_, ?_⟩
  · intro h; exact hnot_prob (h.1 (fun _ => (0, false)))
  · intro h; exact hnot_prob (h.1 (fun _ => (0, false)))
  · intro h; exact hnot_prob h.1

/-- **Anti-Gaming Negative Control 2 (Unnoised Deterministic Proper Learner Fails PureDP & PAC Learner)**:
The deterministic proper learner `A_det S = Measure.dirac ⟨pointConcept (S 0).1, ...⟩` outputs
valid probability measures on every dataset, yet fails `PureDP A_det HammingAdj ε` and hence
fails `IsProperPureDPPACLearner` for every `ε, α, β`. -/
theorem neg_ctrl_deterministic_point_learner_not_pureDP :
    let A_det : (Fin 1 → Fin 2 × Bool) → Measure ↥(POINT (Fin 2)) :=
      fun S => Measure.dirac ⟨pointConcept (S 0).1, (S 0).1, rfl⟩
    (∀ ε : ℝ, ¬ PureDP A_det HammingAdj ε) ∧
      (∀ ε α β : ℝ, ¬ IsProperPureDPPACLearner (POINT (Fin 2)) 1 ε α β A_det) := by
  intro A_det
  let S₀ : Fin 1 → Fin 2 × Bool := fun _ => (0, true)
  let S₁ : Fin 1 → Fin 2 × Bool := fun _ => (1, true)
  have hadj : HammingAdj S₀ S₁ := by
    exact (hammingDist_le_card_fintype (x := S₀) (y := S₁)).trans (by simp)
  let E : Set ↥(POINT (Fin 2)) := errorBall (POINT (Fin 2)) (FinDist.dirac (0 : Fin 2)) (pointConcept 0) (1 / 4)
  have hE : MeasurableSet E := measurableSet_errorBall _ _ _ _
  have h0_mem : (⟨pointConcept (0 : Fin 2), 0, rfl⟩ : ↥(POINT (Fin 2))) ∈ E := by
    simp [E, errorBall, trueErr_self]
  have h1_not : (⟨pointConcept (1 : Fin 2), 1, rfl⟩ : ↥(POINT (Fin 2))) ∉ E := by
    simp only [E, errorBall, Set.mem_ofPred_eq, trueErr_dirac, pointConcept]
    norm_num
  have h1 : A_det S₀ E = 1 := by
    dsimp only [A_det, S₀]
    rw [Measure.dirac_apply' _ hE, Set.indicator_of_mem h0_mem]
    rfl
  have h2 : A_det S₁ E = 0 := by
    dsimp only [A_det, S₁]
    rw [Measure.dirac_apply' _ hE, Set.indicator_of_notMem h1_not]
  have hnot_dp : ∀ ε : ℝ, ¬ PureDP A_det HammingAdj ε := by
    intro ε hdp
    have hineq := hdp S₀ S₁ hadj E hE
    rw [h1, h2, mul_zero] at hineq
    simp at hineq
  exact ⟨hnot_dp, fun ε α β hA => hnot_dp ε hA.2.1⟩

/-- **Anti-Gaming Negative Control 3 (Point-Mass Probability Measure Fails `IsFracCover` for Any `δ > 0`)**:
Even a valid probability measure `μ = Measure.dirac ⟨pointConcept 0, ...⟩` fails
`IsFracCover (POINT (Fin 2)) (POINT (Fin 2)) (1/4) δ μ` for every `δ > 0`, because it puts zero
mass on the `(1/4)`-error ball of `pointConcept 1` under `FinDist.dirac 1`. -/
theorem neg_ctrl_dirac_not_fracCover_point2 {δ : ℝ} (hδ : 0 < δ) :
    let μ : Measure ↥(POINT (Fin 2)) := Measure.dirac ⟨pointConcept (0 : Fin 2), 0, rfl⟩
    IsProbabilityMeasure μ ∧ ¬ IsFracCover (POINT (Fin 2)) (POINT (Fin 2)) (1 / 4) δ μ := by
  intro μ
  refine ⟨inferInstance, fun hcov => ?_⟩
  have hball := hcov.2 (pointConcept (1 : Fin 2)) ⟨1, rfl⟩ (FinDist.dirac (1 : Fin 2))
  have hnot : (⟨pointConcept (0 : Fin 2), 0, rfl⟩ : ↥(POINT (Fin 2))) ∉
      errorBall (POINT (Fin 2)) (FinDist.dirac (1 : Fin 2)) (pointConcept 1) (1 / 4) := by
    simp only [errorBall, Set.mem_ofPred_eq, trueErr_dirac, pointConcept]
    norm_num
  have hzero : μ (errorBall (POINT (Fin 2)) (FinDist.dirac (1 : Fin 2)) (pointConcept 1) (1 / 4)) = 0 := by
    dsimp only [μ]
    rw [Measure.dirac_apply' _ (measurableSet_errorBall _ _ _ _), Set.indicator_of_notMem hnot]
  rw [hzero] at hball
  exact not_le_of_gt (ENNReal.ofReal_pos.mpr hδ) hball

end SpecAuditWitnesses

end DPTheory.Paper05

/-! ### Section 6: Axiom Audit & Automated Allowlist Gate -/

#print axioms DPTheory.Paper05.IsPureDPPACLearner.to_fracCover
#print axioms DPTheory.Paper05.walshChar_orthogonality
#print axioms DPTheory.Paper05.walshChar_dual_orthogonality
#print axioms DPTheory.Paper05.parseval_boolCube
#print axioms DPTheory.Paper05.degreeOne_parseval_le
#print axioms DPTheory.Paper05.parseval_dual_vc_bound
#print axioms DPTheory.Paper05.sharp_dual_vc_bound_lt_quarter
#print axioms DPTheory.Paper05.pureDP_dual_vc_bound
#print axioms DPTheory.Paper05.pairwise_column_separation
#print axioms DPTheory.Paper05.dual_vc_packing_bound
#print axioms DPTheory.Paper05.primal_vc_bound
#print axioms DPTheory.Paper05.dual_vc_packing_bound_class
#print axioms DPTheory.Paper05.universal_double_log_floor_domain
#print axioms DPTheory.Paper05.universal_double_log_floor_domain_lt_quarter
#print axioms DPTheory.Paper05.universal_double_log_floor_cover
#print axioms DPTheory.Paper05.universal_double_log_floor_cover_lt_quarter
#print axioms DPTheory.Paper05.IsFracCover.finite
#print axioms DPTheory.Paper05.universal_double_log_floor_cover_set
#print axioms DPTheory.Paper05.universal_double_log_floor_pureDP
#print axioms DPTheory.Paper05.proper_pureDP_implies_finite
#print axioms DPTheory.Paper05.measurableSingletonClass_of_countable
#print axioms DPTheory.Paper05.countable_hypothesis_impossible
#print axioms DPTheory.Paper05.expMechHypPMF_pureDP
#print axioms DPTheory.Paper05.expMechHypPMF_bad_prob_le
#print axioms DPTheory.Paper05.finite_admits_proper_pureDP
#print axioms DPTheory.Paper05.infinite_class_dichotomy
#print axioms DPTheory.Paper05.point_proper_pureDP_lower_bound
#print axioms DPTheory.Paper05.point_improper_pureDP_upper_bound_any
#print axioms DPTheory.Paper05.point_improper_pureDP_upper_bound
#print axioms DPTheory.Paper05.proper_vs_improper_separation
#print axioms DPTheory.Paper05.point_nat_not_properly_learnable
#print axioms DPTheory.Paper05.point_nat_separation
#print axioms DPTheory.Paper05.witness_universal_double_log_floor_pureDP_concrete
#print axioms DPTheory.Paper05.witness_point4_proper_upper_and_lower
#print axioms DPTheory.Paper05.witness_point_nat_separation_and_dichotomy_concrete
#print axioms DPTheory.Paper05.neg_ctrl_zero_measure_not_learner_or_cover
#print axioms DPTheory.Paper05.neg_ctrl_deterministic_point_learner_not_pureDP
#print axioms DPTheory.Paper05.neg_ctrl_dirac_not_fracCover_point2

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe then
      throwError "Audit gate failed: unsafe declaration {c}"
    match ci with
    | .axiomInfo _ =>
      throwError "Audit gate failed: custom axiom {c} declared in Paper05_ProperPureDP"
    | .opaqueInfo _ =>
      throwError "Audit gate failed: opaque declaration {c} declared in Paper05_ProperPureDP"
    | _ => pure ()
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Audit gate failed: {c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "Audit gate failed: no declarations checked"
  logInfo m!"Paper05_ProperPureDP automated axiom gate PASSED: {checked} local declarations checked; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
