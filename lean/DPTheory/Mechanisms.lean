/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Canonical Differential Privacy Mechanisms and Negative Sanity Theorems (`DPTheory.Mechanisms`)

This module constructs and proves privacy, tightness, utility, and Rényi/zCDP guarantees for
canonical DP mechanisms, together with negative sanity theorems ruling out vacuous definitions:

1. **Negative Sanity Theorems** (`deterministic_not_pureDP`, `deterministic_not_approxDP`,
   `deterministic_not_rdp`, `deterministic_not_zcdp`, `bool_id_not_rdp`):
   any deterministic map `Measure.dirac ∘ f` that differs on an adjacent pair fails `PureDP`
   for all `ε : ℝ`, fails `ApproxDP` for all `ε : ℝ` and `δ < 1`, fails `RDP` for all `r, γ : ℝ`
   (including `r ≤ 1`), and fails `ZCDP` for all `ρ : ℝ`.
2. **Binary & `k`-ary Randomized Response** (`rrBoolPMF`, `rrFinPMF`):
   `PureDP` at `ε ≥ 0`, tightness (`¬ PureDP` for every `ε' < ε`), unbiased estimators,
   and closed-form variance formulas.
3. **Finite Exponential & Data-Dependent Weighted Mechanisms** (`expMechPMF`,
   `expMechMonotonePMF`, `weightedPMF`):
   `PureDP` at `ε ≥ 0` (with `ε / (2 Δ)` scaling for general sensitivity-`Δ` scores and sharper
   `ε / Δ` scaling for monotone scores), McSherry–Talwar utility tail bound
   `Pr[u(x, ω) ≤ OPT(x) - t] ≤ |Ω| * exp (-ε t / (2 Δ))`, and `ApproxDP` for data-dependent
   support / weighted `PMF` mechanisms (`approxDP_pmf_of_good_set`, `weightedPMF_approxDP`).
4. **Discrete Laplace / Two-Sided Geometric Mechanism** (`discLapPMF`, `discLapMech` on `ℤ`):
   `PMF ℤ` construction, `PureDP` at `ε > 0` for integer queries of sensitivity `Δ`, symmetry,
   exact tail probability `2 r^{t+1} / (1 + r)` and upper bound `e^{-α t}`, zero mean, and exact
   variance `2 r / (1 - r)²` (`r = e^{-α}`).
5. **Continuous Gaussian Mechanism** (`gaussianMech` via `ProbabilityTheory.gaussianReal`):
   exact Rényi divergence formula `D_r(N(μ₁, v) ‖ N(μ₂, v)) = r (μ₁ - μ₂)² / (2 v)` for `r > 1`,
   `ρ`-zCDP for `v ≥ Δ² / (2 ρ)`, calibrated sufficiency (`gaussianMech_zcdp_exact`), and
   necessity / tightness (`gaussianMech_zcdp_tight`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace DPTheory

/-! ### Negative Sanity Theorems (Non-Vacuity of `PureDP` and `ApproxDP`) -/

section NegativeSanity

variable {α β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Any deterministic mechanism `Measure.dirac ∘ f` that is non-constant on an adjacent pair
`(x, y)` **fails `ApproxDP`** for EVERY `ε : ℝ` and EVERY `δ < 1`. -/
theorem deterministic_not_approxDP {f : α → β} {Adj : α → α → Prop}
    {x y : α} (hxy : Adj x y) (hne : f x ≠ f y) (ε : ℝ) {δ : ℝ} (hδ : δ < 1) :
    ¬ ApproxDP (fun a => Measure.dirac (f a)) Adj ε δ := by
  intro hdp
  have hle := hdp x y hxy {f x} (measurableSet_singleton (f x))
  have hx : Measure.dirac (f x) {f x} = 1 := by simp
  have hy : Measure.dirac (f y) {f x} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton (f x))]
    simp [hne.symm]
  rw [hx, hy, mul_zero, zero_add] at hle
  have hlt : ENNReal.ofReal δ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hδ
  exact not_le_of_gt hlt hle

/-- Any deterministic mechanism `Measure.dirac ∘ f` that is non-constant on an adjacent pair
`(x, y)` **fails `PureDP`** for EVERY `ε : ℝ`. -/
theorem deterministic_not_pureDP {f : α → β} {Adj : α → α → Prop}
    {x y : α} (hxy : Adj x y) (hne : f x ≠ f y) (ε : ℝ) :
    ¬ PureDP (fun a => Measure.dirac (f a)) Adj ε := by
  rw [pureDP_iff_approxDP_zero]
  exact deterministic_not_approxDP hxy hne ε zero_lt_one

/-- Any deterministic mechanism `Measure.dirac ∘ f` that is non-constant on an adjacent pair
`(x, y)` **fails `RDP`** for EVERY order `r : ℝ` (including `r ≤ 1`) and EVERY budget `γ : ℝ`. -/
theorem deterministic_not_rdp {f : α → β} {Adj : α → α → Prop}
    {x y : α} (hxy : Adj x y) (hne : f x ≠ f y) (r γ : ℝ) :
    ¬ RDP (fun a => Measure.dirac (f a)) Adj r γ := by
  rintro ⟨hr, hbound⟩
  have hle := hbound x y hxy
  have hnot_ac : ¬ (Measure.dirac (f x) ≪ Measure.dirac (f y)) := by
    intro hac
    have h0 : Measure.dirac (f y) {f x} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton (f x))]
      simp [hne.symm]
    have h1 := hac h0
    simp at h1
  rw [renyiDiv_of_not_ac hr hnot_ac] at hle
  exact absurd (top_le_iff.mp hle) ENNReal.ofReal_ne_top

/-- Any deterministic mechanism `Measure.dirac ∘ f` that is non-constant on an adjacent pair
`(x, y)` **fails `ZCDP`** for EVERY `ρ : ℝ` (in particular all `ρ ≥ 0`). -/
theorem deterministic_not_zcdp {f : α → β} {Adj : α → α → Prop}
    {x y : α} (hxy : Adj x y) (hne : f x ≠ f y) (ρ : ℝ) :
    ¬ ZCDP (fun a => Measure.dirac (f a)) Adj ρ := by
  intro h
  exact deterministic_not_rdp hxy hne 2 (2 * ρ) (zcdp_iff_forall_rdp.mp h 2 (by norm_num))

/-- Explicit Boolean non-vacuity regression: publishing a raw Boolean fails `RDP` for ALL `r, γ`
(ruling out vacuous certification at `r = 1, γ = 0`). -/
theorem bool_id_not_rdp (r γ : ℝ) :
    ¬ RDP (fun x : Bool => Measure.dirac x) (fun _ _ => True) r γ :=
  deterministic_not_rdp (f := id) (x := true) (y := false) trivial (by decide) r γ

end NegativeSanity

/-! ### Binary and `k`-ary Randomized Response -/

section RandomizedResponse

/-- Binary Randomized Response `PMF Bool`: outputs `x` with probability `e^ε / (e^ε + 1)`
and `!x` with probability `1 / (e^ε + 1)`. -/
noncomputable def rrBoolPMF (ε : ℝ) (x : Bool) : PMF Bool :=
  PMF.ofFintype
    (fun b => ENNReal.ofReal ((if b = x then Real.exp ε else 1) / (Real.exp ε + 1)))
    (by
      have hpos : 0 < Real.exp ε + 1 := by positivity
      have hnn : ∀ b : Bool, 0 ≤ (if b = x then Real.exp ε else 1) / (Real.exp ε + 1) := by
        intro b; split_ifs <;> positivity
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)]
      cases x
      · simp; field_simp; ring
      · simp; field_simp)

lemma rrBoolPMF_apply (ε : ℝ) (x b : Bool) :
    rrBoolPMF ε x b = ENNReal.ofReal ((if b = x then Real.exp ε else 1) / (Real.exp ε + 1)) := by
  simp [rrBoolPMF]

/-- Binary Randomized Response satisfies `ε`-PureDP (for any `ε ≥ 0` and any adjacency,
including full local DP `fun _ _ => True`). -/
theorem rrBoolPMF_pureDP {Adj : Bool → Bool → Prop} {ε : ℝ} (hε : 0 ≤ ε) :
    PureDP (fun x => (rrBoolPMF ε x).toMeasure) Adj ε := by
  rw [pureDP_pmf_iff]
  intro x y _ b
  rw [rrBoolPMF_apply, rrBoolPMF_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos : 0 < Real.exp ε + 1 := by positivity
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]
  split_ifs <;> nlinarith [Real.exp_pos ε]

/-- **Tightness of Binary Randomized Response**: for any `ε' < ε`, `rrBoolPMF ε` FAILS
`PureDP` at `ε'` (for any adjacency containing `true` and `false`). -/
theorem rrBoolPMF_tight {Adj : Bool → Bool → Prop} (htf : Adj true false)
    {ε ε' : ℝ} (hlt : ε' < ε) :
    ¬ PureDP (fun x => (rrBoolPMF ε x).toMeasure) Adj ε' := by
  rw [pureDP_pmf_iff]
  intro hdp
  have h := hdp true false htf true
  rw [rrBoolPMF_apply, rrBoolPMF_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg ε')] at h
  simp only [↓reduceIte, Bool.true_eq_false] at h
  have hpos : 0 < Real.exp ε + 1 := by positivity
  have hrhs_nn : 0 ≤ Real.exp ε' * (1 / (Real.exp ε + 1)) := by positivity
  have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp h
  rw [mul_one_div, div_le_div_iff_of_pos_right hpos] at hreal
  exact not_lt.mpr hreal (Real.exp_lt_exp.mpr hlt)

/-- Signed `{+1, -1}` encoding of a boolean. -/
def signBool (b : Bool) : ℝ := if b then 1 else -1

/-- Unbiased debiased estimator for binary Randomized Response (`ε > 0`). -/
noncomputable def rrBoolEstimator (ε : ℝ) (y : Bool) : ℝ :=
  (Real.exp ε + 1) / (Real.exp ε - 1) * signBool y

/-- Exact expectation: `rrBoolEstimator ε` is an unbiased estimator of `signBool x`. -/
theorem rrBoolEstimator_expectation {ε : ℝ} (hε : 0 < ε) (x : Bool) :
    ∫ y, rrBoolEstimator ε y ∂(rrBoolPMF ε x).toMeasure = signBool x := by
  rw [PMF.integral_eq_sum]
  have hpos : 0 < Real.exp ε + 1 := by positivity
  have hsub : Real.exp ε - 1 ≠ 0 := by
    have : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
    linarith
  have htoReal : ∀ b : Bool,
      (rrBoolPMF ε x b).toReal = (if b = x then Real.exp ε else 1) / (Real.exp ε + 1) := by
    intro b
    rw [rrBoolPMF_apply, ENNReal.toReal_ofReal]
    split_ifs <;> positivity
  simp_rw [smul_eq_mul, htoReal, rrBoolEstimator, signBool]
  cases x <;> simp <;> field_simp <;> ring

/-- Exact variance of the unbiased binary RR estimator: `4 e^ε / (e^ε - 1)^2`. -/
theorem rrBoolEstimator_variance {ε : ℝ} (hε : 0 < ε) (x : Bool) :
    ∫ y, (rrBoolEstimator ε y - signBool x) ^ 2 ∂(rrBoolPMF ε x).toMeasure =
      4 * Real.exp ε / (Real.exp ε - 1) ^ 2 := by
  rw [PMF.integral_eq_sum]
  have hpos : 0 < Real.exp ε + 1 := by positivity
  have hsub : Real.exp ε - 1 ≠ 0 := by
    have : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
    linarith
  have htoReal : ∀ b : Bool,
      (rrBoolPMF ε x b).toReal = (if b = x then Real.exp ε else 1) / (Real.exp ε + 1) := by
    intro b
    rw [rrBoolPMF_apply, ENNReal.toReal_ofReal]
    split_ifs <;> positivity
  simp_rw [smul_eq_mul, htoReal, rrBoolEstimator, signBool]
  cases x <;> simp <;> field_simp <;> ring

/-- `k`-ary Randomized Response (`PMF (Fin k)` for `k ≥ 1`): outputs `x` with probability
`e^ε / (e^ε + k - 1)` and each `y ≠ x` with probability `1 / (e^ε + k - 1)`. -/
noncomputable def rrFinPMF {k : ℕ} [NeZero k] (ε : ℝ) (x : Fin k) : PMF (Fin k) :=
  PMF.ofFintype
    (fun y => ENNReal.ofReal ((if y = x then Real.exp ε else 1) / (Real.exp ε + (k : ℝ) - 1)))
    (by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
      have hdenom : 0 < Real.exp ε + (k : ℝ) - 1 := by
        linarith [Real.exp_pos ε]
      have hnn : ∀ y : Fin k,
          0 ≤ (if y = x then Real.exp ε else 1) / (Real.exp ε + (k : ℝ) - 1) := by
        intro y; split_ifs <;> positivity
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hnn y)]
      have hsum :
          ∑ y : Fin k, (if y = x then Real.exp ε else 1) = Real.exp ε + (k : ℝ) - 1 := by
        have hsplit : ∑ y : Fin k, (if y = x then Real.exp ε else (1 : ℝ)) =
            (if x = x then Real.exp ε else 1) +
              ∑ y ∈ Finset.univ.erase x, (if y = x then Real.exp ε else 1) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ x)).symm
        rw [hsplit]
        simp only [↓reduceIte]
        have hrest :
            ∑ y ∈ Finset.univ.erase x, (if y = x then Real.exp ε else (1 : ℝ)) =
              ∑ _y ∈ Finset.univ.erase x, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          simp [(Finset.mem_erase.mp hy).1]
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))]
        push_cast
        ring
      rw [← Finset.sum_div, hsum, div_self hdenom.ne', ENNReal.ofReal_one])

lemma rrFinPMF_apply {k : ℕ} [NeZero k] (ε : ℝ) (x y : Fin k) :
    rrFinPMF ε x y =
      ENNReal.ofReal ((if y = x then Real.exp ε else 1) / (Real.exp ε + (k : ℝ) - 1)) := by
  simp [rrFinPMF]

/-- `k`-ary Randomized Response satisfies exact `ε`-PureDP for `ε ≥ 0` under any adjacency. -/
theorem rrFinPMF_pureDP {k : ℕ} [NeZero k] {Adj : Fin k → Fin k → Prop} {ε : ℝ} (hε : 0 ≤ ε) :
    PureDP (fun x => (rrFinPMF ε x).toMeasure) Adj ε := by
  rw [pureDP_pmf_iff]
  intro x y _ z
  rw [rrFinPMF_apply, rrFinPMF_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hdenom : 0 < Real.exp ε + (k : ℝ) - 1 := by linarith [Real.exp_pos ε]
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hdenom]
  split_ifs <;> nlinarith [Real.exp_pos ε]

/-- **Tightness of `k`-ary Randomized Response**: for any distinct adjacent `x ≠ y` and `ε' < ε`,
`rrFinPMF ε` fails `PureDP` at `ε'`. -/
theorem rrFinPMF_tight {k : ℕ} [NeZero k] {Adj : Fin k → Fin k → Prop}
    {x y : Fin k} (hxy : Adj x y) (hne : x ≠ y) {ε ε' : ℝ} (hlt : ε' < ε) :
    ¬ PureDP (fun a => (rrFinPMF ε a).toMeasure) Adj ε' := by
  rw [pureDP_pmf_iff]
  intro hdp
  have h := hdp x y hxy x
  rw [rrFinPMF_apply, rrFinPMF_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg ε')] at h
  simp only [↓reduceIte, hne] at h
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hdenom : 0 < Real.exp ε + (k : ℝ) - 1 := by linarith [Real.exp_pos ε]
  have hrhs_nn : 0 ≤ Real.exp ε' * (1 / (Real.exp ε + (k : ℝ) - 1)) := by positivity
  have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp h
  rw [mul_one_div, div_le_div_iff_of_pos_right hdenom] at hreal
  exact not_lt.mpr hreal (Real.exp_lt_exp.mpr hlt)

/-- Unbiased frequency/indicator estimator for `k`-ary Randomized Response (`ε > 0`). -/
noncomputable def rrFinEstimator (k : ℕ) (ε : ℝ) (z y : Fin k) : ℝ :=
  ((Real.exp ε + (k : ℝ) - 1) * (if y = z then 1 else 0) - 1) / (Real.exp ε - 1)

/-- Exact expectation: `rrFinEstimator k ε z` is an unbiased estimator of `1_{x = z}`. -/
theorem rrFinEstimator_expectation {k : ℕ} [NeZero k] {ε : ℝ} (hε : 0 < ε) (x z : Fin k) :
    ∫ y, rrFinEstimator k ε z y ∂(rrFinPMF ε x).toMeasure = if x = z then 1 else 0 := by
  rw [PMF.integral_eq_sum]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hdenom : 0 < Real.exp ε + (k : ℝ) - 1 := by linarith [Real.exp_pos ε]
  have hsub : Real.exp ε - 1 ≠ 0 := by
    have : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
    linarith
  have htoReal : ∀ y : Fin k,
      (rrFinPMF ε x y).toReal =
        (if y = x then Real.exp ε else 1) / (Real.exp ε + (k : ℝ) - 1) := by
    intro y
    rw [rrFinPMF_apply, ENNReal.toReal_ofReal]
    split_ifs <;> positivity
  have hsum_prob : ∑ y : Fin k, (rrFinPMF ε x y).toReal = 1 := by
    have h1 := (rrFinPMF ε x).tsum_coe
    rw [tsum_fintype] at h1
    have htr := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at htr
    exact htr
  simp_rw [smul_eq_mul, rrFinEstimator]
  have hdecomp :
      ∑ y : Fin k,
          (rrFinPMF ε x y).toReal *
            (((Real.exp ε + (k : ℝ) - 1) * (if y = z then 1 else 0) - 1) / (Real.exp ε - 1)) =
        ((Real.exp ε + (k : ℝ) - 1) * (rrFinPMF ε x z).toReal -
          ∑ y : Fin k, (rrFinPMF ε x y).toReal) / (Real.exp ε - 1) := by
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div]
    congr 1
    calc
      ∑ y : Fin k,
          (rrFinPMF ε x y).toReal *
            ((Real.exp ε + (k : ℝ) - 1) * (if y = z then 1 else 0) - 1)
        = ∑ y : Fin k,
            ((rrFinPMF ε x y).toReal * ((Real.exp ε + (k : ℝ) - 1) * (if y = z then 1 else 0)) -
              (rrFinPMF ε x y).toReal) := by
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = (∑ y : Fin k,
            (rrFinPMF ε x y).toReal * ((Real.exp ε + (k : ℝ) - 1) * (if y = z then 1 else 0))) -
          ∑ y : Fin k, (rrFinPMF ε x y).toReal := Finset.sum_sub_distrib _ _
      _ = (Real.exp ε + (k : ℝ) - 1) * (rrFinPMF ε x z).toReal -
          ∑ y : Fin k, (rrFinPMF ε x y).toReal := by
            congr 1
            rw [Finset.sum_eq_single z]
            · simp [mul_comm]
            · intro y _ hyz; simp [hyz]
            · intro h; exact absurd (Finset.mem_univ z) h
  rw [hdecomp, hsum_prob, htoReal z]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte]
    field_simp
  · have hzx : z ≠ x := Ne.symm hxz
    simp only [hxz, hzx, ↓reduceIte]
    field_simp
    ring

/-- Exact variance of the `k`-ary Randomized Response indicator estimator:
`((k - 1) * e^ε) / (e^ε - 1)^2` when `x = z`, and `(e^ε + k - 2) / (e^ε - 1)^2` when `x ≠ z`. -/
theorem rrFinEstimator_variance {k : ℕ} [NeZero k] {ε : ℝ} (hε : 0 < ε) (x z : Fin k) :
    ∫ y, (rrFinEstimator k ε z y - (if x = z then 1 else 0)) ^ 2 ∂(rrFinPMF ε x).toMeasure =
      (if x = z then ((k : ℝ) - 1) * Real.exp ε else Real.exp ε + (k : ℝ) - 2) /
        (Real.exp ε - 1) ^ 2 := by
  rw [PMF.integral_eq_sum]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hdenom : 0 < Real.exp ε + (k : ℝ) - 1 := by linarith [Real.exp_pos ε]
  have hsub : Real.exp ε - 1 ≠ 0 := by
    have : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
    linarith
  have htoReal : ∀ y : Fin k,
      (rrFinPMF ε x y).toReal =
        (if y = x then Real.exp ε else 1) / (Real.exp ε + (k : ℝ) - 1) := by
    intro y
    rw [rrFinPMF_apply, ENNReal.toReal_ofReal]
    split_ifs <;> positivity
  have hsum_prob : ∑ y : Fin k, (rrFinPMF ε x y).toReal = 1 := by
    have h1 := (rrFinPMF ε x).tsum_coe
    rw [tsum_fintype] at h1
    have htr := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at htr
    exact htr
  let p : ℝ := (rrFinPMF ε x z).toReal
  let c₁ : ℝ := rrFinEstimator k ε z z - (if x = z then 1 else 0)
  let c₀ : ℝ := (-1 : ℝ) / (Real.exp ε - 1) - (if x = z then 1 else 0)
  have hsplit :
      ∑ y : Fin k, (rrFinPMF ε x y).toReal • (rrFinEstimator k ε z y - (if x = z then 1 else 0)) ^ 2 =
        p * c₁ ^ 2 + (1 - p) * c₀ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    simp only [smul_eq_mul]
    congr 1
    have hrest :
        ∑ y ∈ Finset.univ.erase z,
            (rrFinPMF ε x y).toReal * (rrFinEstimator k ε z y - (if x = z then 1 else 0)) ^ 2 =
          (∑ y ∈ Finset.univ.erase z, (rrFinPMF ε x y).toReal) * c₀ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyz : y ≠ z := (Finset.mem_erase.mp hy).1
      simp [rrFinEstimator, hyz, c₀]
    rw [hrest]
    have h1mp : ∑ y ∈ Finset.univ.erase z, (rrFinPMF ε x y).toReal = 1 - p := by
      have := Finset.add_sum_erase Finset.univ (fun y => (rrFinPMF ε x y).toReal) (Finset.mem_univ z)
      linarith [hsum_prob]
    rw [h1mp]
  rw [hsplit]
  dsimp only [p, c₁, c₀, rrFinEstimator]
  rw [htoReal z]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte]
    field_simp
    ring
  · have hzx : z ≠ x := Ne.symm hxz
    simp only [hxz, hzx, ↓reduceIte]
    field_simp
    ring

end RandomizedResponse

/-! ### Finite Exponential Mechanism -/

section ExponentialMechanism

variable {α Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Normalization constant for a positive exponential weight function `ω ↦ exp (c * u x ω)`. -/
noncomputable def expPartition (c : ℝ) (u : α → Ω → ℝ) (x : α) : ℝ :=
  ∑ ω : Ω, Real.exp (c * u x ω)

lemma expPartition_pos (c : ℝ) (u : α → Ω → ℝ) (x : α) : 0 < expPartition c u x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- General Boltzmann / Exponential-weight `PMF Ω` with inverse temperature `c : ℝ`. -/
noncomputable def boltzmannPMF (c : ℝ) (u : α → Ω → ℝ) (x : α) : PMF Ω :=
  PMF.ofFintype
    (fun ω => ENNReal.ofReal (Real.exp (c * u x ω) / expPartition c u x))
    (by
      have hpos := expPartition_pos c u x
      have hnn : ∀ ω : Ω, 0 ≤ Real.exp (c * u x ω) / expPartition c u x :=
        fun _ => div_nonneg (Real.exp_nonneg _) hpos.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hnn ω), ← Finset.sum_div]
      change ENNReal.ofReal (expPartition c u x / expPartition c u x) = 1
      rw [div_self hpos.ne', ENNReal.ofReal_one])

lemma boltzmannPMF_apply (c : ℝ) (u : α → Ω → ℝ) (x : α) (ω : Ω) :
    boltzmannPMF c u x ω = ENNReal.ofReal (Real.exp (c * u x ω) / expPartition c u x) := by
  simp [boltzmannPMF]

/-- Standard **Exponential Mechanism** (`PMF Ω`) with score `u`, sensitivity `Δ`,
privacy parameter `ε`, and standard `ε / (2 * Δ)` scaling. -/
noncomputable def expMechPMF (u : α → Ω → ℝ) (Δ ε : ℝ) (x : α) : PMF Ω :=
  boltzmannPMF (ε / (2 * Δ)) u x

/-- Sharper **Monotone-Score Exponential Mechanism** (`PMF Ω`) with `ε / Δ` scaling. -/
noncomputable def expMechMonotonePMF (u : α → Ω → ℝ) (Δ ε : ℝ) (x : α) : PMF Ω :=
  boltzmannPMF (ε / Δ) u x

/-- Exact `ε`-PureDP of the standard Exponential Mechanism (`expMechPMF`) for any score function
`u` of sensitivity at most `Δ > 0` and any `ε ≥ 0`. -/
theorem expMechPMF_pureDP [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {Adj : α → α → Prop} {u : α → Ω → ℝ} {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hsens : ∀ x y, Adj x y → ∀ ω, |u x ω - u y ω| ≤ Δ) :
    PureDP (fun x => (expMechPMF u Δ ε x).toMeasure) Adj ε := by
  rw [pureDP_pmf_iff]
  intro x y hxy ω
  unfold expMechPMF
  rw [boltzmannPMF_apply, boltzmannPMF_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc_nn : 0 ≤ ε / (2 * Δ) := by positivity
  have hZx : 0 < expPartition (ε / (2 * Δ)) u x := expPartition_pos _ _ _
  have hZy : 0 < expPartition (ε / (2 * Δ)) u y := expPartition_pos _ _ _
  -- Numerator bound: exp(c * u x ω) ≤ exp(ε / 2) * exp(c * u y ω)
  have hnum : Real.exp (ε / (2 * Δ) * u x ω) ≤
      Real.exp (ε / 2) * Real.exp (ε / (2 * Δ) * u y ω) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiff : u x ω - u y ω ≤ Δ := (le_abs_self _).trans (hsens x y hxy ω)
    have h1 : ε / (2 * Δ) * (u x ω - u y ω) ≤ ε / (2 * Δ) * Δ :=
      mul_le_mul_of_nonneg_left hdiff hc_nn
    have h2 : ε / (2 * Δ) * Δ = ε / 2 := by field_simp
    linarith
  -- Denominator bound: expPartition c u y ≤ exp(ε / 2) * expPartition c u x
  have hden : expPartition (ε / (2 * Δ)) u y ≤
      Real.exp (ε / 2) * expPartition (ε / (2 * Δ)) u x := by
    unfold expPartition
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω' _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiff : u y ω' - u x ω' ≤ Δ := by
      have := hsens x y hxy ω'
      rw [abs_sub_comm] at this
      exact (le_abs_self _).trans this
    have h1 : ε / (2 * Δ) * (u y ω' - u x ω') ≤ ε / (2 * Δ) * Δ :=
      mul_le_mul_of_nonneg_left hdiff hc_nn
    have h2 : ε / (2 * Δ) * Δ = ε / 2 := by field_simp
    linarith
  rw [mul_div_assoc', div_le_div_iff₀ hZx hZy]
  calc
    Real.exp (ε / (2 * Δ) * u x ω) * expPartition (ε / (2 * Δ)) u y
      ≤ (Real.exp (ε / 2) * Real.exp (ε / (2 * Δ) * u y ω)) *
          (Real.exp (ε / 2) * expPartition (ε / (2 * Δ)) u x) :=
        mul_le_mul hnum hden hZy.le (by positivity)
    _ = (Real.exp (ε / 2) * Real.exp (ε / 2)) * Real.exp (ε / (2 * Δ) * u y ω) *
          expPartition (ε / (2 * Δ)) u x := by ring
    _ = Real.exp ε * Real.exp (ε / (2 * Δ) * u y ω) * expPartition (ε / (2 * Δ)) u x := by
        rw [← Real.exp_add, add_halves]

/-- Exact `ε`-PureDP of the sharper **Monotone-Score Exponential Mechanism** (`expMechMonotonePMF`,
with `ε / Δ` scaling) when adjacent datasets shift all scores monotonically in the same direction
by at most `Δ > 0`. -/
theorem expMechMonotonePMF_pureDP [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {Adj : α → α → Prop} {u : α → Ω → ℝ} {Δ ε : ℝ}
    (hΔ : 0 < Δ) (hε : 0 ≤ ε)
    (hmono : ∀ x y, Adj x y →
      (∀ ω, u y ω ≤ u x ω ∧ u x ω ≤ u y ω + Δ) ∨
      (∀ ω, u x ω ≤ u y ω ∧ u y ω ≤ u x ω + Δ)) :
    PureDP (fun x => (expMechMonotonePMF u Δ ε x).toMeasure) Adj ε := by
  rw [pureDP_pmf_iff]
  intro x y hxy ω
  unfold expMechMonotonePMF
  rw [boltzmannPMF_apply, boltzmannPMF_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc_nn : 0 ≤ ε / Δ := by positivity
  have hZx : 0 < expPartition (ε / Δ) u x := expPartition_pos _ _ _
  have hZy : 0 < expPartition (ε / Δ) u y := expPartition_pos _ _ _
  rw [mul_div_assoc', div_le_div_iff₀ hZx hZy]
  rcases hmono x y hxy with hup | hdn
  · -- Scores increased from y to x by at most Δ: numerator grows ≤ e^ε, denominator grows ≥ 1
    have hnum : Real.exp (ε / Δ * u x ω) ≤ Real.exp ε * Real.exp (ε / Δ * u y ω) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : ε / Δ * (u x ω - u y ω) ≤ ε / Δ * Δ :=
        mul_le_mul_of_nonneg_left (by linarith [(hup ω).2]) hc_nn
      have h2 : ε / Δ * Δ = ε := by field_simp
      linarith
    have hden : expPartition (ε / Δ) u y ≤ expPartition (ε / Δ) u x := by
      refine Finset.sum_le_sum fun ω' _ => Real.exp_le_exp.mpr ?_
      exact mul_le_mul_of_nonneg_left (hup ω').1 hc_nn
    exact mul_le_mul hnum hden hZy.le (by positivity)
  · -- Scores decreased from y to x by at most Δ: numerator ≤ 1×, denominator shrinks by ≤ e^ε
    have hnum : Real.exp (ε / Δ * u x ω) ≤ Real.exp (ε / Δ * u y ω) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hdn ω).1 hc_nn)
    have hden : expPartition (ε / Δ) u y ≤ Real.exp ε * expPartition (ε / Δ) u x := by
      unfold expPartition
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω' _ => ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : ε / Δ * (u y ω' - u x ω') ≤ ε / Δ * Δ :=
        mul_le_mul_of_nonneg_left (by linarith [(hdn ω').2]) hc_nn
      have h2 : ε / Δ * Δ = ε := by field_simp
      linarith
    calc
      Real.exp (ε / Δ * u x ω) * expPartition (ε / Δ) u y
        ≤ Real.exp (ε / Δ * u y ω) * (Real.exp ε * expPartition (ε / Δ) u x) :=
          mul_le_mul hnum hden hZy.le (Real.exp_nonneg _)
      _ = Real.exp ε * Real.exp (ε / Δ * u y ω) * expPartition (ε / Δ) u x := by ring

/-- Optimal achievable score on dataset `x` over the finite nonempty output space `Ω`. -/
noncomputable def optScore (u : α → Ω → ℝ) (x : α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (u x)

/-- **Exact Utility Tail Bound for the Exponential Mechanism** (McSherry–Talwar 2007):
for any `t : ℝ`, `Δ > 0`, and `ε ≥ 0`,
`Pr_{ω ~ expMechPMF u Δ ε x}[u(x, ω) ≤ OPT(x) - t] ≤ |Ω| * exp (-ε * t / (2 * Δ))`. -/
theorem expMechPMF_utility_tail [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (u : α → Ω → ℝ) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 ≤ ε) (x : α) (t : ℝ) :
    (expMechPMF u Δ ε x).toMeasure {ω | u x ω ≤ optScore u x - t} ≤
      ENNReal.ofReal ((Fintype.card Ω : ℝ) * Real.exp (-(ε * t / (2 * Δ)))) := by
  classical
  obtain ⟨ω_opt, -, hopt⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (u x)
  have hopt_eq : u x ω_opt = optScore u x := hopt.symm
  have hc_nn : 0 ≤ ε / (2 * Δ) := by positivity
  have hZx_pos : 0 < expPartition (ε / (2 * Δ)) u x := expPartition_pos _ _ _
  have hZx_ge : Real.exp (ε / (2 * Δ) * optScore u x) ≤ expPartition (ε / (2 * Δ)) u x := by
    rw [← hopt_eq]
    unfold expPartition
    exact Finset.single_le_sum (f := fun ω => Real.exp (ε / (2 * Δ) * u x ω))
      (fun ω _ => Real.exp_nonneg _) (Finset.mem_univ ω_opt)
  have hpoint : ∀ ω ∈ ({ω | u x ω ≤ optScore u x - t} : Set Ω),
      expMechPMF u Δ ε x ω ≤ ENNReal.ofReal (Real.exp (-(ε * t / (2 * Δ)))) := by
    intro ω hω
    unfold expMechPMF
    rw [boltzmannPMF_apply]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hZx_pos]
    calc
      Real.exp (ε / (2 * Δ) * u x ω)
        ≤ Real.exp (ε / (2 * Δ) * (optScore u x - t)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hc_nn)
      _ = Real.exp (-(ε * t / (2 * Δ))) * Real.exp (ε / (2 * Δ) * optScore u x) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-(ε * t / (2 * Δ))) * expPartition (ε / (2 * Δ)) u x :=
          mul_le_mul_of_nonneg_left hZx_ge (Real.exp_nonneg _)
  rw [PMF.toMeasure_apply_fintype]
  calc
    ∑ ω : Ω, ({ω | u x ω ≤ optScore u x - t} : Set Ω).indicator (⇑(expMechPMF u Δ ε x)) ω
      ≤ ∑ _ω : Ω, ENNReal.ofReal (Real.exp (-(ε * t / (2 * Δ)))) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases hω : ω ∈ ({ω | u x ω ≤ optScore u x - t} : Set Ω)
        · rw [Set.indicator_of_mem hω]
          exact hpoint ω hω
        · rw [Set.indicator_of_notMem hω]
          exact bot_le
    _ = (Fintype.card Ω : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(ε * t / (2 * Δ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((Fintype.card Ω : ℝ) * Real.exp (-(ε * t / (2 * Δ)))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- General `ApproxDP` criterion for discrete `PMF` mechanisms with data-dependent support:
if for every adjacent `(x, y)` there is a measurable "good" event `S` on which the likelihood
ratio is bounded by `e^ε` and `M x` puts at most `δ` mass outside `S`, then `M` is
`(ε, δ)`-ApproxDP. -/
theorem approxDP_pmf_of_good_set {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {M : α → PMF β} {Adj : α → α → Prop} {ε δ : ℝ}
    (hgood : ∀ x y, Adj x y → ∃ S : Set β, MeasurableSet S ∧
      (∀ b ∈ S, M x b ≤ ENNReal.ofReal (Real.exp ε) * M y b) ∧
      (M x).toMeasure Sᶜ ≤ ENNReal.ofReal δ) :
    ApproxDP (fun x => (M x).toMeasure) Adj ε δ := by
  intro x y hxy E hE
  obtain ⟨S, hSm, hratio, hbad⟩ := hgood x y hxy
  have hsplit : (M x).toMeasure E = (M x).toMeasure (E ∩ S) + (M x).toMeasure (E \ S) := by
    have hunion : E = (E ∩ S) ∪ (E \ S) := (Set.inter_union_sdiff E S).symm
    have hdisj : Disjoint (E ∩ S) (E \ S) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    conv_lhs => rw [hunion]
    exact measure_union hdisj (hE.diff hSm)
  have hgood_part : (M x).toMeasure (E ∩ S) ≤ ENNReal.ofReal (Real.exp ε) * (M y).toMeasure E := by
    rw [PMF.toMeasure_apply _ (hE.inter hSm), PMF.toMeasure_apply _ hE, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun b => ?_
    by_cases hb : b ∈ E ∩ S
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb.1]
      exact hratio b hb.2
    · rw [Set.indicator_of_notMem hb]
      exact bot_le
  have hbad_part : (M x).toMeasure (E \ S) ≤ ENNReal.ofReal δ :=
    (measure_mono (show E \ S ⊆ Sᶜ from fun _ hb => hb.2)).trans hbad
  rw [hsplit]
  exact add_le_add hgood_part hbad_part

end ExponentialMechanism

section WeightedMechanism

variable {α Ω : Type*} [Fintype Ω]

/-- Finite nonnegative-weight `PMF Ω`, allowing zero weight outside a data-dependent candidate
support (generalizing `boltzmannPMF` for data-dependent exponential mechanisms). -/
noncomputable def weightedPMF (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hZ : 0 < ∑ ω, w ω) : PMF Ω :=
  PMF.ofFintype
    (fun ω => ENNReal.ofReal (w ω / ∑ ω', w ω'))
    (by
      have hnn : ∀ ω : Ω, 0 ≤ w ω / ∑ ω', w ω' := fun ω => div_nonneg (hw ω) hZ.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hnn ω), ← Finset.sum_div,
          div_self hZ.ne', ENNReal.ofReal_one])

lemma weightedPMF_apply (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hZ : 0 < ∑ ω, w ω) (ω : Ω) :
    weightedPMF w hw hZ ω = ENNReal.ofReal (w ω / ∑ ω', w ω') := by
  simp [weightedPMF]

/-- `(ε, δ)`-ApproxDP criterion for a family of finite nonnegative-weight `PMF`s with
data-dependent supports (e.g., structural exponential mechanisms over candidate sets `K(S)`). -/
theorem weightedPMF_approxDP [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {Adj : α → α → Prop} (w : α → Ω → ℝ)
    (hw : ∀ x ω, 0 ≤ w x ω) (hZ : ∀ x, 0 < ∑ ω, w x ω) {ε δ : ℝ}
    (hcrit : ∀ x y, Adj x y → ∃ S : Finset Ω,
      (∀ ω ∈ S, w x ω / (∑ ω', w x ω') ≤ Real.exp ε * (w y ω / (∑ ω', w y ω'))) ∧
      (∑ ω ∈ Sᶜ, w x ω) / (∑ ω', w x ω') ≤ δ) :
    ApproxDP (fun x => (weightedPMF (w x) (hw x) (hZ x)).toMeasure) Adj ε δ := by
  refine approxDP_pmf_of_good_set fun x y hxy => ?_
  obtain ⟨S, hratio, htail⟩ := hcrit x y hxy
  refine ⟨(S : Set Ω), S.measurableSet, ?_, ?_⟩
  · intro ω hω
    rw [weightedPMF_apply, weightedPMF_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
    exact ENNReal.ofReal_le_ofReal (hratio ω hω)
  · rw [PMF.toMeasure_apply_fintype]
    have hsum_eq :
        ∑ ω : Ω, (S : Set Ω)ᶜ.indicator (⇑(weightedPMF (w x) (hw x) (hZ x))) ω =
          ENNReal.ofReal ((∑ ω ∈ Sᶜ, w x ω) / (∑ ω', w x ω')) := by
      have hterm : ∀ ω : Ω,
          (S : Set Ω)ᶜ.indicator (⇑(weightedPMF (w x) (hw x) (hZ x))) ω =
            if ω ∈ Sᶜ then ENNReal.ofReal (w x ω / ∑ ω', w x ω') else 0 := by
        intro ω
        by_cases hω : ω ∈ S
        · simp [Set.indicator_of_notMem, hω]
        · simp [Set.indicator_of_mem, hω, weightedPMF_apply]
      simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => div_nonneg (hw x ω) (hZ x).le),
          ← Finset.sum_div]
    rw [hsum_eq]
    exact ENNReal.ofReal_le_ofReal htail

end WeightedMechanism

/-! ### Discrete Laplace (Two-Sided Geometric) Mechanism on `ℤ` -/

section DiscreteLaplace

private def intEquivNatSumNat : ℤ ≃ ℕ ⊕ ℕ where
  toFun
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  invFun
    | Sum.inl n => Int.ofNat n
    | Sum.inr n => Int.negSucc n
  left_inv
    | Int.ofNat _ => rfl
    | Int.negSucc _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

/-- Real-valued probability weight of the two-sided geometric / discrete Laplace distribution
at `k : ℤ` with rate `α > 0`: `((1 - e^{-α}) / (1 + e^{-α})) * e^{-α |k|}`. -/
noncomputable def discLapWeight (α : ℝ) (k : ℤ) : ℝ :=
  (1 - Real.exp (-α)) / (1 + Real.exp (-α)) * Real.exp (-α * (|k| : ℝ))

lemma discLapWeight_nonneg {α : ℝ} (hα : 0 < α) (k : ℤ) : 0 ≤ discLapWeight α k := by
  unfold discLapWeight
  have hr : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have h1 : 0 ≤ 1 - Real.exp (-α) := by linarith
  have h2 : 0 < 1 + Real.exp (-α) := by positivity
  exact mul_nonneg (div_nonneg h1 h2.le) (Real.exp_nonneg _)

/-- Exact normalization proof: `∑' k : ℤ, ENNReal.ofReal (discLapWeight α k) = 1`. -/
lemma hasSum_discLapWeight {α : ℝ} (hα : 0 < α) :
    HasSum (fun k : ℤ => ENNReal.ofReal (discLapWeight α k)) 1 := by
  refine CompleteLattice.summable.hasSum_iff.mpr ?_
  let r : ℝ := Real.exp (-α)
  have hr0 : 0 < r := Real.exp_pos (-α)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have h1mr_pos : 0 < 1 - r := by linarith
  have h1pr_pos : 0 < 1 + r := by linarith
  have hcoeff_nn : 0 ≤ (1 - r) / (1 + r) := by positivity
  have hpow : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-α * (n : ℝ))) = (ENNReal.ofReal r) ^ n := by
    intro n
    rw [← ENNReal.ofReal_pow hr0.le, ← Real.exp_natCast_mul]
    congr 2
    ring
  have htsum_int :
      ∑' k : ℤ, ENNReal.ofReal (Real.exp (-α * (|k| : ℝ))) =
        (∑' n : ℕ, (ENNReal.ofReal r) ^ n) + ∑' n : ℕ, (ENNReal.ofReal r) ^ (n + 1) := by
    rw [← intEquivNatSumNat.symm.tsum_eq]
    rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
    congr 1
    · refine tsum_congr fun n => ?_
      change ENNReal.ofReal (Real.exp (-α * (|(Int.ofNat n)| : ℝ))) = _
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact hpow n
    · refine tsum_congr fun n => ?_
      change ENNReal.ofReal (Real.exp (-α * (|(Int.negSucc n)| : ℝ))) = _
      have habs : (|(Int.negSucc n : ℤ)| : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
      rw [habs]
      exact hpow (n + 1)
  have hfactor : ∀ k : ℤ,
      ENNReal.ofReal (discLapWeight α k) =
        ENNReal.ofReal ((1 - r) / (1 + r)) * ENNReal.ofReal (Real.exp (-α * (|k| : ℝ))) := by
    intro k
    unfold discLapWeight
    exact ENNReal.ofReal_mul hcoeff_nn
  simp_rw [hfactor]
  rw [ENNReal.tsum_mul_left, htsum_int, ENNReal.tsum_geometric, ENNReal.tsum_geometric_add_one]
  have h1mr_eq : (1 : ℝ≥0∞) - ENNReal.ofReal r = ENNReal.ofReal (1 - r) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hr0.le]
  have hsum_eq :
      (1 - ENNReal.ofReal r)⁻¹ + ENNReal.ofReal r * (1 - ENNReal.ofReal r)⁻¹ =
        ENNReal.ofReal ((1 + r) / (1 - r)) := by
    rw [h1mr_eq, ← one_add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hr0.le,
        ← ENNReal.ofReal_inv_of_pos h1mr_pos, ← ENNReal.ofReal_mul h1pr_pos.le, div_eq_mul_inv]
  rw [hsum_eq, ← ENNReal.ofReal_mul hcoeff_nn]
  have hprod : (1 - r) / (1 + r) * ((1 + r) / (1 - r)) = 1 := by
    field_simp
  rw [hprod, ENNReal.ofReal_one]

/-- The **Discrete Laplace (Two-Sided Geometric) distribution** `PMF ℤ` with rate `α > 0`. -/
noncomputable def discLapPMF (α : ℝ) (hα : 0 < α) : PMF ℤ :=
  ⟨fun k => ENNReal.ofReal (discLapWeight α k), hasSum_discLapWeight hα⟩

lemma discLapPMF_apply (α : ℝ) (hα : 0 < α) (k : ℤ) :
    discLapPMF α hα k = ENNReal.ofReal (discLapWeight α k) := rfl

/-- The **Discrete Laplace Mechanism** on integer queries `q : α → ℤ` of sensitivity `Δ > 0`
at privacy level `ε > 0`: outputs `q x + Z` where `Z ~ discLapPMF (ε / Δ)`. -/
noncomputable def discLapMech {α : Type*} (q : α → ℤ) (Δ : ℕ) (hΔ : 0 < Δ)
    (ε : ℝ) (hε : 0 < ε) (x : α) : PMF ℤ :=
  PMF.map (fun z => q x + z) (discLapPMF (ε / (Δ : ℝ)) (div_pos hε (Nat.cast_pos.mpr hΔ)))

lemma discLapMech_apply {α : Type*} (q : α → ℤ) (Δ : ℕ) (hΔ : 0 < Δ)
    (ε : ℝ) (hε : 0 < ε) (x : α) (k : ℤ) :
    discLapMech q Δ hΔ ε hε x k =
      discLapPMF (ε / (Δ : ℝ)) (div_pos hε (Nat.cast_pos.mpr hΔ)) (k - q x) := by
  unfold discLapMech
  rw [PMF.map_apply]
  rw [tsum_eq_single (k - q x)]
  · simp
  · intro z hz
    have hne : k ≠ q x + z := by omega
    simp [hne]

/-- Exact `ε`-PureDP of the **Discrete Laplace Mechanism** on integer queries of sensitivity
at most `Δ > 0`. -/
theorem discLapMech_pureDP {α : Type*} {Adj : α → α → Prop} {q : α → ℤ}
    {Δ : ℕ} (hΔ : 0 < Δ) {ε : ℝ} (hε : 0 < ε)
    (hsens : ∀ x y, Adj x y → |q x - q y| ≤ (Δ : ℤ)) :
    PureDP (fun x => (discLapMech q Δ hΔ ε hε x).toMeasure) Adj ε := by
  rw [pureDP_pmf_iff]
  intro x y hxy k
  rw [discLapMech_apply, discLapMech_apply, discLapPMF_apply, discLapPMF_apply,
      ← ENNReal.ofReal_mul (Real.exp_nonneg ε)]
  refine ENNReal.ofReal_le_ofReal ?_
  set r : ℝ := ε / (Δ : ℝ)
  have hr_pos : 0 < r := div_pos hε (Nat.cast_pos.mpr hΔ)
  have hcoeff_nn : 0 ≤ (1 - Real.exp (-r)) / (1 + Real.exp (-r)) := by
    have hlt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr_pos)
    have hden : 0 < 1 + Real.exp (-r) := by positivity
    exact div_nonneg (by linarith) hden.le
  unfold discLapWeight
  have hrearr :
      Real.exp ε * ((1 - Real.exp (-r)) / (1 + Real.exp (-r)) *
          Real.exp (-r * (|k - q y| : ℝ))) =
        (1 - Real.exp (-r)) / (1 + Real.exp (-r)) *
          Real.exp (ε + (-r * (|k - q y| : ℝ))) := by
    rw [Real.exp_add]; ring
  have hgoal_eq :
      Real.exp ε * ((1 - Real.exp (-r)) / (1 + Real.exp (-r)) *
          Real.exp (-r * (|(k - q y : ℤ)| : ℝ))) =
        (1 - Real.exp (-r)) / (1 + Real.exp (-r)) *
          Real.exp (ε + (-r * (|(k - q y : ℤ)| : ℝ))) := by
    rw [Real.exp_add]; ring
  rw [hgoal_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcoeff_nn
  -- Need: -r * |k - q x| ≤ ε - r * |k - q y|, i.e. r * (|k - q y| - |k - q x|) ≤ ε
  have htri_int : |k - q y| - |k - q x| ≤ |q x - q y| := by
    have h := abs_add_le (k - q x) (q x - q y)
    have heq : (k - q x) + (q x - q y) = k - q y := by ring
    rw [heq] at h
    linarith
  have htri : ((|k - q y| : ℤ) : ℝ) - ((|k - q x| : ℤ) : ℝ) ≤ (Δ : ℝ) := by
    have h1 : |k - q y| - |k - q x| ≤ (Δ : ℤ) := htri_int.trans (hsens x y hxy)
    exact_mod_cast h1
  have hmul : r * (((|k - q y| : ℤ) : ℝ) - ((|k - q x| : ℤ) : ℝ)) ≤ r * (Δ : ℝ) :=
    mul_le_mul_of_nonneg_left htri hr_pos.le
  have hrΔ : r * (Δ : ℝ) = ε := by
    dsimp only [r]
    have hΔne : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΔ.ne'
    field_simp
  have habs_cast : ∀ m : ℤ, (|m| : ℝ) = ((|m| : ℤ) : ℝ) := fun m => by simp
  rw [habs_cast (k - q x), habs_cast (k - q y)]
  linarith

/-- Symmetry of the discrete Laplace weight: `discLapWeight α (-k) = discLapWeight α k`. -/
lemma discLapWeight_neg (α : ℝ) (k : ℤ) : discLapWeight α (-k) = discLapWeight α k := by
  simp [discLapWeight]

/-- Symmetry of the discrete Laplace PMF: `discLapPMF α hα (-k) = discLapPMF α hα k`. -/
lemma discLapPMF_neg (α : ℝ) (hα : 0 < α) (k : ℤ) :
    discLapPMF α hα (-k) = discLapPMF α hα k := by
  simp [discLapPMF_apply, discLapWeight_neg]

private lemma ennreal_tsum_nat_shift (f : ℕ → ℝ≥0∞) (k : ℕ) (h0 : ∀ n < k, f n = 0) :
    ∑' n : ℕ, f n = ∑' m : ℕ, f (m + k) := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun m => (m : ℕ) + k) ?_ ?_ ?_
  · intro m₁ m₂ h
    exact Subtype.ext (Nat.add_right_cancel h)
  · intro n hn
    have hkn : k ≤ n := by
      by_contra hlt
      exact hn (h0 n (Nat.lt_of_not_ge hlt))
    refine ⟨⟨n - k, ?_⟩, ?_⟩
    · simpa [Nat.sub_add_cancel hkn] using hn
    · exact Nat.sub_add_cancel hkn
  · intro _; rfl

/-- Exact tail probability of the Discrete Laplace distribution:
`Pr_{Z ~ discLapPMF α}[|Z| > t] = 2 * r^(t + 1) / (1 + r)` where `r = exp (-α)`. -/
theorem discLapPMF_tail_eq {α : ℝ} (hα : 0 < α) (t : ℕ) :
    (discLapPMF α hα).toMeasure {k : ℤ | (t : ℤ) < |k|} =
      ENNReal.ofReal (2 * Real.exp (-α) ^ (t + 1) / (1 + Real.exp (-α))) := by
  set r : ℝ := Real.exp (-α) with hr_def
  have hr0 : 0 < r := Real.exp_pos (-α)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have h1mr_pos : 0 < 1 - r := by linarith
  have h1pr_pos : 0 < 1 + r := by linarith
  have hcoeff_nn : 0 ≤ (1 - r) / (1 + r) := by positivity
  have hpow : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-α * (n : ℝ))) = (ENNReal.ofReal r) ^ n := by
    intro n
    rw [← ENNReal.ofReal_pow hr0.le, hr_def, ← Real.exp_natCast_mul]
    congr 2; ring
  rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete]
  have hfactor : ∀ k : ℤ,
      ({k : ℤ | (t : ℤ) < |k|}).indicator (⇑(discLapPMF α hα)) k =
        ENNReal.ofReal ((1 - r) / (1 + r)) *
          ({k : ℤ | (t : ℤ) < |k|}).indicator (fun k => ENNReal.ofReal (Real.exp (-α * (|k| : ℝ)))) k := by
    intro k
    by_cases hk : (t : ℤ) < |k|
    · simp only [Set.indicator_of_mem (show k ∈ {k : ℤ | (t : ℤ) < |k|} from hk),
        discLapPMF_apply, discLapWeight, hr_def]
      rw [← hr_def, ENNReal.ofReal_mul hcoeff_nn]
    · simp [Set.indicator_of_notMem (show k ∉ {k : ℤ | (t : ℤ) < |k|} from hk)]
  simp_rw [hfactor]
  rw [ENNReal.tsum_mul_left, ← intEquivNatSumNat.symm.tsum_eq,
      Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  have hleft :
      ∑' n : ℕ, ({k : ℤ | (t : ℤ) < |k|}).indicator
          (fun k => ENNReal.ofReal (Real.exp (-α * (|k| : ℝ)))) (intEquivNatSumNat.symm (Sum.inl n)) =
        (ENNReal.ofReal r) ^ (t + 1) * (1 - ENNReal.ofReal r)⁻¹ := by
    rw [ennreal_tsum_nat_shift _ (t + 1) (fun n hn => by
      have hnot : (intEquivNatSumNat.symm (Sum.inl n)) ∉ ({k : ℤ | (t : ℤ) < |k|} : Set ℤ) := by
        change ¬ ((t : ℤ) < |(Int.ofNat n)|)
        simp only [Int.ofNat_eq_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) n)]
        omega
      exact Set.indicator_of_notMem hnot _)]
    have hshift : ∀ m : ℕ,
        ({k : ℤ | (t : ℤ) < |k|}).indicator
          (fun k => ENNReal.ofReal (Real.exp (-α * (|k| : ℝ))))
          (intEquivNatSumNat.symm (Sum.inl (m + (t + 1)))) =
        (ENNReal.ofReal r) ^ (t + 1) * (ENNReal.ofReal r) ^ m := by
      intro m
      have hmem : (Int.ofNat (m + (t + 1))) ∈ ({k : ℤ | (t : ℤ) < |k|} : Set ℤ) := by
        change (t : ℤ) < |(Int.ofNat (m + (t + 1)))|
        simp only [Int.ofNat_eq_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (m + (t + 1)))]
        omega
      change ({k : ℤ | (t : ℤ) < |k|}).indicator
        (fun k => ENNReal.ofReal (Real.exp (-α * (|k| : ℝ)))) (Int.ofNat (m + (t + 1))) = _
      rw [Set.indicator_of_mem hmem]
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + (t + 1)))]
      rw [hpow (m + (t + 1)), pow_add, mul_comm]
    simp_rw [hshift, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hright :
      ∑' n : ℕ, ({k : ℤ | (t : ℤ) < |k|}).indicator
          (fun k => ENNReal.ofReal (Real.exp (-α * (|k| : ℝ)))) (intEquivNatSumNat.symm (Sum.inr n)) =
        (ENNReal.ofReal r) ^ (t + 1) * (1 - ENNReal.ofReal r)⁻¹ := by
    rw [ennreal_tsum_nat_shift _ t (fun n hn => by
      have hnot : (intEquivNatSumNat.symm (Sum.inr n)) ∉ ({k : ℤ | (t : ℤ) < |k|} : Set ℤ) := by
        change ¬ ((t : ℤ) < |(Int.negSucc n)|)
        have habs : |(Int.negSucc n : ℤ)| = (n : ℤ) + 1 := by
          rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]
        rw [habs]; omega
      exact Set.indicator_of_notMem hnot _)]
    have hshift : ∀ m : ℕ,
        ({k : ℤ | (t : ℤ) < |k|}).indicator
          (fun k => ENNReal.ofReal (Real.exp (-α * (|k| : ℝ))))
          (intEquivNatSumNat.symm (Sum.inr (m + t))) =
        (ENNReal.ofReal r) ^ (t + 1) * (ENNReal.ofReal r) ^ m := by
      intro m
      have habs_int : |(Int.negSucc (m + t) : ℤ)| = ((m + (t + 1) : ℕ) : ℤ) := by
        rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]; omega
      have hmem : (Int.negSucc (m + t)) ∈ ({k : ℤ | (t : ℤ) < |k|} : Set ℤ) := by
        change (t : ℤ) < |(Int.negSucc (m + t))|; rw [habs_int]; omega
      change ({k : ℤ | (t : ℤ) < |k|}).indicator
        (fun k => ENNReal.ofReal (Real.exp (-α * (|k| : ℝ)))) (Int.negSucc (m + t)) = _
      rw [Set.indicator_of_mem hmem]
      have habs_real : (|(Int.negSucc (m + t) : ℤ)| : ℝ) = ((m + (t + 1) : ℕ) : ℝ) := by
        rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]; push_cast; ring
      rw [habs_real, hpow (m + (t + 1)), pow_add, mul_comm]
    simp_rw [hshift, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [hleft, hright, ← two_mul]
  have h1mr_eq : (1 : ℝ≥0∞) - ENNReal.ofReal r = ENNReal.ofReal (1 - r) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hr0.le]
  rw [h1mr_eq, ← ENNReal.ofReal_inv_of_pos h1mr_pos, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (pow_nonneg hr0.le _),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul hcoeff_nn]
  congr 1
  field_simp [h1mr_pos.ne', h1pr_pos.ne']

/-- Exponential tail upper bound for the Discrete Laplace distribution:
`Pr_{Z ~ discLapPMF α}[|Z| > t] ≤ exp (-α * t)` for all `t : ℕ` and `α > 0`. -/
theorem discLapPMF_tail_le {α : ℝ} (hα : 0 < α) (t : ℕ) :
    (discLapPMF α hα).toMeasure {k : ℤ | (t : ℤ) < |k|} ≤
      ENNReal.ofReal (Real.exp (-α * (t : ℝ))) := by
  rw [discLapPMF_tail_eq hα t]
  refine ENNReal.ofReal_le_ofReal ?_
  have hr0 : 0 < Real.exp (-α) := Real.exp_pos (-α)
  have hr1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have h1pr : 0 < 1 + Real.exp (-α) := by linarith
  have hpow : Real.exp (-α * (t : ℝ)) = Real.exp (-α) ^ t := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [hpow, div_le_iff₀ h1pr, pow_succ]
  nlinarith [pow_nonneg hr0.le t]

private lemma tsum_nat_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (n : ℝ) * r ^ n = r / (1 - r) ^ 2 := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have hs0 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa [pow_one, Real.norm_of_nonneg hr0] using
      summable_norm_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hshift : ∑' n : ℕ, (n : ℝ) * r ^ n = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) := by
    rw [← hs1.sum_add_tsum_nat_add 1]
    simp
  have htele :
      (1 - r) * ∑' n : ℕ, (n : ℝ) * r ^ n = ∑' n : ℕ, r ^ (n + 1) := by
    have hr_mul : r * ∑' n : ℕ, (n : ℝ) * r ^ n = ∑' n : ℕ, (n : ℝ) * r ^ (n + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_; rw [pow_succ]; ring
    have hs1_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hs1
    have hs1_mul : Summable (fun n : ℕ => (n : ℝ) * r ^ (n + 1)) :=
      (hs1.mul_right r).congr fun n => by rw [pow_succ]; ring
    calc
      (1 - r) * ∑' n : ℕ, (n : ℝ) * r ^ n
        = (∑' n : ℕ, (n : ℝ) * r ^ n) - r * ∑' n : ℕ, (n : ℝ) * r ^ n := by ring
      _ = (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) - ∑' n : ℕ, (n : ℝ) * r ^ (n + 1) := by
            rw [hr_mul, hshift]
      _ = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * r ^ (n + 1) - (n : ℝ) * r ^ (n + 1)) :=
            (hs1_shift.tsum_sub hs1_mul).symm
      _ = ∑' n : ℕ, r ^ (n + 1) := by
            refine tsum_congr fun n => ?_; push_cast; ring
  have hrhs : ∑' n : ℕ, r ^ (n + 1) = r / (1 - r) := by
    have : (fun n : ℕ => r ^ (n + 1)) = fun n => r * r ^ n := by
      funext n; rw [pow_succ, mul_comm]
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have h1mr : 1 - r ≠ 0 := by linarith
  rw [hrhs] at htele
  have := congrArg (fun x => x / (1 - r)) htele
  field_simp [h1mr] at this ⊢
  linarith

private lemma tsum_nat_sq_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n = r * (1 + r) / (1 - r) ^ 3 := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have hs0 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa [pow_one, Real.norm_of_nonneg hr0] using
      summable_norm_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) := by
    simpa [Real.norm_of_nonneg hr0] using
      summable_norm_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hshift : ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1) := by
    rw [← hs2.sum_add_tsum_nat_add 1]
    simp
  have hs2_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs2
  have hs2_mul : Summable (fun n : ℕ => (n : ℝ) ^ 2 * r ^ (n + 1)) :=
    (hs2.mul_right r).congr fun n => by rw [pow_succ]; ring
  have htele :
      (1 - r) * ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n =
        2 * r * (∑' n : ℕ, (n : ℝ) * r ^ n) + r * (∑' n : ℕ, r ^ n) := by
    have hr_mul : r * ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n = ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ (n + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_; rw [pow_succ]; ring
    calc
      (1 - r) * ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n
        = (∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n) - r * ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n := by ring
      _ = (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) - ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ (n + 1) := by
            rw [hr_mul, hshift]
      _ = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1) - (n : ℝ) ^ 2 * r ^ (n + 1)) :=
            (hs2_shift.tsum_sub hs2_mul).symm
      _ = ∑' n : ℕ, (2 * r * ((n : ℝ) * r ^ n) + r * r ^ n) := by
            refine tsum_congr fun n => ?_; rw [pow_succ]; push_cast; ring
      _ = (∑' n : ℕ, 2 * r * ((n : ℝ) * r ^ n)) + ∑' n : ℕ, r * r ^ n :=
            (hs1.mul_left (2 * r)).tsum_add (hs0.mul_left r)
      _ = 2 * r * (∑' n : ℕ, (n : ℝ) * r ^ n) + r * (∑' n : ℕ, r ^ n) := by
            rw [tsum_mul_left, tsum_mul_left]
  rw [tsum_nat_mul_geometric hr0 hr1, tsum_geometric_of_lt_one hr0 hr1] at htele
  have h1mr : 1 - r ≠ 0 := by linarith
  have hcalc : (1 - r) * (∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n) = r * (1 + r) / (1 - r) ^ 2 := by
    rw [htele]; field_simp [h1mr]; ring
  field_simp [h1mr] at hcalc ⊢
  linarith

private lemma discLapPMF_integrable_pow {α : ℝ} (hα : 0 < α) (d : ℕ) :
    Integrable (fun k : ℤ => (k : ℝ) ^ d) (discLapPMF α hα).toMeasure := by
  let r : ℝ := Real.exp (-α)
  have hr0 : 0 < r := Real.exp_pos (-α)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; exact hr1
  have hpow : ∀ n : ℕ, Real.exp (-α * (n : ℝ)) = r ^ n := fun n => by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have hsd : Summable (fun n : ℕ => (n : ℝ) ^ d * r ^ n) := by
    simpa [Real.norm_of_nonneg hr0.le] using
      summable_norm_pow_mul_geometric_of_norm_lt_one d hnorm
  have hsd_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d * r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsd
  have hsum_int : Summable (fun k : ℤ => |(k : ℝ) ^ d| * discLapWeight α k) := by
    rw [← intEquivNatSumNat.symm.summable_iff]
    have hL : Summable (fun n : ℕ =>
        |((intEquivNatSumNat.symm (Sum.inl n) : ℤ) : ℝ) ^ d| *
          discLapWeight α (intEquivNatSumNat.symm (Sum.inl n))) := by
      have heq : (fun n : ℕ =>
          |((intEquivNatSumNat.symm (Sum.inl n) : ℤ) : ℝ) ^ d| *
            discLapWeight α (intEquivNatSumNat.symm (Sum.inl n))) =
          fun n : ℕ => ((1 - r) / (1 + r)) * ((n : ℝ) ^ d * r ^ n) := by
        funext n
        change |((Int.ofNat n : ℤ) : ℝ) ^ d| * discLapWeight α (Int.ofNat n) = _
        unfold discLapWeight
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
          abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) d), hpow n]
        ring
      rw [heq]
      exact hsd.mul_left _
    have hR : Summable (fun n : ℕ =>
        |((intEquivNatSumNat.symm (Sum.inr n) : ℤ) : ℝ) ^ d| *
          discLapWeight α (intEquivNatSumNat.symm (Sum.inr n))) := by
      have heq : (fun n : ℕ =>
          |((intEquivNatSumNat.symm (Sum.inr n) : ℤ) : ℝ) ^ d| *
            discLapWeight α (intEquivNatSumNat.symm (Sum.inr n))) =
          fun n : ℕ => ((1 - r) / (1 + r)) * (((n + 1 : ℕ) : ℝ) ^ d * r ^ (n + 1)) := by
        funext n
        change |((Int.negSucc n : ℤ) : ℝ) ^ d| * discLapWeight α (Int.negSucc n) = _
        unfold discLapWeight
        have habs : (|(Int.negSucc n : ℤ)| : ℝ) = ((n + 1 : ℕ) : ℝ) := by
          rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
        have habs_pow : |((Int.negSucc n : ℤ) : ℝ) ^ d| = ((n + 1 : ℕ) : ℝ) ^ d := by
          rw [abs_pow, habs]
        rw [habs, habs_pow, hpow (n + 1)]
        ring
      rw [heq]
      exact hsd_shift.mul_left _
    exact Summable.sum _ hL hR
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_pmf_toMeasure]
  have hterm : ∀ k : ℤ,
      ‖(k : ℝ) ^ d‖ₑ * discLapPMF α hα k = ENNReal.ofReal (|(k : ℝ) ^ d| * discLapWeight α k) := by
    intro k
    rw [discLapPMF_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (abs_nonneg _) (discLapWeight_nonneg hα k))
    hsum_int]
  exact ENNReal.ofReal_lt_top

/-- Zero mean of the Discrete Laplace distribution: `E[Z] = 0`. -/
theorem discLapPMF_mean {α : ℝ} (hα : 0 < α) :
    ∫ k : ℤ, (k : ℝ) ∂(discLapPMF α hα).toMeasure = 0 := by
  have hint : Integrable (fun k : ℤ => (k : ℝ)) (discLapPMF α hα).toMeasure := by
    simpa [pow_one] using discLapPMF_integrable_pow hα 1
  rw [PMF.integral_eq_tsum _ _ hint]
  have hsymm :
      (∑' k : ℤ, (discLapPMF α hα k).toReal • (k : ℝ)) =
        -(∑' k : ℤ, (discLapPMF α hα k).toReal • (k : ℝ)) := by
    calc
      ∑' k : ℤ, (discLapPMF α hα k).toReal • (k : ℝ)
        = ∑' k : ℤ, (discLapPMF α hα (-k)).toReal • ((-k : ℤ) : ℝ) :=
            ((Equiv.neg ℤ).tsum_eq (fun k : ℤ => (discLapPMF α hα k).toReal • (k : ℝ))).symm
      _ = ∑' k : ℤ, -((discLapPMF α hα k).toReal • (k : ℝ)) := by
            refine tsum_congr fun k => ?_
            simp [discLapPMF_neg, smul_eq_mul]
      _ = -(∑' k : ℤ, (discLapPMF α hα k).toReal • (k : ℝ)) := tsum_neg
  linarith

private lemma tsum_int_sq_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℤ, (k : ℝ) ^ 2 * r ^ k.natAbs = 2 * (r * (1 + r) / (1 - r) ^ 3) := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have hs2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) := by
    simpa [Real.norm_of_nonneg hr0] using
      summable_norm_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hs2_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs2
  rw [← intEquivNatSumNat.symm.tsum_eq]
  have hL : (fun n : ℕ => ((intEquivNatSumNat.symm (Sum.inl n) : ℤ) : ℝ) ^ 2 *
      r ^ (intEquivNatSumNat.symm (Sum.inl n)).natAbs) = fun n : ℕ => (n : ℝ) ^ 2 * r ^ n := by
    funext n; rfl
  have hR : (fun n : ℕ => ((intEquivNatSumNat.symm (Sum.inr n) : ℤ) : ℝ) ^ 2 *
      r ^ (intEquivNatSumNat.symm (Sum.inr n)).natAbs) =
      fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1) := by
    funext n
    change ((Int.negSucc n : ℤ) : ℝ) ^ 2 * r ^ (n + 1) = _
    rw [Int.cast_negSucc, neg_sq]
  have hsumL : Summable ((fun s : ℕ ⊕ ℕ => ((intEquivNatSumNat.symm s : ℤ) : ℝ) ^ 2 *
      r ^ (intEquivNatSumNat.symm s).natAbs) ∘ Sum.inl) := by
    change Summable (fun n : ℕ => ((intEquivNatSumNat.symm (Sum.inl n) : ℤ) : ℝ) ^ 2 *
      r ^ (intEquivNatSumNat.symm (Sum.inl n)).natAbs)
    rw [hL]; exact hs2
  have hsumR : Summable ((fun s : ℕ ⊕ ℕ => ((intEquivNatSumNat.symm s : ℤ) : ℝ) ^ 2 *
      r ^ (intEquivNatSumNat.symm s).natAbs) ∘ Sum.inr) := by
    change Summable (fun n : ℕ => ((intEquivNatSumNat.symm (Sum.inr n) : ℤ) : ℝ) ^ 2 *
      r ^ (intEquivNatSumNat.symm (Sum.inr n)).natAbs)
    rw [hR]; exact hs2_shift
  rw [Summable.tsum_sum hsumL hsumR]
  change (∑' n : ℕ, ((intEquivNatSumNat.symm (Sum.inl n) : ℤ) : ℝ) ^ 2 *
      r ^ (intEquivNatSumNat.symm (Sum.inl n)).natAbs) +
    (∑' n : ℕ, ((intEquivNatSumNat.symm (Sum.inr n) : ℤ) : ℝ) ^ 2 *
      r ^ (intEquivNatSumNat.symm (Sum.inr n)).natAbs) = _
  rw [hL, hR]
  have hshift_eq : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1) = ∑' n : ℕ, (n : ℝ) ^ 2 * r ^ n := by
    rw [← hs2.sum_add_tsum_nat_add 1]; simp
  rw [hshift_eq, tsum_nat_sq_mul_geometric hr0 hr1, two_mul]

/-- Exact variance (second moment) of the Discrete Laplace distribution:
`E[Z²] = 2 * r / (1 - r)²` where `r = exp (-α)`. -/
theorem discLapPMF_variance {α : ℝ} (hα : 0 < α) :
    ∫ k : ℤ, ((k : ℝ) ^ 2) ∂(discLapPMF α hα).toMeasure =
      2 * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2 := by
  have hr0 : 0 < Real.exp (-α) := Real.exp_pos (-α)
  have hr1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have h1mr_ne : 1 - Real.exp (-α) ≠ 0 := by linarith
  have h1pr_ne : 1 + Real.exp (-α) ≠ 0 := by linarith
  rw [PMF.integral_eq_tsum _ _ (discLapPMF_integrable_pow hα 2)]
  have hterm : ∀ k : ℤ,
      (discLapPMF α hα k).toReal • ((k : ℝ) ^ 2) =
        ((1 - Real.exp (-α)) / (1 + Real.exp (-α))) *
          ((k : ℝ) ^ 2 * Real.exp (-α) ^ k.natAbs) := by
    intro k
    rw [smul_eq_mul, discLapPMF_apply, ENNReal.toReal_ofReal (discLapWeight_nonneg hα k)]
    unfold discLapWeight
    have hexp : Real.exp (-α * (|k| : ℝ)) = Real.exp (-α) ^ k.natAbs := by
      rw [← Real.exp_natCast_mul]
      congr 1
      have hk : (|k| : ℝ) = (k.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hk]; ring
    rw [hexp]; ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_int_sq_mul_geometric hr0.le hr1]
  field_simp [h1mr_ne, h1pr_ne]

end DiscreteLaplace

/-! ### Continuous Gaussian Mechanism and Exact Rényi Divergence / zCDP -/

section GaussianMechanism

/-- The continuous **Gaussian Mechanism** on real-valued queries `q : α → ℝ` with variance
`v : ℝ≥0`, directly using Mathlib's `ProbabilityTheory.gaussianReal`. -/
noncomputable def gaussianMech {α : Type*} (q : α → ℝ) (v : ℝ≥0) (x : α) : Measure ℝ :=
  gaussianReal (q x) v

instance instIsProbabilityMeasureGaussianMech {α : Type*} (q : α → ℝ) (v : ℝ≥0) (x : α) :
    IsProbabilityMeasure (gaussianMech q v x) :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal (q x) v))

/-- Mutual absolute continuity of two non-degenerate Gaussian distributions with the same
variance `v ≠ 0`. -/
lemma gaussianReal_absolutelyContinuous (μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal μ₁ v ≪ gaussianReal μ₂ v := by
  rw [gaussianReal_of_var_ne_zero μ₁ hv, gaussianReal_of_var_ne_zero μ₂ hv]
  have hwd : volume.withDensity (gaussianPDF μ₁ v) =
      (volume.withDensity (gaussianPDF μ₂ v)).withDensity
        (gaussianPDF μ₁ v / gaussianPDF μ₂ v) := by
    rw [← withDensity_mul volume (measurable_gaussianPDF μ₂ v)
      ((measurable_gaussianPDF μ₁ v).div (measurable_gaussianPDF μ₂ v))]
    congr 1
    funext x
    have hpos : gaussianPDF μ₂ v x ≠ 0 := (gaussianPDF_pos μ₂ hv x).ne'
    exact (ENNReal.mul_div_cancel hpos gaussianPDF_ne_top).symm
  rw [hwd]
  exact withDensity_absolutelyContinuous _ _

/-- Radon–Nikodym derivative of `N(μ₁, v)` with respect to `N(μ₂, v)` equals the pointwise
ratio `gaussianPDF μ₁ v / gaussianPDF μ₂ v` a.e. -/
lemma gaussianReal_rnDeriv_gaussianReal (μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal μ₁ v).rnDeriv (gaussianReal μ₂ v) =ᵐ[gaussianReal μ₂ v]
      fun x => gaussianPDF μ₁ v x / gaussianPDF μ₂ v x := by
  have hwd : gaussianReal μ₁ v =
      (gaussianReal μ₂ v).withDensity (gaussianPDF μ₁ v / gaussianPDF μ₂ v) := by
    rw [gaussianReal_of_var_ne_zero μ₁ hv, gaussianReal_of_var_ne_zero μ₂ hv,
        ← withDensity_mul volume (measurable_gaussianPDF μ₂ v)
          ((measurable_gaussianPDF μ₁ v).div (measurable_gaussianPDF μ₂ v))]
    congr 1
    funext x
    have hpos : gaussianPDF μ₂ v x ≠ 0 := (gaussianPDF_pos μ₂ hv x).ne'
    exact (ENNReal.mul_div_cancel hpos gaussianPDF_ne_top).symm
  conv_lhs => rw [hwd]
  exact Measure.rnDeriv_withDensity (gaussianReal μ₂ v)
    ((measurable_gaussianPDF μ₁ v).div (measurable_gaussianPDF μ₂ v))

/-- **Exact Rényi Divergence between Two Gaussians** (`r > 1`, `v ≠ 0`):
`D_r(N(μ₁, v) ‖ N(μ₂, v)) = ENNReal.ofReal (r * (μ₁ - μ₂)^2 / (2 * v))`. -/
theorem renyiDiv_gaussianReal {r : ℝ} (hr : 1 < r) (μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    renyiDiv r (gaussianReal μ₁ v) (gaussianReal μ₂ v) =
      ENNReal.ofReal (r * (μ₁ - μ₂) ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2v_ne : (2 : ℝ) * (v : ℝ) ≠ 0 := by positivity
  have hr1_pos : 0 < r - 1 := by linarith
  have hac := gaussianReal_absolutelyContinuous μ₁ μ₂ hv
  have hrn := gaussianReal_rnDeriv_gaussianReal μ₁ μ₂ hv
  -- Evaluate the Rényi integral I = ∫⁻ x, (dP/dQ)^r dQ explicitly by completing the square!
  let μr : ℝ := r * μ₁ + (1 - r) * μ₂
  let C : ℝ := Real.exp (r * (r - 1) * (μ₁ - μ₂) ^ 2 / (2 * (v : ℝ)))
  have hpoint : ∀ x : ℝ,
      (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r * gaussianPDF μ₂ v x =
        ENNReal.ofReal C * gaussianPDF μr v x := by
    intro x
    have hp1 : 0 < gaussianPDFReal μ₁ v x := gaussianPDFReal_pos μ₁ v x hv
    have hp2 : 0 < gaussianPDFReal μ₂ v x := gaussianPDFReal_pos μ₂ v x hv
    have hpr : 0 < gaussianPDFReal μr v x := gaussianPDFReal_pos μr v x hv
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_div_of_pos hp2,
        ENNReal.ofReal_rpow_of_pos (div_pos hp1 hp2),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hp1 hp2).le r),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    -- Pure real algebra on Gaussian densities
    simp only [gaussianPDFReal]
    have hsqrt_ne : (√(2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hsqrt_ne, ← Real.exp_sub, ← Real.exp_mul]
    rw [show Real.exp ((-(x - μ₁) ^ 2 / (2 * ↑v) - -(x - μ₂) ^ 2 / (2 * ↑v)) * r) *
          ((√(2 * Real.pi * ↑v))⁻¹ * Real.exp (-(x - μ₂) ^ 2 / (2 * ↑v))) =
          (√(2 * Real.pi * ↑v))⁻¹ *
            (Real.exp ((-(x - μ₁) ^ 2 / (2 * ↑v) - -(x - μ₂) ^ 2 / (2 * ↑v)) * r) *
              Real.exp (-(x - μ₂) ^ 2 / (2 * ↑v))) by ring]
    rw [show C * ((√(2 * Real.pi * ↑v))⁻¹ * Real.exp (-(x - μr) ^ 2 / (2 * ↑v))) =
          (√(2 * Real.pi * ↑v))⁻¹ * (C * Real.exp (-(x - μr) ^ 2 / (2 * ↑v))) by ring]
    congr 1
    dsimp only [C, μr]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [h2v_ne]
    ring
  have hI :
      ∫⁻ x, ((gaussianReal μ₁ v).rnDeriv (gaussianReal μ₂ v) x) ^ r ∂(gaussianReal μ₂ v) =
        ENNReal.ofReal C := by
    calc
      ∫⁻ x, ((gaussianReal μ₁ v).rnDeriv (gaussianReal μ₂ v) x) ^ r ∂(gaussianReal μ₂ v)
        = ∫⁻ x, (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r ∂(gaussianReal μ₂ v) :=
          lintegral_congr_ae (hrn.mono fun x hx => by simp [hx])
      _ = ∫⁻ x, (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r * gaussianPDF μ₂ v x := by
          rw [gaussianReal_of_var_ne_zero μ₂ hv]
          have hm : AEMeasurable (fun x => (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r) volume :=
            (((measurable_gaussianPDF μ₁ v).div (measurable_gaussianPDF μ₂ v)).pow_const r).aemeasurable
          rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF μ₂ v).aemeasurable hm]
          refine lintegral_congr fun x => mul_comm _ _
      _ = ∫⁻ x, ENNReal.ofReal C * gaussianPDF μr v x := lintegral_congr hpoint
      _ = ENNReal.ofReal C * ∫⁻ x, gaussianPDF μr v x :=
          lintegral_const_mul _ (measurable_gaussianPDF μr v)
      _ = ENNReal.ofReal C := by rw [lintegral_gaussianPDF_eq_one μr hv, mul_one]
  rw [renyiDiv_of_ac hr hac (by rw [hI]; exact ENNReal.ofReal_ne_top), hI,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp]
  congr 1
  field_simp [hr1_pos.ne', h2v_ne]

/-- **Exact `ρ`-zCDP of the Continuous Gaussian Mechanism**:
for a real query `q` with sensitivity `Δ ≥ 0`, privacy parameter `ρ > 0`, and variance
`v ≠ 0` satisfying `Δ² / (2 ρ) ≤ v`, `gaussianMech q v` is `ρ`-zCDP! -/
theorem gaussianMech_zcdp {α : Type*} {Adj : α → α → Prop} {q : α → ℝ}
    {Δ ρ : ℝ} (hΔ : 0 ≤ Δ) (hρ : 0 < ρ)
    (hsens : ∀ x y, Adj x y → |q x - q y| ≤ Δ)
    {v : ℝ≥0} (hv : v ≠ 0) (hvar : Δ ^ 2 / (2 * ρ) ≤ (v : ℝ)) :
    ZCDP (gaussianMech q v) Adj ρ := by
  intro x y hxy r hr
  unfold gaussianMech
  rw [renyiDiv_gaussianReal hr (q x) (q y) hv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsq : (q x - q y) ^ 2 ≤ Δ ^ 2 := by
    have h1 := hsens x y hxy
    have h2 : |q x - q y| ^ 2 ≤ Δ ^ 2 := by nlinarith [abs_nonneg (q x - q y)]
    simpa [sq_abs] using h2
  have h2ρv : Δ ^ 2 ≤ 2 * ρ * (v : ℝ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)).mp hvar
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (v : ℝ))]
  have hr_pos : 0 < r := by linarith
  nlinarith

/-- Calibrated Gaussian mechanism sufficiency: setting `v = Δ² / (2 ρ)` (for `Δ > 0, ρ > 0`)
suffices for `ρ`-zCDP (see `gaussianMech_zcdp_tight` for the matching necessity bound). -/
theorem gaussianMech_zcdp_exact {α : Type*} {Adj : α → α → Prop} {q : α → ℝ}
    {Δ ρ : ℝ} (hΔ : 0 < Δ) (hρ : 0 < ρ)
    (hsens : ∀ x y, Adj x y → |q x - q y| ≤ Δ) :
    ZCDP (gaussianMech q ⟨Δ ^ 2 / (2 * ρ), by positivity⟩) Adj ρ := by
  refine gaussianMech_zcdp hΔ.le hρ hsens ?_ le_rfl
  intro h
  have hv0 : Δ ^ 2 / (2 * ρ) = 0 := congrArg NNReal.toReal h
  have hvpos : 0 < Δ ^ 2 / (2 * ρ) := by positivity
  linarith

/-- **Tightness / necessity for the Gaussian mechanism**: if `gaussianMech q v` (`v ≠ 0`)
satisfies `ρ`-zCDP (`0 ≤ ρ`), then `(q x - q y)² / (2 * v) ≤ ρ` for every adjacent pair `(x, y)`. -/
theorem gaussianMech_zcdp_tight {α : Type*} {Adj : α → α → Prop} {q : α → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) {ρ : ℝ} (h : ZCDP (gaussianMech q v) Adj ρ) (hρ : 0 ≤ ρ)
    {x y : α} (hxy : Adj x y) :
    (q x - q y) ^ 2 / (2 * (v : ℝ)) ≤ ρ := by
  have h2 := h x y hxy 2 (by norm_num)
  unfold gaussianMech at h2
  rw [renyiDiv_gaussianReal (by norm_num) _ _ hv,
      ENNReal.ofReal_le_ofReal_iff (by positivity), mul_div_assoc] at h2
  linarith

end GaussianMechanism

end DPTheory
