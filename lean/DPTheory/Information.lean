/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory.Composition
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Packing Lower Bounds and Information-Theoretic Inequalities (`DPTheory.Information`)

This module provides reusable lower-bound and divergence machinery for Differential Privacy:

1. **Packing & Single-Event Averaged Lower-Bound Lemmas** (Hardt–Talwar / Beimel–Kasiviswanathan–Nissim):
   * `packing_lower_bound_pureDP` and `packing_lower_bound_pureDP_hamming`:
     if `M` is `ε`-PureDP and `x_1, ..., x_M` are connected to a base dataset `x₀` by a `k`-step
     `AdjChain` (which agrees with Hamming distance `≤ k` for `HammingAdj`) with pairwise disjoint
     events `E_i` satisfying `M(x_i)(E_i) ≥ 1 - β`, then `M * (1 - β) ≤ exp (k * ε)`.
   * `packing_lower_bound_approxDP` and `packing_lower_bound_approxDP_hamming`:
     approximate-DP packing bound `M * (1 - β - δ_k) ≤ exp (k * ε)` where
     `δ_k = (∑ j ∈ range k, exp (j * ε)) * δ`.
   * Single-event and random-sample averaged bounds (`PureDP.event_lower_bound`,
     `PureDP.event_lower_bound_avg`, `ApproxDP.event_lower_bound`, `ApproxDP.event_lower_bound_avg`).
2. **Measure-Theoretic TV, KL, `χ²`, Pinsker, Le Cam, Tensorization, and Pure-DP → KL / `χ²`**:
   * `tvProb μ ν := tvDist μ ν / 2` (standard `[0, 1]`-normalized total variation distance
     wrapping Mathlib's `MeasureTheory.tvDist`), with metric properties, Hahn characterization,
     event and test differences (`abs_sub_le_tvProb`, `abs_integral_sub_le_tvProb`), data
     processing (`tvProb_map_le`), and product subadditivity (`tvProb_prod_le_add`,
     `tvProb_pi_le_sum`).
   * **KL product tensorization** (`klDiv_prod_eq_add`, `klDiv_pi_eq_sum`).
   * **Measure-theoretic `chiSqDiv`** (returning `⊤` when `¬ μ ≪ ν`) with `klDiv_le_chiSqDiv`.
   * **Measure-theoretic Pinsker's inequality** (`pinsker_inequality`, `pinsker_inequality_real`,
     `tvProb_le_sqrt_half_klDiv`): `2 * (tvProb μ ν)^2 ≤ klDiv μ ν` for all probability measures.
   * **Le Cam's two-point lemma** for deterministic and randomized tests (`le_cam_two_point`,
     `le_cam_two_point_kl`, `le_cam_two_point_test`).
   * **Exposed Radon–Nikodym bounds and Pure-DP → KL / `χ²` bounds**:
     `PureDP.rnDeriv_le`, `PureDP.exp_neg_le_rnDeriv`, `klDiv_le_of_pureDP`,
     `chiSqDiv_le_of_pureDP_symm`, `klDiv_le_of_pureDP_symm`,
     `klDiv_le_half_sq_of_pureDP_symm`, and `klDiv_symm_le_of_pureDP`.
3. **Finite `PMF` & Auxiliary Real-Sum Divergences** (`klDivPMF`, `chiSqPMF`, `tvPMF`,
   `hellingerSqPMF`; auxiliary real sums `klDivFin`, `chiSqFin`, `hellingerSqFin`, `tvFin`):
   * `ENNReal`-valued `klDivPMF` and `chiSqPMF` return `⊤` on singular support (`∃ ω, q ω = 0 ∧ p ω ≠ 0`),
     bridging identically to Mathlib's `klDiv`, `chiSqDiv`, and `tvProb`
     (`klDiv_pmf_eq_klDivPMF`, `chiSqDiv_pmf_eq_chiSqPMF`, `tvProb_pmf_eq_tvPMF`) with
     unconditional inequalities (`klDivPMF_le_chiSqPMF`, `two_mul_tvPMF_sq_le_klDivPMF`,
     `four_mul_tvPMF_sq_le_chiSqPMF`).
   * Auxiliary real-sum inequalities require only nonnegativity `0 ≤ q` and support dominance
     `∀ ω, q ω = 0 → p ω = 0` (permitting shared zeros).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal BigOperators

namespace DPTheory

/-! ### Packing Lower-Bound Lemmas -/

section PackingLowerBounds

variable {α β ι : Type*} [MeasurableSpace β] [Fintype ι]

/-- **Pure-DP Packing Lower-Bound Lemma**:
if `M` is `ε`-PureDP, `M x₀` is a probability measure, each `x i` is connected to `x₀` by a
`k`-step `Adj`-chain, and pairwise disjoint measurable events `E i` satisfy
`M (x i) (E i) ≥ 1 - β`, then `|ι| * (1 - β) ≤ exp (k * ε)`. -/
theorem packing_lower_bound_pureDP
    {M : α → Measure β} {Adj : α → α → Prop} {ε β_err : ℝ}
    (hM : PureDP M Adj ε)
    (x₀ : α) [IsProbabilityMeasure (M x₀)]
    (k : ℕ) (x : ι → α) (hchain : ∀ i, AdjChain Adj k (x i) x₀)
    (E : ι → Set β) (hEm : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hacc : ∀ i, ENNReal.ofReal (1 - β_err) ≤ M (x i) (E i)) :
    (Fintype.card ι : ℝ) * (1 - β_err) ≤ Real.exp ((k : ℝ) * ε) := by
  have hgroup := hM.group_privacy k
  have hsum_le : ∑ i : ι, M x₀ (E i) ≤ 1 := by
    have hunion : M x₀ (⋃ i : ι, E i) = ∑ i : ι, M x₀ (E i) := by
      rw [measure_iUnion hdisj hEm, tsum_fintype]
    rw [← hunion]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hstep : ∑ i : ι, ENNReal.ofReal (1 - β_err) ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) := by
    calc
      ∑ i : ι, ENNReal.ofReal (1 - β_err)
        ≤ ∑ i : ι, M (x i) (E i) := Finset.sum_le_sum fun i _ => hacc i
      _ ≤ ∑ i : ι, ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * M x₀ (E i) :=
          Finset.sum_le_sum fun i _ => hgroup (x i) x₀ (hchain i) (E i) (hEm i)
      _ = ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * ∑ i : ι, M x₀ (E i) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * 1 := by gcongr
      _ = ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) := mul_one _
  have hlhs : ∑ _i : ι, ENNReal.ofReal (1 - β_err) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (1 - β_err)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hlhs] at hstep
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hstep

/-- Pure-DP Packing Lower-Bound Lemma specialized to Hamming distance `HammingDist (x i) x₀ ≤ k`
on fixed-size datasets `Fin n → X`. -/
theorem packing_lower_bound_pureDP_hamming
    {n : ℕ} {X : Type*} [DecidableEq X]
    {M : (Fin n → X) → Measure β} {ε β_err : ℝ}
    (hM : PureDP M HammingAdj ε)
    (x₀ : Fin n → X) [IsProbabilityMeasure (M x₀)]
    (k : ℕ) (x : ι → Fin n → X) (hdist : ∀ i, HammingDist (x i) x₀ ≤ k)
    (E : ι → Set β) (hEm : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hacc : ∀ i, ENNReal.ofReal (1 - β_err) ≤ M (x i) (E i)) :
    (Fintype.card ι : ℝ) * (1 - β_err) ≤ Real.exp ((k : ℝ) * ε) :=
  packing_lower_bound_pureDP hM x₀ k x
    (fun i => adjChain_hammingAdj_of_hammingDist_le (hdist i)) E hEm hdisj hacc

/-- **Approximate-DP Packing Lower-Bound Lemma**:
under `(ε, δ)`-ApproxDP (`0 ≤ δ`), with `δ_k = (∑ j ∈ range k, exp (j * ε)) * δ`,
`|ι| * (1 - β - δ_k) ≤ exp (k * ε)`. -/
theorem packing_lower_bound_approxDP
    {M : α → Measure β} {Adj : α → α → Prop} {ε δ β_err : ℝ}
    (hM : ApproxDP M Adj ε δ) (hδ : 0 ≤ δ)
    (x₀ : α) [IsProbabilityMeasure (M x₀)]
    (k : ℕ) (x : ι → α) (hchain : ∀ i, AdjChain Adj k (x i) x₀)
    (E : ι → Set β) (hEm : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hacc : ∀ i, ENNReal.ofReal (1 - β_err) ≤ M (x i) (E i)) :
    (Fintype.card ι : ℝ) *
        (1 - β_err - (∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)) * δ) ≤
      Real.exp ((k : ℝ) * ε) := by
  let δk : ℝ := (∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)) * δ
  have hδk_nn : 0 ≤ δk :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) hδ
  have hgroup := hM.group_privacy hδ k
  have hsum_le : ∑ i : ι, M x₀ (E i) ≤ 1 := by
    have hunion : M x₀ (⋃ i : ι, E i) = ∑ i : ι, M x₀ (E i) := by
      rw [measure_iUnion hdisj hEm, tsum_fintype]
    rw [← hunion]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hstep :
      ∑ _i : ι, ENNReal.ofReal (1 - β_err) ≤
        ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) + ∑ _i : ι, ENNReal.ofReal δk := by
    calc
      ∑ _i : ι, ENNReal.ofReal (1 - β_err)
        ≤ ∑ i : ι, M (x i) (E i) := Finset.sum_le_sum fun i _ => hacc i
      _ ≤ ∑ i : ι, (ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * M x₀ (E i) + ENNReal.ofReal δk) :=
          Finset.sum_le_sum fun i _ => hgroup (x i) x₀ (hchain i) (E i) (hEm i)
      _ = (∑ i : ι, ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * M x₀ (E i)) +
            ∑ _i : ι, ENNReal.ofReal δk := Finset.sum_add_distrib
      _ = ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * (∑ i : ι, M x₀ (E i)) +
            ∑ _i : ι, ENNReal.ofReal δk := by rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * 1 + ∑ _i : ι, ENNReal.ofReal δk := by
          gcongr
      _ = ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) + ∑ _i : ι, ENNReal.ofReal δk := by
          rw [mul_one]
  have hlhs : ∑ _i : ι, ENNReal.ofReal (1 - β_err) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (1 - β_err)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hrhs_sum : ∑ _i : ι, ENNReal.ofReal δk =
      ENNReal.ofReal ((Fintype.card ι : ℝ) * δk) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hlhs, hrhs_sum,
      ← ENNReal.ofReal_add (Real.exp_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδk_nn)] at hstep
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (Real.exp_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδk_nn))).mp hstep
  linarith

/-- Approximate-DP Packing Lower-Bound Lemma specialized to Hamming distance on `Fin n → X`. -/
theorem packing_lower_bound_approxDP_hamming
    {n : ℕ} {X : Type*} [DecidableEq X]
    {M : (Fin n → X) → Measure β} {ε δ β_err : ℝ}
    (hM : ApproxDP M HammingAdj ε δ) (hδ : 0 ≤ δ)
    (x₀ : Fin n → X) [IsProbabilityMeasure (M x₀)]
    (k : ℕ) (x : ι → Fin n → X) (hdist : ∀ i, HammingDist (x i) x₀ ≤ k)
    (E : ι → Set β) (hEm : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hacc : ∀ i, ENNReal.ofReal (1 - β_err) ≤ M (x i) (E i)) :
    (Fintype.card ι : ℝ) *
        (1 - β_err - (∑ j ∈ Finset.range k, Real.exp ((j : ℝ) * ε)) * δ) ≤
      Real.exp ((k : ℝ) * ε) :=
  packing_lower_bound_approxDP hM hδ x₀ k x
    (fun i => adjChain_hammingAdj_of_hammingDist_le (hdist i)) E hEm hdisj hacc

/-- Single-event lower bound over the full `n`-record dataset:
`M x s ≤ exp(n * ε) * M x₀ s` for any `x, x₀ : Fin n → X`. -/
theorem PureDP.event_lower_bound {n : ℕ} {X : Type*} [DecidableEq X]
    {M : (Fin n → X) → Measure β} {ε : ℝ} (hM : PureDP M HammingAdj ε)
    (x x₀ : Fin n → X) {s : Set β} (hs : MeasurableSet s) :
    M x s ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * M x₀ s :=
  hM.group_privacy_hamming n x x₀
    (by simpa [HammingDist] using hammingDist_le_card_fintype (x := x) (y := x₀)) s hs

/-- Single-event averaged DP bound for a random sample `S ~ ρ`:
`∫⁻ x, M x s ∂ρ ≤ exp(n * ε) * M x₀ s`. -/
theorem PureDP.event_lower_bound_avg {n : ℕ} {X : Type*} [DecidableEq X]
    [MeasurableSpace (Fin n → X)] {M : (Fin n → X) → Measure β}
    {ε : ℝ} (hM : PureDP M HammingAdj ε) (ρ : Measure (Fin n → X)) [IsProbabilityMeasure ρ]
    (x₀ : Fin n → X) {s : Set β} (hs : MeasurableSet s) :
    ∫⁻ x, M x s ∂ρ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * M x₀ s :=
  (lintegral_mono fun x => PureDP.event_lower_bound hM x x₀ hs).trans (by simp)

/-- Single-event approximate-DP bound over `n`-record datasets. -/
theorem ApproxDP.event_lower_bound {n : ℕ} {X : Type*} [DecidableEq X]
    {M : (Fin n → X) → Measure β} {ε δ : ℝ} (hM : ApproxDP M HammingAdj ε δ) (hδ : 0 ≤ δ)
    (x x₀ : Fin n → X) {s : Set β} (hs : MeasurableSet s) :
    M x s ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * M x₀ s +
      ENNReal.ofReal ((∑ j ∈ Finset.range n, Real.exp ((j : ℝ) * ε)) * δ) :=
  hM.group_privacy_hamming hδ n x x₀
    (by simpa [HammingDist] using hammingDist_le_card_fintype (x := x) (y := x₀)) s hs

/-- Single-event averaged approximate-DP bound for a random sample `S ~ ρ`. -/
theorem ApproxDP.event_lower_bound_avg {n : ℕ} {X : Type*} [DecidableEq X]
    [MeasurableSpace (Fin n → X)] {M : (Fin n → X) → Measure β}
    {ε δ : ℝ} (hM : ApproxDP M HammingAdj ε δ) (hδ : 0 ≤ δ)
    (ρ : Measure (Fin n → X)) [IsProbabilityMeasure ρ]
    (x₀ : Fin n → X) {s : Set β} (hs : MeasurableSet s) :
    ∫⁻ x, M x s ∂ρ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) * M x₀ s +
      ENNReal.ofReal ((∑ j ∈ Finset.range n, Real.exp ((j : ℝ) * ε)) * δ) :=
  (lintegral_mono fun x => ApproxDP.event_lower_bound hM hδ x x₀ hs).trans (by simp)

end PackingLowerBounds

/-! ### Measure-Theoretic TV, Pinsker's Inequality, Le Cam, and Pure-DP → KL -/

section MeasureInformation

variable {β : Type*} [MeasurableSpace β]

/-- Probability-normalized total variation distance `tvProb μ ν := tvDist μ ν / 2`,
taking values in `[0, 1]` for probability measures (wrapping Mathlib's `[0, 2]`-valued `tvDist`). -/
noncomputable def tvProb (μ ν : Measure β) : ℝ :=
  tvDist μ ν / 2

lemma tvProb_nonneg (μ ν : Measure β) : 0 ≤ tvProb μ ν :=
  div_nonneg tvDist_nonneg (by norm_num)

lemma tvProb_comm (μ ν : Measure β) : tvProb μ ν = tvProb ν μ := by
  unfold tvProb; rw [tvDist_comm]

@[simp]
lemma tvProb_self (μ : Measure β) : tvProb μ μ = 0 := by
  simp [tvProb]

lemma tvProb_triangle (μ ν ξ : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ξ] : tvProb μ ξ ≤ tvProb μ ν + tvProb ν ξ := by
  unfold tvProb
  linarith [tvDist_triangle μ ν ξ]

lemma tvProb_le_one (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvProb μ ν ≤ 1 := by
  unfold tvProb
  have h := tvDist_le_add (μ := μ) (ν := ν)
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at h
  linarith

/-- Event difference bound: for any probability measures `μ, ν` and measurable set `s`,
`|(μ s).toReal - (ν s).toReal| ≤ tvProb μ ν`. -/
theorem abs_sub_le_tvProb (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set β} (hs : MeasurableSet s) :
    |(μ s).toReal - (ν s).toReal| ≤ tvProb μ ν := by
  let f : β → ℝ := fun x => (μ.rnDeriv ν x).toReal
  have hf_int : Integrable f ν := Measure.integrable_toReal_rnDeriv
  have hbound_set : ∀ t : Set β, MeasurableSet t →
      |(μ t).toReal - (ν t).toReal| ≤
        (∫ x in t, |1 - f x| ∂ν) + (μ.singularPart ν t).toReal := by
    intro t ht
    have hadd := congrArg (fun m : Measure β => (m t).toReal) (Measure.rnDeriv_add_singularPart μ ν)
    have hfin1 : ν.withDensity (μ.rnDeriv ν) t ≠ ⊤ := by
      have : ν.withDensity (μ.rnDeriv ν) ≤ μ := Measure.withDensity_rnDeriv_le μ ν
      exact ne_top_of_le_ne_top (measure_ne_top μ t) (this t)
    have hfin2 : μ.singularPart ν t ≠ ⊤ := by
      have : μ.singularPart ν ≤ μ := Measure.singularPart_le μ ν
      exact ne_top_of_le_ne_top (measure_ne_top μ t) (this t)
    rw [FunLike.coe_add, Pi.add_apply, ENNReal.toReal_add hfin1 hfin2] at hadd
    have hwd : (ν.withDensity (μ.rnDeriv ν) t).toReal = ∫ x in t, f x ∂ν := by
      have hof : ENNReal.ofReal (∫ x in t, f x ∂ν) = ν.withDensity (μ.rnDeriv ν) t := by
        rw [withDensity_apply _ ht,
            ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
              (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top μ ν)] with x hx
        exact ENNReal.ofReal_toReal hx.ne
      rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
    have hnu : (ν t).toReal = ∫ _x in t, (1 : ℝ) ∂ν := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    have hdiff : (μ t).toReal - (ν t).toReal =
        (∫ x in t, (f x - 1) ∂ν) + (μ.singularPart ν t).toReal := by
      rw [← hadd, hwd, hnu, integral_sub hf_int.integrableOn (integrableOn_const (measure_ne_top ν t))]
      ring
    rw [hdiff]
    calc
      |(∫ x in t, (f x - 1) ∂ν) + (μ.singularPart ν t).toReal|
        ≤ |∫ x in t, (f x - 1) ∂ν| + |(μ.singularPart ν t).toReal| := abs_add_le _ _
      _ ≤ (∫ x in t, |f x - 1| ∂ν) + (μ.singularPart ν t).toReal := by
          rw [abs_of_nonneg ENNReal.toReal_nonneg]
          gcongr
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - 1)
      _ = (∫ x in t, |1 - f x| ∂ν) + (μ.singularPart ν t).toReal := by
          congr 1
          refine setIntegral_congr_fun ht fun x _ => abs_sub_comm _ _
  have h1 := hbound_set s hs
  have h2 := hbound_set sᶜ hs.compl
  have hcompl_eq : |(μ sᶜ).toReal - (ν sᶜ).toReal| = |(μ s).toReal - (ν s).toReal| := by
    have hm : (μ sᶜ).toReal = 1 - (μ s).toReal := by
      rw [measure_compl hs (measure_ne_top μ s), measure_univ,
          ENNReal.toReal_sub_of_le ((measure_mono (subset_univ s)).trans_eq measure_univ)
            ENNReal.one_ne_top, ENNReal.toReal_one]
    have hn : (ν sᶜ).toReal = 1 - (ν s).toReal := by
      rw [measure_compl hs (measure_ne_top ν s), measure_univ,
          ENNReal.toReal_sub_of_le ((measure_mono (subset_univ s)).trans_eq measure_univ)
            ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [hm, hn, show (1 - (μ s).toReal) - (1 - (ν s).toReal) = -((μ s).toReal - (ν s).toReal) by ring,
        abs_neg]
  rw [hcompl_eq] at h2
  have hint_abs : Integrable (fun x => |1 - f x|) ν := ((integrable_const 1).sub hf_int).abs
  have hint_sum : (∫ x in s, |1 - f x| ∂ν) + (∫ x in sᶜ, |1 - f x| ∂ν) =
      ∫ x, |1 - f x| ∂ν := integral_add_compl hs hint_abs
  have hsing_sum : (μ.singularPart ν s).toReal + (μ.singularPart ν sᶜ).toReal =
      (μ.singularPart ν).real Set.univ := by
    have hfin1 : μ.singularPart ν s ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ne_top μ s) (Measure.singularPart_le μ ν s)
    have hfin2 : μ.singularPart ν sᶜ ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ne_top μ sᶜ) (Measure.singularPart_le μ ν sᶜ)
    rw [← ENNReal.toReal_add hfin1 hfin2, ← measure_union disjoint_compl_right hs.compl,
        Set.union_compl_self, measureReal_def]
  have htv := tvDist_eq_integral_abs_rnDeriv_add_singularPart (μ := μ) (ν := ν)
  unfold tvProb
  linarith

/-- Hahn-decomposition characterization of `tvProb`: on any Hahn decomposition `s` of `(μ, ν)`
between probability measures, `tvProb μ ν = (ν s).toReal - (μ s).toReal`. -/
lemma tvProb_eq_of_isHahnDecomposition (μ ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set β} (h : IsHahnDecomposition μ ν s) :
    tvProb μ ν = (ν s).toReal - (μ s).toReal := by
  have hm : (μ sᶜ).toReal = 1 - (μ s).toReal := by
    rw [measure_compl h.measurableSet (measure_ne_top μ s), measure_univ,
        ENNReal.toReal_sub_of_le ((measure_mono (subset_univ s)).trans_eq measure_univ)
          ENNReal.one_ne_top, ENNReal.toReal_one]
  have hn : (ν sᶜ).toReal = 1 - (ν s).toReal := by
    rw [measure_compl h.measurableSet (measure_ne_top ν s), measure_univ,
        ENNReal.toReal_sub_of_le ((measure_mono (subset_univ s)).trans_eq measure_univ)
          ENNReal.one_ne_top, ENNReal.toReal_one]
  have htv := h.tvDist_eq
  simp only [measureReal_def] at htv
  unfold tvProb
  linarith

/-- **Data-processing inequality for `tvProb`**: pushforward by a measurable map `f` cannot
increase total variation distance between probability measures. -/
theorem tvProb_map_le {γ : Type*} [MeasurableSpace γ]
    (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : β → γ} (hf : Measurable f) :
    tvProb (μ.map f) (ν.map f) ≤ tvProb μ ν := by
  have : IsProbabilityMeasure (μ.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (ν.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition (μ.map f) (ν.map f)
  rw [tvProb_eq_of_isHahnDecomposition (μ.map f) (ν.map f) hs,
      Measure.map_apply hf hs.measurableSet, Measure.map_apply hf hs.measurableSet]
  calc
    (ν (f ⁻¹' s)).toReal - (μ (f ⁻¹' s)).toReal
      ≤ |(μ (f ⁻¹' s)).toReal - (ν (f ⁻¹' s)).toReal| := by
          rw [abs_sub_comm]; exact le_abs_self _
    _ ≤ tvProb μ ν := abs_sub_le_tvProb μ ν (hf hs.measurableSet)

/-- Randomized-test difference bound: for any measurable `φ : β → [0, 1]`,
`|∫ x, φ x ∂μ - ∫ x, φ x ∂ν| ≤ tvProb μ ν`. -/
theorem abs_integral_sub_le_tvProb (μ ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : β → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
    |∫ x, φ x ∂μ - ∫ x, φ x ∂ν| ≤ tvProb μ ν := by
  have honeside : ∀ (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      ∫ x, φ x ∂P - ∫ x, φ x ∂Q ≤ tvProb P Q := by
    intro P Q _ _
    have hdp : ∀ s, MeasurableSet s → P s ≤ ENNReal.ofReal (Real.exp 0) * Q s + ENNReal.ofReal (tvProb P Q) := by
      intro s hs
      have htv := (le_abs_self _).trans (abs_sub_le_tvProb P Q hs)
      have hreal : (P s).toReal ≤ Real.exp 0 * (Q s).toReal + tvProb P Q := by
        rw [Real.exp_zero, one_mul]; linarith
      have hof := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_toReal (measure_ne_top P s),
          ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg 0) ENNReal.toReal_nonneg) (tvProb_nonneg P Q),
          ENNReal.ofReal_mul (Real.exp_nonneg 0),
          ENNReal.ofReal_toReal (measure_ne_top Q s)] at hof
      exact hof
    have hint := integral_le_of_approxDP_pair (tvProb_nonneg P Q) hdp hφm hφ0 hφ1
    rw [Real.exp_zero, one_mul] at hint
    linarith
  rw [abs_le]
  constructor
  · have h := honeside ν μ
    rw [tvProb_comm] at h
    linarith
  · exact honeside μ ν

/-- Total variation is unchanged by taking a product with the same probability measure on the
right: `tvProb (μ₁.prod ρ) (ν₁.prod ρ) = tvProb μ₁ ν₁`. -/
theorem tvProb_prod_left {γ : Type*} [MeasurableSpace γ]
    (μ₁ ν₁ : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ρ] :
    tvProb (μ₁.prod ρ) (ν₁.prod ρ) = tvProb μ₁ ν₁ := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := exists_isHahnDecomposition (μ₁.prod ρ) (ν₁.prod ρ)
    rw [tvProb_eq_of_isHahnDecomposition (μ₁.prod ρ) (ν₁.prod ρ) hS]
    let fμ : γ → ℝ := fun c => (μ₁ ((fun b => (b, c)) ⁻¹' S)).toReal
    let fν : γ → ℝ := fun c => (ν₁ ((fun b => (b, c)) ⁻¹' S)).toReal
    have hfμ_m : Measurable fμ := (measurable_measure_prodMk_right hS.measurableSet).ennreal_toReal
    have hfν_m : Measurable fν := (measurable_measure_prodMk_right hS.measurableSet).ennreal_toReal
    have hfμ_int : Integrable fμ ρ :=
      Integrable.of_bound hfμ_m.aestronglyMeasurable 1 (ae_of_all _ fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one |>.trans_eq ENNReal.toReal_one)
    have hfν_int : Integrable fν ρ :=
      Integrable.of_bound hfν_m.aestronglyMeasurable 1 (ae_of_all _ fun c => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one |>.trans_eq ENNReal.toReal_one)
    have hprod_toReal : ∀ (P : Measure β) [IsProbabilityMeasure P],
        ((P.prod ρ) S).toReal = ∫ c, (P ((fun b => (b, c)) ⁻¹' S)).toReal ∂ρ := by
      intro P _
      have hfm : Measurable (fun c => (P ((fun b => (b, c)) ⁻¹' S)).toReal) :=
        (measurable_measure_prodMk_right hS.measurableSet).ennreal_toReal
      have hfi : Integrable (fun c => (P ((fun b => (b, c)) ⁻¹' S)).toReal) ρ :=
        Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun c => by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one |>.trans_eq ENNReal.toReal_one)
      have hof : ENNReal.ofReal (∫ c, (P ((fun b => (b, c)) ⁻¹' S)).toReal ∂ρ) = (P.prod ρ) S := by
        rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun _ => ENNReal.toReal_nonneg),
            Measure.prod_apply_symm hS.measurableSet]
        refine lintegral_congr fun c => ENNReal.ofReal_toReal (measure_ne_top P _)
      rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
    rw [hprod_toReal ν₁, hprod_toReal μ₁, ← integral_sub hfν_int hfμ_int]
    calc
      ∫ c, (fν c - fμ c) ∂ρ ≤ ∫ _c, tvProb μ₁ ν₁ ∂ρ := by
        refine integral_mono (hfν_int.sub hfμ_int) (integrable_const _) fun c => ?_
        have hsec : MeasurableSet ((fun b => (b, c)) ⁻¹' S) := measurable_prodMk_right hS.measurableSet
        have hle := abs_sub_le_tvProb μ₁ ν₁ hsec
        rw [abs_sub_comm] at hle
        exact (le_abs_self _).trans hle
      _ = tvProb μ₁ ν₁ := by simp
  · have h := tvProb_map_le (μ₁.prod ρ) (ν₁.prod ρ) measurable_fst
    simpa [Measure.map_fst_prod] using h

/-- Total variation is unchanged by taking a product with the same probability measure on the
left: `tvProb (ρ.prod μ₂) (ρ.prod ν₂) = tvProb μ₂ ν₂`. -/
theorem tvProb_prod_right {γ : Type*} [MeasurableSpace γ]
    (ρ : Measure β) (μ₂ ν₂ : Measure γ)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    tvProb (ρ.prod μ₂) (ρ.prod ν₂) = tvProb μ₂ ν₂ := by
  have h1 : tvProb (ρ.prod μ₂) (ρ.prod ν₂) ≤ tvProb (μ₂.prod ρ) (ν₂.prod ρ) := by
    have h := tvProb_map_le (μ₂.prod ρ) (ν₂.prod ρ) measurable_swap
    simpa [Measure.prod_swap] using h
  have h2 : tvProb (μ₂.prod ρ) (ν₂.prod ρ) ≤ tvProb (ρ.prod μ₂) (ρ.prod ν₂) := by
    have h := tvProb_map_le (ρ.prod μ₂) (ρ.prod ν₂) measurable_swap
    simpa [Measure.prod_swap] using h
  rw [le_antisymm h1 h2, tvProb_prod_left]

/-- **TV subadditivity over 2-products**:
`tvProb (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ tvProb μ₁ ν₁ + tvProb μ₂ ν₂`. -/
theorem tvProb_prod_le_add {γ : Type*} [MeasurableSpace γ]
    (μ₁ ν₁ : Measure β) (μ₂ ν₂ : Measure γ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    tvProb (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ tvProb μ₁ ν₁ + tvProb μ₂ ν₂ := by
  calc
    tvProb (μ₁.prod μ₂) (ν₁.prod ν₂)
      ≤ tvProb (μ₁.prod μ₂) (ν₁.prod μ₂) + tvProb (ν₁.prod μ₂) (ν₁.prod ν₂) :=
        tvProb_triangle _ _ _
    _ = tvProb μ₁ ν₁ + tvProb μ₂ ν₂ := by rw [tvProb_prod_left, tvProb_prod_right]

/-- **TV subadditivity over `Fin k` product measures (`Measure.pi`)**:
`tvProb (Measure.pi μ) (Measure.pi ν) ≤ ∑ j : Fin k, tvProb (μ j) (ν j)`. -/
theorem tvProb_pi_le_sum {k : ℕ} {γ : Fin k → Type*} [∀ j, MeasurableSpace (γ j)]
    (μ ν : ∀ j : Fin k, Measure (γ j))
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)] :
    tvProb (Measure.pi μ) (Measure.pi ν) ≤ ∑ j : Fin k, tvProb (μ j) (ν j) := by
  induction k with
  | zero =>
    have heq : μ = ν := funext fun j => j.elim0
    simp [heq]
  | succ k ih =>
    let μ' : ∀ j : Fin k, Measure (γ (Fin.succAbove 0 j)) := fun j => μ (Fin.succAbove 0 j)
    let ν' : ∀ j : Fin k, Measure (γ (Fin.succAbove 0 j)) := fun j => ν (Fin.succAbove 0 j)
    have hmp_μ := measurePreserving_piFinSuccAbove μ 0
    have hmp_ν := measurePreserving_piFinSuccAbove ν 0
    have hmap_eq : ∀ (P : ∀ j : Fin (k + 1), Measure (γ j)) [∀ j, IsProbabilityMeasure (P j)],
        ((P 0).prod (Measure.pi fun j : Fin k => P (Fin.succAbove 0 j))).map
          (MeasurableEquiv.piFinSuccAbove γ 0).symm = Measure.pi P := by
      intro P _
      have hmp := measurePreserving_piFinSuccAbove P 0
      rw [← hmp.map_eq, Measure.map_map (MeasurableEquiv.piFinSuccAbove γ 0).symm.measurable
        (MeasurableEquiv.piFinSuccAbove γ 0).measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id]
    calc
      tvProb (Measure.pi μ) (Measure.pi ν)
        = tvProb (((μ 0).prod (Measure.pi μ')).map (MeasurableEquiv.piFinSuccAbove γ 0).symm)
            (((ν 0).prod (Measure.pi ν')).map (MeasurableEquiv.piFinSuccAbove γ 0).symm) := by
            rw [hmap_eq μ, hmap_eq ν]
      _ ≤ tvProb ((μ 0).prod (Measure.pi μ')) ((ν 0).prod (Measure.pi ν')) :=
            tvProb_map_le _ _ (MeasurableEquiv.piFinSuccAbove γ 0).symm.measurable
      _ ≤ tvProb (μ 0) (ν 0) + tvProb (Measure.pi μ') (Measure.pi ν') :=
            tvProb_prod_le_add _ _ _ _
      _ ≤ tvProb (μ 0) (ν 0) + ∑ j : Fin k, tvProb (μ' j) (ν' j) := by
            gcongr; exact ih μ' ν'
      _ = ∑ j : Fin (k + 1), tvProb (μ j) (ν j) := by
            rw [Fin.sum_univ_succ]
            congr 1

/-- **KL product tensorization (2-product)**:
for probability measures `μ₁, ν₁, μ₂, ν₂`,
`klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = klDiv μ₁ ν₁ + klDiv μ₂ ν₂`. -/
theorem klDiv_prod_eq_add {γ : Type*} [MeasurableSpace γ]
    (μ₁ ν₁ : Measure β) (μ₂ ν₂ : Measure γ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = klDiv μ₁ ν₁ + klDiv μ₂ ν₂ := by
  have hswap : klDiv (μ₁.prod μ₂) (μ₁.prod ν₂) = klDiv (μ₂.prod μ₁) (ν₂.prod μ₁) := by
    apply le_antisymm
    · have h := klDiv_map_le (μ₂.prod μ₁) (ν₂.prod μ₁) (g := Prod.swap) measurable_swap
      simpa [Measure.prod_swap] using h
    · have h := klDiv_map_le (μ₁.prod μ₂) (μ₁.prod ν₂) (g := Prod.swap) measurable_swap
      simpa [Measure.prod_swap] using h
  calc
    klDiv (μ₁.prod μ₂) (ν₁.prod ν₂)
      = klDiv (μ₁.compProd (Kernel.const β μ₂)) (ν₁.compProd (Kernel.const β ν₂)) := by
          rw [Measure.compProd_const, Measure.compProd_const]
    _ = klDiv μ₁ ν₁ + klDiv (μ₁.compProd (Kernel.const β μ₂)) (μ₁.compProd (Kernel.const β ν₂)) :=
          klDiv_compProd_eq_add μ₁ ν₁ (Kernel.const β μ₂) (Kernel.const β ν₂)
    _ = klDiv μ₁ ν₁ + klDiv (μ₁.prod μ₂) (μ₁.prod ν₂) := by
          rw [Measure.compProd_const, Measure.compProd_const]
    _ = klDiv μ₁ ν₁ + klDiv (μ₂.prod μ₁) (ν₂.prod μ₁) := by rw [hswap]
    _ = klDiv μ₁ ν₁ + klDiv (μ₂.compProd (Kernel.const γ μ₁)) (ν₂.compProd (Kernel.const γ μ₁)) := by
          rw [Measure.compProd_const, Measure.compProd_const]
    _ = klDiv μ₁ ν₁ + klDiv μ₂ ν₂ := by rw [klDiv_compProd_left]

/-- **KL product tensorization (`Fin k`-indexed `Measure.pi`)**:
for `Fin k`-indexed probability measures `μ, ν`,
`klDiv (Measure.pi μ) (Measure.pi ν) = ∑ j : Fin k, klDiv (μ j) (ν j)`. -/
theorem klDiv_pi_eq_sum {k : ℕ} {γ : Fin k → Type*} [∀ j, MeasurableSpace (γ j)]
    (μ ν : ∀ j : Fin k, Measure (γ j))
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ j : Fin k, klDiv (μ j) (ν j) := by
  induction k with
  | zero =>
    have heq : μ = ν := funext fun j => j.elim0
    simp [heq]
  | succ k ih =>
    let μ' : ∀ j : Fin k, Measure (γ (Fin.succAbove 0 j)) := fun j => μ (Fin.succAbove 0 j)
    let ν' : ∀ j : Fin k, Measure (γ (Fin.succAbove 0 j)) := fun j => ν (Fin.succAbove 0 j)
    have hkl_eq : klDiv (Measure.pi μ) (Measure.pi ν) =
        klDiv ((μ 0).prod (Measure.pi μ')) ((ν 0).prod (Measure.pi ν')) := by
      have hmp_μ := measurePreserving_piFinSuccAbove μ 0
      have hmp_ν := measurePreserving_piFinSuccAbove ν 0
      apply le_antisymm
      · have h := klDiv_map_le ((μ 0).prod (Measure.pi μ')) ((ν 0).prod (Measure.pi ν'))
          (MeasurableEquiv.piFinSuccAbove γ 0).symm.measurable
        have h1 : ((μ 0).prod (Measure.pi μ')).map (MeasurableEquiv.piFinSuccAbove γ 0).symm =
            Measure.pi μ := by
          rw [← hmp_μ.map_eq, Measure.map_map (MeasurableEquiv.piFinSuccAbove γ 0).symm.measurable
            (MeasurableEquiv.piFinSuccAbove γ 0).measurable,
            MeasurableEquiv.symm_comp_self, Measure.map_id]
        have h2 : ((ν 0).prod (Measure.pi ν')).map (MeasurableEquiv.piFinSuccAbove γ 0).symm =
            Measure.pi ν := by
          rw [← hmp_ν.map_eq, Measure.map_map (MeasurableEquiv.piFinSuccAbove γ 0).symm.measurable
            (MeasurableEquiv.piFinSuccAbove γ 0).measurable,
            MeasurableEquiv.symm_comp_self, Measure.map_id]
        rwa [h1, h2] at h
      · have h := klDiv_map_le (Measure.pi μ) (Measure.pi ν)
          (MeasurableEquiv.piFinSuccAbove γ 0).measurable
        rwa [hmp_μ.map_eq, hmp_ν.map_eq] at h
    rw [hkl_eq, klDiv_prod_eq_add, ih μ' ν', Fin.sum_univ_succ]
    congr 1

/-- **Csiszár–Kullback–Kemperman elementary inequality**:
for all `x ≥ 0`, `3 * (x - 1)^2 ≤ (2 * x + 4) * klFun x`. -/
lemma three_mul_sq_le_klFun {x : ℝ} (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 ≤ (2 * x + 4) * klFun x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [klFun_zero]; norm_num
  let g : ℝ → ℝ := fun t => (2 * t + 4) * klFun t - 3 * (t - 1) ^ 2
  let g' : ℝ → ℝ := fun t => (4 * t + 4) * Real.log t - 8 * (t - 1)
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have hne : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun s => 2 * s + 4) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const 4
    have h2 : HasDerivAt klFun (Real.log t) t := hasDerivAt_klFun hne
    have h3 : HasDerivAt (fun s => 3 * (s - 1) ^ 2) (6 * (t - 1)) t := by
      have hsub : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have hp : HasDerivAt (fun s => (s - 1) * (s - 1)) (1 * (t - 1) + (t - 1) * 1) t :=
        hsub.mul hsub
      have hp2 : HasDerivAt (fun s => (s - 1) ^ 2) (2 * (t - 1)) t := by
        simpa [sq, two_mul] using hp
      have hmul := hp2.const_mul 3
      convert hmul using 1
      ring
    convert (h1.mul h2).sub h3 using 1
    simp only [g', klFun_apply]
    ring
  have hg'_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g' (4 * (Real.log t + t⁻¹ - 1)) t := by
    intro t ht
    have hne : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun s => 4 * s + 4) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul 4).add_const 4
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log hne
    have h3 : HasDerivAt (fun s => 8 * (s - 1)) 8 t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul 8
    convert (h1.mul h2).sub h3 using 1
    field_simp [hne]
    ring
  have hg'_mono : MonotoneOn g' (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun t ht => (hg'_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_pos : 0 < t := interior_subset ht
      rw [(hg'_deriv t ht_pos).deriv]
      have hlog : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
      rw [Real.log_inv] at hlog
      linarith
  have hg'_1 : g' 1 = 0 := by simp [g']
  have hg_1 : g 1 = 0 := by simp [g, klFun_one]
  suffices hge : 0 ≤ g x by dsimp [g] at hge; linarith
  rcases le_total x 1 with hx1 | h1x
  · -- On (0, 1], g' ≤ 0 so g is antitone on Ioc 0 1, hence g x ≥ g 1 = 0
    have hanti : AntitoneOn g (Ioc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
      · exact fun t ht => (hg_deriv t ht.1).continuousAt.continuousWithinAt
      · exact fun t ht =>
          (hg_deriv t (interior_subset ht).1).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem : t ∈ Ioc (0 : ℝ) 1 := interior_subset ht
        rw [(hg_deriv t hmem.1).deriv, ← hg'_1]
        exact hg'_mono hmem.1 zero_lt_one hmem.2
    rw [← hg_1]
    exact hanti ⟨hx_pos, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  · -- On [1, ∞), g' ≥ 0 so g is monotone on Ici 1, hence g x ≥ g 1 = 0
    have hmono : MonotoneOn g (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · exact fun t ht => (hg_deriv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
      · exact fun t ht =>
          (hg_deriv t (lt_of_lt_of_le zero_lt_one (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem : (1 : ℝ) ≤ t := interior_subset ht
        rw [(hg_deriv t (lt_of_lt_of_le zero_lt_one hmem)).deriv, ← hg'_1]
        exact hg'_mono zero_lt_one (lt_of_lt_of_le zero_lt_one hmem) hmem
    rw [← hg_1]
    exact hmono le_rfl h1x h1x

/-- Pointwise AM-GM linearization of `three_mul_sq_le_klFun`:
for all `x ≥ 0` and `t > 0`, `|1 - x| ≤ (t / 2) * klFun x + (1 / (2 * t)) * ((2 * x + 4) / 3)`. -/
private lemma abs_one_sub_le_linear_klFun {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    |1 - x| ≤ (t / 2) * klFun x + (1 / (2 * t)) * ((2 * x + 4) / 3) := by
  have hck := three_mul_sq_le_klFun hx
  have hA : 0 ≤ klFun x := klFun_nonneg hx
  have hB : 0 ≤ (2 * x + 4) / 3 := by linarith
  have hprod : |1 - x| ^ 2 ≤ klFun x * ((2 * x + 4) / 3) := by
    rw [sq_abs]
    have h1 : (1 - x) ^ 2 = (x - 1) ^ 2 := by ring
    rw [h1]
    linarith
  have hrhs_nn : 0 ≤ (t / 2) * klFun x + (1 / (2 * t)) * ((2 * x + 4) / 3) := by positivity
  have hsq : |1 - x| ^ 2 ≤ ((t / 2) * klFun x + (1 / (2 * t)) * ((2 * x + 4) / 3)) ^ 2 := by
    have hdiff : 0 ≤ ((t / 2) * klFun x - (1 / (2 * t)) * ((2 * x + 4) / 3)) ^ 2 := sq_nonneg _
    have hid :
        ((t / 2) * klFun x + (1 / (2 * t)) * ((2 * x + 4) / 3)) ^ 2 -
          ((t / 2) * klFun x - (1 / (2 * t)) * ((2 * x + 4) / 3)) ^ 2 =
          klFun x * ((2 * x + 4) / 3) := by
      field_simp [ht.ne']
      ring
    linarith
  nlinarith [abs_nonneg (1 - x)]

/-- **Measure-Theoretic Pinsker's Inequality (Real Form)**:
for any probability measures `μ, ν` with `klDiv μ ν ≠ ∞`,
`2 * (tvProb μ ν) ^ 2 ≤ (klDiv μ ν).toReal`. -/
theorem pinsker_inequality_real (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ⊤) :
    2 * (tvProb μ ν) ^ 2 ≤ (klDiv μ ν).toReal := by
  obtain ⟨hμν, hint_llr⟩ := klDiv_ne_top_iff.mp hkl
  have hint_kl : Integrable (fun x => klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hμν).mpr hint_llr
  have hint_rn : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have h_rn_int : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = 1 := by
    have h := Measure.integral_toReal_rnDeriv hμν
    simpa [measureReal_def] using h
  have htv_eq : tvDist μ ν = ∫ x, |1 - (μ.rnDeriv ν x).toReal| ∂ν :=
    tvDist_eq_integral_abs_rnDeriv_of_ac hμν
  have hkl_eq : (klDiv μ ν).toReal = ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν :=
    toReal_klDiv_eq_integral_klFun hμν
  have hbound : ∀ t : ℝ, 0 < t → tvDist μ ν ≤ (t / 2) * (klDiv μ ν).toReal + 1 / t := by
    intro t ht
    rw [htv_eq]
    have hint_lhs : Integrable (fun x => |1 - (μ.rnDeriv ν x).toReal|) ν :=
      ((integrable_const 1).sub hint_rn).abs
    have hint_part1 : Integrable (fun x => (t / 2) * klFun (μ.rnDeriv ν x).toReal) ν :=
      hint_kl.const_mul (t / 2)
    have hint_lin : Integrable (fun x => 2 * (μ.rnDeriv ν x).toReal + 4) ν :=
      (hint_rn.const_mul 2).add (integrable_const 4)
    have hint_part2 : Integrable (fun x => (1 / (2 * t)) * ((2 * (μ.rnDeriv ν x).toReal + 4) / 3)) ν :=
      (hint_lin.div_const 3).const_mul (1 / (2 * t))
    have hint_rhs : Integrable
        (fun x => (t / 2) * klFun (μ.rnDeriv ν x).toReal +
          (1 / (2 * t)) * ((2 * (μ.rnDeriv ν x).toReal + 4) / 3)) ν :=
      hint_part1.add hint_part2
    calc
      ∫ x, |1 - (μ.rnDeriv ν x).toReal| ∂ν
        ≤ ∫ x, ((t / 2) * klFun (μ.rnDeriv ν x).toReal +
            (1 / (2 * t)) * ((2 * (μ.rnDeriv ν x).toReal + 4) / 3)) ∂ν :=
          integral_mono hint_lhs hint_rhs fun x =>
            abs_one_sub_le_linear_klFun ENNReal.toReal_nonneg ht
      _ = (t / 2) * (∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν) +
            (1 / (2 * t)) * ((2 * (∫ x, (μ.rnDeriv ν x).toReal ∂ν) + 4) / 3) := by
          rw [integral_add hint_part1 hint_part2, integral_const_mul, integral_const_mul,
              integral_div, integral_add (hint_rn.const_mul 2) (integrable_const 4),
              integral_const_mul, integral_const]
          simp
      _ = (t / 2) * (klDiv μ ν).toReal + 1 / t := by
          rw [hkl_eq, h_rn_int]
          field_simp [ht.ne']
          ring
  have hkl_nn : 0 ≤ (klDiv μ ν).toReal := ENNReal.toReal_nonneg
  unfold tvProb
  rcases eq_or_lt_of_le hkl_nn with hkl0 | hkl_pos
  · -- KL = 0 implies tvDist ≤ 1 / t for all t > 0, hence tvDist = 0
    have htv0 : tvDist μ ν ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have ht : 0 < 2 / tvDist μ ν := by positivity
      have hb := hbound (2 / tvDist μ ν) ht
      rw [← hkl0, mul_zero, zero_add] at hb
      have hcalc : 1 / (2 / tvDist μ ν) = tvDist μ ν / 2 := by field_simp
      linarith
    have htv_eq0 : tvDist μ ν = 0 := le_antisymm htv0 tvDist_nonneg
    rw [htv_eq0, ← hkl0]
    norm_num
  · -- KL > 0: optimize at t = √(2 / KL)
    set K : ℝ := (klDiv μ ν).toReal
    set t : ℝ := Real.sqrt (2 / K)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have hb := hbound t ht_pos
    have htsq : t ^ 2 = 2 / K := Real.sq_sqrt (by positivity)
    have hsimp : (t / 2) * K + 1 / t = Real.sqrt (2 * K) := by
      have h1 : (t / 2) * K + 1 / t = (t ^ 2 * K + 2) / (2 * t) := by
        field_simp [ht_pos.ne']
      rw [h1, htsq]
      have h2 : 2 / K * K + 2 = 4 := by field_simp [hkl_pos.ne']; ring
      rw [h2]
      have h3 : (4 : ℝ) / (2 * t) = 2 / t := by ring
      rw [h3]
      have hsq_eq : (2 / t) ^ 2 = 2 * K := by
        rw [div_pow, htsq]
        field_simp [hkl_pos.ne']
      have h2t_nn : 0 ≤ 2 / t := by positivity
      rw [← Real.sqrt_sq h2t_nn, hsq_eq]
    rw [hsimp] at hb
    have hsq : (tvDist μ ν) ^ 2 ≤ 2 * K := by
      have h1 := sq_le_sq' (by linarith [tvDist_nonneg (μ := μ) (ν := ν), Real.sqrt_nonneg (2 * K)]) hb
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * K)] at h1
      exact h1
    linarith

/-- **Measure-Theoretic Pinsker's Inequality (`ℝ≥0∞` Form)** — holds unconditionally for ALL
probability measures (even when `klDiv μ ν = ∞`). -/
theorem pinsker_inequality (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (2 * (tvProb μ ν) ^ 2) ≤ klDiv μ ν := by
  by_cases hkl : klDiv μ ν = ⊤
  · rw [hkl]; exact le_top
  · have h := pinsker_inequality_real μ ν hkl
    calc
      ENNReal.ofReal (2 * (tvProb μ ν) ^ 2) ≤ ENNReal.ofReal (klDiv μ ν).toReal :=
        ENNReal.ofReal_le_ofReal h
      _ = klDiv μ ν := ENNReal.ofReal_toReal hkl

/-- Square-root form of Pinsker's inequality: `tvProb μ ν ≤ √(KL(μ ‖ ν) / 2)`. -/
theorem tvProb_le_sqrt_half_klDiv (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ⊤) :
    tvProb μ ν ≤ Real.sqrt ((klDiv μ ν).toReal / 2) := by
  have h := pinsker_inequality_real μ ν hkl
  have hsq : (tvProb μ ν) ^ 2 ≤ (klDiv μ ν).toReal / 2 := by linarith
  calc
    tvProb μ ν = Real.sqrt ((tvProb μ ν) ^ 2) := (Real.sqrt_sq (tvProb_nonneg μ ν)).symm
    _ ≤ Real.sqrt ((klDiv μ ν).toReal / 2) := Real.sqrt_le_sqrt hsq

/-- **Le Cam's Two-Point Lemma (TV Form)**:
for any two probability measures `P₀, P₁` and any measurable acceptance event `E` for `H₀`,
the sum of Type I and Type II errors is at least `1 - tvProb P₀ P₁`. -/
theorem le_cam_two_point (P₀ P₁ : Measure β) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {E : Set β} (hE : MeasurableSet E) :
    1 - tvProb P₀ P₁ ≤ (P₀ Eᶜ).toReal + (P₁ E).toReal := by
  have hcomp : (P₀ Eᶜ).toReal = 1 - (P₀ E).toReal := by
    rw [measure_compl hE (measure_ne_top P₀ E), measure_univ,
        ENNReal.toReal_sub_of_le ((measure_mono (subset_univ E)).trans_eq measure_univ)
          ENNReal.one_ne_top,
        ENNReal.toReal_one]
  have htv := abs_sub_le_tvProb P₀ P₁ hE
  have hdiff : (P₀ E).toReal - (P₁ E).toReal ≤ tvProb P₀ P₁ := (le_abs_self _).trans htv
  linarith

/-- **Le Cam's Two-Point Lemma (KL / Pinsker Form)**:
`1 - √(KL(P₀ ‖ P₁) / 2) ≤ (P₀ Eᶜ).toReal + (P₁ E).toReal`. -/
theorem le_cam_two_point_kl (P₀ P₁ : Measure β) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hkl : klDiv P₀ P₁ ≠ ⊤) {E : Set β} (hE : MeasurableSet E) :
    1 - Real.sqrt ((klDiv P₀ P₁).toReal / 2) ≤ (P₀ Eᶜ).toReal + (P₁ E).toReal := by
  have h1 := le_cam_two_point P₀ P₁ hE
  have h2 := tvProb_le_sqrt_half_klDiv P₀ P₁ hkl
  linarith

/-- **Le Cam's Two-Point Lemma (Randomized Test Form)**:
for any measurable test `φ : β → [0, 1]` accepting `H₀`, the sum of Type I error
`1 - ∫ φ dP₀` and Type II error `∫ φ dP₁` is at least `1 - tvProb P₀ P₁`. -/
theorem le_cam_two_point_test (P₀ P₁ : Measure β) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {φ : β → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
    1 - tvProb P₀ P₁ ≤ (1 - ∫ x, φ x ∂P₀) + ∫ x, φ x ∂P₁ := by
  have hdiff : ∫ x, φ x ∂P₀ - ∫ x, φ x ∂P₁ ≤ tvProb P₀ P₁ :=
    (le_abs_self _).trans (abs_integral_sub_le_tvProb P₀ P₁ hφm hφ0 hφ1)
  linarith

open scoped Classical in
/-- Measure-theoretic Pearson `χ²`-divergence `χ²(μ ‖ ν) = ∫ ((dμ/dν) - 1)² dν` when `μ ≪ ν`,
and `⊤` otherwise. -/
noncomputable def chiSqDiv (μ ν : Measure β) : ℝ≥0∞ :=
  if μ ≪ ν then
    ∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν
  else ⊤

lemma chiSqDiv_of_not_ac {μ ν : Measure β} (h : ¬ μ ≪ ν) : chiSqDiv μ ν = ⊤ := by
  simp [chiSqDiv, h]

@[simp]
lemma chiSqDiv_self (μ : Measure β) [IsProbabilityMeasure μ] : chiSqDiv μ μ = 0 := by
  simp only [chiSqDiv, Measure.AbsolutelyContinuous.rfl, ↓reduceIte]
  have hae : (fun x => ENNReal.ofReal (((μ.rnDeriv μ x).toReal - 1) ^ 2)) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [μ.rnDeriv_self] with x hx
    simp [hx]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- **Measure-theoretic `KL ≤ χ²`**: for ALL probability measures `μ, ν` (including singular pairs
and infinite divergences), `klDiv μ ν ≤ chiSqDiv μ ν`. -/
theorem klDiv_le_chiSqDiv (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν ≤ chiSqDiv μ ν := by
  by_cases hac : μ ≪ ν
  · rw [klDiv_eq_lintegral_klFun_of_ac hac]
    simp only [chiSqDiv, hac, ↓reduceIte]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    set t : ℝ := (μ.rnDeriv ν x).toReal
    have ht : 0 ≤ t := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le ht with ht0 | ht_pos
    · rw [← ht0]; simp [klFun_zero]
    · unfold klFun
      have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
      have hmul : t * Real.log t ≤ t * (t - 1) := mul_le_mul_of_nonneg_left hlog ht
      nlinarith
  · rw [chiSqDiv_of_not_ac hac]
    exact le_top

/-- Pure-DP implies absolute continuity `M x ≪ M y` on adjacent datasets. -/
lemma PureDP.absolutelyContinuous {α : Type*} {M : α → Measure β} {Adj : α → α → Prop} {ε : ℝ}
    (hM : PureDP M Adj ε) {x y : α} (hxy : Adj x y) : M x ≪ M y := by
  intro s hs
  have h1 : M x s ≤ ENNReal.ofReal (Real.exp ε) * M y s := by
    obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
    calc M x s ≤ M x t := measure_mono hst
      _ ≤ ENNReal.ofReal (Real.exp ε) * M y t := hM x y hxy t htm
      _ = ENNReal.ofReal (Real.exp ε) * M y s := by rw [ht0, hs]
  simp only [hs, mul_zero] at h1
  exact nonpos_iff_eq_zero.mp h1

/-- **Exposed Radon–Nikodym upper bound from `PureDP`**:
for probability-measure outputs, `d(M x)/d(M y) ≤ exp(ε)` `M y`-almost everywhere. -/
theorem PureDP.rnDeriv_le {α : Type*} {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {ε : ℝ} (hM : PureDP M Adj ε) {x y : α} (hxy : Adj x y) :
    ∀ᵐ z ∂(M y), (M x).rnDeriv (M y) z ≤ ENNReal.ofReal (Real.exp ε) := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun s hs _ => ?_
  rw [setLIntegral_const]
  exact (Measure.setLIntegral_rnDeriv_le s).trans (hM x y hxy s hs)

/-- **Exposed Radon–Nikodym lower bound from symmetric `PureDP`**:
if `Adj x y` and `Adj y x`, then `exp(-ε) ≤ d(M x)/d(M y)` `M y`-almost everywhere. -/
theorem PureDP.exp_neg_le_rnDeriv {α : Type*} {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {ε : ℝ} (hM : PureDP M Adj ε)
    {x y : α} (hxy : Adj x y) (hyx : Adj y x) :
    ∀ᵐ z ∂(M y), ENNReal.ofReal (Real.exp (-ε)) ≤ (M x).rnDeriv (M y) z := by
  have hac : M x ≪ M y := hM.absolutelyContinuous hxy
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s hs _ => ?_
  rw [setLIntegral_const, Measure.setLIntegral_rnDeriv hac s]
  have hy := hM y x hyx s hs
  calc
    ENNReal.ofReal (Real.exp (-ε)) * M y s
      ≤ ENNReal.ofReal (Real.exp (-ε)) * (ENNReal.ofReal (Real.exp ε) * M x s) := by gcongr
    _ = (ENNReal.ofReal (Real.exp (-ε)) * ENNReal.ofReal (Real.exp ε)) * M x s := (mul_assoc _ _ _).symm
    _ = M x s := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- **Pure-DP implies linear KL divergence bound**:
if `M` is `ε`-PureDP with probability-measure outputs and `Adj x y`, then
`klDiv (M x) (M y) ≤ ENNReal.ofReal ε`. (This bound is tight for one-directional `Adj`; for
symmetric `Adj`, see the quadratic bounds `klDiv_le_of_pureDP_symm` and
`klDiv_le_half_sq_of_pureDP_symm`.) -/
theorem klDiv_le_of_pureDP {α : Type*} {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {ε : ℝ} (hM : PureDP M Adj ε)
    {x y : α} (hxy : Adj x y) :
    klDiv (M x) (M y) ≤ ENNReal.ofReal ε := by
  have hac : M x ≪ M y := hM.absolutelyContinuous hxy
  have hrn_le : (M x).rnDeriv (M y) ≤ᵐ[M y] fun _ => ENNReal.ofReal (Real.exp ε) :=
    hM.rnDeriv_le hxy
  have hklFun_le : ∀ᵐ z ∂(M y),
      klFun ((M x).rnDeriv (M y) z).toReal ≤
        ε * ((M x).rnDeriv (M y) z).toReal + 1 - ((M x).rnDeriv (M y) z).toReal := by
    filter_upwards [hrn_le, Measure.rnDeriv_lt_top (M x) (M y)] with z hz _
    have htr : ((M x).rnDeriv (M y) z).toReal ≤ Real.exp ε := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
      rwa [ENNReal.toReal_ofReal (Real.exp_nonneg ε)] at h1
    set t : ℝ := ((M x).rnDeriv (M y) z).toReal
    have ht_nn : 0 ≤ t := ENNReal.toReal_nonneg
    unfold klFun
    rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
    · rw [← ht0]; simp
    · have hlog : Real.log t ≤ ε := by
        rw [← Real.log_exp ε]
        exact Real.log_le_log ht_pos htr
      have hmul : t * Real.log t ≤ t * ε := mul_le_mul_of_nonneg_left hlog ht_nn
      linarith
  have hint_rn : Integrable (fun z => ((M x).rnDeriv (M y) z).toReal) (M y) :=
    Measure.integrable_toReal_rnDeriv
  have hint_c : Integrable (fun z => ε * ((M x).rnDeriv (M y) z).toReal) (M y) :=
    hint_rn.const_mul ε
  have hint_c1 : Integrable (fun z => ε * ((M x).rnDeriv (M y) z).toReal + 1) (M y) :=
    hint_c.add (integrable_const 1)
  have hint_kl : Integrable (fun z => klFun ((M x).rnDeriv (M y) z).toReal) (M y) := by
    refine Integrable.mono' hint_c1 ?_ ?_
    · exact stronglyMeasurable_klFun.comp_measurable
        ((Measure.measurable_rnDeriv (M x) (M y)).ennreal_toReal) |>.aestronglyMeasurable
    · filter_upwards [hklFun_le] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
      linarith [ENNReal.toReal_nonneg (a := (M x).rnDeriv (M y) z)]
  have hint_llr : Integrable (llr (M x) (M y)) (M x) :=
    (integrable_klFun_rnDeriv_iff hac).mp hint_kl
  rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hac, hint_llr⟩]
  refine ENNReal.ofReal_le_ofReal ?_
  have h_rn_int : ∫ z, ((M x).rnDeriv (M y) z).toReal ∂(M y) = 1 := by
    have h := Measure.integral_toReal_rnDeriv hac
    simpa [measureReal_def] using h
  have hint_ub :
      Integrable (fun z => ε * ((M x).rnDeriv (M y) z).toReal + 1 -
        ((M x).rnDeriv (M y) z).toReal) (M y) :=
    hint_c1.sub hint_rn
  calc
    ∫ z, klFun ((M x).rnDeriv (M y) z).toReal ∂(M y)
      ≤ ∫ z, (ε * ((M x).rnDeriv (M y) z).toReal + 1 -
          ((M x).rnDeriv (M y) z).toReal) ∂(M y) :=
        integral_mono_ae hint_kl hint_ub hklFun_le
    _ = ε * (∫ z, ((M x).rnDeriv (M y) z).toReal ∂(M y)) + 1 -
          (∫ z, ((M x).rnDeriv (M y) z).toReal ∂(M y)) := by
        rw [integral_sub hint_c1 hint_rn, integral_add hint_c (integrable_const 1),
            integral_const_mul, integral_const]
        simp
    _ = ε := by rw [h_rn_int]; ring

/-- **Bhatia–Davis / symmetric Pure-DP → `χ²`-divergence bound**:
if `M` is `ε`-PureDP with probability-measure outputs and both `Adj x y` and `Adj y x` hold,
then `chiSqDiv (M x) (M y) ≤ ENNReal.ofReal (exp (-ε) * (exp ε - 1)²)` (note that
`exp (-ε) * (exp ε - 1)² = exp ε + exp (-ε) - 2`). -/
theorem chiSqDiv_le_of_pureDP_symm {α : Type*} {M : α → Measure β}
    [∀ x, IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε : ℝ}
    (hM : PureDP M Adj ε) {x y : α} (hxy : Adj x y) (hyx : Adj y x) :
    chiSqDiv (M x) (M y) ≤ ENNReal.ofReal (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) := by
  have hac : M x ≪ M y := hM.absolutelyContinuous hxy
  have hle := hM.rnDeriv_le hxy
  have hge := hM.exp_neg_le_rnDeriv hxy hyx
  simp only [chiSqDiv, hac, ↓reduceIte]
  have h_rn_int : ∫⁻ z, (M x).rnDeriv (M y) z ∂(M y) = 1 := by
    rw [Measure.lintegral_rnDeriv hac, measure_univ]
  have hcoeff_eq : Real.exp (-ε) * (Real.exp ε - 1) ^ 2 = Real.exp ε + Real.exp (-ε) - 2 := by
    have hmul : Real.exp (-ε) * Real.exp ε = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (Real.exp ε - 2) * hmul
  have hae : ∀ᵐ z ∂(M y),
      ENNReal.ofReal ((((M x).rnDeriv (M y) z).toReal - 1) ^ 2) ≤
        ENNReal.ofReal (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) * (M x).rnDeriv (M y) z := by
    filter_upwards [hle, hge, Measure.rnDeriv_lt_top (M x) (M y)] with z hz_le hz_ge htop
    have htr_le : ((M x).rnDeriv (M y) z).toReal ≤ Real.exp ε := by
      simpa [ENNReal.toReal_ofReal (Real.exp_nonneg ε)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hz_le
    have htr_ge : Real.exp (-ε) ≤ ((M x).rnDeriv (M y) z).toReal := by
      simpa [ENNReal.toReal_ofReal (Real.exp_nonneg (-ε))] using
        ENNReal.toReal_mono htop.ne hz_ge
    set t : ℝ := ((M x).rnDeriv (M y) z).toReal
    have hprod_nn : 0 ≤ (Real.exp ε - t) * (t - Real.exp (-ε)) :=
      mul_nonneg (by linarith) (by linarith)
    have hexp_mul : Real.exp ε * Real.exp (-ε) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hineq : (t - 1) ^ 2 ≤ (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) * t := by
      rw [hcoeff_eq]
      nlinarith
    have h1 : ENNReal.ofReal ((t - 1) ^ 2) ≤
        ENNReal.ofReal ((Real.exp (-ε) * (Real.exp ε - 1) ^ 2) * t) :=
      ENNReal.ofReal_le_ofReal hineq
    rwa [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-ε) * (Real.exp ε - 1) ^ 2),
        ENNReal.ofReal_toReal htop.ne] at h1
  calc
    ∫⁻ z, ENNReal.ofReal ((((M x).rnDeriv (M y) z).toReal - 1) ^ 2) ∂(M y)
      ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) *
          (M x).rnDeriv (M y) z ∂(M y) := lintegral_mono_ae hae
    _ = ENNReal.ofReal (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) *
          ∫⁻ z, (M x).rnDeriv (M y) z ∂(M y) :=
        lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)
    _ = ENNReal.ofReal (Real.exp (-ε) * (Real.exp ε - 1) ^ 2) := by rw [h_rn_int, mul_one]

/-- **Sharp symmetric Pure-DP → KL bound**:
if `M` is `ε`-PureDP (`0 ≤ ε`) with probability-measure outputs and BOTH `Adj x y` and `Adj y x`
hold, then `klDiv (M x) (M y) ≤ ENNReal.ofReal (ε * (exp ε - 1) / (exp ε + 1))`
(equals `ε * tanh(ε / 2)`). -/
theorem klDiv_le_of_pureDP_symm {α : Type*} {M : α → Measure β}
    [∀ x, IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε : ℝ}
    (hε : 0 ≤ ε) (hM : PureDP M Adj ε) {x y : α} (hxy : Adj x y) (hyx : Adj y x) :
    klDiv (M x) (M y) ≤ ENNReal.ofReal (ε * (Real.exp ε - 1) / (Real.exp ε + 1)) := by
  have hac : M x ≪ M y := hM.absolutelyContinuous hxy
  have hle := hM.rnDeriv_le hxy
  have hge := hM.exp_neg_le_rnDeriv hxy hyx
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · -- ε = 0: d(M x)/d(M y) = 1 a.e., so KL = 0
    have h0 := klDiv_le_of_pureDP hM hxy
    simpa using h0
  · let a : ℝ := Real.exp (-ε)
    let b : ℝ := Real.exp ε
    have ha_pos : 0 < a := Real.exp_pos (-ε)
    have hb_pos : 0 < b := Real.exp_pos ε
    have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
    have hba_pos : 0 < b - a := by linarith
    have hab_mul : a * b = 1 := by
      dsimp only [a, b]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsec : ∀ t ∈ Icc a b,
        klFun t ≤ ((b - t) / (b - a)) * klFun a + ((t - a) / (b - a)) * klFun b := by
      intro t ht
      have hw1 : 0 ≤ (b - t) / (b - a) := div_nonneg (by linarith [ht.2]) hba_pos.le
      have hw2 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) hba_pos.le
      have hw_sum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by
        field_simp [hba_pos.ne']; ring
      have ht_eq : ((b - t) / (b - a)) * a + ((t - a) / (b - a)) * b = t := by
        field_simp [hba_pos.ne']; ring
      have hconv := convexOn_klFun.2 (show a ∈ Ici (0 : ℝ) from ha_pos.le)
        (show b ∈ Ici (0 : ℝ) from hb_pos.le) hw1 hw2 hw_sum
      simpa [smul_eq_mul, ht_eq] using hconv
    have hklFun_le : ∀ᵐ z ∂(M y),
        klFun ((M x).rnDeriv (M y) z).toReal ≤
          ((b - ((M x).rnDeriv (M y) z).toReal) / (b - a)) * klFun a +
            ((((M x).rnDeriv (M y) z).toReal - a) / (b - a)) * klFun b := by
      filter_upwards [hle, hge, Measure.rnDeriv_lt_top (M x) (M y)] with z hz_le hz_ge htop
      have htr_le : ((M x).rnDeriv (M y) z).toReal ≤ b := by
        simpa [b, ENNReal.toReal_ofReal (Real.exp_nonneg ε)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hz_le
      have htr_ge : a ≤ ((M x).rnDeriv (M y) z).toReal := by
        simpa [a, ENNReal.toReal_ofReal (Real.exp_nonneg (-ε))] using
          ENNReal.toReal_mono htop.ne hz_ge
      exact hsec _ ⟨htr_ge, htr_le⟩
    have hint_rn : Integrable (fun z => ((M x).rnDeriv (M y) z).toReal) (M y) :=
      Measure.integrable_toReal_rnDeriv
    have hint_rhs : Integrable
        (fun z => ((b - ((M x).rnDeriv (M y) z).toReal) / (b - a)) * klFun a +
          ((((M x).rnDeriv (M y) z).toReal - a) / (b - a)) * klFun b) (M y) :=
      (((integrable_const b).sub hint_rn).div_const (b - a)).mul_const (klFun a) |>.add
        (((hint_rn.sub (integrable_const a)).div_const (b - a)).mul_const (klFun b))
    have hint_kl : Integrable (fun z => klFun ((M x).rnDeriv (M y) z).toReal) (M y) := by
      refine Integrable.mono' hint_rhs ?_ ?_
      · exact (stronglyMeasurable_klFun.comp_measurable
          (Measure.measurable_rnDeriv (M x) (M y)).ennreal_toReal).aestronglyMeasurable
      · filter_upwards [hklFun_le] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
        exact hz
    have hint_llr : Integrable (llr (M x) (M y)) (M x) :=
      (integrable_klFun_rnDeriv_iff hac).mp hint_kl
    rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hac, hint_llr⟩]
    refine ENNReal.ofReal_le_ofReal ?_
    have h_rn_int : ∫ z, ((M x).rnDeriv (M y) z).toReal ∂(M y) = 1 := by
      simpa [measureReal_def] using Measure.integral_toReal_rnDeriv hac
    have hkl_a : klFun a = -ε * a + 1 - a := by
      unfold klFun; dsimp only [a]; rw [Real.log_exp]; ring
    have hkl_b : klFun b = ε * b + 1 - b := by
      unfold klFun; dsimp only [b]; rw [Real.log_exp]; ring
    have heval :
        ((b - 1) / (b - a)) * klFun a + ((1 - a) / (b - a)) * klFun b =
          ε * (b - 1) / (b + 1) := by
      rw [hkl_a, hkl_b]
      have ha_eq : a = b⁻¹ := by
        field_simp [hb_pos.ne']; linarith [hab_mul]
      have hb1_gt : 1 < b := Real.one_lt_exp_iff.mpr hε_pos
      have hb1_ne : b + 1 ≠ 0 := by linarith
      have hbm1_ne : b - 1 ≠ 0 := by linarith
      have hba_eq : b - a = (b - 1) * (b + 1) / b := by
        rw [ha_eq]; field_simp [hb_pos.ne']; ring
      rw [hba_eq, ha_eq]
      field_simp [hb_pos.ne', hb1_ne, hbm1_ne]
      ring
    have hint1 : Integrable (fun z => (b - ((M x).rnDeriv (M y) z).toReal) / (b - a) * klFun a) (M y) :=
      (((integrable_const b).sub hint_rn).div_const (b - a)).mul_const (klFun a)
    have hint2 : Integrable (fun z => (((M x).rnDeriv (M y) z).toReal - a) / (b - a) * klFun b) (M y) :=
      ((hint_rn.sub (integrable_const a)).div_const (b - a)).mul_const (klFun b)
    have hsub1 : ∫ z, (b - ((M x).rnDeriv (M y) z).toReal) ∂(M y) = b - 1 := by
      rw [integral_sub (integrable_const b) hint_rn, integral_const, h_rn_int]; simp
    have hsub2 : ∫ z, (((M x).rnDeriv (M y) z).toReal - a) ∂(M y) = 1 - a := by
      rw [integral_sub hint_rn (integrable_const a), integral_const, h_rn_int]; simp
    calc
      ∫ z, klFun ((M x).rnDeriv (M y) z).toReal ∂(M y)
        ≤ ∫ z, (((b - ((M x).rnDeriv (M y) z).toReal) / (b - a)) * klFun a +
            ((((M x).rnDeriv (M y) z).toReal - a) / (b - a)) * klFun b) ∂(M y) :=
          integral_mono_ae hint_kl hint_rhs hklFun_le
      _ = (∫ z, ((b - ((M x).rnDeriv (M y) z).toReal) / (b - a)) * klFun a ∂(M y)) +
            ∫ z, ((((M x).rnDeriv (M y) z).toReal - a) / (b - a)) * klFun b ∂(M y) :=
          integral_add hint1 hint2
      _ = ((b - 1) / (b - a)) * klFun a + ((1 - a) / (b - a)) * klFun b := by
          rw [integral_mul_const, integral_mul_const, integral_div, integral_div, hsub1, hsub2]
      _ = ε * (Real.exp ε - 1) / (Real.exp ε + 1) := heval

/-- Elementary inequality `(exp ε - 1) / (exp ε + 1) ≤ ε / 2` (i.e. `tanh(ε/2) ≤ ε/2`)
for `ε ≥ 0`. -/
private lemma exp_sub_one_div_exp_add_one_le_half {ε : ℝ} (hε : 0 ≤ ε) :
    (Real.exp ε - 1) / (Real.exp ε + 1) ≤ ε / 2 := by
  have hpos : 0 < Real.exp ε + 1 := by positivity
  rw [div_le_iff₀ hpos]
  -- Show h(t) = (t / 2) * (exp t + 1) - (exp t - 1) ≥ 0 for t ≥ 0 via h'(t) ≥ 0 and h''(t) ≥ 0.
  let h : ℝ → ℝ := fun t => (t / 2) * (Real.exp t + 1) - (Real.exp t - 1)
  let h' : ℝ → ℝ := fun t => (1 / 2) * (1 - Real.exp t + t * Real.exp t)
  have hh_deriv : ∀ t, HasDerivAt h (h' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s => Real.exp s + 1) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).add_const 1
    have h3 : HasDerivAt (fun s => Real.exp s - 1) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).sub_const 1
    convert (h1.mul h2).sub h3 using 1
    simp only [h']; ring
  have hh'_deriv : ∀ t, HasDerivAt h' ((t / 2) * Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s => 1 - Real.exp s) (-Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s => s * Real.exp s) (1 * Real.exp t + t * Real.exp t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_exp t)
    convert (h1.add h2).const_mul (1 / 2) using 1
    ring
  have hh'_mono : MonotoneOn h' (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hh'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh'_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hh'_deriv t).deriv]
    have ht0 : 0 ≤ t := interior_subset ht
    positivity
  have hh_mono : MonotoneOn h (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hh_deriv t).deriv]
    have ht0 : 0 ≤ t := interior_subset ht
    have h0 : h' 0 = 0 := by simp [h']
    rw [← h0]
    exact hh'_mono le_rfl ht0 ht0
  have h0 : h 0 = 0 := by simp [h]
  have hge : 0 ≤ h ε := by rw [← h0]; exact hh_mono le_rfl hε hε
  dsimp only [h] at hge
  linarith

/-- **Quadratic symmetric Pure-DP → KL bound**:
under symmetric `ε`-PureDP (`0 ≤ ε`), `klDiv (M x) (M y) ≤ ENNReal.ofReal (ε ^ 2 / 2)`. -/
theorem klDiv_le_half_sq_of_pureDP_symm {α : Type*} {M : α → Measure β}
    [∀ x, IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε : ℝ}
    (hε : 0 ≤ ε) (hM : PureDP M Adj ε) {x y : α} (hxy : Adj x y) (hyx : Adj y x) :
    klDiv (M x) (M y) ≤ ENNReal.ofReal (ε ^ 2 / 2) := by
  refine (klDiv_le_of_pureDP_symm hε hM hxy hyx).trans (ENNReal.ofReal_le_ofReal ?_)
  have h := exp_sub_one_div_exp_add_one_le_half hε
  have hmul := mul_le_mul_of_nonneg_left h hε
  linarith [show ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) =
    ε * (Real.exp ε - 1) / (Real.exp ε + 1) by ring]

/-- **Symmetric (Jeffreys) KL bound from Pure-DP**:
`klDiv (M x) (M y) + klDiv (M y) (M x) ≤ ENNReal.ofReal (ε ^ 2)`. -/
theorem klDiv_symm_le_of_pureDP {α : Type*} {M : α → Measure β}
    [∀ x, IsProbabilityMeasure (M x)] {Adj : α → α → Prop} {ε : ℝ}
    (hε : 0 ≤ ε) (hM : PureDP M Adj ε) {x y : α} (hxy : Adj x y) (hyx : Adj y x) :
    klDiv (M x) (M y) + klDiv (M y) (M x) ≤ ENNReal.ofReal (ε ^ 2) := by
  calc
    klDiv (M x) (M y) + klDiv (M y) (M x)
      ≤ ENNReal.ofReal (ε ^ 2 / 2) + ENNReal.ofReal (ε ^ 2 / 2) :=
        add_le_add (klDiv_le_half_sq_of_pureDP_symm hε hM hxy hyx)
          (klDiv_le_half_sq_of_pureDP_symm hε hM hyx hxy)
    _ = ENNReal.ofReal (ε ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end MeasureInformation

/-! ### Finite-Sum KL, χ², Hellinger, and TV Divergences (Auxiliary Real Sums and `PMF` Bridges) -/

section FiniteDivergences

variable {Ω : Type*} [Fintype Ω]

/-- Auxiliary real-valued finite-sum Kullback–Leibler formula `∑ ω, p ω * log (p ω / q ω)`.

**Caution**: Because Lean sets `x / 0 = 0` and `Real.log 0 = 0`, this auxiliary real sum silently
drops singular terms where `q ω = 0` and `p ω > 0` (and can even be negative for singular pairs).
It agrees with the true KL divergence ONLY under support dominance `∀ ω, q ω = 0 → p ω = 0`.
For a sound `ℝ≥0∞`-valued divergence that returns `⊤` on singular support and bridges directly to
Mathlib's `InformationTheory.klDiv`, use `klDivPMF`. -/
noncomputable def klDivFin (p q : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, p ω * Real.log (p ω / q ω)

/-- Auxiliary real-valued finite-sum Pearson `χ²` formula `∑ ω, (p ω - q ω)^2 / q ω`.

**Caution**: Because Lean sets `x / 0 = 0`, this auxiliary real sum silently drops singular terms
where `q ω = 0` and `p ω ≠ 0`. It agrees with the true `χ²`-divergence ONLY under support dominance
`∀ ω, q ω = 0 → p ω = 0`. For a sound `ℝ≥0∞`-valued divergence that returns `⊤` on singular
support and bridges directly to `chiSqDiv`, use `chiSqPMF`. -/
noncomputable def chiSqFin (p q : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (p ω - q ω) ^ 2 / q ω

/-- Finite-sum squared Hellinger distance `(1 / 2) * ∑ ω, (√(p ω) - √(q ω))^2`. -/
noncomputable def hellingerSqFin (p q : Ω → ℝ) : ℝ :=
  (1 / 2) * ∑ ω : Ω, (Real.sqrt (p ω) - Real.sqrt (q ω)) ^ 2

/-- Finite-sum total variation distance `(1 / 2) * ∑ ω, |p ω - q ω|`. -/
noncomputable def tvFin (p q : Ω → ℝ) : ℝ :=
  (1 / 2) * ∑ ω : Ω, |p ω - q ω|

lemma chiSqFin_nonneg {p q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) : 0 ≤ chiSqFin p q :=
  Finset.sum_nonneg fun ω _ => div_nonneg (sq_nonneg _) (hq ω)

lemma hellingerSqFin_nonneg (p q : Ω → ℝ) : 0 ≤ hellingerSqFin p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma tvFin_nonneg (p q : Ω → ℝ) : 0 ≤ tvFin p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Representation of `klDivFin p q` via `klFun`: `klDivFin p q = ∑ ω, q ω * klFun (p ω / q ω)`,
assuming only support dominance `hac : ∀ ω, q ω = 0 → p ω = 0` (permitting shared zeros). -/
lemma klDivFin_eq_sum_klFun {p q : Ω → ℝ}
    (hp_sum : ∑ ω, p ω = 1) (hq_sum : ∑ ω, q ω = 1)
    (hac : ∀ ω, q ω = 0 → p ω = 0) :
    klDivFin p q = ∑ ω, q ω * klFun (p ω / q ω) := by
  have h1 : ∀ ω, q ω * klFun (p ω / q ω) =
      p ω * Real.log (p ω / q ω) + (q ω - p ω) := by
    intro ω
    by_cases hq0 : q ω = 0
    · simp [hq0, hac ω hq0]
    · unfold klFun
      field_simp [hq0]
      ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hq_sum, hp_sum, sub_self, add_zero]
  rfl

/-- **Gibbs' inequality** for finite distributions under support dominance `hac`. -/
theorem klDivFin_nonneg {p q : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1)
    (hq : ∀ ω, 0 ≤ q ω) (hq_sum : ∑ ω, q ω = 1)
    (hac : ∀ ω, q ω = 0 → p ω = 0) :
    0 ≤ klDivFin p q := by
  rw [klDivFin_eq_sum_klFun hp_sum hq_sum hac]
  exact Finset.sum_nonneg fun ω _ =>
    mul_nonneg (hq ω) (klFun_nonneg (div_nonneg (hp ω) (hq ω)))

/-- **`KL ≤ χ²`** for finite distributions (`log t ≤ t - 1`) under support dominance `hac`. -/
theorem klDivFin_le_chiSqFin {p q : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1)
    (hq : ∀ ω, 0 ≤ q ω) (hq_sum : ∑ ω, q ω = 1)
    (hac : ∀ ω, q ω = 0 → p ω = 0) :
    klDivFin p q ≤ chiSqFin p q := by
  have hpoint : ∀ ω, p ω * Real.log (p ω / q ω) ≤ (p ω - q ω) ^ 2 / q ω + (p ω - q ω) := by
    intro ω
    rcases eq_or_lt_of_le (hq ω) with hq0 | hq_pos
    · have hq0' : q ω = 0 := hq0.symm
      simp [hq0', hac ω hq0']
    · rcases eq_or_lt_of_le (hp ω) with hp0 | hp_pos
      · rw [← hp0]; simp only [zero_mul, zero_sub, neg_sq]
        have hqne : q ω ≠ 0 := hq_pos.ne'
        have : q ω ^ 2 / q ω - q ω = 0 := by field_simp [hqne]; ring
        linarith
      · have hlog : Real.log (p ω / q ω) ≤ p ω / q ω - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
        have hmul : p ω * Real.log (p ω / q ω) ≤ p ω * (p ω / q ω - 1) :=
          mul_le_mul_of_nonneg_left hlog (hp ω)
        have hid : p ω * (p ω / q ω - 1) = (p ω - q ω) ^ 2 / q ω + (p ω - q ω) := by
          field_simp [hq_pos.ne']
          ring
        linarith
  calc
    klDivFin p q = ∑ ω, p ω * Real.log (p ω / q ω) := rfl
    _ ≤ ∑ ω, ((p ω - q ω) ^ 2 / q ω + (p ω - q ω)) := Finset.sum_le_sum fun ω _ => hpoint ω
    _ = chiSqFin p q + (∑ ω, p ω - ∑ ω, q ω) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; rfl
    _ = chiSqFin p q := by rw [hp_sum, hq_sum, sub_self, add_zero]

/-- **Logarithmic `KL ≤ log(1 + χ²)` bound** via Jensen's inequality on `log`,
under support dominance `hac`. -/
theorem klDivFin_le_log_one_add_chiSqFin {p q : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1)
    (hq : ∀ ω, 0 ≤ q ω) (hq_sum : ∑ ω, q ω = 1)
    (hac : ∀ ω, q ω = 0 → p ω = 0) :
    klDivFin p q ≤ Real.log (1 + chiSqFin p q) := by
  have h1chi : ∑ ω, p ω * (p ω / q ω) = 1 + chiSqFin p q := by
    have hterm : ∀ ω, p ω * (p ω / q ω) = (p ω - q ω) ^ 2 / q ω + 2 * p ω - q ω := by
      intro ω
      by_cases hq0 : q ω = 0
      · simp [hq0, hac ω hq0]
      · field_simp [hq0]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hp_sum, hq_sum]
    unfold chiSqFin
    ring
  have hpos_sum : 0 < 1 + chiSqFin p q := by linarith [chiSqFin_nonneg (p := p) hq]
  have hpoint : ∀ ω, p ω * Real.log (p ω / q ω) ≤
      p ω * Real.log (1 + chiSqFin p q) +
        p ω * (p ω / q ω) / (1 + chiSqFin p q) - p ω := by
    intro ω
    rcases eq_or_lt_of_le (hp ω) with hp0 | hp_pos
    · rw [← hp0]; simp
    · have hq_pos : 0 < q ω := by
        rcases eq_or_lt_of_le (hq ω) with hq0 | hq_pos
        · exact absurd (hac ω hq0.symm) hp_pos.ne'
        · exact hq_pos
      have hratio_pos : 0 < (p ω / q ω) / (1 + chiSqFin p q) :=
        div_pos (div_pos hp_pos hq_pos) hpos_sum
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div (div_pos hp_pos hq_pos).ne' hpos_sum.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (hp ω)
      have hrearr :
          p ω * ((p ω / q ω) / (1 + chiSqFin p q) - 1) =
            p ω * (p ω / q ω) / (1 + chiSqFin p q) - p ω := by ring
      linarith
  calc
    klDivFin p q = ∑ ω, p ω * Real.log (p ω / q ω) := rfl
    _ ≤ ∑ ω, (p ω * Real.log (1 + chiSqFin p q) +
          p ω * (p ω / q ω) / (1 + chiSqFin p q) - p ω) :=
        Finset.sum_le_sum fun ω _ => hpoint ω
    _ = (∑ ω, p ω) * Real.log (1 + chiSqFin p q) +
          (∑ ω, p ω * (p ω / q ω)) / (1 + chiSqFin p q) - ∑ ω, p ω := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    _ = Real.log (1 + chiSqFin p q) := by
        rw [hp_sum, h1chi, one_mul, div_self hpos_sum.ne', add_sub_cancel_right]

/-- **`2 * H²(p, q) ≤ KL(p ‖ q)`** (squared Hellinger vs KL divergence)
under support dominance `hac`. -/
theorem two_mul_hellingerSqFin_le_klDivFin {p q : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1)
    (hq : ∀ ω, 0 ≤ q ω) (hq_sum : ∑ ω, q ω = 1)
    (hac : ∀ ω, q ω = 0 → p ω = 0) :
    2 * hellingerSqFin p q ≤ klDivFin p q := by
  have hpoint : ∀ ω, (Real.sqrt (p ω) - Real.sqrt (q ω)) ^ 2 ≤
      p ω * Real.log (p ω / q ω) + (q ω - p ω) := by
    intro ω
    rcases eq_or_lt_of_le (hq ω) with hq0 | hq_pos
    · have hq0' : q ω = 0 := hq0.symm
      simp [hq0', hac ω hq0']
    · rcases eq_or_lt_of_le (hp ω) with hp0 | hp_pos
      · rw [← hp0]
        simp [Real.sq_sqrt hq_pos.le]
      · have hsq_pos : 0 < Real.sqrt (q ω / p ω) := Real.sqrt_pos.mpr (div_pos hq_pos hp_pos)
        have hlog := Real.log_le_sub_one_of_pos hsq_pos
        have hlog_eq : Real.log (Real.sqrt (q ω / p ω)) = -(1 / 2) * Real.log (p ω / q ω) := by
          rw [Real.log_sqrt (div_pos hq_pos hp_pos).le, Real.log_div hq_pos.ne' hp_pos.ne',
              Real.log_div hp_pos.ne' hq_pos.ne']
          ring
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 2 * p ω)
        have hsqrt_mul : p ω * Real.sqrt (q ω / p ω) = Real.sqrt (p ω) * Real.sqrt (q ω) := by
          rw [Real.sqrt_div hq_pos.le]
          have hsp : Real.sqrt (p ω) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          field_simp [hsp]
          exact (Real.sq_sqrt (hp ω)).symm
        have hexpand : (Real.sqrt (p ω) - Real.sqrt (q ω)) ^ 2 =
            p ω - 2 * (Real.sqrt (p ω) * Real.sqrt (q ω)) + q ω := by
          have hsp : Real.sqrt (p ω) ^ 2 = p ω := Real.sq_sqrt (hp ω)
          have hsq : Real.sqrt (q ω) ^ 2 = q ω := Real.sq_sqrt hq_pos.le
          nlinarith
        nlinarith
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpoint ω
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hq_sum, hp_sum, sub_self, add_zero] at hsum
  unfold hellingerSqFin klDivFin
  linarith

/-- **`H²(p, q) ≤ TV(p, q)`** (lower Le Cam–Hellinger inequality). -/
theorem hellingerSqFin_le_tvFin {p q : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω) :
    hellingerSqFin p q ≤ tvFin p q := by
  unfold hellingerSqFin tvFin
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) (by norm_num)
  have hsp : 0 ≤ Real.sqrt (p ω) := Real.sqrt_nonneg _
  have hsq : 0 ≤ Real.sqrt (q ω) := Real.sqrt_nonneg _
  have hdiff : |Real.sqrt (p ω) - Real.sqrt (q ω)| ≤ Real.sqrt (p ω) + Real.sqrt (q ω) := by
    rw [abs_le]; constructor <;> linarith
  have hprod : (Real.sqrt (p ω) - Real.sqrt (q ω)) ^ 2 =
      |Real.sqrt (p ω) - Real.sqrt (q ω)| * |Real.sqrt (p ω) - Real.sqrt (q ω)| := by
    rw [← sq, sq_abs]
  have habs_eq : |p ω - q ω| =
      |Real.sqrt (p ω) - Real.sqrt (q ω)| * (Real.sqrt (p ω) + Real.sqrt (q ω)) := by
    have h1 : p ω - q ω = (Real.sqrt (p ω) - Real.sqrt (q ω)) * (Real.sqrt (p ω) + Real.sqrt (q ω)) := by
      have hp2 : Real.sqrt (p ω) ^ 2 = p ω := Real.sq_sqrt (hp ω)
      have hq2 : Real.sqrt (q ω) ^ 2 = q ω := Real.sq_sqrt (hq ω)
      nlinarith
    rw [h1, abs_mul, abs_of_nonneg (add_nonneg hsp hsq)]
  rw [hprod, habs_eq]
  exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)

/-- **`TV(p, q)² ≤ 2 * H²(p, q)`** (upper Le Cam–Hellinger inequality via Cauchy–Schwarz). -/
theorem tvFin_sq_le_two_mul_hellingerSqFin {p q : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1)
    (hq : ∀ ω, 0 ≤ q ω) (hq_sum : ∑ ω, q ω = 1) :
    (tvFin p q) ^ 2 ≤ 2 * hellingerSqFin p q := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset Ω))
    (f := fun ω => |Real.sqrt (p ω) - Real.sqrt (q ω)|)
    (g := fun ω => Real.sqrt (p ω) + Real.sqrt (q ω))
  have hlhs : ∑ ω : Ω, |Real.sqrt (p ω) - Real.sqrt (q ω)| * (Real.sqrt (p ω) + Real.sqrt (q ω)) =
      2 * tvFin p q := by
    unfold tvFin
    have hterm : ∀ ω, |Real.sqrt (p ω) - Real.sqrt (q ω)| * (Real.sqrt (p ω) + Real.sqrt (q ω)) =
        |p ω - q ω| := by
      intro ω
      have hsp := Real.sqrt_nonneg (p ω)
      have hsq := Real.sqrt_nonneg (q ω)
      have h1 : p ω - q ω = (Real.sqrt (p ω) - Real.sqrt (q ω)) * (Real.sqrt (p ω) + Real.sqrt (q ω)) := by
        have hp2 : Real.sqrt (p ω) ^ 2 = p ω := Real.sq_sqrt (hp ω)
        have hq2 : Real.sqrt (q ω) ^ 2 = q ω := Real.sq_sqrt (hq ω)
        nlinarith
      rw [h1, abs_mul, abs_of_nonneg (add_nonneg hsp hsq)]
    simp_rw [hterm]
    ring
  have hsum2 : ∑ ω : Ω, (Real.sqrt (p ω) + Real.sqrt (q ω)) ^ 2 ≤ 4 := by
    have hterm : ∀ ω, (Real.sqrt (p ω) + Real.sqrt (q ω)) ^ 2 ≤ 2 * p ω + 2 * q ω := by
      intro ω
      have h1 : 0 ≤ (Real.sqrt (p ω) - Real.sqrt (q ω)) ^ 2 := sq_nonneg _
      have hp2 : Real.sqrt (p ω) ^ 2 = p ω := Real.sq_sqrt (hp ω)
      have hq2 : Real.sqrt (q ω) ^ 2 = q ω := Real.sq_sqrt (hq ω)
      nlinarith
    calc
      ∑ ω : Ω, (Real.sqrt (p ω) + Real.sqrt (q ω)) ^ 2
        ≤ ∑ ω : Ω, (2 * p ω + 2 * q ω) := Finset.sum_le_sum fun ω _ => hterm ω
      _ = 2 * ∑ ω, p ω + 2 * ∑ ω, q ω := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 := by rw [hp_sum, hq_sum]; norm_num
  have hsum1 : ∑ ω : Ω, |Real.sqrt (p ω) - Real.sqrt (q ω)| ^ 2 = 2 * hellingerSqFin p q := by
    unfold hellingerSqFin
    simp_rw [sq_abs]
    ring
  rw [hlhs, hsum1] at hcs
  have hH_nn : 0 ≤ 2 * hellingerSqFin p q := mul_nonneg (by norm_num) (hellingerSqFin_nonneg p q)
  have hprod : (2 * hellingerSqFin p q) * (∑ ω : Ω, (Real.sqrt (p ω) + Real.sqrt (q ω)) ^ 2) ≤
      (2 * hellingerSqFin p q) * 4 := mul_le_mul_of_nonneg_left hsum2 hH_nn
  nlinarith

/-- **`TV(p, q)² ≤ χ²(p ‖ q) / 4`** via Cauchy–Schwarz, under support dominance `hac`. -/
theorem tvFin_sq_le_quarter_chiSqFin {p q : Ω → ℝ}
    (hq : ∀ ω, 0 ≤ q ω) (hq_sum : ∑ ω, q ω = 1)
    (hac : ∀ ω, q ω = 0 → p ω = 0) :
    (tvFin p q) ^ 2 ≤ chiSqFin p q / 4 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset Ω))
    (f := fun ω => |p ω - q ω| / Real.sqrt (q ω))
    (g := fun ω => Real.sqrt (q ω))
  have hlhs : ∑ ω : Ω, |p ω - q ω| / Real.sqrt (q ω) * Real.sqrt (q ω) = 2 * tvFin p q := by
    unfold tvFin
    have hterm : ∀ ω, |p ω - q ω| / Real.sqrt (q ω) * Real.sqrt (q ω) = |p ω - q ω| := by
      intro ω
      rcases eq_or_lt_of_le (hq ω) with hq0 | hq_pos
      · have hq0' : q ω = 0 := hq0.symm
        simp [hq0', hac ω hq0']
      · exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hq_pos).ne'
    simp_rw [hterm]
    ring
  have hf2 : ∑ ω : Ω, (|p ω - q ω| / Real.sqrt (q ω)) ^ 2 = chiSqFin p q := by
    unfold chiSqFin
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [div_pow, sq_abs, Real.sq_sqrt (hq ω)]
  have hg2 : ∑ ω : Ω, (Real.sqrt (q ω)) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hq _)]
    exact hq_sum
  rw [hlhs, hf2, hg2, mul_one] at hcs
  linarith

/-- **Finite-Sum Pinsker's Inequality**: `2 * (tvFin p q)^2 ≤ klDivFin p q`,
under support dominance `hac`. -/
theorem tvFin_sq_le_half_klDivFin {p q : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1)
    (hq : ∀ ω, 0 ≤ q ω) (hq_sum : ∑ ω, q ω = 1)
    (hac : ∀ ω, q ω = 0 → p ω = 0) :
    2 * (tvFin p q) ^ 2 ≤ klDivFin p q := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset Ω))
    (f := fun ω => Real.sqrt (q ω * klFun (p ω / q ω)))
    (g := fun ω => Real.sqrt (q ω * ((2 * (p ω / q ω) + 4) / 3)))
  have hterm_ge : ∀ ω, |p ω - q ω| ≤
      Real.sqrt (q ω * klFun (p ω / q ω)) *
        Real.sqrt (q ω * ((2 * (p ω / q ω) + 4) / 3)) := by
    intro ω
    rcases eq_or_lt_of_le (hq ω) with hq0 | hq_pos
    · have hq0' : q ω = 0 := hq0.symm
      simp [hq0', hac ω hq0']
    · have hck := three_mul_sq_le_klFun (div_nonneg (hp ω) hq_pos.le)
      rw [← Real.sqrt_mul (mul_nonneg hq_pos.le (klFun_nonneg (div_nonneg (hp ω) hq_pos.le)))]
      have hsq : |p ω - q ω| ^ 2 ≤
          (q ω * klFun (p ω / q ω)) * (q ω * ((2 * (p ω / q ω) + 4) / 3)) := by
        rw [sq_abs]
        have h1 : (p ω - q ω) ^ 2 = q ω ^ 2 * (p ω / q ω - 1) ^ 2 := by
          field_simp [hq_pos.ne']
        rw [h1]
        have h2 : (p ω / q ω - 1) ^ 2 ≤ klFun (p ω / q ω) * ((2 * (p ω / q ω) + 4) / 3) := by
          linarith
        nlinarith [sq_nonneg (q ω)]
      calc
        |p ω - q ω| = Real.sqrt (|p ω - q ω| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt ((q ω * klFun (p ω / q ω)) * (q ω * ((2 * (p ω / q ω) + 4) / 3))) :=
          Real.sqrt_le_sqrt hsq
  have htv_le : 2 * tvFin p q ≤
      ∑ ω : Ω, Real.sqrt (q ω * klFun (p ω / q ω)) *
        Real.sqrt (q ω * ((2 * (p ω / q ω) + 4) / 3)) := by
    have : 2 * tvFin p q = ∑ ω, |p ω - q ω| := by unfold tvFin; ring
    rw [this]
    exact Finset.sum_le_sum fun ω _ => hterm_ge ω
  have hsum1 : ∑ ω : Ω, (Real.sqrt (q ω * klFun (p ω / q ω))) ^ 2 = klDivFin p q := by
    rw [klDivFin_eq_sum_klFun hp_sum hq_sum hac]
    refine Finset.sum_congr rfl fun ω _ => ?_
    exact Real.sq_sqrt (mul_nonneg (hq ω) (klFun_nonneg (div_nonneg (hp ω) (hq ω))))
  have hsum2 : ∑ ω : Ω, (Real.sqrt (q ω * ((2 * (p ω / q ω) + 4) / 3))) ^ 2 = 2 := by
    have hsq : ∀ ω, (Real.sqrt (q ω * ((2 * (p ω / q ω) + 4) / 3))) ^ 2 =
        (2 * p ω + 4 * q ω) / 3 := by
      intro ω
      rcases eq_or_lt_of_le (hq ω) with hq0 | hq_pos
      · have hq0' : q ω = 0 := hq0.symm
        simp [hq0', hac ω hq0']
      · have hnn : 0 ≤ q ω * ((2 * (p ω / q ω) + 4) / 3) :=
          mul_nonneg hq_pos.le (div_nonneg (by linarith [div_nonneg (hp ω) hq_pos.le]) (by norm_num))
        rw [Real.sq_sqrt hnn]
        field_simp [hq_pos.ne']
    simp_rw [hsq]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hp_sum, hq_sum]
    norm_num
  rw [hsum1, hsum2] at hcs
  have hsq_tv : (2 * tvFin p q) ^ 2 ≤
      (∑ ω : Ω, Real.sqrt (q ω * klFun (p ω / q ω)) *
        Real.sqrt (q ω * ((2 * (p ω / q ω) + 4) / 3))) ^ 2 := by
    have hnn : 0 ≤ 2 * tvFin p q := mul_nonneg (by norm_num) (tvFin_nonneg p q)
    nlinarith
  linarith

/-! #### Sound `ℝ≥0∞`-Valued `PMF` Divergences and Bridges to Measure-Theoretic Divergences -/

open scoped Classical in
/-- Sound `ℝ≥0∞`-valued KL divergence between finite `PMF`s: returns `⊤` whenever there exists
`ω` with `q ω = 0` and `p ω ≠ 0`, and `ENNReal.ofReal (klDivFin p.toReal q.toReal)` otherwise. -/
noncomputable def klDivPMF (p q : PMF Ω) : ℝ≥0∞ :=
  if ∀ ω, q ω = 0 → p ω = 0 then
    ENNReal.ofReal (klDivFin (fun ω => (p ω).toReal) (fun ω => (q ω).toReal))
  else ⊤

open scoped Classical in
/-- Sound `ℝ≥0∞`-valued Pearson `χ²`-divergence between finite `PMF`s: returns `⊤` whenever there
exists `ω` with `q ω = 0` and `p ω ≠ 0`, and `ENNReal.ofReal (chiSqFin p.toReal q.toReal)` otherwise. -/
noncomputable def chiSqPMF (p q : PMF Ω) : ℝ≥0∞ :=
  if ∀ ω, q ω = 0 → p ω = 0 then
    ENNReal.ofReal (chiSqFin (fun ω => (p ω).toReal) (fun ω => (q ω).toReal))
  else ⊤

/-- Total variation distance between finite `PMF`s. -/
noncomputable def tvPMF (p q : PMF Ω) : ℝ :=
  tvFin (fun ω => (p ω).toReal) (fun ω => (q ω).toReal)

/-- Squared Hellinger distance between finite `PMF`s. -/
noncomputable def hellingerSqPMF (p q : PMF Ω) : ℝ :=
  hellingerSqFin (fun ω => (p ω).toReal) (fun ω => (q ω).toReal)

private lemma pmf_sum_toReal (p : PMF Ω) : ∑ ω : Ω, (p ω).toReal = 1 := by
  have h1 := p.tsum_coe
  rw [tsum_fintype] at h1
  have htr := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum (fun ω _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at htr
  exact htr

omit [Fintype Ω] in
private lemma pmf_ac_toReal_iff (p q : PMF Ω) :
    (∀ ω, q ω = 0 → p ω = 0) ↔ (∀ ω, (q ω).toReal = 0 → (p ω).toReal = 0) := by
  constructor
  · intro h ω hq0
    have hq' : q ω = 0 := (ENNReal.toReal_eq_zero_iff _).mp hq0 |>.resolve_right (q.apply_ne_top ω)
    simp [h ω hq']
  · intro h ω hq0
    have hp0 : (p ω).toReal = 0 := h ω (by simp [hq0])
    exact (ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right (p.apply_ne_top ω)

/-- Unconditional `KL ≤ χ²` for ALL finite `PMF`s (including singular pairs, where both are `⊤`). -/
theorem klDivPMF_le_chiSqPMF (p q : PMF Ω) : klDivPMF p q ≤ chiSqPMF p q := by
  by_cases hac : ∀ ω, q ω = 0 → p ω = 0
  · rw [klDivPMF, chiSqPMF, ite_eq_left hac, ite_eq_left hac]
    exact ENNReal.ofReal_le_ofReal (klDivFin_le_chiSqFin
      (fun _ => ENNReal.toReal_nonneg) (pmf_sum_toReal p)
      (fun _ => ENNReal.toReal_nonneg) (pmf_sum_toReal q)
      ((pmf_ac_toReal_iff p q).mp hac))
  · rw [klDivPMF, chiSqPMF, ite_eq_right hac, ite_eq_right hac]

/-- Unconditional finite Pinsker inequality for ALL finite `PMF`s (including singular pairs). -/
theorem two_mul_tvPMF_sq_le_klDivPMF (p q : PMF Ω) :
    ENNReal.ofReal (2 * (tvPMF p q) ^ 2) ≤ klDivPMF p q := by
  by_cases hac : ∀ ω, q ω = 0 → p ω = 0
  · rw [klDivPMF, ite_eq_left hac, tvPMF]
    exact ENNReal.ofReal_le_ofReal (tvFin_sq_le_half_klDivFin
      (fun _ => ENNReal.toReal_nonneg) (pmf_sum_toReal p)
      (fun _ => ENNReal.toReal_nonneg) (pmf_sum_toReal q)
      ((pmf_ac_toReal_iff p q).mp hac))
  · rw [klDivPMF, ite_eq_right hac]; exact le_top

/-- Unconditional `4 * TV² ≤ χ²` for ALL finite `PMF`s (including singular pairs). -/
theorem four_mul_tvPMF_sq_le_chiSqPMF (p q : PMF Ω) :
    ENNReal.ofReal (4 * (tvPMF p q) ^ 2) ≤ chiSqPMF p q := by
  by_cases hac : ∀ ω, q ω = 0 → p ω = 0
  · rw [chiSqPMF, ite_eq_left hac, tvPMF]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := tvFin_sq_le_quarter_chiSqFin (p := fun ω => (p ω).toReal)
      (fun _ => ENNReal.toReal_nonneg) (pmf_sum_toReal q)
      ((pmf_ac_toReal_iff p q).mp hac)
    linarith
  · rw [chiSqPMF, ite_eq_right hac]; exact le_top

/-- Singular-support regression: distinct point masses have `klDivPMF = ⊤`. -/
theorem klDivPMF_pure_ne {a b : Ω} (hne : a ≠ b) :
    klDivPMF (PMF.pure a) (PMF.pure b) = ⊤ := by
  have hnot : ¬ ∀ ω, PMF.pure b ω = 0 → PMF.pure a ω = 0 := by
    intro h
    have h1 := h a (by simp [PMF.pure_apply, hne])
    simp [PMF.pure_apply] at h1
  rw [klDivPMF, ite_eq_right hnot]

/-- Singular-support regression: distinct point masses have `chiSqPMF = ⊤`. -/
theorem chiSqPMF_pure_ne {a b : Ω} (hne : a ≠ b) :
    chiSqPMF (PMF.pure a) (PMF.pure b) = ⊤ := by
  have hnot : ¬ ∀ ω, PMF.pure b ω = 0 → PMF.pure a ω = 0 := by
    intro h
    have h1 := h a (by simp [PMF.pure_apply, hne])
    simp [PMF.pure_apply] at h1
  rw [chiSqPMF, ite_eq_right hnot]

omit [Fintype Ω] in
private lemma pmf_toMeasure_ac_iff [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (p q : PMF Ω) :
    p.toMeasure ≪ q.toMeasure ↔ ∀ ω, q ω = 0 → p ω = 0 := by
  constructor
  · intro h ω hq0
    have hq_s : q.toMeasure {ω} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, hq0]
    have hp_s := h hq_s
    rwa [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete] at hp_s
  · intro h s hs
    rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete] at hs ⊢
    rw [tsum_eq_zero_iff] at hs ⊢
    intro ω
    have hω := hs ω
    by_cases hωs : ω ∈ s
    · simp only [Set.indicator_of_mem hωs] at hω ⊢
      exact h ω hω
    · simp [Set.indicator_of_notMem hωs]

omit [Fintype Ω] in
private lemma pmf_rnDeriv_ae [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (p q : PMF Ω)
    (hac : ∀ ω, q ω = 0 → p ω = 0) :
    (p.toMeasure).rnDeriv q.toMeasure =ᵐ[q.toMeasure] fun ω => p ω / q ω := by
  have hwd : p.toMeasure = q.toMeasure.withDensity (fun ω => p ω / q ω) := by
    ext s hs
    rw [withDensity_apply _ hs, PMF.toMeasure_apply _ hs, ← lintegral_indicator hs,
        lintegral_pmf_toMeasure]
    refine tsum_congr fun ω => ?_
    by_cases hωs : ω ∈ s
    · simp only [Set.indicator_of_mem hωs]
      by_cases hq0 : q ω = 0
      · simp [hq0, hac ω hq0]
      · exact (ENNReal.div_mul_cancel hq0 (q.apply_ne_top ω)).symm
    · simp [Set.indicator_of_notMem hωs]
  rw [hwd]
  exact Measure.rnDeriv_withDensity q.toMeasure Measurable.of_discrete

/-- **Exact bridge from Mathlib `InformationTheory.klDiv` to `klDivPMF`**:
holds unconditionally for ALL finite `PMF`s `p, q` (matching both finite values under support
dominance and `⊤` on singular support). -/
theorem klDiv_pmf_eq_klDivPMF [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (p q : PMF Ω) :
    klDiv p.toMeasure q.toMeasure = klDivPMF p q := by
  by_cases hac : ∀ ω, q ω = 0 → p ω = 0
  · have hμν : p.toMeasure ≪ q.toMeasure := (pmf_toMeasure_ac_iff p q).mpr hac
    have hrn := pmf_rnDeriv_ae p q hac
    rw [klDiv_eq_lintegral_klFun_of_ac hμν, klDivPMF, ite_eq_left hac]
    have hcongr :
        ∫⁻ ω, ENNReal.ofReal (klFun ((p.toMeasure).rnDeriv q.toMeasure ω).toReal) ∂q.toMeasure =
          ∫⁻ ω, ENNReal.ofReal (klFun ((p ω).toReal / (q ω).toReal)) ∂q.toMeasure := by
      refine lintegral_congr_ae (hrn.mono fun ω hω => ?_)
      dsimp only
      rw [hω, ENNReal.toReal_div]
    rw [hcongr, lintegral_pmf_toMeasure, tsum_fintype]
    have hterm : ∀ ω : Ω,
        ENNReal.ofReal (klFun ((p ω).toReal / (q ω).toReal)) * q ω =
          ENNReal.ofReal ((q ω).toReal * klFun ((p ω).toReal / (q ω).toReal)) := by
      intro ω
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (q.apply_ne_top ω), mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ =>
          mul_nonneg ENNReal.toReal_nonneg (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))),
        ← klDivFin_eq_sum_klFun (pmf_sum_toReal p) (pmf_sum_toReal q) ((pmf_ac_toReal_iff p q).mp hac)]
  · have hnot : ¬ p.toMeasure ≪ q.toMeasure := fun h => hac ((pmf_toMeasure_ac_iff p q).mp h)
    rw [klDiv_of_not_ac hnot, klDivPMF, ite_eq_right hac]

/-- **Exact bridge from measure-theoretic `chiSqDiv` to `chiSqPMF`**:
holds unconditionally for ALL finite `PMF`s `p, q` (matching both finite values and `⊤`). -/
theorem chiSqDiv_pmf_eq_chiSqPMF [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (p q : PMF Ω) :
    chiSqDiv p.toMeasure q.toMeasure = chiSqPMF p q := by
  by_cases hac : ∀ ω, q ω = 0 → p ω = 0
  · have hμν : p.toMeasure ≪ q.toMeasure := (pmf_toMeasure_ac_iff p q).mpr hac
    have hrn := pmf_rnDeriv_ae p q hac
    rw [chiSqDiv, ite_eq_left hμν, chiSqPMF, ite_eq_left hac]
    have hcongr :
        ∫⁻ ω, ENNReal.ofReal ((((p.toMeasure).rnDeriv q.toMeasure ω).toReal - 1) ^ 2) ∂q.toMeasure =
          ∫⁻ ω, ENNReal.ofReal (((p ω).toReal / (q ω).toReal - 1) ^ 2) ∂q.toMeasure := by
      refine lintegral_congr_ae (hrn.mono fun ω hω => ?_)
      dsimp only
      rw [hω, ENNReal.toReal_div]
    rw [hcongr, lintegral_pmf_toMeasure, tsum_fintype]
    have hterm : ∀ ω : Ω,
        ENNReal.ofReal (((p ω).toReal / (q ω).toReal - 1) ^ 2) * q ω =
          ENNReal.ofReal (((p ω).toReal - (q ω).toReal) ^ 2 / (q ω).toReal) := by
      intro ω
      by_cases hq0 : q ω = 0
      · simp [hq0, hac ω hq0]
      · have hq_pos : 0 < (q ω).toReal := ENNReal.toReal_pos hq0 (q.apply_ne_top ω)
        have hmul : (q ω).toReal * ((p ω).toReal / (q ω).toReal - 1) ^ 2 =
            ((p ω).toReal - (q ω).toReal) ^ 2 / (q ω).toReal := by
          field_simp [hq_pos.ne']
        rw [← hmul, ENNReal.ofReal_mul hq_pos.le, ENNReal.ofReal_toReal (q.apply_ne_top ω), mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)]
    rfl
  · have hnot : ¬ p.toMeasure ≪ q.toMeasure := fun h => hac ((pmf_toMeasure_ac_iff p q).mp h)
    rw [chiSqDiv_of_not_ac hnot, chiSqPMF, ite_eq_right hac]

/-- **Exact bridge from measure-theoretic `tvProb` to `tvPMF`**:
`tvProb p.toMeasure q.toMeasure = tvPMF p q` for ALL finite `PMF`s `p, q`. -/
theorem tvProb_pmf_eq_tvPMF [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (p q : PMF Ω) :
    tvProb p.toMeasure q.toMeasure = tvPMF p q := by
  classical
  -- Prove both inequalities via the event S = {ω | p ω ≤ q ω}, which is a Hahn decomposition!
  let S : Set Ω := {ω | p ω ≤ q ω}
  have hS_hahn : IsHahnDecomposition p.toMeasure q.toMeasure S := by
    refine ⟨MeasurableSet.of_discrete, ?_, ?_⟩
    · rw [Measure.le_iff]
      intro t ht
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
          PMF.toMeasure_apply _ (ht.inter MeasurableSet.of_discrete),
          PMF.toMeasure_apply _ (ht.inter MeasurableSet.of_discrete)]
      refine tsum_le_tsum fun ω => ?_
      by_cases hω : ω ∈ t ∩ S
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        exact hω.2
      · simp [Set.indicator_of_notMem hω]
    · rw [Measure.le_iff]
      intro t ht
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
          PMF.toMeasure_apply _ (ht.inter MeasurableSet.of_discrete),
          PMF.toMeasure_apply _ (ht.inter MeasurableSet.of_discrete)]
      refine tsum_le_tsum fun ω => ?_
      by_cases hω : ω ∈ t ∩ Sᶜ
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        exact le_of_lt (not_le.mp hω.2)
      · simp [Set.indicator_of_notMem hω]
  have htv_hahn := hS_hahn.tvDist_eq
  have hmeas_sum : ∀ (r : PMF Ω) (T : Set Ω),
      r.toMeasure.real T = ∑ ω : Ω, if ω ∈ T then (r ω).toReal else 0 := by
    intro r T
    rw [measureReal_def, PMF.toMeasure_apply_fintype,
        ENNReal.toReal_sum (fun ω _ => by
          by_cases hω : ω ∈ T
          · simp [Set.indicator_of_mem hω, r.apply_ne_top ω]
          · simp [Set.indicator_of_notMem hω])]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ω ∈ T
    · simp [hω]
    · simp [hω]
  unfold tvProb tvPMF tvFin
  rw [htv_hahn, hmeas_sum q S, hmeas_sum p S, hmeas_sum p Sᶜ, hmeas_sum q Sᶜ,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ ω : Ω,
      ((if ω ∈ S then (q ω).toReal else 0) - (if ω ∈ S then (p ω).toReal else 0)) +
        ((if ω ∈ Sᶜ then (p ω).toReal else 0) - (if ω ∈ Sᶜ then (q ω).toReal else 0)) =
        |(p ω).toReal - (q ω).toReal| := by
    intro ω
    by_cases hω : p ω ≤ q ω
    · have hmem : ω ∈ S := hω
      have hnot : ω ∉ Sᶜ := fun h => h hmem
      have hreal : (p ω).toReal ≤ (q ω).toReal :=
        (ENNReal.toReal_le_toReal (p.apply_ne_top ω) (q.apply_ne_top ω)).mpr hω
      simp only [ite_eq_left hmem, ite_eq_right hnot, sub_self, add_zero]
      rw [abs_of_nonpos (sub_nonpos.mpr hreal)]
      ring
    · have hnot : ω ∉ S := hω
      have hmem : ω ∈ Sᶜ := hω
      have hreal : (q ω).toReal ≤ (p ω).toReal :=
        (ENNReal.toReal_le_toReal (q.apply_ne_top ω) (p.apply_ne_top ω)).mpr (le_of_not_ge hω)
      simp only [ite_eq_right hnot, ite_eq_left hmem, sub_self, zero_add]
      rw [abs_of_nonneg (sub_nonneg.mpr hreal)]
  rw [show (1 / 2 : ℝ) * ∑ ω, |(p ω).toReal - (q ω).toReal| =
      (∑ ω, |(p ω).toReal - (q ω).toReal|) / 2 by ring]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  convert hterm ω

end FiniteDivergences

end DPTheory
