module

public import DPTheory
public import DPTheory.Papers.EuclideanClusteringDP
public import DPTheory.Papers.Paper03_CompFDP
public import DPTheory.Papers.Paper09_MatrixFact
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Normed.Group.Tannery
meta import Lean.Util.CollectAxioms

/-!
# Exact Constant-Factor Optimality in Continual Counting

This file proves the high-privacy minimax leading constants and second-order
separation for both risk metrics. It also gives a counterexample to the uniform second-order statement as printed.
All bounds concern fixed input streams and arbitrary joint transcript laws. Event adjacency
means at most one unit change. The headline results have positive horizon. Coordinates
are indexed from zero. Causality compares laws of entire prefixes by zeroing the suffix.

## Correspondence with the paper

* Preliminaries and spectral proposition. `MaxAtMost` and `AvgAtMost` certify uniform
  upper radii including square integrability. Unbounded-risk mechanisms cannot supply
  either certificate. `minimax` takes the infimum of feasible radii. `risks_bounds` proves
  nonemptiness and boundedness wherever these infima are used. `sharp_sandwich` gives
  (log T − 1)/π ≤ γF ≤ γ₂ ≤ ∑ rₖ² ≤ 1 + (1 + log T)/π. It removes the identity from
  Paper09's Fourier witness using skew symmetry and uses Wallis for the matching upper
  bound. `private_factor_lower` treats the privacy of the actual Gaussian release.
* Information bounds. `score_bound`, `slice_bound`, `sum_slices`, and `box_lower` use a
  likelihood-ratio square and a squared tent prior. `tradeoff_second_moment` integrates
  the hockey-stick profile. `gdp_order_two` specializes it to the Gaussian testing pair.
  At matched privacy μ = √(2ρ) the denominator squared used here is exp(μ²) − 1.
  The symmetric argument below improves that finite-budget constant.
* Symmetric information. `triangular` is four times the paper's h. Integrating a
  reweighted hockey-stick profile gives `triangular_transfer`. The Gaussian testing
  pair defines `exactGDP` directly. `gaussian_triangular_bound` uses six likelihood
  moments and a polynomial majorant to capture the fourth-order cancellation.
  `entropy_tangent` integrates rational supporting lines to obtain the sharp zCDP
  bound `zcdp_pair_bound` via symmetric relative entropy. `symmetric_score` centers
  both variances. `symmetric_box` uses edge weights and their incident averages.
* Arbitrary releases. `integer_lower`, `binary_lower`, `unbiased_lower` and their GDP
  counterparts specialize the score method. `binary_lower_all` handles a remainder block.
  The integer proof lets the prior width diverge. The binary proof packs an integer as
  a run of ones and averages the outputs of each block. Zero diagonal of the witness
  eliminates the unknown within-block increment. No lower bound needs causality.
* Algorithm 1. `root_causal`, `row_moments`, `block_causal`, `block_error`, `block_private`
  and `block_gdp` verify the Gaussian releases, including shorter last blocks.
  `integer_upper` and `binary_upper_all` give simultaneous zCDP and GDP guarantees.
  The latter uses blocks of length 4 floor(√log(μT)/μ) with a possible unused last
  Gaussian coordinate. The printed block length is not required for this bound.
* High-privacy corollary. `integer_leading` and `binary_leading` prove convergence
  to 1/π after multiplying the minimax radius by μ and dividing by log T and
  log(μT), respectively. The model flags select GDP or zCDP, maximum or average,
  and causal or offline. The binary limit allows bias. The integer limit also covers
  the unbiased restriction. `separation_interval` bounds the absolute error of the
  scaled unbiased-minus-unrestricted gap around log log(μT)/(2π) + log(1/μ)/π
  by 363 + μ² log T. This yields the stated second-order law for μ² log T bounded
  under either definition. `gdp_separation_interval` improves this to
  503 + 3000 μ⁴ log T for 0 < μ ≤ 1/10 and log(μT) ≥ 32. The result is uniform
  over both error metrics and both choices of causality.
* Correction to part 2 of the second-order proposition. `secondOrder_counterexample`
  refutes any absolute additive loss under the two printed tests, at arbitrarily large
  T. For L = exp z with z small and positive, L/√log L is large and −log log L is
  unbounded. The zero transcript has radius at most T. The zCDP budget is parametrized
  by ρ = 2u tanh u and C = 4 sinh² u as in the paper. Both
  `repaired_second_order_zcdp` and `repaired_second_order_gdp` prove the lower
  bound with loss 500 for L ≥ exp 1 and the printed ceiling test. The additional
  ratio test is unnecessary. The MaxAtMost case follows by MaxAtMost.avg.
* Fixed budgets and approximate DP. `theta_le`, `lattice_renyi`, `discrete_private` and
  `discrete_count_spec` construct the integer Gaussian encoder and its causal prefix
  postprocessing. `exact_calibration` proves the Gaussian event threshold and
  `Attains.approx` transfers it to the mechanisms. `explicit_crossovers` compares the
  three leading MeanSE expressions. `crossover_decimals` certifies that all three
  printed approximations are slightly below the exact thresholds.
  `finite_factor_comparison` treats the actual zCDP Gaussian factorization costs.
* Integer noise. `integer_exact_gdp` and `integer_exact_zcdp` give the symmetric
  lower bounds for counting. `discrete_sign_release` and `rounded_sign_release`
  prove privacy, unbiasedness and exact coordinate MSE for any square sign matrix,
  hence also for Hadamard matrices. `discrete_gaussian_factor` and
  `rounded_gaussian_factor` prove the variance products converge to 2 and 8/π,
  respectively. These are large-budget limits, not equalities at finite budgets.
  The zCDP limit uses the parameter u tending to infinity with ρ = budget u.
* `SpecAuditWitnesses` contains four negative controls and a strict separation at
  T = 65536. The independent-output obstruction concerns accuracy, since a constant
  transcript is both private and causal. Additional witnesses include
  `strict_fourth_order`, `concrete_binary_crossover` and `concrete_binary_factor`.

## Scope limits

The exact SVD and additive spectral expansions, normalized square-root improvements,
general workload and sine-prior refinements, adaptive interaction, the Sylvester
construction and Hadamard norm identities, binary sharpness constructions,
i.i.d. rigidity, Laplace constructions and asymptotic calibration,
and the sup-norm, GREM and tail results are not formalized. The alternative proofs
above do not use those claims. The imported DPTheory papers supply checked Fourier,
matrix, Gaussian-product, tradeoff and Rényi tensorization lemmas.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal Matrix
noncomputable section
namespace DPTheory.ExactContinualCountingConstants

abbrev Stream (T : ℕ) := Fin T → ℝ
abbrev Bits (T : ℕ) := Fin T → Bool

variable {T : ℕ}

def embed (x : Bits T) : Stream T := fun i => if x i then 1 else 0

def count (x : Bits T) (t : Fin T) : ℝ :=
  ∑ j : Fin T, if j ≤ t then embed x j else 0

def bitAdj (x y : Bits T) : Prop :=
  ∃ j, ∀ i, i ≠ j → x i = y i

/-- All released coordinates up to and including t, jointly. -/
def truncateAt (t : Fin T) (y : Stream T) : Stream T := fun j => if j ≤ t then y j else 0

def Causal {α : Type} (M : (Fin T → α) → Measure (Stream T)) : Prop :=
  ∀ t x y, (∀ j, j ≤ t → x j = y j) →
    (M x).map (truncateAt t) = (M y).map (truncateAt t)

/-- Coordinatewise RMS upper certificate, with integrability to exclude junk integrals. -/
def MaxAtMost {X : Type} (M : X → Measure (Stream T)) (q : X → Stream T) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ x t, Integrable (fun y => (y t - q x t)^2) (M x) ∧
    (∫ y, (y t - q x t)^2 ∂M x) ≤ r^2

def AvgAtMost {X : Type} (M : X → Measure (Stream T)) (q : X → Stream T) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ x, (∀ t, Integrable (fun y => (y t - q x t)^2) (M x)) ∧
    (∑ t, ∫ y, (y t - q x t)^2 ∂M x) ≤ T * r^2

theorem MaxAtMost.avg {X : Type} {M : X → Measure (Stream T)} {q : X → Stream T} {r : ℝ}
    (h : MaxAtMost M q r) : AvgAtMost M q r := by
  refine ⟨h.1, fun x => ⟨fun t => (h.2 x t).1, ?_⟩⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun t _ => (h.2 x t).2)

def silent (T : ℕ) (_ : Bits T) : Measure (Stream T) := Measure.dirac 0

theorem silent_spec (T : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ProbZCDP (silent T) bitAdj ρ ∧ Causal (silent T) ∧ MaxAtMost (silent T) count T := by
  refine ⟨⟨fun _ => by unfold silent; infer_instance, hρ, ?_⟩, fun _ _ _ _ => rfl,
    Nat.cast_nonneg _, fun x t => ⟨by unfold silent; exact integrable_dirac (by simp), ?_⟩⟩
  · intro x y _ r _
    simp [silent, renyiDiv_self]
  · have hb : ∀ j : Fin T, (if j ≤ t then embed x j else 0) ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      unfold embed
      split_ifs <;> norm_num
    have hl : 0 ≤ count x t := Finset.sum_nonneg fun j _ => (hb j).1
    have hu : count x t ≤ T := by
      simpa [count] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hb j).2)
    simpa [silent] using pow_le_pow_left₀ hl hu 2

/-- Parametrization of the zCDP constant in the privacy-constants lemma. -/
def budget (u : ℝ) := 2 * u * tanh u
def sharpC (u : ℝ) := 4 * sinh u ^ 2

def proposed (L C K : ℝ) := (log L / π - log (log L) / (2 * π) - K) / √C

/-- The two printed restrictions in part 2 of the second-order proposition allow
L arbitrarily close to one. No absolute additive loss K makes that statement true. -/
theorem secondOrder_counterexample (K : ℝ) (N : ℕ) :
    ∃ (T : ℕ) (u : ℝ), N < T ∧ 0 < u ∧ 0 < budget u ∧
      let C := sharpC u
      let L := √C * T
      1 < L ∧ 8 * π ≤ L / √(log L) ∧ 2 ≤ ⌈2 * π * √(log L / C)⌉₊ ∧
      ProbZCDP (silent T) bitAdj (budget u) ∧ Causal (silent T) ∧
      MaxAtMost (silent T) count T ∧ AvgAtMost (silent T) count T ∧
      (T : ℝ) < proposed L C K := by
  let z := min (1 / 4096 : ℝ) (exp (-(2 * π) * (K + 4)))
  have hz : 0 < z := lt_min (by norm_num) (exp_pos _)
  have hzsmall : z ≤ 1 / 4096 := min_le_left _ _
  have hlog := Real.log_le_log hz (show z ≤ exp (-(2 * π) * (K + 4)) from min_le_right _ _)
  rw [Real.log_exp] at hlog
  let L := exp z
  have hL : 1 < L := Real.one_lt_exp_iff.mpr hz
  have hL3 : L < 3 := (Real.exp_le_exp.mpr (show z ≤ 1 by linarith)).trans_lt
    (by linarith [Real.exp_one_lt_d9])
  have hs : √z ≤ 1 / 64 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  obtain ⟨T, hT⟩ := exists_nat_gt (max (N : ℝ) (L / √z))
  obtain ⟨hn, ht⟩ := max_lt_iff.mp hT
  have hT0 : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) hn
  let u := arsinh (L / (2 * T))
  have hu : 0 < u := arsinh_pos_iff.mpr (by unfold L; positivity)
  have hb : 0 < budget u := by
    unfold budget
    rw [tanh_eq_sinh_div_cosh]
    exact mul_pos (by positivity) (div_pos (by unfold u; rw [sinh_arsinh]; unfold L; positivity) (cosh_pos _))
  have hc : √(sharpC u) = L / T := by
    unfold sharpC u
    rw [Real.sinh_arsinh, show 4 * (L / (2 * T)) ^ 2 = (L / T) ^ 2 by ring,
      Real.sqrt_sq (by unfold L; positivity)]
  have he : √(sharpC u) * T = L := by rw [hc, div_mul_cancel₀ _ hT0.ne']
  have hp : 0 < √(sharpC u) := hc.symm ▸ div_pos (by linarith) hT0
  obtain ⟨hpriv, hcaus, hmax⟩ := silent_spec T hb.le
  refine ⟨T, u, by exact_mod_cast hn, hu, hb, ?_⟩
  dsimp only
  rw [he]
  refine ⟨hL, ?_, ?_, hpriv, hcaus, hmax, hmax.avg, ?_⟩
  · rw [show log L = z from Real.log_exp _, le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four, Real.sqrt_nonneg z]
  · rw [show log L = z from Real.log_exp _, Real.sqrt_div hz.le]
    have hlt : √(sharpC u) < √z := by
      rw [hc, div_lt_iff₀ hT0, mul_comm]
      exact (div_lt_iff₀ (by positivity)).mp ht
    have hg := Nat.le_ceil (2 * π * (√z / √(sharpC u)))
    have hh : (1 : ℝ) < ↑⌈2 * π * (√z / √(sharpC u))⌉₊ :=
      lt_of_lt_of_le (one_lt_mul_of_lt_of_le (by linarith [Real.pi_gt_three])
        ((one_lt_div hp).mpr hlt).le) hg
    exact_mod_cast hh
  · unfold proposed
    rw [show log L = z from Real.log_exp _, lt_div_iff₀ hp, mul_comm, he]
    have hg : log z / (2 * π) ≤ -(K + 4) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith [div_pos hz Real.pi_pos]

open DPTheory.Paper09

/-- Removing the diagonal of Paper09's Fourier witness recovers the constant π. -/
def skew (T : ℕ) := hilbertWitness T - 1

theorem skew_apply (i j : Fin T) : skew T i j = -skew T j i := by
  by_cases h : i = j
  · subst j; simp [skew, hilbertWitness]
  · simp [skew, hilbertWitness, h, Ne.symm h]
    rw [← neg_sub (i.val : ℝ) j.val, inv_neg, neg_neg]

def energy (x : Stream T) := ∑ i, x i ^ 2

lemma energy_nn (x : Stream T) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pairing (A : Matrix (Fin T) (Fin T) ℝ) (x y : Stream T) :
    ∑ i, ∑ j, y i * A i j * x j = ∑ i, y i * (A *ᵥ x) i := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem skew_energy (x : Stream T) :
    energy (skew T *ᵥ x) ≤ π ^ 2 * energy x := by
  have hc : ∑ i, x i * (skew T *ᵥ x) i = 0 := by
    rw [← pairing]
    apply eq_zero_of_neg_eq
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [skew_apply j i]; ring
  let y := hilbertWitness T *ᵥ x
  have he : energy y = energy (skew T *ᵥ x) + energy x := by
    have hy : y = skew T *ᵥ x + x := by simp [y, skew, Matrix.sub_mulVec]
    rw [hy, ← add_zero (energy _ + _), ← mul_zero (2 : ℝ), ← hc]
    unfold energy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  have h := (hilbertWitness_opNorm_le T).2 y x
  rw [pairing] at h
  change |∑ i, y i * y i| ≤ √(1 + π ^ 2) * √(energy y) * √(energy x) at h
  simp_rw [← sq] at h
  change |energy y| ≤ _ at h
  rw [abs_of_nonneg (energy_nn y), mul_right_comm] at h
  have hr : √(energy y) ≤ √(1 + π ^ 2) * √(energy x) := by
    nlinarith [Real.sq_sqrt (energy_nn y), Real.sqrt_nonneg (energy y),
      show 0 ≤ √(1 + π ^ 2) * √(energy x) by positivity]
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
  rw [Real.sq_sqrt (energy_nn y), mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (energy_nn x)] at hs
  linarith

theorem skew_op (T : ℕ) : OpNormLe (skew T) π := by
  refine ⟨pi_pos.le, fun y x => ?_⟩
  rw [pairing]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (skew T *ᵥ x)
  apply le_of_sq_le_sq _ (by positivity)
  change _ ≤ (π * √(energy y) * √(energy x)) ^ 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (energy_nn y), Real.sq_sqrt (energy_nn x)]
  exact h.trans ((mul_le_mul_of_nonneg_left (skew_energy x) (energy_nn y)).trans_eq (by ring))

theorem skew_pairing_lower (hT : 0 < T) :
    (T : ℝ) * (log (T : ℝ) - 1) ≤ frobInner (prefixSum T) (skew T) := by
  have h := frobInner_lowerToeplitz_hilbertWitness_ge hT (fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  have he : harmonicWeight T (fun _ => 1) = (harmonic T : ℝ) := by
    simp [harmonicWeight, harmonic, one_div]
    exact Fin.sum_univ_eq_sum_range (fun n => ((n : ℝ) + 1)⁻¹) T
  rw [he, show lowerToeplitz T (fun _ => 1) = prefixSum T by rfl] at h
  have hl := (Real.log_le_log (Nat.cast_pos.mpr hT) (Nat.cast_le.mpr (Nat.le_succ T))).trans
    (log_add_one_le_harmonic T)
  have hi : frobInner 1 (prefixSum T) = T := by
    simp only [frobInner, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [prefixSum]
  rw [skew, frobInner_comm, frobInner_sub_left, hi, frobInner_comm]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) T)]

theorem sharp_lower (hT : 0 < T) :
    (log T - 1) / π ≤ gammaF (prefixSum T) := by
  apply le_gammaF
  intro m L R hLR
  have h := abs_frobInner_mul_le_of_opNormLe L R (skew T) (skew_op T)
  rw [hLR] at h
  have hR : frobNorm R ≤ √(T : ℝ) * normOneToTwo R := by
    simpa using frobNorm_le_sqrt_card_mul_normOneToTwo R
  rw [div_le_iff₀ pi_pos]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hT : (0 : ℝ) < T)
  refine (skew_pairing_lower hT).trans ((le_abs_self _).trans (h.trans ?_))
  refine (mul_le_mul_of_nonneg_left hR (mul_nonneg pi_pos.le (frobNorm_nonneg L))).trans_eq ?_
  unfold costFrob
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg T)]
  ring

lemma wallis_identity (n : ℕ) :
    Wallis.W n * (centralBinomCoeff n)^2 * (2 * n + 1) = 1 := by
  induction n with
  | zero => simp [Wallis.W, centralBinomCoeff]
  | succ n ih =>
    rw [Wallis.W_succ, centralBinomCoeff]
    push_cast
    rw [show 2 * ((n : ℝ) + 1) + 1 = 2 * n + 3 by ring]
    field_simp
    linarith

theorem coefficient_bound (n : ℕ) :
    centralBinomCoeff n ^ 2 * π * n ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Wallis.le_W n)
    (show 0 ≤ centralBinomCoeff n ^ 2 * (2 * (n : ℝ) + 1) by positivity)
  rw [← mul_assoc (Wallis.W n), wallis_identity] at h
  field_simp at h
  have hp := mul_nonneg (sq_nonneg (centralBinomCoeff n)) pi_pos.le
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 4 * (n : ℝ) + 4 by positivity)
  linarith

def mass (T : ℕ) := ∑ k ∈ Finset.range T, centralBinomCoeff k ^ 2

theorem mass_pos (hT : 0 < T) : 0 < mass T :=
  Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_range.mpr hT,
    by simp [centralBinomCoeff]⟩

theorem mass_upper (T : ℕ) : mass T ≤ 1 + (1 + log T) / π := by
  have hm : mass T ≤ mass (T+1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ T))
      fun _ _ _ => sq_nonneg _
  refine hm.trans ?_
  unfold mass
  rw [Finset.sum_range_succ', centralBinomCoeff, one_pow, add_comm]
  apply add_le_add_right
  refine le_trans ?_ (div_le_div_of_nonneg_right (harmonic_le_one_add_log T) pi_pos.le)
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  rw [le_div_iff₀ pi_pos, ← one_div, le_div_iff₀ (by positivity)]
  exact coefficient_bound _

/-- Row and column controls, by the lag reindexing used in Paper09. -/
theorem root_norms (T : ℕ) :
    normTwoToInf (prefixSumSqrt T) ≤ √(mass T) ∧ normOneToTwo (prefixSumSqrt T) ≤ √(mass T) := by
  have hrow : ∀ i : Fin T, rowNormSq (prefixSumSqrt T) i ≤
      ∑ k ∈ Finset.range T, (centralBinomCoeff k) ^ 2 := by
    intro i
    unfold rowNormSq prefixSumSqrt lowerToeplitz
    let S := Finset.univ.filter (fun j : Fin T => (j : ℕ) ≤ (i : ℕ))
    have h1 : ∑ j : Fin T, (if (j : ℕ) ≤ (i : ℕ) then centralBinomCoeff ((i : ℕ) - (j : ℕ)) else 0) ^ 2 =
        ∑ j ∈ S, (centralBinomCoeff ((i : ℕ) - (j : ℕ))) ^ 2 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [h1]
    let f : Fin T → ℕ := fun j => (i : ℕ) - (j : ℕ)
    have hf_inj : Set.InjOn f (S : Set (Fin T)) := fun j₁ hj₁ j₂ hj₂ h => by
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      dsimp [f] at h; exact Fin.ext (by omega)
    have hf_sub : Finset.image f S ⊆ Finset.range T := fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
      simp only [Finset.mem_range, f]; have := i.isLt; omega
    rw [← Finset.sum_image (f := fun k => (centralBinomCoeff k) ^ 2) hf_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ => sq_nonneg _
  have hcol : ∀ j : Fin T, colNormSq (prefixSumSqrt T) j ≤
      ∑ k ∈ Finset.range T, (centralBinomCoeff k) ^ 2 := by
    intro j
    unfold colNormSq prefixSumSqrt lowerToeplitz
    let S := Finset.univ.filter (fun i : Fin T => (j : ℕ) ≤ (i : ℕ))
    have h1 : ∑ i : Fin T, (if (j : ℕ) ≤ (i : ℕ) then centralBinomCoeff ((i : ℕ) - (j : ℕ)) else 0) ^ 2 =
        ∑ i ∈ S, (centralBinomCoeff ((i : ℕ) - (j : ℕ))) ^ 2 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h1]
    let f : Fin T → ℕ := fun i => (i : ℕ) - (j : ℕ)
    have hf_inj : Set.InjOn f (S : Set (Fin T)) := fun i₁ hi₁ i₂ hi₂ h => by
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      dsimp [f] at h; exact Fin.ext (by omega)
    have hf_sub : Finset.image f S ⊆ Finset.range T := fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      simp only [Finset.mem_range, f]; have := i.isLt; omega
    rw [← Finset.sum_image (f := fun k => (centralBinomCoeff k) ^ 2) hf_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ => sq_nonneg _
  have hS_nn : 0 ≤ ∑ k ∈ Finset.range T, (centralBinomCoeff k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL : normTwoToInf (prefixSumSqrt T) ≤ Real.sqrt (∑ k ∈ Finset.range T, (centralBinomCoeff k) ^ 2) :=
    Real.sqrt_le_sqrt (fold_max_le hS_nn fun i _ => hrow i)
  have hR : normOneToTwo (prefixSumSqrt T) ≤ Real.sqrt (∑ k ∈ Finset.range T, (centralBinomCoeff k) ^ 2) :=
    Real.sqrt_le_sqrt (fold_max_le hS_nn fun j _ => hcol j)
  exact ⟨hL, hR⟩

theorem sharp_sandwich (hT : 0 < T) :
    (log T - 1) / π ≤ gammaF (prefixSum T) ∧
    gammaF (prefixSum T) ≤ gamma2 (prefixSum T) ∧
    gamma2 (prefixSum T) ≤ mass T ∧ mass T ≤ 1 + (1 + log T) / π := by
  obtain ⟨hl, hr⟩ := root_norms T
  exact ⟨sharp_lower hT, gammaF_le_gamma2 hT _,
    (gamma2_le_costInf _ _ (prefixSumSqrt_mul_self T)).trans
      ((mul_le_mul hl hr (normOneToTwo_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt (mass_pos hT).le)), mass_upper T⟩

theorem private_factor_lower {m : ℕ} (hT : 0 < T)
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (hLR : L * R = prefixSum T) {ρ : ℝ} (hρ : 0 < ρ) {v : ℝ≥0}
    (h : ProbZCDP (dpMFReleaseMech L R v) SingleEntryAdj ρ) :
    (log T - 1) / π / √(2 * ρ) ≤ calibratedFrobRMSE L v ∧
    (log T - 1) / π / √(2 * ρ) ≤ calibratedInfRMSE L v := by
  have hv : v ≠ 0 := by
    intro he
    subst v
    have hz := hLR.symm.trans (dpMFReleaseMech_zcdp_zero_var L R h.2.2)
    simpa [prefixSum] using congrFun (congrFun hz ⟨0,hT⟩) ⟨0,hT⟩
  obtain ⟨S, hs, hv'⟩ := dpMFReleaseMech_zcdp_exists_projected_encoder L R hv hρ h.2.2
  have hr := Real.sqrt_le_sqrt hv'
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (normOneToTwo_nonneg S)] at hr
  have hf := (sharp_lower hT).trans (gammaF_le_costFrob _ _ (hs.trans hLR))
  have hi := hf.trans (costFrob_le_costInf hT L S)
  constructor
  · refine (div_le_div_of_nonneg_right hf (Real.sqrt_nonneg _)).trans ?_
    unfold calibratedFrobRMSE costFrob
    apply le_trans _ (mul_le_mul_of_nonneg_right hr (mul_nonneg (by positivity) (frobNorm_nonneg L)))
    exact le_of_eq (by ring)
  · refine (div_le_div_of_nonneg_right hi (Real.sqrt_nonneg _)).trans ?_
    unfold calibratedInfRMSE costInf
    apply le_trans _ (mul_le_mul_of_nonneg_right hr (normTwoToInf_nonneg L))
    exact le_of_eq (by ring)

def rootRelease (T : ℕ) (v : ℝ≥0) :=
  dpMFReleaseMech (prefixSumSqrt T) (prefixSumSqrt T) v

def noise (T : ℕ) (v : ℝ≥0) := Measure.pi fun _ : Fin T => gaussianReal 0 v

instance (T : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (noise T v) := by
  unfold noise; infer_instance

instance (v : ℝ≥0) (x : Stream T) : IsProbabilityMeasure (rootRelease T v x) := by
  unfold rootRelease; infer_instance

theorem root_private {ρ : ℝ} (hρ : 0 < ρ) {v : ℝ≥0} (hv : v ≠ 0)
    (hc : mass T / (2 * ρ) ≤ v) :
    ProbZCDP (rootRelease T v) SingleEntryAdj ρ := by
  apply dpMFReleaseMech_probZCDP_of_encoder _ _ hv hρ
  have h := pow_le_pow_left₀ (normOneToTwo_nonneg _) (root_norms T).2 2
  rw [Real.sq_sqrt (show 0 ≤ mass T from Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  exact (div_le_div_of_nonneg_right h (by positivity)).trans hc

def translate (x z : Stream T) := prefixSum T *ᵥ x + prefixSumSqrt T *ᵥ z

lemma measurable_translate (x : Stream T) : Measurable (translate x) :=
  measurable_const.add (measurable_mulVec _)

theorem root_shift (v : ℝ≥0) (x : Stream T) :
    rootRelease T v x = (noise T v).map (translate x) := by
  rw [rootRelease, dpMFReleaseMech_eq_shift, prefixSumSqrt_mul_self]
  rfl

lemma measurable_truncateAt (t : Fin T) : Measurable (truncateAt t) := by
  refine measurable_pi_iff.mpr fun j => ?_
  unfold truncateAt
  by_cases h : j ≤ t
  · simp only [h, ite_true]; exact measurable_pi_apply _
  · simp only [h, ite_false]; exact measurable_const

lemma translate_agree (x y z : Stream T) (t : Fin T) (h : ∀ i, i ≤ t → x i = y i) :
    translate x z t = translate y z t := by
  simp only [translate, Pi.add_apply, Matrix.mulVec, dotProduct, prefixSum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rw [h i hi]
  · simp

theorem root_causal (T : ℕ) (v : ℝ≥0) : Causal (rootRelease T v) := by
  intro t x y h
  rw [root_shift, root_shift, Measure.map_map (measurable_truncateAt t) (measurable_translate _),
    Measure.map_map (measurable_truncateAt t) (measurable_translate _)]
  congr 1
  funext z i
  simp only [Function.comp_apply, truncateAt]
  split_ifs with hi
  · exact translate_agree _ _ _ _ fun j hj => h j (hj.trans hi)
  · rfl

lemma row_mean (L : Matrix (Fin T) (Fin T) ℝ) (v : ℝ≥0) (i : Fin T) :
    ∫ z, (L *ᵥ z) i ∂noise T v = 0 := by
  let μz := noise T v
  have hmean0 : ∫ z : Fin T → ℝ, (L *ᵥ z) i ∂μz = 0 := by
    have h1 : ∀ c : Fin T, Integrable (fun z : Fin T → ℝ => L i c * z c) μz := fun c => by
      have hmp : MeasurePreserving (Function.eval c) μz (gaussianReal 0 v) :=
        measurePreserving_eval (fun _ : Fin T => gaussianReal 0 v) c
      exact ((memLp_id_gaussianReal 1).comp_measurePreserving hmp).integrable le_rfl |>.const_mul (L i c)
    have hsum : ∀ S : Finset (Fin T),
        (∫ z : Fin T → ℝ, ∑ c ∈ S, L i c * z c ∂μz) = ∑ c ∈ S, ∫ z : Fin T → ℝ, L i c * z c ∂μz := by
      intro S; classical
      induction S using Finset.induction with
      | empty => simp
      | @insert c S hc ih =>
        have hS_int : Integrable (fun z : Fin T → ℝ => ∑ c' ∈ S, L i c' * z c') μz := by
          clear ih hc
          induction S using Finset.induction with
          | empty => simp
          | @insert a T ha ihT =>
            convert (h1 a).add ihT using 1
            funext z; simp [Finset.sum_insert ha]
        simpa [Finset.sum_insert hc] using (integral_add (h1 c) hS_int).trans (by rw [ih])
    have e : (fun z : Fin T → ℝ => (L *ᵥ z) i) = fun z => ∑ c : Fin T, L i c * z c := by
      funext z; simp [Matrix.mulVec, dotProduct]
    rw [e, hsum Finset.univ]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hmp : MeasurePreserving (Function.eval c) μz (gaussianReal 0 v) :=
      measurePreserving_eval (fun _ : Fin T => gaussianReal 0 v) c
    have heval : ∫ z : Fin T → ℝ, z c ∂μz = ∫ t : ℝ, t ∂(gaussianReal 0 v) := by
      rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [integral_const_mul, heval, integral_id_gaussianReal, mul_zero]
  exact hmean0

/-- Gaussian row moments including the cross term needed for blocking. -/
theorem row_moments (L : Matrix (Fin T) (Fin T) ℝ) (v : ℝ≥0) (i : Fin T) (d : ℝ) :
    Integrable (fun z => ((L *ᵥ z) i + d)^2) (noise T v) ∧
    (∫ z, ((L *ᵥ z) i + d)^2 ∂noise T v) = v * rowNormSq L i + d^2 := by
  let μz := noise T v
  have hmem2 : MemLp (fun z : Fin T → ℝ => (L *ᵥ z) i) 2 μz := by
    have hsum : ∀ S : Finset (Fin T), MemLp (fun z : Fin T → ℝ => ∑ c ∈ S, L i c * z c) 2 μz := by
      intro S; classical
      induction S using Finset.induction with
      | empty => simp
      | @insert c S hc ih =>
        have hmp : MeasurePreserving (Function.eval c) μz (gaussianReal 0 v) :=
          measurePreserving_eval (fun _ : Fin T => gaussianReal 0 v) c
        have h1 : MemLp (fun z : Fin T → ℝ => L i c * z c) 2 μz :=
          ((memLp_id_gaussianReal 2).comp_measurePreserving hmp).const_mul (L i c)
        convert h1.add ih using 1
        funext z; simp [Finset.sum_insert hc]
    simpa [Matrix.mulVec, dotProduct] using hsum Finset.univ
  have hmean0 : ∫ z, (L *ᵥ z) i ∂μz = 0 := row_mean L v i
  have hvar := variance_eq_sub hmem2
  rw [hmean0, zero_pow two_ne_zero, sub_zero] at hvar
  have he : (∫ z, ((L *ᵥ z) i)^2 ∂μz) = v * rowNormSq L i :=
    hvar.symm.trans (dpMFReleaseMech_coord_variance L v i)
  have hi := hmem2.integrable_sq
  have hj := (hmem2.integrable (by norm_num)).const_mul (2 * d)
  have hc : Integrable (fun _ : Stream T => d^2) μz := integrable_const _
  rw [show (fun z => ((L *ᵥ z) i + d)^2) =
      fun z => ((L *ᵥ z) i)^2 + (2*d) * (L *ᵥ z) i + d^2 from by funext; ring]
  refine ⟨(hi.add hj).add hc, ?_⟩
  have hij : Integrable (fun z => ((L *ᵥ z) i)^2 + (2*d) * (L *ᵥ z) i) (noise T v) := hi.add hj
  rw [integral_add hij hc, integral_add hi hj, integral_const_mul, hmean0, he]
  simp

lemma row_bound (i : Fin T) : rowNormSq (prefixSumSqrt T) i ≤ mass T := by
  refine (rowNormSq_le_normTwoToInf_sq _ _).trans ?_
  have h := pow_le_pow_left₀ (normTwoToInf_nonneg _) (root_norms T).1 2
  rwa [Real.sq_sqrt (mass_pos (Nat.zero_lt_of_lt i.isLt)).le] at h

theorem root_error (T : ℕ) (v : ℝ≥0) :
    MaxAtMost (rootRelease T v) (fun x => prefixSum T *ᵥ x) (√(v * mass T)) := by
  refine ⟨Real.sqrt_nonneg _, fun x i => ?_⟩
  have hm : AEStronglyMeasurable (fun y : Stream T => (y i - (prefixSum T *ᵥ x) i)^2) (rootRelease T v x) :=
    (((measurable_pi_apply i : Measurable fun y : Stream T => y i).sub
    (measurable_const (a := (prefixSum T *ᵥ x) i))).pow_const 2).aestronglyMeasurable
    (μ := rootRelease T v x)
  rw [root_shift] at hm ⊢
  rw [integrable_map_measure hm (measurable_translate x).aemeasurable,
    integral_map (measurable_translate x).aemeasurable hm,
    Real.sq_sqrt (mul_nonneg v.coe_nonneg (mass_pos (Nat.zero_lt_of_lt i.isLt)).le)]
  obtain ⟨hi, he⟩ := row_moments (prefixSumSqrt T) v i 0
  simp only [Function.comp_def, translate, Pi.add_apply, add_sub_cancel_left, add_zero,
    zero_pow two_ne_zero] at hi he ⊢
  exact ⟨hi, he.le.trans (mul_le_mul_of_nonneg_left (row_bound i) v.coe_nonneg)⟩

variable {m : ℕ}

/-- A monotone block index allows a shorter last block. -/
def aggregate (p : Fin T → Fin m) (x : Bits T) : Stream m :=
  fun i => ∑ j : Fin T, if p j = i then embed x j else 0

def partialBlock (p : Fin T → Fin m) (t : Fin T) :=
  Finset.univ.filter fun j => j ≤ t ∧ p j = p t

def previous (i : Fin m) : Fin m := ⟨i.val - 1, by omega⟩

def expand (p : Fin T → Fin m) (y : Stream m) : Stream T := fun t =>
  (if (p t).val = 0 then 0 else y (previous (p t))) + (partialBlock p t).card / (2 : ℝ)

def Mblock (p : Fin T → Fin m) (v : ℝ≥0) (x : Bits T) :=
  (rootRelease m v (aggregate p x)).map (expand p)

lemma measurable_expand (p : Fin T → Fin m) : Measurable (expand p) := by
  refine measurable_pi_iff.mpr fun t => ?_
  unfold expand
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply _).add measurable_const

theorem aggregate_adj (p : Fin T → Fin m) {x y : Bits T} (h : bitAdj x y) :
    SingleEntryAdj (aggregate p x) (aggregate p y) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨p j, ?_, ?_⟩
  · unfold aggregate
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp only [ite_true, embed]; split_ifs <;> norm_num
    · intro i _ hi
      simp [embed, hj i hi]
    · simp
  · intro i hi
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = j
    · subst k; simp [Ne.symm hi]
    · simp [embed, hj k hk]

theorem block_private (p : Fin T → Fin m) {ρ : ℝ} (hρ : 0 < ρ) {v : ℝ≥0}
    (hv : v ≠ 0) (hc : mass m / (2 * ρ) ≤ v) : ProbZCDP (Mblock p v) bitAdj ρ := by
  have h := zcdp_postprocess_map (root_private hρ hv hc).2.2 (measurable_expand p)
  exact ⟨fun _ => (Measure.isProbabilityMeasure_map_iff (measurable_expand p).aemeasurable).mpr (by infer_instance), hρ.le,
    fun _ _ hxy => h _ _ (aggregate_adj p hxy)⟩

theorem block_causal {p : Fin T → Fin m} (hp : Monotone p) (v : ℝ≥0) :
    Causal (Mblock p v) := by
  intro t x y h
  unfold Mblock
  rw [Measure.map_map (measurable_truncateAt t) (measurable_expand p),
    Measure.map_map (measurable_truncateAt t) (measurable_expand p), root_shift, root_shift,
    Measure.map_map ((measurable_truncateAt t).comp (measurable_expand p)) (measurable_translate _),
    Measure.map_map ((measurable_truncateAt t).comp (measurable_expand p)) (measurable_translate _)]
  congr 1
  funext z i
  simp only [Function.comp_apply, truncateAt, expand]
  split_ifs with hit hi
  · rfl
  · congr 1
    apply translate_agree
    intro j hj
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : p k = j
    · have hki : k ≤ i := by
        by_contra! hlt
        have := hp hlt.le
        rw [hk] at this
        change j.val ≤ (p i).val - 1 at hj
        omega
      simp [embed, h _ (hki.trans hit)]
    · simp [hk]
  · rfl

def completed (p : Fin T → Fin m) (x : Bits T) (t : Fin T) : ℝ :=
  ∑ j : Fin T, if p j < p t then embed x j else 0

lemma completed_eq (p : Fin T → Fin m) (x : Bits T) (t : Fin T) (ht : (p t).val ≠ 0) :
    (prefixSum m *ᵥ aggregate p x) (previous (p t)) = completed p x t := by
  simp only [Matrix.mulVec, dotProduct, aggregate, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, prefixSum]
  have h : (p j).val ≤ (previous (p t)).val ↔ p j < p t := by
    change (p j).val ≤ (p t).val - 1 ↔ (p j).val < (p t).val
    omega
  simp [h]

lemma block_bias {p : Fin T → Fin m} (hp : Monotone p) (x : Bits T) (t : Fin T) :
    |completed p x t + (partialBlock p t).card / (2 : ℝ) - count x t| ≤
      (partialBlock p t).card / (2 : ℝ) := by
  have he : count x t = completed p x t + ∑ j ∈ partialBlock p t, embed x j := by
    unfold count completed partialBlock
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases le_or_gt j t with hj|hj
    · rcases (hp hj).eq_or_lt with he|hl
      · simp [hj, he]
      · simp [hj, hl, hl.ne]
    · simp [hj.not_ge, (hp hj.le).not_gt]
  have hl : 0 ≤ ∑ j ∈ partialBlock p t, embed x j :=
    Finset.sum_nonneg fun j _ => by unfold embed; split <;> norm_num
  have hu : ∑ j ∈ partialBlock p t, embed x j ≤ (partialBlock p t).card := by
    simpa using Finset.sum_le_sum (s := partialBlock p t)
      (fun j _ => show embed x j ≤ 1 by unfold embed; split <;> norm_num)
  rw [he, abs_le]
  constructor <;> linarith

theorem block_error {p : Fin T → Fin m} (hp : Monotone p) (v : ℝ≥0)
    {b : ℕ} (hb : ∀ t, (partialBlock p t).card ≤ b) :
    MaxAtMost (Mblock p v) count (√(v * mass m + (b / (2 : ℝ))^2)) := by
  refine ⟨Real.sqrt_nonneg _, fun x t => ?_⟩
  let d := completed p x t + (partialBlock p t).card / (2 : ℝ) - count x t
  have hd : d^2 ≤ (b / (2 : ℝ))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((block_bias hp x t).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hb t)) (by norm_num))) _
  have hn := mul_nonneg v.coe_nonneg (mass_pos (Nat.zero_lt_of_lt (p t).isLt)).le
  have hm : Measurable (fun y : Stream T => (y t - count x t)^2) :=
    ((measurable_pi_apply t).sub measurable_const).pow_const _
  rw [Mblock, root_shift, Measure.map_map (measurable_expand p) (measurable_translate _),
    integrable_map_measure hm.aestronglyMeasurable
      ((measurable_expand p).comp (measurable_translate _)).aemeasurable,
    integral_map ((measurable_expand p).comp (measurable_translate _)).aemeasurable
      hm.aestronglyMeasurable, Real.sq_sqrt (add_nonneg hn (sq_nonneg _))]
  simp only [Function.comp_def, expand, translate, Pi.add_apply]
  by_cases ht : (p t).val = 0
  · have hc : completed p x t = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right (show ¬ p j < p t by omega)]
    simp only [ht, ite_true, zero_add]
    simp only [d, hc, zero_add] at hd
    refine ⟨integrable_const _, ?_⟩
    simpa using hd.trans (le_add_of_nonneg_left hn)
  · simp only [ht, ite_false, completed_eq p x t ht]
    have eq (z : Stream m) :
        completed p x t + (prefixSumSqrt m *ᵥ z) (previous (p t)) +
          (partialBlock p t).card / (2 : ℝ) - count x t =
          (prefixSumSqrt m *ᵥ z) (previous (p t)) + d := by unfold d; ring
    simp_rw [eq]
    obtain ⟨hi, he⟩ := row_moments (prefixSumSqrt m) v (previous (p t)) d
    exact ⟨hi, he.le.trans (add_le_add (mul_le_mul_of_nonneg_left (row_bound _) v.coe_nonneg) hd)⟩

open scoped ENNReal

/-- Order-two change of measure. The scalar c allows a discrete prior score. -/
theorem score_bound {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : renyiDiv 2 P Q ≤ ENNReal.ofReal (2 * ρ)) (f : Ω → ℝ)
    (hf : MemLp f 2 Q) (c : ℝ) :
    2 * ((∫ y, f y ∂P) - c * ∫ y, f y ∂Q) ≤
      (∫ y, f y ^ 2 ∂Q) + (exp (2 * ρ) - 1) + (1 - c)^2 := by
  have ha : P ≪ Q := by
    by_contra hn
    rw [renyiDiv_of_not_ac (by norm_num) hn] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
  let g := P.rnDeriv Q
  let I := ∫⁻ y, (g y)^2 ∂Q
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have hm : AEMeasurable (fun y => (g y)^2) Q := (hg.pow_const 2).aemeasurable
  simp only [renyiDiv, show (1 : ℝ) < 2 by norm_num, ha, ite_true, ENNReal.rpow_two] at h
  have ht : I ≠ ⊤ := by
    intro he
    simp [I, g] at he
    rw [ite_eq_left he] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
  have hi : I.toReal ≤ exp (2 * ρ) := by
    have hu : Real.log I.toReal ≤ 2 * ρ := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      change (if I = ⊤ then ⊤ else ENNReal.ofReal ((2 - 1 : ℝ)⁻¹ * log I.toReal)) ≤ _ at h
      simpa only [ite_eq_right ht, show (2 - 1 : ℝ) = 1 by norm_num, inv_one, one_mul] using h
    rcases (ENNReal.toReal_nonneg (a := I)).eq_or_lt with he|he
    · exact he ▸ (exp_pos _).le
    exact (Real.log_le_iff_le_exp he).mp hu
  let r := fun y => (g y).toReal
  have hr2 : Integrable (fun y => r y ^ 2) Q := by
    simpa only [ENNReal.toReal_pow] using integrable_toReal_of_lintegral_ne_top hm ht
  have he2 : (∫ y, r y ^ 2 ∂Q) = I.toReal := by
    have hfin : ∀ᵐ y ∂Q, g y ^ 2 < ⊤ := by
      filter_upwards [Measure.rnDeriv_lt_top P Q] with y hy
      exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hy.ne)
    simpa only [ENNReal.toReal_pow] using integral_toReal hm hfin
  have hr : MemLp r 2 Q := (memLp_two_iff_integrable_sq hg.ennreal_toReal.aestronglyMeasurable).mpr hr2
  have hr1 := hr.integrable (by norm_num)
  have he1 : (∫ y, r y ∂Q) = 1 := by simpa [r,g] using Measure.integral_toReal_rnDeriv ha
  have hrf : Integrable (fun y => r y * f y) Q := hr.integrable_mul hf
  have hef : (∫ y, r y * f y ∂Q) = ∫ y, f y ∂P := integral_rnDeriv_smul ha
  have hf1 := hf.integrable (by norm_num)
  have hleft : Integrable (fun y => 2 * (r y * f y - c * f y)) Q :=
    (hrf.sub (hf1.const_mul c)).const_mul _
  have hsum : Integrable (fun y => f y ^ 2 + r y ^ 2) Q := hf.integrable_sq.add hr2
  have hsub : Integrable (fun y => f y ^ 2 + r y ^ 2 - (2*c)*r y) Q :=
    hsum.sub (hr1.const_mul _)
  have hright : Integrable (fun y => f y ^ 2 + r y ^ 2 - (2*c)*r y + c^2) Q :=
    hsub.add (integrable_const _)
  have hineq := integral_mono hleft hright (fun y => by
    dsimp; nlinarith [sq_nonneg (f y - r y + c)])
  rw [integral_const_mul, integral_sub hrf (hf1.const_mul c), integral_const_mul, hef,
    integral_add hsub (integrable_const _), integral_sub hsum (hr1.const_mul _),
    integral_add hf.integrable_sq hr2, integral_const_mul, he1, he2] at hineq
  simp only [integral_const, probReal_univ, one_smul] at hineq
  linarith

/-- A common probability vector on each coordinate converts one-dimensional risk
bounds into a simultaneous worst-case lower bound, without a minimax assumption. -/
lemma sum_slices {A : Type} [Fintype A] [Nonempty A] (w : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i)
    (F : Fin T → (Fin T → A) → ℝ)
    (h : ∀ j x, 0 ≤ ∑ i, w i * F j (Function.update x j i)) :
    ∃ x, 0 ≤ ∑ j, F j x := by
  suffices aux : ∀ s : Finset (Fin T), ∀ G : Fin T → (Fin T → A) → ℝ,
      (∀ j ∈ s, ∀ x, 0 ≤ ∑ i, w i * G j (Function.update x j i)) →
      ∃ x, 0 ≤ ∑ j ∈ s, G j x from aux Finset.univ F fun j _ => h j
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ _ => ⟨Classical.arbitrary _, by simp⟩
  | @insert j s hj ih =>
    intro G hg
    let H := fun k x => ∑ i, w i * G k (Function.update x j i)
    have hh : ∀ k ∈ s, ∀ x, 0 ≤ ∑ i, w i * H k (Function.update x k i) := by
      intro k hk x
      have hne : k ≠ j := by rintro rfl; contradiction
      unfold H
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_nonneg
      intro a _
      have ha := mul_nonneg (hw a) (hg k (Finset.mem_insert_of_mem hk) (Function.update x j a))
      rw [Finset.mul_sum] at ha
      refine ha.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [Function.update_comm hne]
      ring
    obtain ⟨x,hx⟩ := ih H hh
    by_contra! hbad
    have hn : ∑ i, w i * (∑ k ∈ insert j s, G k (Function.update x j i)) < 0 := by
      obtain ⟨a,ha⟩ : ∃ a, 0 < w a := by
        by_contra! hle
        exact hs.not_ge (Finset.sum_nonpos fun i _ => hle i)
      exact Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (hbad _).le)
        ⟨a, Finset.mem_univ _, mul_neg_of_pos_of_neg ha (hbad _)⟩
    simp_rw [Finset.mul_sum] at hn
    rw [Finset.sum_comm, Finset.sum_insert hj] at hn
    exact hn.not_ge (add_nonneg (hg j (Finset.mem_insert_self _ _) x) hx)

/-- Squared tent prior on 0,...,4n. -/
def weight (n k : ℕ) : ℝ := ((min (k+1) (4*n+1-k) : ℕ) : ℝ)^2
def total (n : ℕ) := ∑ k ∈ Finset.range (4*n+1), weight n k

lemma total_ge (n : ℕ) : (n : ℝ)^3 ≤ total n := by
  calc
    _ = ∑ _ ∈ Finset.Ico n (2*n), (n : ℝ)^2 := by
      rw [Finset.sum_const, Nat.card_Ico, show 2*n-n=n by omega, nsmul_eq_mul]; ring
    _ ≤ ∑ k ∈ Finset.Ico n (2*n), weight n k := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
      exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
    _ ≤ total n := Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
      fun _ _ _ => sq_nonneg _

def prevWeight (n k : ℕ) : ℝ := ((min k (4*n+2-k) : ℕ) : ℝ)^2

lemma weight_step (n k : ℕ) (hk : k < 4*n) :
    0 < weight n k ∧ prevWeight n (k+1) = weight n k ∧
    weight n k * (1 - prevWeight n k / weight n k)^2 ≤ 9 := by
  let a := min (k+1) (4*n+1-k)
  let b := min k (4*n+2-k)
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by unfold a; omega)
  have hb : (b : ℝ) ≤ (a : ℝ)+1 := by exact_mod_cast (show b ≤ a+1 by unfold a b; omega)
  have hc : (a : ℝ) ≤ (b : ℝ)+1 := by exact_mod_cast (show a ≤ b+1 by unfold a b; omega)
  have hp : (0 : ℝ) < a := by linarith
  refine ⟨pow_pos hp _, ?_, ?_⟩
  · simp [prevWeight, weight, show 4*n+2-(k+1)=4*n+1-k by omega]
  change (a : ℝ)^2 * (1 - (b : ℝ)^2 / (a : ℝ)^2)^2 ≤ 9
  have hd : |(a : ℝ)^2 - (b : ℝ)^2| ≤ 3 * a := by
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) b]
  have he := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at he
  field_simp
  linarith

theorem slice_bound {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (M : ℕ → Measure Ω) (hprob : ∀ k, IsProbabilityMeasure (M k))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpriv : ∀ k, k < 4*n → renyiDiv 2 (M (k+1)) (M k) ≤ ENNReal.ofReal (2*ρ))
    (f : ℕ → Ω → ℝ) (hf : ∀ k, MemLp (f k) 2 (M k))
    (a : ℝ) (ha : ∀ k, k < 4*n → ∀ y, f k y = f (k+1) y + a) :
    2 * a * (total n - 1) ≤
      (∑ k ∈ Finset.range (4*n+1), weight n k * (∫ y, f k y ^ 2 ∂M k)) +
      total n * (exp (2*ρ) - 1) + 16 * (4*n+1 : ℕ) := by
  let F := fun k => ∫ y, f k y ∂M k
  let V := fun k => ∫ y, f k y ^ 2 ∂M k
  let B := fun k => 2 * (prevWeight n k * F k)
  let C := exp (2*ρ) - 1
  have hs : ∀ k ∈ Finset.range (4*n),
      2*a * weight n k + (B (k+1) - B k) ≤ weight n k * V k + weight n k * C + 16 := by
    intro k hk
    have hu := Finset.mem_range.mp hk
    obtain ⟨hp, he, hb⟩ := weight_step n k hu
    have h := score_bound hρ (hpriv k hu) (f k) (hf k) (prevWeight n k / weight n k)
    have eq : (∫ y, f k y ∂M (k+1)) = F (k+1) + a := by
      simp_rw [ha k hu]
      rw [integral_add ((hf _).integrable (by norm_num)) (integrable_const _)]
      simp [F]
    rw [eq] at h
    change 2 * (_ - _ * F k) ≤ V k + C + _ at h
    have hm := mul_le_mul_of_nonneg_left h hp.le
    have hcancel := div_mul_cancel₀ (prevWeight n k) hp.ne'
    unfold B
    rw [he]
    linarith [congrArg (fun r => r * F k) hcancel]
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hlast := score_bound hρ (P := M (4*n)) (Q := M (4*n))
    (by simp) (f (4*n)) (hf _) 5
  change 2 * (F (4*n) - 5 * F (4*n)) ≤ V (4*n) + C + _ at hlast
  have hb : B (4*n) = 2 * (4 * F (4*n)) := by
    unfold B prevWeight; rw [show min (4*n) (4*n+2-4*n) = 2 by omega]; norm_num
  have hz : B 0 = 0 := by unfold B prevWeight; rw [show min 0 (4*n+2-0)=0 by omega]; simp
  have hw : weight n (4*n) = 1 := by
    simp [weight]
  rw [hb, hz] at hsum
  change _ ≤ (∑ k ∈ Finset.range (4*n+1), weight n k * V k) + total n * C + _
  unfold total
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hw]
  push_cast at hsum ⊢
  linarith

abbrev Box (T n : ℕ) := Fin T → Fin (4*n+1)

def atLevel {n : ℕ} (x : Box T n) (j : Fin T) (k : ℕ) : Box T n :=
  Function.update x j ⟨min k (4*n), by omega⟩

def slope (T : ℕ) (j : Fin T) := ∑ i, skew T i j * prefixSum T i j

def direction (s : ℝ) (j : Fin T) (z : Stream T) := s * (∑ i, skew T i j * z i)

lemma direction_energy (s : ℝ) (z : Stream T) :
    (∑ j, direction s j z ^ 2) ≤ s^2 * π^2 * energy z := by
  have he (j : Fin T) : direction s j z = -s * (skew T *ᵥ z) j := by
    unfold direction
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [skew_apply i j]; ring
  simp_rw [he, mul_pow, neg_sq]
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (skew_energy z) (sq_nonneg _)

lemma direction_mem {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → Stream T} (he : ∀ i, MemLp (fun y => E y i) 2 P) (s : ℝ) (j : Fin T) :
    MemLp (fun y => direction s j (E y)) 2 P := by
  exact (memLp_finsetSum Finset.univ (fun i _ => (he i).const_mul (skew T i j))).const_mul s

lemma direction_risk {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → Stream T} (he : ∀ i, MemLp (fun y => E y i) 2 P) (s : ℝ) :
    (∑ j, ∫ y, direction s j (E y) ^ 2 ∂P) ≤ s^2 * π^2 * ∑ i, ∫ y, E y i ^ 2 ∂P := by
  have hi := fun j => (direction_mem he s j).integrable_sq
  rw [← integral_finsetSum _ (fun j _ => hi j),
    ← integral_finsetSum _ (fun i _ => (he i).integrable_sq), ← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ (fun j _ => hi j))
    ((integrable_finsetSum _ (fun i _ => (he i).integrable_sq)).const_mul _) fun y =>
      direction_energy s (E y)

lemma direction_step (s : ℝ) (j : Fin T) (u v : Stream T)
    (h : ∀ i, i ≠ j → u i = v i + prefixSum T i j) :
    direction s j u = direction s j v + s * slope T j := by
  unfold direction slope
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : i = j
  · subst i; simp [skew,hilbertWitness]
  · rw [h i e, mul_add]

/-- Integrated Cramér–Rao inequality on a box. Only off-diagonal increments
are needed, so within-block bias on the diagonal has no cost. -/
theorem box_lower {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) (hT : 0 < T)
    (M : Box T n → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (M x))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpriv : ∀ x j k, k < 4*n →
      renyiDiv 2 (M (atLevel x j (k+1))) (M (atLevel x j k)) ≤ ENNReal.ofReal (2*ρ))
    (E : Box T n → Ω → Stream T) (he : ∀ x i, MemLp (fun y => E x y i) 2 (M x))
    (hstep : ∀ x j k, k < 4*n → ∀ y i, i ≠ j →
      E (atLevel x j k) y i = E (atLevel x j (k+1)) y i + prefixSum T i j)
    {r : ℝ} (hr : ∀ x, (∑ i, ∫ y, E x y i ^ 2 ∂M x) ≤ T * r^2)
    (s : ℝ) (hs : 0 ≤ s) :
    2*s*(log T-1)*(total n-1) ≤ total n * (s^2*π^2*r^2 + (exp (2*ρ)-1)) +
      16 * (4*n+1 : ℕ) := by
  let V := fun j x => ∫ y, direction s j (E x y) ^ 2 ∂M x
  let C := exp (2*ρ)-1
  let A := total n * C + 16 * (4*n+1 : ℕ)
  let G := fun j x => total n * V j x + (A - 2 * (s * slope T j) * (total n-1))
  let w := fun i : Fin (4*n+1) => weight n i.val
  have hw : (∑ i, w i) = total n := Fin.sum_univ_eq_sum_range (weight n) _
  have ht : 1 ≤ total n := le_trans (one_le_pow₀ (by exact_mod_cast hn : (1:ℝ) ≤ n)) (total_ge n)
  have hp : 0 < total n := zero_lt_one.trans_le ht
  have hg : ∀ j x, 0 ≤ ∑ i, w i * G j (Function.update x j i) := by
    intro j x
    let u := atLevel x j
    have h := slice_bound hn (fun k => M (u k)) (fun k => hprob _) hρ (hpriv x j)
      (fun k y => direction s j (E (u k) y)) (fun k => direction_mem (he _) _ _) (s * slope T j)
      (fun k hk y => direction_step _ _ _ _ (hstep x j k hk y))
    have hv : (∑ i, w i * V j (Function.update x j i)) =
        ∑ k ∈ Finset.range (4*n+1), weight n k * V j (u k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => weight n k * V j (u k))]
      apply Finset.sum_congr rfl
      intro i _
      simp [u,atLevel,w,min_eq_left (show i.val ≤ 4*n by omega)]
    change _ ≤ (∑ k ∈ Finset.range (4*n+1), weight n k * V j (u k)) + total n * C + _ at h
    rw [← hv, add_assoc] at h
    change _ ≤ _ + A at h
    unfold G
    simp_rw [mul_add, mul_left_comm (w _) (total n)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw, ← mul_add]
    exact mul_nonneg hp.le (by linarith)
  obtain ⟨x,hx⟩ := sum_slices w (fun _ => sq_nonneg _) (hw.symm ▸ hp) G hg
  have hV : ∑ j, V j x ≤ s^2 * π^2 * (T * r^2) :=
    (direction_risk (he x) s).trans (mul_le_mul_of_nonneg_left (hr x) (by positivity))
  have hd : (∑ j, slope T j) = frobInner (prefixSum T) (skew T) := by
    unfold slope frobInner
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold G at hx
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, hd] at hx
  unfold A C at hx
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hT : (0 : ℝ) < T)
  linarith only [hx, mul_le_mul_of_nonneg_left hV hp.le,
    mul_le_mul_of_nonneg_left (skew_pairing_lower hT) (mul_nonneg hs (sub_nonneg.mpr ht))]

abbrev Integers (T : ℕ) := Fin T → ℤ

def intAdj (x y : Integers T) : Prop :=
  ∃ j, |x j - y j| ≤ 1 ∧ ∀ i, i ≠ j → x i = y i

def intCount (x : Integers T) : Stream T := prefixSum T *ᵥ fun i => (x i : ℝ)

def asInt {n : ℕ} (x : Box T n) : Integers T := fun i => (x i).val

lemma int_step {n : ℕ} (x : Box T n) (j : Fin T) (k : ℕ) (hk : k < 4*n) :
    intAdj (asInt (atLevel x j (k+1))) (asInt (atLevel x j k)) ∧
    ∀ i, intCount (asInt (atLevel x j (k+1))) i - intCount (asInt (atLevel x j k)) i =
      prefixSum T i j := by
  have he : asInt (atLevel x j (k+1)) j - asInt (atLevel x j k) j = 1 := by
    simp [asInt, atLevel, min_eq_left (show k+1 ≤ 4*n by omega), min_eq_left hk.le]
  have ho : ∀ i, i ≠ j → asInt (atLevel x j (k+1)) i = asInt (atLevel x j k) i :=
    fun i hi => by simp [asInt,atLevel,hi]
  refine ⟨⟨j, by rw [he]; norm_num, ho⟩, fun i => ?_⟩
  simp only [intCount, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · rw [← mul_sub, ← Int.cast_sub, he]; simp
  · intro l _ hl; rw [ho l hl, sub_self]
  · simp

lemma remove_prior {a b : ℝ} (h : ∀ n : ℕ, 0 < n →
    a * (total n-1) ≤ total n * b + 16 * (4*n+1 : ℕ)) : a ≤ b := by
  by_contra! hlt
  have hp := sub_pos.mpr hlt
  obtain ⟨n,hn⟩ := exists_nat_gt ((|a|+80)/(a-b))
  have hn0 : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn0
  have hn2 : (n : ℝ)^2 ≤ total n :=
    (pow_le_pow_right₀ (by exact_mod_cast hn1 : (1:ℝ) ≤ n) (by decide : 2 ≤ 3)).trans (total_ge n)
  have he := h n hn1
  push_cast at he
  have hg := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hn) hn0
  linarith [mul_le_mul_of_nonneg_right hn2 hp.le, le_abs_self a,
    mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hn1 : (1:ℝ) ≤ n) (abs_nonneg a),
    (Nat.one_le_cast.mpr hn1 : (1:ℝ) ≤ n)]

lemma optimize {L r C : ℝ} (hr : 0 ≤ r) (hc : 0 < C)
    (h : ∀ s : ℝ, 0 ≤ s → 2*s*L ≤ s^2*π^2*r^2 + C) :
    L / π / √C ≤ r := by
  rw [div_le_iff₀ (by positivity), div_le_iff₀ pi_pos]
  rcases le_or_gt L 0 with hl|hl
  · exact hl.trans (by positivity)
  have hu := h (C/L) (by positivity)
  field_simp at hu
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hc.le]
  linarith

lemma error_mem {X : Type} {M : X → Measure (Stream T)} {q : X → Stream T} {r : ℝ}
    (h : AvgAtMost M q r) (x : X) (i : Fin T) :
    MemLp (fun y => y i - q x i) 2 (M x) :=
  (memLp_two_iff_integrable_sq
    ((measurable_pi_apply i).sub measurable_const).aestronglyMeasurable).mpr ((h.2 x).1 i)

lemma zcdp_two {X Y : Type} [MeasurableSpace Y] {M : X → Measure Y} {A : X → X → Prop}
    {ρ : ℝ} (h : ProbZCDP M A ρ) : ProbRDP M A 2 (2*ρ) :=
  ⟨h.1, mul_nonneg (by norm_num) h.2.1, (zcdp_iff_forall_rdp.mp h.2.2) 2 (by norm_num)⟩

/-- Arbitrary biased integer-stream releases. No causality or linearity assumption. -/
theorem integer_lower_orderTwo (hT : 0 < T) {ρ r : ℝ} (hρ : 0 < ρ)
    {M : Integers T → Measure (Stream T)} (hM : ProbRDP M intAdj 2 (2*ρ))
    (hr : AvgAtMost M intCount r) :
    (log T - 1) / π / √(exp (2*ρ)-1) ≤ r := by
  apply optimize hr.1 (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  intro s hs
  apply remove_prior
  intro n hn
  exact box_lower hn hT (fun x => M (asInt x)) (fun _ => hM.1 _) hρ.le
    (fun x j k hk => hM.2.2.2 _ _ (int_step x j k hk).1)
    (fun x y i => y i - intCount (asInt x) i) (fun x => error_mem hr _)
    (fun x j k hk y i _ => by linarith [(int_step x j k hk).2 i])
    (fun x => (hr.2 _).2) s hs

theorem integer_lower (hT : 0 < T) {ρ r : ℝ} (hρ : 0 < ρ)
    {M : Integers T → Measure (Stream T)} (hM : ProbZCDP M intAdj ρ)
    (hr : AvgAtMost M intCount r) :
    (log T - 1) / π / √(exp (2*ρ)-1) ≤ r :=
  integer_lower_orderTwo hT hρ (zcdp_two hM) hr

/-- An explicit finite form of the prior loss. -/
lemma finite_prior {n : ℕ} (hn : 0 < n) {L r C : ℝ} (hr : 0 ≤ r) (hc : 0 < C)
    (h : ∀ s : ℝ, 0 ≤ s → 2*s*L*(total n-1) ≤ total n * (s^2*π^2*r^2 + C) +
      16 * (4*n+1 : ℕ)) :
    (L * (1 - 1 / total n)) / π / √(C + 80 / (n:ℝ)^2) ≤ r := by
  have ht := lt_of_lt_of_le (by positivity : 0 < (n:ℝ)^3) (total_ge n)
  apply optimize hr (by positivity)
  intro s hs
  have he := h s hs
  push_cast at he
  have hcost : 16 * (4*(n:ℝ)+1) ≤ total n * (80 / (n:ℝ)^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (total_ge n) (by positivity))
    rw [show (n:ℝ)^3 * (80 / (n:ℝ)^2) = 80 * n by field_simp]
    linarith [(Nat.one_le_cast.mpr hn : (1:ℝ) ≤ n)]
  apply le_of_mul_le_mul_left _ ht
  have ht' := one_div_mul_cancel ht.ne'
  linarith only [he, hcost, congrArg (fun z => 2*s*L*z) ht']

variable {n b : ℕ}

def pack (x : Box m n) : Bits (m * (4*n)) := fun t =>
  let z := finProdFinEquiv.symm t
  decide (z.2.val < (x z.1).val)

def blockMean (m b : ℕ) (z : Stream (m*b)) : Stream m := fun i =>
  (b : ℝ)⁻¹ * ∑ r : Fin b, z (finProdFinEquiv (i,r))

lemma pack_step (x : Box m n) (j : Fin m) (k : ℕ) (hk : k < 4*n) :
    let a := finProdFinEquiv (j, (⟨k,hk⟩ : Fin (4*n)))
    let u := pack (atLevel x j k)
    let v := pack (atLevel x j (k+1))
    bitAdj v u ∧ ∀ t, count v t - count u t = if a ≤ t then 1 else 0 := by
  intro a u v
  have he : ∀ i, i ≠ a → v i = u i := by
    intro i hi
    obtain ⟨⟨l,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    by_cases h : l = j
    · subst l
      have hr : r.val ≠ k := fun he => hi (by simp [a, show r = ⟨k,hk⟩ from Fin.ext he])
      simp only [u,v,pack,Equiv.symm_apply_apply,atLevel,Function.update_self]
      congr 1
      exact propext (by omega)
    · simp [v,u,pack,atLevel,h]
  refine ⟨⟨a,he⟩, fun t => ?_⟩
  unfold count
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · have hv : v a = true := by simp [v,a,pack,atLevel,hk]
    have hu : u a = false := by simp [u,a,pack,atLevel]
    simp [embed, hv, hu]
  · intro l _ hl; simp [embed, he l hl]
  · simp

lemma block_order {i j : Fin m} (h : i ≠ j) (r k : Fin b) :
    finProdFinEquiv (j,k) ≤ finProdFinEquiv (i,r) ↔ j.val ≤ i.val := by
  simp only [Fin.le_def, finProdFinEquiv_apply_val]
  rcases lt_or_gt_of_ne h with hlt|hlt
  · have hh := Nat.mul_le_mul_left b (show i.val + 1 ≤ j.val from hlt)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  · have hh := Nat.mul_le_mul_left b (show j.val + 1 ≤ i.val from hlt)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega

def residual (x : Box m n) (y : Stream (m*(4*n))) :=
  blockMean m (4*n) (y - count (pack x))

lemma residual_step (x : Box m n) (j : Fin m) (k : ℕ) (hk : k < 4*n)
    (y : Stream (m*(4*n))) (i : Fin m) (hi : i ≠ j) :
    residual (atLevel x j k) y i = residual (atLevel x j (k+1)) y i + prefixSum m i j := by
  have he (r : Fin (4*n)) :
      (y - count (pack (atLevel x j k))) (finProdFinEquiv (i,r)) =
      (y - count (pack (atLevel x j (k+1)))) (finProdFinEquiv (i,r)) + prefixSum m i j := by
    have hh := (pack_step x j k hk).2 (finProdFinEquiv (i,r))
    simp only [block_order hi] at hh
    simp only [Pi.sub_apply,prefixSum]
    linarith
  unfold residual blockMean
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hb : (4*n : ℕ) ≠ 0 := by omega
  rw [mul_add, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hb)]

lemma mean_energy (hb : 0 < b) (z : Stream (m*b)) :
    energy (blockMean m b z) ≤ (b:ℝ)⁻¹ * energy z := by
  unfold energy
  rw [← Equiv.sum_comp finProdFinEquiv (fun i => z i ^ 2), Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin b => (1:ℝ))
    (fun r => z (finProdFinEquiv (i,r)))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at h
  unfold blockMean
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  field_simp

lemma residual_mem {M : Bits (m*(4*n)) → Measure (Stream (m*(4*n)))} {r : ℝ}
    (hr : AvgAtMost M count r) (x : Box m n) (i : Fin m) :
    MemLp (fun y => residual x y i) 2 (M (pack x)) :=
  (memLp_finsetSum Finset.univ (fun j _ => error_mem hr (pack x)
    (finProdFinEquiv (i,j)))).const_mul _

lemma residual_risk (hn : 0 < n) {M : Bits (m*(4*n)) → Measure (Stream (m*(4*n)))} {r : ℝ}
    (hr : AvgAtMost M count r) (x : Box m n) :
    (∑ i, ∫ y, residual x y i ^ 2 ∂M (pack x)) ≤ m * r^2 := by
  have hi := fun i => (residual_mem hr x i).integrable_sq
  have hj := (hr.2 (pack x)).1
  have hh := (hr.2 (pack x)).2
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  rw [← integral_finsetSum _ (fun i _ => hj i)] at hh
  have h := integral_mono (integrable_finsetSum _ (fun i _ => hi i))
    ((integrable_finsetSum _ (fun i _ => hj i)).const_mul ((↑(4*n : ℕ) : ℝ)⁻¹))
    (fun y => mean_energy (m := m) (b := 4*n) (by positivity) (y - count (pack x)))
  rw [integral_const_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_)
  push_cast
  field_simp

/-- All binary mechanisms, divisible horizon. The same lower bound applies
to a uniform coordinate guarantee by MaxAtMost.avg. -/
theorem binary_lower_orderTwo (hn : 0 < n) (hm : 0 < m) {ρ r : ℝ} (hρ : 0 < ρ)
    {M : Bits (m*(4*n)) → Measure (Stream (m*(4*n)))} (hM : ProbRDP M bitAdj 2 (2*ρ))
    (hr : AvgAtMost M count r) :
    ((log m - 1) * (1 - 1 / total n)) / π / √(exp (2*ρ)-1 + 80 / (n:ℝ)^2) ≤ r := by
  apply finite_prior hn hr.1 (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  intro s hs
  exact box_lower hn hm (fun x => M (pack x)) (fun _ => hM.1 _) hρ.le
    (fun x j k hk => hM.2.2.2 _ _ (pack_step x j k hk).1)
    residual (residual_mem hr) residual_step (residual_risk hn hr) s hs

theorem binary_lower (hn : 0 < n) (hm : 0 < m) {ρ r : ℝ} (hρ : 0 < ρ)
    {M : Bits (m*(4*n)) → Measure (Stream (m*(4*n)))} (hM : ProbZCDP M bitAdj ρ)
    (hr : AvgAtMost M count r) :
    ((log m - 1) * (1 - 1 / total n)) / π / √(exp (2*ρ)-1 + 80 / (n:ℝ)^2) ≤ r :=
  binary_lower_orderTwo hn hm hρ (zcdp_two hM) hr

def Unbiased (M : Bits T → Measure (Stream T)) : Prop :=
  ∀ x i, (∫ y, y i ∂M x) = count x i

def pulse (j : Fin T) : Bits T := fun i => decide (i = j)

lemma pulse_step (j : Fin T) :
    bitAdj (pulse j) (fun _ => false) ∧ ∀ i, count (pulse j) i = prefixSum T i j := by
  refine ⟨⟨j, fun i hi => by simp [pulse,hi]⟩, fun i => ?_⟩
  unfold count
  rw [Finset.sum_eq_single j]
  · simp [pulse,embed,prefixSum]
  · intro l _ hl; simp [pulse,embed,hl]
  · simp

theorem unbiased_lower_orderTwo (hT : 0 < T) {ρ r : ℝ} (hρ : 0 < ρ)
    {M : Bits T → Measure (Stream T)} (hM : ProbRDP M bitAdj 2 (2*ρ))
    (hu : Unbiased M) (hr : AvgAtMost M count r) :
    (log T - 1) / π / √(exp (2*ρ)-1) ≤ r := by
  apply optimize hr.1 (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  intro s hs
  let o : Bits T := fun _ => false
  have : ∀ x, IsProbabilityMeasure (M x) := hM.1
  have ho : count o = 0 := by ext; simp [count,embed,o]
  have hi (x : Bits T) (i : Fin T) : MemLp (fun y => y i) 2 (M x) := by
    have h := (error_mem hr x i).add (memLp_const (count x i))
    simpa [Pi.add_def] using h
  have he (j : Fin T) (x : Bits T) :
      (∫ y, direction s j y ∂M x) = direction s j (count x) := by
    unfold direction
    rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
      ((hi x i).integrable (by norm_num)).const_mul (skew T i j))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, hu x i]
  have h (j : Fin T) : 2 * (s * slope T j) ≤ (∫ y, direction s j y ^ 2 ∂M o) +
      (exp (2*ρ)-1) := by
    have hh := score_bound hρ.le (hM.2.2.2 (pulse j) o (pulse_step j).1)
      (direction s j) (direction_mem (E := id) (hi o) s j) 1
    rw [he, he, ho] at hh
    simpa [direction,slope,(pulse_step j).2] using hh
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  have hd : (∑ j, slope T j) = frobInner (prefixSum T) (skew T) := by
    unfold slope frobInner
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← Finset.mul_sum, ← Finset.mul_sum, hd, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  have hv := (hr.2 o).2
  simp only [ho, Pi.zero_apply, sub_zero] at hv
  have hg := (direction_risk (E := id) (hi o) s).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  simp only [id_eq] at hg
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hT : (0 : ℝ) < T)
  linarith only [hb,hg,mul_le_mul_of_nonneg_left (skew_pairing_lower hT) hs]

theorem unbiased_lower (hT : 0 < T) {ρ r : ℝ} (hρ : 0 < ρ)
    {M : Bits T → Measure (Stream T)} (hM : ProbZCDP M bitAdj ρ)
    (hu : Unbiased M) (hr : AvgAtMost M count r) :
    (log T - 1) / π / √(exp (2*ρ)-1) ≤ r :=
  unbiased_lower_orderTwo hT hρ (zcdp_two hM) hu hr

def partition (m b : ℕ) (hb : 0 < b) (t : Fin (m*b)) : Fin m :=
  ⟨t.val / b, (Nat.div_lt_iff_lt_mul hb).mpr t.isLt⟩

lemma partition_mono (m b : ℕ) (hb : 0 < b) : Monotone (partition m b hb) :=
  fun _ _ h => Nat.div_le_div_right h

lemma partition_size (m b : ℕ) (hb : 0 < b) (t : Fin (m*b)) :
    (partialBlock (partition m b hb) t).card ≤ b := by
  let f := fun j : Fin (m*b) => j.val % b
  have hi : Set.InjOn f (↑(partialBlock (partition m b hb) t)) := by
    intro i hi j hj he
    have hd := congrArg Fin.val (((Finset.mem_filter.mp hi).2.2).trans
      ((Finset.mem_filter.mp hj).2.2).symm)
    change i.val / b = j.val / b at hd
    change i.val % b = j.val % b at he
    apply Fin.ext
    have h := Nat.mod_add_div i.val b
    rw [he,hd,Nat.mod_add_div] at h
    exact h.symm
  rw [← Finset.card_image_of_injOn hi]
  apply le_trans _ (Finset.card_range b).le
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (Nat.mod_lt _ hb)

def gaussianVariance (m : ℕ) (ρ : ℝ) : ℝ≥0 := (mass m / (2*ρ)).toNNReal

theorem blocked_upper (hm : 0 < m) (hb : 0 < b) {ρ : ℝ} (hρ : 0 < ρ) :
    let M := Mblock (partition m b hb) (gaussianVariance m ρ)
    let r := √(mass m ^ 2 / (2*ρ) + (b / (2:ℝ))^2)
    ProbZCDP M bitAdj ρ ∧ Causal M ∧ MaxAtMost M count r ∧ AvgAtMost M count r := by
  have hp := div_pos (mass_pos hm) (show 0 < 2*ρ by positivity)
  have hv : (gaussianVariance m ρ : ℝ) = mass m / (2*ρ) := Real.coe_toNNReal _ hp.le
  have hz : gaussianVariance m ρ ≠ 0 := by
    intro h; rw [h,NNReal.coe_zero] at hv; exact hp.ne hv
  have h := block_error (partition_mono m b hb) (gaussianVariance m ρ) (partition_size m b hb)
  rw [hv, show mass m / (2*ρ) * mass m = mass m ^ 2 / (2*ρ) by ring] at h
  exact ⟨block_private _ hρ hz hv.ge, block_causal (partition_mono m b hb) _, h, h.avg⟩

/-- Dimensionless center of the binary second-order interval. -/
def center (L : ℝ) := (log L - log (log L) / 2) / π

lemma log_blocks {μ : ℝ} (hm : 0 < m) (hb : 0 < b) (hμ : 0 < μ)
    (hz : 1 ≤ log (μ * (m*b : ℕ)))
    (hlo : √(log (μ * (m*b : ℕ))) / 2 ≤ μ*b)
    (hhi : μ*b ≤ √(log (μ * (m*b : ℕ)))) :
    let L := μ * (m*b : ℕ)
    center L ≤ log m / π ∧ log m / π ≤ center L + 1 / π ∧
    log L ≤ 2 * π * center L := by
  let L := μ * (m*b : ℕ)
  have hl : log L = log (μ*b) + log m := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    unfold L; push_cast; ring_nf
  have hp : 0 < log L := zero_lt_one.trans_le hz
  have h1 := Real.log_le_log (by positivity) hhi
  have h2 := Real.log_le_log (show 0 < √(log L) / 2 by positivity) hlo
  change log (μ*b) ≤ log √(log L) at h1
  rw [Real.log_sqrt hp.le] at h1
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hp.le] at h2
  change center L ≤ _ ∧ _ ≤ center L + _ ∧ log L ≤ 2 * π * center L
  unfold center
  rw [div_le_div_iff_of_pos_right pi_pos, ← add_div, div_le_div_iff_of_pos_right pi_pos,
    ← mul_div_assoc, le_div_iff₀ pi_pos]
  exact ⟨by linarith, by linarith [Real.log_two_lt_d9],
    by linarith [pi_pos, mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hp) pi_pos.le]⟩

theorem second_order_upper {μ : ℝ} (hm : 0 < m) (hb : 0 < b) (hμ : 0 < μ)
    (hz : 1 ≤ log (μ * (m*b : ℕ)))
    (hlo : √(log (μ * (m*b : ℕ))) / 2 ≤ μ*b)
    (hhi : μ*b ≤ √(log (μ * (m*b : ℕ)))) :
    let M := Mblock (partition m b hb) (gaussianVariance m (μ^2/2))
    let R := (center (μ * (m*b : ℕ)) + 3) / μ
    ProbZCDP M bitAdj (μ^2/2) ∧ Causal M ∧ MaxAtMost M count R ∧ AvgAtMost M count R := by
  intro M R
  let L := μ * (m*b : ℕ)
  obtain ⟨_,hlog,hl⟩ := log_blocks hm hb hμ hz hlo hhi
  have hc : 0 < center L := pos_of_mul_pos_right
    (lt_of_lt_of_le (zero_lt_one.trans_le hz) hl) (by positivity)
  have hm2 : mass m ≤ center L + 2 := by
    have hu := mass_upper m
    rw [add_div] at hu
    have hπ : 1 / π ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [pi_gt_three])
    change log m / π ≤ center L + _ at hlog
    linarith
  obtain ⟨hpriv,hcaus,hmax,_⟩ := blocked_upper hm hb (show 0 < μ^2/2 by positivity)
  have hp : 0 < R := div_pos (add_pos hc (by norm_num)) hμ
  have he : √(mass m ^ 2 / (2 * (μ^2/2)) + (b / (2:ℝ))^2) ^ 2 ≤ R^2 := by
    rw [Real.sq_sqrt (by positivity), show 2 * (μ^2/2) = μ^2 by ring]
    have hb2 := pow_le_pow_left₀ (by positivity) hhi 2
    rw [Real.sq_sqrt (zero_le_one.trans hz)] at hb2
    change (μ * b)^2 ≤ log L at hb2
    have h3 := hb2.trans hl
    have h4 := mul_le_mul_of_nonneg_right pi_lt_four.le hc.le
    have hh := pow_le_pow_left₀ (mass_pos hm).le hm2 2
    change _ ≤ ((center L + 3) / μ)^2
    field_simp
    linarith
  have hr : MaxAtMost M count R := ⟨hp.le, fun x i =>
    ⟨(hmax.2 x i).1, (hmax.2 x i).2.trans he⟩⟩
  exact ⟨hpriv, hcaus, hr, hr.avg⟩

lemma denominator_bound {μ z : ℝ} (hn : 0 < n) (hμ : 0 < μ) (hz : 1 ≤ z)
    (hsmall : μ^2 * z ≤ 1/64) (hlo : √z / 2 ≤ μ * (4*n : ℕ)) :
    z ≤ total n ∧ √(exp (μ^2)-1 + 80 / (n:ℝ)^2) ≤ μ * (1 + 2561/z) := by
  have hp := zero_lt_one.trans_le hz
  have hl := pow_le_pow_left₀ (by positivity) hlo 2
  rw [div_pow, Real.sq_sqrt hp.le] at hl
  push_cast at hl
  have h1 : z ≤ 64*μ^2*(n:ℝ)^2 := by linarith
  have h2 : z ≤ (n:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right h1 hp.le, mul_le_mul_of_nonneg_right hsmall
      (sq_nonneg (n:ℝ))]
  refine ⟨h2.trans ((le_self_pow₀ (Nat.one_le_cast.mpr hn) (by decide : 3 ≠ 0)).trans
    (total_ge n)), ?_⟩
  have h3 : μ^2 ≤ 1/64 := by nlinarith [sq_nonneg μ]
  have h4 : exp (μ^2) - 1 ≤ μ^2 * (1 + 1/z) := by
    have hu := Real.exp_bound_div_one_sub_of_interval (sq_nonneg μ)
      (by linarith : μ^2 < 1)
    rw [sub_le_iff_le_add]
    refine hu.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - μ^2)]
    field_simp
    linarith [sq_nonneg μ, mul_le_mul_of_nonneg_left hsmall (sq_nonneg μ),
      mul_le_mul_of_nonneg_left h3 (sq_nonneg μ)]
  have h5 : 80 / (n:ℝ)^2 ≤ μ^2 * (5120/z) := by
    field_simp
    linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (add_le_add h4 h5).trans ?_⟩
  rw [mul_pow, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  field_simp
  linarith

/-- Uniform second-order lower bound on the same aligned horizons as the upper
bound, in an explicit high-privacy subregime. The additive constant is loose. -/
theorem second_order_lower_orderTwo {μ r : ℝ} (hm : 0 < m) (hn : 0 < n) (hμ : 0 < μ)
    (hz : 1 ≤ log (μ * (m*(4*n) : ℕ)))
    (hsmall : μ^2 * log (μ * (m*(4*n) : ℕ)) ≤ 1/64)
    (hlo : √(log (μ * (m*(4*n) : ℕ))) / 2 ≤ μ * (4*n : ℕ))
    (hhi : μ * (4*n : ℕ) ≤ √(log (μ * (m*(4*n) : ℕ))))
    {M : Bits (m*(4*n)) → Measure (Stream (m*(4*n)))}
    (hM : ProbRDP M bitAdj 2 (2*(μ^2/2))) (hr : AvgAtMost M count r) :
    (center (μ * (m*(4*n) : ℕ)) - 2563) / μ ≤ r := by
  let L := μ * (m*(4*n) : ℕ)
  let z := log L
  have hp : 0 < z := zero_lt_one.trans_le hz
  have hc : center L ≤ z := by
    change (z - log z / 2) / π ≤ z
    rw [div_le_iff₀ pi_pos]
    linarith [log_nonneg hz, mul_le_mul_of_nonneg_left pi_gt_three.le hp.le]
  have hlog : center L ≤ log m / π := (log_blocks hm (by positivity) hμ hz hlo hhi).1
  obtain ⟨ht,hd⟩ := denominator_bound hn hμ hz hsmall hlo
  have ht1 := hz.trans ht
  have htp := hp.trans_le ht
  have hrisk := binary_lower_orderTwo hn hm (by positivity) hM hr
  rw [show 2 * (μ^2/2) = μ^2 by ring, div_le_iff₀ (by
    have := sub_pos.mpr (Real.one_lt_exp_iff.mpr (pow_pos hμ 2))
    positivity)] at hrisk
  have hu := hrisk.trans (mul_le_mul_of_nonneg_left hd hr.1)
  have he : center L - 2 ≤ (log m - 1) * (1 - 1 / total n) / π := by
    have hi : 0 ≤ 1 - 1 / total n := sub_nonneg.mpr (one_div_le_one_div_of_le
      zero_lt_one ht1 |>.trans (by norm_num))
    have hj : center L - 1 ≤ (log m - 1) / π := by
      rw [sub_div]; linarith [show 1 / π ≤ 1 from (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])]
    rw [mul_div_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hj hi)
    have hk : (center L - 1) / total n ≤ 1 := (div_le_iff₀ htp).mpr (by linarith)
    linarith [show (center L - 1)*(1 / total n) = (center L - 1)/total n by ring]
  rw [div_le_iff₀ hμ]
  change center L - 2563 ≤ r * μ
  by_contra! h
  have hv : r*μ ≤ z := by linarith
  have hw := he.trans hu
  change center L - 2 ≤ r * (μ * (1 + 2561/z)) at hw
  field_simp at hw
  linarith [mul_lt_mul_of_pos_right h hp]

theorem second_order_lower {μ r : ℝ} (hm : 0 < m) (hn : 0 < n) (hμ : 0 < μ)
    (hz : 1 ≤ log (μ * (m*(4*n) : ℕ)))
    (hsmall : μ^2 * log (μ * (m*(4*n) : ℕ)) ≤ 1/64)
    (hlo : √(log (μ * (m*(4*n) : ℕ))) / 2 ≤ μ * (4*n : ℕ))
    (hhi : μ * (4*n : ℕ) ≤ √(log (μ * (m*(4*n) : ℕ))))
    {M : Bits (m*(4*n)) → Measure (Stream (m*(4*n)))}
    (hM : ProbZCDP M bitAdj (μ^2/2)) (hr : AvgAtMost M count r) :
    (center (μ * (m*(4*n) : ℕ)) - 2563) / μ ≤ r :=
  second_order_lower_orderTwo hm hn hμ hz hsmall hlo hhi (zcdp_two hM) hr

section SpecAuditWitnesses

theorem reject_zero (T : ℕ) (ρ : ℝ) :
    ¬ ProbZCDP (fun _ : Bits T => (0 : Measure (Stream T))) bitAdj ρ :=
  zero_measure_not_probZCDP _ _

theorem reject_exact (hT : 0 < T) (ρ : ℝ) :
    ¬ ProbZCDP (fun x : Bits T => Measure.dirac (count x)) bitAdj ρ := by
  let j : Fin T := ⟨0,hT⟩
  have he : count (pulse j) ≠ count (fun _ => false) := by
    intro h
    have hh := (pulse_step j).2 j
    rw [h] at hh
    simp [prefixSum, count, embed] at hh
  exact fun h => deterministic_not_zcdp (pulse_step j).1 he ρ h.2.2

def peek (x : Bits 2) : Measure (Stream 2) := Measure.dirac (fun _ => embed x 1)

theorem reject_peek : ¬ Causal peek := by
  intro h
  have he := h 0 (pulse 1) (fun _ => false) (by intro j hj; fin_cases j <;> simp_all [pulse])
  unfold peek at he
  rw [Measure.map_dirac, Measure.map_dirac] at he
  have hh := congrArg (fun μ : Measure (Stream 2) => μ {y | y 0 = 1}) he
  simp [Measure.dirac_apply, Set.indicator, truncateAt, pulse, embed] at hh

lemma full_count (t : Fin T) : count (fun _ => true) t = t.val + (1:ℝ) := by
  simp only [count, embed, ite_true, Finset.sum_boole]
  rw [show Finset.univ.filter (fun j => j ≤ t) = Finset.Iic t by ext; simp, Fin.card_Iic]
  push_cast; rfl

/-- Input-independent laws cannot beat T/4 even for the average metric. -/
theorem independent_lower (hT : 0 < T) {P : Measure (Stream T)} [IsProbabilityMeasure P]
    {r : ℝ} (h : AvgAtMost (fun _ => P) count r) : T / (4:ℝ) ≤ r := by
  let o : Bits T := fun _ => false
  let u : Bits T := fun _ => true
  have ho : count o = 0 := by ext; simp [o,count,embed]
  have he (t : Fin T) :
      T * ((t.val : ℝ) + 1) - (T:ℝ)^2 / 4 ≤
      2 * (∫ y, (y t - count o t)^2 ∂P) + 2 * (∫ y, (y t - count u t)^2 ∂P) := by
    have hi := (h.2 o).1 t
    have hj := (h.2 u).1 t
    have ha := integral_mono (μ := P)
      (integrable_const ((T:ℝ) * (t.val + 1 : ℝ) - (T:ℝ)^2 / 4))
      ((hi.const_mul 2).add (hj.const_mul 2)) (fun y => by
        simp only [Pi.add_apply, ho, Pi.zero_apply, u, full_count]
        nlinarith [sq_nonneg (2*y t - (t.val + 1:ℝ)),
          sq_nonneg ((t.val+1:ℝ) - T/2)])
    simpa only [integral_add (hi.const_mul 2) (hj.const_mul 2), integral_const_mul,
      integral_const,probReal_univ,one_smul,Pi.add_apply] using ha
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => he t)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
  have hs : (∑ i : Fin T, (i.val:ℝ)) * 2 = T * ((T:ℝ)-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ))]
    have h' := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two T)
    simpa only [Nat.cast_mul,Nat.cast_sum,Nat.cast_two,Nat.cast_sub hT,Nat.cast_one] using h'
  apply le_of_sq_le_sq _ h.1
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hT : (0 : ℝ) < T)
  linarith only [hh, (h.2 o).2, (h.2 u).2, congrArg (fun z => (T:ℝ)*z) hs,
    sq_nonneg (T:ℝ)]

lemma concrete_lower :
    1600 < (log (65536 : ℝ) - 1) / π / √(exp (2*(1/524288))-1) := by
  have hl : 11 < log (65536 : ℝ) := by
    rw [show (65536:ℝ) = 2^16 by norm_num,Real.log_pow]
    norm_num; linarith [Real.log_two_gt_d9]
  have hs : √(exp (2*(1/524288))-1) ≤ 1/510 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith [Real.exp_bound_div_one_sub_of_interval
        (by norm_num : (0:ℝ) ≤ 2*(1/524288)) (by norm_num)]
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 2*(1/524288)))
  rw [lt_div_iff₀ (by positivity), lt_div_iff₀ pi_pos]
  linarith [mul_le_mul_of_nonneg_right hs pi_pos.le, Real.pi_lt_d2]

theorem concrete_upper :
    √(mass 64 ^ 2 / (2*(1/524288)) + (1024 / (2:ℝ))^2) < 1500 := by
  have hl : log (64:ℝ) < 4.2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have hu : mass 64 ≤ 2.7 := by
    apply (mass_upper _).trans
    norm_num
    rw [← le_sub_iff_add_le', div_le_iff₀ pi_pos]
    linarith [Real.pi_gt_d2]
  rw [Real.sqrt_lt (by positivity) (by norm_num)]
  have h2 := pow_le_pow_left₀ (mass_pos (by decide : 0 < 64)).le hu 2
  norm_num at h2 ⊢
  linarith

theorem strict_separation :
    (∃ M : Bits 65536 → Measure (Stream 65536), ProbZCDP M bitAdj (1/524288) ∧ Causal M ∧
      ∃ r : ℝ, r < 1500 ∧ MaxAtMost M count r ∧ AvgAtMost M count r) ∧
    (∀ M : Bits 65536 → Measure (Stream 65536), ProbZCDP M bitAdj (1/524288) →
      Unbiased M → ∀ r, AvgAtMost M count r → 1600 < r) ∧
    (∀ M : Integers 65536 → Measure (Stream 65536), ProbZCDP M intAdj (1/524288) →
      ∀ r, AvgAtMost M intCount r → 1600 < r) ∧
    (∀ P : Measure (Stream 65536), IsProbabilityMeasure P →
      ∀ r, AvgAtMost (fun _ => P) count r → 16384 ≤ r) := by
  obtain ⟨hp,hc,hm,ha⟩ := blocked_upper (by decide : 0 < 64) (by decide : 0 < 1024)
    (by norm_num : (0:ℝ) < 1/524288)
  refine ⟨⟨_,hp,hc,_,concrete_upper,hm,ha⟩, ?_, ?_, ?_⟩
  · intro M h hu r hr
    exact concrete_lower.trans_le (unbiased_lower (by decide) (by norm_num) h hu hr)
  · intro M h r hr
    exact concrete_lower.trans_le (integer_lower (by decide) (by norm_num) h hr)
  · intro P h r hr
    have := independent_lower (by decide) (P := P) hr
    norm_num at this
    exact this

end SpecAuditWitnesses

section TradeoffTransfer
open Set
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {P Q : Measure Ω} {U V : Measure Ξ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
variable [IsProbabilityMeasure U] [IsProbabilityMeasure V]

/-- Hockey-stick profile with multiplicative threshold t. -/
def gap (P Q : Measure Ω) (t : ℝ) :=
  ∫ y, max ((P.rnDeriv Q y).toReal - t) 0 ∂Q

lemma gap_nonneg (P Q : Measure Ω) (t : ℝ) : 0 ≤ gap P Q t :=
  integral_nonneg fun _ => le_max_right _ _

lemma gap_integrable (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (t : ℝ) :
    Integrable (fun y => max ((P.rnDeriv Q y).toReal - t) 0) Q :=
  (Measure.integrable_toReal_rnDeriv.sub (integrable_const t)).pos_part

lemma gap_attained (h : P ≪ Q) (t : ℝ) :
    ∃ S : Set Ω, MeasurableSet S ∧ gap P Q t = P.real S - t * Q.real S := by
  let S := {y | t ≤ (P.rnDeriv Q y).toReal}
  have hs : MeasurableSet S :=
    measurableSet_le measurable_const (Measure.measurable_rnDeriv _ _).ennreal_toReal
  refine ⟨S,hs,?_⟩
  have he : (fun y => max ((P.rnDeriv Q y).toReal - t) 0) =
      S.indicator (fun y => (P.rnDeriv Q y).toReal - t) := by
    funext y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, max_eq_left (sub_nonneg.mpr hy)]
    · rw [indicator_of_notMem hy, max_eq_right (sub_nonpos.mpr (le_of_not_ge hy))]
  rw [gap, he, integral_indicator hs, integral_sub Measure.integrable_toReal_rnDeriv.integrableOn
    (integrableOn_const (measure_ne_top _ _)), Measure.setIntegral_toReal_rnDeriv h, setIntegral_const,
    smul_eq_mul, mul_comm]

lemma gap_dominates (h : P ≪ Q) (t : ℝ) (S : Set Ω) :
    P.real S - t * Q.real S ≤ gap P Q t := by
  rw [← Measure.setIntegral_toReal_rnDeriv h S, mul_comm, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub Measure.integrable_toReal_rnDeriv.integrableOn
      (integrableOn_const (measure_ne_top _ _))]
  exact (integral_mono (Measure.integrable_toReal_rnDeriv.integrableOn.sub
    (integrableOn_const (measure_ne_top _ _))) (gap_integrable P Q t).integrableOn
      (fun _ => le_max_left _ _)).trans (setIntegral_le_integral (gap_integrable P Q t)
        (Filter.Eventually.of_forall fun _ => le_max_right _ _))

theorem gap_iff (h : P ≪ Q) (ε δ : ℝ) (hd : 0 ≤ δ) :
    gap P Q (exp ε) ≤ δ ↔ ∀ t ∈ Icc (0:ℝ) 1, epsDeltaTradeoff ε δ t ≤ tradeoffFn Q P t := by
  rw [← approxDP_pair_iff_tradeoffFn Q P hd]
  have he (S : Set Ω) :
      P S ≤ ENNReal.ofReal (exp ε) * Q S + ENNReal.ofReal δ ↔
      P.real S - exp ε * Q.real S ≤ δ := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness), ENNReal.toReal_add
      (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
      ENNReal.toReal_ofReal hd]
    unfold Measure.real
    constructor <;> intro hh <;> linarith
  constructor
  · intro hh S _
    exact (he S).mpr ((gap_dominates h _ S).trans hh)
  · intro hh
    obtain ⟨S,hs,eq⟩ := gap_attained h (exp ε)
    rw [eq]
    exact (he S).mp (hh S hs)

lemma triangle_area {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (r - t)) = ENNReal.ofReal (r^2 / 2) := by
  have h : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (r - t)) =
      ∫⁻ t in Ioc (0:ℝ) r, ENNReal.ofReal (r-t) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro t
    by_cases ht : t ≤ r
    · simp [Set.indicator,ht]
    · simp [Set.indicator,ht, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_ge ht))]
  have hi : IntegrableOn (fun t : ℝ => r-t) (Ioc 0 r) :=
    (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [h, ← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioc).mono (fun _ ht => sub_nonneg.mpr ht.2)),
    ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_sub
      intervalIntegrable_const (show IntervalIntegrable (fun x : ℝ => x) volume 0 r from continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  congr 1; simp; ring

theorem integrated_gap (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (gap P Q t)) =
      (∫⁻ y, (P.rnDeriv Q y)^2 ∂Q) * ENNReal.ofReal (1/2) := by
  have he (t : ℝ) : ENNReal.ofReal (gap P Q t) =
      ∫⁻ y, ENNReal.ofReal ((P.rnDeriv Q y).toReal - t) ∂Q := by
    rw [gap, ofReal_integral_eq_lintegral_ofReal (gap_integrable P Q t)
      (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (show (0:ℝ≥0∞) ≤ ENNReal.ofReal _ from bot_le)]
  have hm : Measurable (fun z : ℝ × Ω => ENNReal.ofReal ((P.rnDeriv Q z.2).toReal - z.1)) :=
    (((Measure.measurable_rnDeriv _ _).ennreal_toReal.comp measurable_snd).sub
      measurable_fst).ennreal_ofReal
  simp_rw [he]
  rw [lintegral_lintegral_swap (show AEMeasurable (Function.uncurry
    (fun t : ℝ => fun y => ENNReal.ofReal ((P.rnDeriv Q y).toReal - t))) _ from hm.aemeasurable),
    ← lintegral_mul_const _ ((Measure.measurable_rnDeriv P Q).pow_const 2)]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top P Q] with y hy
  rw [triangle_area ENNReal.toReal_nonneg, div_eq_mul_one_div, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne]

theorem tradeoff_second_moment (ha : U ≪ V) (hac : P ≪ Q)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, tradeoffFn V U t ≤ tradeoffFn Q P t) :
    (∫⁻ y, (P.rnDeriv Q y)^2 ∂Q) ≤ ∫⁻ y, (U.rnDeriv V y)^2 ∂V := by
  have hh : ∀ t ∈ Ioi (0:ℝ), gap P Q t ≤ gap U V t := by
    intro t ht0
    have hu := (gap_iff ha (log t) _ (gap_nonneg U V (exp (log t)))).mp le_rfl
    have hdp := (gap_iff hac (log t) _ (gap_nonneg U V (exp (log t)))).mpr
      (fun a h => (hu a h).trans (ht a h))
    rwa [Real.exp_log ht0] at hdp
  have hi := setLIntegral_mono' measurableSet_Ioi
    (μ := volume) (fun t h => ENNReal.ofReal_le_ofReal (hh t h))
  rw [integrated_gap, integrated_gap] at hi
  exact (ENNReal.mul_le_mul_iff_left (by positivity : ENNReal.ofReal (1/2) ≠ 0)
    ENNReal.ofReal_ne_top).mp hi

omit [IsProbabilityMeasure Q] in
lemma ac_of_tradeoff_one (h : 1 ≤ tradeoffFn Q P 0) : P ≪ Q := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hs he
  have hu : tradeoffFn Q P 0 ≤ 1 - P.real S := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨φ,hφ,hb,_,rfl⟩
      have hi : Integrable φ P := Integrable.of_bound hφ.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)
      have := integral_mono hi (integrable_const (1:ℝ)) fun x => (hb x).2
      simpa using sub_nonneg.mpr this
    · refine ⟨S.indicator (fun _ => 1), measurable_const.indicator hs, ?_, ?_, ?_⟩
      · intro x; by_cases hx : x ∈ S <;> simp [hx]
      · simp [integral_indicator hs,measureReal_def,he]
      · simp [integral_indicator hs]
  have hz : P.real S = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top _ _)

open DPTheory.Paper03

theorem gdp_order_two {μ : ℝ} (ht : ∀ t ∈ Icc (0:ℝ) 1, gaussianTradeoff μ t ≤ tradeoffFn Q P t) :
    renyiDiv 2 P Q ≤ ENNReal.ofReal (2*(μ^2/2)) := by
  have ha := ac_of_tradeoff_one ((gaussianTradeoff_zero_eq_one μ).symm.le.trans
    (ht 0 ⟨le_rfl,zero_le_one⟩))
  let U := gaussianReal μ 1
  let V := gaussianReal 0 1
  have hu : U ≪ V := gaussianReal_absolutelyContinuous _ _ one_ne_zero
  have hi := tradeoff_second_moment hu ha ht
  have he : renyiDiv 2 U V = ENNReal.ofReal (2*(μ^2/2)) := by
    unfold U V
    rw [renyiDiv_gaussianReal (by norm_num) _ _ one_ne_zero,NNReal.coe_one,sub_zero]
    congr 1; ring
  rw [← he]
  simp only [renyiDiv, show (1:ℝ) < 2 by norm_num, ha, hu, ite_true, ENNReal.rpow_two,
    show (2-1:ℝ) = 1 by norm_num, inv_one, one_mul]
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact (h2 (top_unique (h1 ▸ hi))).elim
  · exact le_top
  · by_cases hz : (∫⁻ y, (P.rnDeriv Q y)^2 ∂Q) = 0
    · simp [hz]
    exact ENNReal.ofReal_le_ofReal (Real.log_le_log (ENNReal.toReal_pos hz h1)
      (ENNReal.toReal_mono h3 hi))

end TradeoffTransfer

lemma gdp_two {X Y : Type} [MeasurableSpace Y] {M : X → Measure Y} {A : X → X → Prop}
    {μ : ℝ} (h : ProbFDP M A (Paper03.gaussianTradeoff μ)) :
    ProbRDP M A 2 (2*(μ^2/2)) := by
  have : ∀ x, IsProbabilityMeasure (M x) := h.1
  exact ⟨h.1, by positivity, by norm_num, fun x y hxy => gdp_order_two (h.2.2 x y hxy)⟩


theorem integer_lower_gdp (hT : 0 < T) {μ r : ℝ} (hμ : 0 < μ)
    {M : Integers T → Measure (Stream T)} (hM : ProbFDP M intAdj (Paper03.gaussianTradeoff μ))
    (hr : AvgAtMost M intCount r) :
    (log T - 1) / π / √(exp (2*(μ^2/2))-1) ≤ r :=
  integer_lower_orderTwo hT (by positivity) (gdp_two hM) hr


theorem binary_lower_gdp (hn : 0 < n) (hm : 0 < m) {μ r : ℝ} (hμ : 0 < μ)
    {M : Bits (m*(4*n)) → Measure (Stream (m*(4*n)))} (hM : ProbFDP M bitAdj (Paper03.gaussianTradeoff μ))
    (hr : AvgAtMost M count r) :
    ((log m - 1) * (1 - 1 / total n)) / π / √(exp (2*(μ^2/2))-1 + 80 / (n:ℝ)^2) ≤ r :=
  binary_lower_orderTwo hn hm (by positivity) (gdp_two hM) hr


theorem unbiased_lower_gdp (hT : 0 < T) {μ r : ℝ} (hμ : 0 < μ)
    {M : Bits T → Measure (Stream T)} (hM : ProbFDP M bitAdj (Paper03.gaussianTradeoff μ))
    (hu : Unbiased M) (hr : AvgAtMost M count r) :
    (log T - 1) / π / √(exp (2*(μ^2/2))-1) ≤ r :=
  unbiased_lower_orderTwo hT (by positivity) (gdp_two hM) hu hr


theorem second_order_lower_gdp {μ r : ℝ} (hm : 0 < m) (hn : 0 < n) (hμ : 0 < μ)
    (hz : 1 ≤ log (μ * (m*(4*n) : ℕ)))
    (hsmall : μ^2 * log (μ * (m*(4*n) : ℕ)) ≤ 1/64)
    (hlo : √(log (μ * (m*(4*n) : ℕ))) / 2 ≤ μ * (4*n : ℕ))
    (hhi : μ * (4*n : ℕ) ≤ √(log (μ * (m*(4*n) : ℕ))))
    {M : Bits (m*(4*n)) → Measure (Stream (m*(4*n)))}
    (hM : ProbFDP M bitAdj (Paper03.gaussianTradeoff μ)) (hr : AvgAtMost M count r) :
    (center (μ * (m*(4*n) : ℕ)) - 2563) / μ ≤ r :=
  second_order_lower_orderTwo hm hn hμ hz hsmall hlo hhi (gdp_two hM) hr

open DPTheory.Paper03

lemma gaussian_antitone {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    gaussianTradeoff b t ≤ gaussianTradeoff a t := by
  rcases ht.1.eq_or_lt with he|hl
  · rw [← he, gaussianTradeoff_zero_eq_one, gaussianTradeoff_zero_eq_one]
  rcases ht.2.eq_or_lt with he|hu
  · refine (tradeoffFn_le_one_sub _ _ ht).trans ?_
    rw [he, sub_self]
    exact tradeoffFn_nonneg _ _ zero_le_one
  obtain ⟨z,hz⟩ := exists_stdNormalCDF_eq (p := 1-t) ⟨by linarith, by linarith⟩
  rw [show t = 1 - stdNormalCDF z by linarith, gaussianTradeoff_one_sub_cdf ha,
    gaussianTradeoff_one_sub_cdf (ha.trans hab)]
  exact stdNormalCDF_strictMono.monotone (by linarith)

lemma affine_gaussian (u d : Stream T) (v : ℝ≥0) :
    (Measure.pi fun i => gaussianReal (d i) 1).map (fun z i => √(v:ℝ) * z i + u i) =
      Measure.pi fun i => gaussianReal (√(v:ℝ) * d i + u i) v := by
  rw [Measure.pi_map_pi (μ := fun i => gaussianReal (d i) 1)
    (f := fun i z => √(v:ℝ) * z + u i) (fun i => by fun_prop)]
  congr 1; funext i
  rw [show (fun z => √(v:ℝ) * z + u i) = (fun z => z + u i) ∘ (√(v:ℝ) * ·) by rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const, mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)

theorem gaussian_pair {x y : Stream T} {v : ℝ≥0} (hv : v ≠ 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (h : renyiDiv 2 (Measure.pi fun i => gaussianReal (x i) v)
      (Measure.pi fun i => gaussianReal (y i) v) ≤ ENNReal.ofReal (2*(μ^2/2))) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, gaussianTradeoff μ t ≤
      tradeoffFn (Measure.pi fun i => gaussianReal (y i) v)
        (Measure.pi fun i => gaussianReal (x i) v) t := by
  let d : Stream T := fun i => (x i - y i) / √(v:ℝ)
  have hp : (0:ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [renyiDiv_pi_gaussianReal (by norm_num) _ _ hv,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hd : √(∑ i, d i ^ 2) ≤ μ := by
    refine Real.sqrt_le_iff.mpr ⟨hμ,?_⟩
    simp only [d,div_pow,Real.sq_sqrt hp.le,← Finset.sum_div]
    field_simp at h ⊢
    linarith
  intro t ht
  have hg := gaussian_antitone (Real.sqrt_nonneg _) hd ht
  rw [← gaussian_pi_tradeoff_eq d t ht] at hg
  have hm : Measurable (fun z : Stream T => fun i => √(v:ℝ) * z i + y i) := by fun_prop
  refine hg.trans ((tradeoffFn_le_map _ _ hm ht.1).trans_eq ?_)
  rw [affine_gaussian y (fun _ => 0) v, affine_gaussian y d v]
  simp [d, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']

theorem root_gdp {μ : ℝ} (hμ : 0 < μ) {v : ℝ≥0} (hv : v ≠ 0)
    (hc : mass T / (2*(μ^2/2)) ≤ v) :
    ProbFDP (rootRelease T v) SingleEntryAdj (gaussianTradeoff μ) := by
  have hr := pow_le_pow_left₀ (normOneToTwo_nonneg _) (root_norms T).2 2
  rw [Real.sq_sqrt (show 0 ≤ mass T from Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hr
  have h := dpMFEncoderMech_probZCDP (prefixSumSqrt T) hv (show 0 < μ^2/2 by positivity)
    ((div_le_div_of_nonneg_right hr (by positivity)).trans hc)
  refine ⟨fun _ => inferInstance, (isContinuousTradeoff_gaussianTradeoff μ).1,
    fun x y hxy t ht => ?_⟩
  exact (gaussian_pair hv hμ.le (h.2.2 x y hxy 2 (by norm_num)) t ht).trans
    (tradeoffFn_le_map _ _ (measurable_mulVec (prefixSumSqrt T)) ht.1)

theorem block_gdp (p : Fin T → Fin m) (hm : 0 < m) {μ : ℝ} (hμ : 0 < μ) :
    ProbFDP (Mblock p (gaussianVariance m (μ^2/2))) bitAdj (gaussianTradeoff μ) := by
  have hp := div_pos (mass_pos hm) (show 0 < 2*(μ^2/2) by positivity)
  have hv : (gaussianVariance m (μ^2/2) : ℝ) = mass m / (2*(μ^2/2)) := Real.coe_toNNReal _ hp.le
  have hz : gaussianVariance m (μ^2/2) ≠ 0 := by
    intro h; rw [h,NNReal.coe_zero] at hv; exact hp.ne hv
  have hg := root_gdp hμ hz hv.ge
  exact ⟨(block_private p (by positivity) hz hv.ge).1, hg.2.1, fun _ _ hxy t ht =>
    (hg.2.2 _ _ (aggregate_adj p hxy) t ht).trans
      (tradeoffFn_le_map _ _ (measurable_expand p) ht.1)⟩

theorem gdp_approx {X Y : Type} [MeasurableSpace Y] {M : X → Measure Y}
    {A : X → X → Prop} {μ ε : ℝ} (hε : 0 ≤ ε) (h : ProbFDP M A (gaussianTradeoff μ)) :
    ProbApproxDP M A ε (gap (gaussianReal μ 1) (gaussianReal 0 1) (exp ε)) := by
  have : ∀ x, IsProbabilityMeasure (M x) := h.1
  have hd := gap_nonneg (gaussianReal μ 1) (gaussianReal 0 1) (exp ε)
  have hh := (gap_iff (gaussianReal_absolutelyContinuous _ _ one_ne_zero) ε _ hd).mp le_rfl
  exact ⟨h.1,hε,hd,(approxDP_iff_fdp hd).mpr
    fun x y hxy t ht => (hh t ht).trans (h.2.2 x y hxy t ht)⟩

section LatticeGaussian

def bell (a t : ℝ) (j : ℤ) := exp (-a*((j : ℝ)-t)^2)
def theta (a t : ℝ) := ∑' j, bell a t j

lemma bell_summable {a : ℝ} (ha : 0 < a) (t : ℝ) : Summable (bell a t) := by
  have hg := summable_geometric_of_lt_one (exp_pos (-a)).le (exp_lt_one_iff.mpr (by linarith))
  have hh := hg.mul_left (exp (a * (t^2+1)))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _ hh <;>
    intro k <;> simp only [Int.cast_natCast, Int.cast_neg, ← Real.exp_natCast_mul,
      ← Real.exp_add,Real.exp_le_exp] <;> apply sub_nonneg.mp <;>
    solve
    | convert mul_nonneg ha.le (show 0 ≤ ((k:ℝ)-t)^2 + t^2 + 1 - k by
        nlinarith [sq_nonneg ((k:ℝ)-t-1),sq_nonneg (t-1)]) using 1; ring
    | convert mul_nonneg ha.le (show 0 ≤ (-(k:ℝ)-t)^2 + t^2 + 1 - k by
        nlinarith [sq_nonneg ((k:ℝ)+t-1),sq_nonneg (t+1)]) using 1; ring

lemma theta_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < theta a t :=
  (bell_summable ha t).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

/-- Poisson summation with a purely imaginary linear term, followed by the
triangle inequality. This is the lattice correction for nonintegral Rényi order. -/
theorem theta_le {a : ℝ} (ha : 0 < a) (t : ℝ) : theta a t ≤ theta a 0 := by
  let c := π / a
  have hc : 0 < c := by unfold c; positivity
  let F := fun (t : ℝ) (j : ℤ) => Complex.exp
    (-(π:ℂ) * c * (j:ℂ)^2 + 2 * π * (Complex.I * t) * (j:ℂ))
  let D := 1 / (c:ℂ) ^ (1 / 2 : ℂ)
  have he (u : ℝ) : (∑' j, F u j) = D * (theta a u : ℂ) := by
    unfold F
    rw [Complex.tsum_exp_neg_quadratic (by simpa using hc : 0 < (c:ℂ).re)]
    unfold D theta
    rw [Complex.ofReal_tsum]
    congr 1
    apply tsum_congr
    intro j
    unfold bell
    have hc' : -(π:ℂ) / c = -(a:ℂ) := by
      unfold c; rw [Complex.ofReal_div]; field_simp
    rw [hc', ← mul_assoc Complex.I, Complex.I_mul_I]
    push_cast
    ring_nf
  have hf (u : ℝ) (j : ℤ) : ‖F u j‖ = bell (π*c) 0 j := by
    simp [F,Complex.norm_exp,bell,Complex.mul_re,Complex.mul_im,← Complex.ofReal_intCast,
      ← Complex.ofReal_pow]
  have hb (u : ℝ) : (∑' j, ‖F u j‖) = theta (π*c) 0 := tsum_congr (hf u)
  have hz : (∑' j, F 0 j) = (theta (π*c) 0 : ℂ) := by
    unfold theta
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro j
    simp [F,bell]
  have hi := norm_tsum_le_tsum_norm ((bell_summable (mul_pos pi_pos hc) 0).congr
    (fun j => (hf t j).symm))
  rw [hb,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (theta_pos ha t).le] at hi
  have h0 := congrArg norm (hz.symm.trans (he 0))
  rw [Complex.norm_real, Real.norm_of_nonneg (theta_pos (mul_pos pi_pos hc) 0).le,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (theta_pos ha 0).le] at h0
  have hd : 0 < ‖D‖ := pos_of_mul_pos_left
    (h0 ▸ theta_pos (mul_pos pi_pos hc) 0 : 0 < ‖D‖ * theta a 0) (theta_pos ha 0).le
  exact le_of_mul_le_mul_left (hi.trans_eq h0) hd

lemma theta_int {a : ℝ} (k : ℤ) : theta a k = theta a 0 := by
  simpa [theta,bell,sub_eq_add_neg] using
    (Equiv.addRight (-k)).tsum_eq (bell a 0)

def lattice (a : ℝ) (ha : 0 < a) (k : ℤ) : PMF ℤ :=
  ⟨fun j => ENNReal.ofReal (bell a k j / theta a 0), by
    have hp := theta_pos ha 0
    have hs := (bell_summable ha k).div_const (theta a 0)
    apply (CompleteLattice.summable.hasSum_iff).mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => show 0 ≤ bell a k j / theta a 0 from div_nonneg (exp_pos _).le hp.le) hs,
      tsum_div_const, show (∑' j, bell a k j) = theta a 0 from theta_int k, div_self hp.ne',
      ENNReal.ofReal_one]⟩

lemma lattice_pos {a : ℝ} (ha : 0 < a) (k j : ℤ) : 0 < lattice a ha k j :=
  ENNReal.ofReal_pos.mpr (div_pos (exp_pos _) (theta_pos ha _))

lemma lattice_term {a : ℝ} (ha : 0 < a) (x y j : ℤ) (r : ℝ) :
    (lattice a ha x j / lattice a ha y j)^r * lattice a ha y j =
    ENNReal.ofReal (exp ((r-1) * (r*a*((x:ℝ)-y)^2)) / theta a 0 *
      bell a (r*x + (1-r)*y) j) := by
  have hp := theta_pos ha 0
  change (ENNReal.ofReal (bell a x j / theta a 0) /
    ENNReal.ofReal (bell a y j / theta a 0))^r * ENNReal.ofReal (bell a y j / theta a 0) = _
  unfold bell
  rw [← ENNReal.ofReal_div_of_pos (by positivity), div_div_div_cancel_right₀ hp.ne',
    ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_sub, ← Real.exp_mul, ← mul_div_assoc, ← Real.exp_add, div_mul_eq_mul_div,
    ← Real.exp_add]
  congr 3
  ring

theorem lattice_renyi {a r : ℝ} (ha : 0 < a) (hr : 1 < r) (x y : ℤ) :
    renyiDiv r (lattice a ha x).toMeasure (lattice a ha y).toMeasure ≤
      ENNReal.ofReal (r*a*((x:ℝ)-y)^2) := by
  have hp := theta_pos ha 0
  let L := r*a*((x:ℝ)-y)^2
  let t := r*x + (1-r)*y
  let c := exp ((r-1)*L) / theta a 0
  have hc : 0 < c := by unfold c; positivity
  have hs : (∑' j, (lattice a ha x j / lattice a ha y j)^r * lattice a ha y j) =
      ENNReal.ofReal (c * theta a t) := by
    simp_rw [lattice_term ha]
    change (∑' j, ENNReal.ofReal (c * bell a t j)) = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => show 0 ≤ c * bell a t j from
      mul_nonneg hc.le (exp_pos _).le) ((bell_summable ha t).mul_left c),tsum_mul_left]
    rfl
  have hb : c * theta a t ≤ exp ((r-1)*L) :=
    (mul_le_mul_of_nonneg_left (theta_le ha t) hc.le).trans_eq (div_mul_cancel₀ _ hp.ne')
  have hac : ∀ j, lattice a ha y j = 0 → lattice a ha x j = 0 :=
    fun j h => ((lattice_pos ha y j).ne' h).elim
  rw [renyiDiv_pmf_eq,renyiDivPMF, ite_eq_left hr, ite_eq_left hac, hs]
  simp only [ENNReal.ofReal_ne_top,ite_false, ENNReal.toReal_ofReal (mul_pos hc (theta_pos ha t)).le]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ (sub_pos.mpr hr)]
  exact (Real.log_le_iff_le_exp (mul_pos hc (theta_pos ha t))).mpr hb

end LatticeGaussian

def discreteEncoder (T : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (x : Integers T) :=
  Measure.pi fun i => (lattice ρ hρ (x i)).toMeasure

instance {ρ : ℝ} (hρ : 0 < ρ) (x : Integers T) :
    IsProbabilityMeasure (discreteEncoder T hρ x) := by
  unfold discreteEncoder; infer_instance

theorem discrete_private (T : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ProbZCDP (discreteEncoder T hρ) intAdj ρ := by
  refine ⟨fun _ => inferInstance,hρ.le,fun x y ⟨j,hj,ho⟩ r hr => ?_⟩
  have hp := zero_lt_one.trans hr
  refine (EuclideanClustering.Gaussian.renyiDiv_pi_le_sum hr
    (c := fun i => r*ρ*((x i:ℝ)-y i)^2) (fun i => by positivity)
    (fun i => lattice_renyi hρ hr (x i) (y i))).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.sum_eq_single j]
  · have hh : |(x j:ℝ)-y j| ≤ 1 := by exact_mod_cast hj
    have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,one_pow] at hu
    exact mul_le_of_le_one_right (by positivity) hu
  · intro i _ hi; simp [ho i hi]
  · simp

lemma lattice_translate {ρ : ℝ} (hρ : 0 < ρ) (k : ℤ) :
    (lattice ρ hρ 0).toMeasure.map (fun z => k + z) = (lattice ρ hρ k).toMeasure := by
  rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
  congr 1
  ext j
  rw [PMF.map_apply,tsum_eq_single (j-k)]
  · rw [ite_eq_left (by omega)]
    change ENNReal.ofReal (bell ρ ((0:ℤ):ℝ) (j-k) / theta ρ 0) = ENNReal.ofReal (bell ρ k j / theta ρ 0)
    simp [bell]
  · intro z hz
    simp [show j ≠ k+z by omega]

def discreteCount (T : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (x : Integers T) :=
  (discreteEncoder T hρ x).map intCount

theorem discrete_count_spec (T : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ProbZCDP (discreteCount T hρ) intAdj ρ ∧ Causal (discreteCount T hρ) := by
  have hm : Measurable (intCount (T := T)) := Measurable.of_discrete
  refine ⟨⟨fun _ => (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (by infer_instance),
    hρ.le,zcdp_postprocess_map (discrete_private T hρ).2.2 hm⟩, ?_⟩
  have he (x : Integers T) :
      discreteEncoder T hρ x = (discreteEncoder T hρ 0).map (fun z i => x i + z i) := by
    unfold discreteEncoder
    rw [Measure.pi_map_pi (f := fun i z => x i + z) (fun _ => Measurable.of_discrete.aemeasurable)]
    simp [lattice_translate]
  intro t x y h
  unfold discreteCount
  rw [Measure.map_map (measurable_truncateAt t) hm,Measure.map_map (measurable_truncateAt t) hm,
    he x,he y,Measure.map_map ((measurable_truncateAt t).comp hm) Measurable.of_discrete,
    Measure.map_map ((measurable_truncateAt t).comp hm) Measurable.of_discrete]
  congr 1
  funext z i
  simp only [Function.comp_apply,truncateAt]
  split_ifs with hi
  · unfold intCount
    simp only [Matrix.mulVec,dotProduct,prefixSum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hj
    · rw [h j (le_trans (show j ≤ i from hj) hi)]
    · simp
  · rfl

/-- Exact algebraic threshold for the two leading squared-error expressions in
the crossover proposition. No assertion here about a Laplace construction. -/
theorem leading_crossover {T ε δ c : ℝ} (hT : 1 < T) (hε : 0 < ε) :
    c * log T ^ 3 / ε^2 < 2 * log (1/δ) / π^2 * log T ^ 2 / ε^2 ↔
      π^2 / 2 * c * log T < log (1/δ) := by
  have ht := log_pos hT
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  field_simp

section AllHorizons

def pad {d : ℕ} (T : ℕ) (x : Bits d) : Bits T :=
  fun i => if h : i.val < d then x ⟨i.val,h⟩ else false

def crop {d : ℕ} (h : d ≤ T) (y : Stream T) : Stream d := fun i => y (i.castLE h)

lemma measurable_crop {d : ℕ} (h : d ≤ T) : Measurable (crop h) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

lemma pad_adj {d : ℕ} (h : d ≤ T) {x y : Bits d} (ha : bitAdj x y) :
    bitAdj (pad T x) (pad T y) := by
  obtain ⟨j,hj⟩ := ha
  refine ⟨j.castLE h,fun i hi => ?_⟩
  unfold pad
  split_ifs
  · apply hj; intro he; exact hi (Fin.ext (congrArg (fun z : Fin d => z.val) he))
  · rfl

lemma pad_count {d : ℕ} (h : d ≤ T) (x : Bits d) (i : Fin d) :
    count (pad T x) (i.castLE h) = count x i := by
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro j hj
    have hu : d ≤ j.val := by
      by_contra! hlt
      exact hj ⟨⟨j.val,hlt⟩, rfl⟩
    simp [pad,embed,hu.not_gt]
  · intro j
    simp [pad,embed]

def restrictRelease {d : ℕ} (h : d ≤ T) (M : Bits T → Measure (Stream T)) (x : Bits d) :=
  (M (pad T x)).map (crop h)

lemma restrict_private {d : ℕ} (h : d ≤ T) {M : Bits T → Measure (Stream T)}
    {ρ : ℝ} (hM : ProbRDP M bitAdj 2 (2*ρ)) : ProbRDP (restrictRelease h M) bitAdj 2 (2*ρ) := by
  have : ∀ x, IsProbabilityMeasure (M x) := hM.1
  exact ⟨fun _ => (Measure.isProbabilityMeasure_map_iff
    (measurable_crop h).aemeasurable).mpr (by infer_instance), hM.2.1,hM.2.2.1,
    fun _ _ hxy => (renyiDiv_map_le hM.2.2.1 _ _ (measurable_crop h)).trans
      (hM.2.2.2 _ _ (pad_adj h hxy))⟩

lemma restrict_risk {d : ℕ} (hd : 0 < d) (h : d ≤ T) {M : Bits T → Measure (Stream T)}
    {r : ℝ} (hr : AvgAtMost M count r) :
    AvgAtMost (restrictRelease h M) count (√((T:ℝ)/d) * r) := by
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hr.1,fun x => ?_⟩
  have hm (i : Fin d) : Measurable (fun y : Stream d => (y i - count x i)^2) :=
    ((measurable_pi_apply i).sub measurable_const).pow_const _
  have he (i : Fin d) :
      (∫ y, (y i - count x i)^2 ∂restrictRelease h M x) =
      ∫ y, (y (i.castLE h) - count (pad T x) (i.castLE h))^2 ∂M (pad T x) := by
    rw [restrictRelease, integral_map (measurable_crop h).aemeasurable (hm i).aestronglyMeasurable,
      pad_count h]; rfl
  constructor
  · intro i
    rw [restrictRelease,integrable_map_measure (hm i).aestronglyMeasurable
      (measurable_crop h).aemeasurable,← pad_count h]
    exact (hr.2 _).1 _
  · simp_rw [he]
    rw [mul_pow,Real.sq_sqrt (by positivity),
      show (d:ℝ) * ((T/d : ℝ)*r^2) = T*r^2 by field_simp]
    refine le_trans ?_ (hr.2 (pad T x)).2
    exact Finset.sum_le_sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _)

def ragged (T b : ℕ) (_hb : 0 < b) (t : Fin T) : Fin (T/b+1) :=
  ⟨t.val/b, Nat.lt_succ_of_le (Nat.div_le_div_right t.isLt.le)⟩

lemma ragged_mono (T b : ℕ) (hb : 0 < b) : Monotone (ragged T b hb) :=
  fun _ _ h => Nat.div_le_div_right h

lemma ragged_size (T b : ℕ) (hb : 0 < b) (t : Fin T) :
    (partialBlock (ragged T b hb) t).card ≤ b := by
  let f := fun j : Fin (T) => j.val % b
  have hi : Set.InjOn f (↑(partialBlock (ragged T b hb) t)) := by
    intro i hi j hj he
    have hd := congrArg Fin.val (((Finset.mem_filter.mp hi).2.2).trans
      ((Finset.mem_filter.mp hj).2.2).symm)
    change i.val / b = j.val / b at hd
    change i.val % b = j.val % b at he
    apply Fin.ext
    have h := Nat.mod_add_div i.val b
    rw [he,hd,Nat.mod_add_div] at h
    exact h.symm
  rw [← Finset.card_image_of_injOn hi]
  apply le_trans _ (Finset.card_range b).le
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (Nat.mod_lt _ hb)


/-- The selected block length is four times the integer n. -/
def scale (μ : ℝ) (T : ℕ) := ⌊√(log (μ*T)) / μ⌋₊

lemma scale_spec {μ : ℝ} (hμ : 0 < μ) (hu : μ ≤ 1) (hz : 32 ≤ log (μ*T)) :
    0 < scale μ T ∧ √(log (μ*T))/2 ≤ μ * scale μ T ∧ μ * scale μ T ≤ √(log (μ*T)) := by
  let z := log (μ*T)
  have hs : 1 ≤ √z := Real.one_le_sqrt.mpr (by unfold z; linarith)
  have hn : 1 ≤ √z/μ := (one_le_div hμ).mpr (hu.trans hs)
  have hp := Nat.floor_pos.mpr hn
  have hh : (1:ℝ) ≤ scale μ T := Nat.one_le_cast.mpr hp
  have hl : √z/μ < (scale μ T:ℝ) + 1 := Nat.lt_floor_add_one _
  have hx := (div_lt_iff₀ hμ).mp hl
  have he := (le_div_iff₀ hμ).mp (Nat.floor_le (show 0 ≤ √z/μ by positivity))
  change 0 < scale μ T ∧ √z/2 ≤ μ*scale μ T ∧ μ*scale μ T ≤ √z
  exact ⟨hp,by nlinarith,by unfold scale z at *; linarith⟩

lemma block_geometry {μ : ℝ} (hμ : 0 < μ) (hz : 32 ≤ log (μ*T))
    (hn : 0 < n) (hlo : √(log (μ*T))/2 ≤ μ*n) (hhi : μ*n ≤ √(log (μ*T))) :
    let m := T/(4*n)
    let z := log (μ*T)
    0 < m ∧ z ≤ 4 * (n:ℝ)^2 * μ^2 ∧
    center (μ*T) - 3 ≤ log m / π ∧ log (m+1 : ℕ) / π ≤ center (μ*T) ∧
    √((T:ℝ) / (m*(4*n) : ℕ)) ≤ 1 + 32/z := by
  intro m z
  change 32 ≤ z at hz
  change √z / 2 ≤ μ*n at hlo
  change μ*n ≤ √z at hhi
  have hp : 0 < z := by linarith
  have hT : 0 < (T:ℝ) := by
    by_contra! h
    have ht := le_antisymm h (Nat.cast_nonneg _)
    norm_num [z,ht] at hz
  have he : exp z = μ*T := Real.exp_log (by positivity)
  have hex : z^2 ≤ 4*(μ*T) := by
    have h := pow_le_pow_left₀ (show 0 ≤ z/2+1 by positivity) (Real.add_one_le_exp (z/2)) 2
    rw [sq (exp _), ← Real.exp_add, show z/2+z/2=z by ring, he] at h
    nlinarith
  have hs : √z ≤ z := by nlinarith [Real.sq_sqrt hp.le]
  have hb : (4*(n:ℝ))*z ≤ 16*T := by
    apply le_of_mul_le_mul_left _ hμ
    linarith [mul_le_mul_of_nonneg_right (hhi.trans hs) hp.le]
  have hq : (m:ℝ) * (4*n:ℝ) ≤ T := by exact_mod_cast Nat.div_mul_le_self T (4*n)
  have hr : (T:ℝ) < ((m:ℝ)+1)*(4*n) := by
    exact_mod_cast (show T < (m+1)*(4*n) from (Nat.div_lt_iff_lt_mul (by positivity)).mp
      (Nat.lt_succ_self m))
  have hhalf : (T:ℝ) ≤ 2*((m:ℝ)*(4*n)) := by
    linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ 4*(n:ℝ) by positivity)]
  have hm : 0 < (m:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (m:ℝ)*(4*n)) (by positivity)
  have hm1 : 0 < m := Nat.cast_pos.mp hm
  have hl : z ≤ 4 * (n:ℝ)^2 * μ^2 := by
    have h := pow_le_pow_left₀ (by positivity) hlo 2
    rw [div_pow, Real.sq_sqrt hp.le] at h; linarith
  refine ⟨hm1,hl,?_,?_,?_⟩
  · have hh : μ*T ≤ 8*(m:ℝ)*√z := by
      linarith [mul_le_mul_of_nonneg_left hhalf hμ.le, mul_le_mul_of_nonneg_left hhi hm.le]
    have hg := Real.log_le_log (by positivity) hh
    rw [Real.log_mul (show 8*(m:ℝ) ≠ 0 by positivity) (by positivity),Real.log_mul (show (8:ℝ) ≠ 0 by norm_num) (by positivity),
      Real.log_sqrt hp.le] at hg
    unfold center
    rw [sub_le_iff_le_add,div_le_iff₀ pi_pos,add_mul,div_mul_cancel₀ _ pi_pos.ne']
    unfold z at hg
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),pi_gt_three]
  · have hm2 : ((m:ℝ)+1)*√z ≤ μ*T := by
      have hh : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr hm1
      linarith [mul_le_mul_of_nonneg_left hq hμ.le, mul_le_mul_of_nonneg_left hlo hm.le,
        mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg z)]
    have hg := Real.log_le_log (by positivity) hm2
    rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt hp.le] at hg
    unfold center
    rw [div_le_div_iff_of_pos_right pi_pos,Nat.cast_add,Nat.cast_one]
    unfold z at hg; linarith
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have h1 : (T:ℝ) ≤ (1+32/z)*(m*(4*n):ℝ) := by
      field_simp
      linarith [mul_lt_mul_of_pos_right hr hp]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by
      have : 0 < 32/z := by positivity
      linarith) (by decide : 2 ≠ 0)) (by positivity))

lemma center_range {L : ℝ} (hz : 1 ≤ log L) :
    log L ≤ 2*π*center L ∧ center L ≤ log L ∧ 0 < center L := by
  have hp := zero_lt_one.trans_le hz
  have he : 2*π*center L = 2*log L - log (log L) := by
    unfold center; field_simp
  have hl : log L ≤ 2*π*center L := by rw [he]; linarith [Real.log_le_sub_one_of_pos hp]
  refine ⟨hl, ?_, pos_of_mul_pos_right (hp.trans_le hl) (by positivity)⟩
  unfold center
  rw [div_le_iff₀ pi_pos]
  linarith [log_nonneg hz, mul_le_mul_of_nonneg_left pi_gt_three.le hp.le]

def Attains {X : Type} (M : (Fin T → X) → Measure (Stream T))
    (q : (Fin T → X) → Stream T) (A : (Fin T → X) → (Fin T → X) → Prop) (μ R : ℝ) :=
  ProbZCDP M A (μ^2/2) ∧ ProbFDP M A (gaussianTradeoff μ) ∧
  Causal M ∧ MaxAtMost M q R ∧ AvgAtMost M q R

theorem integer_upper (hT : 0 < T) {μ : ℝ} (hμ : 0 < μ) :
    ∃ M, Attains (T := T) M intCount intAdj μ ((1 + (1 + log T)/π) / μ) ∧
      ∀ x i, (∫ y, y i ∂M x) = intCount x i := by
  let v := gaussianVariance T (μ^2/2)
  let f := fun x : Integers T => fun i => (x i : ℝ)
  let M := fun x => rootRelease T v (f x)
  have he : (v:ℝ) = mass T / (2*(μ^2/2)) :=
    Real.coe_toNNReal _ (div_nonneg (mass_pos hT).le (by positivity))
  have hv : v ≠ 0 := by
    intro hz; rw [hz,NNReal.coe_zero] at he
    exact (div_pos (mass_pos hT) (by positivity : 0 < 2*(μ^2/2))).ne he
  have hz := root_private (by positivity) hv he.ge
  have hg := root_gdp hμ hv he.ge
  have hf : ∀ x y, intAdj x y → SingleEntryAdj (f x) (f y) := by
    rintro x y ⟨j,hj,h⟩
    exact ⟨j,by unfold f; exact_mod_cast hj, fun i hi => by simp [f,h i hi]⟩
  have hpos := (mass_pos hT).trans_le (mass_upper T)
  have hbound : √((v:ℝ)*mass T)^2 ≤ ((1+(1+log T)/π)/μ)^2 := by
    rw [Real.sq_sqrt (mul_nonneg v.coe_nonneg (mass_pos hT).le),he,
      show 2*(μ^2/2)=μ^2 by ring]
    rw [div_mul_eq_mul_div, ← sq,div_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mass_pos hT).le (mass_upper T) 2) (sq_nonneg _)
  have hm : MaxAtMost M intCount ((1+(1+log T)/π)/μ) := ⟨(div_pos hpos hμ).le, fun x i =>
    ⟨((root_error T v).2 (f x) i).1, ((root_error T v).2 (f x) i).2.trans hbound⟩⟩
  refine ⟨M,⟨⟨fun _ => inferInstance,hz.2.1,fun x y h => hz.2.2 _ _ (hf x y h)⟩,
    ⟨fun _ => inferInstance,hg.2.1,fun x y h => hg.2.2 _ _ (hf x y h)⟩,
    fun t x y h => root_causal T v t (f x) (f y) (fun i hi => by simp [f,h i hi]),hm,hm.avg⟩, ?_⟩
  intro x i
  have hmem := (row_moments (prefixSumSqrt T) v i 0).1
  simp only [add_zero] at hmem
  have hi : MemLp (fun z => (prefixSumSqrt T *ᵥ z) i) 2 (noise T v) :=
    (memLp_two_iff_integrable_sq ((measurable_pi_apply i).comp
      (measurable_mulVec _)).aestronglyMeasurable).mpr hmem
  unfold M
  rw [root_shift,integral_map (measurable_translate _).aemeasurable
    (measurable_pi_apply i).aestronglyMeasurable]
  simp only [translate,Pi.add_apply]
  rw [integral_add (integrable_const _) (hi.integrable (by norm_num)),row_mean]
  simp [intCount,f]

theorem binary_upper_all {μ : ℝ} (hμ : 0 < μ) (hu : μ ≤ 1) (hz : 32 ≤ log (μ*T)) :
    ∃ M, Attains (T := T) M count bitAdj μ ((center (μ*T) + 20) / μ) := by
  let n := scale μ T
  let m := T/(4*n)+1
  let v := gaussianVariance m (μ^2/2)
  obtain ⟨hn,hl,hh⟩ := scale_spec hμ hu hz
  have hb : 0 < 4*n := by unfold n; positivity
  let p := ragged T (4*n) hb
  obtain ⟨_,_,_,hlog,_⟩ := block_geometry hμ hz hn hl hh
  obtain ⟨h1,_,hc⟩ := center_range (show 1 ≤ log (μ*T) by linarith)
  have hm : 0 < m := Nat.succ_pos _
  have he : (v:ℝ) = mass m / (2*(μ^2/2)) :=
    Real.coe_toNNReal _ (div_nonneg (mass_pos hm).le (by positivity))
  have hv : v ≠ 0 := by
    intro h; rw [h,NNReal.coe_zero] at he
    exact (div_pos (mass_pos hm) (by positivity : 0 < 2*(μ^2/2))).ne he
  have ha := block_error (ragged_mono T _ hb) v (ragged_size T _ hb)
  have hmass : mass m ≤ center (μ*T) + 2 := by
    have hg := mass_upper m
    rw [add_div] at hg
    change log m / π ≤ center (μ*T) at hlog
    linarith [show 1/π ≤ 1 from (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])]
  have hbound : √((v:ℝ)*mass m + ((4*n:ℕ)/(2:ℝ))^2)^2 ≤ ((center (μ*T)+20)/μ)^2 := by
    rw [Real.sq_sqrt (add_nonneg (mul_nonneg v.coe_nonneg (mass_pos hm).le) (sq_nonneg _)),
      he,show 2*(μ^2/2) = μ^2 by ring]
    have hb2 := pow_le_pow_left₀ (by positivity) hh 2
    rw [Real.sq_sqrt (by linarith : 0 ≤ log (μ*T))] at hb2
    change (μ*n)^2 ≤ log (μ*T) at hb2
    push_cast
    field_simp
    linarith [pow_le_pow_left₀ (mass_pos hm).le hmass 2, mul_le_mul_of_nonneg_right pi_lt_four.le hc.le]
  have hr : MaxAtMost (Mblock p v) count ((center (μ*T)+20)/μ) :=
    ⟨by positivity,fun x i => ⟨(ha.2 x i).1,(ha.2 x i).2.trans hbound⟩⟩
  exact ⟨_, block_private p (by positivity) hv he.ge, block_gdp p hm hμ,
    block_causal (ragged_mono T _ hb) _,hr,hr.avg⟩

def noiseScale (μ : ℝ) := √(exp (μ^2) - 1)

lemma scale_pos {μ : ℝ} (hμ : 0 < μ) : 0 < noiseScale μ :=
  Real.sqrt_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (pow_pos hμ 2)))

lemma scale_ge {μ : ℝ} (hμ : 0 < μ) : μ ≤ noiseScale μ := by
  apply le_of_sq_le_sq _ (scale_pos hμ).le
  unfold noiseScale
  rw [Real.sq_sqrt (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (sq_nonneg _)))]
  linarith [Real.add_one_le_exp (μ^2)]

lemma prior_correction {μ z : ℝ} (hμ : 0 < μ) (hz : 32 ≤ z) (hn : 0 < n)
    (hl : z ≤ 4 * (n:ℝ)^2 * μ^2) :
    √(exp (μ^2)-1 + 80 / (n:ℝ)^2) * (1 + 32/z) ≤ noiseScale μ * (1+352/z) := by
  have hp : 0 < z := by linarith
  have hs := scale_pos hμ
  have he : noiseScale μ ^ 2 = exp (μ^2) - 1 :=
    Real.sq_sqrt (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (sq_nonneg _)))
  have hb : 80 / (n:ℝ)^2 ≤ noiseScale μ ^ 2 * (320/z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ.le (scale_ge hμ) 2)
      (by positivity))
    field_simp
    linarith
  have hd : √(exp (μ^2)-1 + 80 / (n:ℝ)^2) ≤ noiseScale μ * (1 + 160/z) := by
    rw [← he]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (add_le_add_right hb _).trans ?_⟩
    rw [mul_pow,← mul_one_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hs.le
  field_simp
  linarith

theorem binary_lower_all_orderTwo {μ r : ℝ} (hμ : 0 < μ) (hu : μ ≤ 1) (hz : 32 ≤ log (μ*T))
    {M : Bits T → Measure (Stream T)} (hM : ProbRDP M bitAdj 2 (2*(μ^2/2)))
    (hr : AvgAtMost M count r) :
    (center (μ*T) - 360) / noiseScale μ ≤ r := by
  let n := scale μ T
  let m := T/(4*n)
  let z := log (μ*T)
  obtain ⟨hn,hl,hh⟩ := scale_spec hμ hu hz
  obtain ⟨hm,hz2,hlog,_,hpad⟩ := block_geometry hμ hz hn hl hh
  have hn' : 0 < n := hn
  have hm' : 0 < m := hm
  have hmt : m*(4*n) ≤ T := Nat.div_mul_le_self _ _
  have hx := binary_lower_orderTwo hn' hm' (by positivity) (restrict_private hmt hM)
    (restrict_risk (by positivity) hmt hr)
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr (pow_pos hμ 2))
  rw [show 2*(μ^2/2)=μ^2 by ring,div_le_iff₀ (by positivity)] at hx
  have hs := scale_pos hμ
  have hp : 0 < z := by unfold z; linarith
  have hc : center (μ*T) ≤ z := (center_range (by linarith : 1 ≤ log (μ*T))).2.1
  have ht1 : 1 ≤ total n := (one_le_pow₀ (Nat.one_le_cast.mpr hn')).trans (total_ge n)
  have ht : z ≤ 4 * total n := by
    have hu2 := pow_le_pow_left₀ hμ.le hu 2
    have hb : (n:ℝ)^2 ≤ total n :=
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hn') (by decide : 2 ≤ 3)).trans (total_ge n)
    change z ≤ 4*(n:ℝ)^2*μ^2 at hz2
    linarith [mul_le_mul_of_nonneg_left hu2 (sq_nonneg (n:ℝ))]
  have hnum : center (μ*T) - 8 ≤ (log m-1)*(1-1/total n)/π := by
    have htp := zero_lt_one.trans_le ht1
    have hi : 0 ≤ 1-1/total n := sub_nonneg.mpr ((div_le_iff₀ htp).mpr (by linarith))
    have hj : center (μ*T) - 4 ≤ (log m - 1) / π := by
      change center (μ*T) - 3 ≤ log m / π at hlog
      rw [sub_div]; linarith [show 1 / π ≤ 1 from (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])]
    rw [mul_div_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hj hi)
    have hk : (center (μ*T) - 4) / total n ≤ 4 := (div_le_iff₀ htp).mpr (by linarith)
    linarith [show (center (μ*T)-4)*(1 / total n) = (center (μ*T)-4)/total n by ring]
  have hd := (mul_le_mul_of_nonneg_left hpad
    (Real.sqrt_nonneg (exp (μ^2)-1 + 80 / (n:ℝ)^2))).trans (prior_correction hμ hz hn' hz2)
  have hw : center (μ*T) - 8 ≤ r * (noiseScale μ * (1+352/z)) := by
    refine hnum.trans (hx.trans ?_)
    rw [mul_comm _ r, mul_assoc, mul_comm (√((T:ℝ)/(m*(4*n):ℕ)))]
    exact mul_le_mul_of_nonneg_left hd hr.1
  rw [div_le_iff₀ hs]
  by_contra! h
  have hv : r * noiseScale μ ≤ z := by linarith
  field_simp at hw
  linarith [mul_lt_mul_of_pos_right h hp]

theorem binary_lower_all {μ r : ℝ} (hμ : 0 < μ) (hu : μ ≤ 1) (hz : 32 ≤ log (μ*T))
    {M : Bits T → Measure (Stream T)}
    (hM : ProbZCDP M bitAdj (μ^2/2) ∨ ProbFDP M bitAdj (gaussianTradeoff μ))
    (hr : AvgAtMost M count r) :
    (center (μ*T) - 360) / noiseScale μ ≤ r :=
  binary_lower_all_orderTwo hμ hu hz (hM.elim zcdp_two gdp_two) hr

end AllHorizons

section Calibration
open Set

def analyticDelta (μ ε : ℝ) :=
  stdNormalCDF (μ/2 - ε/μ) - exp ε * stdNormalCDF (-μ/2 - ε/μ)

theorem gaussian_gap {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    gap (gaussianReal μ 1) (gaussianReal 0 1) (exp ε) = analyticDelta μ ε := by
  let P := gaussianReal μ 1
  let Q := gaussianReal 0 1
  let z := μ/2 + ε/μ
  have he : μ*z - μ^2/2 = ε := by unfold z; field_simp; ring
  have hr : (fun y => (P.rnDeriv Q y).toReal) =ᵐ[Q] (fun y => exp (μ*y-μ^2/2)) := by
    filter_upwards [gaussianReal_rnDeriv_gaussianReal μ 0 one_ne_zero] with y hy
    have hg : gaussianPDFReal μ 1 y = exp (μ*y-μ^2/2)*gaussianPDFReal 0 1 y := by
      simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
      rw [mul_left_comm,← Real.exp_add]
      congr 2; ring
    simp only [P,Q,hy,gaussianPDF_def,ENNReal.toReal_div,ENNReal.toReal_ofReal
      (gaussianPDFReal_nonneg _ _ _)]
    rw [hg]
    rw [mul_div_cancel_right₀ _ (gaussianPDFReal_pos 0 1 y one_ne_zero).ne']
  have hi : (fun y => max ((P.rnDeriv Q y).toReal - exp ε) 0) =ᵐ[Q]
      (Ioi z).indicator (fun y => (P.rnDeriv Q y).toReal - exp ε) := by
    filter_upwards [hr] with y hy
    by_cases h : y ∈ Ioi z
    · rw [indicator_of_mem h, max_eq_left]
      rw [hy,sub_nonneg,Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (le_of_lt (show z < y from h)) hμ.le]
    · rw [indicator_of_notMem h, max_eq_right]
      rw [hy,sub_nonpos,Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (le_of_not_gt (show ¬z < y from h)) hμ.le]
  have htail (u : ℝ) : (gaussianReal u 1).real (Ioi z) = stdNormalCDF (-(z-u)) := by
    have hh : (gaussianReal u 1).real (Iic z) + (gaussianReal u 1).real (Ioi z) = 1 := by
      rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
        not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
        Iic_union_Ioi,probReal_univ]
    rw [gaussianReal_Iic_eq_stdNormalCDF] at hh
    rw [stdNormalCDF_neg]; linarith
  change gap P Q (exp ε) = _
  rw [gap, integral_congr_ae hi,integral_indicator measurableSet_Ioi,
    integral_sub Measure.integrable_toReal_rnDeriv.integrableOn
      (integrableOn_const (measure_ne_top _ _)),
    Measure.setIntegral_toReal_rnDeriv (gaussianReal_absolutelyContinuous μ 0 one_ne_zero),
    setIntegral_const,smul_eq_mul,htail,htail,analyticDelta,
    show -(z-μ) = μ/2-ε/μ by unfold z; ring,
    show -(z-0) = -μ/2-ε/μ by unfold z; ring,mul_comm]

theorem exact_calibration {μ ε δ : ℝ} (hμ : 0 < μ) (hd : 0 ≤ δ) :
    analyticDelta μ ε ≤ δ ↔ ∀ S : Set ℝ, MeasurableSet S →
      gaussianReal μ 1 S ≤ ENNReal.ofReal (exp ε) * gaussianReal 0 1 S + ENNReal.ofReal δ := by
  rw [← gaussian_gap hμ,gap_iff (gaussianReal_absolutelyContinuous _ _ one_ne_zero) ε δ hd,
    approxDP_pair_iff_tradeoffFn _ _ hd]

theorem Attains.approx {X : Type} {M : (Fin T → X) → Measure (Stream T)}
    {q : (Fin T → X) → Stream T} {A : (Fin T → X) → (Fin T → X) → Prop} {μ R ε : ℝ}
    (h : Attains M q A μ R) (hμ : 0 < μ) (hε : 0 ≤ ε) :
    ProbApproxDP M A ε (analyticDelta μ ε) := by
  rw [← gaussian_gap hμ]
  exact gdp_approx hε h.2.1

end Calibration

section Minimax
open Filter Topology

/-- Select the privacy definition, error metric, causality and unbiasedness
independently. False in the last two fields allows all output laws. -/
structure Model where
  gdp : Bool
  maxError : Bool
  online : Bool
  unbiased : Bool

variable {X : Type}

def risks (d : Model) (μ : ℝ) (q : (Fin T → X) → Stream T)
    (A : (Fin T → X) → (Fin T → X) → Prop) : Set ℝ :=
  {r | ∃ M : (Fin T → X) → Measure (Stream T),
    (if d.gdp then ProbFDP M A (gaussianTradeoff μ) else ProbZCDP M A (μ^2/2)) ∧
    (if d.maxError then MaxAtMost M q r else AvgAtMost M q r) ∧
    (d.online = true → Causal M) ∧
    (d.unbiased = true → ∀ x i, (∫ y, y i ∂M x) = q x i)}

def minimax (d : Model) (μ : ℝ) (q : (Fin T → X) → Stream T)
    (A : (Fin T → X) → (Fin T → X) → Prop) := sInf (risks d μ q A)

lemma risks_bounds {d : Model} {μ lo hi : ℝ} {q : (Fin T → X) → Stream T}
    {A : (Fin T → X) → (Fin T → X) → Prop}
    {M : (Fin T → X) → Measure (Stream T)} (hm : Attains M q A μ hi)
    (hu : d.unbiased = true → ∀ x i, (∫ y, y i ∂M x) = q x i)
    (hl : ∀ (N : (Fin T → X) → Measure (Stream T)) (r : ℝ),
      (ProbZCDP N A (μ^2/2) ∨ ProbFDP N A (gaussianTradeoff μ)) →
      AvgAtMost N q r → (d.unbiased = true → ∀ x i, (∫ y, y i ∂N x) = q x i) → lo ≤ r) :
    lo ≤ minimax d μ q A ∧ minimax d μ q A ≤ hi := by
  have hh : hi ∈ risks d μ q A := ⟨M,by split; exact hm.2.1; exact hm.1,
    by split; exact hm.2.2.2.1; exact hm.2.2.2.2,fun _ => hm.2.2.1,hu⟩
  have hb : ∀ r ∈ risks d μ q A, lo ≤ r := by
    rintro r ⟨N,hp,hr,_,hmean⟩
    exact hl N r (by split at hp; exact Or.inr hp; exact Or.inl hp)
      (by split at hr; exact hr.avg; exact hr) hmean
  exact ⟨le_csInf ⟨_,hh⟩ hb, csInf_le ⟨lo,hb⟩ hh⟩

def intRisk (d : Model) (μ : ℝ) (T : ℕ) := minimax d μ (intCount (T := T)) intAdj
def bitRisk (d : Model) (μ : ℝ) (T : ℕ) := minimax d μ (count (T := T)) bitAdj

theorem int_interval (d : Model) {μ : ℝ} (hμ : 0 < μ) (hT : 0 < T) :
    (log T-1)/π/noiseScale μ ≤ intRisk d μ T ∧
    intRisk d μ T ≤ (1+(1+log T)/π)/μ := by
  obtain ⟨M,hM,hu⟩ := integer_upper hT hμ
  apply risks_bounds hM (fun _ => hu)
  intro N r hp hr _
  have h := integer_lower_orderTwo hT (by positivity) (hp.elim zcdp_two gdp_two) hr
  rwa [show 2*(μ^2/2)=μ^2 by ring] at h

theorem biased_interval (d : Model) (hd : d.unbiased = false)
    {μ : ℝ} (hμ : 0 < μ) (hu : μ ≤ 1) (hz : 32 ≤ log (μ*T)) :
    (center (μ*T)-360)/noiseScale μ ≤ bitRisk d μ T ∧
    bitRisk d μ T ≤ (center (μ*T)+20)/μ := by
  obtain ⟨M,hm⟩ := binary_upper_all hμ hu hz
  exact risks_bounds hm (by simp [hd]) (fun _ _ hp hr _ => binary_lower_all hμ hu hz hp hr)

def toInt (x : Bits T) : Integers T := fun i => if x i then 1 else 0

lemma toInt_adj {x y : Bits T} (h : bitAdj x y) : intAdj (toInt x) (toInt y) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,by unfold toInt; split_ifs <;> norm_num,fun i hi => by simp [toInt,hj i hi]⟩

lemma toInt_eq (x : Bits T) : intCount (toInt x) = count x := by
  funext t
  simp [intCount, toInt, count, embed, Matrix.mulVec, dotProduct, prefixSum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> rfl

theorem unbiased_interval (d : Model) (hd : d.unbiased = true) {μ : ℝ} (hμ : 0 < μ) (hT : 0 < T) :
    (log T-1)/π/noiseScale μ ≤ bitRisk d μ T ∧
    bitRisk d μ T ≤ (1+(1+log T)/π)/μ := by
  obtain ⟨M,⟨hz,hg,hc,hm,_⟩,hu⟩ := integer_upper hT hμ
  have he : MaxAtMost (M ∘ toInt) count ((1+(1+log T)/π)/μ) :=
    ⟨hm.1,fun x i => by simpa only [Function.comp_apply,toInt_eq] using hm.2 (toInt x) i⟩
  have ha : Attains (M ∘ toInt) count bitAdj μ ((1+(1+log T)/π)/μ) :=
    ⟨⟨fun _ => hz.1 _,hz.2.1,fun _ _ h => hz.2.2 _ _ (toInt_adj h)⟩,
      ⟨fun _ => hg.1 _,hg.2.1,fun _ _ h => hg.2.2 _ _ (toInt_adj h)⟩,
      fun t x y h => hc t (toInt x) (toInt y) (fun i hi => by simp [toInt,h i hi]),he,he.avg⟩
  refine risks_bounds ha (fun _ x i => (hu _ i).trans (congrFun (toInt_eq x) i)) ?_
  intro N r hp hr hmean
  have h := unbiased_lower_orderTwo hT (by positivity) (hp.elim zcdp_two gdp_two) (hmean hd) hr
  rwa [show 2*(μ^2/2)=μ^2 by ring] at h

lemma scale_ratio {μ : ℝ} (hμ : 0 < μ) (hu : μ < 1) :
    1-μ^2 ≤ μ / noiseScale μ ∧ μ / noiseScale μ ≤ 1 := by
  have hs := scale_pos hμ
  refine ⟨?_,(div_le_iff₀ hs).mpr (by simpa using scale_ge hμ)⟩
  have hp : 0 < 1-μ^2 := by nlinarith
  rw [le_div_iff₀ hs]
  apply le_of_sq_le_sq _ hμ.le
  rw [mul_pow,noiseScale,Real.sq_sqrt (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (sq_nonneg _)))]
  have he := Real.exp_bound_div_one_sub_of_interval (sq_nonneg μ) (by linarith : μ^2 < 1)
  have hh := (le_div_iff₀ hp).mp he
  linarith [mul_le_mul_of_nonneg_right hh hp.le,sq_nonneg (μ^2)]

theorem separation_interval (d : Model) {μ : ℝ} (hμ : 0 < μ) (hu : μ < 1)
    (hz : 32 ≤ log (μ*T)) :
    let gain := μ * (bitRisk {d with unbiased := true} μ T -
      bitRisk {d with unbiased := false} μ T)
    let target := log (log (μ*T))/(2*π) + log (1/μ)/π
    |gain - target| ≤ 363 + μ^2 * log T := by
  intro gain target
  have ht : 0 < T := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hz
  obtain ⟨hl,hh⟩ := unbiased_interval {d with unbiased := true} rfl hμ ht
  obtain ⟨hb,hc⟩ := biased_interval {d with unbiased := false} rfl hμ hu.le hz
  have he : target = log T / π - center (μ*T) := by
    unfold target center
    rw [Real.log_div one_ne_zero hμ.ne',Real.log_one,
      Real.log_mul hμ.ne' (Nat.cast_ne_zero.mpr ht.ne')]
    ring
  have hπ : 1 / π ≤ 1 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])
  have ht0 := Real.log_natCast_nonneg T
  have hv : log (μ*T) ≤ log T :=
    Real.log_le_log (by positivity) (mul_le_of_le_one_left (by positivity) hu.le)
  have hw : center (μ*T) ≤ log T := (center_range (by linarith : 1 ≤ log (μ*T))).2.1.trans hv
  have hw' : (log T - 1) / π ≤ log T := (div_le_iff₀ pi_pos).mpr
    (by linarith [mul_le_mul_of_nonneg_left pi_gt_three.le ht0])
  have scale_bound (a r : ℝ) (ha : a ≤ log T) (hr : a / noiseScale μ ≤ r) :
      a - μ^2 * log T ≤ μ * r := by
    have hg := mul_le_mul_of_nonneg_left hr hμ.le
    rw [show μ * (a / noiseScale μ) = a * (μ/noiseScale μ) by ring] at hg
    obtain ⟨h1,h2⟩ := scale_ratio hμ hu
    linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h2),
      mul_le_mul_of_nonneg_right h1 ht0]
  have h1 := scale_bound _ _ hw' hl
  have h2 := scale_bound _ _ (by linarith : center (μ*T)-360 ≤ log T) hb
  rw [le_div_iff₀ hμ] at hh hc
  rw [sub_div] at h1
  rw [add_div] at hh
  rw [he,abs_le]
  unfold gain
  constructor <;> linarith

lemma asymptotic_sandwich {μ z a r : ℕ → ℝ} {c d : ℝ}
    (hp : ∀ k, 0 < μ k) (hm : Tendsto μ atTop (𝓝 0)) (hz : Tendsto z atTop atTop)
    (ha : Tendsto (fun k => a k / z k) atTop (𝓝 (1/π)))
    (hb : ∀ᶠ k in atTop, (a k - c) / noiseScale (μ k) ≤ r k ∧ r k ≤ (a k + d) / μ k) :
    Tendsto (fun k => μ k * r k / z k) atTop (𝓝 (1/π)) := by
  have hs : Tendsto (fun k => μ k / noiseScale (μ k)) atTop (𝓝 1) := by
    have hl : Tendsto (fun k => 1 - μ k ^ 2) atTop (𝓝 1) := by
      simpa using (hm.pow 2).const_sub 1
    have he := hm.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
      (he.mono fun k h => (scale_ratio (hp k) h).1)
      (he.mono fun k h => (scale_ratio (hp k) h).2)
  have hlo := hs.mul (ha.sub (hz.const_div_atTop c))
  have hhi := ha.add (hz.const_div_atTop d)
  simp only [sub_zero,add_zero,one_mul] at hlo hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hb,hz.eventually (eventually_gt_atTop 0)] with k h hk
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.1 (hp k).le) hk.le)
    ring
  · filter_upwards [hb,hz.eventually (eventually_gt_atTop 0)] with k h hk
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by rw [mul_comm]; exact (le_div_iff₀ (hp k)).mp h.2) hk.le

theorem integer_leading (d : Model) {μ : ℕ → ℝ}
    (hp : ∀ k, 0 < μ k) (hm : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => μ k * intRisk d (μ k) k / log k) atTop (𝓝 (1/π)) := by
  have hz : Tendsto (fun k : ℕ => log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine asymptotic_sandwich (a := fun k => log k / π) (c := 1/π) (d := 1+1/π)
    hp hm hz ?_ ?_
  · apply (tendsto_const_nhds (x := (1:ℝ)/π)).congr'
    filter_upwards [hz.eventually (eventually_gt_atTop 0)] with k hk
    change 0 < log k at hk
    field_simp
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    obtain ⟨hl,hu⟩ := int_interval d (hp k) hk
    rw [sub_div] at hl
    rw [add_div] at hu
    exact ⟨hl,hu.trans_eq (by ring)⟩

theorem binary_leading (d : Model) (hd : d.unbiased = false) {μ : ℕ → ℝ}
    (hp : ∀ k, 0 < μ k) (hm : Tendsto μ atTop (𝓝 0))
    (hL : Tendsto (fun k : ℕ => μ k * k) atTop atTop) :
    Tendsto (fun k : ℕ => μ k * bitRisk d (μ k) k / log (μ k*k)) atTop (𝓝 (1/π)) := by
  let z := fun k : ℕ => log (μ k * k)
  have hz : Tendsto z atTop atTop := Real.tendsto_log_atTop.comp hL
  refine asymptotic_sandwich (a := fun k => center (μ k*k)) (c := 360) (d := 20)
    hp hm hz ?_ ?_
  · have hh : Tendsto (fun k => log (z k) / z k) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hz
    have h := ((hh.div_const 2).const_sub 1).div_const π
    simp only [zero_div, sub_zero] at h
    apply h.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop 0)] with k hk
    change (1-log (z k)/z k/2)/π = (z k-log (z k)/2)/π/z k
    field_simp
  · filter_upwards [hz.eventually (eventually_ge_atTop 32),hm.eventually_le_const zero_lt_one]
      with k hk hu
    exact biased_interval d hd (hp k) hu hk

end Minimax


section SpecAuditWitnesses

theorem concrete_binary_floor :
    25 < ((log (64:ℝ)-1) * (1-1/total 256)) / π /
      √(exp (2*(1/524288))-1 + 80 / (256:ℝ)^2) := by
  have ht : (1000:ℝ) ≤ total 256 := by
    refine le_trans ?_ (total_ge _)
    norm_num
  have hl : 4 < log (64:ℝ) := by
    rw [show (64:ℝ) = 2^6 by norm_num,Real.log_pow]
    norm_num; linarith [Real.log_two_gt_d9]
  have hs : √(exp (2*(1/524288))-1 + 80 / (256:ℝ)^2) ≤ 36/1000 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith [Real.exp_bound_div_one_sub_of_interval
        (by norm_num : (0:ℝ) ≤ 2*(1/524288)) (by norm_num)]
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 2*(1/524288)))
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1000) ht
  rw [lt_div_iff₀ (by positivity),lt_div_iff₀ pi_pos]
  linarith [mul_le_mul_of_nonneg_right hs pi_pos.le,Real.pi_lt_d2,
    mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ log 64 - 1 by linarith)
      (show 0 ≤ 1 - 1/total 256 by linarith)]

theorem concrete_both_privacy :
    (∃ M : Bits 65536 → Measure (Stream 65536),
      Attains M count bitAdj (1/512) (√(mass 64 ^ 2 / (2*(1/524288)) + (1024 / (2:ℝ))^2))) ∧
    (∀ M : Bits 65536 → Measure (Stream 65536),
      ProbZCDP M bitAdj (1/524288) ∨ ProbFDP M bitAdj (gaussianTradeoff (1/512)) →
      ∀ r, AvgAtMost M count r → 25 < r) := by
  have he : (1/512:ℝ)^2/2 = 1/524288 := by norm_num
  constructor
  · obtain ⟨hp,hc,hm,ha⟩ := blocked_upper (by decide : 0 < 64) (by decide : 0 < 1024)
      (by norm_num : (0:ℝ) < 1/524288)
    have hg := block_gdp (partition 64 1024 (by decide)) (by decide)
      (by norm_num : (0:ℝ) < 1/512)
    rw [he] at hg
    refine ⟨_,?_,hg,hc,hm,ha⟩
    rwa [he]
  · intro M h r hr
    have hh : ProbRDP M bitAdj 2 (2*(1/524288)) := by
      rcases h with h|h
      · exact zcdp_two h
      · rw [← he]; exact gdp_two h
    exact concrete_binary_floor.trans_le (binary_lower_orderTwo (by decide : 0 < 256)
      (by decide : 0 < 64) (by norm_num) hh hr)

end SpecAuditWitnesses

section Symmetric
open Set
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {P Q : Measure Ω} {U V : Measure Ξ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
variable [IsProbabilityMeasure U] [IsProbabilityMeasure V]

def triangular (P Q : Measure Ω) :=
  ∫ y, 2 * ((P.rnDeriv Q y).toReal - 1)^2 / ((P.rnDeriv Q y).toReal + 1) ∂Q

lemma tri_int (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Integrable (fun y => 2 * ((P.rnDeriv Q y).toReal - 1)^2 /
      ((P.rnDeriv Q y).toReal + 1)) Q := by
  refine ((Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q) |>.add
    (integrable_const 1)).const_mul 2).mono' (by
      have hm := (Measure.measurable_rnDeriv P Q).ennreal_toReal
      exact ((measurable_const.mul ((hm.sub measurable_const).pow_const 2)).div
        (hm.add measurable_const)).aestronglyMeasurable) ?_
  filter_upwards with y
  dsimp
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [ENNReal.toReal_nonneg (a := P.rnDeriv Q y)]

def tiltGap (P Q : Measure Ω) (t : ℝ) :=
  ∫ y, max ((P.rnDeriv Q y).toReal - t*((P.rnDeriv Q y).toReal+1)) 0 ∂Q

lemma tilt_area (ha : P ≪ Q) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (tiltGap P Q t)) =
      ENNReal.ofReal ((triangular P Q + 4)/16) := by
  let r := fun y => (P.rnDeriv Q y).toReal
  have hr : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have he (t : ℝ) : ENNReal.ofReal (tiltGap P Q t) =
      ∫⁻ y, ENNReal.ofReal (r y - t*(r y+1)) ∂Q := by
    erw [tiltGap, ofReal_integral_eq_lintegral_ofReal
      (hr.sub ((hr.add (integrable_const 1)).const_mul t)).pos_part
      (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
    simp [r, ENNReal.ofReal_max]
  have hm : Measurable (fun z : ℝ × Ω => ENNReal.ofReal (r z.2 - z.1*(r z.2+1))) := by
    unfold r; fun_prop
  simp_rw [he]
  rw [lintegral_lintegral_swap (show AEMeasurable (Function.uncurry
    (fun t : ℝ => fun y => ENNReal.ofReal (r y - t*(r y+1)))) _ from hm.aemeasurable)]
  have hid (y : Ω) : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (r y - t*(r y+1))) =
      ENNReal.ofReal ((2*(r y-1)^2/(r y+1) + 6*r y - 2)/16) := by
    have hy : 0 ≤ r y := ENNReal.toReal_nonneg
    have hp : 0 < r y+1 := by positivity
    simp_rw [show ∀ t, r y - t*(r y+1) = (r y+1)*(r y/(r y+1)-t) from
      fun t => by field_simp, ENNReal.ofReal_mul hp.le]
    rw [lintegral_const_mul _ (by fun_prop), triangle_area (by positivity),
      ← ENNReal.ofReal_mul hp.le]
    congr 1; field_simp; ring
  simp_rw [hid]
  have hi := ((tri_int P Q).add (hr.const_mul 6)).sub (integrable_const (2:ℝ))
  have hn : ∀ᵐ y ∂Q, 0 ≤ (2*(r y-1)^2/(r y+1) + 6*r y - 2)/16 := by
    filter_upwards with y
    have hy : 0 ≤ r y := ENNReal.toReal_nonneg
    field_simp
    nlinarith
  erw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const 16) hn, integral_div,
    integral_sub ((tri_int P Q).add (hr.const_mul 6)) (integrable_const _),
    integral_add (tri_int P Q) (hr.const_mul 6),integral_const_mul]
  have h1 : (∫ y, r y ∂Q) = 1 := by simpa [r] using Measure.integral_toReal_rnDeriv ha
  rw [h1]
  simp [triangular]
  congr 1; ring

theorem triangular_transfer (ha : U ≪ V) (hac : P ≪ Q)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, tradeoffFn V U t ≤ tradeoffFn Q P t) :
    triangular P Q ≤ triangular U V := by
  have h (t : ℝ) (hp : 0 < t) : tiltGap P Q t ≤ tiltGap U V t := by
    by_cases h1 : t < 1
    · have hpos : 0 < 1-t := by linarith
      have eq {A : Type} [MeasurableSpace A] (M N : Measure A) :
          tiltGap M N t = (1-t)*gap M N (t/(1-t)) := by
        rw [tiltGap,gap,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        rw [mul_max_of_nonneg _ _ hpos.le,mul_zero]
        congr 1; field_simp; ring
      rw [eq,eq]
      apply mul_le_mul_of_nonneg_left _ hpos.le
      let x := t/(1-t)
      have hu := (gap_iff ha (log x) _ (gap_nonneg U V (exp (log x)))).mp le_rfl
      have hd := (gap_iff hac (log x) _ (gap_nonneg U V (exp (log x)))).mpr
        (fun a h => (hu a h).trans (ht a h))
      rwa [Real.exp_log (show 0 < x by unfold x; positivity)] at hd
    · refine le_trans (integral_nonpos fun y => max_le ?_ le_rfl)
        (integral_nonneg fun _ => le_max_right _ _)
      simp only [Pi.zero_apply]
      nlinarith [ENNReal.toReal_nonneg (a := P.rnDeriv Q y)]
  have hi := setLIntegral_mono' measurableSet_Ioi
    (μ := volume) (fun t ht => ENNReal.ofReal_le_ofReal (h t ht))
  rw [tilt_area hac, tilt_area ha, ENNReal.ofReal_le_ofReal_iff
    (by have : 0 ≤ triangular U V := integral_nonneg fun _ => (by positivity); positivity)] at hi
  linarith


def gaussTri (μ : ℝ) := triangular (gaussianReal μ 1) (gaussianReal 0 1)

lemma gaussian_moment (μ : ℝ) (n : ℕ) :
    let r := fun y => ((gaussianReal μ 1).rnDeriv (gaussianReal 0 1) y).toReal
    Integrable (fun y => r y ^ n) (gaussianReal 0 1) ∧
    (∫ y, r y ^ n ∂gaussianReal 0 1) = exp ((n:ℝ)*(n-1)/2 * μ^2) := by
  intro r
  have he : (fun y => r y ^ n) =ᵐ[gaussianReal 0 1]
      fun y => exp (-(n:ℝ)*μ^2/2) * exp ((n*μ)*y) := by
    filter_upwards [gaussianReal_rnDeriv_gaussianReal μ 0 one_ne_zero] with y hy
    have hg : gaussianPDFReal μ 1 y = exp (μ*y-μ^2/2)*gaussianPDFReal 0 1 y := by
      simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
      rw [mul_left_comm,← Real.exp_add]
      congr 2; ring
    simp only [r,hy,gaussianPDF_def,ENNReal.toReal_div,ENNReal.toReal_ofReal
      (gaussianPDFReal_nonneg _ _ _)]
    rw [hg,mul_div_cancel_right₀ _ (gaussianPDFReal_pos 0 1 y one_ne_zero).ne',
      ← Real.exp_natCast_mul,← Real.exp_add]
    congr 1; ring
  refine ⟨((integrable_exp_mul_gaussianReal _).const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he, integral_const_mul]
  have h := mgf_gaussianReal (μ := 0) (v := 1) (X := id) (p := gaussianReal 0 1)
    (by simp) (n*μ)
  unfold mgf at h
  simp only [id_eq,NNReal.coe_one] at h
  rw [h,← Real.exp_add]
  congr 1; ring

set_option maxHeartbeats 800000 in
theorem gaussian_triangular_bound {μ : ℝ} (hu : μ^2 ≤ 1/15) :
    gaussTri μ ≤ μ^2 - (μ^2)^2/4 + 2000*(μ^2)^3 := by
  let Q := gaussianReal 0 1
  let P := gaussianReal μ 1
  let r := fun y => (P.rnDeriv Q y).toReal
  have hi (n : ℕ) : Integrable (fun y => r y ^ n) Q := (gaussian_moment μ n).1
  have hm (n : ℕ) : (∫ y, r y ^ n ∂Q) = exp ((n:ℝ)*(n-1)/2 * μ^2) :=
    (gaussian_moment μ n).2
  have i1 := (integrable_const (μ := Q) (16:ℝ)).sub ((hi 1).const_mul 47)
  have i2 := i1.add ((hi 2).const_mul 57)
  have i3 := i2.sub ((hi 3).const_mul 42)
  have i4 := i3.add ((hi 4).const_mul 22)
  have i5 := i4.sub ((hi 5).const_mul 7)
  have hb : gaussTri μ ≤ (∫ y, (16 - 47*r y^1 + 57*r y^2 - 42*r y^3 + 22*r y^4 -
      7*r y^5 + r y^6)/8 ∂Q) := by
    apply integral_mono (tri_int P Q) ((i5.add (hi 6)).div_const 8)
    intro y
    have hy : 0 ≤ r y := ENNReal.toReal_nonneg
    change 2*(r y-1)^2/(r y+1) ≤ (16 - 47*r y^1 + 57*r y^2 - 42*r y^3 +
      22*r y^4 - 7*r y^5 + r y^6)/8
    field_simp
    linarith only [mul_nonneg hy (show 0 ≤ (r y-1)^6 by positivity)]
  refine hb.trans ?_
  erw [integral_div,integral_add i5 (hi 6),integral_sub i4 ((hi 5).const_mul 7),
    integral_add i3 ((hi 4).const_mul 22), integral_sub i2 ((hi 3).const_mul 42),
    integral_add i1 ((hi 2).const_mul 57),integral_sub (integrable_const _) ((hi 1).const_mul 47)]
  simp only [integral_const_mul,hm,integral_const,probReal_univ,one_smul]
  norm_num
  have h (k : ℝ) (hk : 0 ≤ k) (hl : k ≤ 15) :
      -(k*μ^2)^3* (4/18) ≤ exp (k*μ^2) - (1+k*μ^2+(k*μ^2)^2/2) ∧
      exp (k*μ^2) - (1+k*μ^2+(k*μ^2)^2/2) ≤ (k*μ^2)^3*(4/18) := by
    have hp : 0 ≤ k*μ^2 := by positivity
    have hh := Real.exp_bound (n := 3) (x := k*μ^2) (by
      rw [abs_of_nonneg hp]; nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg μ)]) (by decide)
    rw [abs_of_nonneg hp] at hh
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  have h1 := (h 1 (by norm_num) (by norm_num)).2
  rw [one_mul] at h1
  linarith only [h1,(h 3 (by norm_num) (by norm_num)).1,(h 6 (by norm_num) (by norm_num)).2,
    (h 10 (by norm_num) (by norm_num)).1,(h 15 (by norm_num) (by norm_num)).2,
    show 0 ≤ μ^6 by positivity]


lemma tri_score (ha : P ≪ Q) (f : Ω → ℝ) (hp : MemLp f 2 P) (hq : MemLp f 2 Q) :
    2*((∫ y, f y ∂P) - ∫ y, f y ∂Q) ≤
      ((∫ y, f y^2 ∂P) + ∫ y, f y^2 ∂Q)/2 + triangular P Q := by
  let r := fun y => (P.rnDeriv Q y).toReal
  have h1 := (integrable_toReal_rnDeriv_mul_iff ha).mpr (hp.integrable (by norm_num))
  have h2 := (integrable_toReal_rnDeriv_mul_iff ha).mpr hp.integrable_sq
  have h3 := hq.integrable (by norm_num)
  have he (g : Ω → ℝ) : (∫ y, r y*g y ∂Q) = ∫ y, g y ∂P := integral_rnDeriv_smul ha
  have h := integral_mono ((h1.sub h3).const_mul 2)
    (((h2.add hq.integrable_sq).div_const 2).add (tri_int P Q)) (fun y => by
      have hy : 0 ≤ r y := ENNReal.toReal_nonneg
      change 2*(r y*f y-f y) ≤ (r y*f y^2+f y^2)/2 + 2*(r y-1)^2/(r y+1)
      field_simp
      linarith only [sq_nonneg ((r y+1)*f y-2*(r y-1))])
  simp only [Pi.add_apply,Pi.sub_apply] at h
  erw [integral_const_mul,integral_sub h1 h3,integral_add
    ((h2.add hq.integrable_sq).div_const 2) (tri_int P Q),
    integral_div,integral_add h2 hq.integrable_sq,he f,he (fun y => f y^2)] at h
  exact h

lemma centered_moment (f : Ω → ℝ) (hp : MemLp f 2 P) (s c : ℝ) :
    (∫ y, (s*(f y-c))^2 ∂P) =
      s^2*((∫ y, f y^2 ∂P) - 2*c*(∫ y, f y ∂P) + c^2) := by
  have hi := (hp.integrable (by norm_num)).const_mul (2*c)
  simp_rw [mul_pow,show ∀ x : ℝ, (x-c)^2 = x^2-2*c*x+c^2 from fun x => by ring]
  erw [integral_const_mul,integral_add (hp.integrable_sq.sub hi) (integrable_const _),
    integral_sub hp.integrable_sq hi,integral_const_mul]
  simp

/-- Symmetric Le Cam inequality in dual form, with both variances centered separately. -/
theorem symmetric_score {C : ℝ} (hc : 0 < C) (ha : P ≪ Q)
    (ht : triangular P Q * (4+C) ≤ 4*C)
    (f g : Ω → ℝ) (hp : MemLp f 2 P) (hq : MemLp g 2 Q) (a : ℝ)
    (he : ∀ y, g y = f y + a) :
    2*((∫ y, f y ∂P) + a - ∫ y, g y ∂Q) ≤
      ((∫ y, f y^2 ∂P) - (∫ y, f y ∂P)^2 +
       ((∫ y, g y^2 ∂Q) - (∫ y, g y ∂Q)^2))/2 + C := by
  let p := ∫ y, f y ∂P
  let q := ∫ y, g y ∂Q
  let d := p+a-q
  let v := ((∫ y, f y^2 ∂P)-p^2+((∫ y, g y^2 ∂Q)-q^2))/2
  have hh (s : ℝ) : 2*s*d ≤ s^2*(v+d^2/4) + triangular P Q := by
    let u := p-d/2
    let w := q+d/2
    let F := fun y => s*(f y-u)
    have hF : F = fun y => s*(g y-w) := by
      funext y; unfold F u w d; rw [he]; ring
    have hfp : MemLp F 2 P := (hp.sub (memLp_const u)).const_mul _
    have hfq : MemLp F 2 Q := hF.symm ▸ (hq.sub (memLp_const w)).const_mul s
    have h := tri_score ha F hfp hfq
    have h1 : (∫ y, F y ∂P) = s*(p-u) := by
      unfold F; rw [integral_const_mul,integral_sub (hp.integrable (by norm_num)) (integrable_const _)]
      simp [p]
    have h2 : (∫ y, F y ∂Q) = s*(q-w) := by
      rw [hF,integral_const_mul,integral_sub (hq.integrable (by norm_num)) (integrable_const _)]
      simp [q]
    rw [h1,h2,show (∫ y, F y^2 ∂P) = _ from centered_moment f hp s u,
      hF,centered_moment g hq] at h
    unfold v u w p q at *
    linarith only [h]
  change 2*d ≤ v+C
  have hv : 0 ≤ v := by
    have aux {M : Measure Ω} [IsProbabilityMeasure M] (b : Ω → ℝ) (hb : MemLp b 2 M) :
        0 ≤ (∫ y, b y^2 ∂M)-(∫ y, b y ∂M)^2 := by
      have h := centered_moment b hb 1 (∫ y, b y ∂M)
      linarith [show 0 ≤ ∫ y, (1*(b y-(∫ z, b z ∂M)))^2 ∂M from
        integral_nonneg fun _ => sq_nonneg _]
    exact div_nonneg (add_nonneg (aux f hp) (aux g hq)) (by norm_num)
  by_cases hd : d = 0
  · linarith
  have h := hh (4*C/((4+C)*d))
  field_simp at h
  rw [mul_div_cancel_right₀ _ hd, le_div_iff₀ (sq_pos_of_ne_zero hd)] at h
  apply le_of_mul_le_mul_left _ (pow_pos hc 2)
  linarith only [h,mul_le_mul_of_nonneg_right ht (show 0 ≤ (4+C)*d^2 by positivity),
    mul_nonneg hc.le (sq_nonneg (d-C))]


end Symmetric

def PairBound {Ω : Type} [MeasurableSpace Ω] (C : ℝ) (P Q : Measure Ω) :=
  P ≪ Q ∧ triangular P Q * (4+C) ≤ 4*C

def node (n k : ℕ) := (prevWeight n k + if k < 4*n then weight n k else 0)/2

def edges (n : ℕ) := ∑ k ∈ Finset.range (4*n), weight n k

lemma node_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (4*n+1), node n k * f k) =
    ∑ k ∈ Finset.range (4*n), weight n k * ((f (k+1)+f k)/2) := by
  have he := Finset.sum_range_sub (fun k => prevWeight n k * f k) (4*n)
  have hz : prevWeight n 0 = 0 := by simp [prevWeight]
  rw [hz,zero_mul,sub_zero] at he
  rw [Finset.sum_range_succ]
  have hh : (∑ k ∈ Finset.range (4*n), node n k * f k) =
      ∑ k ∈ Finset.range (4*n), (weight n k * ((f (k+1)+f k)/2) -
        (prevWeight n (k+1)*f (k+1)-prevWeight n k*f k)/2) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hu := Finset.mem_range.mp hk
    rw [node,ite_eq_left hu,(weight_step n k hu).2.1]
    ring
  rw [hh,Finset.sum_sub_distrib,← Finset.sum_div,he,node,ite_eq_right (lt_irrefl _)]
  ring

lemma edges_ge (n : ℕ) : (n:ℝ)^3 ≤ edges n := by
  calc
    _ = ∑ _ ∈ Finset.Ico n (2*n), (n : ℝ)^2 := by
      rw [Finset.sum_const, Nat.card_Ico, show 2*n-n=n by omega, nsmul_eq_mul]; ring
    _ ≤ ∑ k ∈ Finset.Ico n (2*n), weight n k := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
      exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
    _ ≤ edges n := Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
      fun _ _ _ => sq_nonneg _

lemma symmetric_slice {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    (M : ℕ → Measure Ω) (hprob : ∀ k, IsProbabilityMeasure (M k))
    {C : ℝ} (hc : 0 < C) (hpriv : ∀ k, k < 4*n → PairBound C (M (k+1)) (M k))
    (f : ℕ → Ω → ℝ) (hf : ∀ k, MemLp (f k) 2 (M k))
    (a : ℝ) (ha : ∀ k, k < 4*n → ∀ y, f k y = f (k+1) y + a) :
    2*a*edges n ≤ (∑ k ∈ Finset.range (4*n+1), node n k * (∫ y, f k y ^ 2 ∂M k)) +
      edges n*C + 20*(4*n+1 : ℕ) := by
  let F := fun k => ∫ y, f k y ∂M k
  let V := fun k => ∫ y, f k y ^ 2 ∂M k
  let B := fun k => 2 * prevWeight n k * F k + prevWeight n k * F k^2 / 2
  have hs : ∀ k ∈ Finset.range (4*n),
      2*a * weight n k + (B (k+1) - B k) ≤ weight n k * ((V (k+1)+V k)/2) +
      weight n k*C + 20 := by
    intro k hk
    have hu := Finset.mem_range.mp hk
    obtain ⟨hp, he, hb⟩ := weight_step n k hu
    have h := symmetric_score hc (hpriv k hu).1 (hpriv k hu).2 _ _ (hf (k+1)) (hf k) a (ha k hu)
    change 2*(F (k+1)+a-F k) ≤ (V (k+1)-F (k+1)^2+(V k-F k^2))/2+C at h
    have hj : 2*(weight n k-prevWeight n k)*F k ≤ weight n k*F k^2/2 + 18 := by
      have hh := mul_nonneg hp.le (sq_nonneg (F k-2*(1-prevWeight n k/weight n k)))
      have eq := div_mul_cancel₀ (prevWeight n k) hp.ne'
      linarith only [hh,hb,congrArg (fun z => z*F k) eq]
    unfold B
    rw [he]
    linarith only [hj,mul_le_mul_of_nonneg_left h hp.le,mul_nonneg (show 0 ≤ prevWeight n k from sq_nonneg _) (sq_nonneg (F k))]
  have hsum := Finset.sum_le_sum hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsum
  have hb : B (4*n) = 8*F (4*n)+2*F (4*n)^2 := by
    unfold B prevWeight; rw [show min (4*n) (4*n+2-4*n) = 2 by omega]; norm_num; ring
  have hz : B 0 = 0 := by unfold B prevWeight; rw [show min 0 (4*n+2-0)=0 by omega]; simp
  rw [hb,hz] at hsum
  change _ ≤ (∑ k ∈ Finset.range (4*n+1), node n k * V k) + _
    + _
  rw [node_sum,edges]
  push_cast at hsum ⊢
  linarith [sq_nonneg (F (4*n)+2)]

theorem symmetric_box {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n) (hT : 0 < T)
    (M : Box T n → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (M x))
    {C : ℝ} (hc : 0 < C)
    (hpriv : ∀ x j k, k < 4*n →
      PairBound C (M (atLevel x j (k+1))) (M (atLevel x j k)))
    (E : Box T n → Ω → Stream T) (he : ∀ x i, MemLp (fun y => E x y i) 2 (M x))
    (hstep : ∀ x j k, k < 4*n → ∀ y i, i ≠ j →
      E (atLevel x j k) y i = E (atLevel x j (k+1)) y i + prefixSum T i j)
    {r : ℝ} (hr : ∀ x, (∑ i, ∫ y, E x y i ^ 2 ∂M x) ≤ T * r^2)
    (s : ℝ) (hs : 0 ≤ s) :
    2*s*(log T-1)*(edges n) ≤ edges n * (s^2*π^2*r^2 + C) +
      20 * (4*n+1 : ℕ) := by
  let V := fun j x => ∫ y, direction s j (E x y) ^ 2 ∂M x
  let A := edges n * C + 20 * (4*n+1 : ℕ)
  let G := fun j x => edges n * V j x + (A - 2 * (s * slope T j) * (edges n))
  let w := fun i : Fin (4*n+1) => node n i.val
  have hw : (∑ i, w i) = edges n := by
    have hh := node_sum n (fun _ => 1)
    rw [show (1+1:ℝ)/2 = 1 by norm_num] at hh
    simp only [mul_one] at hh
    exact (Fin.sum_univ_eq_sum_range (node n) _).trans hh
  have ht : 1 ≤ edges n := le_trans (one_le_pow₀ (by exact_mod_cast hn : (1:ℝ) ≤ n)) (edges_ge n)
  have hp : 0 < edges n := zero_lt_one.trans_le ht
  have hg : ∀ j x, 0 ≤ ∑ i, w i * G j (Function.update x j i) := by
    intro j x
    let u := atLevel x j
    have h := symmetric_slice hn (fun k => M (u k)) (fun k => hprob _) hc (hpriv x j)
      (fun k y => direction s j (E (u k) y)) (fun k => direction_mem (he _) _ _) (s * slope T j)
      (fun k hk y => direction_step _ _ _ _ (hstep x j k hk y))
    have hv : (∑ i, w i * V j (Function.update x j i)) =
        ∑ k ∈ Finset.range (4*n+1), node n k * V j (u k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => node n k * V j (u k))]
      apply Finset.sum_congr rfl
      intro i _
      simp [u,atLevel,w,min_eq_left (show i.val ≤ 4*n by omega)]
    change _ ≤ (∑ k ∈ Finset.range (4*n+1), node n k * V j (u k)) + edges n * C + _ at h
    rw [← hv, add_assoc] at h
    change _ ≤ _ + A at h
    unfold G
    simp_rw [mul_add, mul_left_comm (w _) (edges n)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw, ← mul_add]
    exact mul_nonneg hp.le (by linarith)
  obtain ⟨x,hx⟩ := sum_slices w (fun i => by unfold w node prevWeight weight; split <;> positivity) (hw.symm ▸ hp) G hg
  have hV : ∑ j, V j x ≤ s^2 * π^2 * (T * r^2) :=
    (direction_risk (he x) s).trans (mul_le_mul_of_nonneg_left (hr x) (by positivity))
  have hd : (∑ j, slope T j) = frobInner (prefixSum T) (skew T) := by
    unfold slope frobInner
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold G at hx
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, hd] at hx
  unfold A at hx
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hT : (0 : ℝ) < T)
  linarith only [hx, mul_le_mul_of_nonneg_left hV hp.le,
    mul_le_mul_of_nonneg_left (skew_pairing_lower hT) (mul_nonneg hs hp.le)]

lemma sym_binary {C r : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < C)
    {M : Bits (m*(4*n)) → Measure (Stream (m*(4*n)))}
    (hp : ∀ x, IsProbabilityMeasure (M x))
    (hM : ∀ x y, bitAdj x y → PairBound C (M x) (M y))
    (hr : AvgAtMost M count r) :
    (log m-1)/π/√(C+100/(n:ℝ)^2) ≤ r := by
  have ht := lt_of_lt_of_le (by positivity : 0 < (n:ℝ)^3) (edges_ge n)
  apply optimize hr.1 (by positivity)
  intro s hs
  have he := symmetric_box hn hm (fun x => M (pack x)) (fun _ => hp _) hc
    (fun x j k hk => hM _ _ (pack_step x j k hk).1)
    residual (residual_mem hr) residual_step (residual_risk hn hr) s hs
  push_cast at he
  have hcost : 20 * (4*(n:ℝ)+1) ≤ edges n * (100 / (n:ℝ)^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (edges_ge n) (by positivity))
    rw [show (n:ℝ)^3 * (100 / (n:ℝ)^2) = 100 * n by field_simp]
    linarith [(Nat.one_le_cast.mpr hn : (1:ℝ) ≤ n)]
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,hcost]

lemma wide_geometry {μ : ℝ} (hμ : 0 < μ) (hz : 320 ≤ log (μ*T))
    (hn : 0 < n) (hlo : √(log (μ*T))/2 ≤ μ*n) (hhi : μ*n ≤ 9*√(log (μ*T))) :
    let m := T/(4*n)
    let z := log (μ*T)
    0 < m ∧ z ≤ 4 * (n:ℝ)^2 * μ^2 ∧
    center (μ*T) - 25 ≤ log m / π ∧
    √((T:ℝ) / (m*(4*n) : ℕ)) ≤ 1 + 320/z := by
  intro m z
  change 320 ≤ z at hz
  change √z / 2 ≤ μ*n at hlo
  change μ*n ≤ 9*√z at hhi
  have hp : 0 < z := by linarith
  have hT : 0 < (T:ℝ) := by
    by_contra! h
    have ht := le_antisymm h (Nat.cast_nonneg _)
    norm_num [z,ht] at hz
  have he : exp z = μ*T := Real.exp_log (by positivity)
  have hex : z^2 ≤ 4*(μ*T) := by
    have h := pow_le_pow_left₀ (show 0 ≤ z/2+1 by positivity) (Real.add_one_le_exp (z/2)) 2
    rw [sq (exp _), ← Real.exp_add, show z/2+z/2=z by ring, he] at h
    nlinarith
  have hs : √z ≤ z := by nlinarith [Real.sq_sqrt hp.le]
  have hb : (4*(n:ℝ))*z ≤ 160*T := by
    apply le_of_mul_le_mul_left _ hμ
    linarith [sq_nonneg z, mul_le_mul_of_nonneg_right (hhi.trans (mul_le_mul_of_nonneg_left hs (by norm_num))) hp.le]
  have hq : (m:ℝ) * (4*n:ℝ) ≤ T := by exact_mod_cast Nat.div_mul_le_self T (4*n)
  have hr : (T:ℝ) < ((m:ℝ)+1)*(4*n) := by
    exact_mod_cast (show T < (m+1)*(4*n) from (Nat.div_lt_iff_lt_mul (by positivity)).mp
      (Nat.lt_succ_self m))
  have hhalf : (T:ℝ) ≤ 2*((m:ℝ)*(4*n)) := by
    linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ 4*(n:ℝ) by positivity)]
  have hm : 0 < (m:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (m:ℝ)*(4*n)) (by positivity)
  have hm1 : 0 < m := Nat.cast_pos.mp hm
  have hl : z ≤ 4 * (n:ℝ)^2 * μ^2 := by
    have h := pow_le_pow_left₀ (by positivity) hlo 2
    rw [div_pow, Real.sq_sqrt hp.le] at h; linarith
  refine ⟨hm1,hl,?_,?_⟩
  · have hh : μ*T ≤ 72*(m:ℝ)*√z := by
      linarith [mul_le_mul_of_nonneg_left hhalf hμ.le, mul_le_mul_of_nonneg_left hhi hm.le]
    have hg := Real.log_le_log (by positivity) hh
    rw [Real.log_mul (show 72*(m:ℝ) ≠ 0 by positivity) (by positivity),Real.log_mul (show (72:ℝ) ≠ 0 by norm_num) (by positivity),
      Real.log_sqrt hp.le] at hg
    unfold center
    rw [sub_le_iff_le_add,div_le_iff₀ pi_pos,add_mul,div_mul_cancel₀ _ pi_pos.ne']
    unfold z at hg
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<72),pi_gt_three]
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have h1 : (T:ℝ) ≤ (1+320/z)*(m*(4*n):ℝ) := by
      field_simp
      linarith [mul_lt_mul_of_pos_right hr hp]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by
      have : 0 < 320/z := by positivity
      linarith) (by decide : 2 ≠ 0)) (by positivity))


theorem uniform_symmetric_lower {α C r : ℝ} (ha : 0 < α) (hc : α^2 ≤ C)
    (hz : 1 ≤ log (α*T)) (hb : α ≤ 8*√(log (α*T)))
    {M : Bits T → Measure (Stream T)} (hp : ∀ x, IsProbabilityMeasure (M x))
    (hM : ∀ {d : ℕ} (h : d ≤ T) x y, bitAdj x y →
      PairBound C (restrictRelease h M x) (restrictRelease h M y))
    (hr : AvgAtMost M count r) :
    (center (α*T)-500)/√C ≤ r := by
  let z := log (α*T)
  have hc' : 0 < C := (pow_pos ha 2).trans_le hc
  have hcen : center (α*T) ≤ z := (center_range hz).2.1
  rw [div_le_iff₀ (by positivity)]
  have hr0 := hr.1
  by_cases hu : 320 ≤ z
  · have hz' : 0 < z := by linarith
    let n := ⌈√z/α⌉₊
    let m := T/(4*n)
    have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
    have hl : √z ≤ α*n := by
      rw [mul_comm]; exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
    have hh : α*n ≤ 9*√z := by
      have h := (Nat.ceil_lt_add_one (show 0 ≤ √z/α by positivity))
      change α ≤ 8*√z at hb
      unfold n
      linarith [mul_lt_mul_of_pos_left h ha,mul_div_cancel₀ (√z) ha.ne']
    obtain ⟨hm,_,hlog,hpad⟩ := wide_geometry ha hu hn (by linarith [Real.sqrt_nonneg z]) hh
    have hm' : 0 < m := hm
    have hd : m*(4*n) ≤ T := Nat.div_mul_le_self _ _
    have hx := sym_binary hn hm' hc' (M := restrictRelease hd M)
      (fun _ => (Measure.isProbabilityMeasure_map_iff
        (measurable_crop hd).aemeasurable).mpr (hp _)) (hM hd)
      (restrict_risk (by positivity) hd hr)
    rw [div_le_iff₀ (by positivity)] at hx
    have hnum : center (α*T)-26 ≤ (log m-1)/π := by
      change center (α*T)-25 ≤ log m/π at hlog
      rw [sub_div]; linarith [show 1 / π ≤ 1 from (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])]
    have hc2 : z ≤ (n:ℝ)^2*C := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg z) hl 2
      rw [Real.sq_sqrt hz'.le] at h
      linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (n:ℝ))]
    have hs : √(C+100/(n:ℝ)^2) ≤ √C*(1+50/z) := by
      rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hc'.le]
      refine ⟨by positivity,?_⟩
      have hg : 100/(n:ℝ)^2 ≤ C*(100/z) := by field_simp; linarith
      field_simp at hg ⊢
      linarith [mul_le_mul_of_nonneg_right hg hz'.le,show 0 ≤ C*(n:ℝ)^2 by positivity]
    have hd' := mul_le_mul hs hpad (Real.sqrt_nonneg _) (by positivity)
    have hw : center (α*T)-26 ≤ r*√C*(1+420/z) := by
      refine hnum.trans (hx.trans ?_)
      rw [mul_comm _ r,mul_assoc, mul_comm (√((T:ℝ)/(m*(4*n):ℕ))),mul_assoc r]
      apply mul_le_mul_of_nonneg_left _ hr0
      refine hd'.trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      field_simp
      linarith
    by_contra! h
    have hv : r*√C ≤ z := by linarith
    field_simp at hw
    linarith [mul_lt_mul_of_pos_right h hz']
  · exact (by linarith : center (α*T)-500 ≤ 0).trans (by positivity)


theorem symmetric_unbiased {C r : ℝ} (ht : 0 < T) (hc : 0 < C)
    {M : Bits T → Measure (Stream T)} (hp : ∀ x, IsProbabilityMeasure (M x))
    (hM : ∀ x y, bitAdj x y → PairBound C (M x) (M y))
    (hu : Unbiased M) (hr : AvgAtMost M count r) :
    (log T-1)/π/√C ≤ r := by
  apply optimize hr.1 hc
  intro s hs
  let E := fun (x : Bits T) (y : Stream T) => y - count x
  let F := fun j x y => direction s j (E x y)
  let V := fun j x => ∫ y, F j x y ^ 2 ∂M x
  let G := fun j x => V j x + (C - 2*(s*slope T j))
  have hi (x : Bits T) (j : Fin T) : MemLp (F j x) 2 (M x) :=
    direction_mem (E := E x) (error_mem hr x) s j
  have he (x : Bits T) (j : Fin T) : (∫ y, F j x y ∂M x) = 0 := by
    unfold F direction
    simp only [E,Pi.sub_apply]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
      ((error_mem hr x i).integrable (by norm_num)).const_mul (skew T i j))]
    have hi' (i : Fin T) : Integrable (fun y => y i) (M x) := by
      simpa [Pi.add_def] using ((error_mem hr x i).integrable (by norm_num)).add (integrable_const (count x i))
    have hz (i : Fin T) : (∫ y, y i - count x i ∂M x) = 0 := by
      rw [integral_sub (hi' i) (integrable_const _),hu x]; simp
    simp [integral_const_mul,hz]
  have hg (j : Fin T) (x : Bits T) :
      0 ≤ ∑ i : Bool, (1:ℝ)*G j (Function.update x j i) := by
    let u := Function.update x j true
    let v := Function.update x j false
    have haj : bitAdj u v := ⟨j,fun i hi => by simp [u,v,hi]⟩
    have hstep (i : Fin T) : count u i = count v i + prefixSum T i j := by
      rw [← sub_eq_iff_eq_add',count,count,← Finset.sum_sub_distrib,Finset.sum_eq_single j]
      · simp [embed,u,v,prefixSum]
      · intro l _ hl; simp [embed,u,v,hl]
      · simp
    have h := symmetric_score hc (hM u v haj).1 (hM u v haj).2 _ _ (hi u j) (hi v j)
      (s*slope T j) (fun y => direction_step _ _ _ _ (fun i _ => by
        simp only [E,Pi.sub_apply,hstep];ring))
    rw [he,he] at h
    change 2*(0+_-0) ≤ (V j u-0^2+(V j v-0^2))/2+C at h
    rw [Fintype.sum_bool]
    change 0 ≤ 1*G j u+1*G j v
    unfold G
    linarith
  obtain ⟨x,hx⟩ := sum_slices (fun _ : Bool => (1:ℝ)) (by simp) (by simp) G hg
  have hV : ∑ j, V j x ≤ s^2*π^2*(T*r^2) :=
    (direction_risk (E := E x) (error_mem hr x) s).trans
      (mul_le_mul_of_nonneg_left (hr.2 x).2 (by positivity))
  have hd : (∑ j, slope T j) = frobInner (prefixSum T) (skew T) := by
    unfold slope frobInner
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold G at hx
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum,hd] at hx
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ht : (0 : ℝ) < T)
  linarith only [hx,hV,mul_le_mul_of_nonneg_left (skew_pairing_lower ht) hs]

def fourthC (μ : ℝ) := μ^2+3000*(μ^2)^3

lemma fourth_bound {μ : ℝ} (hμ : 0 < μ) (hu : μ ≤ 1/10) :
    gaussTri μ*(4+fourthC μ) ≤ 4*fourthC μ := by
  have h : μ^2 ≤ 1/100 := by nlinarith
  have he : fourthC μ ≤ 1 := by
    unfold fourthC
    linarith [pow_le_pow_left₀ (sq_nonneg _) h 3]
  have h1 := gaussian_triangular_bound (by linarith : μ^2 ≤ 1/15)
  have hc : 0 ≤ fourthC μ := by unfold fourthC; positivity
  have h2 := mul_le_mul_of_nonneg_right he (show 0 ≤ (μ^2)^3 by positivity)
  have h3 := mul_le_mul_of_nonneg_right h (show 0 ≤ (μ^2)^3 by positivity)
  have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4+fourthC μ by positivity)
  unfold fourthC at *
  linarith only [h2,h3,h4,show 0 ≤ μ^10 by positivity,show 0 ≤ μ^6 by positivity]

lemma gdp_pair_bound {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {C μ : ℝ}
    (hc : 0 < C) (hb : gaussTri μ*(4+C) ≤ 4*C)
    (ht : ∀ t ∈ Set.Icc (0:ℝ) 1, gaussianTradeoff μ t ≤ tradeoffFn Q P t) :
    PairBound C P Q := by
  have ha := ac_of_tradeoff_one ((gaussianTradeoff_zero_eq_one μ).symm.le.trans
    (ht 0 ⟨le_rfl,zero_le_one⟩))
  exact ⟨ha,(mul_le_mul_of_nonneg_right (triangular_transfer
    (gaussianReal_absolutelyContinuous μ 0 one_ne_zero) ha ht) (by positivity : 0 ≤ 4+C)).trans hb⟩

lemma gdp_uniform {μ α C r : ℝ} (ha : 0 < α) (hc : α^2 ≤ C)
    (hz : 1 ≤ log (α*T)) (hb : α ≤ 8*√(log (α*T)))
    (hg : gaussTri μ*(4+C) ≤ 4*C)
    {M : Bits T → Measure (Stream T)} (hM : ProbFDP M bitAdj (gaussianTradeoff μ))
    (hr : AvgAtMost M count r) :
    (center (α*T)-500)/√C ≤ r := by
  have hp := hM.1
  apply uniform_symmetric_lower ha hc hz hb hp _ hr
  intro d h x y hxy
  have : ∀ x, IsProbabilityMeasure (restrictRelease h M x) := fun _ =>
    (Measure.isProbabilityMeasure_map_iff (measurable_crop h).aemeasurable).mpr (hp _)
  exact gdp_pair_bound ((pow_pos ha 2).trans_le hc) hg (fun t ht =>
    (hM.2.2 _ _ (pad_adj h hxy) t ht).trans (tradeoffFn_le_map _ _ (measurable_crop h) ht.1))


lemma gdp_risk_lower (d : Model) (hd : d.gdp = true) {μ : ℝ} (hμ : 0 < μ)
    (hu : μ ≤ 1/10) (hz : 32 ≤ log (μ*T)) (ht : 0 < T) :
    (if d.unbiased then (log T-1)/π else center (μ*T)-500)/√(fourthC μ) ≤ bitRisk d μ T := by
  obtain ⟨M,⟨hz₁,hg,hc,hm,_⟩,hu'⟩ := integer_upper ht hμ
  have he : MaxAtMost (M ∘ toInt) count ((1+(1+log T)/π)/μ) :=
    ⟨hm.1,fun x i => by simpa only [Function.comp_apply,toInt_eq] using hm.2 (toInt x) i⟩
  have ha : Attains (M ∘ toInt) count bitAdj μ ((1+(1+log T)/π)/μ) :=
    ⟨⟨fun _ => hz₁.1 _,hz₁.2.1,fun _ _ h => hz₁.2.2 _ _ (toInt_adj h)⟩,
      ⟨fun _ => hg.1 _,hg.2.1,fun _ _ h => hg.2.2 _ _ (toInt_adj h)⟩,
      fun t x y h => hc t (toInt x) (toInt y) (fun i hi => by simp [toInt,h i hi]),he,he.avg⟩
  have hh : ((1+(1+log T)/π)/μ) ∈ risks d μ (count (T := T)) bitAdj :=
    ⟨M ∘ toInt,by rw [ite_eq_left hd]; exact ha.2.1,by split; exact he; exact he.avg,
      fun _ => ha.2.2.1,fun _ x i => (hu' _ i).trans (congrFun (toInt_eq x) i)⟩
  apply le_csInf ⟨_,hh⟩
  rintro r ⟨N,hp,hr,_,hmean⟩
  rw [hd,ite_eq_left rfl] at hp
  have hr' : AvgAtMost N count r := by split at hr; exact hr.avg; exact hr
  have hprob := hp.1
  have hc : μ^2 ≤ fourthC μ := by unfold fourthC; exact le_add_of_nonneg_right (by positivity)
  have hc' := (pow_pos hμ 2).trans_le hc
  split
  · rename_i h
    exact symmetric_unbiased ht hc' hprob
      (fun x y hxy => gdp_pair_bound hc' (fourth_bound hμ hu) (hp.2.2 x y hxy)) (hmean h) hr'
  · exact gdp_uniform hμ hc (by linarith)
      (by linarith [Real.one_le_sqrt.mpr (by linarith : 1 ≤ log (μ*T))]) (fourth_bound hμ hu) hp hr'

/-- Uniform GDP separation for both risk metrics and either causality flag. -/
theorem gdp_separation_interval (d : Model) (hd : d.gdp = true) {μ : ℝ} (hμ : 0 < μ) (hu : μ ≤ 1/10)
    (hz : 32 ≤ log (μ*T)) :
    let gain := μ * (bitRisk {d with unbiased := true} μ T -
      bitRisk {d with unbiased := false} μ T)
    let target := log (log (μ*T))/(2*π) + log (1/μ)/π
    |gain - target| ≤ 503 + 3000*μ^4 * log T := by
  intro gain target
  have ht : 0 < T := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hz
  obtain ⟨_,hh⟩ := unbiased_interval {d with unbiased := true} rfl hμ ht
  obtain ⟨_,hc⟩ := biased_interval {d with unbiased := false} rfl hμ (by linarith) hz
  have hl : (log T-1)/π/√(fourthC μ) ≤ bitRisk {d with unbiased := true} μ T :=
    gdp_risk_lower {d with unbiased := true} hd hμ hu hz ht
  have hb : (center (μ*T)-500)/√(fourthC μ) ≤ bitRisk {d with unbiased := false} μ T :=
    gdp_risk_lower {d with unbiased := false} hd hμ hu hz ht
  have he : target = log T / π - center (μ*T) := by
    unfold target center
    rw [Real.log_div one_ne_zero hμ.ne',Real.log_one,
      Real.log_mul hμ.ne' (Nat.cast_ne_zero.mpr ht.ne')]
    ring
  have hπ : 1 / π ≤ 1 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])
  have ht0 := Real.log_natCast_nonneg T
  have hv : log (μ*T) ≤ log T :=
    Real.log_le_log (by positivity) (mul_le_of_le_one_left (by positivity) (by linarith))
  have hw : center (μ*T) ≤ log T := (center_range (by linarith : 1 ≤ log (μ*T))).2.1.trans hv
  have hw' : (log T - 1) / π ≤ log T := (div_le_iff₀ pi_pos).mpr
    (by linarith [mul_le_mul_of_nonneg_left pi_gt_three.le ht0])
  have scale_bound (a r : ℝ) (ha : a ≤ log T) (hr : a / √(fourthC μ) ≤ r) :
      a - 3000*μ^4 * log T ≤ μ * r := by
    have hg := mul_le_mul_of_nonneg_left hr hμ.le
    rw [show μ * (a / √(fourthC μ)) = a * (μ/√(fourthC μ)) by ring] at hg
    have hs : μ ≤ √(fourthC μ) := Real.le_sqrt_of_sq_le (by
      unfold fourthC; exact le_add_of_nonneg_right (by positivity))
    have hpos := hμ.trans_le hs
    have h2 : μ/√(fourthC μ) ≤ 1 := (div_le_one hpos).mpr hs
    have h1 : 1-3000*μ^4 ≤ μ/√(fourthC μ) := by
      have hh : √(fourthC μ) ≤ μ+3000*μ^4*μ := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity,?_⟩
        unfold fourthC
        linarith [show 0 ≤ μ^6 by positivity,show 0 ≤ μ^10 by positivity]
      rw [le_div_iff₀ hpos]
      linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 3000*μ^4 by positivity)]
    linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h2),
      mul_le_mul_of_nonneg_right h1 ht0]
  have h1 := scale_bound _ _ hw' hl
  have h2 := scale_bound _ _ (by linarith : center (μ*T)-500 ≤ log T) hb
  rw [le_div_iff₀ hμ] at hh hc
  rw [sub_div] at h1
  rw [add_div] at hh
  rw [he,abs_le]
  unfold gain
  constructor <;> linarith


def akCost := (0.0710 : ℝ) / log 2 ^ 3
def signed19Cost := ((19:ℝ)^2-1)/(38*log 19 ^ 3)
def binaryCost := 1 / log 2 ^ 3

def BeatsLeading (c T ε δ : ℝ) :=
  c * log T ^ 3 / ε^2 < 2 * log (1/δ) / π^2 * log T ^ 2 / ε^2

theorem explicit_crossovers {T ε δ : ℝ} (hT : 1 < T) (hε : 0 < ε) :
    (BeatsLeading akCost T ε δ ↔ π^2/2 * akCost * log T < log (1/δ)) ∧
    (BeatsLeading signed19Cost T ε δ ↔ π^2/2 * signed19Cost * log T < log (1/δ)) ∧
    (BeatsLeading binaryCost T ε δ ↔ π^2/2 * binaryCost * log T < log (1/δ)) :=
  ⟨leading_crossover hT hε,leading_crossover hT hε,leading_crossover hT hε⟩

lemma log19_bounds : 2.944438 < log 19 ∧ log 19 < 2.944440 := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := 1/20) (by norm_num) 6)
  rw [show (1-1/20:ℝ) = 19/(2^2*5) by norm_num,Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log_five_gt_d9,log_five_lt_d9]

theorem crossover_decimals :
    (1.052 < π^2/2 * akCost ∧ π^2/2 * akCost < 1.0521) ∧
    (1.831 < π^2/2 * signed19Cost ∧ π^2/2 * signed19Cost < 1.8314) ∧
    (14.818 < π^2/2 * binaryCost ∧ π^2/2 * binaryCost < 14.8182) := by
  have hp := pow_lt_pow_left₀ pi_gt_d6 (by norm_num) (by decide : 2 ≠ 0)
  have hq := pow_lt_pow_left₀ pi_lt_d6 pi_pos.le (by decide : 2 ≠ 0)
  have ha := pow_lt_pow_left₀ log_two_gt_d9 (by norm_num) (by decide : 3 ≠ 0)
  have hb := pow_lt_pow_left₀ log_two_lt_d9 (by positivity) (by decide : 3 ≠ 0)
  have hc := pow_lt_pow_left₀ log19_bounds.1 (by norm_num) (by decide : 3 ≠ 0)
  have hd := pow_lt_pow_left₀ log19_bounds.2 (by positivity) (by decide : 3 ≠ 0)
  have h2 : 0 < log 2 := by positivity
  have h19 : 0 < log 19 := by positivity
  unfold akCost signed19Cost binaryCost
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> field_simp <;> linarith

theorem concrete_binary_crossover :
    BeatsLeading binaryCost 65536 (1/2) ((65536:ℝ)^15)⁻¹ ∧
    ¬ BeatsLeading binaryCost 65536 (1/2) ((65536:ℝ)^14)⁻¹ := by
  unfold BeatsLeading
  rw [leading_crossover (by norm_num) (by norm_num),leading_crossover (by norm_num) (by norm_num),
    one_div,one_div,inv_inv,inv_inv,Real.log_pow,Real.log_pow]
  have h : 0 < log 65536 := by positivity
  push_cast
  constructor
  · exact mul_lt_mul_of_pos_right (by linarith [crossover_decimals.2.2.2]) h
  · exact not_lt.mpr (mul_le_mul_of_nonneg_right (by linarith [crossover_decimals.2.2.1]) h.le)


theorem concrete_fourth_order (d : Model) (hd : d.gdp = true) :
    let T := (2:ℕ)^1048576
    let μ := (1:ℝ)/64
    170 < μ^2*log T ∧ μ^4*log T < 1/20 ∧
    |μ*(bitRisk {d with unbiased := true} μ T-bitRisk {d with unbiased := false} μ T) -
      (log (log (μ*T))/(2*π)+log (1/μ)/π)| ≤ 653 := by
  intro T μ
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : 0 < (2:ℕ)) _)
  have he : log T = 1048576*log 2 := by
    unfold T
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  have hm : log μ = -(6*log 2) := by
    rw [show μ = ((2:ℝ)^6)⁻¹ by norm_num [μ],Real.log_inv,Real.log_pow]; norm_num
  have hz : 32 ≤ log (μ*T) := by
    rw [Real.log_mul (by norm_num [μ]) ht.ne',hm,he]
    linarith [log_two_gt_d9]
  have h1 : 170 < μ^2*log T := by rw [he]; unfold μ; linarith [log_two_gt_d9]
  have h2 : μ^4*log T < 1/20 := by rw [he]; unfold μ; linarith [log_two_lt_d9]
  refine ⟨h1,h2,(gdp_separation_interval d hd (by norm_num [μ] : 0 < μ)
    (by norm_num [μ]) hz).trans ?_⟩
  rw [mul_assoc]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left h2.le (by norm_num : (0:ℝ) ≤ 3000)) 503).trans (by norm_num)

/-- Comparison with the actual factorization lower bound, including its finite loss. -/
theorem finite_factor_comparison {m : ℕ} (ht : 0 < T)
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (hLR : L * R = prefixSum T) {ρ : ℝ} (hρ : 0 < ρ) {v : ℝ≥0}
    (h : ProbZCDP (dpMFReleaseMech L R v) SingleEntryAdj ρ)
    {c ε : ℝ} (hε : 0 < ε) (hl : 1 ≤ log T)
    (hgap : 2*ρ*π^2*c*log T^3 < ε^2*(log T-1)^2) :
    c*log T^3/ε^2 < calibratedFrobRMSE L v ^ 2 ∧
    c*log T^3/ε^2 < calibratedInfRMSE L v ^ 2 := by
  obtain ⟨hf,hi⟩ := private_factor_lower ht L R hLR hρ h
  have hp : 0 ≤ (log T-1)/π/√(2*ρ) := by have := sub_nonneg.mpr hl; positivity
  have hh : c*log T^3/ε^2 < ((log T-1)/π/√(2*ρ))^2 := by
    rw [div_pow, Real.sq_sqrt (by positivity),div_pow]
    field_simp
    linarith
  exact ⟨hh.trans_le (pow_le_pow_left₀ hp hf 2),hh.trans_le (pow_le_pow_left₀ hp hi 2)⟩


section KL
open InformationTheory Filter Topology
variable {β : Type} [MeasurableSpace β]

-- Moment and entropy argument adapted from Paper11_NonConvexSCO.
theorem moment_bound {μ ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r c : ℝ} (hr : 1 < r) (hc : 0 ≤ c) :
    renyiDiv r μ ν ≤ ENNReal.ofReal c →
      μ ≪ ν ∧ ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν ≤ ENNReal.ofReal (Real.exp ((r - 1) * c)) := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  · intro hD
    have hD_lt_top : renyiDiv r μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
    have hac : μ ≪ ν := by
      by_contra hnot
      rw [renyiDiv_of_not_ac hr hnot] at hD_lt_top
      exact hD_lt_top rfl
    refine ⟨hac, ?_⟩
    set I : ℝ≥0∞ := ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν with hI_def
    have hI_ne_top : I ≠ ⊤ := by
      intro htop
      have : renyiDiv r μ ν = ⊤ := by unfold renyiDiv; simp [hr, hac, ← hI_def, htop]
      exact hD_lt_top this
    rw [renyiDiv_of_ac hr hac hI_ne_top] at hD
    by_cases hI0 : I = 0
    · rw [hI0]; exact bot_le
    · have hI_pos : 0 < I.toReal := ENNReal.toReal_pos hI0 hI_ne_top
      have hlog_le : (r - 1)⁻¹ * Real.log I.toReal ≤ c :=
        (ENNReal.ofReal_le_ofReal_iff hc).mp hD
      have hlogI : Real.log I.toReal ≤ (r - 1) * c := by
        have := mul_le_mul_of_nonneg_left hlog_le hr1.le
        rwa [mul_inv_cancel_left₀ hr1.ne'] at this
      rw [← ENNReal.ofReal_toReal hI_ne_top]
      exact ENNReal.ofReal_le_ofReal (by
        calc I.toReal = Real.exp (Real.log I.toReal) := (Real.exp_log hI_pos).symm
          _ ≤ Real.exp ((r - 1) * c) := Real.exp_le_exp.mpr hlogI)

theorem klDiv_le_of_forall_renyiDiv_le {μ ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hz : ∀ r : ℝ, 1 < r → renyiDiv r μ ν ≤ ENNReal.ofReal (r * ρ)) :
    klDiv μ ν ≤ ENNReal.ofReal ρ := by
  -- Use `r = 1 + h` for any `h > 0`: `klFun x ≤ (x^(1+h) - x)/h + 1 - x` for all `x ≥ 0`.
  have hpoint : ∀ (h x : ℝ), 0 < h → 0 ≤ x →
      klFun x ≤ (x ^ (1 + h) - x) / h + 1 - x := by
    intro h x hh hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [Real.zero_rpow (by linarith : (1 + h : ℝ) ≠ 0), klFun_zero]
      simp
    · unfold klFun
      have hexp : 1 + h * Real.log x ≤ Real.exp (h * Real.log x) := by
        linarith [Real.add_one_le_exp (h * Real.log x)]
      have hrpow : x ^ (1 + h) = x * Real.exp (h * Real.log x) := by
        rw [Real.rpow_def_of_pos hx_pos, mul_add, mul_one, Real.exp_add, Real.exp_log hx_pos,
            mul_comm (Real.log x) h]
      have hmul : x * (1 + h * Real.log x) ≤ x ^ (1 + h) := by
        rw [hrpow]
        exact mul_le_mul_of_nonneg_left hexp hx_pos.le
      have hdiv : x * Real.log x ≤ (x ^ (1 + h) - x) / h := by
        rw [le_div_iff₀ hh]
        linarith
      linarith
  -- Step 1: Absolute continuity and moment bound at r = 2
  have h2 := (moment_bound (by norm_num : (1 : ℝ) < 2) (by linarith))
    (hz 2 (by norm_num))
  have hac : μ ≪ ν := h2.1
  -- Step 2: For any `h > 0`, `(klDiv μ ν) ≤ ENNReal.ofReal ((exp(h * (1 + h) * ρ) - 1) / h)`.
  have hbound : ∀ h : ℝ, 0 < h →
      klDiv μ ν ≤ ENNReal.ofReal ((Real.exp (h * (1 + h) * ρ) - 1) / h) := by
    intro h hh
    have hr : (1 : ℝ) < 1 + h := by linarith
    have hm := (moment_bound hr (mul_nonneg (by linarith) hρ)) (hz (1 + h) hr)
    have hI_le : ∫⁻ x, (μ.rnDeriv ν x) ^ (1 + h) ∂ν ≤
        ENNReal.ofReal (Real.exp (h * (1 + h) * ρ)) := by
      have hcalc : (1 + h - 1) * ((1 + h) * ρ) = h * (1 + h) * ρ := by ring
      rw [hcalc] at hm
      exact hm.2
    have hI_ne_top : ∫⁻ x, (μ.rnDeriv ν x) ^ (1 + h) ∂ν ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI_le
    -- Integrability of `(rnDeriv.toReal)^(1+h)` under `ν`
    have hrn_lt_top : ∀ᵐ x ∂ν, μ.rnDeriv ν x < ⊤ := Measure.rnDeriv_lt_top μ ν
    have hint_pow : Integrable (fun x => (μ.rnDeriv ν x).toReal ^ (1 + h)) ν := by
      refine ⟨((Measure.measurable_rnDeriv μ ν).ennreal_toReal.pow_const (1 + h)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hae : (fun x => ‖(μ.rnDeriv ν x).toReal ^ (1 + h)‖ₑ) =ᵐ[ν]
          fun x => (μ.rnDeriv ν x) ^ (1 + h) := by
        filter_upwards [hrn_lt_top] with x hx
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _),
            ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
            ENNReal.ofReal_toReal hx.ne]
      rw [lintegral_congr_ae hae]
      exact lt_top_iff_ne_top.mpr hI_ne_top
    have hint_rn : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
      Measure.integrable_toReal_rnDeriv
    have hint_div : Integrable (fun x => ((μ.rnDeriv ν x).toReal ^ (1 + h) - (μ.rnDeriv ν x).toReal) / h) ν :=
      (hint_pow.sub hint_rn).div_const h
    have hint_add1 : Integrable (fun x => ((μ.rnDeriv ν x).toReal ^ (1 + h) - (μ.rnDeriv ν x).toReal) / h + 1) ν :=
      hint_div.add (integrable_const 1)
    have hint_rhs : Integrable
        (fun x => ((μ.rnDeriv ν x).toReal ^ (1 + h) - (μ.rnDeriv ν x).toReal) / h +
          1 - (μ.rnDeriv ν x).toReal) ν :=
      hint_add1.sub hint_rn
    have hint_kl : Integrable (fun x => klFun (μ.rnDeriv ν x).toReal) ν := by
      refine Integrable.mono' hint_rhs
        ((continuous_klFun.measurable.comp (Measure.measurable_rnDeriv μ ν).ennreal_toReal).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)]
      exact hpoint h (μ.rnDeriv ν x).toReal hh ENNReal.toReal_nonneg
    have hpow_int_eq : ∫ x, (μ.rnDeriv ν x).toReal ^ (1 + h) ∂ν =
        (∫⁻ x, (μ.rnDeriv ν x) ^ (1 + h) ∂ν).toReal := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hint_pow
        (ae_of_all _ fun x => Real.rpow_nonneg ENNReal.toReal_nonneg _)
      have hae : (fun x => ENNReal.ofReal ((μ.rnDeriv ν x).toReal ^ (1 + h))) =ᵐ[ν]
          fun x => (μ.rnDeriv ν x) ^ (1 + h) := by
        filter_upwards [hrn_lt_top] with x hx
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
            ENNReal.ofReal_toReal hx.ne]
      rw [lintegral_congr_ae hae] at h1
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun x => Real.rpow_nonneg ENNReal.toReal_nonneg _)] at h2
    have hrn_int : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = 1 := by
      simpa [measureReal_def] using Measure.integral_toReal_rnDeriv hac
    have hkl_int_le : ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν ≤
        (Real.exp (h * (1 + h) * ρ) - 1) / h := by
      have hmono := integral_mono hint_kl hint_rhs fun x =>
        hpoint h (μ.rnDeriv ν x).toReal hh ENNReal.toReal_nonneg
      have hrhs_eq : ∫ x, (((μ.rnDeriv ν x).toReal ^ (1 + h) - (μ.rnDeriv ν x).toReal) / h +
            1 - (μ.rnDeriv ν x).toReal) ∂ν =
          ((∫⁻ x, (μ.rnDeriv ν x) ^ (1 + h) ∂ν).toReal - 1) / h := by
        rw [integral_sub hint_add1 hint_rn, integral_add hint_div (integrable_const 1),
            integral_div, integral_sub hint_pow hint_rn, integral_const, hpow_int_eq, hrn_int]
        simp
      have htoReal_le : (∫⁻ x, (μ.rnDeriv ν x) ^ (1 + h) ∂ν).toReal ≤
          Real.exp (h * (1 + h) * ρ) := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI_le
        rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at this
      rw [hrhs_eq] at hmono
      exact hmono.trans (div_le_div_of_nonneg_right (by linarith) hh.le)
    rw [klDiv_eq_lintegral_klFun_of_ac hac,
        ← ofReal_integral_eq_lintegral_ofReal hint_kl (ae_of_all _ fun x => klFun_nonneg ENNReal.toReal_nonneg)]

    exact ENNReal.ofReal_le_ofReal hkl_int_le
  have hd : HasDerivAt (fun h : ℝ => exp (h*(1+h)*ρ)) ρ 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul
      ((hasDerivAt_const _ (1:ℝ)).add (hasDerivAt_id' 0))).mul_const ρ).exp
  have ht := hd.tendsto_slope_zero_right
  simp only [zero_add,zero_mul,Real.exp_zero,smul_eq_mul,← div_eq_inv_mul] at ht
  exact ge_of_tendsto (ENNReal.tendsto_ofReal ht) (eventually_mem_nhdsWithin.mono
    fun h hh => hbound h hh)

end KL


section Tangent
open Set InformationTheory

lemma denom_pos {b t : ℝ} (hb : b^2 < 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < 1-b^2*t^2 := by
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) (sq_nonneg b)]

def entropyKernel (b t : ℝ) := b^2/(1-b^2*t^2)

lemma kernel_cont {b : ℝ} (hb : b^2 < 1) :
    ContinuousOn (entropyKernel b) (Icc 0 1) :=
  continuousOn_const.div (by fun_prop) fun _ ht => (denom_pos hb ht).ne'

lemma kernel_area {b : ℝ} (hb : b^2 < 1) :
    (∫ t in (0:ℝ)..1, entropyKernel b t) = b/2 * log ((1+b)/(1-b)) := by
  let F := fun t => b/2*(log (1+b*t)-log (1-b*t))
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt F (entropyKernel b t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hg := denom_pos hb ht
    have hp : 0 < 1+b*t := by nlinarith [sq_nonneg (1+b*t)]
    have hn : 0 < 1-b*t := by nlinarith [sq_nonneg (1-b*t)]
    have hh := (hasDerivAt_id' t).const_mul b
    convert ((((hh.const_add 1).log hp.ne').sub
      ((hh.const_sub 1).log hn.ne')).const_mul (b/2)) using 1
    unfold entropyKernel
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((kernel_cont hb).intervalIntegrable_of_Icc zero_le_one)]
  have hp : 0 < 1+b := by nlinarith [sq_nonneg (1+b)]
  have hn : 0 < 1-b := by nlinarith [sq_nonneg (1-b)]
  simp [F,Real.log_div hp.ne' hn.ne']

lemma entropy_tangent {b : ℝ} (hb : b^2 < 1) :
    ∃ k : ℝ, 0 < k ∧ ∀ z : ℝ, z^2 < 1 →
      b/2*log ((1+b)/(1-b)) + k*(z^2-b^2) ≤ z/2*log ((1+z)/(1-z)) := by
  let g := fun t => 1/(1-b^2*t^2)^2
  have hg : ContinuousOn g (Icc 0 1) := continuousOn_const.div (by fun_prop)
    fun _ ht => (pow_pos (denom_pos hb ht) 2).ne'
  have hi := hg.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  refine ⟨∫ t in (0:ℝ)..1, g t,?_,?_⟩
  · have hh : (∫ _t in (0:ℝ)..1, (1:ℝ)) ≤ ∫ t in (0:ℝ)..1, g t := by
      apply intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi
      intro t ht
      have hp := denom_pos hb ht
      rw [show g t = _ from rfl,one_le_div (pow_pos hp 2)]
      exact pow_le_one₀ hp.le (by nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg t)])
    simpa using lt_of_lt_of_le (by simp : (0:ℝ) < ∫ _t in (0:ℝ)..1, (1:ℝ)) hh
  intro z hz
  have h1 := (kernel_cont hb).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have h2 := (kernel_cont hz).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [← kernel_area hb,← kernel_area hz,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add h1 (hi.mul_const _)]
  apply intervalIntegral.integral_mono_on zero_le_one (h1.add (hi.mul_const _)) h2
  intro t ht
  have hp := denom_pos hb ht
  have hq := denom_pos hz ht
  unfold g entropyKernel
  rw [le_div_iff₀ hq]
  field_simp
  linarith only [mul_nonneg (sq_nonneg t) (sq_nonneg (z^2-b^2))]

lemma contrast_identity (x : ℝ) (hx : 0 < x) :
    let z := (x-1)/(x+1)
    z^2 < 1 ∧ (1+z)/(1-z) = x := by
  intro z
  have h : 1-z = 2/(x+1) := by unfold z; field_simp; ring
  constructor
  · unfold z; field_simp; linarith
  · rw [h]; unfold z; field_simp; ring

lemma tanh_contrast (u : ℝ) : tanh u = (exp (2*u)-1)/(exp (2*u)+1) := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,Real.exp_neg,
    two_mul,Real.exp_add]
  have h := Real.exp_pos u
  field_simp


theorem zcdp_pair_bound {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {u : ℝ} (hu : 0 < u)
    (hp : klDiv P Q ≤ ENNReal.ofReal (budget u))
    (hq : klDiv Q P ≤ ENNReal.ofReal (budget u)) :
    PairBound (sharpC u) P Q := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp)
  obtain ⟨hb,hj⟩ := klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq)
  have ht := contrast_identity _ (exp_pos (2*u))
  change ((exp (2*u)-1)/(exp (2*u)+1))^2 < 1 ∧ _ at ht
  rw [← tanh_contrast] at ht
  obtain ⟨k,hk,hk'⟩ := entropy_tangent ht.1
  simp_rw [ht.2,Real.log_exp] at hk'
  let r := fun y => (P.rnDeriv Q y).toReal
  let c := budget u - 2*k*tanh u^2
  have hr : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hl : Integrable (fun y => r y*llr P Q y) Q := (integrable_toReal_rnDeriv_mul_iff ha).mpr hi
  have h := integral_mono_ae (((hr.add (integrable_const 1)).const_mul c).add
      ((tri_int P Q).const_mul k)) (hl.add hj) (by
    filter_upwards [neg_llr hb,hb.ae_le (Measure.rnDeriv_pos ha),Measure.rnDeriv_lt_top P Q]
      with y hy hy' hy''
    have hpos : 0 < r y := ENNReal.toReal_pos hy'.ne' hy''.ne
    obtain ⟨hz,he⟩ := contrast_identity _ hpos
    have hg := hk' _ hz
    rw [he] at hg
    change -llr Q P y = log (r y) at hy
    change c*(r y+1)+k*(2*(r y-1)^2/(r y+1)) ≤ r y*log (r y) + llr Q P y
    rw [show llr Q P y = -log (r y) by linarith]
    unfold c budget
    field_simp at hg ⊢
    linarith only [hg])
  have h1 : (∫ y, r y ∂Q) = 1 := by simpa [r] using Measure.integral_toReal_rnDeriv ha
  have h2 : (∫ y, r y*llr P Q y ∂Q) = ∫ y, llr P Q y ∂P := integral_rnDeriv_smul ha
  erw [integral_add ((hr.add (integrable_const 1)).const_mul c) ((tri_int P Q).const_mul k),
    integral_const_mul,integral_const_mul,integral_add hr (integrable_const _),
    integral_add hl hj,h1,h2,← toReal_klDiv_of_measure_eq ha (by simp),
    ← toReal_klDiv_of_measure_eq hb (by simp)] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  have hρ : 0 ≤ budget u := by
    unfold budget
    rw [tanh_eq_sinh_div_cosh]
    have := Real.sinh_pos_iff.mpr hu
    have := Real.cosh_pos u
    positivity
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
  rw [ENNReal.toReal_ofReal hρ] at h3 h4
  have h5 : triangular P Q ≤ 4*tanh u^2 := by
    apply le_of_mul_le_mul_left _ hk
    unfold c at h
    unfold triangular
    linarith only [h,h3,h4]
  refine ⟨ha,(mul_le_mul_of_nonneg_right h5 (show 0 ≤ 4+sharpC u by unfold sharpC; positivity)).trans_eq ?_⟩
  rw [sharpC,tanh_eq_sinh_div_cosh,div_pow,cosh_sq]
  field_simp
  ring

end Tangent


/-- The GDP constant in its defining triangular-discrimination form. -/
def exactGDP (μ : ℝ) := 4*gaussTri μ/(4-gaussTri μ)

lemma gaussTri_range {μ : ℝ} (hμ : 0 < μ) : 0 < gaussTri μ ∧ gaussTri μ < 4 := by
  let P := gaussianReal μ 1
  let Q := gaussianReal 0 1
  let r := fun y => (P.rnDeriv Q y).toReal
  have ha : P ≪ Q := gaussianReal_absolutelyContinuous _ _ one_ne_zero
  have hb : Q ≪ P := gaussianReal_absolutelyContinuous _ _ one_ne_zero
  have hi := tri_int P Q
  have hr : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have h1 : (∫ y, r y ∂Q) = 1 := by simpa [r] using Measure.integral_toReal_rnDeriv ha
  constructor
  · have hn : 0 ≤ gaussTri μ := integral_nonneg fun _ => by positivity
    refine hn.lt_of_ne (fun he => ?_)
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => by
      simp only [Pi.zero_apply]; positivity) hi).mp he.symm
    have hh : (∫ y, r y^2 ∂Q) = ∫ _y, (1:ℝ) ∂Q := by
      apply integral_congr_ae
      filter_upwards [hz] with y hy
      change 2*(r y-1)^2/(r y+1) = 0 at hy
      have hp : 0 ≤ r y := ENNReal.toReal_nonneg
      field_simp at hy
      nlinarith
    have hm : (∫ y, r y^2 ∂Q) = exp (μ^2) := by
      have hh' := (gaussian_moment μ 2).2
      norm_num at hh'
      exact hh'
    rw [hm] at hh
    simp at hh
    exact hμ.ne' hh
  · have he : (∫ y, 2*(r y+1) ∂Q) = 4 := by
      rw [integral_const_mul,integral_add hr (integrable_const _),h1]
      norm_num
    rw [← he]
    have hg : ∀ᵐ y ∂Q, 2*(r y-1)^2/(r y+1) < 2*(r y+1) := by
      filter_upwards [hb.ae_le (Measure.rnDeriv_pos ha),Measure.rnDeriv_lt_top P Q] with y hy ht
      have hp : 0 < r y := ENNReal.toReal_pos hy.ne' ht.ne
      field_simp; linarith
    have hj : Integrable (fun y => 2*(r y+1)) Q := (hr.add (integrable_const 1)).const_mul 2
    refine (integral_mono_ae hi hj (hg.mono fun _ hy => hy.le)).lt_of_ne (fun hh => ?_)
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hg.mono fun _ hy => sub_nonneg.mpr hy.le)
      (hj.sub hi)).mp (by erw [integral_sub hj hi]; exact sub_eq_zero.mpr hh.symm)
    obtain ⟨y,hy,hy'⟩ := (hg.and hz).exists
    exact (sub_pos.mpr hy).ne' hy'

lemma exactGDP_spec {μ : ℝ} (hμ : 0 < μ) :
    0 < exactGDP μ ∧ gaussTri μ*(4+exactGDP μ) = 4*exactGDP μ := by
  obtain ⟨hl,hh⟩ := gaussTri_range hμ
  have hp := sub_pos.mpr hh
  unfold exactGDP
  exact ⟨by positivity,by field_simp; ring⟩

lemma sharp_pos {u : ℝ} (hu : 0 < u) : 0 < sharpC u := by
  have := Real.sinh_pos_iff.mpr hu
  unfold sharpC
  positivity

lemma repaired_geometry {C : ℝ} (hc : 0 < C) (hl : exp 1 ≤ √C*T)
    (hb : 2 ≤ ⌈2*π*√(log (√C*T)/C)⌉₊) :
    1 ≤ log (√C*T) ∧ √C ≤ 8*√(log (√C*T)) := by
  have hz := Real.log_le_log (exp_pos _) hl
  rw [Real.log_exp] at hz
  have hh : 1 < 2*π*√(log (√C*T)/C) := by
    by_contra! h
    have h' : ⌈2*π*√(log (√C*T)/C)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using h)
    omega
  rw [Real.sqrt_div (by linarith),← mul_div_assoc,lt_div_iff₀ (by positivity)] at hh
  exact ⟨hz,by linarith [mul_le_mul_of_nonneg_right pi_lt_four.le (Real.sqrt_nonneg (log (√C*T)))]⟩

theorem repaired_second_order_gdp {μ r : ℝ} (hμ : 0 < μ)
    (hl : exp 1 ≤ √(exactGDP μ)*T)
    (hb : 2 ≤ ⌈2*π*√(log (√(exactGDP μ)*T)/exactGDP μ)⌉₊)
    {M : Bits T → Measure (Stream T)} (hM : ProbFDP M bitAdj (gaussianTradeoff μ))
    (hr : AvgAtMost M count r) :
    proposed (√(exactGDP μ)*T) (exactGDP μ) 500 ≤ r := by
  obtain ⟨hc,he⟩ := exactGDP_spec hμ
  obtain ⟨hz,hh⟩ := repaired_geometry hc hl hb
  refine le_trans (le_of_eq ?_) (gdp_uniform (Real.sqrt_pos.mpr hc)
    (Real.sq_sqrt hc.le).le hz hh he.le hM hr)
  unfold proposed center; ring

theorem repaired_second_order_zcdp {u r : ℝ} (hu : 0 < u)
    (hl : exp 1 ≤ √(sharpC u)*T)
    (hb : 2 ≤ ⌈2*π*√(log (√(sharpC u)*T)/sharpC u)⌉₊)
    {M : Bits T → Measure (Stream T)} (hM : ProbZCDP M bitAdj (budget u))
    (hr : AvgAtMost M count r) :
    proposed (√(sharpC u)*T) (sharpC u) 500 ≤ r := by
  have hc := sharp_pos hu
  obtain ⟨hz,hh⟩ := repaired_geometry hc hl hb
  have hp := hM.1
  refine le_trans (le_of_eq ?_) (uniform_symmetric_lower (Real.sqrt_pos.mpr hc)
    (Real.sq_sqrt hc.le).le hz hh hp ?_ hr)
  · unfold proposed center; ring
  intro d h x y hxy
  have : ∀ x, IsProbabilityMeasure (restrictRelease h M x) := fun _ =>
    (Measure.isProbabilityMeasure_map_iff (measurable_crop h).aemeasurable).mpr (hp _)
  have hyx : bitAdj y x := by obtain ⟨i,hi⟩ := hxy; exact ⟨i,fun j hj => (hi j hj).symm⟩
  apply zcdp_pair_bound hu
  · exact klDiv_le_of_forall_renyiDiv_le hM.2.1 (fun a ha =>
      (renyiDiv_map_le ha _ _ (measurable_crop h)).trans (hM.2.2 _ _ (pad_adj h hxy) a ha))
  · exact klDiv_le_of_forall_renyiDiv_le hM.2.1 (fun a ha =>
      (renyiDiv_map_le ha _ _ (measurable_crop h)).trans (hM.2.2 _ _ (pad_adj h hyx) a ha))


theorem integer_symmetric_lower {C r : ℝ} (ht : 0 < T) (hc : 0 < C)
    {M : Integers T → Measure (Stream T)} (hp : ∀ x, IsProbabilityMeasure (M x))
    (hM : ∀ x y, intAdj x y → PairBound C (M x) (M y))
    (hr : AvgAtMost M intCount r) :
    (log T-1)/π/√C ≤ r := by
  apply optimize hr.1 hc
  intro s hs
  by_contra! hlt
  let a := 2*s*(log T-1)
  let b := s^2*π^2*r^2+C
  have hd : 0 < a-b := sub_pos.mpr hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (100/(a-b))
  have hn0 : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn0
  have hn2 : (n : ℝ)^2 ≤ edges n :=
    (pow_le_pow_right₀ (by exact_mod_cast hn1 : (1:ℝ) ≤ n) (by decide : 2 ≤ 3)).trans (edges_ge n)
  have he := symmetric_box hn1 ht (fun x => M (asInt x)) (fun _ => hp _) hc
    (fun x j k hk => hM _ _ (int_step x j k hk).1)
    (fun x y i => y i - intCount (asInt x) i) (fun x => error_mem hr _)
    (fun x j k hk y i _ => by linarith [(int_step x j k hk).2 i])
    (fun x => (hr.2 _).2) s hs
  change a*edges n ≤ edges n*b+_ at he
  push_cast at he
  linarith only [he,mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hn) hn0,
    mul_le_mul_of_nonneg_right hn2 hd.le,(Nat.one_le_cast.mpr hn1 : (1:ℝ) ≤ n)]

theorem integer_exact_gdp {μ r : ℝ} (ht : 0 < T) (hμ : 0 < μ)
    {M : Integers T → Measure (Stream T)} (hM : ProbFDP M intAdj (gaussianTradeoff μ))
    (hr : AvgAtMost M intCount r) :
    (log T-1)/π/√(exactGDP μ) ≤ r := by
  have hp := hM.1
  obtain ⟨hc,he⟩ := exactGDP_spec hμ
  exact integer_symmetric_lower ht hc hp (fun x y h =>
    gdp_pair_bound hc he.le (hM.2.2 x y h)) hr

theorem integer_exact_zcdp {u r : ℝ} (ht : 0 < T) (hu : 0 < u)
    {M : Integers T → Measure (Stream T)} (hM : ProbZCDP M intAdj (budget u))
    (hr : AvgAtMost M intCount r) :
    (log T-1)/π/√(sharpC u) ≤ r := by
  have hp := hM.1
  apply integer_symmetric_lower ht (sharp_pos hu) hp _ hr
  intro x y h
  have hyx : intAdj y x := by
    obtain ⟨i,hi,hj⟩ := h
    exact ⟨i,by rwa [abs_sub_comm],fun j hne => (hj j hne).symm⟩
  exact zcdp_pair_bound hu (klDiv_le_of_forall_renyiDiv_le hM.2.1 (hM.2.2 x y h))
    (klDiv_le_of_forall_renyiDiv_le hM.2.1 (hM.2.2 y x hyx))


section LargeBudget
open Filter Topology

/-- Normalized second moment of the centered lattice Gaussian. -/
def latticeMSE (ρ : ℝ) := (∑' j : ℤ, (j:ℝ)^2*bell ρ 0 j)/theta ρ 0

lemma theta_limit : Tendsto (fun ρ => theta ρ 0) atTop (𝓝 1) := by
  let g := fun j : ℤ => if j = 0 then (1:ℝ) else 0
  have he : (∑' j, g j) = 1 := by simp [g]
  rw [← he]
  apply tendsto_tsum_of_dominated_convergence (f := fun ρ j => bell ρ 0 j)
    (bell_summable zero_lt_one 0)
  · intro j
    by_cases hj : j = 0
    · simp [hj,bell,g]
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (show 0 < (j:ℝ)^2 by positivity))
    simpa [bell,g,hj,Function.comp_def] using h
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with ρ hρ j
    unfold bell
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hρ) (sq_nonneg _)

lemma lattice_limit : Tendsto (fun ρ => exp ρ*latticeMSE ρ) atTop (𝓝 2) := by
  let f := fun ρ : ℝ => fun j : ℤ => (j:ℝ)^2*exp (ρ*(1-(j:ℝ)^2))
  let g := fun j : ℤ => (if j = 1 then (1:ℝ) else 0)+(if j = -1 then (1:ℝ) else 0)
  have he : (∑' j, g j) = 2 := by
    unfold g
    rw [tsum_eq_sum (s := ({1,-1} : Finset ℤ)) (by
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
      simp [hj.1,hj.2])]
    norm_num
  have hh : Tendsto (fun ρ => ∑' j, f ρ j) atTop (𝓝 (∑' j, g j)) := by
    apply tendsto_tsum_of_dominated_convergence (f := f)
      ((bell_summable zero_lt_one 0).mul_left (exp 2))
    · intro j
      by_cases hj : j = 0
      · simp [hj,f,g]
      by_cases h1 : j = 1
      · simp [h1,f,g]
      by_cases h2 : j = -1
      · simp [h2,f,g]
      have hp : 1 < (j:ℝ)^2 := by
        have h : (1:ℤ) < j^2 := by
          rcases (show j ≤ -2 ∨ 2 ≤ j by omega) with h|h <;> nlinarith
        exact_mod_cast h
      have h := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hp))
      simpa [g,h1,h2,f,Function.comp_def,mul_comm (1-(j:ℝ)^2)] using h.const_mul ((j:ℝ)^2)
    · filter_upwards [eventually_ge_atTop (2:ℝ)] with ρ hρ j
      by_cases hj : j = 0
      · simp [hj,f,bell]; positivity
      have hp : 1 ≤ (j:ℝ)^2 := by
        have h : (1:ℤ) ≤ j^2 := by
          rcases (show j ≤ -1 ∨ 1 ≤ j by omega) with h|h <;> nlinarith
        exact_mod_cast h
      unfold f bell
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_right (show (j:ℝ)^2 ≤ exp ((j:ℝ)^2) by
        linarith [Real.add_one_le_exp ((j:ℝ)^2)]) (exp_pos _).le).trans ?_
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      nlinarith
  rw [he] at hh
  have hd := hh.div theta_limit one_ne_zero
  rw [div_one] at hd
  refine hd.congr' (Eventually.of_forall fun ρ => ?_)
  simp only [Pi.div_apply]
  rw [latticeMSE,← mul_div_assoc,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  unfold f bell
  rw [mul_left_comm,← Real.exp_add]
  congr 2; ring

lemma budget_limits :
    Tendsto budget atTop atTop ∧ Tendsto (fun u => sharpC u/exp (budget u)) atTop (𝓝 1) := by
  have ht : Tendsto (fun u : ℝ => 2*u) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hz : Tendsto (fun u => exp (-(2*u))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hh : Tendsto (fun u => 2*u-budget u) atTop (𝓝 0) := by
    have hx := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
    have hy := (hx.const_mul 2).div (hz.const_add 1) (by norm_num)
    simp only [Function.comp_def,pow_one,mul_zero,zero_div] at hy
    refine hy.congr' (Eventually.of_forall fun u => ?_)
    simp only [Pi.div_apply]
    rw [budget,tanh_contrast,Real.exp_neg]
    have := Real.exp_pos (2*u)
    field_simp
    ring
  refine ⟨?_,?_⟩
  · simpa using (ht.atTop_add hh.neg)
  · have hy := ((hz.const_sub 1).pow 2).mul (Real.continuous_exp.continuousAt.tendsto.comp hh)
    norm_num [Function.comp_def] at hy
    refine hy.congr' (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [sharpC,Real.sinh_eq,Real.exp_sub,Real.exp_neg,Real.exp_neg,two_mul,Real.exp_add]
    have := Real.exp_pos u
    field_simp
    ring

theorem discrete_gaussian_factor :
    Tendsto (fun u => latticeMSE (budget u)*sharpC u) atTop (𝓝 2) := by
  have h := (lattice_limit.comp budget_limits.1).mul budget_limits.2
  rw [mul_one] at h
  refine h.congr' (Eventually.of_forall fun u => ?_)
  simp only [Function.comp_apply]
  field_simp

end LargeBudget


section Rounding
open Filter Topology Set

def overlapKernel (t : ℝ) := exp t * (1+(exp t)^2)⁻¹
def atten (μ t : ℝ) := exp (-(2*t^2)/μ^2)
def overlap (μ : ℝ) := ∫ t : ℝ, overlapKernel t * atten μ t
def stepCount (μ t : ℝ) := (⌊1+2*t/μ^2⌋₊ : ℝ)
def roundTail (μ : ℝ) := ∫ t in Ioi (0:ℝ), stepCount μ t ^ 2 * exp (-t) * atten μ t

lemma atten_limit (t : ℝ) : Tendsto (fun μ => atten μ t) atTop (𝓝 1) := by
  have hh := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_div_atTop (-(2*t^2))
  simpa [atten,Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp hh)

lemma atten_le (μ t : ℝ) : atten μ t ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _))

lemma overlap_limit : Tendsto overlap atTop (𝓝 (π/2)) := by
  have he : (∫ t, overlapKernel t) = π/2 := by
    have h := integral_comp_exp (fun x : ℝ => (1+x^2)⁻¹)
    rw [integral_Ioi_inv_one_add_sq,Real.arctan_zero,sub_zero] at h
    exact h
  have hi : Integrable overlapKernel := by
    by_contra hn
    rw [integral_undef hn] at he
    linarith [pi_pos]
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence (F := fun μ t =>
    overlapKernel t * atten μ t) overlapKernel _ _ hi
  · filter_upwards with t
    simpa using (atten_limit t).const_mul (overlapKernel t)
  · filter_upwards with μ
    unfold overlapKernel atten
    fun_prop
  · filter_upwards with μ
    filter_upwards with t
    have hp : 0 ≤ overlapKernel t := by unfold overlapKernel; positivity
    have hh : 0 ≤ atten μ t := (exp_pos _).le
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hp (atten_le μ t)

lemma roundTail_limit : Tendsto roundTail atTop (𝓝 1) := by
  have hi := integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ) < 0) 0
  have he : (∫ t in Ioi (0:ℝ), exp (-t)) = 1 := integral_exp_neg_Ioi_zero
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun μ t => stepCount μ t ^ 2 * exp (-t) * atten μ t)
    (fun t => exp ((-1/2)*t)) _ _ hi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hl := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_div_atTop (2*t)
    have h : ∀ᶠ μ : ℝ in atTop, stepCount μ t = 1 := by
      filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with μ hm
      have hp : 0 < t := ht
      unfold stepCount
      rw [show ⌊1+2*t/μ^2⌋₊ = 1 by
        apply Nat.floor_eq_iff (by positivity) |>.mpr
        push_cast
        exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩]
      norm_num
    have hh := (atten_limit t).const_mul (exp (-t))
    rw [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [h] with μ hm; simp [hm]
  · filter_upwards with μ
    have hm : Measurable (stepCount μ) :=
      Monotone.measurable (by
        intro a b hab
        exact Nat.cast_le.mpr (Nat.floor_mono (by gcongr)))
    exact (((hm.pow_const 2).mul (by fun_prop)).mul (by unfold atten; fun_prop)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (3:ℝ)] with μ hμ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := ht
    have hh : stepCount μ t ≤ exp (t/4) := by
      refine (Nat.floor_le (by positivity : 0 ≤ 1+2*t/μ^2)).trans
        (le_trans ?_ (Real.add_one_le_exp (t/4)))
      have h : 0 < μ := by linarith
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right (show 8 ≤ μ^2 by nlinarith) hp.le]
    have hn : 0 ≤ stepCount μ t := Nat.cast_nonneg _
    have ha : 0 ≤ atten μ t := (exp_pos _).le
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_right (by positivity) (atten_le μ t)).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hh 2) (exp_pos _).le).trans_eq ?_)
    rw [sq,← Real.exp_add,← Real.exp_add]; congr 1; ring


def edgeDensity (μ : ℝ) := gaussianPDFReal 0 1 (μ/2) * (2/μ)

lemma density_shift {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    gaussianPDFReal 0 1 (μ/2+2/μ*t) =
      gaussianPDFReal 0 1 (μ/2)*exp (-t)*atten μ t := by
  simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,atten]
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  field_simp
  ring

lemma affine_integral {μ : ℝ} (hμ : 0 < μ) (f : ℝ → ℝ) :
    (∫ y, f y) = (2/μ)*∫ t, f (μ/2+2/μ*t) := by
  have hh := Measure.integral_comp_mul_left (fun x => f (μ/2+x)) (2/μ)
  rw [integral_add_left_eq_self,abs_of_pos (by positivity),smul_eq_mul] at hh
  rw [hh,mul_inv_cancel_left₀ (by positivity)]

lemma overlap_identity {μ : ℝ} (hμ : 0 < μ) :
    4-gaussTri μ = 8*edgeDensity μ*overlap μ := by
  let P := gaussianReal μ 1
  let Q := gaussianReal 0 1
  let r := fun y => (P.rnDeriv Q y).toReal
  have ha : P ≪ Q := gaussianReal_absolutelyContinuous _ _ one_ne_zero
  have hr : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have h1 : (∫ y, r y ∂Q) = 1 := by simpa [r] using Measure.integral_toReal_rnDeriv ha
  have he : 4-gaussTri μ = ∫ y, 8*exp (μ*y-μ^2/2)/(1+exp (μ*y-μ^2/2)) ∂Q := by
    have hh : (∫ y, 2*(r y+1) ∂Q) = 4 := by
      rw [integral_const_mul,integral_add hr (integrable_const _),h1]
      norm_num
    rw [← hh]
    unfold gaussTri triangular
    erw [← integral_sub ((hr.add (integrable_const 1)).const_mul 2) (tri_int P Q)]
    apply integral_congr_ae
    have hrr : r =ᵐ[Q] (fun y => exp (μ*y-μ^2/2)) := by
      filter_upwards [gaussianReal_rnDeriv_gaussianReal μ 0 one_ne_zero] with y hy
      have hg : gaussianPDFReal μ 1 y = exp (μ*y-μ^2/2)*gaussianPDFReal 0 1 y := by
        simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
        rw [mul_left_comm,← Real.exp_add]
        congr 2; ring
      simp only [r,P,Q,hy,gaussianPDF_def,ENNReal.toReal_div,ENNReal.toReal_ofReal
        (gaussianPDFReal_nonneg _ _ _)]
      rw [hg]
      rw [mul_div_cancel_right₀ _ (gaussianPDFReal_pos 0 1 y one_ne_zero).ne']
    filter_upwards [hrr] with y hy
    change 2*(r y+1)-2*(r y-1)^2/(r y+1) = _
    rw [hy,add_comm (exp _) 1]
    field_simp
    ring
  rw [he]
  unfold Q
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,affine_integral hμ,
    edgeDensity,overlap]
  simp only [smul_eq_mul]
  rw [show ∀ x y z : ℝ, 8*(x*y)*z = y*(8*x*z) from fun x y z => by ring]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [density_shift hμ,show μ*(μ/2+2/μ*t)-μ^2/2 = t+t by field_simp; ring,
    Real.exp_add,Real.exp_neg,overlapKernel,← sq]
  field_simp


/-- Positive part of rounding a Gaussian sample after division by μ.
At ±1/2 we break ties toward zero. -/
def roundPlus (μ y : ℝ) :=
  if μ/2 < y then (⌊y/μ+1/2⌋₊ : ℝ) else 0

def roundNoise (μ y : ℝ) := roundPlus μ y - roundPlus μ (-y)

def roundedMSE (μ : ℝ) := ∫ y, roundNoise μ y ^ 2 ∂gaussianReal 0 1

lemma roundPlus_identity {μ : ℝ} (hμ : 0 < μ) :
    (∫ y, roundPlus μ y ^ 2 ∂gaussianReal 0 1) = edgeDensity μ*roundTail μ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,affine_integral hμ,
    edgeDensity,roundTail,← integral_indicator measurableSet_Ioi]
  rw [mul_comm _ (2/μ),mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [density_shift hμ,smul_eq_mul,roundPlus]
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht),ite_eq_left (by
      linarith [show 0 < 2/μ*t by positivity])]
    rw [show (μ/2+2/μ*t)/μ+1/2 = 1+2*t/μ^2 by field_simp; ring,stepCount]
    ring
  · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht),ite_eq_right (by
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2/μ) (le_of_not_gt ht)])]
    ring

lemma rounded_identity {μ : ℝ} (hμ : 0 < μ) (ht : 0 < roundTail μ) :
    roundedMSE μ = 2*edgeDensity μ*roundTail μ := by
  let Q := gaussianReal 0 1
  let f := fun y => roundPlus μ y ^ 2
  have hp : 0 < edgeDensity μ := mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (by positivity)
  have he : (∫ y, f y ∂Q) = edgeDensity μ*roundTail μ := roundPlus_identity hμ
  have hh : (∫ y, f (-y) ∂Q) = edgeDensity μ*roundTail μ := by
    rw [← he]
    unfold Q
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← integral_neg_eq_self (fun y => gaussianPDFReal 0 1 y • f y) volume]
    simp [gaussianPDFReal_def]
  have hi : Integrable f Q := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (mul_pos hp ht).ne he
  have hj : Integrable (fun y => f (-y)) Q := by
    by_contra hn
    rw [integral_undef hn] at hh
    exact (mul_pos hp ht).ne hh
  have eq (y : ℝ) : roundNoise μ y ^ 2 = f y + f (-y) := by
    unfold roundNoise f roundPlus
    split_ifs <;> linarith
  unfold roundedMSE
  simp_rw [eq]
  rw [integral_add hi hj, he,hh]
  ring

lemma edgeDensity_limit : Tendsto edgeDensity atTop (𝓝 0) := by
  let c := (√(2*π))⁻¹
  have hh := (tendsto_id (α := ℝ)).const_div_atTop (2:ℝ)
  have hg := hh.const_mul c
  rw [mul_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hg ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with μ hμ
    exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with μ hμ
    unfold edgeDensity
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,c]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith))

theorem rounded_gaussian_factor :
    Tendsto (fun μ => roundedMSE μ * exactGDP μ) atTop (𝓝 (8/π)) := by
  have h := ((edgeDensity_limit.const_mul 8).mul overlap_limit)
  have h1 : Tendsto gaussTri atTop (𝓝 4) := by
    have hh := h.const_sub 4
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with μ hμ
    linarith [overlap_identity hμ]
  have ht := (roundTail_limit.mul h1).div overlap_limit (by positivity)
  rw [show 1*4/(π/2) = 8/π by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),roundTail_limit.eventually
    (lt_mem_nhds zero_lt_one)] with μ hμ hh
  simp only [Pi.div_apply]
  have hp : 0 < edgeDensity μ := mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (by positivity)
  rw [rounded_identity hμ hh,exactGDP,overlap_identity hμ]
  field_simp
  ring

end Rounding


section IntegerChannels
open Set Filter Topology

def roundedEncoder (T : ℕ) (μ : ℝ) (x : Integers T) :=
  (Measure.pi (fun i => gaussianReal (μ*x i) 1)).map
    (fun z (i : Fin T) => round (z i / μ))

lemma measurable_round_div {μ : ℝ} (hμ : 0 < μ) :
    Measurable (fun y : ℝ => round (y/μ)) := by
  apply Monotone.measurable
  intro x y h
  simp only [round_eq]
  exact Int.floor_mono (by gcongr)

theorem rounded_private (T : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ProbFDP (roundedEncoder T μ) intAdj (gaussianTradeoff μ) := by
  have hm : Measurable (fun z : Stream T => fun i => round (z i / μ)) :=
    Measurable.of_eval fun i => (measurable_round_div hμ).comp (measurable_pi_apply i)
  refine ⟨fun _ => (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (by infer_instance),
    (isContinuousTradeoff_gaussianTradeoff μ).1,fun x y ⟨j,hj,ho⟩ t ht => ?_⟩
  refine le_trans (gaussian_pair (x := fun i => μ*x i) (y := fun i => μ*y i) one_ne_zero hμ.le
    ?_ t ht) (tradeoffFn_le_map _ _ hm ht.1)
  rw [renyiDiv_pi_gaussianReal (by norm_num) _ _ one_ne_zero,NNReal.coe_one,
    ENNReal.ofReal_le_ofReal_iff (by positivity),Finset.sum_eq_single j]
  · have hh : |(x j:ℝ)-y j| ≤ 1 := by exact_mod_cast hj
    have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,one_pow] at hu
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg μ)]
  · intro i _ hi; simp [ho i hi]
  · simp

lemma round_ae {μ : ℝ} (hμ : 0 < μ) :
    (fun y => (round (y/μ):ℝ)) =ᵐ[gaussianReal 0 1] roundNoise μ := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have he : ∀ᵐ y ∂gaussianReal 0 1, ∀ k : ℤ, y/μ ≠ (k:ℝ)+1/2 := by
    refine ae_all_iff.mpr fun k => ?_
    have h : ∀ᵐ y ∂gaussianReal 0 1, y ≠ ((k:ℝ)+1/2)*μ := by
      rw [ae_iff]; simp
    exact h.mono fun y hy hh => hy ((div_eq_iff hμ.ne').mp hh)
  filter_upwards [he] with y hy
  unfold roundNoise roundPlus
  split_ifs with h1 h2 h2
  · linarith
  · have hp : 0 < y := by linarith
    rw [round_eq,← Int.natCast_floor_eq_floor (by positivity)]
    simp
  · have hp : 0 < -y := by linarith
    let k := round (-y/μ)
    have hk : round (y/μ) = -k := by
      have hh := round_eq_iff.mp (show round (-y/μ) = k from rfl)
      rw [round_eq_iff,Int.cast_neg]
      have h := hy (-k)
      rw [Int.cast_neg] at h
      rw [neg_div] at hh
      exact ⟨by linarith [hh.2],by rcases h.lt_or_gt with h|h <;> linarith [hh.1]⟩
    rw [hk,Int.cast_neg]
    unfold k
    rw [round_eq,← Int.natCast_floor_eq_floor (by positivity)]
    simp
  · have ht := hy 0
    rw [Int.cast_zero] at ht
    have hh : y/μ < 1/2 := lt_of_le_of_ne ((div_le_iff₀ hμ).mpr (by linarith)) (by simpa using ht)
    rw [round_eq_zero_iff.mpr ⟨(le_div_iff₀ hμ).mpr (by linarith),hh⟩]
    simp

lemma round_moments {μ : ℝ} (hμ : 0 < μ) :
    let f := fun y : ℝ => (round (y/μ):ℝ)
    MemLp f 2 (gaussianReal 0 1) ∧ (∫ y, f y ∂gaussianReal 0 1) = 0 ∧
      (∫ y, f y^2 ∂gaussianReal 0 1) = roundedMSE μ := by
  intro f
  have he := round_ae hμ
  refine ⟨?_,?_,integral_congr_ae (he.mono fun _ hy => congrArg (· ^ 2) hy)⟩
  · have hm : Measurable f := Measurable.of_discrete.comp (measurable_round_div hμ)
    refine (((memLp_id_gaussianReal 2).const_mul μ⁻¹).const_mul 2).of_le
      hm.aestronglyMeasurable ?_
    filter_upwards with y
    have h := round_le (y/μ) 0
    simp only [Int.cast_zero,sub_zero] at h
    change ‖(round (y/μ):ℝ)‖ ≤ ‖(2:ℝ)*(μ⁻¹*y)‖
    rw [← div_eq_inv_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,le_abs_self (y/μ),neg_le_abs (y/μ)]
  · rw [show (∫ y, f y ∂gaussianReal 0 1) = ∫ y, roundNoise μ y ∂gaussianReal 0 1 from
      integral_congr_ae he,integral_gaussianReal_eq_integral_smul one_ne_zero]
    have h := integral_neg_eq_self (fun y => gaussianPDFReal 0 1 y • roundNoise μ y) volume
    have hn (y : ℝ) : gaussianPDFReal 0 1 (-y) • roundNoise μ (-y) =
        -(gaussianPDFReal 0 1 y • roundNoise μ y) := by
      simp [roundNoise,gaussianPDFReal_def,smul_eq_mul]; ring
    simp_rw [hn] at h
    rw [integral_neg] at h
    linarith

end IntegerChannels


lemma lattice_moments {ρ : ℝ} (hρ : 0 < ρ) :
    let N := (lattice ρ hρ 0).toMeasure
    MemLp (fun j : ℤ => (j:ℝ)) 2 N ∧ (∫ j, (j:ℝ) ∂N) = 0 ∧
      (∫ j, (j:ℝ)^2 ∂N) = latticeMSE ρ := by
  intro N
  have ht := theta_pos hρ 0
  have hs : Summable (fun j : ℤ => (j:ℝ)^2*bell ρ 0 j) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (exp_pos _).le) ?_
      ((bell_summable (half_pos hρ) 0).mul_left (2/ρ))
    intro j
    have hh : (j:ℝ)^2 ≤ (2/ρ)*exp (ρ/2*(j:ℝ)^2) := by
      field_simp
      linarith [Real.add_one_le_exp ((j:ℝ)^2*ρ/2)]
    refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
    unfold bell
    rw [mul_assoc,← Real.exp_add]
    congr 2; ring
  have hi : Integrable (fun j : ℤ => (j:ℝ)^2) N := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable,?_⟩
    rw [HasFiniteIntegral,lintegral_countable']
    have hh := ENNReal.ofReal_tsum_of_nonneg
      (fun j : ℤ => show 0 ≤ (j:ℝ)^2*bell ρ 0 j / theta ρ 0 from
        div_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le) ht.le) (hs.div_const (theta ρ 0))
    refine lt_of_eq_of_lt (Eq.trans ?_ hh.symm) ENNReal.ofReal_lt_top
    apply tsum_congr
    intro j
    unfold N
    rw [PMF.toMeasure_apply_singleton _ j (measurableSet_singleton _),
      Real.eNorm_of_nonneg (sq_nonneg _),mul_div_assoc,ENNReal.ofReal_mul (sq_nonneg _)]
    simp [lattice]
    rfl
  have hm := (memLp_two_iff_integrable_sq
    (by exact Measurable.of_discrete.aestronglyMeasurable :
      AEStronglyMeasurable (fun j : ℤ => (j:ℝ)) N)).mpr hi
  have he (j : ℤ) : (lattice ρ hρ 0 j).toReal = bell ρ 0 j/theta ρ 0 := by
    change (ENNReal.ofReal (bell ρ ((0:ℤ):ℝ) j/theta ρ 0)).toReal = _
    rw [Int.cast_zero]
    exact ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le ht.le)
  refine ⟨hm,?_,?_⟩
  · rw [PMF.integral_eq_tsum _ _ (hm.integrable (by norm_num))]
    simp_rw [he,smul_eq_mul]
    have h := (Equiv.neg ℤ).tsum_eq (fun j : ℤ => bell ρ 0 j/theta ρ 0 * (j:ℝ))
    have hn (j : ℤ) : bell ρ 0 ((Equiv.neg ℤ) j)/theta ρ 0 * (↑((Equiv.neg ℤ) j):ℝ) =
        -(bell ρ 0 j/theta ρ 0 * (j:ℝ)) := by simp [bell]
    simp_rw [hn] at h
    rw [tsum_neg] at h
    linarith
  · rw [PMF.integral_eq_tsum _ _ hi,latticeMSE,← tsum_div_const]
    apply tsum_congr
    intro j
    rw [he,smul_eq_mul]
    ring


def intImage (H : Matrix (Fin T) (Fin T) ℝ) (x : Integers T) : Stream T :=
  H *ᵥ fun i => (x i : ℝ)

def imageRelease (H : Matrix (Fin T) (Fin T) ℝ)
    (M : Integers T → Measure (Integers T)) (x : Integers T) :=
  (M x).map (intImage H)

/-- Each coordinate has the specified mean and second moment about its target. -/
def ImageMoments (H : Matrix (Fin T) (Fin T) ℝ)
    (M : Integers T → Measure (Integers T)) (v : ℝ) :=
  ∀ x i, (∫ y, y i ∂imageRelease H M x) = intImage H x i ∧
    Integrable (fun y => (y i - intImage H x i)^2) (imageRelease H M x) ∧
    (∫ y, (y i - intImage H x i)^2 ∂imageRelease H M x) = T*v

theorem sign_image_moments {Ω : Type} [MeasurableSpace Ω] (N : Measure Ω)
    [IsProbabilityMeasure N] (f : Ω → ℤ) (hf : Measurable f)
    (hi : MemLp (fun z => (f z:ℝ)) 2 N) (he : (∫ z, (f z:ℝ) ∂N) = 0)
    {v : ℝ} (hv : (∫ z, (f z:ℝ)^2 ∂N) = v)
    {H : Matrix (Fin T) (Fin T) ℝ} (hH : ∀ i j, H i j ^ 2 = 1)
    {M : Integers T → Measure (Integers T)}
    (hm : ∀ x, M x = (Measure.pi (fun _ : Fin T => N)).map (fun z i => x i + f (z i))) :
    ImageMoments H M v := by
  intro x i
  let P := Measure.pi (fun _ : Fin T => N)
  let Z := fun z : Fin T → Ω => ∑ j, H i j * (f (z j):ℝ)
  let b := intImage H x i
  have hp (j : Fin T) : MeasurePreserving (Function.eval j) P N :=
    measurePreserving_eval (fun _ : Fin T => N) j
  have hj (j : Fin T) : MemLp (fun z : Fin T → Ω => H i j*(f (z j):ℝ)) 2 P :=
    (hi.comp_measurePreserving (hp j)).const_mul _
  have hz : MemLp Z 2 P := memLp_finsetSum Finset.univ fun j _ => hj j
  have he' : (∫ z, Z z ∂P) = 0 := by
    unfold Z
    rw [integral_finsetSum _ (fun j _ => (hj j).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro j _
    rw [integral_const_mul]
    have h : (∫ z, (f (z j):ℝ) ∂P) = ∫ y, (f y:ℝ) ∂N := by
      rw [← (hp j).map_eq]
      exact (integral_map (hp j).measurable.aemeasurable
        (Measurable.of_discrete.comp hf : Measurable (fun z => (f z:ℝ))).aestronglyMeasurable).symm
    rw [h,he,mul_zero]
  have hv' : (∫ z, Z z ^ 2 ∂P) = T*v := by
    have h := variance_sum_pi (μ := fun _ : Fin T => N)
      (X := fun j y => H i j * (f y:ℝ)) (fun _ => hi.const_mul _)
    have hvar := variance_eq_sub hz
    rw [he'] at hvar
    have hZ : Z = ∑ j, fun z : Fin T → Ω => H i j * (f (z j):ℝ) := by
      ext z; simp [Z]
    rw [← hZ] at h
    change Var[Z; P] = _ at h
    rw [h] at hvar
    simp_rw [variance_const_mul,hH,one_mul,variance_eq_sub hi,he,Pi.pow_apply,hv] at hvar
    simpa using hvar.symm
  have hg : Measurable (fun z : Fin T → Ω => fun i => x i + f (z i)) :=
    Measurable.of_eval fun j => measurable_const.add (hf.comp (measurable_pi_apply j))
  have hk : Measurable (intImage H) := Measurable.of_discrete
  have eq (z : Fin T → Ω) : intImage H (fun j => x j + f (z j)) i = b+Z z := by
    simp [b,Z,intImage,Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib]
  have hs : Measurable (fun y : Stream T => (y i-intImage H x i)^2) := by fun_prop
  rw [imageRelease,hm,Measure.map_map hk hg,
    integral_map (hk.comp hg).aemeasurable (measurable_pi_apply i).aestronglyMeasurable,
    integrable_map_measure hs.aestronglyMeasurable (hk.comp hg).aemeasurable,
    integral_map (hk.comp hg).aemeasurable hs.aestronglyMeasurable]
  simp only [Function.comp_apply,eq,show intImage H x i = b by rfl,add_sub_cancel_left]
  refine ⟨?_,?_,hv'⟩
  · rw [integral_add (integrable_const _) (hz.integrable (by norm_num)),he']
    simp
  simp only [Function.comp_def,eq,add_sub_cancel_left]
  exact hz.integrable_sq


theorem discrete_sign_release {H : Matrix (Fin T) (Fin T) ℝ} (hH : ∀ i j, H i j ^ 2 = 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ProbZCDP (imageRelease H (discreteEncoder T hρ)) intAdj ρ ∧
    ImageMoments H (discreteEncoder T hρ) (latticeMSE ρ) := by
  have hm : Measurable (intImage H) := Measurable.of_discrete
  obtain ⟨hi,he,hv⟩ := lattice_moments hρ
  refine ⟨⟨fun _ => (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (by infer_instance),
    hρ.le,zcdp_postprocess_map (discrete_private T hρ).2.2 hm⟩,
    sign_image_moments _ id measurable_id hi he hv hH ?_⟩
  intro x
  rw [Measure.pi_map_pi (f := fun i z => x i + id z)
    (fun _ => Measurable.of_discrete.aemeasurable)]
  simp [discreteEncoder,lattice_translate]

theorem rounded_sign_release {H : Matrix (Fin T) (Fin T) ℝ} (hH : ∀ i j, H i j ^ 2 = 1)
    {μ : ℝ} (hμ : 0 < μ) :
    ProbFDP (imageRelease H (roundedEncoder T μ)) intAdj (gaussianTradeoff μ) ∧
    ImageMoments H (roundedEncoder T μ) (roundedMSE μ) := by
  have hm : Measurable (intImage H) := Measurable.of_discrete
  have h := rounded_private T hμ
  have hp := h.1
  obtain ⟨hi,he,hv⟩ := round_moments hμ
  refine ⟨⟨fun _ => (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (hp _),
    h.2.1,fun x y hxy t ht =>
      (h.2.2 x y hxy t ht).trans (tradeoffFn_le_map _ _ hm ht.1)⟩,
    sign_image_moments _ _ (measurable_round_div hμ) hi he hv hH ?_⟩
  intro x
  let g := fun z : Stream T => fun i => z i + μ*x i
  have hg : Measurable g := by unfold g; fun_prop
  have hf : Measurable (fun z : Stream T => fun i => round (z i / μ)) :=
    Measurable.of_eval fun i => (measurable_round_div hμ).comp (measurable_pi_apply i)
  have heq : (Measure.pi (fun _ : Fin T => gaussianReal 0 1)).map g =
      Measure.pi (fun i => gaussianReal (μ*x i) 1) := by
    unfold g
    rw [Measure.pi_map_pi (f := fun i z => z + μ*x i) (fun _ => by fun_prop)]
    simp [gaussianReal_map_add_const]
  rw [roundedEncoder,← heq,Measure.map_map hf hg]
  congr 1
  funext z i
  simp only [Function.comp_apply,g,add_div,mul_div_cancel_left₀ _ hμ.ne',round_add_intCast]
  rw [add_comm]


/-- A fixed horizon where the fourth-order estimate gives a strict minimax improvement.
The second-order budget product is already larger than 4096. -/
theorem strict_fourth_order (d : Model) (hd : d.gdp = true) :
    let T := ⌈exp (exp 12288)⌉₊
    let μ := exp (-4096)
    4096 < μ^2*log T ∧ μ^4*log T < 1/100 ∧
    bitRisk {d with unbiased := false} μ T < bitRisk {d with unbiased := true} μ T := by
  intro T μ
  have hp : 0 < μ := exp_pos _
  have hx : 4097 ≤ exp 4096 := by linarith [Real.add_one_le_exp 4096]
  have hμ : μ = (exp 4096)⁻¹ := Real.exp_neg _
  have hu : μ ≤ 1/10 := by rw [hμ]; field_simp; linarith
  have hL : exp (exp 12288) ≤ T := Nat.le_ceil _
  have ht := (exp_pos _).trans_le hL
  have hl := Real.log_le_log (exp_pos _) hL
  rw [Real.log_exp] at hl
  have hh : log T ≤ exp 12288+1 := by
    rw [Real.log_le_iff_le_exp ht,Real.exp_add]
    have h := Nat.ceil_lt_add_one (exp_pos (exp 12288)).le
    change (T:ℝ) < _ at h
    nlinarith [Real.add_one_le_exp 1, Real.add_one_le_exp (exp 12288),exp_pos 12288]
  have hm (n : ℕ) : μ^n*exp 12288 = exp (n*(-4096:ℝ)+12288) := by
    unfold μ; rw [← Real.exp_natCast_mul,← Real.exp_add]
  have h1 : 4096 < μ^2*log T := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hl (sq_nonneg μ))
    rw [hm]; norm_num; linarith
  have h2 : μ^4*log T < 1/100 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (pow_nonneg hp.le 4)) ?_
    rw [mul_add,mul_one,hm,show (↑(4:ℕ):ℝ)*(-4096)+12288 = -4096 by norm_num]
    change μ + μ^4 < _
    have h3 : μ ≤ 1/1000 := by rw [hμ]; field_simp; linarith
    linarith [pow_le_pow_left₀ hp.le hu 4]
  have hz : 32 ≤ log (μ*T) := by
    rw [Real.log_mul hp.ne' ht.ne',show log μ = -4096 from Real.log_exp _]
    linarith [Real.add_one_le_exp 12288]
  refine ⟨h1,h2,?_⟩
  have hh' := (abs_le.mp (gdp_separation_interval d hd hp hu hz)).1
  have ha : 1024 ≤ log (1/μ)/π := by
    rw [one_div,Real.log_inv,show log μ = -4096 from Real.log_exp _,le_div_iff₀ pi_pos]
    linarith [pi_lt_four]
  have hb : 0 ≤ log (log (μ*T))/(2*π) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hc : 3000*μ^4*log T ≤ 30 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2.le (by norm_num : (0:ℝ) ≤ 3000)).trans (by norm_num)
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hh',ha,hb,hc]

/-- At T = 65536, the binary leading MeanSE is below both calibrated factor
costs even with the finite spectral loss, at log(1/δ) = 20 log T in the
leading calibration formula. -/
theorem concrete_binary_factor {m : ℕ}
    (L : Matrix (Fin 65536) (Fin m) ℝ) (R : Matrix (Fin m) (Fin 65536) ℝ)
    (hLR : L * R = prefixSum 65536) {v : ℝ≥0}
    (h : ProbZCDP (dpMFReleaseMech L R v) SingleEntryAdj ((1/2)^2/(4*20*log 65536))) :
    binaryCost*log 65536^3/(1/2)^2 < calibratedFrobRMSE L v ^ 2 ∧
    binaryCost*log 65536^3/(1/2)^2 < calibratedInfRMSE L v ^ 2 := by
  have ht : 10 ≤ log 65536 := by
    rw [show (65536:ℝ) = 2^16 by norm_num,Real.log_pow]
    push_cast
    linarith [log_two_gt_d9]
  have hp : 0 < log 65536 := by linarith
  apply finite_factor_comparison (by decide) L R hLR (by positivity) h (by norm_num)
    (by norm_num; linarith)
  rw [Nat.cast_ofNat]
  have hs := pow_le_pow_left₀ (show 0 ≤ (9/10)*log 65536 by positivity)
    (by linarith : (9/10)*log 65536 ≤ log 65536-1) 2
  have hh := mul_lt_mul_of_pos_right crossover_decimals.2.2.2 (pow_pos hp 2)
  field_simp
  linarith only [hs,hh,sq_nonneg (log 65536)]

end DPTheory.ExactContinualCountingConstants
end

#print axioms DPTheory.ExactContinualCountingConstants.MaxAtMost.avg
#print axioms DPTheory.ExactContinualCountingConstants.silent_spec
#print axioms DPTheory.ExactContinualCountingConstants.secondOrder_counterexample
#print axioms DPTheory.ExactContinualCountingConstants.skew_apply
#print axioms DPTheory.ExactContinualCountingConstants.skew_energy
#print axioms DPTheory.ExactContinualCountingConstants.skew_op
#print axioms DPTheory.ExactContinualCountingConstants.skew_pairing_lower
#print axioms DPTheory.ExactContinualCountingConstants.sharp_lower
#print axioms DPTheory.ExactContinualCountingConstants.coefficient_bound
#print axioms DPTheory.ExactContinualCountingConstants.mass_pos
#print axioms DPTheory.ExactContinualCountingConstants.mass_upper
#print axioms DPTheory.ExactContinualCountingConstants.root_norms
#print axioms DPTheory.ExactContinualCountingConstants.sharp_sandwich
#print axioms DPTheory.ExactContinualCountingConstants.private_factor_lower
#print axioms DPTheory.ExactContinualCountingConstants.root_private
#print axioms DPTheory.ExactContinualCountingConstants.root_shift
#print axioms DPTheory.ExactContinualCountingConstants.root_causal
#print axioms DPTheory.ExactContinualCountingConstants.row_moments
#print axioms DPTheory.ExactContinualCountingConstants.root_error
#print axioms DPTheory.ExactContinualCountingConstants.aggregate_adj
#print axioms DPTheory.ExactContinualCountingConstants.block_private
#print axioms DPTheory.ExactContinualCountingConstants.block_causal
#print axioms DPTheory.ExactContinualCountingConstants.block_error
#print axioms DPTheory.ExactContinualCountingConstants.score_bound
#print axioms DPTheory.ExactContinualCountingConstants.slice_bound
#print axioms DPTheory.ExactContinualCountingConstants.box_lower
#print axioms DPTheory.ExactContinualCountingConstants.integer_lower_orderTwo
#print axioms DPTheory.ExactContinualCountingConstants.integer_lower
#print axioms DPTheory.ExactContinualCountingConstants.binary_lower_orderTwo
#print axioms DPTheory.ExactContinualCountingConstants.binary_lower
#print axioms DPTheory.ExactContinualCountingConstants.unbiased_lower_orderTwo
#print axioms DPTheory.ExactContinualCountingConstants.unbiased_lower
#print axioms DPTheory.ExactContinualCountingConstants.blocked_upper
#print axioms DPTheory.ExactContinualCountingConstants.second_order_upper
#print axioms DPTheory.ExactContinualCountingConstants.second_order_lower_orderTwo
#print axioms DPTheory.ExactContinualCountingConstants.second_order_lower
#print axioms DPTheory.ExactContinualCountingConstants.reject_zero
#print axioms DPTheory.ExactContinualCountingConstants.reject_exact
#print axioms DPTheory.ExactContinualCountingConstants.reject_peek
#print axioms DPTheory.ExactContinualCountingConstants.independent_lower
#print axioms DPTheory.ExactContinualCountingConstants.concrete_upper
#print axioms DPTheory.ExactContinualCountingConstants.strict_separation
#print axioms DPTheory.ExactContinualCountingConstants.gap_iff
#print axioms DPTheory.ExactContinualCountingConstants.integrated_gap
#print axioms DPTheory.ExactContinualCountingConstants.tradeoff_second_moment
#print axioms DPTheory.ExactContinualCountingConstants.gdp_order_two
#print axioms DPTheory.ExactContinualCountingConstants.integer_lower_gdp
#print axioms DPTheory.ExactContinualCountingConstants.binary_lower_gdp
#print axioms DPTheory.ExactContinualCountingConstants.unbiased_lower_gdp
#print axioms DPTheory.ExactContinualCountingConstants.second_order_lower_gdp
#print axioms DPTheory.ExactContinualCountingConstants.gaussian_pair
#print axioms DPTheory.ExactContinualCountingConstants.root_gdp
#print axioms DPTheory.ExactContinualCountingConstants.block_gdp
#print axioms DPTheory.ExactContinualCountingConstants.gdp_approx
#print axioms DPTheory.ExactContinualCountingConstants.theta_le
#print axioms DPTheory.ExactContinualCountingConstants.lattice_renyi
#print axioms DPTheory.ExactContinualCountingConstants.discrete_private
#print axioms DPTheory.ExactContinualCountingConstants.discrete_count_spec
#print axioms DPTheory.ExactContinualCountingConstants.leading_crossover
#print axioms DPTheory.ExactContinualCountingConstants.integer_upper
#print axioms DPTheory.ExactContinualCountingConstants.binary_upper_all
#print axioms DPTheory.ExactContinualCountingConstants.binary_lower_all_orderTwo
#print axioms DPTheory.ExactContinualCountingConstants.binary_lower_all
#print axioms DPTheory.ExactContinualCountingConstants.gaussian_gap
#print axioms DPTheory.ExactContinualCountingConstants.exact_calibration
#print axioms DPTheory.ExactContinualCountingConstants.Attains.approx
#print axioms DPTheory.ExactContinualCountingConstants.int_interval
#print axioms DPTheory.ExactContinualCountingConstants.biased_interval
#print axioms DPTheory.ExactContinualCountingConstants.unbiased_interval
#print axioms DPTheory.ExactContinualCountingConstants.separation_interval
#print axioms DPTheory.ExactContinualCountingConstants.integer_leading
#print axioms DPTheory.ExactContinualCountingConstants.binary_leading

#print axioms DPTheory.ExactContinualCountingConstants.concrete_binary_floor
#print axioms DPTheory.ExactContinualCountingConstants.concrete_both_privacy
#print axioms DPTheory.ExactContinualCountingConstants.triangular_transfer
#print axioms DPTheory.ExactContinualCountingConstants.gaussian_triangular_bound
#print axioms DPTheory.ExactContinualCountingConstants.symmetric_score
#print axioms DPTheory.ExactContinualCountingConstants.symmetric_box
#print axioms DPTheory.ExactContinualCountingConstants.uniform_symmetric_lower
#print axioms DPTheory.ExactContinualCountingConstants.symmetric_unbiased
#print axioms DPTheory.ExactContinualCountingConstants.gdp_separation_interval
#print axioms DPTheory.ExactContinualCountingConstants.explicit_crossovers
#print axioms DPTheory.ExactContinualCountingConstants.crossover_decimals
#print axioms DPTheory.ExactContinualCountingConstants.concrete_binary_crossover
#print axioms DPTheory.ExactContinualCountingConstants.concrete_fourth_order
#print axioms DPTheory.ExactContinualCountingConstants.finite_factor_comparison
#print axioms DPTheory.ExactContinualCountingConstants.moment_bound
#print axioms DPTheory.ExactContinualCountingConstants.klDiv_le_of_forall_renyiDiv_le
#print axioms DPTheory.ExactContinualCountingConstants.zcdp_pair_bound
#print axioms DPTheory.ExactContinualCountingConstants.repaired_second_order_gdp
#print axioms DPTheory.ExactContinualCountingConstants.repaired_second_order_zcdp
#print axioms DPTheory.ExactContinualCountingConstants.integer_symmetric_lower
#print axioms DPTheory.ExactContinualCountingConstants.integer_exact_gdp
#print axioms DPTheory.ExactContinualCountingConstants.integer_exact_zcdp
#print axioms DPTheory.ExactContinualCountingConstants.discrete_gaussian_factor
#print axioms DPTheory.ExactContinualCountingConstants.rounded_gaussian_factor
#print axioms DPTheory.ExactContinualCountingConstants.rounded_private
#print axioms DPTheory.ExactContinualCountingConstants.sign_image_moments
#print axioms DPTheory.ExactContinualCountingConstants.discrete_sign_release
#print axioms DPTheory.ExactContinualCountingConstants.rounded_sign_release
#print axioms DPTheory.ExactContinualCountingConstants.strict_fourth_order
#print axioms DPTheory.ExactContinualCountingConstants.concrete_binary_factor
#print axioms DPTheory.ExactContinualCountingConstants.exactGDP_spec
#print axioms DPTheory.ExactContinualCountingConstants.gaussTri_range
#print axioms DPTheory.ExactContinualCountingConstants.overlap_identity
#print axioms DPTheory.ExactContinualCountingConstants.lattice_moments
#print axioms DPTheory.ExactContinualCountingConstants.round_moments

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe || ci.isPartial then
      throwError "Unsafe or partial declaration {c}"
    match ci with
    | .axiomInfo _ => throwError "Local axiom {c}"
    | .opaqueInfo _ => throwError "Opaque declaration {c}"
    | _ => pure ()
    if Lean.isExtern env c || (Lean.Compiler.getImplementedBy? env c).isSome then
      throwError "Foreign implementation on {c}"
    for ax in ← liftCoreM (Lean.collectAxioms c) do
      if !allowed.contains ax then
        throwError "Disallowed axiom {ax} in {c}"
    checked := checked + 1
  if checked == 0 then throwError "No declarations checked"
  logInfo m!"ExactContinualCountingConstants automated axiom gate PASSED: {checked} declarations axiom-checked; 0 custom axioms, 0 opaque, 0 partial, 0 unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
