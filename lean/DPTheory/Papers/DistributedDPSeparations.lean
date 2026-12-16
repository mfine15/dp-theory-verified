/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import DPTheory.Papers.Paper08_TurnstileCountDistinct
public import DPTheory.Papers.Paper13_ShuffleDP
public import DPTheory.Papers.Paper14_LDPHierarchy
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Data.Fintype.CardEmbedding
meta import Lean.Util.CollectAxioms

/-!
# Sharp Separations in Distributed Differential Privacy — partial formalization

This module proves the scalar shuffle rates and the two-sided shuffle
separation in logarithmic-to-linear dimensions for fixed small positive
budgets and polynomial δ. It also proves a discrete staircase hierarchy,
blackboard bounds, and Gaussian regression and weighted Huber results.
It uses checked results from DPTheory Papers
08 (Gaussian calibration), 13 (domination, Assouad, analyzer reduction and
Hoeffding) and 14 (Walsh identities and progressive hybrids).

## Part I — worst-case squared Euclidean loss for the sum

* `single_lower` restricts ball protocols to the normalized Boolean cube.
  `Packing.boundary` uses volumetric packing, domination and posterior variance
  tensorization. `single_full_range` combines them for n ≥ 160, log n ≤ d ≤ n,
  ε ≤ 1 and δ ≤ n⁻². Public coins and message alphabets are finite with no
  cardinality bound. Users may differ. The analyzer is any probability measure
  on real vectors at each view, including biased estimators and infinite risks.
  Its output is in mean units, with the risk multiplied by n².
* `finite_cap`, `view_is_shuffle`, `multi_error` and `multi_upper` give an
  alternative heterogeneous finite-cap protocol for d ≤ n. Messages are
  coordinate labels. Their full histogram is the sum of nonnegative local
  counts. Only user zero uses private randomness. Rounding and a finite cutoff
  implement Gaussian perturbation with MSE ≤ d(8 + 256 log(2/δ)/ε²).
* `shuffle_gap` proves the lower direction of the RMSE ratio by comparing
  squared risks directly for δ = n^(-p), p ≥ 2. `gap_unbounded` proves divergence.
  `shuffle_witness` and `boundary_witness` check strict numerical comparisons.

* `Blocks.direct_sum` and `central_blocks` use disjoint coordinate blocks
  and disjoint groups of records. `multi_lower` gives d min(d, log n)/32768
  for 1 ≤ d ≤ n, n ≥ 160, ε ≤ 1 and δ ≤ n⁻². It allows arbitrary measurable
  observations and decoders. `capped_lower` handles randomized analyzers in
  the finite-alphabet shuffle model for every cap. `multi_two_sided` uses
  `multi_upper` to give matching rates for fixed positive ε ≤ 1 and δ = n^(-p)
  with fixed p ≥ 2 and log n ≤ d ≤ n. `multi_witness` checks both directions
  for a noisy histogram and a strict gap against single-message protocols.
* `central_packing` gives the min(n,d/ε)² lower rate under pure privacy
  or d ≤ log n. `zero_budget_lower`, `single_zero_budget` and
  `single_saturation_upper` establish the n² endpoint at ε = 0.

* `SignTuple.protocol` is a common-kernel single-message protocol using
  ⌈log n / 15360⌉ sign vectors in one finite message. `SignTuple.moment`
  controls the likelihood cutoff. `Amplification.amplify` averages over
  transpositions of the changed report and bounds a conditional exponential
  moment. `SignTuple.private_view` proves privacy of the entire histogram.
  `SignTuple.single_error` controls both the cutoff bias and the variance.
* `single_upper` and `shuffle_two_sided` prove the matching upper bound
  and both squared RMSE comparisons eventually, uniformly for log n ≤ d ≤ n,
  for every fixed 0 < ε ≤ 1 and δ = n^(-p), p ≥ 2. `two_sided_witness`
  checks concrete two-sided risk intervals for both constructions.
* `single_high_two_sided` extends the single-message characterization to
  every d ≥ log n, with the saturation rate min(n², n d/log n).

* `Geometric.private_output` and `Geometric.low_dimensional` give an
  independent discrete Laplace construction for d ≤ n. Its pure central
  and positive-slack heterogeneous shuffle errors are ≤ 408 d²/ε².
  `central_pure_two_sided` proves the pure central rate in all dimensions.
  `multi_parameterized` gives matching d min(d, log(1/δ))/ε² rates for
  central and heterogeneous multi-message shuffle privacy for 1 ≤ d ≤ nε,
  n ≥ 160, 0 < ε ≤ 1 and 0 < δ ≤ n⁻². `scalar_multi_witness` uses d = 1.
* `multi_all_dimensions_upper` proves the upper rate
  min(n², d min(d, log(1/δ))/ε²) for all d ≥ 1 in the same budget range,
  using `sensitivity_sq` up to d = n² and the empty histogram at saturation.
  `central_saturation` and `multi_extended_lower` extend the matching lower
  bound to all d whenever nε ≤ log(1/δ).

* `Scalar.blanket` proves amplification from a common lower bound on
  the mass of each symbol. `Scalar.private_view`, `Scalar.single_error`
  and `Scalar.calibrated` use a stochastically rounded grid with a uniform
  random report with probability m⁻².
* `Converse.test` uses absence of reports in a seed-dependent set.
  `Converse.rate` gives n/(2048 (4n/log n)^(2/(d+2))) for common kernels
  in every dimension. `scalar_two_sided` proves matching n^(1/3) log^(2/3) n
  sum MSE in dimension one for fixed 0 < ε ≤ 1 and δ = n^(-p), p ≥ 2.

* `Lattice.cardinality` counts integer vectors inside a ball using a
  discrete Laplace product measure. `Lattice.calibrated` uses independent
  rounding in each coordinate and one uniform blanket over this finite
  alphabet. `common_low_two_sided` proves the common-kernel rate
  n/(4n/log n)^(2/(d+2)) uniformly for 1 ≤ d ≤ log n at fixed 0 < ε ≤ 1
  and δ = n^(-p), p ≥ 2. At coarse resolutions it uses sign tuples.
* `Converse.pure_test` tests a product of positive weights on the padded
  histogram and cancels all unchanged factors. `pure_large_two_sided`
  gives the heterogeneous and common-kernel n exp(-2ε/(d+2)) rate for
  pure privacy when exp(ε/(d+2)) ≥ 72.

Missing are the other budget and dimension regimes, including the full
approximate central and multi-message lower bounds for log(1/δ) < nε < d, general Borel
shuffle alphabets, and the paper's efficient sharing construction and
communication bounds.

## Part II — interactive local privacy and population risk

* `local_private` proves log 2 privacy of the one-bit Walsh queries.
  `transcript_private` covers replacement of one independent sample law,
  including point masses. `execute_iid` identifies the i.i.d. transcript.
  `path_error` and `staircase_upper` prove success at least 2/3 using L rounds,
  d groups per round, and ⌈288 L² log(3Ld)⌉ users per group.
* `sequential_lower` and `blackboard_lower` specialize the public-coin, standard
  Borel message results of Paper14 at L = r+1. The former permits nδ ≤ 1/100.
  The latter retains the factor r in the denominator. The estimators may use
  the public seed and need measurable success events and seed probabilities.
  `staircase_hierarchy` compares these sample bounds for every fixed r.
  The one- and two-round witnesses specialize them to d = 262144.
* `reject_zero`, `reject_identity`, `reject_blind_sum` and `reject_blind` test the probability guards,
  identity disclosure and an arbitrary input-independent estimator law.

* `blackboard_through_266` derives the round-independent numerical bound
  for 1 ≤ k ≤ min(L,266) from Paper14. `two_vs_three_blackboard` and
  `three_round_witness` compare sample counts at d = 2^30. `hellinger_split`
  proves the scalar inequality for the approximate blackboard argument.
* `Environment.one_round_lower` gives the approximate blackboard bound at
  k = 1 for nδ ≤ 1/100 with constant 8/25, using only deterministic adaptive
  peer strategies. `Environment.data_eq` identifies the blackboard law
  on every fixed profile with an all-active sequential round.
  `reject_fixed_profile` verifies the two-round silent-peer counterexample.
* `Rectangle.arbitrary_rounds` and `Rectangle.approx_arbitrary_rounds`
  give n ≥ L²d/(96 sinh²(ε/2)) for finite message alphabets, arbitrary
  private tapes, public coins, all k and ε > 0, and fixed-profile transcript
  privacy with nδ ≤ 1/200. This proves both blackboard rates at k = L.
  `Rectangle.rectangle` factors each transcript atom, `Rectangle.tails`
  bounds posterior clipping error and `Rectangle.change_measure` tests the
  full likelihood product. `long_blackboard_witness` takes k = L = 267.
* `Regression.risk_formula` and `Regression.excess` integrate squared loss
  under independent standard Gaussian design and noise. `Regression.weighted_geometry`
  proves convexity and global 1-Lipschitz continuity of each weighted Huber loss.
  `Regression.weighted_growth` uses noise reflection and a cosine test for
  quadratic growth with denominator 384√d. `Regression.sparse_growth`
  covers the feasible ball for |ρ|, |σ| ≤ 1/4. `Regression.last_separation`
  and `Regression.weighted_separation` prove disjointness of success sets for
  different last indices. `regression_witness` instantiates both at d = 4096.

* `Regression.private_recovery` proves exact ordered recovery with probability
  ≥ 2/3 using k sequential rounds of one-bit pure ε-LDP cosine queries. At
  q = ⌈L/k⌉, each of the k d disjoint groups uses
  ⌈12800 log(6 k d)/(min(ε,1) ρ^(q-1))²⌉ fresh samples, for 0 < ρ ≤ 1/4.
  This alternative to sign correlation uses deterministic coordinate
  assignments and exhaustive finite decoding. `Regression.mixed` integrates
  the bit probability over design and noise. `Regression.report_marginal`
  checks both outcomes. `Regression.joint_upper` proves simultaneous zero
  excess with probability ≥ 2/3. `Regression.run` tracks the
  server state. `gaussian_recovery_witness` uses d = 4096 and two rounds.
  `reject_blind_regression` rules out blind randomized estimates for both losses.

* `Regression.calibrated_upper` specializes to ρ = d^(-1/6) and proves
  the dimension exponent (⌈L/k⌉ + 2)/3 with a different absolute constant.
  `Regression.order_separation` and `Regression.sco_order_separation` prove
  disjointness for every pair of distinct ordered supports. With finite
  messages, `Regression.information_lower` gives
  (2/3) log |J| ≤ 1 + n (exp ε - 1)² for either objective, with arbitrary
  rounds and public coins. `gaussian_information_witness` takes d = 4096.

The full Hessian bound, polynomial round-dependent Gaussian and weighted
Huber lower bounds, general-α contraction and the full blackboard binomial factor for 266 < k < L
(pure) or 1 < k < L (approximate) remain open in this module. The full-transcript
endpoint argument does not cover infinite message spaces.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace DPTheory.Distributed
noncomputable section

abbrev Ball (d : ℕ) := {x : Fin d → ℝ // ∑ j, (x j)^2 ≤ 1}
variable {d n : ℕ}

def encode (n : ℕ) (x : Ball d) (j : Fin d) : ℤ := ⌊n * (x.val j + 1)⌋

lemma coord (x : Ball d) (j : Fin d) : (x.val j)^2 ≤ 1 :=
  le_trans (Finset.single_le_sum (f := fun i => (x.val i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) x.property

lemma encode_range (n : ℕ) (x : Ball d) (j : Fin d) :
    0 ≤ encode n x j ∧ encode n x j ≤ 2 * (n : ℤ) := by
  have h := coord x j
  constructor
  · exact Int.floor_nonneg.mpr (mul_nonneg (by positivity) (by nlinarith))
  · apply Int.cast_le (R := ℝ) |>.mp
    refine (Int.floor_le _).trans ?_
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ 1 - x.val j by nlinarith)]

def counts (D : Fin n → Ball d) (j : Fin d) : ℤ := ∑ i, encode n (D i) j
def query (D : Fin n → Ball d) (j : Fin d) : ℝ := counts D j

lemma encode_err (n : ℕ) (x : Ball d) (j : Fin d) :
    |(encode n x j : ℝ) - n * (x.val j + 1)| ≤ 1 := by
  unfold encode
  rw [abs_le]
  constructor <;> linarith [Int.floor_le ((n : ℝ) * (x.val j + 1)),
    Int.lt_floor_add_one ((n : ℝ) * (x.val j + 1))]

lemma encode_norm_sq (hd : d ≤ n^2) (x : Ball d) :
    ∑ j, ((encode n x j : ℝ) - n)^2 ≤ 4 * (n : ℝ)^2 := by
  calc
    _ ≤ ∑ j, (2 * (n : ℝ)^2 * (x.val j)^2 + 2) := by
      apply Finset.sum_le_sum
      intro j _
      have h := sq_le_sq' (abs_le.mp (encode_err n x j)).1 (abs_le.mp (encode_err n x j)).2
      nlinarith [sq_nonneg ((encode n x j : ℝ) - n - 2 * n * x.val j)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h : (d : ℝ) ≤ n ^ 2 := by exact_mod_cast hd
      nlinarith [mul_le_mul_of_nonneg_left x.property (sq_nonneg (n : ℝ))]

lemma encode_norm (hd : d ≤ n) (x : Ball d) :
    ∑ j, ((encode n x j : ℝ) - n)^2 ≤ 4 * (n : ℝ)^2 := by
  exact encode_norm_sq (hd.trans (Nat.le_self_pow (by decide) n)) x

open Classical in
theorem sensitivity_sq (hn : 1 ≤ n) (hd : d ≤ n^2) (D E : Fin n → Ball d)
    (ha : HammingAdj D E) : ∑ j, (query D j - query E j)^2 ≤ (4 * (n : ℝ))^2 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ∀ k, k ≠ i → D k = E k := by
    by_cases h : D = E
    · exact ⟨⟨0, hn⟩, fun _ _ => by rw [h]⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine ⟨i, fun k hk => ?_⟩
    by_contra he
    unfold HammingAdj HammingDist hammingDist at ha
    exact hk (Finset.card_le_one.mp ha k (by simp [he]) i (by simp [hi]))
  have heq (j : Fin d) : query D j - query E j =
      (encode n (D i) j : ℝ) - encode n (E i) j := by
    simp only [query, counts, Int.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hk => by simp [hi k hk]
  calc
    _ ≤ ∑ j, (2 * ((encode n (D i) j : ℝ) - n)^2 +
        2 * ((encode n (E i) j : ℝ) - n)^2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [heq]
      nlinarith [sq_nonneg ((encode n (D i) j : ℝ) + encode n (E i) j - 2 * n)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [encode_norm_sq hd (D i), encode_norm_sq hd (E i)]

open Classical in
theorem sensitivity (hn : 1 ≤ n) (hd : d ≤ n) (D E : Fin n → Ball d)
    (ha : HammingAdj D E) : ∑ j, (query D j - query E j)^2 ≤ (4 * (n : ℝ))^2 := by
  exact sensitivity_sq hn (hd.trans (Nat.le_self_pow (by decide) n)) D E ha

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Hist (d : ℕ) := Fin d → ℤ

def noise (d : ℕ) (v : ℝ≥0) : Measure (Vec d) :=
  Measure.pi (fun _ => gaussianReal 0 v)

instance (d : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (noise d v) := by
  unfold noise
  infer_instance

def bad (d B : ℕ) := {z : Vec d | (B : ℝ) < ‖z‖}

lemma exists_cap (μ : Measure (Vec d)) [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) :
    ∃ B, μ (bad d B) ≤ ENNReal.ofReal a := by
  have ht := tendsto_measure_iInter_atTop (μ := μ) (s := bad d)
    (fun _ => (measurableSet_lt measurable_const measurable_id.norm).nullMeasurableSet)
    (by intro a b h z hz; exact lt_of_le_of_lt (Nat.cast_le.mpr h : (a : ℝ) ≤ b) hz)
    ⟨0, measure_ne_top _ _⟩
  have he : (⋂ B, bad d B) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨B,hB⟩ := exists_nat_gt ‖z‖
    exact hB.asymm (Set.mem_iInter.mp hz B)
  rw [he, measure_empty] at ht
  exact (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr ha))).exists.imp fun _ h => le_of_lt h

open Classical in
def jitter (B : ℕ) (z : Vec d) (j : Fin d) : ℤ :=
  if z ∈ bad d B then 0 else ⌊z j⌋

lemma jitter_bound (B : ℕ) (z : Vec d) (j : Fin d) :
    -(B : ℤ) ≤ jitter B z j ∧ jitter B z j ≤ B := by
  unfold jitter
  split
  · omega
  next h =>
    have h' : |z j| ≤ (B : ℝ) := (norm_le_pi_norm z j).trans (not_lt.mp h)
    constructor
    · rw [Int.le_floor]
      push_cast
      exact (abs_le.mp h').1
    · exact Int.floor_le_floor (abs_le.mp h').2 |>.trans (by simp)

lemma jitter_meas (B : ℕ) : Measurable (jitter (d := d) B) := by
  apply Measurable.of_eval
  intro j
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id.norm)
    measurable_const (measurable_pi_apply j).floor

/-- User zero alone samples the independent private noise. The entries are multiplicities
of the coordinate labels, so entrywise addition reveals the entire shuffled multiset. -/
def reports (B : ℕ) (i : Fin n) (x : Ball d) (z : Vec d) (j : Fin d) : ℤ :=
  encode n x j + if i.val = 0 then B + jitter B z j else 0

lemma finite_cap (B : ℕ) (i : Fin n) (x : Ball d) (z : Vec d) :
    (∀ j, 0 ≤ reports B i x z j) ∧
    ∑ j, reports B i x z j ≤ (d : ℤ) * (2 * n + 2 * B) := by
  have h (j : Fin d) : 0 ≤ reports B i x z j ∧ reports B i x z j ≤ 2 * (n : ℤ) + 2 * B := by
    have := encode_range n x j
    have := jitter_bound B z j
    unfold reports
    split <;> omega
  refine ⟨fun j => (h j).1, ?_⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h j).2)

def view (B : ℕ) (D : Fin n → Ball d) (z : Vec d) (j : Fin d) : ℤ :=
  counts D j + B + jitter B z j

lemma view_is_shuffle (hn : 1 ≤ n) (B : ℕ) (D : Fin n → Ball d) (z : Vec d) :
    view B D z = ∑ i, reports B i (D i) z := by
  funext j
  rw [Finset.sum_apply]
  simp only [reports, Finset.sum_add_distrib, view, counts]
  rw [Finset.sum_eq_single_of_mem (s := Finset.univ) (f := fun i : Fin n =>
    if i.val = 0 then (B : ℤ) + jitter B z j else 0) ⟨0, hn⟩ (Finset.mem_univ _)]
  · simp [add_assoc]
  · intro i _ hi
    rw [ite_eq_right (show i.val ≠ 0 from fun e => hi (Fin.ext e))]

lemma view_meas (B : ℕ) (D : Fin n → Ball d) : Measurable (view B D) :=
  Measurable.of_eval fun j => measurable_const.add ((measurable_pi_apply j).comp (jitter_meas B))

def law (B : ℕ) (v : ℝ≥0) (D : Fin n → Ball d) := (noise d v).map (view B D)

instance (B : ℕ) (v : ℝ≥0) (D : Fin n → Ball d) : IsProbabilityMeasure (law B v D) :=
  ⟨by rw [law, Measure.map_apply (view_meas B D) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

lemma second_moment (v : ℝ≥0) (j : Fin d) :
    ∫⁻ z, ENNReal.ofReal ((z j)^2) ∂noise d v = ENNReal.ofReal v := by
  have he := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 v) j
  have h : ∫ x, x^2 ∂gaussianReal 0 v = (v : ℝ) := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable] at hv
    simpa [integral_id_gaussianReal] using hv
  calc
    _ = ∫⁻ x, ENNReal.ofReal (x^2) ∂gaussianReal 0 v :=
      he.lintegral_comp (f := fun x => ENNReal.ofReal (x^2)) (by fun_prop)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal _ (Filter.Eventually.of_forall fun x => sq_nonneg x), h]
      exact (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq

def decode (n B : ℕ) (h : Hist d) (j : Fin d) : ℝ := ((h j : ℝ) - B) / n - n

def target (D : Fin n → Ball d) (j : Fin d) : ℝ := ∑ i, (D i).val j

lemma deterministic_error (hn : 1 ≤ n) (B : ℕ) (D : Fin n → Ball d) (z : Vec d) (j : Fin d) :
    (decode n B (view B D z) j - target D j)^2 ≤ 8 + (2 / (n : ℝ)^2) * (z j)^2 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : |query D j - (n : ℝ) * (target D j + n)| ≤ n := by
    have hh := (Finset.abs_sum_le_sum_abs (fun i => (encode n (D i) j : ℝ) -
        n * ((D i).val j + 1)) Finset.univ).trans
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => encode_err n (D i) j)
    simpa [query, counts, target, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib] using hh
  have hz : |(jitter B z j : ℝ)| ≤ |z j| + 1 := by
    unfold jitter
    split
    · simp; positivity
    · rw [abs_le]
      constructor <;> linarith [Int.floor_le (z j), Int.lt_floor_add_one (z j),
        le_abs_self (z j), neg_le_abs (z j)]
  have he : |decode n B (view B D z) j - target D j| ≤ 2 + |z j| / n := by
    rw [show decode n B (view B D z) j - target D j =
      (query D j - n * (target D j + n) + jitter B z j) / n by
        simp only [decode, view, query, Int.cast_add, Int.cast_natCast]
        field_simp
        ring, abs_div, Nat.abs_cast, div_le_iff₀ (by linarith : 0 < (n : ℝ))]
    refine (abs_add_le _ _).trans ((add_le_add hr hz).trans ?_)
    field_simp
    linarith
  calc
    _ ≤ (2 + |z j| / n)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) he 2
    _ ≤ 8 + 2 * (|z j| / n)^2 := by nlinarith [sq_nonneg (2 - |z j| / n)]
    _ = _ := by rw [div_pow, sq_abs]; ring

def sumRisk (B : ℕ) (v : ℝ≥0) (D : Fin n → Ball d) :=
  ∫⁻ h, ENNReal.ofReal (∑ j, (decode n B h j - target D j)^2) ∂law B v D

lemma noise_error_of_bound (B : ℕ) {v : ℝ} (hv : 0 ≤ v) (μ : Measure (Vec d)) [IsProbabilityMeasure μ]
    (hmoment : ∀ j, ∫⁻ z, ENNReal.ofReal ((z j)^2) ∂μ = ENNReal.ofReal v)
    (D : Fin n → Ball d) (obs : Vec d → Hist d) (hm : Measurable obs)
    (he : ∀ z j, (decode n B (obs z) j - target D j)^2 ≤ 8 + 2 / (n : ℝ)^2 * (z j)^2) :
    (∫⁻ h, ENNReal.ofReal (∑ j, (decode n B h j - target D j)^2) ∂μ.map obs) ≤
      ENNReal.ofReal (d * (8 + 2 / (n : ℝ)^2 * v)) := by
  rw [lintegral_map (measurable_of_countable _) hm]
  calc
    _ ≤ ∫⁻ z, ∑ j : Fin d, (ENNReal.ofReal 8 +
        ENNReal.ofReal (2 / (n : ℝ)^2) * ENNReal.ofReal ((z j)^2)) ∂μ := by
      apply lintegral_mono
      intro z
      refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ =>
        he z j)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      exact Finset.sum_le_sum fun j _ => by
        rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
      rw [lintegral_finsetSum _ (by intros; fun_prop)]
      simp_rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmoment]
      simp [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 8)
        (by positivity : 0 ≤ 2 / (n : ℝ)^2 * v), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / (n : ℝ)^2)]
      ring

lemma noise_error (hn : 1 ≤ n) (B : ℕ) {v : ℝ} (hv : 0 ≤ v) (μ : Measure (Vec d)) [IsProbabilityMeasure μ]
    (hmoment : ∀ j, ∫⁻ z, ENNReal.ofReal ((z j)^2) ∂μ = ENNReal.ofReal v)
    (D : Fin n → Ball d) :
    (∫⁻ h, ENNReal.ofReal (∑ j, (decode n B h j - target D j)^2) ∂μ.map (view B D)) ≤
      ENNReal.ofReal (d * (8 + 2 / (n : ℝ)^2 * v)) := by
  exact noise_error_of_bound B hv μ hmoment D (view B D) (view_meas B D) (deterministic_error hn B D)

theorem multi_error (hn : 1 ≤ n) (B : ℕ) (v : ℝ≥0) (D : Fin n → Ball d) :
    sumRisk B v D ≤ ENNReal.ofReal (d * (8 + 2 / (n : ℝ)^2 * v)) := by
  exact noise_error hn B v.val_nonneg (noise d v) (second_moment v) D

def shifted (v : ℝ≥0) (D : Fin n → Ball d) :=
  Measure.pi (fun j => gaussianReal (query D j) v)

lemma shift_map (v : ℝ≥0) (D : Fin n → Ball d) :
    (noise d v).map (fun z j => z j + query D j) = shifted v D := by
  unfold noise shifted
  rw [Measure.pi_map_pi (X := fun _ => ℝ) (Y := fun _ => ℝ)
    (f := fun j x => x + query D j) (fun _ => (measurable_id.add_const _).aemeasurable)]
  simp_rw [gaussianReal_map_add_const, zero_add]

def post (B : ℕ) (z : Vec d) (j : Fin d) : ℤ := ⌊z j⌋ + B

lemma post_meas (B : ℕ) : Measurable (post (d := d) B) := by
  unfold post
  fun_prop

lemma compare_noise (μ : Measure (Vec d)) (D : Fin n → Ball d) (B : ℕ)
    (s : Set (Hist d)) (hs : MeasurableSet s) :
    (μ.map (view B D)) s ≤ (μ.map (fun z j => z j + query D j)) (post B ⁻¹' s) + μ (bad d B) ∧
    (μ.map (fun z j => z j + query D j)) (post B ⁻¹' s) ≤ (μ.map (view B D)) s + μ (bad d B) := by
  rw [Measure.map_apply (view_meas B D) hs,
    Measure.map_apply (by fun_prop) ((post_meas B) hs)]
  have he (z : Vec d) (hz : z ∉ bad d B) :
      view B D z = post B (fun j => z j + query D j) := by
    funext j
    simp only [view, post, query, jitter, ite_eq_right hz, Int.floor_add_intCast]
    ring
  constructor
  · refine (measure_mono ?_).trans (measure_union_le _ _)
    intro z hz
    by_cases h : z ∈ bad d B
    · exact Or.inr h
    · left
      change view B D z ∈ s at hz
      rwa [he z h] at hz
  · refine (measure_mono ?_).trans (measure_union_le _ _)
    intro z hz
    by_cases h : z ∈ bad d B
    · exact Or.inr h
    · left
      change view B D z ∈ s
      rw [he z h]
      exact hz

lemma compare (v : ℝ≥0) (D : Fin n → Ball d) (B : ℕ) (s : Set (Hist d)) (hs : MeasurableSet s) :
    law B v D s ≤ shifted v D (post B ⁻¹' s) + noise d v (bad d B) ∧
    shifted v D (post B ⁻¹' s) ≤ law B v D s + noise d v (bad d B) := by
  simpa only [law,shift_map] using compare_noise (noise d v) D B s hs

open Classical in
lemma cap_noise {ε δ : ℝ} (hε : ε ≤ 1) (hδ : 0 < δ)
    (μ : Measure (Vec d)) [IsProbabilityMeasure μ]
    (hp : ProbApproxDP (fun D : Fin n → Ball d => μ.map (fun z j => z j + query D j))
      HammingAdj ε (δ / 2)) :
    ∃ B, ProbApproxDP (fun D : Fin n → Ball d => μ.map (view B D)) HammingAdj ε δ := by
  obtain ⟨B,hB⟩ := exists_cap μ (show 0 < δ / 8 by positivity)
  refine ⟨B, fun D => ⟨by rw [Measure.map_apply (view_meas B D) MeasurableSet.univ]; simp⟩, hp.2.1, hδ.le, ?_⟩
  intro D E ha s hs
  have he : Real.exp ε ≤ 3 := (Real.exp_le_exp.mpr hε).trans (by linarith [Real.exp_one_lt_d9])
  calc
    _ ≤ _ := (compare_noise μ D B s hs).1
    _ ≤ ENNReal.ofReal (Real.exp ε) * ((μ.map (view B E)) s + ENNReal.ofReal (δ/8)) +
          ENNReal.ofReal (δ/2) + ENNReal.ofReal (δ/8) := by
      refine add_le_add ((hp.2.2.2 D E ha _ (post_meas B hs)).trans ?_) hB
      gcongr
      exact (compare_noise μ E B s hs).2.trans (add_le_add le_rfl hB)
    _ ≤ _ := by
      rw [mul_add, add_assoc, add_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by nlinarith))

open Classical in
lemma finite_noise_privacy {ε δ : ℝ} (hε : ε ≤ 1) (hδ : 0 < δ)
    {v : ℝ≥0} (hp : ProbApproxDP (shifted (n := n) (d := d) v) HammingAdj ε (δ / 2)) :
    ∃ B, ProbApproxDP (law (n := n) (d := d) B v) HammingAdj ε δ := by
  exact cap_noise hε hδ (noise d v) (by simpa only [shift_map] using hp)

open Classical in
theorem multi_upper_sq (hn : 1 ≤ n) (hd : d ≤ n^2) {ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ (B : ℕ) (v : ℝ≥0), ProbApproxDP (law (d := d) (n := n) B v) HammingAdj ε δ ∧
      ∀ D : Fin n → Ball d, sumRisk B v D ≤
        ENNReal.ofReal (d * (8 + 256 * Real.log (2 / δ) / ε^2)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl := Real.log_pos ((one_lt_div hδ).mpr (show δ < 2 by linarith))
  let v : ℝ≥0 := ⟨8 * (4 * (n : ℝ))^2 * Real.log (2 / δ) / ε^2, by positivity⟩
  have hv : v ≠ 0 := by
    apply ne_of_gt
    change (0 : ℝ) < 8 * (4 * (n : ℝ))^2 * Real.log (2 / δ) / ε^2
    positivity
  have hp : ProbApproxDP (shifted (n := n) (d := d) v) HammingAdj ε (δ / 2) := by
    refine Paper08.gaussianVecMech_probApproxDP (q := query) (Δ := 4 * (n : ℝ))
      (by positivity) he he' (by positivity) (by linarith) (sensitivity_sq hn hd) hv ?_
    rw [show (1 : ℝ) / (δ / 2) = 2 / δ by ring]
    exact le_rfl
  obtain ⟨B,hB⟩ := finite_noise_privacy he' hδ hp
  refine ⟨B,v,hB,fun D => (multi_error hn B v D).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [show (v : ℝ) = 8 * (4 * (n : ℝ))^2 * Real.log (2 / δ) / ε^2 from rfl]
  field_simp
  exact le_of_eq (by ring)

open Classical in
theorem multi_upper (hn : 1 ≤ n) (hd : d ≤ n) {ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ (B : ℕ) (v : ℝ≥0), ProbApproxDP (law (d := d) (n := n) B v) HammingAdj ε δ ∧
      ∀ D : Fin n → Ball d, sumRisk B v D ≤
        ENNReal.ofReal (d * (8 + 256 * Real.log (2 / δ) / ε^2)) := by
  exact multi_upper_sq hn (hd.trans (Nat.le_self_pow (by decide) n)) he he' hδ hδ'

open Paper13

section Single
variable {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]

def corner (hd : 1 ≤ d) (x : Fin d → Bool) : Ball d :=
  ⟨embedHypercube d x, (embedHypercube_norm_sq hd x).le⟩

def restrictCube (hd : 1 ≤ d) (P : ShuffleProtocol (Ball d) W M n 1) :
    ShuffleProtocol (Fin d → Bool) W M n 1 :=
  ⟨P.publicCoin, fun i w x => P.randomizer i w (corner hd x)⟩

open Classical in
lemma restrict_private (hd : 1 ≤ d) {P : ShuffleProtocol (Ball d) W M n 1}
    {ε δ : ℝ} (hp : P.IsShuffleDP ε δ) : (restrictCube hd P).IsShuffleDP ε δ := by
  let : MeasurableSpace (W × BoundedMultiset M (n * 1)) := ⊤
  refine ⟨fun _ => inferInstance, hp.2.1, hp.2.2.1, fun D E ha =>
    hp.2.2.2 (corner hd ∘ D) (corner hd ∘ E) ?_⟩
  unfold HammingAdj HammingDist hammingDist at *
  refine le_trans (Finset.card_le_card ?_) ha
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e =>
    (Finset.mem_filter.mp hi).2 (congrArg (corner hd) e)⟩

/-- An analyzer may output any probability law on real vectors, in empirical-mean
units. The factor n² converts its squared loss to sum units. -/
def singleRisk (P : ShuffleProtocol (Ball d) W M n 1)
    (A : W → BoundedMultiset M (n * 1) → Measure (Vec d)) (D : Fin n → Ball d) :=
  ENNReal.ofReal ((n : ℝ)^2) * ∑ wh : W × BoundedMultiset M (n * 1),
    P.shuffleViewPMF D wh * ∫⁻ u, ENNReal.ofReal
      (sqL2Dist d u (fun j => (1 / (n : ℝ)) * target D j)) ∂A wh.1 wh.2

open Classical in
theorem single_lower (hn : 160 ≤ n) (hd : 1 ≤ d) (hu : d ≤ n)
    (P : ShuffleProtocol (Ball d) W M n 1)
    (A : W → BoundedMultiset M (n * 1) → Measure (Vec d))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ : ℝ} (hp : P.IsShuffleDP ε δ) (hδ : δ ≤ 1 / (8 * (n : ℝ)))
    (hs : 400 * (ε + 1 + Real.log n) ≤ d) :
    ∃ D, ENNReal.ofReal ((n : ℝ) * d / (400 * (ε + 1 + Real.log n))) ≤ singleRisk P A D := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hh := (thm_A1_sharpened_emp_mse_arbitrary_analyzer (by omega : 2 ≤ n) hd
    le_rfl (restrictCube hd P) A (restrict_private hd hp) hδ).2 hn
  rw [Real.log_mul (Real.exp_pos _).ne' hn0.ne', Real.log_exp, Nat.cast_one, one_mul,
    ← add_assoc] at hh
  obtain ⟨D,hD⟩ := hh hs
  have hl : 1 ≤ ε + 1 + Real.log n := by linarith [hp.2.1, Real.log_nonneg hn']
  have hm : (d : ℝ) / (400 * n * (ε + 1 + Real.log n)) ≤ 1/160 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (d : ℝ) ≤ n by exact_mod_cast hu]
  rw [min_eq_right hm] at hD
  refine ⟨corner hd ∘ D, ?_⟩
  change _ ≤ ENNReal.ofReal ((n : ℝ)^2) * empMSEENN (restrictCube hd P) A D
  refine le_trans ?_ (mul_le_mul_right hD _)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by field_simp)
end Single

open Paper14
section Interaction
variable {L m t : ℕ}

def bit (S : Finset (Fin d)) (x : StaircaseSample d) : PMF Bool :=
  pmfOfReal (bernBit (1/2 + yWalsh S x / 6))
    (bernBit_nonneg (by linarith [(abs_le.mp (abs_yWalsh S x).le).1])
      (by linarith [(abs_le.mp (abs_yWalsh S x).le).2])) (bernBit_sum_one _)

theorem local_private (S : Finset (Fin d)) :
    ProbPureDP (fun x => (bit S x).toMeasure) (fun _ _ => True) (Real.log 2) := by
  refine ⟨fun _ => inferInstance, Real.log_nonneg (by norm_num), pureDP_pmf_of_real ?_⟩
  intro x y _ b
  change pmfReal (bit S x) b ≤ Real.exp _ * pmfReal (bit S y) b
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hx := abs_le.mp (abs_yWalsh S x).le
  have hy := abs_le.mp (abs_yWalsh S y).le
  cases b <;> simp [bit, bernBit] <;> linarith

def data (hL : 1 ≤ L) (j : Fin L ↪ Fin d) : PMF (StaircaseSample d) :=
  pmfOfReal (truncProb j L) (fun x => mul_nonneg (by unfold unifSampleProb; positivity)
    (by linarith [(truncDensityRatio_bounds hL j L x).1])) (sum_truncProb j L)

def answer (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (S : Finset (Fin d)) :=
  (data hL j).bind (bit S)

lemma mix_true (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (S : Finset (Fin d)) :
    pmfReal (answer hL j S) true = 1/2 + (1 / (12 * (L : ℝ))) *
      ∑ a : Fin L, if prefixSet j (a.val + 1) = S then (1 : ℝ) else 0 := by
  have hcorr : ∑ x, truncProb j L x * yWalsh S x = (1 / (2 * (L : ℝ))) *
      ∑ a : Fin L, if prefixSet j (a.val + 1) = S then (1 : ℝ) else 0 := by
    have hf : Finset.univ.filter (fun a : Fin L => a.val < L) = Finset.univ := by ext; simp
    calc
      _ = unifExp (yWalsh S) + (1 / (2 * (L : ℝ))) *
          ∑ a : Fin L, unifExp (fun x => yWalsh (prefixSet j (a.val + 1)) x * yWalsh S x) := by
        unfold unifExp truncProb truncDensityRatio
        rw [hf, Finset.sum_comm (s := Finset.univ (α := Fin L)), Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
      _ = _ := by simp_rw [unifExp_yWalsh_zero, unifExp_yWalsh_mul, zero_add]
  have hm : pmfReal (answer hL j S) true =
      ∑ x, pmfReal (data hL j) x * pmfReal (bit S x) true := by
    unfold answer pmfReal
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ =>
      ENNReal.mul_ne_top ((data hL j).apply_ne_top x) ((bit S x).apply_ne_top true))]
    simp_rw [ENNReal.toReal_mul]
  rw [hm]
  simp only [show ∀ x, pmfReal (data hL j) x = truncProb j L x from fun x => pmfReal_pmfOfReal _ _ _ x, bit, pmfReal_pmfOfReal, bernBit, ↓reduceIte, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, sum_truncProb, ← mul_div_assoc,
    ← Finset.sum_div, hcorr]
  ring

lemma next_set (j : Fin L ↪ Fin d) (a : Fin L) :
    prefixSet j (a.val + 1) = insert (j a) (prefixSet j a.val) := by
  ext i
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨b,hb,rfl⟩
    by_cases h : b = a
    · exact Or.inl (by rw [h])
    exact Or.inr ⟨b,by omega,rfl⟩
  · rintro (rfl | ⟨b,hb,rfl⟩)
    · exact ⟨a,by omega,rfl⟩
    · exact ⟨b,by omega,rfl⟩

lemma prefix_mem (j : Fin L ↪ Fin d) (a : Fin L) (t : ℕ) :
    j a ∈ prefixSet j t ↔ a.val < t := by simp [prefixSet, j.injective.eq_iff]

lemma extension (j : Fin L ↪ Fin d) (a b : Fin L) (i : Fin d)
    (hi : i ∉ prefixSet j a.val) :
    prefixSet j (b.val + 1) = insert i (prefixSet j a.val) ↔ b = a ∧ i = j a := by
  constructor
  · intro h
    have hii : i ∈ prefixSet j (b.val + 1) := by rw [h]; simp
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hii
    have hc' := (Finset.mem_filter.mp hc).2
    rw [prefix_mem] at hi
    have hba : a.val ≤ b.val := by omega
    have hj : j a ∈ insert (j c) (prefixSet j a.val) := by
      rw [← h, prefix_mem]; omega
    simp [prefix_mem, j.injective.eq_iff] at hj
    subst c
    have hb : j b ∈ insert (j a) (prefixSet j a.val) := by
      rw [← h, prefix_mem]; omega
    simp [prefix_mem, j.injective.eq_iff] at hb
    exact ⟨by omega,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact next_set j _

def margin (L : ℕ) : ℝ := 1 / (24 * L : ℝ)

lemma answer_rate (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (a : Fin L) (i : Fin d)
    (hi : i ∉ prefixSet j a.val) :
    pmfReal (answer hL j (insert i (prefixSet j a.val))) true =
      if i = j a then 1/2 + 2 * margin L else 1/2 := by
  rw [mix_true]
  simp_rw [extension j a _ i hi]
  by_cases h : i = j a
  · simp [h, margin]; ring
  · simp [h]

abbrev Votes (m : ℕ) := Fin m → Bool
abbrev Batch (d m : ℕ) := Fin d → Votes m
abbrev History (d m t : ℕ) := Fin t → Batch d m

def tally (x : Votes m) : ℝ := ∑ i, if x i then (1 : ℝ) else 0
def pass (L : ℕ) (x : Votes m) : Prop := (m : ℝ) * (1/2 + margin L) ≤ tally x
def tailProb (L m : ℕ) := Real.exp (-2 * (m : ℝ) * (margin L)^2)

lemma vote_error (p : PMF Bool) (L m : ℕ) (b : Prop) [Decidable b]
    (hp : pmfReal p true = if b then 1/2 + 2 * margin L else 1/2) :
    ((pmfPi (fun _ : Fin m => p)).toMeasure {x | ¬ (pass L x ↔ b)}).toReal ≤ tailProb L m := by
  classical
  let r := pmfReal p true
  have he (c : Bool) : pmfReal p c = bernBit r c := by
    have h := pmfReal_sum_one p
    rw [Fintype.sum_bool] at h
    cases c <;> simp [bernBit, r]; linarith
  have hu : 0 ≤ margin L := by unfold margin; positivity
  rw [pmf_toMeasure_apply_finset]
  simp only [Set.mem_ofPred_eq, pmfPi_real_apply, he]
  by_cases hb : b
  · refine le_trans ?_ (hoeffding_bernoulli_lower (n := m) (pmfReal_nonneg p true)
      (pmfReal_le_one p true) hu)
    apply Finset.sum_le_sum
    intro x _
    have hr : r - margin L = 1/2 + margin L := by simp [r,hp,hb]; ring
    change (if ¬(pass L x ↔ b) then _ else _) ≤ (if tally x ≤ m * (r - margin L) then _ else _)
    rw [hr]
    have hn := Finset.prod_nonneg (s := Finset.univ) (fun i _ =>
      bernBit_nonneg (pmfReal_nonneg p true) (pmfReal_le_one p true) (x i))
    simp only [hb, iff_true, pass, not_le]
    split_ifs <;> first | exact le_rfl | exact hn | linarith
  ·
    have hh := hoeffding_bernoulli_upper (n := m) (pmfReal_nonneg p true)
      (pmfReal_le_one p true) hu
    simpa [pass, tailProb, tally, hb, r, hp] using hh

open Classical in
def winners (L : ℕ) (S : Finset (Fin d)) (x : Batch d m) : Finset (Fin d) :=
  Finset.univ.filter fun i => i ∉ S ∧ pass L (x i)

def batchLaw (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (m : ℕ) (S : Finset (Fin d)) :
    PMF (Batch d m) :=
  pmfPiFintype fun i => pmfPi fun _ => answer hL j (insert i S)

lemma batch_error (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (a : Fin L) (m : ℕ) :
    ((batchLaw hL j m (prefixSet j a.val)).toMeasure
      {x | winners L (prefixSet j a.val) x ≠ {j a}}).toReal ≤ d * tailProb L m := by
  classical
  let S := prefixSet j a.val
  let P := batchLaw hL j m S
  let badVote (i : Fin d) : Set (Batch d m) := {x | i ∉ S ∧ ¬(pass L (x i) ↔ i = j a)}
  have sub : {x : Batch d m | winners L S x ≠ {j a}} ⊆ ⋃ i, badVote i := by
    intro x hx
    by_contra h
    apply hx
    ext i
    simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hn : i ∉ S → (pass L (x i) ↔ i = j a) :=
      fun hi => by_contra fun hh => h (Set.mem_iUnion.mpr ⟨i,hi,hh⟩)
    exact ⟨fun hi => (hn hi.1).mp hi.2, fun he => by
      have hi : i ∉ S := by rw [he]; simp [S,prefix_mem]
      exact ⟨hi,(hn hi).mpr he⟩⟩
  have hb (i : Fin d) : P.toMeasure.real (badVote i) ≤ tailProb L m := by
    by_cases hi : i ∈ S
    · simp [badVote,hi,tailProb,(Real.exp_pos _).le]
    let K := fun k : Fin d => pmfPi fun _ : Fin m => answer hL j (insert k S)
    have hh := vote_error (answer hL j (insert i S)) L m (i = j a) (answer_rate hL j a i hi)
    have hm := sum_pmfReal_pmfPiFintype_eval K i (fun v =>
      if ¬(pass L v ↔ i = j a) then (1 : ℝ) else 0)
    rw [measureReal_def, pmf_toMeasure_apply_finset]
    rw [pmf_toMeasure_apply_finset] at hh
    simp only [mul_ite, mul_one, mul_zero] at hm
    simp only [badVote, Set.mem_ofPred_eq, hi, not_false_eq_true, true_and]
    exact hm.le.trans hh
  refine (measureReal_mono (μ := P.toMeasure) sub).trans
    ((measureReal_iUnion_fintype_le badVote).trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i

def selected (L : ℕ) : ∀ {t : ℕ}, History d m t → Finset (Fin d)
  | 0, _ => ∅
  | t+1, h =>
    let S := selected L (fun i : Fin t => h i.castSucc)
    S ∪ winners L S (h (Fin.last t))

def transcript (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (m : ℕ) :
    ∀ t : ℕ, PMF (History d m t)
  | 0 => PMF.pure Fin.elim0
  | t+1 => (transcript hL j m t).bind fun h =>
    (batchLaw hL j m (selected L h)).map (fun x => Fin.snoc h x)

def rightPath (j : Fin L ↪ Fin d) : ∀ {t : ℕ}, History d m t → Prop
  | 0, _ => True
  | t+1, h => rightPath j (fun i : Fin t => h i.castSucc) ∧ selected L h = prefixSet j (t+1)

lemma correct_state (j : Fin L ↪ Fin d) (h : History d m t) (hh : rightPath j h) :
    selected L h = prefixSet j t := by
  cases t with
  | zero => simp [selected,prefixSet]
  | succ => exact hh.2

lemma step_ok (j : Fin L ↪ Fin d) (ht : t < L) (h : History d m t) (hh : rightPath j h)
    (x : Batch d m) (hx : winners L (prefixSet j t) x = {j ⟨t,ht⟩}) :
    rightPath j (t := t+1) (m := m) (Fin.snoc h x) := by
  rw [rightPath,selected]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hh, correct_state j h hh, hx, true_and]
  rw [Finset.union_comm, Finset.singleton_union]
  exact (next_set j ⟨t,ht⟩).symm

lemma failure_step {α β : Type} [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] (p : PMF α) (K : α → PMF β)
    (s : Set α) (u : Set β) {r : ℝ} (hr : 0 ≤ r) (hk : ∀ x ∉ s, ((K x).toMeasure u).toReal ≤ r) :
    ((p.bind K).toMeasure u).toReal ≤ (p.toMeasure s).toReal + r := by
  classical
  rw [PMF.toMeasure_bind_apply _ _ _ (Set.to_countable _).measurableSet, tsum_fintype,
    ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (p.apply_ne_top _) (measure_ne_top _ _)),
    pmf_toMeasure_apply_finset]
  calc
    _ ≤ ∑ x, ((if x ∈ s then pmfReal p x else 0) + pmfReal p x * r) := by
      apply Finset.sum_le_sum
      intro x _
      rw [ENNReal.toReal_mul]
      by_cases hx : x ∈ s
      · rw [ite_eq_left_iff.mpr (by simp [hx])]
        have hb : ((K x).toMeasure u).toReal ≤ 1 := measureReal_le_one
        exact (mul_le_of_le_one_right (pmfReal_nonneg p x) hb).trans
          (le_add_of_nonneg_right (mul_nonneg (pmfReal_nonneg p x) hr))
      · simp only [hx, ↓reduceIte, zero_add]
        exact mul_le_mul_of_nonneg_left (hk x hx) (pmfReal_nonneg _ _)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, pmfReal_sum_one, one_mul]

theorem path_error (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (m : ℕ) (ht : t ≤ L) :
    ((transcript hL j m t).toMeasure {h | ¬rightPath j h}).toReal ≤ t * (d * tailProb L m) := by
  induction t with
  | zero => simp [rightPath]
  | succ t ih =>
    rw [transcript]
    refine (failure_step _ _ {h | ¬rightPath j h} _ (r := d * tailProb L m)
      (by unfold tailProb; positivity) ?_).trans ?_
    swap
    · push_cast
      linarith [ih (by omega)]
    intro h hh
    have hc : rightPath j h := by simpa using hh
    rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
      (Set.to_countable _).measurableSet, correct_state j h hc]
    refine le_trans (measureReal_mono ?_) (batch_error hL j ⟨t,ht⟩ m)
    intro x hx he
    exact hx (step_ok j ht h hc x he)

lemma read_prefix (j : Fin L ↪ Fin d) (h : History d m t) (hh : rightPath j h)
    (a : Fin t) :
    selected L (fun i : Fin (a.val+1) => h ⟨i.val, by omega⟩) = prefixSet j (a.val+1) := by
  induction t with
  | zero => exact Fin.elim0 a
  | succ t ih =>
    by_cases ha : a.val = t
    · have ha' : a = Fin.last t := Fin.ext ha
      subst a
      exact correct_state j h hh
    exact ih (fun i => h i.castSucc) hh.1 ⟨a.val,by omega⟩

def predictor (h : History d m L) (x : Fin d → Bool) :=
  (1 / (2 * (L : ℝ))) * ∑ a : Fin L,
    walshX (selected L (fun i : Fin (a.val+1) => h ⟨i.val, by omega⟩)) x

lemma correct_predictor (j : Fin L ↪ Fin d) (h : History d m L) (hh : rightPath j h) :
    predictor h = staircaseFn j := by
  funext x
  unfold predictor staircaseFn
  simp_rw [read_prefix j h hh]

def repetitions (L d : ℕ) := ⌈288 * (L : ℝ)^2 * Real.log (3 * L * d)⌉₊

lemma repetitions_bound (hL : 1 ≤ L) (hd : 1 ≤ d) (hm : repetitions L d ≤ m) :
    L * ((d : ℝ) * tailProb L m) ≤ 1 / 3 := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hb : 288 * (L : ℝ)^2 * Real.log (3 * L * d) ≤ m :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have he : tailProb L m ≤ Real.exp (-Real.log (3 * L * d)) := by
    unfold tailProb margin
    apply Real.exp_le_exp.mpr
    field_simp
    rw [mul_comm (L : ℝ) 3]
    linarith
  rw [Real.exp_neg, Real.exp_log (by positivity)] at he
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hd'.le) hl.le).trans ?_
  exact le_of_eq (by field_simp)

/-- Each of L successive batches uses d groups of m new users. Each user draws a
fresh sample and transmits a single bit. The event is evaluated on all Ldm bits. -/
theorem staircase_upper (hL : 1 ≤ L) (hd : 1 ≤ d) (hm : repetitions L d ≤ m) :
    (∀ S : Finset (Fin d),
      ProbPureDP (fun x => (bit S x).toMeasure) (fun _ _ => True) (Real.log 2)) ∧
    ∀ j : Fin L ↪ Fin d, (2/3 : ℝ) ≤ ((transcript hL j m L).toMeasure
      {h | excessSqRisk (predictor h) j < 1 / (8 * (L : ℝ)^2)}).toReal := by
  refine ⟨local_private,fun j => ?_⟩
  let μ := (transcript hL j m L).toMeasure
  let s := {h : History d m L | ¬rightPath j h}
  have hb : μ.real s ≤ 1/3 := (path_error hL j m le_rfl).trans (repetitions_bound hL hd hm)
  have hs : (2/3 : ℝ) ≤ μ.real sᶜ := by
    rw [measureReal_compl (Set.to_countable _).measurableSet, probReal_univ]
    linarith
  refine hs.trans (measureReal_mono ?_)
  intro h hh
  have hc : rightPath j h := by simpa [s] using hh
  change excessSqRisk (predictor h) j < _
  rw [correct_predictor j h hc]
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  simp only [excessSqRisk, unifXExp, sub_self, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, mul_zero]
  positivity

end Interaction

lemma two_steps {r : ℕ} (hr : 1 ≤ r) : ceilDiv (r+1) r = 2 := by
  unfold ceilDiv
  rw [show r + 1 + r - 1 = 2 * r by omega, Nat.mul_div_cancel _ hr]

theorem sequential_lower
    {n r d : ℕ} {𝒰 𝒵 : Type*}
    [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (hr : 1 ≤ r) (hd : 4 * (r+1) ≤ d)
    (prot : 𝒰 → SeqLDPProtocol n r (StaircaseSample d) 𝒵)
    {δ : ℝ} (hδ : 0 ≤ δ) (hnδ : (n : ℝ) * δ ≤ 1 / 100)
    (hDP : ∀ u : 𝒰, ∀ t i h, ProbApproxDP ((prot u).Q t i h) (fun _ _ => True) (Real.log 2) δ)
    (est : 𝒰 → (Fin r → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ (u : 𝒰) (j : Fin (r+1) ↪ Fin d),
      MeasurableSet {z : Fin r → Fin n → 𝒵 | excessSqRisk (est u z) j < 1 / (8 * ((r+1 : ℕ) : ℝ) ^ 2)})
    (hm : ∀ j : Fin (r+1) ↪ Fin d, AEStronglyMeasurable
      (fun u => ((prot u).transcriptLaw (truncProb j (r+1))
        {z | excessSqRisk (est u z) j < 1 / (8 * ((r+1 : ℕ) : ℝ) ^ 2)}).toReal) μ_U)
    (hacc : ∀ j : Fin (r+1) ↪ Fin d,
      (2 / 3 : ℝ) ≤ ∫ u, ((prot u).transcriptLaw (truncProb j (r+1))
        {z | excessSqRisk (est u z) j < 1 / (8 * ((r+1 : ℕ) : ℝ) ^ 2)}).toReal ∂μ_U) :
    (64/25 : ℝ) * ((r : ℝ)+1)^2 * (Nat.choose (d - (r-1)) 2 : ℝ) ≤ n := by
  have hl := staircase_sequential_approx_ldp_lower_bound_public_coins μ_U (by omega : 2 ≤ r+1) hd
    hr (by omega) prot (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    hδ hnδ (fun u t i h => (hDP u t i h).2.2.2) est hGood_m hm hacc
  have hs := four_mul_sinh_half_sq_eq (Real.log 2)
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hs
  rw [show Real.sinh (Real.log 2 / 2)^2 = 1/8 by linarith] at hl
  unfold progTrunc at hl
  rw [two_steps hr, show 2 - 1 = (1 : ℕ) by decide, mul_one, Nat.cast_add, Nat.cast_one] at hl
  exact le_trans (le_of_eq (by ring)) hl

theorem blackboard_lower
    {n r d : ℕ} {𝒰 ℛ 𝒵 : Type*}
    [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [MeasurableSpace ℛ]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (hr : 1 ≤ r) (hd : 4 * (r+1) ≤ d)
    (prot : 𝒰 → BlackboardProtocol n r (StaircaseSample d) ℛ 𝒵)
    (hDP : ∀ u : 𝒰, ProbPureDP (prot u).transcriptMeasure HammingAdj (Real.log 2))
    (est : 𝒰 → (Fin r → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ (u : 𝒰) (j : Fin (r+1) ↪ Fin d),
      MeasurableSet {z : Fin r → Fin n → 𝒵 | excessSqRisk (est u z) j < 1 / (8 * ((r+1 : ℕ) : ℝ) ^ 2)})
    (hm : ∀ j : Fin (r+1) ↪ Fin d, AEStronglyMeasurable
      (fun u => ((prot u).transcriptLaw (truncProb j (r+1))
        {z | excessSqRisk (est u z) j < 1 / (8 * ((r+1 : ℕ) : ℝ) ^ 2)}).toReal) μ_U)
    (hacc : ∀ j : Fin (r+1) ↪ Fin d,
      (2 / 3 : ℝ) ≤ ∫ u, ((prot u).transcriptLaw (truncProb j (r+1))
        {z | excessSqRisk (est u z) j < 1 / (8 * ((r+1 : ℕ) : ℝ) ^ 2)}).toReal ∂μ_U) :
    4 * ((r : ℝ)+1)^2 / (3*r) * (Nat.choose (d - (r-1)) 2 : ℝ) ≤ n := by
  have hl := staircase_blackboard_pure_ldp_lower_bound_public_coins μ_U (by omega : 2 ≤ r+1) hd
    hr (by omega) prot (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    (fun u => (hDP u).2.2) est hGood_m hm hacc
  dsimp only at hl
  rw [ite_eq_right (by omega : r ≠ r+1), Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    min_eq_right (by norm_num : (4 : ℝ) * 2⁻¹ ≤ 2)] at hl
  unfold progTrunc at hl
  rw [two_steps hr, show 2 - 1 = (1 : ℕ) by decide, mul_one, Nat.cast_add, Nat.cast_one] at hl
  exact le_trans (le_of_eq (by ring)) hl

section SpecAuditWitnesses

theorem reject_zero (ε δ : ℝ) :
    ¬ ProbPureDP (fun _ : Bool => (0 : Measure Bool)) (fun _ _ => True) ε ∧
    ¬ ProbApproxDP (fun _ : Bool => (0 : Measure Bool)) (fun _ _ => True) ε δ :=
  ⟨(neg_ctrl_zero_measure_not_probLDP ε δ).2.2.1,
    (neg_ctrl_zero_measure_not_probLDP ε δ).2.2.2.1⟩

theorem reject_identity (hn : 1 ≤ n) (ε δ : ℝ) (hδ : δ < 1) :
    ¬ (noiselessIdShuffleProtocol n).IsShuffleDP ε δ ∧
    ¬ ProbApproxDP (fun x : Bool => Measure.dirac x) (fun _ _ => True) ε δ := by
  refine ⟨negcontrol_noiseless_identity_not_shuffleDP hn ε δ hδ, fun hp => ?_⟩
  exact deterministic_not_approxDP (Adj := fun _ _ => True) (f := id) (x := true)
    (y := false) trivial (by decide) ε hδ hp.2.2.2

/-- If the sum estimate has the same law on every dataset, one of the two
constant datasets at opposite ends of a diameter forces MSE at least n². -/
theorem reject_blind_sum (n : ℕ) (hd : 1 ≤ d) (μ : Measure (Vec d)) [IsProbabilityMeasure μ] :
    ∃ D : Fin n → Ball d, ENNReal.ofReal ((n : ℝ)^2) ≤
      ∫⁻ u, ENNReal.ofReal (sqL2Dist d u (target D)) ∂μ := by
  let j : Fin d := ⟨0,hd⟩
  let a := ∫ u, u j ∂μ
  let s : ℝ := if a ≤ 0 then 1 else -1
  have hs : s^2 = 1 := by unfold s; split <;> norm_num
  let x : Ball d := ⟨fun i => if i = j then s else 0, by simp [ite_pow,hs]⟩
  let D : Fin n → Ball d := fun _ => x
  have ht : target D j = (n : ℝ) * s := by simp [target,D,x]
  refine ⟨D,le_trans (ENNReal.ofReal_le_ofReal ?_) (sqL2Dist_barycenter_le_lintegral μ (target D))⟩
  unfold sqL2Dist
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ((∫ u, u i ∂μ) - target D i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  change (n : ℝ)^2 ≤ (a - target D j)^2
  rw [ht]
  unfold s
  split <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem reject_blind {L : ℕ} (hL : 2 ≤ L) (hd : 4 * L ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (est : Ω → (Fin d → Bool) → ℝ)
    (hm : ∀ j : Fin L ↪ Fin d, MeasurableSet {z | excessSqRisk (est z) j < 1/(8*(L : ℝ)^2)}) :
    ¬ ∀ j : Fin L ↪ Fin d, (2/3 : ℝ) ≤
      (μ {z | excessSqRisk (est z) j < 1/(8*(L : ℝ)^2)}).toReal := by
  intro ha
  have he : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hb := packing_avg_prob_le_sixth hL hd (fun _ => μ) (fun _ _ _ => rfl) est hm
  have hc := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    fun j _ => ha j) (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ)
      (Fintype.card (Fin L ↪ Fin d))))).trans hb
  simp [Finset.sum_const, nsmul_eq_mul, -Fintype.card_embedding_eq] at hc
  norm_num at hc

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/- Concrete uniform risk comparison on the unit ball with replacement privacy. -/
open Classical in
theorem shuffle_witness :
    let N : ℕ := 2^40
    let D := 20000
    let δ := 1 / (N : ℝ)^2
    (∃ (B : ℕ) (v : ℝ≥0), ProbApproxDP (law (d := D) (n := N) B v) HammingAdj 1 δ ∧
      ∀ X : Fin N → Ball D, sumRisk B v X ≤ ENNReal.ofReal (5 * 10^8)) ∧
    (∀ {W M : Type} [Fintype W] [Fintype M] [DecidableEq M]
      (P : ShuffleProtocol (Ball D) W M N 1)
      (A : W → BoundedMultiset M (N * 1) → Measure (Vec D))
      [∀ w h, IsProbabilityMeasure (A w h)], P.IsShuffleDP 1 δ →
        ∃ X, ENNReal.ofReal (10^12) ≤ singleRisk P A X) ∧
    ENNReal.ofReal (5 * 10^8) < ENNReal.ofReal (10^12) := by
  intro N D δ
  have hn : Real.log (N : ℝ) ≤ 40 := by
    unfold N
    rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_pow]
    push_cast
    linarith [log_two_le_one]
  have hl : Real.log (2 / δ) ≤ 81 := by
    rw [show 2 / δ = (2 : ℝ) * (N : ℝ)^2 by unfold δ; ring,
      Real.log_mul (by norm_num) (by unfold N; positivity), Real.log_pow]
    push_cast
    linarith [log_two_le_one]
  refine ⟨?_,?_, ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)⟩
  · obtain ⟨B,v,hp,he⟩ := multi_upper (by decide : 1 ≤ N) (by decide : D ≤ N)
      (by norm_num : (0 : ℝ) < 1) le_rfl (by norm_num [δ,N] : 0 < δ) (by norm_num [δ,N])
    refine ⟨B,v,hp,fun X => (he X).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    norm_num [D]
    linarith
  · intro W M _ _ _ P A _ hp
    obtain ⟨X,hX⟩ := single_lower (by decide : 160 ≤ N) (by decide : 1 ≤ D)
      (by decide) P A hp (by norm_num [δ,N]) (by unfold D; push_cast; linarith)
    refine ⟨X,le_trans (ENNReal.ofReal_le_ofReal ?_) hX⟩
    have h0 := Real.log_nonneg (show (1 : ℝ) ≤ N by norm_num [N])
    rw [le_div_iff₀ (by positivity)]
    norm_num [D,N] at hn ⊢
    linarith

lemma reps_witness : repetitions 2 262144 ≤ 32768 := by
  apply Nat.ceil_le.mpr
  have hl : Real.log (3 * (2 : ℕ) * (262144 : ℕ) : ℝ) ≤ 21 := by
    refine le_trans (Real.log_le_log (by norm_num) (by norm_num :
      (3 * (2 : ℕ) * (262144 : ℕ) : ℝ) ≤ 2^21)) ?_
    rw [Real.log_pow]
    push_cast
    linarith [log_two_le_one]
  push_cast at *
  linarith

theorem two_round_witness :
    (∀ S : Finset (Fin 262144), ProbPureDP (fun x => (bit S x).toMeasure)
      (fun _ _ => True) (Real.log 2)) ∧
    ∀ j : Fin 2 ↪ Fin 262144, (2/3 : ℝ) ≤
      ((transcript (by decide : 1 ≤ 2) j 32768 2).toMeasure
        {h | excessSqRisk (predictor h) j < 1 / (8 * ((2 : ℕ) : ℝ)^2)}).toReal :=
  staircase_upper (by decide) (by decide) reps_witness

theorem one_round_sequential_witness
    {n : ℕ} {𝒰 𝒵 : Type*}
    [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (prot : 𝒰 → SeqLDPProtocol n 1 (StaircaseSample 262144) 𝒵)
    {δ : ℝ} (hδ : 0 ≤ δ) (hnδ : (n : ℝ) * δ ≤ 1 / 100)
    (hDP : ∀ u : 𝒰, ∀ t i h, ProbApproxDP ((prot u).Q t i h) (fun _ _ => True) (Real.log 2) δ)
    (est : 𝒰 → (Fin 1 → Fin n → 𝒵) → (Fin 262144 → Bool) → ℝ)
    (hGood_m : ∀ (u : 𝒰) (j : Fin 2 ↪ Fin 262144),
      MeasurableSet {z : Fin 1 → Fin n → 𝒵 | excessSqRisk (est u z) j < 1 / (8 * ((2 : ℕ) : ℝ) ^ 2)})
    (hm : ∀ j : Fin 2 ↪ Fin 262144, AEStronglyMeasurable
      (fun u => ((prot u).transcriptLaw (truncProb j 2)
        {z | excessSqRisk (est u z) j < 1 / (8 * ((2 : ℕ) : ℝ) ^ 2)}).toReal) μ_U)
    (hacc : ∀ j : Fin 2 ↪ Fin 262144,
      (2 / 3 : ℝ) ≤ ∫ u, ((prot u).transcriptLaw (truncProb j 2)
        {z | excessSqRisk (est u z) j < 1 / (8 * ((2 : ℕ) : ℝ) ^ 2)}).toReal ∂μ_U) :
    2 * 262144 * 32768 < n := by
  have hl := sequential_lower μ_U (by decide : 1 ≤ 1) (by decide) prot hδ hnδ hDP est hGood_m hm hacc
  have hc : Nat.choose 262144 2 = 34359607296 := by rw [Nat.choose_two_right]
  norm_num [hc] at hl
  by_contra! h
  have hn : (n : ℝ) ≤ 2 * 262144 * 32768 := by exact_mod_cast h
  linarith

theorem one_round_blackboard_witness
    {n : ℕ} {𝒰 ℛ 𝒵 : Type*}
    [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [MeasurableSpace ℛ]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (prot : 𝒰 → BlackboardProtocol n 1 (StaircaseSample 262144) ℛ 𝒵)
    (hDP : ∀ u : 𝒰, ProbPureDP (prot u).transcriptMeasure HammingAdj (Real.log 2))
    (est : 𝒰 → (Fin 1 → Fin n → 𝒵) → (Fin 262144 → Bool) → ℝ)
    (hGood_m : ∀ (u : 𝒰) (j : Fin 2 ↪ Fin 262144),
      MeasurableSet {z : Fin 1 → Fin n → 𝒵 | excessSqRisk (est u z) j < 1 / (8 * ((2 : ℕ) : ℝ) ^ 2)})
    (hm : ∀ j : Fin 2 ↪ Fin 262144, AEStronglyMeasurable
      (fun u => ((prot u).transcriptLaw (truncProb j 2)
        {z | excessSqRisk (est u z) j < 1 / (8 * ((2 : ℕ) : ℝ) ^ 2)}).toReal) μ_U)
    (hacc : ∀ j : Fin 2 ↪ Fin 262144,
      (2 / 3 : ℝ) ≤ ∫ u, ((prot u).transcriptLaw (truncProb j 2)
        {z | excessSqRisk (est u z) j < 1 / (8 * ((2 : ℕ) : ℝ) ^ 2)}).toReal ∂μ_U) :
    2 * 262144 * 32768 < n := by
  have hl := blackboard_lower μ_U (by decide : 1 ≤ 1) (by decide) prot hDP est hGood_m hm hacc
  have hc : Nat.choose 262144 2 = 34359607296 := by rw [Nat.choose_two_right]
  norm_num [hc] at hl
  by_contra! h
  have hn : (n : ℝ) ≤ 2 * 262144 * 32768 := by exact_mod_cast h
  linarith

end SpecAuditWitnesses

/-! ### The logarithmic dimension boundary

A volumetric packing followed by a product posterior calculation avoids the
empirical-to-population loss in the hypercube bound. The volume argument below
is adapted from the library's Paper11 proof of exists_euclidean_packing. -/

namespace Packing
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
theorem exists_euclidean_packing {d : ℕ} (hd : 0 < d) {R r₀ : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀) :
    ∃ (M : ℕ) (c : Fin M → E d),
      0 < M ∧
      (R / (2 * r₀)) ^ d ≤ (M : ℝ) ∧
      (∀ j : Fin M, ‖c j‖ ≤ R) ∧
      Pairwise (fun i j : Fin M => 2 * r₀ ≤ ‖c i - c j‖) := by
  classical
  have : Nontrivial (E d) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h => ?_⟩⟩
    have h0 := congrArg (fun v : E d => v.ofLp ⟨0, hd⟩) h
    simp [EuclideanSpace.single] at h0
  have hfinrank : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  have hvol1_pos : 0 < (volume : Measure (E d)) (Metric.ball 0 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol1_ne_top : (volume : Measure (E d)) (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hcancel_vol : ∀ a b : ℝ≥0∞,
      a * (volume : Measure (E d)) (Metric.ball 0 1) ≤
        b * (volume : Measure (E d)) (Metric.ball 0 1) → a ≤ b := by
    intro a b h
    have h1 := mul_le_mul_right h (((volume : Measure (E d)) (Metric.ball 0 1))⁻¹)
    rwa [mul_left_comm, mul_left_comm _ b, ENNReal.inv_mul_cancel hvol1_pos.ne' hvol1_ne_top,
         mul_one, mul_one] at h1
  let IsPack : Finset (E d) → Prop := fun U =>
    (∀ c ∈ U, ‖c‖ ≤ R) ∧ (∀ c ∈ U, ∀ c' ∈ U, c ≠ c' → 2 * r₀ ≤ ‖c - c'‖)
  set B_max : ℕ := Nat.ceil (((R + r₀) / r₀) ^ d)
  have hcard_le : ∀ U : Finset (E d), IsPack U → U.card ≤ B_max := by
    intro U ⟨hU_ball, hU_sep⟩
    have hdisj : Set.PairwiseDisjoint (U : Set (E d)) (fun c => Metric.ball c r₀) := by
      intro c hc c' hc' hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      rw [Metric.mem_ball, dist_eq_norm] at hx hx'
      have hsep := hU_sep c hc c' hc' hne
      have htri : ‖c - c'‖ ≤ ‖x - c‖ + ‖x - c'‖ := by
        calc ‖c - c'‖ = ‖-(x - c) + (x - c')‖ := by congr 1; abel
          _ ≤ ‖-(x - c)‖ + ‖x - c'‖ := norm_add_le _ _
          _ = ‖x - c‖ + ‖x - c'‖ := by rw [norm_neg]
      linarith
    have hsub : (⋃ c ∈ (U : Set (E d)), Metric.ball c r₀) ⊆ Metric.closedBall (0 : E d) (R + r₀) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨c, hc, hx_ball⟩ := hx
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hx_ball
      calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
        _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ r₀ + R := add_le_add hx_ball.le (hU_ball c hc)
        _ = R + r₀ := add_comm _ _
    have hvol_union : (volume : Measure (E d)) (⋃ c ∈ (U : Set (E d)), Metric.ball c r₀) =
        ∑ c ∈ U, volume (Metric.ball c r₀) :=
      measure_biUnion_finset hdisj fun _ _ => measurableSet_ball
    have hvol_le := measure_mono (μ := (volume : Measure (E d))) hsub
    rw [hvol_union] at hvol_le
    simp_rw [Measure.addHaar_ball volume _ hr₀.le, hfinrank] at hvol_le
    rw [Measure.addHaar_closedBall volume (0 : E d) (by linarith), hfinrank,
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_le
    have hcoeff_le : (U.card : ℝ≥0∞) * ENNReal.ofReal (r₀ ^ d) ≤ ENNReal.ofReal ((R + r₀) ^ d) :=
      hcancel_vol _ _ hvol_le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcoeff_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcoeff_le
    have hdiv : (U.card : ℝ) ≤ ((R + r₀) / r₀) ^ d := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact hreal
    exact_mod_cast (hdiv.trans (Nat.le_ceil _))
  have hB1 : 1 ≤ B_max := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have h1 : (1 : ℝ) ≤ ((R + r₀) / r₀) ^ d := one_le_pow₀ (by rw [one_le_div hr₀]; linarith)
    have hceil : ((R + r₀) / r₀) ^ d ≤ (B_max : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hceil; linarith)
  have hS_ne : (Finset.filter (fun k => ∃ U : Finset (E d), IsPack U ∧ U.card = k)
      (Finset.range (B_max + 1))).Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨{0}, ⟨?_, ?_⟩, rfl⟩⟩⟩
    · intro c hc; simp only [Finset.mem_singleton] at hc; subst hc; simpa using hR.le
    · intro c hc c' hc' hne; simp only [Finset.mem_singleton] at hc hc'; exact absurd (hc.trans hc'.symm) hne
  let M : ℕ := (Finset.filter (fun k => ∃ U : Finset (E d), IsPack U ∧ U.card = k)
      (Finset.range (B_max + 1))).max' hS_ne
  have hM_mem := Finset.max'_mem _ hS_ne
  obtain ⟨U, hU_pack, hU_card⟩ := (Finset.mem_filter.mp hM_mem).2
  have hM_pos : 0 < M := by
    have h1_mem : 1 ∈ Finset.filter (fun k => ∃ U : Finset (E d), IsPack U ∧ U.card = k)
        (Finset.range (B_max + 1)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨{0}, ⟨?_, ?_⟩, rfl⟩⟩
      · intro c hc; simp only [Finset.mem_singleton] at hc; subst hc; simpa using hR.le
      · intro c hc c' hc' hne; simp only [Finset.mem_singleton] at hc hc'; exact absurd (hc.trans hc'.symm) hne
    have h1_le := Finset.le_max' _ 1 h1_mem
    omega
  have hcover : Metric.closedBall (0 : E d) R ⊆ ⋃ c ∈ (U : Set (E d)), Metric.closedBall c (2 * r₀) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    by_contra hnot
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm, not_exists, not_le] at hnot
    have hw_not_U : w ∉ U := by
      intro hwU; have := hnot w hwU; rw [sub_self, norm_zero] at this; linarith
    let U' : Finset (E d) := insert w U
    have hU'_pack : IsPack U' := by
      refine ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
      · rcases Finset.mem_insert.mp hc with rfl | hcU
        · exact hw
        · exact hU_pack.1 c hcU
      · rcases Finset.mem_insert.mp hc with rfl | hcU <;> rcases Finset.mem_insert.mp hc' with rfl | hc'U
        · exact absurd rfl hne
        · exact (hnot c' hc'U).le
        · rw [norm_sub_rev]; exact (hnot c hcU).le
        · exact hU_pack.2 c hcU c' hc'U hne
    have hU'_card : U'.card = M + 1 := by rw [Finset.card_insert_of_notMem hw_not_U, hU_card]
    have hM1_le_B : M + 1 ≤ B_max := hU'_card ▸ hcard_le U' hU'_pack
    have hM1_mem : M + 1 ∈ Finset.filter (fun k => ∃ U : Finset (E d), IsPack U ∧ U.card = k)
        (Finset.range (B_max + 1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨U', hU'_pack, hU'_card⟩⟩
    have hle := Finset.le_max' _ (M + 1) hM1_mem
    omega
  have hvol_cov : (volume : Measure (E d)) (Metric.closedBall (0 : E d) R) ≤
      ∑ c ∈ U, volume (Metric.closedBall c (2 * r₀)) :=
    (measure_mono hcover).trans (measure_biUnion_finset_le U fun c => Metric.closedBall c (2 * r₀))
  simp_rw [Measure.addHaar_closedBall volume _ (by positivity : 0 ≤ 2 * r₀), hfinrank] at hvol_cov
  rw [Measure.addHaar_closedBall volume (0 : E d) hR.le, hfinrank,
      Finset.sum_const, hU_card, nsmul_eq_mul, ← mul_assoc] at hvol_cov
  have hcoeff := hcancel_vol _ _ hvol_cov
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcoeff
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcoeff
  have hM_ge : (R / (2 * r₀)) ^ d ≤ (M : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith [mul_comm ((2 * r₀) ^ d) (M : ℝ)]
  let e : U ≃ Fin M := U.equivFinOfCardEq hU_card
  let c : Fin M → E d := fun j => (e.symm j).1
  refine ⟨M, c, hM_pos, hM_ge, fun j => hU_pack.1 _ (e.symm j).2, fun i j hij => ?_⟩
  refine hU_pack.2 _ (e.symm i).2 _ (e.symm j).2 fun heq => hij ?_
  exact e.symm.injective (Subtype.ext heq)

lemma as_sq (x y : E d) : ‖x - y‖^2 = sqL2Dist d x.ofLp y.ofLp := by
  simp [EuclideanSpace.norm_sq_eq, sqL2Dist, Real.norm_eq_abs]

lemma packed_card (hd' : 0 < d) :
    ∃ (m : ℕ) (c : Fin m → Ball d), (32 : ℝ)^d ≤ m ∧
      ∀ a : Vec d, ∀ i j, sqL2Dist d a (c i).val < 1 / 4096 →
        sqL2Dist d a (c j).val < 1 / 4096 → i = j := by
  obtain ⟨m,c,_,hm,hb,hs⟩ := exists_euclidean_packing hd' (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1/64)
  have hball (i : Fin m) : ∑ j, (c i j)^2 ≤ 1 := by
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
  refine ⟨m,fun i => ⟨(c i).ofLp,hball i⟩,le_trans ?_ hm,?_⟩
  · norm_num
  · intro a i j hi hj
    by_contra he
    let u : E d := WithLp.toLp 2 a
    have h1 : ‖u - c i‖ < 1 / 64 := by
      have hh : ‖u - c i‖^2 < 1 / 4096 := by rw [as_sq]; exact hi
      nlinarith
    have h2 : ‖u - c j‖ < 1 / 64 := by
      have hh : ‖u - c j‖^2 < 1 / 4096 := by rw [as_sq]; exact hj
      nlinarith
    linarith [hs he, norm_sub_le_norm_sub_add_norm_sub (c i) u (c j), norm_sub_rev u (c i)]

lemma packed (hn : 160 ≤ n) (hd : Real.log n ≤ (d : ℝ)) :
    ∃ (m : ℕ) (c : Fin m → Ball d), 12 * (n : ℝ) ≤ m ∧
      ∀ a : Vec d, ∀ i j, sqL2Dist d a (c i).val < 1 / 4096 →
        sqL2Dist d a (c j).val < 1 / 4096 → i = j := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hd' : 0 < d := Nat.cast_pos.mp ((Real.log_pos hn').trans_le hd)
  obtain ⟨m,c,hm,hs⟩ := packed_card hd'
  refine ⟨m,c,le_trans ?_ hm,hs⟩
  · have hn0 := show 0 < (n : ℝ) by linarith
    have hex : (n : ℝ) ≤ Real.exp d := (Real.log_le_iff_le_exp hn0).mp hd
    have h2 := pow_le_pow_left₀ hn0.le hex 2
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * d = (d : ℝ)*2 by push_cast; ring,
        Real.exp_natCast_mul] at h2
    refine le_trans (b := (n : ℝ)^2) (by nlinarith [show (160 : ℝ) ≤ n by exact_mod_cast hn])
      (h2.trans (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _))
    rw [show (2 : ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

variable {X Y : Type*} [Fintype X] [Fintype Y]

def center (p f : X → ℝ) := (∑ x, p x * f x) / ∑ x, p x

lemma centered (p f : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    ∑ x, p x * (f x - center p f) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, center]
  by_cases h : ∑ x, p x = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp h
    simp [show ∀ x, p x = 0 from fun x => hz x (Finset.mem_univ _)]
  field_simp
  ring

lemma zero_product (p : Fin n → X → ℝ) (i : Fin n) (f : X → ℝ)
    (hf : ∑ x, p i x * f x = 0) :
    ∑ z : Fin n → X, (∏ j, p j (z j)) * f (z i) = 0 := by
  let q := fun (j : Fin n) (x : X) => if j = i then p j x * f x else p j x
  have he (z : Fin n → X) : (∏ j, p j (z j)) * f (z i) = ∏ j, q j (z j) := by
    rw [← Finset.mul_prod_erase _ (fun j => p j (z j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => q j (z j)) (Finset.mem_univ i)]
    have hr : ∏ j ∈ Finset.univ.erase i, q j (z j) =
        ∏ j ∈ Finset.univ.erase i, p j (z j) :=
      Finset.prod_congr rfl fun j hj => by simp [q, Finset.ne_of_mem_erase hj]
    rw [hr]
    simp [q]
    ring
  simp_rw [he]
  rw [← Fintype.prod_sum q]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [q] using hf)

lemma cross_zero (p : Fin n → X → ℝ) (i j : Fin n) (h : i ≠ j) (f g : X → ℝ)
    (hf : ∑ x, p i x * f x = 0) :
    ∑ z : Fin n → X, (∏ k, p k (z k)) * (f (z i) * g (z j)) = 0 := by
  let q := fun (k : Fin n) (x : X) => if k = j then p k x * g x else p k x
  have he (z : Fin n → X) : (∏ k, p k (z k)) * g (z j) = ∏ k, q k (z k) := by
    rw [← Finset.mul_prod_erase _ (fun k => p k (z k)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun k => q k (z k)) (Finset.mem_univ j)]
    have hr : ∏ k ∈ Finset.univ.erase j, q k (z k) =
        ∏ k ∈ Finset.univ.erase j, p k (z k) :=
      Finset.prod_congr rfl fun k hk => by simp [q, Finset.ne_of_mem_erase hk]
    rw [hr]
    simp [q]
    ring
  refine Eq.trans ?_ (zero_product q i f (by simpa [q,h] using hf))
  exact Finset.sum_congr rfl fun z _ => by rw [← he]; ring

lemma tensor (p : Fin n → X → ℝ) (hp : ∀ i x, 0 ≤ p i x) (f : X → ℝ) (a : ℝ) :
    ∑ i, ∑ z : Fin n → X, (∏ j, p j (z j)) * (center (p i) f - f (z i))^2 ≤
    ∑ z : Fin n → X, (∏ j, p j (z j)) * (a - ∑ i, f (z i))^2 := by
  let r := fun i x => f x - center (p i) f
  let w := fun z : Fin n → X => ∏ i, p i (z i)
  let b := a - ∑ i, center (p i) f
  have h0 (i : Fin n) : ∑ x, p i x * r i x = 0 := centered _ _ (hp i)
  have he (z : Fin n → X) : a - ∑ i, f (z i) = b - ∑ i, r i (z i) := by
    simp [r,b, Finset.sum_sub_distrib]
  have h1 : ∑ z, w z * (∑ i, r i (z i)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => zero_product p i (r i) (h0 i)
  have h2 : ∑ z, w z * (∑ i, r i (z i))^2 =
      ∑ i, ∑ z, w z * (center (p i) f - f (z i))^2 := by
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun z _ => by dsimp [r]; ring
    · exact fun j _ hj => cross_zero p i j hj.symm (r i) (r j) (h0 i)
    · simp
  change _ ≤ ∑ z, w z * (a - ∑ i, f (z i))^2
  rw [← h2]
  simp_rw [he, show ∀ y : ℝ, (b-y)^2 = y^2 - 2*b*y + b^2 by intro; ring,
    mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hh : ∑ z, w z * (2*b*∑ i, r i (z i)) = 0 := by
    simp_rw [mul_left_comm (w _) (2*b), ← Finset.mul_sum, h1,mul_zero]
  rw [hh,sub_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun z _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hp _ _) (sq_nonneg _))

def conditional (p : X → ℝ) (f : X → Vec d) (k : Fin d) : ℝ :=
  center p (fun x => f x k)

lemma vector_tensor (p : Fin n → X → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (f : X → Vec d) (a : Vec d) :
    ∑ i, ∑ z : Fin n → X, (∏ j, p j (z j)) * sqL2Dist d (conditional (p i) f) (f (z i)) ≤
    ∑ z : Fin n → X, (∏ j, p j (z j)) * sqL2Dist d a (fun k => ∑ i, f (z i) k) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun k _ => tensor p hp (fun x => f x k) (a k)
  simp only [sqL2Dist,conditional, Finset.mul_sum]
  rw [Finset.sum_comm] at hh
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin d)) (t := Finset.univ (α := Fin n → X))] at hh
  exact hh

def avg (p : PMF X) (f : X → ℝ) := ∑ x, pmfReal p x * f x

lemma avg_mono (p : PMF X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg p f ≤ avg p g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (pmfReal_nonneg _ _)

lemma avg_comm (p : PMF X) (q : PMF Y) (f : X → Y → ℝ) :
    avg p (fun x => avg q (f x)) = avg q (fun y => avg p (fun x => f x y)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

lemma avg_sum (p : PMF X) (f : Fin n → X → ℝ) :
    avg p (fun x => ∑ i, f i x) = ∑ i, avg p (f i) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma avg_pi (p : Fin n → PMF X) (i : Fin n) (f : X → ℝ) :
    avg (pmfPi p) (fun z => f (z i)) = avg (p i) f := by
  simp only [avg, pmfPi_real_apply]
  exact sum_prod_eval _ (fun j => pmfReal_sum_one (p j)) i f

lemma avg_map (p : PMF X) (g : X → Y) (f : Y → ℝ) :
    avg (p.map g) f = avg p (fun x => f (g x)) := by
  classical
  have h (y : Y) : pmfReal (p.map g) y = ∑ x, if y = g x then pmfReal p x else 0 := by
    unfold pmfReal
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
      split_ifs <;> simp [p.apply_ne_top x])]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  unfold avg
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

def bayes (π : PMF X) (K : Fin n → X → PMF Y) (f : X → Vec d) (i : Fin n) (y : Y) :=
  conditional (fun x => pmfReal π x * pmfReal (K i x) y) f

lemma product_risk (π : PMF X) (K : Fin n → X → PMF Y) (f : X → Vec d)
    (A : (Fin n → Y) → Vec d) :
    (∑ i, avg π fun x => avg (K i x) fun y => sqL2Dist d (bayes π K f i y) (f x)) ≤
    avg (pmfPi fun _ : Fin n => π) fun z => avg (pmfPi fun i => K i (z i)) fun y =>
      sqL2Dist d (A y) (fun k => ∑ i, f (z i) k) := by
  let L := fun i x y => sqL2Dist d (bayes π K f i y) (f x)
  let prior := pmfPi fun _ : Fin n => π
  let obs := fun z : Fin n → X => pmfPi fun i => K i (z i)
  have he (i : Fin n) : (avg π fun x => avg (K i x) (L i x)) =
      avg prior fun z => avg (obs z) fun y => L i (z i) (y i) := by
    rw [← avg_pi (fun _ : Fin n => π) i (fun x => avg (K i x) (L i x))]
    exact congrArg (avg prior) (funext fun z => (avg_pi (fun j => K j (z j)) i (L i (z i))).symm)
  change (∑ i, avg π fun x => avg (K i x) (L i x)) ≤ _
  simp_rw [he]
  have ht (y : Fin n → Y) := vector_tensor
    (fun i x => pmfReal π x * pmfReal (K i x) (y i))
    (fun i x => mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _)) f (A y)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun y _ => ht y
  simp only [avg, prior, obs, pmfPi_real_apply, Finset.mul_sum, ← mul_assoc,
    ← Finset.prod_mul_distrib, L, bayes]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n → X)) (t := Finset.univ (α := Fin n → Y))]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin n → X)) (t := Finset.univ (α := Fin n → Y))]
  rw [Finset.sum_comm]
  exact hs

lemma avg_const (p : PMF X) (a : ℝ) : avg p (fun _ => a) = a := by
  rw [avg, ← Finset.sum_mul, pmfReal_sum_one, one_mul]

lemma avg_sub (p : PMF X) (f g : X → ℝ) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by
  simp [avg,mul_sub,Finset.sum_sub_distrib]

lemma avg_scale (p : PMF X) (a : ℝ) (f : X → ℝ) :
    avg p (fun x => a * f x) = a * avg p f := by
  rw [avg,avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {W : Type*} [Fintype W]

lemma decoder_risk {m : ℕ} [NeZero m] (c : Fin m → Vec d)
    (hsep : ∀ a : Vec d, ∀ i j, sqL2Dist d a (c i) < 1 / 4096 →
        sqL2Dist d a (c j) < 1 / 4096 → i = j)
    (coin : PMF W) (K : W → Fin m → PMF Y) (Q : W → PMF Y)
    {G δ : ℝ} (hG : 0 ≤ G) (hm : 4 * G ≤ m) (hδ : δ ≤ 1/4)
    (hdom : ∀ x (T : W → Finset Y),
      avg coin (fun w => ∑ y ∈ T w, pmfReal (K w x) y) ≤
      G * avg coin (fun w => ∑ y ∈ T w, pmfReal (Q w) y) + δ)
    (g : W → Y → Vec d) :
    1 / 8192 ≤ avg coin (fun w => avg (uniformFintypePMF (Fin m)) fun x =>
      avg (K w x) fun y => sqL2Dist d (g w y) (c x)) := by
  classical
  let π := uniformFintypePMF (Fin m)
  let hit := fun w y x => if sqL2Dist d (g w y) (c x) < 1/4096 then (1 : ℝ) else 0
  have hs (w : W) (y : Y) : avg π (hit w y) ≤ 1 / m := by
    by_cases h : ∃ i, sqL2Dist d (g w y) (c i) < 1/4096
    · obtain ⟨i,hi⟩ := h
      rw [avg, Finset.sum_eq_single i]
      · simp only [hit, hi, π, pmfReal_uniformFintypePMF, ↓reduceIte, mul_one, Fintype.card_fin, le_refl]
      · intro j _ hj
        have hn := fun h => hj (hsep _ j i h hi)
        simp only [hit,ite_eq_right hn,mul_zero]
      · simp
    · push Not at h
      have hz : hit w y = fun _ => 0 := by
        funext x; exact ite_eq_right (not_lt.mpr (h x))
      rw [hz,avg_const]
      positivity
  have hq : avg π (fun x => avg coin fun w => avg (Q w) fun y => hit w y x) ≤ 1 / m := by
    rw [avg_comm, ← avg_const coin (1 / m)]
    apply avg_mono
    intro w
    rw [avg_comm, ← avg_const (Q w) (1 / m)]
    exact avg_mono _ (hs w)
  have he (x : Fin m) : avg coin (fun w => avg (K w x) fun y => hit w y x) ≤
      G * avg coin (fun w => avg (Q w) fun y => hit w y x) + δ := by
    simpa [avg,hit,Finset.sum_filter] using hdom x
      (fun w => Finset.univ.filter fun y => sqL2Dist d (g w y) (c x) < 1/4096)
  have hh : avg coin (fun w => avg π fun x => avg (K w x) fun y => hit w y x) ≤ 1/2 := by
    rw [avg_comm]
    refine (avg_mono π he).trans ?_
    have ha (f : Fin m → ℝ) : avg π (fun x => G * f x + δ) = G * avg π f + δ := by
      rw [← avg_scale]
      simp only [avg,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,pmfReal_sum_one,one_mul]
    rw [ha]
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    have hg : G * (1 / (m : ℝ)) ≤ 1/4 := by field_simp; linarith
    linarith [mul_le_mul_of_nonneg_left hq hG]
  have low (w : W) (x : Fin m) (y : Y) :
      1/4096 - 1/4096 * hit w y x ≤ sqL2Dist d (g w y) (c x) := by
    unfold hit
    split
    · simpa [sqL2Dist] using (Finset.sum_nonneg (s := Finset.univ) fun i _ =>
        sq_nonneg (g w y i - c x i))
    next h => simpa using le_of_not_gt h
  refine le_trans ?_ (avg_mono coin fun w => avg_mono π fun x => avg_mono (K w x) (low w x))
  simp_rw [avg_sub, avg_const, avg_scale]
  linarith

lemma avg_joint (p : PMF X) (K : X → PMF Y) (f : X × Y → ℝ) :
    avg (jointPMF p K) f = avg p (fun x => avg (K x) fun y => f (x,y)) := by
  simp only [avg,Fintype.sum_prod_type,pmfReal_jointPMF,Finset.mul_sum,mul_assoc]

variable {M : Type*} [Fintype M] [DecidableEq M]

def unshuffleView (wy : W × (Fin n → Sym (Option M) 1)) :
    W × BoundedMultiset M (n*1) := (wy.1,unpadFromSym (paddedShuffleHist wy.2))

lemma histogram (P : ShuffleProtocol (Ball d) W M n 1) (D : Fin n → Ball d) :
    P.shuffleViewPMF D = (P.paddedJointPMF D).map unshuffleView := by
  have he : (P.paddedShuffleViewPMF D).map (fun wh => (wh.1,unpadFromSym wh.2)) =
      P.shuffleViewPMF D := by
    rw [P.paddedShuffleViewPMF_eq_map,PMF.map_comp]
    have hi : (fun wh : W × Sym (Option M) (n*1) => (wh.1,unpadFromSym wh.2)) ∘
        (fun wh : W × BoundedMultiset M (n*1) => (wh.1,padToSym wh.2)) = id := by
      funext wh
      simp [unpadFromSym_padToSym]
    rw [hi,PMF.map_id]
  rw [← he,ShuffleProtocol.paddedShuffleViewPMF,PMF.map_comp]
  rfl

def scaled (n : ℕ) (μ : Measure (Vec d)) : Vec d := fun j => n * ∫ u, u j ∂μ

lemma risk_bridge (hn : 1 ≤ n) (P : ShuffleProtocol (Ball d) W M n 1)
    (A : W → BoundedMultiset M (n * 1) → Measure (Vec d))
    [∀ w h, IsProbabilityMeasure (A w h)] (D : Fin n → Ball d) :
    ENNReal.ofReal (avg (P.shuffleViewPMF D) (fun wh =>
      sqL2Dist d (scaled n (A wh.1 wh.2)) (target D))) ≤ singleRisk P A D := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold avg singleRisk
  rw [ENNReal.ofReal_sum_of_nonneg (by
    intro wh _
    exact mul_nonneg (pmfReal_nonneg _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro wh _
  let μ := A wh.1 wh.2
  let v : Vec d := fun j => (1 / (n : ℝ)) * target D j
  have he : sqL2Dist d (scaled n μ) (target D) =
      (n : ℝ)^2 * sqL2Dist d (fun j => ∫ u, u j ∂μ) v := by
    unfold sqL2Dist
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [scaled,v]
    field_simp
  change ENNReal.ofReal (pmfReal (P.shuffleViewPMF D) wh * sqL2Dist d (scaled n μ) (target D)) ≤ _
  rw [he, ENNReal.ofReal_mul (pmfReal_nonneg _ _), ENNReal.ofReal_mul (sq_nonneg _),
    pmfReal, ENNReal.ofReal_toReal ((P.shuffleViewPMF D).apply_ne_top _),mul_left_comm]
  gcongr
  exact sqL2Dist_barycenter_le_lintegral μ v

lemma exists_avg_ge (p : PMF X) (f : X → ℝ) {a : ℝ} (ha : a ≤ avg p f) :
    ∃ x, a ≤ f x := by
  have hn : Nonempty X := p.support_nonempty.to_subtype |> Nonempty.map Subtype.val
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨x, ha.trans ((avg_mono p (g := fun _ => f x) fun y =>
    hx y (Finset.mem_univ _)).trans_eq (avg_const p _))⟩

open Classical in
theorem boundary (hn : 160 ≤ n) (hd : Real.log n ≤ (d : ℝ))
    (P : ShuffleProtocol (Ball d) W M n 1)
    (A : W → BoundedMultiset M (n * 1) → Measure (Vec d))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ : ℝ} (hp : P.IsShuffleDP ε δ) (hε : ε ≤ 1) (hδ : δ ≤ 1/4) :
    ∃ D, ENNReal.ofReal ((n : ℝ) / 8192) ≤ singleRisk P A D := by
  obtain ⟨m,c,hm,hsep⟩ := packed hn hd
  have hn' : (160 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : 0 < m := Nat.cast_pos.mp (by linarith : (0 : ℝ) < m)
  let : NeZero m := ⟨hm'.ne'⟩
  let π := uniformFintypePMF (Fin m)
  let f := fun i => (c i).val
  let K := fun (w : W) (i : Fin n) (x : Fin m) => P.paddedRandomizer i w (c x)
  let g := fun wh : W × BoundedMultiset M (n*1) => scaled n (A wh.1 wh.2)
  let B := fun w y => g (unshuffleView (w,y))
  obtain ⟨Q,hdom,_,_⟩ := lemma1_public_coin_domination (by omega : 2 ≤ n) le_rfl P hp
    (fun _ => c ⟨0,hm'⟩)
  let G := Real.exp ε * (Nat.choose (n*1) 1 : ℝ)
  have hg : 4 * G ≤ m := by
    have he : Real.exp ε ≤ 3 := (Real.exp_le_exp.mpr hε).trans (by linarith [Real.exp_one_lt_d9])
    simp only [G,mul_one,Nat.choose_one_right]
    nlinarith
  let cost := fun (i : Fin n) (w : W) => avg π fun x => avg (K w i x) fun y =>
    sqL2Dist d (bayes π (K w) f i y) (f x)
  have hi (i : Fin n) : 1/8192 ≤ avg P.publicCoin (cost i) :=
    decoder_risk f hsep P.publicCoin (fun w => K w i) Q (by unfold G; positivity)
      hg hδ (fun x => hdom i (c x)) (fun w => bayes π (K w) f i)
  let risk := fun z : Fin n → Fin m => avg (P.shuffleViewPMF (c ∘ z)) fun wh =>
    sqL2Dist d (g wh) (target (c ∘ z))
  let prior := pmfPi fun _ : Fin n => π
  have htot : (n : ℝ) / 8192 ≤ avg prior risk := by
    calc
      _ = ∑ _ : Fin n, (1/8192 : ℝ) := by simp; ring
      _ ≤ ∑ i, avg P.publicCoin (cost i) := Finset.sum_le_sum fun i _ => hi i
      _ = avg P.publicCoin (fun w => ∑ i, cost i w) := (avg_sum _ cost).symm
      _ ≤ _ := avg_mono P.publicCoin (fun w => product_risk π (K w) f (B w))
      _ = _ := by
        rw [avg_comm]
        apply congrArg (avg prior)
        funext z
        unfold risk
        rw [histogram, avg_map, ShuffleProtocol.paddedJointPMF, avg_joint]
        rfl
  obtain ⟨z,hz⟩ := exists_avg_ge prior risk htot
  exact ⟨c ∘ z,(ENNReal.ofReal_le_ofReal hz).trans (risk_bridge (by omega) P A _)⟩
end Packing

lemma log_ge_one (hn : 160 ≤ n) : 1 ≤ Real.log n := by
  have hn' : (160 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith : 0 < (n : ℝ))]
  linarith [Real.exp_one_lt_d9]

open Classical in
theorem single_full_range {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    (hn : 160 ≤ n) (hd : Real.log n ≤ (d : ℝ)) (hu : d ≤ n)
    (P : ShuffleProtocol (Ball d) W M n 1)
    (A : W → BoundedMultiset M (n * 1) → Measure (Vec d))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ : ℝ} (hp : P.IsShuffleDP ε δ) (hε : ε ≤ 1) (hδ : δ ≤ 1 / (n : ℝ)^2) :
    ∃ D, ENNReal.ofReal ((n : ℝ) * d / (10000000 * Real.log n)) ≤ singleRisk P A D := by
  have hn' : (160 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_ge_one hn
  have hl' : 0 < Real.log n := by linarith
  have h0 := hp.2.1
  by_cases hs : 400 * (ε + 1 + Real.log n) ≤ d
  · have hδ' : δ ≤ 1 / (8 * (n : ℝ)) :=
      hδ.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
    obtain ⟨D,hD⟩ := single_lower hn (by exact_mod_cast hl.trans hd) hu P A hp hδ' hs
    exact ⟨D,(ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by linarith))).trans hD⟩
  · have hδ' : δ ≤ 1/4 :=
      hδ.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
    obtain ⟨D,hD⟩ := Packing.boundary hn hd P A hp hε hδ'
    refine ⟨D,(ENNReal.ofReal_le_ofReal ?_).trans hD⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left
      (show 8192 * (d : ℝ) ≤ 10000000 * Real.log n by linarith) (Nat.cast_nonneg (α := ℝ) n)]

def gapFactor (n : ℕ) (ε p : ℝ) :=
  Real.sqrt n / Real.log n * (ε / Real.sqrt (10000000 * (264 + 256*p)))

lemma gap_identity (hn : 160 ≤ n) {ε p : ℝ} (he : 0 < ε) (hp : 2 ≤ p) :
    (gapFactor n ε p)^2 * ((d : ℝ) * (264 + 256*p) * Real.log n / ε^2) =
      (n : ℝ) * d / (10000000 * Real.log n) := by
  have hl : 0 < Real.log n := by linarith [log_ge_one hn]
  have hp' : 0 < 264 + 256*p := by linarith
  rw [gapFactor,mul_pow,div_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp

open Classical in
theorem shuffle_gap (hn : 160 ≤ n) (hd : Real.log n ≤ (d : ℝ)) (hu : d ≤ n)
    {ε p : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hp : 2 ≤ p) :
    let δ := (n : ℝ) ^ (-p)
    ∃ (B : ℕ) (v : ℝ≥0), ProbApproxDP (law (d := d) (n := n) B v) HammingAdj ε δ ∧
      ∀ {W M : Type} [Fintype W] [Fintype M] [DecidableEq M]
        (P : ShuffleProtocol (Ball d) W M n 1)
        (A : W → BoundedMultiset M (n * 1) → Measure (Vec d))
        [∀ w h, IsProbabilityMeasure (A w h)], P.IsShuffleDP ε δ →
        ∃ D, ∀ X : Fin n → Ball d,
          ENNReal.ofReal ((gapFactor n ε p)^2) * sumRisk B v X ≤ singleRisk P A D := by
  intro δ
  have hn' : (160 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hδ : δ ≤ 1 / (n : ℝ)^2 := by
    unfold δ
    rw [Real.rpow_neg hn0.le,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n) hp)
  have hδ0 : 0 < δ := by unfold δ; positivity
  have hδ1 : δ < 1 := hδ.trans_lt ((div_lt_one (by positivity)).mpr (by nlinarith))
  obtain ⟨B,v,hB,hv⟩ := multi_upper (by omega : 1 ≤ n) hu he he' hδ0 hδ1
  refine ⟨B,v,hB,?_⟩
  intro W M _ _ _ P A _ hP
  obtain ⟨D,hD⟩ := single_full_range hn hd hu P A hP he' hδ
  refine ⟨D,fun X => le_trans ?_ hD⟩
  rw [← gap_identity hn he hp,ENNReal.ofReal_mul (sq_nonneg _)]
  refine mul_le_mul_right ((hv X).trans (ENNReal.ofReal_le_ofReal ?_)) _
  have hlog : Real.log (2 / δ) = Real.log 2 + p * Real.log n := by
    rw [Real.log_div (by norm_num) hδ0.ne']
    unfold δ
    rw [Real.log_rpow hn0]
    ring
  rw [hlog]
  have hh : 8 * ε^2 + 256 * Real.log 2 ≤ 264 * Real.log n := by
    nlinarith [log_ge_one hn,log_two_le_one]
  rw [mul_assoc (d : ℝ) (264 + 256*p), mul_div_assoc (d : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  field_simp
  linarith

section SpecAuditWitnesses

def firstBit (x : Ball 60) : Bool := decide (0 ≤ x.val 0)

def rrBall (n : ℕ) : ShuffleProtocol (Ball 60) Unit Bool n 1 :=
  ⟨PMF.pure (), fun i w x => (rrOneMsgShuffleProtocol n 1).randomizer i w (firstBit x)⟩

open Classical in
lemma rrBall_private (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : (rrBall n).IsShuffleDP 1 δ := by
  let _ : MeasurableSpace (Unit × BoundedMultiset Bool (n*1)) := ⊤
  have hp := witness_rr_1msg_shuffleProtocol_isShuffleDP n (by norm_num : (0 : ℝ) ≤ 1)
  refine ⟨fun _ => inferInstance,by norm_num,hδ,fun D E ha =>
    hp.2.2.2.mono le_rfl hδ (firstBit ∘ D) (firstBit ∘ E) ?_⟩
  unfold HammingAdj HammingDist hammingDist at *
  refine le_trans (Finset.card_le_card ?_) ha
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e =>
    (Finset.mem_filter.mp hi).2 (congrArg firstBit e)⟩

def rrAnalyze (n : ℕ) (_ : Unit) (h : BoundedMultiset Bool (n*1)) : Measure (Vec 60) :=
  Measure.dirac (fun j => if j = 0 then (2 * (h.val.count true : ℝ) / n - 1) else 0)

instance (n : ℕ) (w : Unit) (h : BoundedMultiset Bool (n*1)) :
    IsProbabilityMeasure (rrAnalyze n w h) := by unfold rrAnalyze; infer_instance

open Classical in
theorem boundary_witness :
    let N : ℕ := 2^60
    let δ := (N : ℝ)^(-(2 : ℝ))
    (4 : ℝ) < (gapFactor N 1 2)^2 ∧
    ∃ (B : ℕ) (v : ℝ≥0), ProbApproxDP (law (d := 60) (n := N) B v) HammingAdj 1 δ ∧
      ∃ D, ∀ X : Fin N → Ball 60, ENNReal.ofReal ((gapFactor N 1 2)^2) * sumRisk B v X ≤
        singleRisk (rrBall N) (rrAnalyze N) D := by
  intro N δ
  have hn : Real.log (N : ℝ) ≤ 60 := by
    unfold N
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    linarith [log_two_le_one]
  have hl := log_ge_one (by decide : 160 ≤ N)
  have hn0 : 0 < (N : ℝ) := by norm_num [N]
  have hd : Real.log (N : ℝ) ≤ ((60 : ℕ) : ℝ) := by exact_mod_cast hn
  obtain ⟨B,v,hB,hg⟩ := shuffle_gap (by decide : 160 ≤ N) hd (by decide)
    (by norm_num : (0 : ℝ) < 1) le_rfl (le_refl 2)
  refine ⟨?_, B,v,hB,hg (rrBall N) (rrAnalyze N) (rrBall_private N (by positivity))⟩
  have hz : 0 < Real.log N := by linarith
  rw [gapFactor,mul_pow,div_pow,div_pow,Real.sq_sqrt hn0.le,Real.sq_sqrt (by norm_num)]
  field_simp
  have hN : (N : ℝ) = 1152921504606846976 := by norm_num [N]
  nlinarith
end SpecAuditWitnesses


section TranscriptPrivacy

variable {L m : ℕ}

/-- An infinite supply of independent sample laws, indexed by batch number,
coordinate and repetition. Only the first t batches are read in t rounds. -/
abbrev Sources (d m : ℕ) := ℕ → Fin d → Fin m → PMF (StaircaseSample d)

def sourceBatch (P : Sources d m) (t : ℕ) (S : Finset (Fin d)) : PMF (Batch d m) :=
  pmfPiFintype fun i => pmfPi fun k => (P t i k).bind (bit (insert i S))

def execute (L : ℕ) (P : Sources d m) : ∀ t : ℕ, PMF (History d m t)
  | 0 => PMF.pure Fin.elim0
  | t+1 => (execute L P t).bind fun h =>
    (sourceBatch P t (selected L h)).map (fun x => Fin.snoc h x)

lemma execute_iid (hL : 1 ≤ L) (j : Fin L ↪ Fin d) (m t : ℕ) :
    execute L (m := m) (fun _ _ _ => data hL j) t = transcript hL j m t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [execute,transcript,ih]; rfl

lemma pointwise_mix {α β : Type*} (p q : PMF α) (K : α → PMF β) (b : β)
    (h : ∀ x y, K x b ≤ (2 : ℝ≥0∞) * K y b) :
    p.bind K b ≤ 2 * q.bind K b := by
  have hh (x : α) : K x b ≤ 2 * q.bind K b := by
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
    calc
      _ = ∑' y, q y * K x b := by rw [ENNReal.tsum_mul_right,q.tsum_coe,one_mul]
      _ ≤ _ := tsum_le_tsum fun y => by
        rw [mul_left_comm]
        exact mul_le_mul_right (h x y) _
  rw [PMF.bind_apply]
  refine (tsum_le_tsum fun x => mul_le_mul_right (hh x) (p x)).trans ?_
  rw [ENNReal.tsum_mul_right,p.tsum_coe,one_mul]

lemma product_one {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι → ℝ≥0∞} (i : ι)
    (hi : p i ≤ 2 * q i) (hs : ∀ k, k ≠ i → p k = q k) :
    ∏ k, p k ≤ 2 * ∏ k, q k := by
  rw [← Finset.mul_prod_erase _ p (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ q (Finset.mem_univ i),
    Finset.prod_congr (rfl : Finset.univ.erase i = _) (fun k hk =>
      hs k (Finset.ne_of_mem_erase hk)), ← mul_assoc]
  exact mul_le_mul_left hi _

def changes (P Q : Sources d m) (b : ℕ) (i : Fin d) (k : Fin m) :=
  ∀ t j l, t ≠ b ∨ j ≠ i ∨ l ≠ k → P t j l = Q t j l

lemma source_bound {P Q : Sources d m} {b : ℕ} {i : Fin d} {k : Fin m}
    (h : changes P Q b i k) (t : ℕ) (S : Finset (Fin d)) (x : Batch d m) :
    sourceBatch P t S x ≤ (if t = b then 2 else 1) * sourceBatch Q t S x := by
  by_cases ht : t = b
  · rw [ite_eq_left ht]
    unfold sourceBatch
    apply product_one (p := fun j => pmfPi (fun l => (P t j l).bind (bit (insert j S))) (x j))
      (q := fun j => pmfPi (fun l => (Q t j l).bind (bit (insert j S))) (x j)) i
    · rw [pmfPi_apply, pmfPi_apply]
      apply product_one k
      · apply pointwise_mix
        intro u v
        have hp := pureDP_pmf_iff.mp (local_private (insert i S)).2.2 u v trivial (x i k)
        simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using hp
      · intro l hl
        rw [h t i l (Or.inr (Or.inr hl))]
    · intro j hj
      simp_rw [fun l => h t j l (Or.inr (Or.inl hj))]
  · have he : P t = Q t := funext fun j => funext fun l => h t j l (Or.inl ht)
    simp [ht,sourceBatch,he]

lemma snoc_bound {α β γ : Type*} (p q : PMF α) (K R : α → PMF β)
    (f : α → β → γ) {u v : ℝ≥0∞} (hp : ∀ x, p x ≤ u * q x)
    (hk : ∀ x y, K x y ≤ v * R x y) (z : γ) :
    (p.bind fun x => (K x).map (f x)) z ≤
      (u*v) * (q.bind fun x => (R x).map (f x)) z := by
  classical
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  have he : (K x).map (f x) z ≤ v * (R x).map (f x) z := by
    rw [PMF.map_apply,PMF.map_apply,← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun y => by split_ifs <;> simp [hk x y]
  exact (mul_le_mul' (hp x) he).trans_eq (by ring)

lemma execute_bound {P Q : Sources d m} {b : ℕ} {i : Fin d} {k : Fin m}
    (h : changes P Q b i k) (t : ℕ) (z : History d m t) :
    execute L P t z ≤ (if b < t then 2 else 1) * execute L Q t z := by
  induction t with
  | zero => rw [ite_eq_right (Nat.not_lt_zero b),one_mul]; exact le_rfl
  | succ t ih =>
    rw [execute, execute]
    have he : (if b < t+1 then (2 : ℝ≥0∞) else 1) =
        (if b < t then 2 else 1) * (if t = b then 2 else 1) := by
      split_ifs <;> first | omega | simp
    rw [he]
    exact snoc_bound _ _ (fun h => sourceBatch P t (selected L h))
      (fun h => sourceBatch Q t (selected L h)) (fun h x => Fin.snoc h x) ih
      (fun _ => source_bound h t _) z

theorem transcript_private (L d m t : ℕ) :
    ProbPureDP (fun P : Sources d m => (execute L P t).toMeasure)
      (fun P Q => ∃ b i k, changes P Q b i k) (Real.log 2) := by
  refine ⟨fun _ => inferInstance,Real.log_nonneg (by norm_num),pureDP_pmf_iff.mpr ?_⟩
  rintro P Q ⟨b,i,k,h⟩ z
  refine (execute_bound h t z).trans ?_
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  gcongr
  split <;> norm_num

end TranscriptPrivacy

open Filter Asymptotics

/-- At every fixed positive budget and fixed polynomial delta exponent, the proved
RMSE multiplier eventually exceeds any specified positive constant. -/
theorem gap_unbounded {ε p C : ℝ} (he : 0 < ε) (hp : 2 ≤ p) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C < gapFactor n ε p := by
  let a := ε / Real.sqrt (10000000 * (264 + 256*p))
  have ha : 0 < a := by
    have : 0 < 264 + 256*p := by linarith
    unfold a
    positivity
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def
    (by positivity : 0 < a / (2*C))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht, eventually_ge_atTop 160] with n hn hn'
  have hl : 0 < Real.log n := by linarith [log_ge_one hn']
  simp only [Real.norm_eq_abs, abs_of_pos hl, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  change C < Real.sqrt n / Real.log n * a
  rw [div_mul_eq_mul_div,lt_div_iff₀ hl]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hn
  nlinarith

/-- Compare the sample sizes from the two lower bounds and the constructive
staircase upper bound. The factor C can be arbitrarily large for each fixed r. -/
theorem staircase_hierarchy {r : ℕ} (hr : 1 ≤ r) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ d : ℕ in atTop, 4 * (r+1) ≤ d ∧
      C * ((r : ℝ)+1) * d * repetitions (r+1) d <
        min ((64/25 : ℝ) * ((r : ℝ)+1)^2 * (Nat.choose (d - (r-1)) 2 : ℝ))
          (4 * ((r : ℝ)+1)^2 / (3*r) * (Nat.choose (d - (r-1)) 2 : ℝ)) := by
  let L : ℝ := ((r+1 : ℕ) : ℝ)
  have hL : 1 ≤ L := by unfold L; push_cast; simp
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hL' : 0 < L := by linarith
  have he := (((((isLittleO_const_id_atTop (Real.log (3*L))).add
    Real.isLittleO_log_id_atTop).const_mul_left (288*L^2)).add
    (isLittleO_const_id_atTop (1 : ℝ))).const_mul_left (C*L)).def
      (show (0 : ℝ) < 1/32 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_ge_atTop (4*(r+1))]
    with d h dlarge
  refine ⟨dlarge,?_⟩
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hd' : 0 < (d : ℝ) := by linarith
  have hlog : 0 ≤ Real.log (3*L*d) := Real.log_nonneg (by nlinarith)
  have hrep : (repetitions (r+1) d : ℝ) < 288 * L^2 * Real.log (3*L*d) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [Real.log_mul (by positivity) hd'.ne'] at hrep
  simp only [id_eq, Real.norm_eq_abs, Nat.abs_cast] at h
  have hsmall := (mul_lt_mul_of_pos_left hrep (show 0 < C*L by positivity)).trans_le
    ((le_abs_self _).trans h)
  have hu : C * ((r : ℝ)+1) * d * repetitions (r+1) d < (d : ℝ)^2/32 := by
    simp only [L,Nat.cast_add,Nat.cast_one] at hsmall
    linarith [mul_lt_mul_of_pos_right hsmall hd']
  have hb : (d : ℝ)^2 / 8 ≤ Nat.choose (d - (r-1)) 2 := by
    let k := d - (r-1)
    have h1 : (d : ℝ) ≤ 2 * k := by exact_mod_cast (show d ≤ 2*k by unfold k; omega)
    have h2 : (d : ℝ) ≤ 2 * ((k-1 : ℕ) : ℝ) := by
      exact_mod_cast (show d ≤ 2*(k-1) by unfold k; omega)
    have hm : 2 * (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k-1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.two_mul_choose_two k
    change (d : ℝ)^2 / 8 ≤ Nat.choose k 2
    nlinarith [mul_le_mul h1 h2 hd'.le (by positivity)]
  have hs : (d : ℝ)^2 / 32 ≤ (1/2 : ℝ) * Nat.choose (d - (r-1)) 2 := by linarith [sq_nonneg (d : ℝ)]
  refine hu.trans_le (hs.trans (le_min ?_ ?_))
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by positivity)]; nlinarith) (by positivity)

namespace Blocks
open Classical
variable {b g t m : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- Average success in a disjoint test after changing a block of records. -/
lemma test {Q : (Fin n → Ball d) → Measure Y} {ε δ : ℝ}
    (hp : ProbApproxDP Q HammingAdj ε δ)
    (x : Fin m → Fin n → Ball d) (z : Fin n → Ball d)
    (hd : ∀ i, HammingDist (x i) z ≤ t)
    (E : Fin m → Set Y) (hm : ∀ i, MeasurableSet (E i))
    (hs : Pairwise fun i j => Disjoint (E i) (E j))
    (hsize : 4 * Real.exp (t * ε) ≤ m)
    (herr : (∑ j ∈ Finset.range t, Real.exp (j * ε)) * δ ≤ 1/4) :
    (m : ℝ)/2 ≤ ∑ i, (Q (x i)).real (E i)ᶜ := by
  have := hp.1
  have h (i : Fin m) : (Q (x i)).real (E i) ≤
      Real.exp (t * ε) * (Q z).real (E i) + 1/4 := by
    have H := hp.2.2.2.group_privacy_hamming hp.2.2.1 t _ _ (hd i) _ (hm i)
    have H' := ENNReal.toReal_mono (by finiteness) H
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal
        (mul_nonneg (by positivity) hp.2.2.1)] at H'
    exact H'.trans (add_le_add le_rfl herr)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← measureReal_iUnion_fintype hs hm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have htot := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    probReal_add_probReal_compl (μ := Q (x i)) (hm i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at htot
  linarith [mul_le_mul_of_nonneg_left (measureReal_le_one (μ := Q z) (s := ⋃ i, E i))
    (Real.exp_pos (t * ε)).le]

/-- Resampling one symbol preserves the uniform law on words. -/
lemma resample (i : Fin g) (f : (Fin g → Fin m) → ℝ) :
    ∑ w : Fin g → Fin m, ∑ a : Fin m, f (Function.update w i a) =
      (m : ℝ) * ∑ w, f w := by
  let swap : ((Fin g → Fin m) × Fin m) → ((Fin g → Fin m) × Fin m) :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have hi : Function.Involutive swap := by
    intro p
    simp [swap]
  have h := Equiv.sum_comp hi.toPerm (fun p => f p.1)
  simp only [Fintype.sum_prod_type, Function.Involutive.coe_toPerm, swap] at h
  simpa [Finset.mul_sum] using h

def liftPoint (e : Fin g × Fin b ↪ Fin d) (i : Fin g) (c : Ball b) : Ball d :=
  let f : Fin b → Fin d := fun j => e (i,j)
  have hf : Function.Injective f := fun _ _ h => (Prod.mk.inj (e.injective h)).2
  ⟨Function.extend f c.val 0, by
    refine le_trans (le_of_eq (Fintype.sum_of_injective f hf
      (fun j => (c.val j)^2) (fun k => (Function.extend f c.val 0 k)^2) ?_ ?_).symm) c.property
    · intro k hk
      rw [Function.extend_apply' _ _ _ hk]; simp
    · intro j
      rw [hf.extend_apply]⟩

lemma readPoint (e : Fin g × Fin b ↪ Fin d) (i l : Fin g) (c : Ball b) (j : Fin b) :
    (liftPoint e i c).val (e (l,j)) = if i = l then c.val j else 0 := by
  let f : Fin b → Fin d := fun j => e (i,j)
  have hf : Function.Injective f := fun _ _ h => (Prod.mk.inj (e.injective h)).2
  change Function.extend f c.val 0 (e (l,j)) = _
  split
  · subst l; exact hf.extend_apply _ _ _
  · rename_i h
    exact Function.extend_apply' _ _ _ fun ⟨_,hk⟩ => h (Prod.mk.inj (e.injective hk)).1

def zeroPoint (d : ℕ) : Ball d := ⟨0, by simp⟩

def db (e : Fin g × Fin b ↪ Fin d) (r : Fin g × Fin t ↪ Fin n)
    (c : Fin m → Ball b) (w : Fin g → Fin m) :=
  Function.extend r (fun p => liftPoint e p.1 (c (w p.1))) (fun _ => zeroPoint d)

lemma readDB (e : Fin g × Fin b ↪ Fin d) (r : Fin g × Fin t ↪ Fin n)
    (c : Fin m → Ball b) (w : Fin g → Fin m) (i : Fin g) (j : Fin b) :
    target (db e r c w) (e (i,j)) = t * (c (w i)).val j := by
  unfold target
  rw [← Fintype.sum_of_injective r r.injective
    (fun p => (liftPoint e p.1 (c (w p.1))).val (e (i,j))) _
    (by intro k hk; unfold db; rw [Function.extend_apply' _ _ _ hk]; rfl)
    (by intro p; unfold db; rw [r.injective.extend_apply])]
  simp [Fintype.sum_prod_type, readPoint]

lemma edit (e : Fin g × Fin b ↪ Fin d) (r : Fin g × Fin t ↪ Fin n)
    (c : Fin m → Ball b) (w : Fin g → Fin m) (i : Fin g) (a : Fin m) :
    HammingDist (db e r c (Function.update w i a)) (db e r c w) ≤ t := by
  unfold HammingDist hammingDist
  refine le_trans (Finset.card_le_card (t := Finset.univ.image (fun j : Fin t => r (i,j))) ?_)
    (Finset.card_image_le.trans (by simp))
  intro k hk
  have hn := (Finset.mem_filter.mp hk).2
  unfold db at hn
  by_cases h : k ∈ Set.range r
  · obtain ⟨⟨l,j⟩,rfl⟩ := h
    rw [r.injective.extend_apply, r.injective.extend_apply] at hn
    by_cases hli : l = i
    · subst l; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _,rfl⟩
    · simp [hli] at hn
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h] at hn
    exact (hn rfl).elim

lemma many_failures {Q : (Fin n → Ball d) → Measure Y} {ε δ : ℝ}
    (hp : ProbApproxDP Q HammingAdj ε δ)
    (e : Fin g × Fin b ↪ Fin d) (r : Fin g × Fin t ↪ Fin n)
    (c : Fin m → Ball b) (E : Fin g → Fin m → Set Y)
    (hm : ∀ i a, MeasurableSet (E i a))
    (hs : ∀ i, Pairwise fun a a' => Disjoint (E i a) (E i a'))
    (hsize : 4 * Real.exp (t * ε) ≤ m)
    (herr : (∑ j ∈ Finset.range t, Real.exp (j * ε)) * δ ≤ 1/4) :
    ∃ w, (g : ℝ)/2 ≤ ∑ i, (Q (db e r c w)).real (E i (w i))ᶜ := by
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hsize
  have : NeZero m := ⟨(Nat.cast_pos.mp hm0).ne'⟩
  let f := fun (i : Fin g) (w : Fin g → Fin m) => (Q (db e r c w)).real (E i (w i))ᶜ
  have hav (i : Fin g) : ∑ _w : Fin g → Fin m, (1/2 : ℝ) ≤ ∑ w, f i w := by
    apply le_of_mul_le_mul_left _ hm0
    rw [← resample i (f i), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    have H := test hp _ (db e r c w) (edit e r c w i) (E i) (hm i) (hs i) hsize herr
    simpa [f,div_eq_mul_inv] using H
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => hav i
  rw [Finset.sum_comm, Finset.sum_comm (f := f)] at H
  obtain ⟨w,_,hw⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty H
  exact ⟨w,by simpa [div_eq_mul_inv,f] using hw⟩

/-- Orthogonal direct sum of group-privacy tests. The observation can be
the whole transcript, and the decoder need not be unbiased or bounded. -/
theorem direct_sum {Q : (Fin n → Ball d) → Measure Y} {ε δ : ℝ}
    (hp : ProbApproxDP Q HammingAdj ε δ) (A : Y → Vec d) (ha : Measurable A)
    (hg : g * b ≤ d) (hn : g * t ≤ n) (ht : 0 < t)
    (c : Fin m → Ball b)
    (hsep : ∀ a : Vec b, ∀ i j, sqL2Dist b a (c i).val < 1 / 4096 →
        sqL2Dist b a (c j).val < 1 / 4096 → i = j)
    (hsize : 4 * Real.exp (t * ε) ≤ m)
    (herr : (∑ j ∈ Finset.range t, Real.exp (j * ε)) * δ ≤ 1/4) :
    ∃ D, ENNReal.ofReal ((g : ℝ) * t^2 / 8192) ≤
      ∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D := by
  obtain ⟨e⟩ : Nonempty (Fin g × Fin b ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hg)
  obtain ⟨r⟩ : Nonempty (Fin g × Fin t ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let u := fun (i : Fin g) (y : Y) (j : Fin b) => A y (e (i,j)) / t
  let E := fun (i : Fin g) (a : Fin m) => {y | sqL2Dist b (u i y) (c a).val < 1/4096}
  have hm (i a) : MeasurableSet (E i a) := by
    unfold E sqL2Dist u
    exact measurableSet_lt (by fun_prop) measurable_const
  have hs (i) : Pairwise fun a a' => Disjoint (E i a) (E i a') :=
    fun a a' h => Set.disjoint_left.mpr fun y h₁ h₂ => h (hsep (u i y) a a' h₁ h₂)
  obtain ⟨w, hw⟩ := many_failures hp e r c E hm hs hsize herr
  let D := db e r c w
  have := hp.1 D
  let B := fun i => (E i (w i))ᶜ
  let C := (t : ℝ)^2 / 4096
  have hc : 0 ≤ C := by unfold C; positivity
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hpt (y : Y) : ∑ i, (B i).indicator (fun _ => C) y ≤ sqL2Dist d (A y) (target D) := by
    let loss := fun j => (A y j - target D j)^2
    calc
      _ ≤ ∑ i : Fin g, ∑ j : Fin b, loss (e (i,j)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hy : y ∈ B i
        · rw [Set.indicator_of_mem hy]
          have h : 1/4096 ≤ sqL2Dist b (u i y) (c (w i)).val := le_of_not_gt hy
          refine le_trans (b := (t : ℝ)^2 * sqL2Dist b (u i y) (c (w i)).val)
            (by unfold C; linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (t : ℝ))]) ?_
          unfold sqL2Dist
          rw [Finset.mul_sum]
          apply le_of_eq
          apply Finset.sum_congr rfl
          intro j _
          unfold loss D u
          rw [readDB, ← mul_pow, mul_sub, mul_div_cancel₀ _ ht'.ne']
        · rw [Set.indicator_of_notMem hy]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = ∑ j ∈ Finset.univ.map e, loss j := by rw [Finset.sum_map, Fintype.sum_prod_type]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

  have hB (i) : MeasurableSet (B i) := (hm i _).compl
  refine ⟨D, ?_⟩
  calc
    _ ≤ ENNReal.ofReal (C * ∑ i, (Q D).real (B i)) := by
      apply ENNReal.ofReal_le_ofReal
      refine le_trans (b := C * (g/2 : ℝ)) (by unfold C; exact le_of_eq (by ring))
        (mul_le_mul_of_nonneg_left hw hc)
    _ = ∫⁻ y, ∑ i, (B i).indicator (fun _ => ENNReal.ofReal C) y ∂Q D := by
      rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hB i)),
        Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
          mul_nonneg hc measureReal_nonneg)]
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_indicator (hB i), setLIntegral_const, ENNReal.ofReal_mul hc,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := by
      apply lintegral_mono
      intro y
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hpt y))
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => hc) _)]
      apply Finset.sum_le_sum
      intro i _
      by_cases hy : y ∈ B i <;> simp [hy]

end Blocks

section Central
open Classical
variable {Y : Type*} [MeasurableSpace Y] {ε δ : ℝ} {Q : (Fin n → Ball d) → Measure Y}

/-- Each independent block occupies b coordinates and t records. -/
theorem central_blocks (hp : ProbApproxDP Q HammingAdj ε δ)
    (A : Y → Vec d) (ha : Measurable A) {g b t : ℕ}
    (hg : g * b ≤ d) (hn : g * t ≤ n) (hb : 0 < b) (ht : 0 < t)
    (he : (t : ℝ) * ε ≤ b) (hs : (t : ℝ) * Real.exp (t * ε) * δ ≤ 1/4) :
    ∃ D, ENNReal.ofReal ((g : ℝ) * t^2 / 8192) ≤
      ∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D := by
  obtain ⟨m,c,hm,hsep⟩ := Packing.packed_card hb
  refine Blocks.direct_sum hp A ha hg hn ht c hsep (le_trans ?_ hm) ?_
  · calc
      _ ≤ (4 : ℝ)^b * Real.exp b :=
        mul_le_mul (le_self_pow₀ (by norm_num) hb.ne') (Real.exp_le_exp.mpr he)
          (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by
        rw [← mul_one (b : ℝ), Real.exp_natCast_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hp.2.2.1) hs
    calc
      _ ≤ ∑ _j ∈ Finset.range t, Real.exp (t * ε) := by
        apply Finset.sum_le_sum
        intro j hj
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.mem_range.mp hj).le) hp.2.1)
      _ = _ := by simp

/-- At fixed privacy this gives the matching d log n lower bound throughout
log n ≤ d ≤ n. The same proof gives d² below the logarithmic threshold. -/
theorem multi_lower (hn : 160 ≤ n) (hd : 1 ≤ d) (hu : d ≤ n)
    (hp : ProbApproxDP Q HammingAdj ε δ) (he : ε ≤ 1) (hs : δ ≤ 1 / (n : ℝ)^2)
    (A : Y → Vec d) (ha : Measurable A) :
    ∃ D, ENNReal.ofReal ((d : ℝ) * min (d : ℝ) (Real.log n) / 32768) ≤
      ∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D := by
  have hn' : (160 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl := log_ge_one hn
  let b := min d ⌊Real.log n⌋₊
  have hb : 1 ≤ b := le_min hd (Nat.le_floor (by simpa using hl))
  have hbd : b ≤ d := min_le_left _ _
  have hbl : (b : ℝ) ≤ Real.log n :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith))
  have hbl' : min (d : ℝ) (Real.log n) ≤ 2 * b := by
    unfold b
    rw [Nat.cast_min]
    rcases le_total (d : ℝ) (⌊Real.log n⌋₊ : ℝ) with h|h
    · rw [min_eq_left h]; linarith [min_le_left (d : ℝ) (Real.log n), Nat.cast_nonneg (α := ℝ) d]
    · rw [min_eq_right h]
      linarith [min_le_right (d : ℝ) (Real.log n), Nat.lt_floor_add_one (Real.log n),
        show (1 : ℝ) ≤ ⌊Real.log n⌋₊ by exact_mod_cast (hb.trans (min_le_right _ _))]
  have he' : (b : ℝ)*ε ≤ b := mul_le_of_le_one_right (by positivity) he
  have hex : Real.exp (b * ε) ≤ n := (Real.le_log_iff_exp_le hn0).mp (he'.trans hbl)
  have hl' : Real.log n ≤ (n : ℝ)/4 := by
    have H := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 8 by positivity)
    rw [Real.log_div hn0.ne' (by norm_num)] at H
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 8)]
  have hs' : (b : ℝ) * Real.exp (b * ε) * δ ≤ 1/4 := by
    calc
      _ ≤ ((n : ℝ)/4) * n * (1 / (n : ℝ)^2) :=
        mul_le_mul (mul_le_mul (hbl.trans hl') hex (by positivity) (by positivity)) hs
          hp.2.2.1 (by positivity)
      _ = _ := by field_simp
  have hg := Nat.div_mul_le_self d b
  obtain ⟨D,hD⟩ := central_blocks hp A ha hg (hg.trans hu) hb hb he' hs'
  refine ⟨D, (ENNReal.ofReal_le_ofReal ?_).trans hD⟩
  have hd' : (d : ℝ) ≤ 2 * ((d / b : ℕ) : ℝ) * b := by
    have H := Nat.div_add_mod d b
    have H' := Nat.mod_lt d hb
    have H'' := Nat.le_mul_of_pos_right b (Nat.div_pos hbd hb)
    rw [Nat.mul_comm b] at H H''
    exact_mod_cast (show d ≤ 2 * (d / b) * b by rw [mul_assoc]; omega)
  nlinarith only [mul_le_mul hd' hbl' (by positivity) (by positivity)]

theorem zero_budget_lower (hn : 4 ≤ n) (hd : 1 ≤ d)
    (hp : ProbApproxDP Q HammingAdj 0 δ) (hs : δ ≤ 1 / (n : ℝ)^2)
    (A : Y → Vec d) (ha : Measurable A) :
    ∃ D, ENNReal.ofReal ((n : ℝ)^2 / 8192) ≤
      ∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have h : (n : ℝ) * Real.exp (n * 0) * δ ≤ 1/4 := by
    rw [mul_zero,Real.exp_zero,mul_one]
    refine (mul_le_mul_of_nonneg_left hs hn0.le).trans ?_
    field_simp
    linarith
  simpa using central_blocks hp A ha (by simp : 1 * d ≤ d) (by simp : 1 * n ≤ n)
    hd (by omega) (by simp) h

end Central

section Analyzers
open Classical
variable {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M] {k : ℕ}

/-- Analyzer outputs are in mean units, as in singleRisk. -/
def cappedRisk (P : ShuffleProtocol (Ball d) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Vec d)) (D : Fin n → Ball d) :=
  ENNReal.ofReal ((n : ℝ)^2) * ∑ wh : W × BoundedMultiset M (n * k),
    P.shuffleViewPMF D wh * ∫⁻ u, ENNReal.ofReal
      (sqL2Dist d u (fun j => (1 / (n : ℝ)) * target D j)) ∂A wh.1 wh.2

lemma analyzer_reduction (hn : 1 ≤ n) (P : ShuffleProtocol (Ball d) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Vec d))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ : ℝ} (hp : P.IsShuffleDP ε δ) :
    ∃ Q : (Fin n → Ball d) → Measure (Vec d), ProbApproxDP Q HammingAdj ε δ ∧
      ∀ D, (∫⁻ y, ENNReal.ofReal (sqL2Dist d (fun j => n * y j) (target D)) ∂Q D) =
        cappedRisk P A D := by
  let _ : MeasurableSpace (W × BoundedMultiset M (n*k)) := ⊤
  let K := fun wh : W × BoundedMultiset M (n*k) => A wh.1 wh.2
  have hK : Measurable K := measurable_of_countable _
  have hprob (wh) : IsProbabilityMeasure (K wh) := by unfold K; infer_instance
  refine ⟨fun D => (P.shuffleViewPMF D).toMeasure.bind K, ⟨?_,hp.2.1,hp.2.2.1,
    hp.2.2.2.postprocess_bind hK⟩, ?_⟩
  · intro D
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    simp
  intro D
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he (y : Vec d) : sqL2Dist d (fun j => n * y j) (target D) =
      (n : ℝ)^2 * sqL2Dist d y (fun j => (1 / (n : ℝ)) * target D j) := by
    unfold sqL2Dist
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  rw [Measure.lintegral_bind hK.aemeasurable (by apply Measurable.aemeasurable; unfold sqL2Dist; fun_prop),
    lintegral_fintype, cappedRisk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro wh _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp_rw [he, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold K
  ring

theorem capped_lower (hn : 160 ≤ n) (hd : 1 ≤ d) (hu : d ≤ n)
    (P : ShuffleProtocol (Ball d) W M n k)
    (A : W → BoundedMultiset M (n * k) → Measure (Vec d))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ : ℝ} (hp : P.IsShuffleDP ε δ) (he : ε ≤ 1) (hs : δ ≤ 1 / (n : ℝ)^2) :
    ∃ D, ENNReal.ofReal ((d : ℝ) * min (d : ℝ) (Real.log n) / 32768) ≤
      cappedRisk P A D := by
  obtain ⟨Q,hQ,h⟩ := analyzer_reduction (by omega) P A hp
  obtain ⟨D,hD⟩ := multi_lower hn hd hu hQ he hs (fun y j => n * y j) (by fun_prop)
  exact ⟨D,hD.trans_eq (h D)⟩

lemma target_sq (D : Fin n → Ball d) : ∑ j, (target D j)^2 ≤ (n : ℝ)^2 := by
  calc
    _ ≤ ∑ j, (n : ℝ) * ∑ i, ((D i).val j)^2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa [target] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin n => (1 : ℝ)) (fun i => (D i).val j)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm, sq]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (D i).property

theorem single_saturation_upper (hn : 1 ≤ n) (d : ℕ) {ε δ : ℝ} (he : 0 ≤ ε) (hs : 0 ≤ δ) :
    (constShuffleProtocol (Ball d) n 1).IsShuffleDP ε δ ∧
      ∀ D, singleRisk (constShuffleProtocol (Ball d) n 1)
        (fun _ _ => Measure.dirac 0) D ≤ ENNReal.ofReal ((n : ℝ)^2) := by
  refine ⟨witness_const_shuffleProtocol_isShuffleDP _ _ _ he hs, fun D => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : sqL2Dist d 0 (fun j => (1 / (n : ℝ)) * target D j) ≤ 1 := by
    simp only [sqL2Dist,Pi.zero_apply,zero_sub,neg_sq,mul_pow,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (target_sq D) (sq_nonneg _)).trans ?_
    field_simp
    exact le_rfl
  unfold singleRisk
  simp_rw [lintegral_dirac]
  have hsum := ((constShuffleProtocol (Ball d) n 1).shuffleViewPMF D).tsum_coe
  rw [tsum_fintype] at hsum
  rw [← Finset.sum_mul, hsum, one_mul]
  exact mul_le_of_le_one_right' ((ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_one)

theorem single_zero_budget (hn : 4 ≤ n) (hd : 1 ≤ d)
    (P : ShuffleProtocol (Ball d) W M n 1)
    (A : W → BoundedMultiset M (n * 1) → Measure (Vec d))
    [∀ w h, IsProbabilityMeasure (A w h)]
    {δ : ℝ} (hp : P.IsShuffleDP 0 δ) (hs : δ ≤ 1 / (n : ℝ)^2) :
    ∃ D, ENNReal.ofReal ((n : ℝ)^2 / 8192) ≤ singleRisk P A D := by
  obtain ⟨Q,hQ,h⟩ := analyzer_reduction (by omega) P A hp
  obtain ⟨D,hD⟩ := zero_budget_lower hn hd hQ hs (fun y j => n * y j) (by fun_prop)
  exact ⟨D,hD.trans_eq (h D)⟩

end Analyzers

/-- The paper's numerical constant follows from Paper14 for up to 266
rounds, for any positive budget. This does not cover unbounded k. -/
theorem blackboard_through_266
    {n k d L : ℕ} {𝒰 ℛ 𝒵 : Type*}
    [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [MeasurableSpace ℛ]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d) (hk1 : 1 ≤ k) (hkL : k ≤ L) (hk : k ≤ 266)
    (prot : 𝒰 → BlackboardProtocol n k (StaircaseSample d) ℛ 𝒵)
    {ε : ℝ} (hε : 0 < ε) (hDP : ∀ u : 𝒰, (prot u).IsPureLDP ε)
    (est : 𝒰 → (Fin k → Fin n → 𝒵) → (Fin d → Bool) → ℝ)
    (hGood_m : ∀ (u : 𝒰) (j : Fin L ↪ Fin d),
      MeasurableSet {z : Fin k → Fin n → 𝒵 | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)})
    (hm : ∀ j : Fin L ↪ Fin d, AEStronglyMeasurable
      (fun u => ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal) μ_U)
    (hacc : ∀ j : Fin L ↪ Fin d,
      (2 / 3 : ℝ) ≤ ∫ u, ((prot u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ) ^ 2)}).toReal ∂μ_U) :
    (L : ℝ)^2 / (1600 * Real.sinh (ε/2)^2) *
      (Nat.choose (d - progTrunc L k (k - 1)) (ceilDiv L k) : ℝ) ≤ n := by
  have H := staircase_blackboard_pure_ldp_lower_bound_public_coins μ_U hL hd hk1 hkL
    prot hε hDP est hGood_m hm hacc
  let C := if k = L then min 1 (2 * Real.exp (-ε)) else min (Real.exp ε) (4 * Real.exp (-ε))
  have hc : 0 < C := by unfold C; split <;> apply lt_min <;> positivity
  have hc' : C ≤ 4 * Real.exp (-ε) := by
    unfold C
    split
    · exact (min_le_right _ _).trans (by linarith [Real.exp_pos (-ε)])
    · exact min_le_right _ _
  have hx : 0 < (Real.exp ε - 1)^2 := sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
  have hs : 0 < Real.sinh (ε/2)^2 := by
    linarith [four_mul_sinh_half_sq_eq ε, mul_pos (Real.exp_pos (-ε)) hx]
  have hk' : (k : ℝ) ≤ 266 := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk1
  have ht : 3 * (k : ℝ) * C * (Real.exp ε - 1)^2 ≤ 8 * (1600 * Real.sinh (ε/2)^2) := by
    have H' := mul_le_mul_of_nonneg_right
      (mul_le_mul hk' hc' hc.le (by norm_num)) hx.le
    linarith [four_mul_sinh_half_sq_eq ε]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) H
  change _ ≤ 8 * (L : ℝ)^2 / (3 * k * C * (Real.exp ε - 1)^2)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (L : ℝ))]

/-- Linear/quadratic split used for the exceptional part of an approximate
channel. The lower floor is on the densities before taking square roots. -/
theorem hellinger_split {u v a b : ℝ} (hu : 1/2 ≤ u) (hv : 1/2 ≤ v)
    (h : u - v = a + b) :
    (Real.sqrt u - Real.sqrt v)^2 ≤ min (|a| + |b|) ((a + b)^2 / 2) ∧
      min (|a| + |b|) ((a + b)^2 / 2) ≤ a^2 + 2 * |b| := by
  have hu' := Real.sq_sqrt (show 0 ≤ u by linarith)
  have hv' := Real.sq_sqrt (show 0 ≤ v by linarith)
  have hx := Real.sqrt_nonneg u
  have hy := Real.sqrt_nonneg v
  constructor
  · apply le_min
    · refine le_trans ?_ (abs_add_le a b)
      rw [← h]
      rcases le_total (Real.sqrt u) (Real.sqrt v) with h'|h'
      · nlinarith [neg_le_abs (u-v)]
      · nlinarith [le_abs_self (u-v)]
    · have hp : 1/2 ≤ Real.sqrt u * Real.sqrt v := by
        have hprod := mul_le_mul hu hv (by norm_num) (by linarith)
        rw [← hu', ← hv', ← mul_pow] at hprod
        nlinarith [mul_nonneg hx hy]
      have ht : 2 ≤ (Real.sqrt u + Real.sqrt v)^2 := by nlinarith
      have he : a+b = (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by nlinarith
      rw [he,mul_pow]
      linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg (Real.sqrt u - Real.sqrt v))]
  · by_cases hb : |b| ≤ 1
    · refine (min_le_right _ _).trans ?_
      nlinarith [sq_nonneg (a-b),sq_abs b,abs_nonneg b]
    · refine (min_le_left _ _).trans ?_
      nlinarith [sq_nonneg (|a|-1),sq_abs a]

namespace Regression

/-- Coordinate zero is the independent response noise. The remaining
coordinates are the standard Gaussian design. -/
def response (θ : Vec d) (σ : ℝ) (z : Vec (d+1)) :=
  (∑ j, θ j * z j.succ) + σ * z 0

def risk (θ : Vec d) (σ : ℝ) (w : Vec d) :=
  ∫ z, (1/2 : ℝ) * ((∑ j, w j * z j.succ) - response θ σ z)^2 ∂noise (d+1) 1

lemma isotropic (a : Vec d) :
    (∫ z, (∑ i, a i * z i)^2 ∂noise d 1) = ∑ i, (a i)^2 := by
  let μ := fun _ : Fin d => gaussianReal 0 1
  let X := fun i : Fin d => fun x : ℝ => a i * id x
  have hX (i) : MemLp (X i) 2 (μ i) := by
    have H : MemLp id 2 (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    exact H.const_mul _
  have hm : (∫ z, ∑ i, X i (z i) ∂Measure.pi μ) = 0 := by
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro i _
      rw [integral_comp_eval (hX i).aestronglyMeasurable]
      change (∫ x, a i * x ∂gaussianReal 0 1) = 0
      rw [integral_const_mul,integral_id_gaussianReal,mul_zero]
    · intro i _
      exact ((measurePreserving_eval μ i).integrable_comp (hX i).aestronglyMeasurable).mpr
        ((hX i).integrable (by norm_num))
  have H := variance_sum_pi hX
  rw [variance_eq_integral (by unfold X; fun_prop)] at H
  simp only [Finset.sum_apply, hm, sub_zero] at H
  have hv (i) : Var[X i; μ i] = (a i)^2 := by
    unfold X μ
    rw [variance_const_mul,variance_id_gaussianReal]
    simp
  simp_rw [hv] at H
  exact H

theorem risk_formula (θ : Vec d) (σ : ℝ) (w : Vec d) :
    risk θ σ w = (σ^2 + sqL2Dist d w θ) / 2 := by
  let a : Vec (d+1) := Fin.cons (-σ) (fun j => w j - θ j)
  have he (z : Vec (d+1)) : (∑ j, w j * z j.succ) - response θ σ z =
      ∑ i, a i * z i := by
    rw [Fin.sum_univ_succ]
    simp [a, response, sub_mul, Finset.sum_sub_distrib]
    ring
  unfold risk
  simp_rw [he]
  rw [integral_const_mul, isotropic, Fin.sum_univ_succ]
  simp [a,sqL2Dist]
  ring

theorem excess (θ : Vec d) (σ : ℝ) (w : Vec d) :
    risk θ σ w - risk θ σ θ = sqL2Dist d w θ / 2 := by
  rw [risk_formula,risk_formula]
  simp [sqL2Dist]
  ring

variable {L : ℕ}

def weight (ρ : ℝ) (j : Fin L ↪ Fin d) : Vec d :=
  Function.extend j (fun a => ρ^a.val) 0

lemma weight_norm (ρ : ℝ) (j : Fin L ↪ Fin d) :
    ∑ i, (weight ρ j i)^2 = ∑ a : Fin L, (ρ^2)^a.val := by
  symm
  apply Fintype.sum_of_injective j j.injective
  · intro i hi
    unfold weight
    rw [Function.extend_apply' _ _ _ hi]
    simp
  · intro a
    unfold weight
    rw [j.injective.extend_apply, pow_right_comm]

theorem weight_bound {ρ : ℝ} (hρ : |ρ| ≤ 1/4) (j : Fin L ↪ Fin d) :
    ∑ i, (weight ρ j i)^2 ≤ 16/15 := by
  rw [weight_norm, Fin.sum_univ_eq_sum_range]
  have hsq : ρ^2 ≤ 1/16 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have h := geom_sum_mul (ρ^2) L
  nlinarith [pow_nonneg (sq_nonneg ρ) L,
    mul_le_mul_of_nonneg_left hsq (show 0 ≤ ∑ i ∈ Finset.range L, (ρ^2)^i by positivity)]

/-- Disjoint success sets when the final index changes after a fixed prefix. -/
theorem last_separation {j j' : Fin (L+1) ↪ Fin d}
    (h : ∀ a : Fin L, j a.castSucc = j' a.castSucc)
    (hne : j (Fin.last L) ≠ j' (Fin.last L)) (ρ σ : ℝ) (w : Vec d) :
    ¬ (risk (weight ρ j) σ w - risk (weight ρ j) σ (weight ρ j) < (ρ^L)^2/4 ∧
       risk (weight ρ j') σ w - risk (weight ρ j') σ (weight ρ j') < (ρ^L)^2/4) := by
  let a := j (Fin.last L)
  let b := j' (Fin.last L)
  have ha : a ∉ Set.range j' := by
    rintro ⟨i,hi⟩
    refine Fin.lastCases ?_ (fun u => ?_) i hi
    · exact fun H => hne H.symm
    · intro H
      exact Fin.castSucc_ne_last u (j.injective ((h u).trans H))
  have hb : b ∉ Set.range j := by
    rintro ⟨i,hi⟩
    refine Fin.lastCases ?_ (fun u => ?_) i hi
    · exact hne
    · intro H
      exact Fin.castSucc_ne_last u (j'.injective ((h u).symm.trans H))
  have hsum (v : Vec d) : (w a - v a)^2 + (w b - v b)^2 ≤ sqL2Dist d w v := by
    have H := Finset.sum_le_univ_sum_of_nonneg (s := {a,b}) (f := fun i => (w i - v i)^2)
      (fun _ => sq_nonneg _)
    simpa [sqL2Dist,show a ≠ b from hne] using H
  have h₁ := hsum (weight ρ j)
  have h₂ := hsum (weight ρ j')
  unfold weight at h₁ h₂
  rw [Function.extend_apply' _ _ _ hb, show a = _ from rfl, j.injective.extend_apply] at h₁
  rw [Function.extend_apply' _ _ _ ha, show b = _ from rfl, j'.injective.extend_apply] at h₂
  rw [excess,excess]
  simp only [Pi.zero_apply,Fin.val_last] at h₁ h₂
  unfold weight
  rintro ⟨h₃,h₄⟩
  nlinarith [sq_nonneg (2*w a - ρ^L),sq_nonneg (2*w b - ρ^L)]

end Regression

namespace Regression

def huber (u : ℝ) := if |u| ≤ 4 then u^2 / 8 else |u| - 2

lemma huber_dual (u p : ℝ) (hp : |p| ≤ 1) : p*u - 2*p^2 ≤ huber u := by
  unfold huber
  split
  · nlinarith [sq_nonneg (u-4*p)]
  · rename_i h
    have H := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (not_le.mp h).le)
    nlinarith [sq_nonneg (|p|-1),sq_abs p, (le_abs_self (p*u)).trans_eq (abs_mul _ _)]

lemma huber_attained (u : ℝ) : ∃ p : ℝ, |p| ≤ 1 ∧ huber u = p*u - 2*p^2 := by
  unfold huber
  split
  · rename_i h
    refine ⟨u/4, ?_, by ring⟩
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  · rcases le_total 0 u with h|h
    · exact ⟨1,by norm_num, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-1,by norm_num, by rw [abs_of_nonpos h]; ring⟩

lemma huber_diff (u v : ℝ) : huber u - huber v ≤ |u-v| := by
  obtain ⟨p,hp,h⟩ := huber_attained u
  calc
    _ ≤ p*(u-v) := by linarith [huber_dual v p hp]
    _ ≤ _ := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hp)

open scoped InnerProductSpace

def weighted (x : Packing.E d) (y : ℝ) (w : Packing.E d) :=
  (1 / (2 * max (Real.sqrt (2*d)) ‖x‖)) * huber (2 * ⟪w,x⟫_ℝ - y)

theorem weighted_geometry (x : Packing.E d) (y : ℝ) :
    ConvexOn ℝ Set.univ (weighted x y) ∧ LipschitzWith 1 (weighted x y) := by
  let r := max (Real.sqrt (2*d)) ‖x‖
  have hr : 0 ≤ r := (norm_nonneg x).trans (le_max_right _ _)
  have hc : 0 ≤ 1 / (2 * r) := by positivity
  constructor
  · refine ⟨convex_univ, ?_⟩
    intro w _ v _ a b ha hb hab
    obtain ⟨p,hp,hp'⟩ := huber_attained (2 * ⟪a • w + b • v,x⟫_ℝ - y)
    simp only [weighted,smul_eq_mul,hp']
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    rw [mul_left_comm a, mul_left_comm b, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hc
    linear_combination a * huber_dual (2 * ⟪w,x⟫_ℝ - y) p hp +
      b * huber_dual (2 * ⟪v,x⟫_ℝ - y) p hp + (p*y+2*p^2) * hab
  · apply LipschitzWith.of_dist_le_mul
    intro w v
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm,weighted,weighted,← mul_sub,abs_mul,
      abs_of_nonneg hc]
    let u := 2 * ⟪w,x⟫_ℝ - y
    let z := 2 * ⟪v,x⟫_ℝ - y
    have h : |huber u - huber z| ≤ |u-z| := abs_sub_le_iff.mpr
      ⟨huber_diff u z, by rw [abs_sub_comm]; exact huber_diff z u⟩
    refine le_trans (mul_le_mul_of_nonneg_left h hc) ?_
    have he : u-z = 2 * ⟪w-v,x⟫_ℝ := by unfold u z; rw [inner_sub_left]; ring
    rw [he,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (1 / (2*r)) * (2 * (‖w-v‖ * r)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            (le_max_right _ _) (norm_nonneg _))) (by norm_num)) hc
      _ ≤ _ := by
        rcases hr.eq_or_lt with h0|h0
        · rw [← h0]; simp
        · field_simp
          exact le_rfl

end Regression

namespace Regression
open scoped InnerProductSpace

lemma huber_even (u : ℝ) : huber (-u) = huber u := by simp [huber]

lemma sym_nonneg (u v : ℝ) : 0 ≤ huber (u+v) + huber (u-v) - 2*huber v := by
  obtain ⟨p,hp,H⟩ := huber_attained v
  linarith [huber_dual (u+v) p hp,huber_dual (u-v) (-p) (by rwa [abs_neg])]

lemma sym_bound {v t : ℝ} (hv : |v| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 2) (z : ℝ) :
    t^2/2 * (1 - Real.cos z) ≤
      huber (2*t*z+v) + huber (2*t*z-v) - 2*huber v := by
  let a := max (-2) (min 2 z)
  have ha : |a| ≤ 2 := abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have haz : a^2 ≤ a*z := by
    unfold a
    rcases le_total z (-2) with h|h
    · rw [min_eq_right (by linarith),max_eq_left h]; linarith
    rcases le_total z 2 with h'|h'
    · rw [min_eq_right h',max_eq_right h]; exact (sq z).le
    rw [min_eq_left h',max_eq_right (by norm_num)]; linarith
  have hc : 1 - Real.cos z ≤ a^2/2 := by
    unfold a
    rcases le_total z (-2) with h|h
    · rw [min_eq_right (by linarith),max_eq_left h]; linarith [Real.neg_one_le_cos z]
    rcases le_total z 2 with h'|h'
    · rw [min_eq_right h',max_eq_right h]; linarith [Real.one_sub_sq_div_two_le_cos (x := z)]
    rw [min_eq_left h',max_eq_right (by norm_num)]; linarith [Real.neg_one_le_cos z]
  have hp : |t*a| ≤ 4 := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_mul ht' ha (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h₁ := huber_dual (2*t*z+v) (t*a/8+v/4) (by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hv,abs_le.mp hp])
  have h₂ := huber_dual (2*t*z-v) (t*a/8-v/4) (by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hv,abs_le.mp hp])
  rw [show huber v = v^2/8 by rw [huber,ite_eq_left (by linarith)]]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left haz (sq_nonneg t),
    mul_le_mul_of_nonneg_left hc (sq_nonneg t),sq_nonneg (t*a)]

lemma normal_cos (u : Packing.E d) (hu : ‖u‖ = 1) :
    (∫ x, Real.cos ⟪x,u⟫_ℝ ∂stdGaussian (Packing.E d)) ≤ 2/3 := by
  let f := fun x : Packing.E d => Complex.exp ((⟪x,u⟫_ℝ : ℂ) * Complex.I)
  have hi : Integrable f (stdGaussian (Packing.E d)) := by
    refine Integrable.of_bound (by unfold f; fun_prop) 1 (ae_of_all _ fun x => ?_)
    simp [f]
  have h := integral_re hi
  change (∫ x, (f x).re ∂stdGaussian (Packing.E d)) =
    (charFun (stdGaussian (Packing.E d)) u).re at h
  simp only [f,Complex.exp_ofReal_mul_I_re,charFun_stdGaussian,hu] at h
  rw [h, show -(↑(1 : ℝ) : ℂ)^2 / 2 = ↑(-(1/2 : ℝ)) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re,Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [Real.add_one_le_exp (1/2)]

lemma scalar_square : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) ∧
    (∫ x, x^2 ∂gaussianReal 0 1) = 1 := by
  refine ⟨(memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq,?_⟩
  have H := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable] at H
  simpa [integral_id_gaussianReal] using H

lemma design_square (d : ℕ) :
    Integrable (fun x : Packing.E d => ‖x‖^2) (stdGaussian (Packing.E d)) ∧
    (∫ x, ‖x‖^2 ∂stdGaussian (Packing.E d)) = d := by
  let μ := fun _ : Fin d => gaussianReal 0 1
  have hi (i : Fin d) : Integrable (fun x => (x i)^2) (Measure.pi μ) :=
    integrable_comp_eval (μ := μ) (i := i) (f := fun x : ℝ => x^2) scalar_square.1
  have hme : Measurable (fun x : Vec d => WithLp.toLp 2 x) := by fun_prop
  unfold Packing.E
  rw [← map_pi_eq_stdGaussian]
  constructor
  · rw [integrable_map_measure (by fun_prop) hme.aemeasurable]
    simpa [Function.comp_def,EuclideanSpace.real_norm_sq_eq,μ] using
      (integrable_finsetSum Finset.univ fun i _ => hi i)
  · rw [integral_map hme.aemeasurable (by fun_prop)]
    simp only [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    have he (i : Fin d) : (∫ x, (x i)^2 ∂Measure.pi μ) = 1 :=
      (integral_comp_eval (μ := μ) (i := i) (f := fun x : ℝ => x^2) scalar_square.1.aestronglyMeasurable).trans scalar_square.2
    change ∑ i : Fin d, (∫ x, (x i)^2 ∂Measure.pi μ) = _
    simp [he]

def joint (d : ℕ) := (stdGaussian (Packing.E d)).prod (gaussianReal 0 1)

instance (d : ℕ) : IsProbabilityMeasure (joint d) := by unfold joint; infer_instance

def cost (θ : Packing.E d) (σ : ℝ) (w : Packing.E d) (s : Packing.E d × ℝ) :=
  weighted s.1 (⟪θ,s.1⟫_ℝ + σ*s.2) w

def population (θ : Packing.E d) (σ : ℝ) (w : Packing.E d) :=
  ∫ s, cost θ σ w s ∂joint d

lemma cost_meas (θ : Packing.E d) (σ : ℝ) (w : Packing.E d) :
    Measurable (cost θ σ w) := by
  unfold cost weighted huber
  apply Measurable.mul (by fun_prop)
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

lemma cost_int (hd : 1 ≤ d) (θ : Packing.E d) (σ : ℝ) (w : Packing.E d) :
    Integrable (cost θ σ w) (joint d) := by
  have hξ : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable (by norm_num)
  let v := (1/2 : ℝ) • θ
  refine ((integrable_const (μ := joint d) ‖w-v‖).add
    ((hξ.comp_snd (stdGaussian (Packing.E d))).const_mul σ).abs).mono'
      (cost_meas θ σ w).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  have h := (weighted_geometry s.1 (⟪θ,s.1⟫_ℝ + σ*s.2)).2.dist_le_mul w v
  rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm] at h
  have hz : |cost θ σ v s| ≤ |σ*s.2| := by
    have H : 1 ≤ Real.sqrt (2*d) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
    have hr := H.trans (le_max_left _ ‖s.1‖)
    have h₀ : 0 ≤ huber (-(σ*s.2)) := by simpa using huber_dual (-(σ*s.2)) 0 (by norm_num)
    unfold cost weighted v
    rw [real_inner_smul_left,show 2 * (1/2 * ⟪θ,s.1⟫_ℝ) - (⟪θ,s.1⟫_ℝ + σ*s.2) =
      -(σ*s.2) by ring,abs_mul,abs_of_nonneg h₀,abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left h₀ ((div_le_one (by positivity)).mpr (by linarith))).trans ?_
    simpa [huber] using huber_diff (-(σ*s.2)) 0
  rw [Real.norm_eq_abs]
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ (cost θ σ v s))).trans (add_le_add h hz)

def flip (s : Packing.E d × ℝ) := (s.1, -s.2)

lemma reflect (d : ℕ) : MeasurePreserving flip (joint d) (joint d) := by
  have H : MeasurePreserving (fun x => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩
  exact (MeasurePreserving.id _).prod H

/-- A cosine test avoids a Hessian calculation. The subtracted quadratic
terms pay for large design norm or large noise by their second moments. -/
def testFn (u : Packing.E d) (s : Packing.E d × ℝ) :=
  1 - Real.cos ⟪s.1,u⟫_ℝ - ‖s.1‖^2 / (8*d) - s.2^2 / 8

lemma test_mean (hd : 1 ≤ d) (u : Packing.E d) (hu : ‖u‖ = 1) :
    Integrable (testFn u) (joint d) ∧ (1/12 : ℝ) ≤ ∫ s, testFn u s ∂joint d := by
  have hc : Integrable (fun x => Real.cos ⟪x,u⟫_ℝ) (stdGaussian (Packing.E d)) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hc' := hc.comp_fst (gaussianReal 0 1)
  have hx := (design_square d).1.comp_fst (gaussianReal 0 1)
  have hξ := scalar_square.1.comp_snd (stdGaussian (Packing.E d))
  have hi := ((integrable_const (μ := joint d) (1 : ℝ)).sub hc').sub (hx.div_const (8*d))
  refine ⟨hi.sub (hξ.div_const 8), ?_⟩
  unfold testFn joint
  erw [integral_sub hi (hξ.div_const 8),integral_sub ((integrable_const _).sub hc') (hx.div_const _),
    integral_sub (integrable_const _) hc',integral_const,integral_div,integral_div,
    integral_fun_fst (fun x => Real.cos ⟪x,u⟫_ℝ), integral_fun_fst (fun x => ‖x‖^2),
    integral_fun_snd (fun x => x^2),scalar_square.2,(design_square d).2]
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  simp only [probReal_univ,one_smul,show (d : ℝ)/(8*d) = 1/8 by field_simp]
  linarith [normal_cos u hu]

lemma cost_bound (hd : 1 ≤ d) (θ w u : Packing.E d) {σ t : ℝ} (hσ : |σ| ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t ≤ 2) (he : w - (1/2 : ℝ) • θ = t • u) (s : Packing.E d × ℝ) :
    t^2 / (16 * Real.sqrt d) * testFn u s ≤
      cost θ σ w s + cost θ σ w (flip s) - 2*cost θ σ ((1/2 : ℝ) • θ) s := by
  let r := max (Real.sqrt (2*d)) ‖s.1‖
  let v := σ * s.2
  let z := ⟪s.1,u⟫_ℝ
  have he' : 2*⟪w,s.1⟫_ℝ - ⟪θ,s.1⟫_ℝ = 2*t*z := by
    have H := congrArg (fun a => ⟪a,s.1⟫_ℝ) he
    simp only [inner_sub_left, real_inner_smul_left] at H
    unfold z
    rw [real_inner_comm u s.1]
    linarith
  have hw : cost θ σ w s + cost θ σ w (flip s) - 2*cost θ σ ((1/2 : ℝ) • θ) s =
      (1 / (2*r)) * (huber (2*t*z+v) + huber (2*t*z-v) - 2*huber v) := by
    simp only [cost,weighted,flip,real_inner_smul_left,mul_neg]
    rw [show 2 * ⟪w,s.1⟫_ℝ - (⟪θ,s.1⟫_ℝ + σ*s.2) = 2*t*z-v by unfold v; linarith,
      show 2 * ⟪w,s.1⟫_ℝ - (⟪θ,s.1⟫_ℝ + -(σ*s.2)) = 2*t*z+v by unfold v; linarith,
      show 2 * (1/2 * ⟪θ,s.1⟫_ℝ) - (⟪θ,s.1⟫_ℝ + σ*s.2) = -v by unfold v; ring,
      huber_even]
    unfold r
    ring
  rw [hw]
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr : 0 < r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  by_cases h : testFn u s ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans
      (mul_nonneg (by positivity) (sym_nonneg _ _))
  have ha : ‖s.1‖^2 / (8*d) < 2 ∧ s.2^2 / 8 < 2 := by
    unfold testFn at h
    constructor <;> linarith [Real.neg_one_le_cos ⟪s.1,u⟫_ℝ,
      show 0 ≤ ‖s.1‖^2 / (8*d) by positivity, sq_nonneg s.2]
  have hv : |v| ≤ 1 := by
    have hh : |s.2| ≤ 4 := by nlinarith [ha.2,sq_abs s.2]
    unfold v
    rw [abs_mul]
    exact (mul_le_mul hσ hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hr' : r ≤ 4*Real.sqrt d := by
    apply max_le
    · nlinarith [Real.sq_sqrt hd0.le,Real.sqrt_nonneg d,
        Real.sq_sqrt (show (0 : ℝ) ≤ 2*d by positivity)]
    · nlinarith [Real.sq_sqrt hd0.le,Real.sqrt_nonneg d,(div_lt_iff₀ (by positivity)).mp ha.1]
  calc
    _ = 1 / (2 * (4*Real.sqrt d)) * (t^2/2 * testFn u s) := by ring
    _ ≤ _ := by
      refine mul_le_mul (one_div_le_one_div_of_le (by positivity) (by linarith)) ?_
        (mul_nonneg (by positivity) (not_le.mp h).le) (by positivity)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sym_bound hv ht ht' z)
      unfold testFn z
      linarith [show 0 ≤ ‖s.1‖^2 / (8*d) by positivity,sq_nonneg s.2]

/-- Population quadratic growth on a radius-two neighborhood of the
minimizer. This includes the whole feasible ball for the sparse family. -/
theorem weighted_growth (hd : 1 ≤ d) (θ w : Packing.E d) {σ : ℝ} (hσ : |σ| ≤ 1/4)
    (hw : ‖w - (1/2 : ℝ) • θ‖ ≤ 2) :
    ‖w - (1/2 : ℝ) • θ‖^2 / (384 * Real.sqrt d) ≤
      population θ σ w - population θ σ ((1/2 : ℝ) • θ) := by
  let v := (1/2 : ℝ) • θ
  let t := ‖w-v‖
  by_cases ht : w = v
  · change ‖w-v‖^2 / _ ≤ _ - population θ σ v
    rw [ht]
    simp
  have ht0 : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
  let u := t⁻¹ • (w-v)
  have he : w - v = t • u := (smul_inv_smul₀ ht0.ne' _).symm
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ ht0.ne'
  obtain ⟨hi,hl⟩ := test_mean hd u hu
  have h₁ := cost_int hd θ σ w
  have h₂ := cost_int hd θ σ v
  have h₃ := ((reflect d).integrable_comp h₁.aestronglyMeasurable).mpr h₁
  have h := integral_mono (hi.const_mul (t^2 / (16 * Real.sqrt d)))
    ((h₁.add h₃).sub (h₂.const_mul 2)) (cost_bound hd θ w u hσ ht0.le hw he)
  have hf : (∫ s, (cost θ σ w ∘ flip) s ∂joint d) = population θ σ w := by
    unfold population
    exact (integral_map (reflect d).measurable.aemeasurable
      (cost_meas θ σ w).aestronglyMeasurable).symm.trans (by rw [(reflect d).map_eq])
  simp only [Pi.sub_apply,Pi.add_apply] at h
  erw [integral_const_mul,integral_sub (h₁.add h₃) (h₂.const_mul 2),integral_add h₁ h₃,
    integral_const_mul,hf] at h
  change t^2 / _ ≤ population θ σ w - population θ σ v
  have H := (mul_le_mul_of_nonneg_left hl (show 0 ≤ t^2 / (16 * Real.sqrt d) by positivity)).trans h
  unfold population at H ⊢
  linarith only [H,show t^2 / (16 * Real.sqrt d) * (1/12) = 2 * (t^2 / (384 * Real.sqrt d)) by ring]

variable {L : ℕ}

def sparse (ρ : ℝ) (j : Fin L ↪ Fin d) : Packing.E d := WithLp.toLp 2 (weight ρ j)

theorem sparse_growth (hd : 1 ≤ d) (j : Fin L ↪ Fin d) {ρ σ : ℝ}
    (hρ : |ρ| ≤ 1/4) (hσ : |σ| ≤ 1/4) (w : Packing.E d) (hw : ‖w‖ ≤ 1) :
    let θ := sparse ρ j
    let v := (1/2 : ℝ) • θ
    ‖v‖ ≤ 1 ∧ ‖w-v‖^2 / (384 * Real.sqrt d) ≤ population θ σ w - population θ σ v := by
  intro θ v
  have h : ‖θ‖^2 ≤ 16/15 := by rw [EuclideanSpace.real_norm_sq_eq]; exact weight_bound hρ j
  have hv : ‖v‖ ≤ 1 := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    nlinarith
  exact ⟨hv, weighted_growth hd θ w hσ ((norm_sub_le _ _).trans (by linarith))⟩

end Regression

namespace Regression
variable {L : ℕ}

lemma transfer (hd : 1 ≤ d) (j : Fin (L+1) ↪ Fin d) {ρ σ : ℝ}
    (hρ : |ρ| ≤ 1/4) (hσ : |σ| ≤ 1/4) (w : Packing.E d) (hw : ‖w‖ ≤ 1)
    (h : population (sparse ρ j) σ w - population (sparse ρ j) σ ((1/2 : ℝ) • sparse ρ j)
      < (ρ^L)^2 / (4000 * Real.sqrt d)) :
    risk (weight ρ j) σ (fun i => 2 * w i) - risk (weight ρ j) σ (weight ρ j) < (ρ^L)^2 / 4 := by
  have H := (sparse_growth hd j hρ hσ w hw).2.trans_lt h
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at H
  have H' : 4000 * ‖w - (1/2 : ℝ) • sparse ρ j‖^2 < 384 * (ρ^L)^2 := by
    apply lt_of_mul_lt_mul_right _ (Real.sqrt_nonneg d)
    linarith
  have he : sqL2Dist d (fun i => 2 * w i) (weight ρ j) =
      4 * ‖w - (1/2 : ℝ) • sparse ρ j‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (2*w i - weight ρ j i)^2 = 4 * (w i - (1/2) * weight ρ j i)^2
    ring
  rw [excess,he]
  linarith [sq_nonneg (ρ^L)]

theorem weighted_separation (hd : 1 ≤ d) {j j' : Fin (L+1) ↪ Fin d}
    (h : ∀ a : Fin L, j a.castSucc = j' a.castSucc)
    (hne : j (Fin.last L) ≠ j' (Fin.last L)) {ρ σ : ℝ}
    (hρ : |ρ| ≤ 1/4) (hσ : |σ| ≤ 1/4) (w : Packing.E d) (hw : ‖w‖ ≤ 1) :
    ¬ (population (sparse ρ j) σ w - population (sparse ρ j) σ ((1/2 : ℝ) • sparse ρ j)
         < (ρ^L)^2 / (4000 * Real.sqrt d) ∧
       population (sparse ρ j') σ w - population (sparse ρ j') σ ((1/2 : ℝ) • sparse ρ j')
         < (ρ^L)^2 / (4000 * Real.sqrt d)) :=
  fun H => last_separation h hne ρ σ (fun i => 2 * w i)
    ⟨transfer hd j hρ hσ w hw H.1, transfer hd j' hρ hσ w hw H.2⟩

end Regression

section SpecAuditWitnesses
open Classical

/-- An informative finite-cap law attains the upper bound and also
incurs the universal lower bound. The last inequality separates it
from every private single-message protocol at these parameters. -/
theorem multi_witness :
    let N : ℕ := 2^40
    let D : ℕ := 20000
    let δ := 1 / (N : ℝ)^2
    ∃ (B : ℕ) (v : ℝ≥0), ProbApproxDP (law (d := D) (n := N) B v) HammingAdj 1 δ ∧
      (∃ X : Fin N → Ball D, ENNReal.ofReal 12 ≤ sumRisk B v X) ∧
      (∀ X : Fin N → Ball D, sumRisk B v X ≤ ENNReal.ofReal (5 * 10^8)) ∧
      (∀ {W M : Type} [Fintype W] [Fintype M] [DecidableEq M]
        (P : ShuffleProtocol (Ball D) W M N 1)
        (A : W → BoundedMultiset M (N * 1) → Measure (Vec D))
        [∀ w h, IsProbabilityMeasure (A w h)], P.IsShuffleDP 1 δ →
          ∃ Y, ∀ X : Fin N → Ball D, sumRisk B v X < singleRisk P A Y) := by
  intro N D δ
  obtain ⟨⟨B,v,hp,hu⟩,hl,hs⟩ := shuffle_witness
  refine ⟨B,v,hp,?_,hu,?_⟩
  · obtain ⟨X,hX⟩ := multi_lower (by decide : 160 ≤ N) (by decide : 1 ≤ D)
      (by decide) hp le_rfl le_rfl (decode N B) (measurable_of_countable _)
    have hlog : 20 ≤ Real.log N := by
      unfold N
      rw [Nat.cast_pow,Real.log_pow]
      push_cast
      linarith [Real.log_two_gt_d9]
    refine ⟨X,(ENNReal.ofReal_le_ofReal ?_).trans hX⟩
    have H := le_min (show (20 : ℝ) ≤ D by norm_num [D]) hlog
    change 12 ≤ (D : ℝ) * min (D : ℝ) (Real.log N) / 32768
    exact le_trans (by norm_num [D] : (12 : ℝ) ≤ D * 20 / 32768)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity)) (by norm_num))
  · intro W M _ _ _ P A _ hP
    obtain ⟨Y,hY⟩ := hl P A hP
    exact ⟨Y,fun X => (hu X).trans_lt (hs.trans_le hY)⟩

end SpecAuditWitnesses

section SpecAuditWitnesses
open Regression

/-- Two legal d = 4096, L = 2 alternatives, agreeing on their first
coordinate. Neither objective admits a common successful output. -/
theorem regression_witness :
    ∃ j j' : Fin 2 ↪ Fin 4096, j 0 = j' 0 ∧ j 1 ≠ j' 1 ∧
      (∀ w : Vec 4096, ¬ ∀ a ∈ ({j,j'} : Set (Fin 2 ↪ Fin 4096)),
        risk (weight (1/4) a) (1/4) w - risk (weight (1/4) a) (1/4) (weight (1/4) a)
          < 1/64) ∧
      (∀ w : Packing.E 4096, ‖w‖ ≤ 1 → ¬ ∀ a ∈ ({j,j'} : Set (Fin 2 ↪ Fin 4096)),
        population (sparse (1/4) a) (1/4) w -
          population (sparse (1/4) a) (1/4) ((1/2 : ℝ) • sparse (1/4) a)
            < 1/4096000) := by
  let j : Fin 2 ↪ Fin 4096 := Fin.castLEEmb (by decide)
  let j' : Fin 2 ↪ Fin 4096 := j.trans (Equiv.swap 1 2).toEmbedding
  have hh : j 0 = j' 0 := by decide
  have hn : j 1 ≠ j' 1 := by decide
  have hp : ∀ a : Fin 1, j a.castSucc = j' a.castSucc := by
    intro a; fin_cases a; exact hh
  refine ⟨j,j',hh,hn,?_,?_⟩
  · intro w hw
    apply last_separation hp hn (1/4) (1/4) w
    norm_num
    exact ⟨hw j (by simp),hw j' (by simp)⟩
  · intro w h hw
    apply weighted_separation (by decide) hp hn (ρ := 1/4) (σ := 1/4)
      (by norm_num) (by norm_num) w h
    have H : Real.sqrt 4096 = 64 := by
      rw [show (4096 : ℝ) = 64^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num [H]
    exact ⟨hw j (by simp),hw j' (by simp)⟩

end SpecAuditWitnesses

open Classical in
/-- The packing regime includes all dimensions under pure privacy and
d ≤ log n under approximate privacy, even for vanishing positive ε. -/
theorem central_packing {Y : Type*} [MeasurableSpace Y]
    {Q : (Fin n → Ball d) → Measure Y} {ε δ : ℝ} (hn : 160 ≤ n) (hd : 1 ≤ d)
    (hp : ProbApproxDP Q HammingAdj ε δ) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : δ = 0 ∨ (δ ≤ 1 / (n : ℝ)^2 ∧ (d : ℝ) ≤ Real.log n))
    (A : Y → Vec d) (ha : Measurable A) :
    ∃ D, ENNReal.ofReal ((min (n : ℝ) (d / ε))^2 / 131072) ≤
      ∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D := by
  have hn' : (160 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let R := min (n : ℝ) (d/ε)
  let t := max 1 ⌊R/2⌋₊
  have ht : 1 ≤ t := le_max_left _ _
  have ht' : t ≤ n := max_le (by omega) (Nat.floor_le_of_le
    (by linarith [show R ≤ n from min_le_left _ _]))
  have hR : R ≤ 4 * (t : ℝ) := by
    have H : (⌊R/2⌋₊ : ℝ) ≤ t := by exact_mod_cast (show ⌊R/2⌋₊ ≤ t from le_max_right _ _)
    linarith [Nat.lt_floor_add_one (R/2),show (1 : ℝ) ≤ t by exact_mod_cast ht]
  have hte : (t : ℝ)*ε ≤ max 1 ((d : ℝ)/2) := by
    unfold t
    rw [Nat.cast_max, Nat.cast_one, max_mul_of_nonneg _ _ he.le,one_mul]
    refine max_le_max he' ?_
    have H : R ≤ d / ε := min_le_right _ _
    have H' := (le_div_iff₀ he).mp H
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ R/2 by unfold R; positivity))
      he.le).trans (by linarith)
  have he'' := hte.trans (max_le hd' (by linarith))
  have hδ : (t : ℝ)*Real.exp (t*ε)*δ ≤ 1/4 := by
    rcases hs with rfl|⟨hs,hdn⟩
    · norm_num
    have hl : 2 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le hn0,show (2 : ℝ) = 1+1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have H : Real.exp (t*ε)^2 ≤ n := by
      rw [sq,← Real.exp_add,← Real.le_log_iff_exp_le hn0]
      linarith [hte.trans (max_le (by linarith : 1 ≤ Real.log n / 2) (by linarith))]
    have H' : Real.exp (t*ε) ≤ n/4 := by nlinarith
    refine le_trans (mul_le_mul (mul_le_mul (Nat.cast_le.mpr ht') H' (by positivity)
      (by positivity)) hs hp.2.2.1 (by positivity)) ?_
    field_simp
    exact le_rfl
  obtain ⟨D,hD⟩ := central_blocks hp A ha (by simp : 1*d ≤ d) (by simpa using ht' : 1*t ≤ n)
    hd ht he'' hδ
  refine ⟨D,(ENNReal.ofReal_le_ofReal ?_).trans hD⟩
  change R^2 / 131072 ≤ _
  push_cast
  linarith [pow_le_pow_left₀ (show 0 ≤ R by unfold R; positivity) hR 2]

section SpecAuditWitnesses

theorem three_round_witness :
    (∀ S : Finset (Fin 1073741824), ProbPureDP (fun x => (bit S x).toMeasure)
      (fun _ _ => True) (Real.log 2)) ∧
    ∀ j : Fin 3 ↪ Fin 1073741824, (2/3 : ℝ) ≤
      ((transcript (by decide : 1 ≤ 3) j 131072 3).toMeasure
        {h | excessSqRisk (predictor h) j < 1 / (8 * ((3 : ℕ) : ℝ)^2)}).toReal := by
  apply staircase_upper (by decide) (by decide)
  unfold repetitions
  apply Nat.ceil_le.mpr
  have H : Real.log (3 * (3 : ℕ) * (1073741824 : ℕ) : ℝ) ≤ 34 := by
    refine le_trans (Real.log_le_log (by positivity) (show (3 * (3 : ℕ) * (1073741824 : ℕ) : ℝ)
      ≤ (2 : ℝ)^34 by norm_num)) ?_
    rw [Real.log_pow]
    push_cast
    linarith [log_two_le_one]
  push_cast at *
  linarith

theorem two_vs_three_blackboard
    {n : ℕ} {𝒰 ℛ 𝒵 : Type*}
    [MeasurableSpace 𝒰] (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U]
    [MeasurableSpace ℛ]
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
    (prot : 𝒰 → BlackboardProtocol n 2 (StaircaseSample 1073741824) ℛ 𝒵)
    (hDP : ∀ u : 𝒰, (prot u).IsPureLDP (Real.log 2))
    (est : 𝒰 → (Fin 2 → Fin n → 𝒵) → (Fin 1073741824 → Bool) → ℝ)
    (hGood_m : ∀ (u : 𝒰) (j : Fin 3 ↪ Fin 1073741824),
      MeasurableSet {z : Fin 2 → Fin n → 𝒵 | excessSqRisk (est u z) j < 1 / (8 * (3 : ℝ) ^ 2)})
    (hm : ∀ j : Fin 3 ↪ Fin 1073741824, AEStronglyMeasurable
      (fun u => ((prot u).transcriptLaw (truncProb j 3)
        {z | excessSqRisk (est u z) j < 1 / (8 * (3 : ℝ) ^ 2)}).toReal) μ_U)
    (hacc : ∀ j : Fin 3 ↪ Fin 1073741824,
      (2 / 3 : ℝ) ≤ ∫ u, ((prot u).transcriptLaw (truncProb j 3)
        {z | excessSqRisk (est u z) j < 1 / (8 * (3 : ℝ) ^ 2)}).toReal ∂μ_U) :
    3 * 1073741824 * 131072 < n := by
  have H := blackboard_through_266 μ_U (by decide : 2 ≤ 3) (by decide) (by decide : 1 ≤ 2)
    (by decide) (by decide) prot (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hDP est hGood_m hm hacc
  have hs := four_mul_sinh_half_sq_eq (Real.log 2)
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hs
  rw [show Real.sinh (Real.log 2 / 2)^2 = 1/8 by linarith] at H
  have hc : Nat.choose (1073741824 - progTrunc 3 2 (2-1)) (ceilDiv 3 2) =
      576460750692810753 := by
    change Nat.choose 1073741823 2 = _
    rw [Nat.choose_two_right]
  rw [hc] at H
  by_contra! h
  have hn : (n : ℝ) ≤ 3 * 1073741824 * 131072 := by exact_mod_cast h
  norm_num at H
  linarith

end SpecAuditWitnesses

open Classical in
/-- Fixed-ε, polynomial-δ comparison for arbitrary measurable private
observations and a concrete finite-cap shuffled histogram. -/
theorem multi_two_sided (hn : 160 ≤ n) (hd : Real.log n ≤ (d : ℝ)) (hu : d ≤ n)
    {ε p : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hp : 2 ≤ p) :
    let δ := (n : ℝ) ^ (-p)
    (∃ (B : ℕ) (v : ℝ≥0), ProbApproxDP (law (d := d) (n := n) B v) HammingAdj ε δ ∧
      ∀ X : Fin n → Ball d, sumRisk B v X ≤ ENNReal.ofReal ((d : ℝ) * (264 + 256*p) * Real.log n / ε^2)) ∧
    ∀ {Y : Type*} [MeasurableSpace Y] (Q : (Fin n → Ball d) → Measure Y),
      ProbApproxDP Q HammingAdj ε δ → ∀ A : Y → Vec d, Measurable A →
      ∃ D, ENNReal.ofReal ((d : ℝ) * Real.log n / 32768) ≤
        ∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D := by
  intro δ
  have hn' : (160 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hδ : δ ≤ 1 / (n : ℝ)^2 := by
    unfold δ
    rw [Real.rpow_neg hn0.le,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n) hp)
  have hδ0 : 0 < δ := by unfold δ; positivity
  have hδ1 : δ < 1 := hδ.trans_lt ((div_lt_one (by positivity)).mpr (by nlinarith))
  obtain ⟨B,v,hB,hv⟩ := multi_upper (by omega : 1 ≤ n) hu he he' hδ0 hδ1
  refine ⟨⟨B,v,hB,?_⟩,?_⟩
  swap
  · intro Y _ Q hQ A hA
    have H := multi_lower hn (by exact_mod_cast (log_ge_one hn).trans hd) hu hQ he' hδ A hA
    rwa [min_eq_right hd] at H
  intro X
  refine (hv X).trans (ENNReal.ofReal_le_ofReal ?_)
  have hlog : Real.log (2 / δ) = Real.log 2 + p * Real.log n := by
    rw [Real.log_div (by norm_num) hδ0.ne']
    unfold δ
    rw [Real.log_rpow hn0]
    ring
  rw [hlog]
  have hh : 8 * ε^2 + 256 * Real.log 2 ≤ 264 * Real.log n := by
    nlinarith [log_ge_one hn,log_two_le_one]
  rw [mul_assoc (d : ℝ) (264 + 256*p), mul_div_assoc (d : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  field_simp
  linarith


namespace Regression

variable {L m q t : ℕ}

def phase (ρ : ℝ) (t : ℕ) (g : Fin L ↪ Fin d) (i : Fin d) (s : Vec d × ℝ) :=
  (s.2 - ∑ a : Fin L, if a.val < t then ρ^a.val * s.1 (g a) else 0) / ρ^t - s.1 i

abbrev Bias := {a : ℝ // 0 < a ∧ a ≤ 1}

variable (β : Bias)

lemma bias_bound (x : ℝ) : |(β : ℝ) * Real.cos x| ≤ β := by
  rw [abs_mul,abs_of_pos β.property.1]
  exact mul_le_of_le_one_right β.property.1.le (Real.abs_cos_le_one x)

def cosineBit (x : ℝ) : PMF Bool :=
  pmfOfReal (bernBit (1/2 + (β : ℝ) * Real.cos x / 6))
    (bernBit_nonneg (by linarith [(abs_le.mp (bias_bound β x)).1,β.property.2]) (by linarith [(abs_le.mp (bias_bound β x)).2,β.property.2]))
    (bernBit_sum_one _)

theorem cosine_private (ρ : ℝ) (t : ℕ) (g : Fin L ↪ Fin d) (i : Fin d) :
    ProbPureDP (fun s => (cosineBit β (phase ρ t g i s)).toMeasure)
      (fun _ _ => True) (Real.log (1 + (β : ℝ))) := by
  refine ⟨fun _ => inferInstance, Real.log_nonneg (by linarith [β.property.1]), pureDP_pmf_of_real ?_⟩
  intro s s' _ b
  let x := phase ρ t g i s
  let y := phase ρ t g i s'
  change pmfReal (cosineBit β x) b ≤ Real.exp _ * pmfReal (cosineBit β y) b
  have hb := β.property
  rw [Real.exp_log (by linarith : 0 < 1 + (β : ℝ))]
  have H (z : ℝ) : 1/2 - (β : ℝ)/6 ≤ pmfReal (cosineBit β z) b ∧
      pmfReal (cosineBit β z) b ≤ 1/2 + (β : ℝ)/6 := by
    have hz := abs_le.mp (bias_bound β z)
    cases b <;> simp [cosineBit, bernBit] <;> constructor <;> linarith
  exact (H x).2.trans (le_trans (by nlinarith : 1/2 + (β : ℝ)/6 ≤
    (1+β.val) * (1/2-β.val/6)) (mul_le_mul_of_nonneg_left (H y).1 (by linarith)))

def draw (ρ : ℝ) (j : Fin L ↪ Fin d) (z : Vec (d+1)) : Vec d × ℝ :=
  (fun i => z i.succ, response (weight ρ j) (ρ^(L-1)) z)

def mixed (ρ : ℝ) (t : ℕ) (g j : Fin L ↪ Fin d) (i : Fin d) :=
  ∫ z, pmfReal (cosineBit β (phase ρ t g i (draw ρ j z))) true ∂noise (d+1) 1

lemma cosine_mean (v : Vec d) :
    (∫ z, Real.cos (∑ i, v i * z i) ∂noise d 1) = Real.exp (-(∑ i, (v i)^2)/2) := by
  let u : Packing.E d := WithLp.toLp 2 v
  let f := fun x : Packing.E d => Complex.exp ((inner ℝ x u : ℂ) * Complex.I)
  have hi : Integrable f (stdGaussian (Packing.E d)) := by
    refine Integrable.of_bound (by unfold f; fun_prop) 1 (ae_of_all _ fun x => ?_)
    simp [f]
  have h := integral_re hi
  change (∫ x, (f x).re ∂stdGaussian (Packing.E d)) =
    (charFun (stdGaussian (Packing.E d)) u).re at h
  simp only [f,Complex.exp_ofReal_mul_I_re,charFun_stdGaussian] at h
  rw [show -(↑‖u‖ : ℂ)^2 / 2 = ↑(-‖u‖^2 / 2 : ℝ) by push_cast; rfl,
    ← Complex.ofReal_exp, Complex.ofReal_re,EuclideanSpace.real_norm_sq_eq] at h
  have hme : Measurable (fun x : Vec d => WithLp.toLp 2 x) := by fun_prop
  unfold Packing.E at h
  rw [← map_pi_eq_stdGaussian,integral_map hme.aemeasurable (by fun_prop)] at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, u, noise] using h

def agree (t : ℕ) (g j : Fin L ↪ Fin d) := ∀ a, a.val < t → g a = j a

def residual (ρ : ℝ) (t : ℕ) (j : Fin L ↪ Fin d) : Vec d :=
  Function.extend j (fun a => if a.val < t then 0 else ρ^(a.val-t)) 0

def coef (ρ : ℝ) (t : ℕ) (j : Fin L ↪ Fin d) (i : Fin d) : Vec (d+1) :=
  Fin.cons (ρ^(L-1-t)) (fun k => residual ρ t j k - if k = i then 1 else 0)

lemma phase_eq {ρ : ℝ} (hρ : 0 < ρ) (ht : t < L) {g j : Fin L ↪ Fin d}
    (h : agree t g j) (i : Fin d) (z : Vec (d+1)) :
    phase ρ t g i (draw ρ j z) = ∑ k, coef ρ t j i k * z k := by
  have hw : (∑ k, weight ρ j k * z k.succ) = ∑ a : Fin L, ρ^a.val * z (j a).succ := by
    symm
    apply Fintype.sum_of_injective j j.injective
    · intro k hk; unfold weight; rw [Function.extend_apply' _ _ _ hk]; simp
    · intro a; unfold weight; rw [j.injective.extend_apply]
  have hr : (∑ k, residual ρ t j k * z k.succ) =
      ∑ a : Fin L, (if a.val < t then 0 else ρ^(a.val-t)) * z (j a).succ := by
    symm
    apply Fintype.sum_of_injective j j.injective
    · intro k hk; unfold residual; rw [Function.extend_apply' _ _ _ hk]; simp
    · intro a; unfold residual; rw [j.injective.extend_apply]
  have H : (∑ a : Fin L, ρ^a.val * z (j a).succ) -
      (∑ a : Fin L, if a.val < t then ρ^a.val * z (g a).succ else 0) =
      ρ^t * ∑ k, residual ρ t j k * z k.succ := by
    rw [hr, ← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a.val < t
    · simp [ha,h a ha]
    · simp only [ha,↓reduceIte,sub_zero,← mul_assoc,← pow_add,Nat.add_sub_of_le (not_lt.mp ha)]
  simp only [phase,draw,response,hw,Fin.sum_univ_succ,coef,Fin.cons_zero,Fin.cons_succ,
    sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte]
  rw [add_sub_right_comm,H,show ρ^(L-1) = ρ^t * ρ^(L-1-t) by rw [← pow_add]; congr 1; omega]
  field_simp
  ring

def offset (L t : ℕ) (ρ : ℝ) :=
  -((ρ^(L-1-t))^2 + (∑ a : Fin L, (if a.val < t then 0 else ρ^(a.val-t))^2) + 1)/2

lemma formula {ρ : ℝ} (hρ : 0 < ρ) (ht : t < L) {g j : Fin L ↪ Fin d}
    (h : agree t g j) (i : Fin d) :
    mixed β ρ t g j i = 1/2 + (β : ℝ) * Real.exp (offset L t ρ + residual ρ t j i)/6 := by
  let f := fun z : Vec (d+1) => Real.cos (∑ k, coef ρ t j i k * z k)
  have hi : Integrable f (noise (d+1) 1) :=
    Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold f; fun_prop) 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have he : (∑ k, (coef ρ t j i k)^2) =
      (ρ^(L-1-t))^2 + (∑ a : Fin L, (if a.val < t then 0 else ρ^(a.val-t))^2) +
        1 - 2*residual ρ t j i := by
    have H : (∑ a : Fin L, (if a.val < t then 0 else ρ^(a.val-t))^2) =
        ∑ k, (residual ρ t j k)^2 := by
      apply Fintype.sum_of_injective j j.injective
      · intro k hk; unfold residual; rw [Function.extend_apply' _ _ _ hk]; simp
      · intro a; unfold residual; rw [j.injective.extend_apply]
    have F (k : Fin d) : (residual ρ t j k - if k = i then 1 else 0)^2 =
        (residual ρ t j k)^2 + if k = i then 1-2*residual ρ t j i else 0 := by
      by_cases hki : k = i <;> simp [hki]; ring
    rw [H,Fin.sum_univ_succ]
    simp [coef,F,Finset.sum_add_distrib]
    ring
  unfold mixed
  simp only [cosineBit,pmfReal_pmfOfReal,bernBit,↓reduceIte,phase_eq hρ ht h]
  rw [integral_add (integrable_const _) ((hi.const_mul (β : ℝ)).div_const 6),integral_const,probReal_univ,
    one_smul,integral_div,integral_const_mul,cosine_mean,he]
  unfold offset
  congr 4
  ring

lemma offset_bound {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (ht : t < L) :
    -2 ≤ offset L t ρ := by
  have H : (∑ a : Fin L, (if a.val < t then 0 else ρ^(a.val-t))^2) ≤ 2 := by
    let s := Finset.univ.filter fun a : Fin L => ¬a.val < t
    have he : (∑ a : Fin L, (if a.val < t then 0 else ρ^(a.val-t))^2) =
        ∑ a ∈ s, (ρ^2)^(a.val-t) := by
      unfold s
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a.val < t
      · simp [h]
      · simp only [h,↓reduceIte,not_false_eq_true]; exact pow_right_comm _ _ _
    have hi : Set.InjOn (fun a : Fin L => a.val-t) ↑s := by
      intro a ha b hb he'
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by dsimp at he'; omega)
    rw [he,← Finset.sum_image (f := fun i => (ρ^2)^i) hi]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range L) ?_
      (fun _ _ _ => by positivity)) ?_
    · intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (by omega)
    · have hsq : ρ^2 ≤ 1/16 := by nlinarith
      nlinarith [geom_sum_mul (ρ^2) L, pow_nonneg (sq_nonneg ρ) L,
        mul_le_mul_of_nonneg_left hsq (show 0 ≤ ∑ i ∈ Finset.range L, (ρ^2)^i by positivity)]
  have hs : (ρ^(L-1-t))^2 ≤ 1 := pow_le_one₀ (by positivity)
    (pow_le_one₀ hρ.le (by linarith))
  unfold offset
  linarith

def rad (ρ : ℝ) (q : ℕ) := (β : ℝ) * ρ^(q-1)/160

lemma distinguish {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) {g j j' : Fin L ↪ Fin d}
    (h : agree t g j) (h' : agree t g j')
    (hc : ∀ i, mixed β ρ t g j i - mixed β ρ t g j' i ≤ 2 * rad β ρ q) :
    agree (t+q) j j' := by
  intro a ha
  by_contra he
  let s := Finset.univ.filter fun k : Fin L => j k ≠ j' k
  have hs : s.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  let b := s.min' hs
  have hb : j b ≠ j' b := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hba : b ≤ a := s.min'_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  have ht : t ≤ b.val := le_of_not_gt fun H => hb ((h b H).symm.trans (h' b H))
  have hi : residual ρ t j (j b) = ρ^(b.val-t) := by
    unfold residual
    rw [j.injective.extend_apply,ite_eq_right (not_lt.mpr ht)]
  have hi' : residual ρ t j' (j b) ≤ ρ^(b.val-t) * ρ := by
    unfold residual
    by_cases hmem : j b ∈ Set.range j'
    · obtain ⟨c,hc'⟩ := hmem
      have hcb : b < c := by
        by_contra! hle
        have hne : c ≠ b := by rintro rfl; exact hb hc'.symm
        have hl : b ≤ c := s.min'_le c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun H => hne (j.injective (H.trans hc'))⟩)
        exact hne (le_antisymm hle hl)
      rw [← hc',j'.injective.extend_apply,ite_eq_right (by omega),← pow_succ]
      exact pow_le_pow_of_le_one hρ.le (by linarith) (by omega)
    · rw [Function.extend_apply' _ _ _ hmem,Pi.zero_apply]; positivity
  have hx : 0 ≤ residual ρ t j' (j b) := by
    unfold residual
    by_cases hmem : j b ∈ Set.range j'
    · obtain ⟨c,hc'⟩ := hmem
      rw [← hc',j'.injective.extend_apply]; split <;> positivity
    · rw [Function.extend_apply' _ _ _ hmem]; exact le_rfl
  have hr : ρ^(q-1) ≤ ρ^(b.val-t) :=
    pow_le_pow_of_le_one hρ.le (by linarith) (by omega)
  have htL : t < L := by omega
  have H := hc (j b)
  rw [formula β hρ htL h,formula β hρ htL h',hi] at H
  let x := offset L t ρ + residual ρ t j' (j b)
  let y := offset L t ρ + ρ^(b.val-t)
  have hx' : 1/9 ≤ Real.exp x := by
    refine le_trans (b := Real.exp (-2)) ?_
      (Real.exp_le_exp.mpr (by unfold x; linarith [offset_bound hρ hρ' htL]))
    rw [Real.exp_neg,← one_div, show (2 : ℝ) = 1+1 by norm_num,Real.exp_add]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hxy : 3/4 * ρ^(q-1) ≤ y - x := by
    unfold y x
    linarith [mul_le_mul_of_nonneg_left hρ' (pow_nonneg hρ.le (b.val-t))]
  have hh := mul_le_mul hxy hx' (by norm_num) (le_trans (by positivity) hxy)
  have hd := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,sub_add_cancel] at hd
  change 1/2 + (β : ℝ) * Real.exp y / 6 - (1/2 + (β : ℝ) * Real.exp x / 6) ≤ _ at H
  unfold rad at H
  have hb := β.property.1
  linarith only [H, mul_le_mul_of_nonneg_left hh hb.le, mul_le_mul_of_nonneg_left hd hb.le,
    mul_pos hb (pow_pos hρ (q-1))]

lemma mixed_range (ρ : ℝ) (t : ℕ) (g j : Fin L ↪ Fin d) (i : Fin d) :
    0 ≤ mixed β ρ t g j i ∧ mixed β ρ t g j i ≤ 1 := by
  let f := fun z => pmfReal (cosineBit β (phase ρ t g i (draw ρ j z))) true
  have hf : Integrable f (noise (d+1) 1) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z => ?_)
    · apply Measurable.aestronglyMeasurable
      simp only [f,cosineBit,pmfReal_pmfOfReal,bernBit,↓reduceIte,phase,draw,response]
      fun_prop
    · rw [Real.norm_eq_abs,abs_of_nonneg (pmfReal_nonneg _ _)]
      exact pmfReal_le_one _ _
  refine ⟨integral_nonneg (fun _ => pmfReal_nonneg _ _),?_⟩
  simpa [mixed,f] using integral_mono hf (integrable_const (1 : ℝ)) (fun _ => pmfReal_le_one _ _)

def report (ρ : ℝ) (t : ℕ) (g j : Fin L ↪ Fin d) (i : Fin d) : PMF Bool :=
  pmfOfReal (bernBit (mixed β ρ t g j i))
    (bernBit_nonneg (mixed_range β ρ t g j i).1 (mixed_range β ρ t g j i).2) (bernBit_sum_one _)

def batch (ρ : ℝ) (t m : ℕ) (g j : Fin L ↪ Fin d) : PMF (Batch d m) :=
  pmfPiFintype fun i => pmfPi fun _ => report β ρ t g j i

def fits (ρ : ℝ) (t q : ℕ) (g j : Fin L ↪ Fin d) (x : Batch d m) :=
  agree t g j ∧ ∀ i, |tally (x i) - m * mixed β ρ t g j i| ≤ m * rad β ρ q

open Classical in
def estimate (ρ : ℝ) (t q : ℕ) (g : Fin L ↪ Fin d) (x : Batch d m) :=
  if h : ∃ j, fits β ρ t q g j x then h.choose else g

lemma advance {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hm : 0 < m)
    {g j : Fin L ↪ Fin d} {x : Batch d m} (h : fits β ρ t q g j x) :
    agree (t+q) (estimate β ρ t q g x) j := by
  have H : fits β ρ t q g (estimate β ρ t q g x) x := by
    rw [estimate,dite_eq_left (show ∃ a, fits β ρ t q g a x from ⟨j,h⟩)]
    exact (show ∃ a, fits β ρ t q g a x from ⟨j,h⟩).choose_spec
  apply distinguish β hρ hρ' H.1 h.1
  intro i
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : 0 < (m : ℝ))
  linarith [(abs_le.mp (H.2 i)).1,(abs_le.mp (h.2 i)).2]

def tail (ρ : ℝ) (q m : ℕ) := 2 * Real.exp (-2 * (m : ℝ) * (rad β ρ q)^2)

lemma concentration {ρ : ℝ} (hρ : 0 < ρ) (t q m : ℕ) (g j : Fin L ↪ Fin d) (i : Fin d) :
    (pmfPi (fun _ : Fin m => report β ρ t g j i)).toMeasure.real
      {x | ¬ |tally x - m * mixed β ρ t g j i| ≤ m * rad β ρ q} ≤ tail β ρ q m := by
  classical
  let p := mixed β ρ t g j i
  have hp := mixed_range β ρ t g j i
  have hr : 0 ≤ rad β ρ q := by have := β.property.1; unfold rad; positivity
  have lo := hoeffding_bernoulli_lower (n := m) hp.1 hp.2 hr
  have up := hoeffding_bernoulli_upper (n := m) hp.1 hp.2 hr
  rw [measureReal_def,pmf_toMeasure_apply_finset,tail,two_mul]
  refine le_trans ?_ (add_le_add lo up)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  simp only [Set.mem_ofPred_eq,pmfPi_real_apply,report,pmfReal_pmfOfReal]
  let w := ∏ k, bernBit p (x k)
  have hw : 0 ≤ w := Finset.prod_nonneg (fun _ _ => bernBit_nonneg hp.1 hp.2 _)
  change (if ¬ |tally x - m * p| ≤ m * rad β ρ q then w else 0) ≤
    (if tally x ≤ m * (p - rad β ρ q) then w else 0) +
    (if m * (p + rad β ρ q) ≤ tally x then w else 0)
  split_ifs <;> try linarith
  rename_i h _ _
  exact (h (abs_le.mpr ⟨by linarith, by linarith⟩)).elim

lemma batch_miss {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hm : 0 < m)
    {g j : Fin L ↪ Fin d} (h : agree t g j) (q : ℕ) :
    (batch β ρ t m g j).toMeasure.real
      {x | ¬agree (t+q) (estimate β ρ t q g x) j} ≤ d * tail β ρ q m := by
  classical
  let E := fun i : Fin d => {x : Batch d m | ¬ |tally (x i) - m * mixed β ρ t g j i| ≤ m * rad β ρ q}
  have sub : {x : Batch d m | ¬agree (t+q) (estimate β ρ t q g x) j} ⊆ ⋃ i, E i := by
    intro x hx
    by_contra he
    exact hx (advance β hρ hρ' hm ⟨h,fun i => by_contra fun hh => he (Set.mem_iUnion.mpr ⟨i,hh⟩)⟩)
  have he (i : Fin d) : (batch β ρ t m g j).toMeasure.real (E i) ≤ tail β ρ q m := by
    let K := fun k : Fin d => pmfPi fun _ : Fin m => report β ρ t g j k
    have H := concentration β hρ t q m g j i
    have H' := sum_pmfReal_pmfPiFintype_eval K i (fun v =>
      if ¬ |tally v - m * mixed β ρ t g j i| ≤ m * rad β ρ q then (1 : ℝ) else 0)
    rw [measureReal_def,pmf_toMeasure_apply_finset]
    rw [measureReal_def,pmf_toMeasure_apply_finset] at H
    simp only [mul_ite,mul_one,mul_zero] at H'
    exact H'.le.trans H
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => he i

/-- Distribution of the server's estimate. Each batch uses d disjoint
groups of m new users. Only the current tentative ordering is retained. -/
def run (ρ : ℝ) (q m : ℕ) (g₀ j : Fin L ↪ Fin d) : ℕ → PMF (Fin L ↪ Fin d)
  | 0 => PMF.pure g₀
  | k+1 => (run ρ q m g₀ j k).bind fun g => (batch β ρ (k*q) m g j).map (estimate β ρ (k*q) q g)

open Classical in
theorem run_error {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) (hm : 0 < m)
    (q : ℕ) (g₀ j : Fin L ↪ Fin d) (k : ℕ) :
    letI : MeasurableSpace (Fin L ↪ Fin d) := ⊤
    (run β ρ q m g₀ j k).toMeasure.real {g | ¬agree (k*q) g j} ≤ k * (d * tail β ρ q m) := by
  let _ : MeasurableSpace (Fin L ↪ Fin d) := ⊤
  induction k with
  | zero => simp [agree]
  | succ k ih =>
    rw [run, Nat.succ_mul]
    refine (failure_step _ _ {g | ¬agree (k*q) g j} _ (r := d * tail β ρ q m)
      (by unfold tail; positivity) ?_).trans ?_
    swap
    · push_cast
      unfold Measure.real at ih
      linarith
    intro g hg
    have hh : agree (k*q) g j := by simpa using hg
    rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
      (Set.to_countable _).measurableSet]
    exact batch_miss β hρ hρ' hm hh q

def groupSize (ρ : ℝ) (L k d : ℕ) :=
  ⌈12800 * Real.log (6 * (k : ℝ) * d) / ((β : ℝ)*ρ^(ceilDiv L k - 1))^2⌉₊

/-- One-bit Gaussian regression protocol. The starting permutation can
be any fixed injection independent of the hidden parameter. The estimate
recovers the whole ordered support and hence both population optima. -/
theorem gaussian_upper {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) {k : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hm : groupSize β ρ L k d ≤ m) (g₀ : Fin L ↪ Fin d) :
    letI : MeasurableSpace (Fin L ↪ Fin d) := ⊤
    (∀ (t : ℕ) (g : Fin L ↪ Fin d) (i : Fin d),
      ProbPureDP (fun s => (cosineBit β (phase ρ t g i s)).toMeasure)
        (fun _ _ => True) (Real.log (1 + (β : ℝ)))) ∧
    ∀ j : Fin L ↪ Fin d, (2/3 : ℝ) ≤
      (run β ρ (ceilDiv L k) m g₀ j k).toMeasure.real {j} := by
  let _ : MeasurableSpace (Fin L ↪ Fin d) := ⊤
  refine ⟨cosine_private β ρ, fun j => ?_⟩
  let q := ceilDiv L k
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk0 : 0 < (k : ℝ) := by linarith
  have hd0 : 0 < (d : ℝ) := by linarith
  have hl : 0 < Real.log (6 * (k : ℝ) * d) := Real.log_pos (by nlinarith)
  have hs : 12800 * Real.log (6 * (k : ℝ) * d) / ((β : ℝ)*ρ^(q-1))^2 ≤ m :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hb := β.property.1
  have hm' : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hs)
  rw [div_le_iff₀ (by positivity)] at hs
  have ht : tail β ρ q m ≤ 2 * Real.exp (-Real.log (6 * (k : ℝ) * d)) := by
    unfold tail rad
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    linarith
  rw [Real.exp_neg, Real.exp_log (by positivity)] at ht
  have H := (run_error β hρ hρ' hm' q g₀ j k).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hd0.le) hk0.le)
  rw [show (k : ℝ) * (d * (2 * (6 * (k : ℝ) * d)⁻¹)) = 1/3 by field_simp; norm_num] at H
  have hq : L ≤ k*q := by
    have H₁ := Nat.div_add_mod (L+k-1) k
    have H₂ := Nat.mod_lt (L+k-1) hk
    unfold q ceilDiv
    omega
  have he : {g | ¬agree (k*q) g j} = ({j} : Set (Fin L ↪ Fin d))ᶜ := by
    ext g
    simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_singleton_iff]
    exact not_congr ⟨fun h => Function.Embedding.ext fun a => h a (by omega),
      fun h a _ => by rw [h]⟩
  rw [he,measureReal_compl (measurableSet_singleton _),probReal_univ] at H
  change 2/3 ≤ (run β ρ q m g₀ j k).toMeasure.real {j}
  linarith

end Regression

namespace Regression

variable {L m : ℕ}

def privacyBias {ε : ℝ} (he : 0 < ε) : Bias :=
  ⟨min ε 1,lt_min he zero_lt_one,min_le_right _ _⟩

theorem private_recovery {ρ ε : ℝ} (he : 0 < ε) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) {k : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hm : groupSize (privacyBias he) ρ L k d ≤ m)
    (g₀ : Fin L ↪ Fin d) :
    letI : MeasurableSpace (Fin L ↪ Fin d) := ⊤
    (∀ (t : ℕ) (g : Fin L ↪ Fin d) (i : Fin d),
      ProbPureDP (fun s => (cosineBit (privacyBias he) (phase ρ t g i s)).toMeasure)
        (fun _ _ => True) ε) ∧
    ∀ j : Fin L ↪ Fin d, (2/3 : ℝ) ≤
      (run (privacyBias he) ρ (ceilDiv L k) m g₀ j k).toMeasure.real {j} := by
  obtain ⟨hp,hu⟩ := gaussian_upper (privacyBias he) hρ hρ' hk hd hm g₀
  refine ⟨fun t g i => ⟨fun _ => inferInstance,he.le,?_⟩,hu⟩
  intro s s' _ E hE
  refine ((hp t g i).2.2 s s' trivial E hE).trans (mul_le_mul_left ?_ _)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_log (by have := (privacyBias he).property.1; positivity)]
  exact le_trans (by change 1 + min ε 1 ≤ ε + 1; linarith [min_le_left ε 1])
    (Real.add_one_le_exp ε)

end Regression

section SpecAuditWitnesses
open Regression

theorem gaussian_recovery_witness :
    letI : MeasurableSpace (Fin 2 ↪ Fin 4096) := ⊤
    ∀ g₀ j : Fin 2 ↪ Fin 4096, (2/3 : ℝ) ≤
      (run ⟨1,by norm_num⟩ (1/4) 1 204800 g₀ j 2).toMeasure.real {j} := by
  intro g₀ j
  have H : groupSize ⟨1,by norm_num⟩ (1/4) 2 2 4096 ≤ 204800 := by
    unfold groupSize
    apply Nat.ceil_le.mpr
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 49152)
      (by norm_num : (49152 : ℝ) ≤ 2^16)
    rw [Real.log_pow] at hl
    norm_num [ceilDiv] at hl ⊢
    linarith [Real.log_two_lt_d9]
  exact (gaussian_upper _ (by norm_num : (0 : ℝ) < 1/4) le_rfl (by decide : 1 ≤ 2)
    (by decide) H g₀).2 j

end SpecAuditWitnesses

namespace Regression

variable {L m : ℕ}

/-- The batch Bernoulli parameter is the actual marginal after sampling
the independent Gaussian design and response noise, for either bit. -/
theorem report_marginal (β : Bias) (ρ : ℝ) (t : ℕ) (g j : Fin L ↪ Fin d) (i : Fin d)
    (b : Bool) :
    pmfReal (report β ρ t g j i) b =
      ∫ z, pmfReal (cosineBit β (phase ρ t g i (draw ρ j z))) b ∂noise (d+1) 1 := by
  let f := fun z => pmfReal (cosineBit β (phase ρ t g i (draw ρ j z))) true
  have hf : Integrable f (noise (d+1) 1) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z => ?_)
    · apply Measurable.aestronglyMeasurable
      simp only [f,cosineBit,pmfReal_pmfOfReal,bernBit,↓reduceIte,phase,draw,response]
      fun_prop
    · rw [Real.norm_eq_abs,abs_of_nonneg (pmfReal_nonneg _ _)]
      exact pmfReal_le_one _ _
  have he (z) : pmfReal (cosineBit β (phase ρ t g i (draw ρ j z))) false = 1 - f z := by
    simp [f,cosineBit,bernBit]
  cases b
  · simp_rw [he]
    rw [integral_sub (integrable_const _) hf,integral_const,probReal_univ,one_smul]
    simp [report,bernBit,mixed,f]
  · simp [report,bernBit,mixed]

theorem joint_upper {ρ ε : ℝ} (he : 0 < ε) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/4) {k : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hm : groupSize (privacyBias he) ρ L k d ≤ m)
    (g₀ j : Fin L ↪ Fin d) :
    letI : MeasurableSpace (Fin L ↪ Fin d) := ⊤
    let σ := ρ^(L-1)
    let v := fun a : Fin L ↪ Fin d => (1/2 : ℝ) • sparse ρ a
    (2/3 : ℝ) ≤ (run (privacyBias he) ρ (ceilDiv L k) m g₀ j k).toMeasure.real
      {a | ‖v a‖ ≤ 1 ∧
        risk (weight ρ j) σ (weight ρ a) - risk (weight ρ j) σ (weight ρ j) = 0 ∧
        population (sparse ρ j) σ (v a) - population (sparse ρ j) σ (v j) = 0} := by
  let _ : MeasurableSpace (Fin L ↪ Fin d) := ⊤
  refine ((private_recovery he hρ hρ' hk hd hm g₀).2 j).trans (measureReal_mono ?_)
  intro a ha
  obtain rfl : a = j := ha
  refine ⟨?_,sub_self _,sub_self _⟩
  have H : ‖sparse ρ a‖^2 ≤ 16/15 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact weight_bound (by rwa [abs_of_pos hρ]) a
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  nlinarith

end Regression

section SpecAuditWitnesses
open Regression

/-- An input-independent randomized guess cannot meet either Gaussian
accuracy guarantee uniformly, even on the two alternatives above. -/
theorem reject_blind_regression {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (sq : Ω → Vec 4096) (sco : Ω → Packing.E 4096)
    (hw : ∀ z, ‖sco z‖ ≤ 1) :
    let S := fun j : Fin 2 ↪ Fin 4096 => {z |
      risk (weight (1/4) j) (1/4) (sq z) - risk (weight (1/4) j) (1/4) (weight (1/4) j) < 1/64}
    let T := fun j : Fin 2 ↪ Fin 4096 => {z |
      population (sparse (1/4) j) (1/4) (sco z) -
        population (sparse (1/4) j) (1/4) ((1/2 : ℝ) • sparse (1/4) j) < 1/4096000}
    (∀ j, MeasurableSet (S j)) → (∀ j, MeasurableSet (T j)) →
      (¬∀ j, 2/3 ≤ μ.real (S j)) ∧ (¬∀ j, 2/3 ≤ μ.real (T j)) := by
  intro S T hS hT
  obtain ⟨j,j',_,_,hs,ht⟩ := regression_witness
  have test (F : (Fin 2 ↪ Fin 4096) → Set Ω) (hf : ∀ i, MeasurableSet (F i))
      (h : ∀ z, ¬∀ a ∈ ({j,j'} : Set (Fin 2 ↪ Fin 4096)), z ∈ F a) :
      ¬∀ a, 2/3 ≤ μ.real (F a) := by
    intro ha
    have H : F j' ⊆ (F j)ᶜ := by
      intro z hz hz'
      apply h z
      intro a he
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at he
      rcases he with rfl|rfl <;> assumption
    have H' := (ha j').trans (measureReal_mono H)
    rw [measureReal_compl (hf _),probReal_univ] at H'
    linarith [ha j]
  exact ⟨test S hS (fun z => hs (sq z)), test T hT (fun z => ht (sco z) (hw z))⟩

end SpecAuditWitnesses

/-! ## Amplification by random transpositions

Fix an event of the shuffled histogram. Swapping the changed user i with a
user j preserves its indicator. The likelihood difference after this swap
is a product of ratios evaluated at yᵢ and yⱼ. Conditional on yᵢ these
scores are independent across j ≠ i. The score has negative mean, allowing
an exponential bound on its positive part even for heterogeneous channels.
-/
namespace Amplification
open Packing
variable {X : Type*} [Fintype X]

lemma prod_avg (p : Fin n → PMF X) (f : Fin n → X → ℝ) :
    avg (pmfPi p) (fun y => ∏ i, f i (y i)) = ∏ i, avg (p i) (f i) := by
  simp only [avg,pmfPi_real_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => pmfReal (p i) a * f i a)).symm

lemma mgf_sum (p : Fin n → PMF X) (i : Fin n) (f : X → Fin n → X → ℝ)
    {c : ℝ} (hc : ∀ z j, j ≠ i → avg (p j) (fun y => Real.exp (f z j y)) ≤ Real.exp c) :
    avg (pmfPi p) (fun y => Real.exp (∑ j ∈ Finset.univ.erase i, f (y i) j (y j))) ≤
      Real.exp (((n-1 : ℕ) : ℝ) * c) := by
  classical
  let G := fun (z : X) (j : Fin n) (a : X) =>
    if j = i then (if a = z then (1 : ℝ) else 0) else Real.exp (f z j a)
  have he (y : Fin n → X) : Real.exp (∑ j ∈ Finset.univ.erase i, f (y i) j (y j)) =
      ∑ z, ∏ j, G z j (y j) := by
    rw [Finset.sum_eq_single (y i)]
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Real.exp_sum]
      simp only [G,↓reduceIte,one_mul]
      exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    · intro z _ hz
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [G,Ne.symm hz])
    · simp
  simp_rw [he]
  have hw (z : X) : avg (p i) (G z i) = pmfReal (p i) z := by simp [avg,G]
  have H (z : X) : avg (pmfPi p) (fun y => ∏ j, G z j (y j)) ≤
      pmfReal (p i) z * Real.exp (((n-1 : ℕ) : ℝ) * c) := by
    rw [prod_avg,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hw]
    apply mul_le_mul_of_nonneg_left _ (pmfReal_nonneg _ _)
    calc
      _ ≤ ∏ _j ∈ Finset.univ.erase i, Real.exp c := by
        apply prod_le_prod_nonneg
        · intro j hj
          simp only [G,Finset.ne_of_mem_erase hj,↓reduceIte,avg]
          exact Finset.sum_nonneg fun _ _ => mul_nonneg (pmfReal_nonneg _ _) (by positivity)
        · intro j hj
          simpa [G,Finset.ne_of_mem_erase hj] using hc z j (Finset.ne_of_mem_erase hj)
      _ = _ := by simp [Finset.card_erase_of_mem,Real.exp_natCast_mul]
  have ha := Finset.sum_le_sum (s := Finset.univ) fun z _ => H z
  rw [← Finset.sum_mul,pmfReal_sum_one,one_mul] at ha
  unfold avg at ha ⊢
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact ha

def score (a b p : PMF X) (ε : ℝ) (z y : X) :=
  pmfReal p z / pmfReal a z * (pmfReal a y / pmfReal p y - (1+ε) * (pmfReal b y / pmfReal p y))

lemma score_mgf (a b p : PMF X) (z : X) {ε K t : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hk : 1 ≤ K) (ht : 0 < t)
    (ht' : t * (2*K^2)^2 ≤ ε/(2*K))
    (ha : 0 < pmfReal a z) (hp : ∀ y, 0 < pmfReal p y)
    (h₁ : ∀ y, pmfReal a y ≤ K * pmfReal p y)
    (h₂ : ∀ y, pmfReal b y ≤ K * pmfReal p y)
    (h₃ : pmfReal p z ≤ K * pmfReal a z) :
    avg p (fun y => Real.exp (t * score a b p ε z y)) ≤ Real.exp (-(t*ε/(2*K))) := by
  have hk0 : 0 < K := by linarith
  have hm : avg p (score a b p ε z) ≤ -(ε/K) := by
    have H (q : PMF X) : avg p (fun y => pmfReal q y / pmfReal p y) = 1 := by
      unfold avg
      simp_rw [mul_div_cancel₀ _ (hp _).ne']
      exact pmfReal_sum_one q
    unfold score
    rw [avg_scale,avg_sub,H,avg_scale,H]
    have h : 1/K ≤ pmfReal p z / pmfReal a z := by
      rw [div_le_div_iff₀ hk0 ha]; linarith [h₁ z]
    linarith [mul_le_mul_of_nonneg_right h he.le,show ε/K = 1/K*ε by ring]
  have hb (y : X) : |score a b p ε z y| ≤ 2*K^2 := by
    have H₁ := (div_le_iff₀ (hp y)).mpr (h₁ y)
    have H₂ := (div_le_iff₀ (hp y)).mpr (h₂ y)
    have H₃ := (div_le_iff₀ ha).mpr h₃
    have H₄ := div_nonneg (pmfReal_nonneg a y) (hp y).le
    have H₅ := div_nonneg (pmfReal_nonneg b y) (hp y).le
    unfold score
    rw [abs_mul,abs_of_pos (div_pos (hp z) ha)]
    refine (mul_le_mul H₃ (show |pmfReal a y / pmfReal p y - (1+ε) *
      (pmfReal b y / pmfReal p y)| ≤ 2*K from ?_) (abs_nonneg _) hk0.le).trans (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  have hb' : t * (2*K^2) ≤ 1 := by
    have h : ε/(2*K) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hh : 1 ≤ 2*K^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hh (by decide : 2 ≠ (0:ℕ))) ht.le]
  have H (y) : Real.exp (t * score a b p ε z y) ≤
      (t * score a b p ε z y) - (-(1 + (t * (2*K^2))^2)) := by
    have h : |t * score a b p ε z y| ≤ t * (2*K^2) := by
      rw [abs_mul,abs_of_pos ht]; exact mul_le_mul_of_nonneg_left (hb y) ht.le
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h.trans hb'))).2,
      pow_le_pow_left₀ (abs_nonneg _) h 2,sq_abs (t * score a b p ε z y)]
  refine (avg_mono p H).trans (le_trans ?_ (Real.add_one_le_exp _))
  rw [avg_sub,avg_scale,avg_const]
  linarith [mul_le_mul_of_nonneg_left hm ht.le,mul_le_mul_of_nonneg_left ht' ht.le,
    show t*(ε/K) = 2*(t*ε/(2*K)) by ring, show t*(ε/(2*K)) = t*ε/(2*K) by ring]

lemma exchange (p q : Fin n → PMF X) (i j : Fin n) (hji : j ≠ i)
    (hp : ∀ a x, 0 < pmfReal (p a) x) (he : ∀ a, a ≠ i → p a = q a)
    (F : (Fin n → X) → ℝ) (hf : ∀ y, F (y ∘ Equiv.swap i j) = F y) (ε : ℝ) :
    avg (pmfPi p) (fun y => score (p i) (q i) (p j) ε (y i) (y j) * F y) =
      avg (pmfPi p) F - (1+ε) * avg (pmfPi q) F := by
  let e := (Equiv.swap i j).arrowCongr (Equiv.refl X)
  have H (y) : e y = y ∘ Equiv.swap i j := by ext; simp [e]
  unfold avg
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp e (fun y => pmfReal (pmfPi p) y * F y -
    (1+ε) * (pmfReal (pmfPi q) y * F y))]
  apply Finset.sum_congr rfl
  intro y _
  rw [H,hf,pmfPi_real_apply,pmfPi_real_apply,pmfPi_real_apply]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩
  let s := (Finset.univ.erase i).erase j
  have hr (r : Fin n → PMF X) (hr : ∀ a, a ≠ i → p a = r a) :
      ∏ a ∈ s, pmfReal (r a) ((y ∘ Equiv.swap i j) a) = ∏ a ∈ s, pmfReal (p a) (y a) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have hi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
    rw [← hr a hi,Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi (Finset.ne_of_mem_erase ha)]
  unfold s at hr
  simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ hj, hr p (fun _ _ => rfl), hr q he]
  simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,← he j hji,score]
  have hx := hp i (y i)
  have hy := hp j (y j)
  field_simp

theorem amplify (p q : Fin n → PMF X) (i : Fin n)
    (hp : ∀ a x, 0 < pmfReal (p a) x) (he : ∀ a, a ≠ i → p a = q a)
    (F : (Fin n → X) → ℝ) (hf : ∀ j y, F (y ∘ Equiv.swap i j) = F y)
    (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 1) {ε K t δ : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hk : 1 ≤ K) (ht : 0 < t)
    (ht' : t * (2*K^2)^2 ≤ ε/(2*K))
    (hsize : 1 ≤ ((n-1 : ℕ) : ℝ) * t)
    (hδ : Real.exp (((n-1 : ℕ) : ℝ) * (-(t*ε/(2*K)))) ≤ δ)
    (h₁ : ∀ j y, pmfReal (p i) y ≤ K * pmfReal (p j) y)
    (h₂ : ∀ j y, pmfReal (q i) y ≤ K * pmfReal (p j) y)
    (h₃ : ∀ j y, pmfReal (p j) y ≤ K * pmfReal (p i) y) :
    avg (pmfPi p) F ≤ Real.exp ε * avg (pmfPi q) F + δ := by
  let f := fun z j y => t * score (p i) (q i) (p j) ε z y
  let D := avg (pmfPi p) F - (1+ε) * avg (pmfPi q) F
  have H := (mgf_sum p i f (fun z j _ => score_mgf (p i) (q i) (p j) z hε hε'
    hk ht ht' (hp _ _) (hp j) (h₁ j) (h₂ j) (h₃ j _))).trans hδ
  let S := fun y : Fin n → X => ∑ j ∈ Finset.univ.erase i, f (y i) j (y j)
  have heq : avg (pmfPi p) (fun y => S y * F y) = ((n-1 : ℕ) : ℝ) * t * D := by
    have H' (j) (hj : j ∈ Finset.univ.erase i) :
        avg (pmfPi p) (fun y => f (y i) j (y j) * F y) = t * D := by
      unfold f
      simp only [mul_assoc]
      rw [avg_scale,exchange p q i j (Finset.ne_of_mem_erase hj) hp he F (hf j)]
    unfold avg S
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl H').trans ?_
    simp [Finset.card_erase_of_mem,mul_assoc]
  have hD : ((n-1 : ℕ) : ℝ) * t * D ≤ δ := by
    rw [← heq]
    apply le_trans _ H
    apply avg_mono
    intro y
    change S y * F y ≤ Real.exp (S y)
    rcases le_total (S y) 0 with hy|hy
    · exact (mul_nonpos_of_nonpos_of_nonneg hy (hF y).1).trans (Real.exp_pos _).le
    · exact (mul_le_of_le_one_right hy (hF y).2).trans (by linarith [Real.add_one_le_exp (S y)])
  have hd : D ≤ δ := by
    rcases le_total D 0 with h|h
    · exact h.trans (lt_of_lt_of_le (Real.exp_pos _) hδ).le
    · exact (le_mul_of_one_le_left h hsize).trans hD
  have hn : 0 ≤ avg (pmfPi q) F :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (pmfReal_nonneg _ _) (hF _).1
  unfold D at hd
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp ε) hn]

end Amplification

/-! ## Finite sign reports

A biased product of signs is unbiased before truncation. Replace high
likelihood draws with fresh fair signs, and mix the result equally with
the fair product law. Decoding multiplies by two to undo the mixing.
All k vectors travel together, so no independence across shuffled
coordinates is assumed.
-/
namespace SignTuple
open Packing Amplification
variable {k : ℕ}

abbrev Msg (d k : ℕ) := Fin k → Fin d → Bool
def sgn (b : Bool) : ℝ := if b then 1 else -1

def coin (x : Ball d) (j : Fin d) : PMF Bool :=
  have h := coord x j
  pmfOfReal (bernBit ((1+x.val j)/2)) (bernBit_nonneg (by nlinarith) (by nlinarith))
    (bernBit_sum_one _)

def zero (d : ℕ) : Ball d := ⟨0,by simp⟩
def raw (k : ℕ) (x : Ball d) : PMF (Msg d k) :=
  pmfPi fun _ => pmfPi (coin x)
def base (d k : ℕ) := raw k (zero d)
def tilt (x : Ball d) (y : Msg d k) :=
  ∏ i, ∏ j, (1 + x.val j * sgn (y i j))

lemma coin_mass (x : Ball d) (j : Fin d) (b : Bool) :
    pmfReal (coin x j) b = (1 + x.val j * sgn b) / 2 := by
  cases b <;> simp [coin,bernBit,sgn]; ring

lemma base_pos (y : Msg d k) : 0 < pmfReal (base d k) y := by
  simp [base,raw,pmfPi_real_apply,coin_mass,zero]

lemma factor (x : Ball d) (y : Msg d k) :
    pmfReal (raw k x) y = pmfReal (base d k) y * tilt x y := by
  simp only [base,raw,tilt,pmfPi_real_apply,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  simp [coin_mass,zero]
  ring

lemma moment_coin (x : Ball d) (j : Fin d) :
    avg (coin (zero d) j) (fun b => (1 + x.val j * sgn b)^32) ≤
      Real.exp (512 * (x.val j)^2) := by
  have H := hoeffding_mgf_bernoulli (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) (64 * x.val j)
  have he (r : ℝ) (hr : 0 ≤ 1 + r) : (1+r)^32 ≤ Real.exp (32*r) := by
    have H' := pow_le_pow_left₀ hr (show 1+r ≤ Real.exp r by linarith [Real.add_one_le_exp r]) 32
    rw [← Real.exp_natCast_mul] at H'
    simpa using H'
  have h := coord x j
  rw [avg,Fintype.sum_bool,coin_mass,coin_mass]
  simp [zero,sgn]
  rw [show 64 * x.val j * (1-1/2) = 32*x.val j by ring,
      show -(64*x.val j) * (1/2) = 32*(-x.val j) by ring,
      show (64*x.val j)^2/8 = 512*(x.val j)^2 by ring] at H
  linarith [he (x.val j) (by nlinarith),he (-x.val j) (by nlinarith)]

lemma moment (x : Ball d) (k : ℕ) : avg (base d k) (fun y => (tilt x y)^32) ≤
    Real.exp (512 * k) := by
  simp only [base,raw,tilt,← Finset.prod_pow]
  rw [prod_avg (fun _ : Fin k => pmfPi (coin (zero d))) (fun _ y => ∏ j, (1+x.val j*sgn (y j))^32)]
  have H : avg (pmfPi (coin (zero d))) (fun y => ∏ j, (1+x.val j*sgn (y j))^32)
      ≤ Real.exp 512 := by
    rw [prod_avg (coin (zero d)) (fun j b => (1+x.val j*sgn b)^32)]
    refine le_trans (prod_le_prod_nonneg _ _ _ (fun j _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (pmfReal_nonneg _ _) (by positivity)) (fun j _ => moment_coin x j)) ?_
    rw [← Real.exp_sum,← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (by linarith [x.property])
  rw [Finset.prod_const, Finset.card_univ,Fintype.card_fin, mul_comm,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (pmfReal_nonneg _ _) (Finset.prod_nonneg fun _ _ => by positivity)) H k

def cap (k : ℕ) := Real.exp (512 * k)
def drop (x : Ball d) (y : Msg d k) := if cap k < tilt x y then pmfReal (raw k x) y else 0
def lost (k : ℕ) (x : Ball d) := ∑ y : Msg d k, drop x y
def mass (x : Ball d) (y : Msg d k) :=
  (pmfReal (raw k x) y - drop x y + (1 + lost k x) * pmfReal (base d k) y) / 2

lemma drop_range (x : Ball d) (y : Msg d k) :
    0 ≤ drop x y ∧ drop x y ≤ pmfReal (raw k x) y := by
  unfold drop
  split <;> simp [pmfReal_nonneg]

lemma lost_range (k : ℕ) (x : Ball d) : 0 ≤ lost k x ∧ lost k x ≤ 1 :=
  ⟨Finset.sum_nonneg fun _ _ => (drop_range _ _).1,
   (Finset.sum_le_sum fun _ _ => (drop_range _ _).2).trans_eq (pmfReal_sum_one _)⟩

lemma tail_bound (k : ℕ) (x : Ball d) : lost k x ≤ Real.exp (-(15360 * k)) := by
  have H (y : Msg d k) : drop x y * (cap k)^31 ≤ pmfReal (base d k) y * (tilt x y)^32 := by
    unfold drop
    split
    next h =>
      rw [factor,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (base_pos _).le
      have hcap : 0 < cap k := Real.exp_pos _
      calc
        _ ≤ tilt x y * (tilt x y)^31 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcap.le h.le _) (hcap.trans h).le
        _ = _ := by rw [← pow_succ']
    · rw [zero_mul]; exact mul_nonneg (base_pos _).le (by positivity)
  have hc : 0 < cap k := Real.exp_pos _
  apply le_of_mul_le_mul_right _ (pow_pos hc 31)
  unfold lost
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun y _ => H y)).trans ((moment x k).trans_eq ?_)
  rw [cap,← Real.exp_natCast_mul,← Real.exp_add]
  push_cast
  ring_nf

lemma mass_range (x : Ball d) (y : Msg d k) :
    pmfReal (base d k) y / 2 ≤ mass x y ∧
    mass x y ≤ 2 * cap k * pmfReal (base d k) y := by
  have h := base_pos y
  have ht := Real.one_le_exp (show 0 ≤ 512 * (k : ℝ) by positivity)
  change 1 ≤ cap k at ht
  have h' : pmfReal (raw k x) y - drop x y ≤ cap k * pmfReal (base d k) y := by
    unfold drop
    split
    · nlinarith
    next he =>
      rw [factor,sub_zero,mul_comm]
      exact mul_le_mul_of_nonneg_right (not_lt.mp he) h.le
  unfold mass
  have hl := lost_range k x
  constructor <;> nlinarith [(drop_range x y).2]

def channel (k : ℕ) (x : Ball d) : PMF (Msg d k) :=
  pmfOfReal (mass x) (fun y => (half_pos (base_pos y)).le.trans (mass_range x y).1) (by
    simp only [mass,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,pmfReal_sum_one, lost]
    ring)

lemma positive (x : Ball d) (y : Msg d k) : 0 < pmfReal (channel k x) y := by
  rw [channel,pmfReal_pmfOfReal]
  exact (half_pos (base_pos y)).trans_le (mass_range x y).1

lemma ratio (x x' : Ball d) (y : Msg d k) :
    pmfReal (channel k x) y ≤ (4 * cap k) * pmfReal (channel k x') y := by
  rw [channel,channel,pmfReal_pmfOfReal,pmfReal_pmfOfReal]
  have hc : 0 < cap k := Real.exp_pos _
  linarith [(mass_range x y).2,mul_le_mul_of_nonneg_left (mass_range x' y).1 hc.le]

def pack (y : Msg d k) : BoundedMultiset (Msg d k) 1 := ⟨{y},by simp⟩

def protocol (n d k : ℕ) : ShuffleProtocol (Ball d) Unit (Msg d k) n 1 :=
  ⟨PMF.pure (),fun _ _ x => (channel k x).map pack⟩

def observe (y : Fin n → Msg d k) := ((),shuffleHist (fun i => pack (y i)))

lemma mapped {X Y : Type*} [Fintype X] [Fintype Y] (p : Fin n → PMF X) (f : X → Y) :
    pmfPi (fun i => (p i).map f) = (pmfPi p).map (fun y i => f (y i)) := by
  classical
  ext z
  simp only [pmfPi_apply,PMF.map_apply,tsum_fintype]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  split
  next h => subst z; simp
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma view_eq (D : Fin n → Ball d) (k : ℕ) :
    (protocol n d k).shuffleViewPMF D =
      (pmfPi (fun i => channel k (D i))).map observe := by
  unfold ShuffleProtocol.shuffleViewPMF ShuffleProtocol.rawJointPMF protocol jointPMF
  simp only [PMF.pure_bind,PMF.map_comp]
  rw [mapped]
  simp only [PMF.map_comp]
  rfl

lemma observe_swap (i j : Fin n) (y : Fin n → Msg d k) :
    observe (y ∘ Equiv.swap i j) = observe y := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  exact Equiv.sum_comp (Equiv.swap i j) (fun a => (pack (y a)).val)

open Classical in
theorem private_view (hn : 1 ≤ n) {ε δ t : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (ht : 0 < t)
    (ht' : t * (2*(4 * cap k)^2)^2 ≤ ε/(2*(4 * cap k)))
    (hsize : 1 ≤ ((n-1 : ℕ) : ℝ) * t)
    (hδ : Real.exp (((n-1 : ℕ) : ℝ) * (-(t*ε/(2*(4 * cap k))))) ≤ δ) :
    (protocol n d k).IsShuffleDP ε δ := by
  let _ : MeasurableSpace (Unit × BoundedMultiset (Msg d k) (n*1)) := ⊤
  have hd0 := (Real.exp_pos _).le.trans hδ
  refine ⟨fun _ => inferInstance, hε.le,hd0,?_⟩
  intro D E ha S _
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ∀ j, j ≠ i → D j = E j := by
    by_cases h : D = E
    · exact ⟨⟨0, hn⟩, fun _ _ => by rw [h]⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine ⟨i, fun j hj => ?_⟩
    by_contra he
    unfold HammingAdj HammingDist hammingDist at ha
    exact hj (Finset.card_le_one.mp ha j (by simp [he]) i (by simp [hi]))
  let F := fun y : Fin n → Msg d k => if observe y ∈ S then (1 : ℝ) else 0
  have H (X : Fin n → Ball d) : ((protocol n d k).shuffleViewPMF X).toMeasure.real S =
      avg (pmfPi fun j => channel k (X j)) F := by
    rw [view_eq,measureReal_def,PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
      (Set.to_countable _).measurableSet,pmf_toMeasure_apply_finset]
    simp [F,avg]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_ofReal hd0]
  have hk : 1 ≤ 4 * cap k := by
    unfold cap
    linarith [Real.one_le_exp (show (0 : ℝ) ≤ 512 * k by positivity)]
  change ((protocol n d k).shuffleViewPMF D).toMeasure.real S ≤
    Real.exp ε * ((protocol n d k).shuffleViewPMF E).toMeasure.real S + δ
  rw [H,H]
  exact amplify _ _ i (fun _ => positive _) (fun j hj => by rw [hi j hj]) F
    (fun j y => by simp [F,observe_swap]) (fun y => by unfold F; split <;> norm_num)
    hε hε' hk ht ht' hsize hδ (fun _ => ratio _ _) (fun _ => ratio _ _) (fun _ => ratio _ _)

lemma avg_add {X : Type*} [Fintype X] (p : PMF X) (f g : X → ℝ) :
    avg p (fun y => f y + g y) = avg p f + avg p g := by
  simp [avg,mul_add,Finset.sum_add_distrib]

lemma squares {X : Type*} [Fintype X] (p : Fin n → PMF X) (f : X → ℝ) (a : ℝ) :
    avg (pmfPi p) (fun y => ((∑ i, f (y i)) - a)^2) ≤
      (∑ i, avg (p i) (fun x => (f x)^2)) + ((∑ i, avg (p i) f) - a)^2 := by
  let r := fun i x => f x - avg (p i) f
  let b := (∑ i, avg (p i) f) - a
  have hr (i) : avg (p i) (r i) = 0 := by unfold r; rw [avg_sub,avg_const,sub_self]
  have h₂ : avg (pmfPi p) (fun y => (∑ i, r i (y i))^2) = ∑ i, avg (p i) (fun x => (r i x)^2) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [avg_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [avg_sum,Finset.sum_eq_single i]
    · exact avg_pi p i (fun x => r i x * r i x)
    · intro j _ hj
      simp only [avg,pmfPi_real_apply]
      exact cross_zero (fun k => pmfReal (p k)) j i hj (r j) (r i) (hr j)
    · simp
  have h₁ : avg (pmfPi p) (fun y => ∑ i, r i (y i)) = 0 := by
    rw [avg_sum]
    exact Finset.sum_eq_zero fun i _ => (avg_pi p i (r i)).trans (hr i)
  have he (y : Fin n → X) : ((∑ i, f (y i)) - a)^2 =
      (∑ i, r i (y i))^2 + 2*b*(∑ i, r i (y i)) + b^2 := by
    simp only [r,b,Finset.sum_sub_distrib]
    ring
  simp_rw [he]
  rw [avg_add,avg_add,avg_scale,avg_const,h₂,h₁,mul_zero,add_zero]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  have hx (x : X) : (r i x)^2 = (f x)^2 - 2*avg (p i) f * f x + (avg (p i) f)^2 := by
    unfold r; ring
  simp_rw [hx]
  rw [avg_add,avg_sub,avg_scale,avg_const]
  nlinarith [sq_nonneg (avg (p i) f)]

def read (j : Fin d) (y : Msg d k) := (2 / (k : ℝ)) * ∑ i, sgn (y i j)

lemma sgn_mean (x : Ball d) (j : Fin d) :
    avg (pmfPi (coin x)) (fun v => sgn (v j)) = x.val j := by
  rw [avg_pi,avg,Fintype.sum_bool,coin_mass,coin_mass]
  simp [sgn]
  ring

lemma read_mean (hk : 0 < k) (x : Ball d) (j : Fin d) :
    avg (raw k x) (read j) = 2*x.val j := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold read raw
  rw [avg_scale,avg_sum]
  have h (i : Fin k) : avg (pmfPi fun _ : Fin k => pmfPi (coin x)) (fun y => sgn (y i j)) = x.val j :=
    (avg_pi (fun _ : Fin k => pmfPi (coin x)) i (fun v => sgn (v j))).trans (sgn_mean x j)
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma read_sq (hk : 0 < k) (x : Ball d) (j : Fin d) :
    avg (raw k x) (fun y => (read j y)^2) ≤ 4 / k + 4*(x.val j)^2 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have H := squares (fun _ : Fin k => pmfPi (coin x)) (fun v => sgn (v j)) 0
  have he (v : Fin d → Bool) : sgn (v j)^2 = 1 := by unfold sgn; split <;> norm_num
  simp only [he,sgn_mean,sub_zero,avg_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at H
  simp only [read,mul_pow]
  rw [avg_scale]
  refine (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans ?_
  field_simp
  exact le_of_eq (by ring)

lemma read_bound (hk : 0 < k) (j : Fin d) (y : Msg d k) : |read j y| ≤ 2 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold read
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2/(k : ℝ))]
  have H (i : Fin k) : |sgn (y i j)| ≤ 1 := by unfold sgn; split <;> norm_num
  have h := (Finset.abs_sum_le_sum_abs (fun i => sgn (y i j)) Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => H i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/(k : ℝ))).trans_eq
    (div_mul_cancel₀ _ hk'.ne')

lemma bias (hk : 0 < k) (x : Ball d) (j : Fin d) :
    |avg (channel k x) (read j) - x.val j| ≤ lost k x := by
  have he : avg (channel k x) (read j) =
      (avg (raw k x) (read j) - (∑ y : Msg d k, drop x y * read j y) +
        (1 + lost k x) * avg (base d k) (read j)) / 2 := by
    simp only [avg,channel,pmfReal_pmfOfReal,mass,Finset.mul_sum,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have H := (Finset.abs_sum_le_sum_abs (fun y : Msg d k => drop x y * read j y) Finset.univ).trans
    (Finset.sum_le_sum (g := fun y => drop x y * 2) (fun y _ => by
      rw [abs_mul,abs_of_nonneg (drop_range x y).1]
      exact mul_le_mul_of_nonneg_left (read_bound hk j y) (drop_range x y).1))
  rw [← Finset.sum_mul] at H
  rw [he,read_mean hk,base,read_mean hk]
  simp only [zero,Pi.zero_apply,mul_zero,add_zero]
  unfold lost
  exact abs_le.mpr ⟨by linarith [(abs_le.mp H).2],by linarith [(abs_le.mp H).1]⟩

lemma channel_sq (hk : 0 < k) (x : Ball d) (j : Fin d) :
    avg (channel k x) (fun y => (read j y)^2) ≤ 6/k + 2*(x.val j)^2 := by
  let f := fun y : Msg d k => (read j y)^2
  calc
    _ ≤ avg (raw k x) f / 2 + avg (base d k) f := by
      unfold avg
      rw [Finset.sum_div,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro y _
      rw [channel,pmfReal_pmfOfReal]
      have h : mass x y ≤ pmfReal (raw k x) y / 2 + pmfReal (base d k) y := by
        unfold mass
        linarith [(drop_range x y).1,mul_le_mul_of_nonneg_right (lost_range k x).2 (base_pos y).le]
      exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by unfold f; ring)
    _ ≤ _ := by
      have H := read_sq hk (zero d) j
      simp only [zero,Pi.zero_apply] at H
      unfold f base zero
      have h := read_sq hk x j
      simp only [div_eq_mul_inv] at h H ⊢
      linarith

lemma error (D : Fin n → Ball d) (hn : 0 < n) (hk : 0 < k) (hkd : k ≤ d)
    (hkn : k ≤ n) (ht : Real.log n ≤ 15360*k) :
    avg (pmfPi fun i => channel k (D i))
      (fun y => sqL2Dist d (fun j => ∑ i, read j (y i)) (target D)) ≤
      9 * (n : ℝ) * d / k := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let p := fun i => channel k (D i)
  have he (j : Fin d) : |(∑ i, avg (p i) (read j)) - target D j| ≤ 1 := by
    unfold target
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h (i : Fin n) : |avg (p i) (read j) - (D i).val j| ≤ (n : ℝ)⁻¹ := by
      refine (bias hk (D i) j).trans ((tail_bound k (D i)).trans ?_)
      rw [Real.exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le hn' ((Real.log_le_iff_le_exp hn').mp ht)
    simpa [hn.ne'] using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  have hs (j : Fin d) : avg (pmfPi p) (fun y => ((∑ i, read j (y i)) - target D j)^2) ≤
      (∑ i, (6/(k : ℝ) + 2*((D i).val j)^2)) + 1 := by
    refine (squares p (read j) _).trans (add_le_add (Finset.sum_le_sum fun i _ =>
      channel_sq hk (D i) j) ?_)
    simpa using pow_le_pow_left₀ (abs_nonneg _) (he j) 2
  unfold sqL2Dist
  rw [avg_sum]
  refine (Finset.sum_le_sum (fun j _ => hs j)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  have hu (i : Fin n) : ∑ j : Fin d, (6 / (k : ℝ) + 2*((D i).val j)^2) ≤
      d * (6 / (k : ℝ)) + 2 := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    linarith [(D i).property]
  refine (add_le_add (Finset.sum_le_sum (fun i _ => hu i)) le_rfl).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp
  have hd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hn'' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  nlinarith [mul_le_mul_of_nonneg_left hd' hn'.le,
    mul_le_mul_of_nonneg_right hn'' (Nat.cast_nonneg (α := ℝ) d)]

def total (j : Fin d) : Multiset (Msg d k) →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (read j))

def analyze (n : ℕ) (_ : Unit) (h : BoundedMultiset (Msg d k) (n*1)) : Measure (Vec d) :=
  Measure.dirac fun j => (1 / (n : ℝ)) * total j h.val

instance (w : Unit) (h : BoundedMultiset (Msg d k) (n * 1)) :
    IsProbabilityMeasure (analyze n w h) := by unfold analyze; infer_instance

theorem single_error (D : Fin n → Ball d) (hn : 0 < n) (hk : 0 < k) (hkd : k ≤ d)
    (hkn : k ≤ n) (ht : Real.log n ≤ 15360*k) :
    singleRisk (protocol n d k) (analyze n) D ≤ ENNReal.ofReal (9 * (n : ℝ) * d / k) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let f := fun wh : Unit × BoundedMultiset (Msg d k) (n*1) =>
    sqL2Dist d (fun j => total j wh.2.val) (target D)
  let P := (protocol n d k).shuffleViewPMF D
  have he : singleRisk (protocol n d k) (analyze n) D = ENNReal.ofReal (avg P f) := by
    unfold singleRisk avg
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (f := fun x => pmfReal P x * f x) (fun _ _ =>
      mul_nonneg (pmfReal_nonneg _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    apply Finset.sum_congr rfl
    intro wh _
    rw [analyze,lintegral_dirac,ENNReal.ofReal_mul (pmfReal_nonneg _ _),
      pmfReal,ENNReal.ofReal_toReal (P.apply_ne_top _),mul_left_comm,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    unfold f sqL2Dist
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  rw [he,show P = _ from view_eq D k,avg_map]
  apply ENNReal.ofReal_le_ofReal
  have H (y : Fin n → Msg d k) (j : Fin d) : total j (observe y).2.val = ∑ i, read j (y i) := by
    change total j (∑ i, ({y i} : Multiset (Msg d k))) = _
    rw [map_sum]
    simp [total]
  simp only [f,H]
  exact error D hn hk hkd hkn ht

def length (n : ℕ) := ⌈Real.log n / 15360⌉₊
def bound (n : ℕ) := 4 * cap (length n)

open Classical in
lemma calibration {ε p : ℝ} (hn : 160 ≤ n) (he : 0 < ε) (he' : ε ≤ 1) (hp : 2 ≤ p)
    (hs : 16 * (bound n)^6 * (p * Real.log n) ≤ ((n-1 : ℕ) : ℝ) * ε^2) :
    (protocol n d (length n)).IsShuffleDP ε ((n : ℝ)^(-p)) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let K := bound n
  have hK : 1 ≤ K := by
    unfold K bound cap
    linarith [Real.one_le_exp (show 0 ≤ 512 * (length n : ℝ) by positivity)]
  have hk : 0 < K := by linarith
  let t := ε / (8 * K^5)
  have ht : 0 < t := by unfold t; positivity
  have H : p * Real.log n ≤ ((n-1 : ℕ) : ℝ) * (t*ε/(2*K)) := by
    unfold t
    change 16 * K^6 * _ ≤ _ at hs
    field_simp
    linarith
  refine private_view (by omega) he he' ht ?_ ?_ ?_
  · change t * (2*K^2)^2 ≤ ε/(2*K)
    unfold t
    field_simp
    norm_num
  · have H' : 1 ≤ p * Real.log n := by nlinarith [log_ge_one hn]
    refine H'.trans (H.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [Real.rpow_def_of_pos hn0]
    apply Real.exp_le_exp.mpr
    change ((n-1 : ℕ) : ℝ) * (-(t*ε/(2*K))) ≤ _
    linarith

open Filter Asymptotics in
lemma eventual_size {ε p : ℝ} (he : 0 < ε) (hp : 2 ≤ p) :
    ∀ᶠ n : ℕ in atTop, 16 * (bound n)^6 * (p * Real.log n) ≤
      ((n-1 : ℕ) : ℝ) * ε^2 := by
  have hp0 : 0 < p := by linarith
  let C := (4 : ℝ)^6 * Real.exp 3072
  have hC : 0 < C := by unfold C; positivity
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def
    (by positivity : 0 < ε^2 / (32*C*p))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht, eventually_ge_atTop 160] with n H hn
  have hl : 0 < Real.log n := by linarith [log_ge_one hn]
  have hn' : (160 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  simp only [Real.norm_eq_abs, abs_of_pos hl, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] at H
  have hb : (bound n)^6 ≤ C * Real.sqrt n := by
    unfold bound cap C
    rw [mul_pow,← Real.exp_natCast_mul, mul_assoc,Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hn0,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    unfold length
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ Real.log n / 15360 by positivity)]
  calc
    _ ≤ 16 * (C * Real.sqrt n) * (p * (ε^2/(32*C*p) * Real.sqrt n)) := by gcongr
    _ = (n : ℝ) / 2 * ε^2 := by
      field_simp
      nlinarith [Real.sq_sqrt hn0.le]
    _ ≤ _ := by
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end SignTuple

open Filter Asymptotics
open Classical in
theorem single_upper_all {ε p : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hp : 2 ≤ p) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, Real.log n ≤ (d : ℝ) →
      let P := SignTuple.protocol n d (SignTuple.length n)
      P.IsShuffleDP ε ((n : ℝ)^(-p)) ∧ ∀ D, singleRisk P (SignTuple.analyze n) D ≤
        ENNReal.ofReal (138240 * (n : ℝ) * d / Real.log n) := by
  filter_upwards [SignTuple.eventual_size he hp, eventually_ge_atTop 160] with n H hn
  intro d hd P
  have hl : 0 < Real.log n := by linarith [log_ge_one hn]
  let k := SignTuple.length n
  have ht : Real.log n ≤ 15360*k := by
    have hc : Real.log n / 15360 ≤ k := Nat.le_ceil _
    linarith
  have hk : 0 < k := Nat.cast_pos.mp (show 0 < (k : ℝ) by linarith)
  have hkd : k ≤ d := Nat.ceil_le.mpr (by linarith)
  have hkn : k ≤ n := Nat.ceil_le.mpr (by linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) n)])
  refine ⟨SignTuple.calibration hn he he' hp H,fun D =>
    (SignTuple.single_error D (by omega) hk hkd hkn ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [div_le_div_iff₀ (by positivity) hl]
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (n : ℝ)*d by positivity)]

open Classical in
theorem single_upper {ε p : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hp : 2 ≤ p) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, Real.log n ≤ (d : ℝ) → d ≤ n →
      let P := SignTuple.protocol n d (SignTuple.length n)
      P.IsShuffleDP ε ((n : ℝ)^(-p)) ∧ ∀ D, singleRisk P (SignTuple.analyze n) D ≤
        ENNReal.ofReal (138240 * (n : ℝ) * d / Real.log n) := by
  filter_upwards [single_upper_all he he' hp] with n H
  exact fun d hd _ => H d hd

open Classical in
/-- The two inequalities quantify over all competitors in the respective
classes. Each comparison uses a fixed protocol on the upper-bound side.
Inequalities are in sum MSE units, so the RMSE factors are squared. -/
theorem shuffle_two_sided {ε p : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hp : 2 ≤ p) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, Real.log n ≤ (d : ℝ) → d ≤ n →
      let δ := (n : ℝ)^(-p)
      let P := SignTuple.protocol n d (SignTuple.length n)
      (∃ (B : ℕ) (v : ℝ≥0), ProbApproxDP (law (d := d) (n := n) B v) HammingAdj ε δ ∧
        ∀ {W M : Type} [Fintype W] [Fintype M] [DecidableEq M]
          (Q : ShuffleProtocol (Ball d) W M n 1)
          (A : W → BoundedMultiset M (n * 1) → Measure (Vec d))
          [∀ w h, IsProbabilityMeasure (A w h)], Q.IsShuffleDP ε δ →
          ∃ D, ∀ X : Fin n → Ball d,
            ENNReal.ofReal ((gapFactor n ε p)^2) * sumRisk B v X ≤ singleRisk Q A D) ∧
      P.IsShuffleDP ε δ ∧
        ∀ {Y : Type*} [MeasurableSpace Y] (Q : (Fin n → Ball d) → Measure Y),
          ProbApproxDP Q HammingAdj ε δ → ∀ A : Y → Vec d, Measurable A →
          ∃ D, ∀ X : Fin n → Ball d,
            singleRisk P (SignTuple.analyze n) X ≤
              ENNReal.ofReal ((70000 * Real.sqrt n / Real.log n)^2) *
                ∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D := by
  filter_upwards [single_upper he he' hp, eventually_ge_atTop 160] with n H hn
  intro d hd hu δ P
  obtain ⟨hP,hU⟩ := H d hd hu
  refine ⟨shuffle_gap hn hd hu he he' hp,hP,?_⟩
  intro Y _ Q hQ A hA
  obtain ⟨D,hD⟩ := (multi_two_sided hn hd hu he he' hp).2 Q hQ A hA
  refine ⟨D,fun X => (hU X).trans (le_trans ?_ (mul_le_mul_right hD _))⟩
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hl : 0 < Real.log n := by linarith [log_ge_one hn]
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith [show 0 ≤ (n : ℝ) * d by positivity]

section SpecAuditWitnesses

open Classical in
theorem two_sided_witness :
    let N := ⌈Real.exp 10000⌉₊
    let δ := (N : ℝ)^(-(2 : ℝ))
    let P := SignTuple.protocol N 12000 1
    P.IsShuffleDP 1 δ ∧
    (∃ D, ENNReal.ofReal (10^12) ≤ singleRisk P (SignTuple.analyze N) D) ∧
    (∀ D, singleRisk P (SignTuple.analyze N) D ≤ ENNReal.ofReal (108000 * N)) ∧
    ∃ B v, ProbApproxDP (law (d := 12000) (n := N) B v) HammingAdj 1 δ ∧
      (∃ D : Fin N → Ball 12000, ENNReal.ofReal 3000 ≤ sumRisk B v D) ∧
      (∀ D : Fin N → Ball 12000, sumRisk B v D ≤ ENNReal.ofReal (10^11)) := by
  intro N δ P
  have hn : Real.exp 10000 ≤ (N : ℝ) := Nat.le_ceil _
  have hn0 := (Real.exp_pos _).trans_le hn
  have h₁ : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h₂ : (2 : ℝ)^100 ≤ Real.exp 100 := by
    simpa using (pow_le_pow_left₀ (by norm_num) h₁ 100).trans_eq (Real.exp_natCast_mul 100 1).symm
  have hn' : 10^25 ≤ (N : ℝ) :=
    le_trans (by norm_num) (h₂.trans ((Real.exp_le_exp.mpr (by norm_num)).trans hn))
  have hN : 12000 ≤ N := by exact_mod_cast (show (12000 : ℝ) ≤ N by linarith)
  have hlo := (Real.le_log_iff_exp_le hn0).mpr hn
  have hhi : Real.log N ≤ 10001 := by
    rw [Real.log_le_iff_le_exp hn0,show (10001 : ℝ) = 10000+1 by norm_num,Real.exp_add]
    have hc : (N : ℝ) < Real.exp 10000 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 10000)]
  have hl : SignTuple.length N = 1 := by
    have H : 0 < SignTuple.length N := Nat.ceil_pos.mpr (by linarith)
    have H' : SignTuple.length N ≤ 1 := Nat.ceil_le.mpr (by push_cast; linarith)
    omega
  have hc : 16 * (SignTuple.bound N)^6 * (2 * Real.log N) ≤
      ((N-1 : ℕ) : ℝ) * (1 : ℝ)^2 := by
    rw [SignTuple.bound,hl,SignTuple.cap,mul_pow,← Real.exp_natCast_mul,
      Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
    push_cast
    have he : Real.exp 3072 * Real.exp 100 ≤ (N : ℝ) := by
      rw [← Real.exp_add]; exact (Real.exp_le_exp.mpr (by norm_num)).trans hn
    have H := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos 3072).le
    have G := mul_le_mul_of_nonneg_left hhi (Real.exp_pos 3072).le
    norm_num at H G ⊢
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3072)]
  have hP := SignTuple.calibration (d := 12000) (by omega : 160 ≤ N)
    (by norm_num : (0 : ℝ) < 1) le_rfl (le_refl 2) hc
  rw [hl] at hP
  have hδ : δ ≤ 1/(N : ℝ)^2 := by
    unfold δ
    rw [Real.rpow_neg hn0.le,one_div]
    norm_num
  have hd : Real.log N ≤ ((12000 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨D,hD⟩ := single_full_range (by omega) hd hN P (SignTuple.analyze N) hP le_rfl hδ
  obtain ⟨⟨B,v,hB,hU⟩,hL⟩ := multi_two_sided (by omega) hd hN
    (by norm_num : (0 : ℝ) < 1) le_rfl (le_refl 2)
  obtain ⟨X,hX⟩ := hL _ hB (decode N B) (measurable_of_countable _)
  refine ⟨hP,⟨D,(ENNReal.ofReal_le_ofReal ?_).trans hD⟩,?_,B,v,hB,
    ⟨X,(ENNReal.ofReal_le_ofReal ?_).trans hX⟩,fun Y => (hU Y).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have : 0 < Real.log N := by linarith
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  · intro Y
    refine (SignTuple.single_error Y (by omega) (by decide : 0 < 1) (by decide)
      (by omega) (by push_cast; linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    exact le_of_eq (by ring)
  · push_cast
    linarith
  · push_cast
    linarith
end SpecAuditWitnesses

namespace Environment

variable {n k : ℕ} {X R Z : Type*} [MeasurableSpace R] [MeasurableSpace Z]

/-- A deterministic peer strategy may adapt all the other messages jointly to
the entire public history. Fixing the peers' random tape gives this case. -/
structure Strategy (n k : ℕ) (Z : Type*) [MeasurableSpace Z] where
  play : ∀ t : Fin k, Fin n → (Fin t.val → Fin n → Z) → Z
  meas : ∀ t j, Measurable (play t j)

def replace (P : BlackboardProtocol n k X R Z) (i : Fin n) (E : Strategy n k Z) :
    BlackboardProtocol n k X R Z where
  ρ := P.ρ
  hρ_prob := P.hρ_prob
  f t j x r h := if j = i then P.f t j x r h else E.play t j h
  hf_meas t j x := by
    by_cases h : j = i
    · simp only [h, ite_true]
      exact P.hf_meas t i x
    · simp only [h, ite_false]
      exact (E.meas t j).comp measurable_snd

def law (P : BlackboardProtocol n k X R Z) (i : Fin n) (E : Strategy n k Z) (x : X) :=
  (replace P i E).transcriptMeasure (fun _ => x)

/-- A necessary privacy condition obtained by restricting the adaptive
environments in the paper to deterministic strategies. -/
def Private (P : BlackboardProtocol n k X R Z) (ε δ : ℝ) :=
  ∀ i E, ProbApproxDP (law P i E) (fun _ _ => True) ε δ

variable (P : BlackboardProtocol n 1 X R Z)

def report (i : Fin n) (x : X) (r : R) := P.f 0 i x r Fin.elim0

lemma report_meas (i : Fin n) (x : X) : Measurable (report P i x) :=
  (P.hf_meas 0 i x).comp (measurable_id.prodMk measurable_const)

def channel (i : Fin n) (x : X) := (P.ρ i).map (report P i x)

instance channel_prob (i : Fin n) (x : X) : IsProbabilityMeasure (channel P i x) := by
  have := P.hρ_prob i
  exact ⟨by rw [channel, Measure.map_apply (report_meas P i x) MeasurableSet.univ]; simp⟩

def broadcast [Nonempty Z] : SeqLDPProtocol n 1 X Z where
  bot := Classical.arbitrary Z
  batch _ _ := Finset.univ
  hbatch_meas _ _ := by simp
  hdisj _ a b h := (h (Subsingleton.elim a b)).elim
  Q _ i _ := channel P i
  hQ_meas _ _ _ := measurable_const
  hQ_prob _ _ _ _ := inferInstance

lemma marginal (i : Fin n) (E : Strategy n 1 Z) (x : X) :
    (law P i E x).map (fun z => z 0 i) = channel P i x := by
  have := P.hρ_prob
  unfold law BlackboardProtocol.transcriptMeasure channel
  rw [Measure.map_map (by fun_prop) ((replace P i E).execFull_measurable _)]
  have he : ((fun z : Fin 1 → Fin n → Z => z 0 i) ∘
      (replace P i E).execFull (fun _ => x)) = report P i x ∘ Function.eval i := by
    funext r
    change Fin.snoc (α := fun _ => Fin n → Z) Fin.elim0
      (fun j => (replace P i E).f 0 j x (r j) Fin.elim0) (Fin.last 0) i = _
    rw [Fin.snoc_last]
    simp [replace,report]
  rw [he, ← Measure.map_map (report_meas P i x) (measurable_pi_apply i)]
  change ((Measure.pi P.ρ).map (Function.eval i)).map _ = _
  simp [Measure.pi_map_eval]

lemma channel_private [Nonempty Z] {ε δ : ℝ} (hp : Private P ε δ) :
    (broadcast P).IsApproxLDP ε δ := by
  let E : Strategy n 1 Z := ⟨fun _ _ _ => Classical.arbitrary Z, fun _ _ => measurable_const⟩
  intro t i h
  have H := (hp i E).2.2.2.postprocess_map (f := fun z => z 0 i) (by fun_prop)
  simp_rw [marginal] at H
  exact H

theorem data_eq [Nonempty Z] (x : Fin n → X) :
    (broadcast P).transcriptMeasureData x = P.transcriptMeasure x := by
  have := P.hρ_prob
  unfold SeqLDPProtocol.transcriptMeasureData BlackboardProtocol.transcriptMeasure
  rw [adaptivePi, adaptivePi, Measure.dirac_compProd,
    Measure.map_map measurable_finSnoc (by fun_prop)]
  simp only [SeqLDPProtocol.roundKernelData, Nat.zero_lt_one, ↓reduceDIte, piKernel_apply,
    Kernel.coe_mk, broadcast, Finset.mem_univ, ite_true, channel]
  rw [← Measure.pi_map_pi (μ := P.ρ) (f := fun i => report P i (x i))
    (fun i => (report_meas P i (x i)).aemeasurable)]
  rw [Measure.map_map (measurable_finSnoc.comp (by fun_prop)) (by
    exact measurable_pi_iff.mpr fun i => (report_meas P i (x i)).comp (measurable_pi_apply i))]
  rfl

lemma iid_eq {d L : ℕ} (hL : 2 ≤ L) [Nonempty Z]
    (B : BlackboardProtocol n 1 (StaircaseSample d) R Z) (j : Fin L ↪ Fin d) :
    (broadcast B).transcriptLaw (truncProb j L) = B.transcriptLaw (truncProb j L) := by
  have hn : ∀ x, 0 ≤ truncProb j L x := fun x => mul_nonneg (unifSampleProb_pos d).le
    (le_trans (by norm_num) (truncDensityRatio_bounds (by omega) j L x).1)
  rw [← SeqLDPProtocol.transcriptLaw_eq_channelMix_data _ hn (sum_truncProb j L),
    funext (data_eq B)]
  rfl

/-- At one round, the adaptive-environment lower bound holds with
the stronger sequential constant, even for nδ ≤ 1/100. -/
theorem one_round_lower {d L : ℕ} {U : Type*}
    [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    [StandardBorelSpace Z] [Nonempty Z] (hL : 2 ≤ L) (hd : 4 * L ≤ d)
    (B : U → BlackboardProtocol n 1 (StaircaseSample d) R Z)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hnδ : n * δ ≤ 1/100)
    (hp : ∀ u, Private (B u) ε δ)
    (est : U → (Fin 1 → Fin n → Z) → (Fin d → Bool) → ℝ)
    (hg : ∀ u (j : Fin L ↪ Fin d),
      MeasurableSet {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ)^2)})
    (hm : ∀ j : Fin L ↪ Fin d, AEStronglyMeasurable
      (fun u => ((B u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ)^2)}).toReal) μ)
    (ha : ∀ j : Fin L ↪ Fin d,
      (2/3 : ℝ) ≤ ∫ u, ((B u).transcriptLaw (truncProb j L)
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ)^2)}).toReal ∂μ) :
    8 * (L : ℝ)^2 / (25 * Real.sinh (ε/2)^2) * (Nat.choose d L : ℝ) ≤ n := by
  have H := staircase_sequential_approx_ldp_lower_bound_public_coins μ hL hd
    (le_refl 1) (by omega) (fun u => broadcast (B u)) hε hδ hnδ
    (fun u => channel_private _ (hp u)) est hg
    (by simpa only [iid_eq hL] using hm) (by simpa only [iid_eq hL] using ha)
  simpa [progTrunc,ceilDiv] using H

end Environment

section SpecAuditWitnesses

/-- User zero will disclose a bit only if the peer sent true.
The prescribed peer always sends false. -/
def silentPeer : BlackboardProtocol 2 2 Bool Unit Bool where
  ρ _ := Measure.dirac ()
  hρ_prob _ := inferInstance
  f t i x _ h := if ht : 0 < t.val then (i == 0 && h ⟨0,ht⟩ 1 && x) else false
  hf_meas _ _ _ := measurable_of_countable _

def interruptPeer : Environment.Strategy 2 2 Bool :=
  ⟨fun _ _ _ => true, fun _ _ => measurable_const⟩

theorem reject_fixed_profile {ε δ : ℝ} (hd : δ < 1) :
    ProbPureDP silentPeer.transcriptMeasure HammingAdj 0 ∧
    ¬ Environment.Private silentPeer ε δ := by
  have he (x : Fin 2 → Bool) : silentPeer.execFull x = fun _ _ _ => false := by
    funext r t i
    fin_cases t <;> fin_cases i <;> rfl
  constructor
  · refine ⟨fun _ => inferInstance, le_rfl, ?_⟩
    intro x y _ s _
    simp [BlackboardProtocol.transcriptMeasure, he]
  · intro hp
    have H := (hp 0 interruptPeer).2.2.2.postprocess_map (f := fun z => z 1 0) (by fun_prop)
    have hmap (x : Bool) :
        (Environment.law silentPeer 0 interruptPeer x).map (fun z => z 1 0) = Measure.dirac x := by
      let B := Environment.replace silentPeer 0 interruptPeer
      have := B.hρ_prob
      change ((Measure.pi B.ρ).map (B.execFull (fun _ => x))).map _ = _
      rw [Measure.map_map (by fun_prop) (B.execFull_measurable _)]
      change (Measure.pi B.ρ).map (fun _ => x) = _
      simp [Measure.map_const]
    simp_rw [hmap] at H
    exact deterministic_not_approxDP (Adj := fun _ _ => True) (f := id) (x := true)
      (y := false) trivial (by decide) ε hd H

end SpecAuditWitnesses

namespace Geometric
open Classical
variable {α ε δ : ℝ}

def scalar (hα : 0 < α) : Measure ℝ :=
  (discLapPMF α hα).toMeasure.map (fun k : ℤ => (k : ℝ))

instance (hα : 0 < α) : IsProbabilityMeasure (scalar hα) :=
  ⟨by rw [scalar, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

def product (d : ℕ) (hα : 0 < α) : Measure (Vec d) := Measure.pi (fun _ => scalar hα)

instance (hα : 0 < α) : IsProbabilityMeasure (product d hα) := by
  unfold product
  infer_instance

lemma moment (hα : 0 < α) (j : Fin d) :
    ∫⁻ z, ENNReal.ofReal ((z j)^2) ∂product d hα =
    ENNReal.ofReal (2 * Real.exp (-α) / (1 - Real.exp (-α))^2) := by
  have he := measurePreserving_eval (fun _ : Fin d => scalar hα) j
  refine (he.lintegral_comp (f := fun x => ENNReal.ofReal (x^2)) (by fun_prop)).trans ?_
  have hi : Integrable (fun k : ℤ => (k : ℝ)^2) (discLapPMF α hα).toMeasure := by
    apply Integrable.of_integral_ne_zero
    rw [discLapPMF_variance]
    have h : 0 < 1 - Real.exp (-α) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    exact ne_of_gt (by positivity)
  rw [scalar, lintegral_map (by fun_prop) (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => sq_nonneg _),discLapPMF_variance]

def output (hα : 0 < α) (D : Fin n → Ball d) :=
  (product d hα).map (fun z j => z j + query D j)

def coordLaw (hα : 0 < α) (j : Fin d) (D : Fin n → Ball d) :=
  (scalar hα).map (fun z => z + query D j)

instance (hα : 0 < α) (j : Fin d) (D : Fin n → Ball d) :
    IsProbabilityMeasure (coordLaw hα j D) :=
  ⟨by rw [coordLaw, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

lemma output_pi (hα : 0 < α) (D : Fin n → Ball d) :
    output hα D = Measure.pi (fun j => coordLaw hα j D) := by
  exact Measure.pi_map_pi (μ := fun _ => scalar hα) (f := fun j z => z + query D j)
    (fun _ => (measurable_id.add_const _).aemeasurable)

lemma coord_private (hα : 0 < α) (D E : Fin n → Ball d) (j : Fin d) :
    PureDP (coordLaw (n := n) hα j) (fun X Y => X = D ∧ Y = E)
      (α * (1 + |query D j - query E j|)) := by
  let t := 1 + (counts D j - counts E j).natAbs
  have ht : 0 < t := by unfold t; omega
  have he : (t : ℝ) = 1 + |query D j - query E j| := by
    simp [t,query]
  rw [← he]
  have H := discLapMech_pureDP (q := fun X : Fin n → Ball d => counts X j)
    (Adj := fun X Y => X = D ∧ Y = E) ht (mul_pos hα (Nat.cast_pos.mpr ht))
    (by rintro _ _ ⟨rfl,rfl⟩; unfold t; rw [Nat.cast_add,Int.natCast_natAbs]; omega)
  have heq : coordLaw (n := n) hα j = fun X : Fin n → Ball d =>
      ((discLapMech (fun Y : Fin n → Ball d => counts Y j) t ht (α*t)
        (mul_pos hα (Nat.cast_pos.mpr ht)) X).toMeasure).map (fun k : ℤ => (k : ℝ)) := by
    funext X
    unfold coordLaw scalar discLapMech
    simp only [mul_div_cancel_right₀ _ (by positivity : (t : ℝ) ≠ 0)]
    rw [← PMF.toMeasure_map _ _ (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext k
    simp [query,add_comm]
  rw [heq]
  exact H.postprocess_map (by fun_prop)

theorem private_output (hn : 1 ≤ n) (hd : d ≤ n) (hα : 0 < α) :
    ProbPureDP (output (n := n) (d := d) hα) HammingAdj (α * (5*n*Real.sqrt d)) := by
  refine ⟨fun D => ⟨by rw [output,Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩,
    by positivity, ?_⟩
  intro D E h s hs
  have hL : ∑ j, |query D j - query E j| ≤ 4*n*Real.sqrt d := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => |query D j - query E j|) (fun _ => (1 : ℝ))
    simp only [mul_one,sq_abs,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at H
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact H.trans (mul_le_mul_of_nonneg_right (sensitivity hn hd D E h) (by positivity))
  have hd' : (d : ℝ) ≤ n * Real.sqrt d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd.trans (Nat.le_self_pow (by decide) n))
      (by positivity)
  have hb : ∑ j, α * (1 + |query D j - query E j|) ≤ α * (5*n*Real.sqrt d) := by
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact mul_le_mul_of_nonneg_left (by linarith) hα.le
  have H := PureDP.pi_comp (M := fun j => coordLaw hα j)
    (fun j => coord_private hα D E j)
  rw [output_pi,output_pi]
  exact (H.mono hb) D E ⟨rfl,rfl⟩ s hs

lemma variance_bound (hα : 0 < α) (ha : α ≤ 1) :
    2 * Real.exp (-α) / (1 - Real.exp (-α))^2 ≤ 8 / α^2 := by
  have H := Real.add_one_le_exp α
  have hx : Real.exp (-α) ≤ 1 / (α + 1) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) H
  have hy : α / 2 ≤ 1 - Real.exp (-α) := by
    have h : 1 / (α + 1) ≤ 1 - α/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [div_le_div_iff₀ (by exact sq_pos_of_pos (by linarith)) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show Real.exp (-α) ≤ 1 by linarith)
    (sq_nonneg α),pow_le_pow_left₀ (by positivity) hy 2]

/-- The central mechanism is pure. Capping the noise gives a finite
heterogeneous histogram with arbitrarily small positive privacy slack. -/
theorem low_dimensional (hn : 1 ≤ n) (hd : 1 ≤ d) (hu : d ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : 0 < δ) :
    ∃ (α : ℝ) (hα : 0 < α),
      ProbPureDP (output (n := n) (d := d) hα) HammingAdj ε ∧
      (∀ D : Fin n → Ball d,
        (∫⁻ y, ENNReal.ofReal (sqL2Dist d (decode n 0 (post 0 y)) (target D))
          ∂output hα D) ≤ ENNReal.ofReal (408 * (d : ℝ)^2 / ε^2)) ∧
      ∃ B, ProbApproxDP (fun D : Fin n → Ball d => (product d hα).map (view B D))
        HammingAdj ε δ ∧
      ∀ D : Fin n → Ball d,
        (∫⁻ h, ENNReal.ofReal (sqL2Dist d (decode n B h) (target D))
          ∂(product d hα).map (view B D)) ≤ ENNReal.ofReal (408 * (d : ℝ)^2 / ε^2) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hr : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd'
  let α := ε / (5 * n * Real.sqrt d)
  have hα : 0 < α := by unfold α; positivity
  have ha : α ≤ 1 := by
    unfold α
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hp := private_output hn hu hα
  rw [show α * (5*n*Real.sqrt d) = ε by unfold α; field_simp] at hp
  obtain ⟨B,hB⟩ := cap_noise (n := n) he' hs (product d hα)
    ⟨hp.1,he.le,by positivity,hp.2.2.approxDP⟩
  have hv : (d : ℝ) * (8 + 2 / (n : ℝ)^2 *
      (2 * Real.exp (-α) / (1 - Real.exp (-α))^2)) ≤ 408 * (d : ℝ)^2 / ε^2 := by
    calc
      _ ≤ (d : ℝ) * (8 + 2 / (n : ℝ)^2 * (8/α^2)) := by
        gcongr 2
        exact mul_le_mul_of_nonneg_left (variance_bound hα ha) (by positivity)
      _ = (d : ℝ) * (8 + 400 * d / ε^2) := by
        unfold α
        rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
        field_simp
        ring
      _ ≤ _ := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left (show ε^2 ≤ d by nlinarith) (Nat.cast_nonneg (α := ℝ) d)]
  refine ⟨α,hα,hp,?_,B,hB,fun D =>
    (noise_error hn B (by positivity) _ (moment hα) D).trans (ENNReal.ofReal_le_ofReal hv)⟩
  intro D
  unfold output
  rw [lintegral_map (by unfold sqL2Dist decode post; fun_prop) (by fun_prop)]
  let obs := fun z : Vec d => post 0 (fun j => z j + query D j)
  have hm : Measurable obs := (post_meas 0).comp (by fun_prop)
  have hpt (z : Vec d) (j : Fin d) :
      (decode n 0 (obs z) j - target D j)^2 ≤ 8 + 2 / (n : ℝ)^2 * (z j)^2 := by
    obtain ⟨C,hC⟩ := exists_nat_gt ‖z‖
    have hz : z ∉ bad d C := not_lt.mpr hC.le
    have heq : decode n 0 (obs z) j = decode n C (view C D z) j := by
      simp only [decode,obs,post,query,view,jitter,ite_eq_right hz,Int.floor_add_intCast,
        Int.cast_add,Int.cast_natCast]
      ring
    rw [heq]
    exact deterministic_error hn C D z j
  have H := noise_error_of_bound 0 (by positivity) _ (moment hα) D obs hm hpt
  rw [lintegral_map (measurable_of_countable _) hm] at H
  exact H.trans (ENNReal.ofReal_le_ofReal hv)

end Geometric

section Parameterized
open Classical
variable {ε δ : ℝ}

lemma log_slack (hn : 160 ≤ n) (hs : 0 < δ) (hu : δ ≤ 1/(n : ℝ)^2) :
    4 ≤ Real.log (1/δ) := by
  have hn' : 160 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity),show (2 : ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h : (n : ℝ)^2 ≤ 1/δ := by
    rw [le_div_iff₀ hs, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hu
  refine le_trans ?_ (Real.log_le_log (by positivity) h)
  rw [Real.log_pow]
  push_cast
  linarith

lemma group_slack (hn : 160 ≤ n) (hs : 0 < δ) (hs' : δ ≤ 1/(n : ℝ)^2) {t : ℕ}
    (htn : (t : ℝ) ≤ n) (hte : (t : ℝ)*ε ≤ Real.log (1/δ)/4) :
    (t : ℝ) * Real.exp (t*ε) * δ ≤ 1/4 := by
  have hn' : 160 ≤ (n : ℝ) := by exact_mod_cast hn
  let r := Real.exp (t*ε)
  have hr : 0 < r := Real.exp_pos _
  change (t : ℝ)*r*δ ≤ _
  by_cases hr' : r ≤ n/4
  · refine le_trans (mul_le_mul (mul_le_mul htn hr' hr.le (by positivity)) hs' hs.le
      (by positivity)) ?_
    field_simp
    exact le_rfl
  have hpow : r^4 ≤ 1/δ := by
    unfold r
    rw [← Real.exp_natCast_mul,← Real.le_log_iff_exp_le (by positivity)]
    push_cast
    linarith
  have heq : 4 * (t : ℝ) * r ≤ r^4 := by
    have h1 : 4 * (t : ℝ) ≤ r^2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hr.le
    exact h2.trans (by rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by decide))
  linarith [(le_div_iff₀ hs).mp (heq.trans hpow)]

lemma block_sizes (hn : 160 ≤ n) (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1)
    (hu : (d : ℝ) ≤ n * ε) (hs : 0 < δ) (hs' : δ ≤ 1/(n : ℝ)^2) :
    ∃ g b t : ℕ, g*b ≤ d ∧ g*t ≤ n ∧ 0 < b ∧ 0 < t ∧ (t : ℝ) * ε ≤ b ∧
      (t : ℝ) * Real.exp (t*ε) * δ ≤ 1/4 ∧
      (d : ℝ) * min (d : ℝ) (Real.log (1/δ)) / (524288 * ε^2) ≤ (g : ℝ) * t^2 / 8192 := by
  have hl := log_slack hn hs hs'
  let b := min d ⌊Real.log (1/δ)/4⌋₊
  let g := d / b
  let t := ⌊(b : ℝ)/ε⌋₊
  have hb : 1 ≤ b := le_min hd (Nat.le_floor (by push_cast; linarith))
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ht : 1 ≤ t := Nat.le_floor (by rw [le_div_iff₀ he]; push_cast; linarith)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hte : (t : ℝ)*ε ≤ b := (le_div_iff₀ he).mp (Nat.floor_le (by positivity))
  have hte' : (b : ℝ) ≤ 2 * t * ε := by
    rw [← div_le_iff₀ he]
    linarith [show (b : ℝ)/ε < t + 1 from Nat.lt_floor_add_one _]
  have hbd : b ≤ d := min_le_left _ _
  have hg : 1 ≤ g := Nat.div_pos hbd hb
  have hgd : g*b ≤ d := Nat.div_mul_le_self d b
  have hgt : g*t ≤ n := by
    have H := (mul_le_mul_of_nonneg_left hte (Nat.cast_nonneg (α := ℝ) g)).trans
      ((by exact_mod_cast hgd : (g : ℝ)*b ≤ d).trans hu)
    rw [← mul_assoc] at H
    exact_mod_cast (le_of_mul_le_mul_right H he)
  have htn : (t : ℝ) ≤ n := by exact_mod_cast (Nat.le_mul_of_pos_left t hg).trans hgt
  have hbl : (b : ℝ) ≤ Real.log (1/δ) / 4 :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith))
  refine ⟨g,b,t,hgd,hgt,hb,ht,hte,?_,?_⟩
  · exact group_slack hn hs hs' htn (hte.trans hbl)
  · have hd' : (d : ℝ) ≤ 2 * (g : ℝ) * b := by
      have H := Nat.div_add_mod d b
      have H' := Nat.mod_lt d hb
      have H'' := Nat.le_mul_of_pos_right b hg
      unfold g at *
      rw [Nat.mul_comm b] at H H''
      exact_mod_cast (show d ≤ 2 * (d / b) * b by rw [mul_assoc]; omega)
    have hm : min (d : ℝ) (Real.log (1/δ)) ≤ 8 * b := by
      unfold b
      rw [Nat.cast_min]
      apply le_trans (b := min (8*(d : ℝ)) (8 * (⌊Real.log (1/δ)/4⌋₊ : ℝ)))
      · apply min_le_min
        · linarith [Nat.cast_nonneg (α := ℝ) d]
        have h : 1 ≤ (⌊Real.log (1/δ)/4⌋₊ : ℝ) :=
          hb'.trans (Nat.cast_le.mpr (min_le_right _ _))
        linarith [Nat.lt_floor_add_one (Real.log (1/δ)/4)]
      · rw [mul_min_of_nonneg _ _ (by norm_num)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have H := mul_le_mul hd' hm (by positivity) (by positivity)
    have H' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hte' 2)
      (Nat.cast_nonneg (α := ℝ) g)
    linarith only [H,H']

/-- Finite-cap construction on the unsaturated part of the rate. -/
theorem multi_unsaturated
    (hn : 160 ≤ n) (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1) (hu : d ≤ n^2)
    (hu' : (d : ℝ) ≤ Real.log (1/δ) → d ≤ n)
    (hs : 0 < δ) (hs' : δ ≤ 1/(n : ℝ)^2) :
    (∃ (μ : Measure (Vec d)) (B : ℕ), IsProbabilityMeasure μ ∧
      ProbApproxDP (fun D : Fin n → Ball d => μ.map (view B D)) HammingAdj ε δ ∧
      ∀ D : Fin n → Ball d, (∫⁻ h, ENNReal.ofReal (sqL2Dist d (decode n B h) (target D))
        ∂μ.map (view B D)) ≤
        ENNReal.ofReal (520 * d * min (d : ℝ) (Real.log (1/δ)) / ε^2)) := by
  rcases le_total (d : ℝ) (Real.log (1/δ)) with hl|hl
  · obtain ⟨_,hα,_,_,B,hB,hA⟩ :=
      Geometric.low_dimensional (by omega) hd (hu' hl) he he' hs
    refine ⟨Geometric.product d hα,B,inferInstance,hB,fun D =>
      (hA D).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [min_eq_left hl]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  · have h1 : δ < 1 := hs'.trans_lt (by
      have hn' : 160 ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_lt_iff₀ (by positivity)]
      nlinarith)
    obtain ⟨B,v,hB,hA⟩ := multi_upper_sq (by omega) hu he he' hs h1
    refine ⟨noise d v,B,inferInstance,hB,fun D =>
      (hA D).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h4 := log_slack hn hs hs'
    rw [min_eq_right hl,show (2 : ℝ)/δ = 2 * (1/δ) by ring,Real.log_mul (by norm_num)
      (by positivity)]
    rw [show (520 : ℝ) * d * Real.log (1/δ) / ε^2 =
      d * (520 * Real.log (1/δ) / ε^2) by ring]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    field_simp
    nlinarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- The parameter-dependent central and multi-message rates in the
range d ≤ nε. The lower bound compares with every measurable decoder. -/
theorem multi_parameterized {Y : Type*} [MeasurableSpace Y]
    (hn : 160 ≤ n) (hd : 1 ≤ d) (he : 0 < ε) (he' : ε ≤ 1) (hu : (d : ℝ) ≤ n * ε)
    (hs : 0 < δ) (hs' : δ ≤ 1/(n : ℝ)^2) :
    (∃ (μ : Measure (Vec d)) (B : ℕ), IsProbabilityMeasure μ ∧
      ProbApproxDP (fun D : Fin n → Ball d => μ.map (view B D)) HammingAdj ε δ ∧
      ∀ D : Fin n → Ball d, (∫⁻ h, ENNReal.ofReal (sqL2Dist d (decode n B h) (target D))
        ∂μ.map (view B D)) ≤
        ENNReal.ofReal (520 * d * min (d : ℝ) (Real.log (1/δ)) / ε^2)) ∧
    (∀ Q : (Fin n → Ball d) → Measure Y, ProbApproxDP Q HammingAdj ε δ →
      ∀ A : Y → Vec d, Measurable A →
      ∃ D, ENNReal.ofReal (d * min (d : ℝ) (Real.log (1/δ)) / (524288 * ε^2)) ≤
        ∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D) := by
  constructor
  · have hdn : d ≤ n := by
      exact_mod_cast hu.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) he')
    exact multi_unsaturated hn hd he he' (hdn.trans (Nat.le_self_pow (by decide) n))
      (fun _ => hdn) hs hs'
  · intro Q hQ A ha
    obtain ⟨g,b,t,hg,htn,hb,ht,hte,hts,hC⟩ := block_sizes hn hd he he' hu hs hs'
    obtain ⟨D,hD⟩ := central_blocks hQ A ha hg htn hb ht hte hts
    exact ⟨D,(ENNReal.ofReal_le_ofReal hC).trans hD⟩

end Parameterized

open Classical in
/-- Central pure-DP characterization, including the saturation regime. -/
theorem central_pure_two_sided {Y : Type*} [MeasurableSpace Y]
    (hn : 160 ≤ n) (hd : 1 ≤ d) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    (∃ (Q : (Fin n → Ball d) → Measure (Vec d)) (A : Vec d → Vec d),
      ProbPureDP Q HammingAdj ε ∧ Measurable A ∧ ∀ D,
      (∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D) ≤
        ENNReal.ofReal (408 * (min (n : ℝ) (d / ε))^2)) ∧
    (∀ Q : (Fin n → Ball d) → Measure Y, ProbPureDP Q HammingAdj ε →
      ∀ A : Y → Vec d, Measurable A →
      ∃ D, ENNReal.ofReal ((min (n : ℝ) (d / ε))^2 / 131072) ≤
        ∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D) := by
  constructor
  · rcases le_total (d / ε : ℝ) n with h|h
    · have hdn : d ≤ n := by
        exact_mod_cast ((div_le_iff₀ he).mp h).trans (mul_le_of_le_one_right
          (Nat.cast_nonneg _) he')
      obtain ⟨_,hα,hp,hA,_⟩ :=
        Geometric.low_dimensional (by omega) hd hdn he he' (by norm_num : (0 : ℝ) < 1)
      refine ⟨Geometric.output hα,fun z => decode n 0 (post 0 z),hp,
        (measurable_of_countable (decode n 0 (d := d))).comp (post_meas 0),fun D => (hA D).trans ?_⟩
      rw [min_eq_right h,div_pow,mul_div_assoc]
    · refine ⟨fun _ => Measure.dirac 0,id,⟨fun _ => inferInstance,he.le,?_⟩,measurable_id,?_⟩
      · intro _ _ _ s _
        apply le_mul_of_one_le_left'
        simpa using he.le
      · intro D
        rw [lintegral_dirac,min_eq_left h]
        simp only [id_eq,sqL2Dist,Pi.zero_apply,zero_sub,neg_sq]
        exact ENNReal.ofReal_le_ofReal ((target_sq D).trans (by nlinarith [sq_nonneg (n : ℝ)]))
  · intro Q hQ A ha
    exact central_packing hn hd ⟨hQ.1,hQ.2.1,le_refl 0,hQ.2.2.approxDP⟩ he he'
      (Or.inl rfl) A ha

section SpecAuditWitnesses

open Classical in
/-- Uniform in the sample count, with vanishing δ. Every output law
subject to this privacy constraint also has strictly positive worst-case error. -/
theorem scalar_multi_witness (hn : 160 ≤ n) :
    ∃ (μ : Measure (Vec 1)) (B : ℕ), IsProbabilityMeasure μ ∧
      ProbApproxDP (fun D : Fin n → Ball 1 => μ.map (view B D)) HammingAdj 1 (1/(n : ℝ)^2) ∧
      (∀ D : Fin n → Ball 1, (∫⁻ h, ENNReal.ofReal (sqL2Dist 1 (decode n B h) (target D))
        ∂μ.map (view B D)) ≤ 520) ∧
      (∃ D : Fin n → Ball 1, ENNReal.ofReal (1/524288) ≤
        ∫⁻ h, ENNReal.ofReal (sqL2Dist 1 (decode n B h) (target D)) ∂μ.map (view B D)) := by
  have hn' : 160 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < 1 / (n : ℝ)^2 := by positivity
  obtain ⟨⟨μ,B,hm,hp,hA⟩,hL⟩ := multi_parameterized (Y := Hist 1) hn (le_refl 1)
    (by norm_num : (0 : ℝ) < 1) le_rfl (by push_cast; linarith) hs le_rfl
  have hl := log_slack hn hs le_rfl
  have hx : min ((1 : ℕ) : ℝ) (Real.log (1/(1/(n : ℝ)^2))) = 1 := by
    push_cast
    exact min_eq_left (by linarith)
  refine ⟨μ,B,hm,hp,?_,?_⟩
  · intro D
    have H := hA D
    rw [hx] at H
    norm_num at H
    exact H
  · have H := hL _ hp (decode n B) (measurable_of_countable _)
    rw [hx] at H
    norm_num at H
    exact H

end SpecAuditWitnesses

namespace Rectangle
open Classical

variable {X R Z : Type*} [Fintype X] [MeasurableSpace R] [MeasurableSpace Z]
  [Fintype Z] [MeasurableSingletonClass Z] {n k : ℕ}

abbrev Transcript (n k : ℕ) (Z : Type*) := Fin k → Fin n → Z

lemma atoms {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure T) [IsProbabilityMeasure μ] (S : Set T) :
    (∑ z, if z ∈ Sᶜ then μ.real {z} else 0) = μ.real Sᶜ := by
  rw [← Finset.sum_filter, ← measureReal_biUnion_finset
    (f := fun z => ({z} : Set T)) (by
      intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab) (fun _ _ => measurableSet_singleton _)]
  simp
  congr 1
  ext z
  simp

lemma mass_one {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure T) [IsProbabilityMeasure μ] : ∑ z, μ.real {z} = 1 := by
  simp

variable (P : BlackboardProtocol n k X R Z)

omit [Fintype X] [Fintype Z] [MeasurableSingletonClass Z] in
def w (z : Transcript n k Z) (i : Fin n) (x : X) :=
  (P.ρ i).real {r | P.compat i k le_rfl z x r}

omit [Fintype X] [Fintype Z] in
lemma rectangle (z : Transcript n k Z) (D : Fin n → X) :
    (P.transcriptMeasure D).real {z} = ∏ i, w P z i (D i) := by
  have := P.hρ_prob
  have he : P.execFull D ⁻¹' {z} =
      Set.univ.pi (fun i => {r | P.compat i k le_rfl z (D i) r}) := by
    ext r
    simp [BlackboardProtocol.execFull,P.execPrefix_eq_iff,Set.mem_pi]
  rw [measureReal_def,BlackboardProtocol.transcriptMeasure,
    Measure.map_apply (P.execFull_measurable D) (measurableSet_singleton _),he,
    Measure.pi_pi,ENNReal.toReal_prod]
  rfl

variable (p : X → ℝ)

def meanW (z : Transcript n k Z) (i : Fin n) := ∑ x, p x * w P z i x

omit [Fintype Z] in
lemma iid_mass (hp : ∀ x, 0 ≤ p x) (z : Transcript n k Z) :
    (P.transcriptLaw p).real {z} = ∏ i, meanW P p z i := by
  rw [measureReal_def,BlackboardProtocol.transcriptLaw,
    channelMix_toReal (fun D => Finset.prod_nonneg (fun i _ => hp (D i)))]
  unfold meanW
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro D _
  rw [← measureReal_def, rectangle,Finset.prod_mul_distrib]

def mix (i : Fin n) (x : X) (z : Transcript n k Z) :=
  ∑ D : Fin n → X, (∏ a, p (D a)) * (P.transcriptMeasure (Function.update D i x)).real {z}

omit [Fintype Z] in
lemma mix_eq (hs : ∑ x, p x = 1) (i : Fin n) (x : X) (z : Transcript n k Z) :
    mix P p i x z = w P z i x * ∏ a ∈ Finset.univ.erase i, meanW P p z a := by
  let f := fun (a : Fin n) (u : X) => p u * w P z a (if a = i then x else u)
  have he : mix P p i x z = ∏ a, ∑ u, f a u := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro D _
    rw [rectangle,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    by_cases h : a = i <;> simp [f,h]
  rw [he,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [f,← Finset.sum_mul,hs]
  · apply Finset.prod_congr rfl
    intro a ha
    simp [f,(Finset.mem_erase.mp ha).1,meanW]

omit [Fintype Z] in
lemma mix_mean (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (i : Fin n) (z : Transcript n k Z) :
    ∑ x, p x * mix P p i x z = (P.transcriptLaw p).real {z} := by
  simp_rw [mix_eq P p hs,← mul_assoc]
  rw [← Finset.sum_mul,iid_mass P p hp]
  exact Finset.mul_prod_erase _ (meanW P p z) (Finset.mem_univ i)

def density (i : Fin n) (z : Transcript n k Z) (x : X) :=
  if (P.transcriptLaw p).real {z} = 0 then 1
  else mix P p i x z / (P.transcriptLaw p).real {z}


omit [Fintype Z] in
lemma mass_density (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1)
    (i : Fin n) (z : Transcript n k Z) (x : X) :
    0 ≤ density P p i z x ∧
    (P.transcriptLaw p).real {z} * density P p i z x = mix P p i x z := by
  have hn (a) : 0 ≤ mix P p i a z := Finset.sum_nonneg fun D _ =>
    mul_nonneg (Finset.prod_nonneg (fun j _ => (hp (D j)).le)) measureReal_nonneg
  unfold density
  split
  next h =>
    have H := Finset.single_le_sum (f := fun a => p a * mix P p i a z)
      (fun a _ => mul_nonneg (hp a).le (hn a)) (Finset.mem_univ x)
    rw [mix_mean P p (fun y => (hp y).le) hs,h] at H
    exact ⟨zero_le_one,by rw [h,zero_mul]; nlinarith [hp x,hn x]⟩
  next h => exact ⟨div_nonneg (hn _) measureReal_nonneg,mul_div_cancel₀ _ h⟩
omit [Fintype Z] in
lemma normalized (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (i : Fin n) (z : Transcript n k Z) :
    ∑ x, p x * density P p i z x = 1 := by
  unfold density
  by_cases h : (P.transcriptLaw p).real {z} = 0
  · simp [h,hs]
  simp only [h,↓reduceIte,← mul_div_assoc,← Finset.sum_div,mix_mean P p hp hs,div_self h]

def ratio (q : X → ℝ) (i : Fin n) (z : Transcript n k Z) :=
  ∑ x, q x * density P p i z x

lemma total (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1)
    (q : X → ℝ) (hq : ∑ x, q x = 1)
    (i : Fin n) :
    ∑ z, (P.transcriptLaw p).real {z} * ratio P p q i z = 1 := by
  have H (x : X) : ∑ z, mix P p i x z = 1 := by
    unfold mix
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,mass_one,mul_one]
    exact BlackboardProtocol.prod_prob_sum hs
  unfold ratio
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Eq.trans _ hq
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_left_comm _ (q x),fun z => (mass_density P p hp hs i z x).2]
  rw [← Finset.mul_sum,H,mul_one]

omit [Fintype Z] in
lemma factor (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (z : Transcript n k Z)
    (hz : (P.transcriptLaw p).real {z} ≠ 0) :
    (P.transcriptLaw p).real {z} * ∏ i, ratio P p q i z = (P.transcriptLaw q).real {z} := by
  have hr (i : Fin n) : ratio P p q i z = meanW P q z i / meanW P p z i := by
    unfold ratio density
    simp only [hz,↓reduceIte,mix_eq P p hs,← mul_div_assoc,← Finset.sum_div,← mul_assoc,
      ← Finset.sum_mul]
    rw [iid_mass P p hp] at hz ⊢
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hz ⊢
    exact mul_div_mul_right _ _ (right_ne_zero_of_mul hz)
  simp_rw [hr]
  rw [Finset.prod_div_distrib,← iid_mass P p hp,← iid_mass P q hq,mul_div_cancel₀ _ hz]

lemma test_product (r : Fin n → ℝ) (hr : ∀ i, 1/2 ≤ r i)
    (b : ℝ) (hb : b = 0 ∨ b = 1) :
    1 + b/2 + ∑ i, (r i - 1 - 2 * (r i - 1)^2) ≤ (1+b) * ∏ i, r i := by
  have hp (i) : 0 < r i := by linarith [hr i]
  have h1 : 0 < 1+b := by rcases hb with rfl|rfl <;> norm_num
  have h2 : b/2 ≤ Real.log (1+b) := by
    rcases hb with rfl|rfl
    · norm_num
    · norm_num; linarith [Real.log_two_gt_d9]
  have hl (i) : r i - 1 - 2 * (r i - 1)^2 ≤ Real.log (r i) := by
    have H := Real.log_le_sub_one_of_pos (inv_pos.mpr (hp i))
    rw [Real.log_inv] at H
    have hx : (r i)⁻¹ ≤ 1 - (r i - 1 - 2 * (r i - 1)^2) := by
      rw [inv_le_iff_one_le_mul₀ (hp i)]
      nlinarith [mul_nonneg (show 0 ≤ 2*r i - 1 by linarith [hr i]) (sq_nonneg (r i - 1))]
    linarith
  have H := Real.log_le_sub_one_of_pos (mul_pos h1 (Finset.prod_pos (s := Finset.univ) fun i _ => hp i))
  rw [Real.log_mul h1.ne' (Finset.prod_ne_zero_iff.mpr fun i _ => (hp i).ne'),
    Real.log_prod (fun i _ => (hp i).ne')] at H
  linarith [Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i]

def energy (q : X → ℝ) (i : Fin n) :=
  ∑ z, (P.transcriptLaw p).real {z} * (ratio P p q i z - 1)^2

lemma change_measure (hp' : ∀ x, 0 < p x) (hs : ∑ x, p x = 1)
    (q : X → ℝ) (hf : ∀ x, (1/2) * p x ≤ q x) (hq : ∑ x, q x = 1)
    (S : Set (Transcript n k Z)) :
    (P.transcriptLaw q).real S ≤ 1/2 + (P.transcriptLaw p).real S / 2 +
      2 * ∑ i, energy P p q i := by
  have hp := fun x => (hp' x).le
  have hn : ∀ x, 0 ≤ q x := fun x => (by linarith [hp x,hf x])
  have := P.isProbabilityMeasure_transcriptLaw hp hs
  have := P.isProbabilityMeasure_transcriptLaw hn hq
  let a := fun z => (P.transcriptLaw p).real {z}
  let c := fun z => (P.transcriptLaw q).real {z}
  let f := fun z i => a z * ratio P p q i z - a z - 2 * (a z * (ratio P p q i z - 1)^2)
  have ht (z) :
      a z + (if z ∈ Sᶜ then a z else 0)/2 + ∑ i, f z i ≤
        c z + (if z ∈ Sᶜ then c z else 0) := by
    have ha : 0 ≤ a z := measureReal_nonneg
    have hc : 0 ≤ c z := measureReal_nonneg
    by_cases hz : a z = 0
    · simp [f,hz]; split <;> linarith
    have hr (i : Fin n) : 1/2 ≤ ratio P p q i z := by
      calc
        _ = 1/2 * ∑ x, p x * density P p i z x := by rw [normalized P p hp hs,mul_one]
        _ ≤ _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro x _
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hf x) (mass_density P p hp' hs i z x).1
    let b : ℝ := if z ∈ Sᶜ then 1 else 0
    have H := mul_le_mul_of_nonneg_left (test_product _ hr b (by unfold b; split <;> simp)) ha
    have heq : c z = a z * ∏ i, ratio P p q i z := (factor P p hp hs q hn z hz).symm
    rw [heq]
    simp only [f,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at *
    unfold b at H
    split_ifs at * <;> linarith
  have H := Finset.sum_le_sum (s := Finset.univ) fun z _ => ht z
  have heq (i : Fin n) : ∑ z, f z i = 0 - 2 * energy P p q i := by
    unfold f a
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      total P p hp' hs q hq,mass_one,sub_self]
    rfl
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_div,
    Finset.sum_comm (f := f)] at H
  simp_rw [heq] at H
  unfold a c at H
  rw [atoms (P.transcriptLaw p) S,atoms (P.transcriptLaw q) S,mass_one,mass_one,Finset.sum_sub_distrib,Finset.sum_const_zero,
    ← Finset.mul_sum,measureReal_compl (Set.to_countable S).measurableSet,
    measureReal_compl (Set.to_countable S).measurableSet,probReal_univ,probReal_univ] at H
  linarith

omit [Fintype Z] in
lemma mix_set (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1) [DecidableEq X]
    {ε δ : ℝ} (hdp : ProbApproxDP P.transcriptMeasure HammingAdj ε δ)
    (i : Fin n) (x y : X) (S : Finset (Transcript n k Z)) :
    ∑ z ∈ S, mix P p i x z ≤ Real.exp ε * ∑ z ∈ S, mix P p i y z + δ := by
  let f := fun D : Fin n → X => ∏ a, p (D a)
  have he (u : X) : ∑ z ∈ S, mix P p i u z =
      ∑ D : Fin n → X, f D * (P.transcriptMeasure (Function.update D i u)).real S := by
    unfold mix
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro D _
    rw [← Finset.mul_sum,← measureReal_biUnion_finset
      (f := fun z => ({z} : Set (Transcript n k Z))) (by
        intro a _ b _ hab
        exact Set.disjoint_singleton.mpr hab) (fun _ _ => measurableSet_singleton _)]
    simp [f]
    left
    congr 1
    ext z
    simp
  rw [he,he]
  have H (D : Fin n → X) : (P.transcriptMeasure (Function.update D i x)).real S ≤
      Real.exp ε * (P.transcriptMeasure (Function.update D i y)).real S + δ := by
    have ha : HammingAdj (Function.update D i x) (Function.update D i y) := by
      unfold HammingAdj HammingDist hammingDist
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have H (j : Fin n) (hj : Function.update D i x j ≠ Function.update D i y j) : j = i := by
        by_contra he
        simp [he] at hj
      exact (H a (Finset.mem_filter.mp ha).2).trans (H b (Finset.mem_filter.mp hb).2).symm
    have H := ENNReal.toReal_mono (by finiteness) (hdp.2.2.2 _ _ ha S S.measurableSet)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_ofReal hdp.2.2.1] at H
    exact H
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun D _ =>
    mul_le_mul_of_nonneg_left (H D) (show 0 ≤ f D from Finset.prod_nonneg fun a _ => (hp _).le)) ?_
  have hf : ∑ D, f D = 1 := BlackboardProtocol.prod_prob_sum hs
  simp_rw [mul_add,mul_left_comm (f _) (Real.exp ε)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hf,one_mul]

def clip (ε r : ℝ) := min (Real.exp ε) (max (Real.exp (-ε)) r)

lemma tails (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1) [DecidableEq X]
    {ε δ : ℝ} (hdp : ProbApproxDP P.transcriptMeasure HammingAdj ε δ)
    (i : Fin n) (x : X) :
    ∑ z, (P.transcriptLaw p).real {z} *
      |density P p i z x - clip ε (density P p i z x)| ≤ 2*δ := by
  let a := fun z => (P.transcriptLaw p).real {z}
  let b := mix P p i x
  let t := Real.exp ε
  have ht : 1 ≤ t := Real.one_le_exp hdp.2.1
  have H (S : Finset (Transcript n k Z)) :
      ∑ z ∈ S, (b z - t * a z) ≤ δ ∧ ∑ z ∈ S, (a z - t * b z) ≤ δ := by
    have hmean : ∑ y, p y * ∑ z ∈ S, mix P p i y z = ∑ z ∈ S, a z := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => mix_mean P p (fun x => (hp x).le) hs i z
    have H1 := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
      mul_le_mul_of_nonneg_left (mix_set P p hp hs hdp i x y S) (hp y).le
    have H2 := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
      mul_le_mul_of_nonneg_left (mix_set P p hp hs hdp i y x S) (hp y).le
    simp_rw [mul_add,mul_left_comm (p _) (Real.exp ε)] at H1 H2
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hmean,
      ← Finset.sum_mul,hs,one_mul,one_mul] at H1
    rw [hmean,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
      ← Finset.sum_mul,hs,one_mul,one_mul] at H2
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact ⟨sub_le_iff_le_add'.mpr H1,sub_le_iff_le_add'.mpr H2⟩
  let U := Finset.univ.filter fun z => t * a z < b z
  let V := Finset.univ.filter fun z => t * b z < a z
  refine le_trans ?_ ((add_le_add (H U).1 (H V).2).trans_eq (by ring))
  unfold U V
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  have ha : 0 ≤ a z := measureReal_nonneg
  let r := density P p i z x
  have hr : a z * r = b z := (mass_density P p hp hs i z x).2
  change a z * |r - clip ε r| ≤ _
  rw [← hr]
  have ht' : 0 < t := by linarith
  have hx : t * t⁻¹ = 1 := mul_inv_cancel₀ ht'.ne'
  have hy : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  change a z * |r - min t (max (Real.exp (-ε)) r)| ≤ _
  rw [Real.exp_neg]
  change a z * |r - min t (max t⁻¹ r)| ≤ _
  have pos (u v : ℝ) : 0 ≤ (if u < v then v-u else 0) ∧ v-u ≤ (if u < v then v-u else 0) := by
    split <;> constructor <;> linarith
  have H1 := pos (t * a z) (a z * r)
  have H2 := pos (t * (a z * r)) (a z)
  by_cases hu : t < r
  · rw [max_eq_right (by linarith : t⁻¹ ≤ r), min_eq_left hu.le,abs_of_pos (by linarith)]
    linarith
  by_cases hl : r < t⁻¹
  · rw [max_eq_left hl.le, min_eq_right (by linarith : t⁻¹ ≤ t),abs_of_neg (by linarith)]
    have hi := mul_le_mul_of_nonneg_left ht (mul_nonneg ha (sub_nonneg.mpr hl.le))
    linarith [congrArg (fun w => a z * w) hx]
  rw [max_eq_right (not_lt.mp hl),min_eq_right (not_lt.mp hu),sub_self,abs_zero,mul_zero]
  exact add_nonneg H1.1 H2.1

lemma clip_sq {ε r : ℝ} (he : 0 ≤ ε) (hr : 0 ≤ r) :
    (clip ε r - 1)^2 ≤ 4 * Real.sinh (ε/2)^2 * (r+1) := by
  let t := Real.exp ε
  have ht : 1 ≤ t := Real.one_le_exp he
  have hx : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlo : Real.exp (-ε) ≤ clip ε r := le_min (hx.trans ht) (le_max_left _ _)
  have hhi : clip ε r ≤ t := min_le_left _ _
  have hu : clip ε r ≤ r + 1 :=
    (min_le_right _ _).trans (max_le (by linarith) (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  have H := four_mul_sinh_half_sq_eq ε
  have hid : t * Real.exp (-ε) = 1 := by unfold t; rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hi : 4 * Real.sinh (ε/2)^2 = t + Real.exp (-ε) - 2 := by
    change 4 * Real.sinh (ε/2)^2 = Real.exp (-ε) * (t - 1)^2 at H
    nlinarith [congrArg (fun w => t * w) hid]
  rw [hi]
  nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]


variable {d L : ℕ}

lemma spectral (hL : 2 ≤ L) (hd : 4 * L ≤ d) (g : StaircaseSample d → ℝ)
    {A : ℝ} (hg : ∑ x, unifSampleProb d * (g x - 1)^2 ≤ A) :
    (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
      ∑ j : Fin L ↪ Fin d, (∑ x, (truncProb j L x - unifSampleProb d) * g x)^2 ≤
        3 / (8 * (L : ℝ)^2 * d) * A := by
  let F := staircaseTruncatedFamily hL hd (by omega : 1 ≤ L) le_rfl
  let t : Fin L := ⟨0, by omega⟩
  have hc : ceilDiv L L = 1 := by
    unfold ceilDiv
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have he (m) : progTrunc L L m = 0 := by simp [progTrunc,hc]
  have hm : progTrunc L L t.val ≤ L := by simp [he]
  let pref : Fin (progTrunc L L t.val) ↪ Fin d :=
    ⟨fun i => False.elim (by have := i.isLt; have := he t.val; omega),
      fun i => False.elim (by have := i.isLt; have := he t.val; omega)⟩
  have hset : extSet hm pref = Finset.univ := by
    ext j
    simp only [extSet,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    intro a
    have := a.isLt
    have := he t.val
    omega
  have H := F.hspec t hm pref (fun x => g x - 1)
  rw [hset,Finset.card_univ,he] at H
  have hκ : F.κ = 3 / (8 * (L : ℝ)^2 * d) := by
    change 3 / (8 * (L : ℝ)^2 * (Nat.choose (d - progTrunc L L (L-1)) (ceilDiv L L) : ℝ)) = _
    simp [hc,he]
  have heq (j : Fin L ↪ Fin d) :
      ∑ x, (g x - 1) * (F.P j L x - F.P j 0 x) = ∑ x, (truncProb j L x - unifSampleProb d) * g x := by
    simp_rw [F.hP_zero,sub_mul,one_mul,mul_sub,Finset.sum_sub_distrib,
      F.hP_sum,F.hP₀_sum,mul_comm (g _) _]
    change (∑ x, truncProb j L x * g x) - (∑ x, unifSampleProb d * g x) - (1-1) = _
    rw [sub_self,sub_zero]
  simp_rw [heq] at H
  exact H.trans ((mul_le_mul_of_nonneg_left hg F.hκ_nn).trans_eq (by rw [hκ]))

def base (d : ℕ) := fun _ : StaircaseSample d => unifSampleProb d

lemma clipped_error (hL : 2 ≤ L) (j : Fin L ↪ Fin d) (r g : StaircaseSample d → ℝ)
    (hr : ∀ x, 0 ≤ r x) (hm : ∑ x, base d x * r x = 1) :
    ((∑ x, truncProb j L x * r x) - 1)^2 ≤
      (∑ x, (truncProb j L x - unifSampleProb d) * g x)^2 +
        ∑ x, base d x * |r x - g x| := by
  let l := fun x => truncProb j L x - unifSampleProb d
  let F := fun f : StaircaseSample d → ℝ => ∑ x, l x * f x
  have hb (x) : |l x| ≤ base d x / 2 := by
    obtain ⟨hl,hu⟩ := truncDensityRatio_bounds (by omega) j L x
    have := unifSampleProb_pos d
    unfold l truncProb base
    rw [abs_le]
    constructor <;> nlinarith
  have hx (f : StaircaseSample d → ℝ) : |F f| ≤ (∑ x, base d x * |f x|)/2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right (hb x) (abs_nonneg (f x))]
  have hh : |F r| ≤ 1/2 := by simpa [abs_of_nonneg (hr _),hm] using hx r
  have heq : F r = (∑ x, truncProb j L x * r x) - 1 := by
    unfold F l
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    rw [← hm]
    rfl
  rw [← heq]
  change (F r)^2 ≤ (F g)^2 + _
  have hx' := hx (fun x => r x - g x)
  rw [show F (fun x => r x - g x) = F r - F g by
    simp [F,mul_sub,Finset.sum_sub_distrib]] at hx'
  have H := mul_le_mul_of_nonneg_right hh (abs_nonneg (F r - F g))
  rw [← abs_mul] at H
  nlinarith [le_abs_self (F r * (F r - F g)),sq_nonneg (F r - F g),abs_nonneg (F r - F g)]

lemma energy_avg (hL : 2 ≤ L) (hd : 4 * L ≤ d)
    (B : BlackboardProtocol n k (StaircaseSample d) R Z)
    {ε δ : ℝ} (hdp : ProbApproxDP B.transcriptMeasure HammingAdj ε δ) (i : Fin n) :
    (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
      ∑ j : Fin L ↪ Fin d, energy B (base d) (truncProb j L) i ≤
        3 / (8 * (L : ℝ)^2 * d) * (8 * Real.sinh (ε/2)^2) + 2 * δ := by
  have hp : ∀ x, 0 < base d x := fun _ => unifSampleProb_pos d
  have hn := fun x => (hp x).le
  have hs : ∑ x, base d x = 1 := sum_unifSampleProb d
  have := B.isProbabilityMeasure_transcriptLaw hn hs
  let a := fun z => (B.transcriptLaw (base d)).real {z}
  let r := density B (base d) i
  let g := fun z x => clip ε (r z x)
  let T := fun z => ∑ x, base d x * |r z x - g z x|
  let N := (Fintype.card (Fin L ↪ Fin d) : ℝ)
  let C := 3 / (8 * (L : ℝ)^2 * d) * (8 * Real.sinh (ε/2)^2)
  have he : ∑ z, a z * T z ≤ 2 * δ := by
    unfold T
    simp_rw [Finset.mul_sum,mul_left_comm (a _) (base d _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (tails B (base d) hp hs hdp i x) (hn x)) ?_
    rw [← Finset.sum_mul,hs,one_mul]
  have hne : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hN : 0 < N := by unfold N; positivity
  unfold energy
  rw [Finset.sum_comm,Finset.mul_sum]
  refine le_trans (b := ∑ z, a z * (C + T z)) ?_ ?_
  · apply Finset.sum_le_sum
    intro z _
    rw [← Finset.mul_sum,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    have hr (x) : 0 ≤ r z x := (mass_density B _ hp hs i z x).1
    have hm : ∑ x, base d x * r z x = 1 := normalized B _ hn hs i z
    have hg : ∑ x, base d x * (g z x - 1)^2 ≤ 8 * Real.sinh (ε/2)^2 := by
      refine le_trans (Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (clip_sq hdp.2.1 (hr x)) (hn x)) ?_
      simp_rw [mul_left_comm (base d _) (4 * _),← Finset.mul_sum,mul_add,mul_one,
        Finset.sum_add_distrib,hm,hs]
      exact le_of_eq (by ring)
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (s := Finset.univ) fun j _ => clipped_error hL j (r z) (g z) hr hm) (inv_nonneg.mpr hN.le)) ?_
    rw [Finset.sum_add_distrib,mul_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact add_le_add (spectral hL hd _ hg) (by change N⁻¹ * (N * T z) ≤ T z; field_simp; exact le_rfl)
  · simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    have h1 : ∑ z, a z = 1 := mass_one _
    rw [h1,one_mul]
    exact add_le_add le_rfl he

/-- For finite blackboards, full-transcript factorization removes the round
count entirely at the q = 1 endpoint. There is no upper limit on k. -/
theorem approx_avg (hL : 2 ≤ L) (hd : 4 * L ≤ d)
    (B : BlackboardProtocol n k (StaircaseSample d) R Z)
    {ε δ : ℝ} (he : 0 < ε) (hnδ : n * δ ≤ 1/200)
    (hdp : ProbApproxDP B.transcriptMeasure HammingAdj ε δ)
    (est : Transcript n k Z → (Fin d → Bool) → ℝ)
    (ha : (2/3 : ℝ) ≤ (Fintype.card (Fin L ↪ Fin d) : ℝ)⁻¹ *
      ∑ j : Fin L ↪ Fin d, (B.transcriptLaw (truncProb j L)).real
        {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ)^2)}) :
    (L : ℝ)^2 / (96 * Real.sinh (ε/2)^2) * d ≤ n := by
  let S := fun j : Fin L ↪ Fin d => {z | excessSqRisk (est z) j < 1 / (8 * (L : ℝ)^2)}
  let N := (Fintype.card (Fin L ↪ Fin d) : ℝ)
  have hne : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hN : 0 < N := by unfold N; positivity
  have hp : ∀ x, 0 ≤ base d x := fun _ => (unifSampleProb_pos d).le
  have hs : ∑ x, base d x = 1 := sum_unifSampleProb d
  have := B.isProbabilityMeasure_transcriptLaw hp hs
  have h0 : N⁻¹ * ∑ j, (B.transcriptLaw (base d)).real (S j) ≤ 1/6 :=
    packing_avg_prob_le_sixth hL hd (fun _ => B.transcriptLaw (base d)) (by intros; rfl)
      est (fun j => (Set.to_countable _).measurableSet)
  let C := 3 / (8 * (L : ℝ)^2 * d) * (8 * Real.sinh (ε/2)^2)
  have hE : N⁻¹ * (∑ j : Fin L ↪ Fin d, ∑ i, energy B (base d) (truncProb j L) i) ≤ n*(C + 2*δ) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    simpa [C,N,mul_add] using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      energy_avg hL hd B hdp i
  have H := ha.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (s := Finset.univ) fun j _ => change_measure B (base d) (fun _ => unifSampleProb_pos d) hs
      (truncProb j L) (fun x => (staircaseTruncatedFamily hL hd
        (by omega : 1 ≤ L) le_rfl).hfloor j L le_rfl x) (sum_truncProb j L) (S j))
        (inv_nonneg.mpr hN.le))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.sum_div,← Finset.mul_sum,mul_add,mul_add] at H
  have h1 : N⁻¹ * (N * (1/2)) = 1/2 := by field_simp
  have hc : 1/32 ≤ (n : ℝ)*C := by
    unfold N at *
    linarith only [h1,hE,h0,H,hnδ]
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h₁ : 0 < (Real.exp ε - 1)^2 := sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr he))
  have hs' : 0 < Real.sinh (ε/2)^2 := by
    linarith [four_mul_sinh_half_sq_eq ε,mul_pos (Real.exp_pos (-ε)) h₁]
  unfold C at hc
  field_simp at hc
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem approx_arbitrary_rounds {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d)
    (B : U → BlackboardProtocol n k (StaircaseSample d) R Z)
    {ε δ : ℝ} (he : 0 < ε) (hnδ : n * δ ≤ 1/200)
    (hdp : ∀ u, ProbApproxDP (B u).transcriptMeasure HammingAdj ε δ)
    (est : U → Transcript n k Z → (Fin d → Bool) → ℝ)
    (hm : ∀ j : Fin L ↪ Fin d, AEStronglyMeasurable
      (fun u => ((B u).transcriptLaw (truncProb j L)).real
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ)^2)}) μ)
    (ha : ∀ j : Fin L ↪ Fin d, 2/3 ≤ ∫ u, ((B u).transcriptLaw (truncProb j L)).real
      {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ)^2)} ∂μ) :
    (L : ℝ)^2 / (96 * Real.sinh (ε/2)^2) * d ≤ n := by
  have hne : Nonempty (Fin L ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨u,hu⟩ := exists_seed_avg_ge_of_integral_ge μ
    (fun u (j : Fin L ↪ Fin d) => ((B u).transcriptLaw (truncProb j L)).real
      {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ)^2)}) (2/3) (by
        intro j
        refine Integrable.of_bound (hm j) 1 (ae_of_all _ fun u => ?_)
        have : IsProbabilityMeasure ((B u).transcriptLaw (truncProb j L)) :=
          (B u).isProbabilityMeasure_transcriptLaw
          ((staircaseTruncatedFamily hL hd (by omega : 1 ≤ L) le_rfl).hP_nn j L)
          (sum_truncProb j L)
        rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) ha
  exact approx_avg hL hd (B u) he hnδ (hdp u) (est u) hu

theorem arbitrary_rounds {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (hL : 2 ≤ L) (hd : 4 * L ≤ d)
    (B : U → BlackboardProtocol n k (StaircaseSample d) R Z)
    {ε : ℝ} (he : 0 < ε) (hdp : ∀ u, (B u).IsPureLDP ε)
    (est : U → Transcript n k Z → (Fin d → Bool) → ℝ)
    (hm : ∀ j : Fin L ↪ Fin d, AEStronglyMeasurable
      (fun u => ((B u).transcriptLaw (truncProb j L)).real
        {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ)^2)}) μ)
    (ha : ∀ j : Fin L ↪ Fin d, 2/3 ≤ ∫ u, ((B u).transcriptLaw (truncProb j L)).real
      {z | excessSqRisk (est u z) j < 1 / (8 * (L : ℝ)^2)} ∂μ) :
    (L : ℝ)^2 / (96 * Real.sinh (ε/2)^2) * d ≤ n := by
  apply approx_arbitrary_rounds μ hL hd B he (δ := 0) (by norm_num) _ est hm ha
  exact fun u => ⟨fun _ => inferInstance, he.le,le_rfl, (hdp u).approxDP⟩

end Rectangle

section SpecAuditWitnesses

/-- At the q = 1 endpoint, this example uses 267 rounds, outside
the range of the comparison through Paper14's round-dependent bound. -/
theorem long_blackboard_witness {U R Z : Type*} [MeasurableSpace U] [MeasurableSpace R]
    [MeasurableSpace Z] [Fintype Z] [MeasurableSingletonClass Z]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (B : U → BlackboardProtocol n 267 (StaircaseSample 4096) R Z)
    {δ : ℝ} (hnδ : n * δ ≤ 1/200)
    (hdp : ∀ u, ProbApproxDP (B u).transcriptMeasure HammingAdj (Real.log 2) δ)
    (est : U → Rectangle.Transcript n 267 Z → (Fin 4096 → Bool) → ℝ)
    (hm : ∀ j : Fin 267 ↪ Fin 4096, AEStronglyMeasurable
      (fun u => ((B u).transcriptLaw (truncProb j 267)).real
        {z | excessSqRisk (est u z) j < 1 / (8 * ((267 : ℕ) : ℝ)^2)}) μ)
    (ha : ∀ j : Fin 267 ↪ Fin 4096, 2/3 ≤ ∫ u, ((B u).transcriptLaw (truncProb j 267)).real
      {z | excessSqRisk (est u z) j < 1 / (8 * ((267 : ℕ) : ℝ)^2)} ∂μ) :
    24333312 ≤ n := by
  have H := Rectangle.approx_arbitrary_rounds μ (by decide : 2 ≤ 267) (by decide)
    B (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hnδ hdp est hm ha
  have hs := four_mul_sinh_half_sq_eq (Real.log 2)
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hs
  rw [show Real.sinh (Real.log 2 / 2)^2 = 1/8 by linarith] at H
  norm_num at H
  exact_mod_cast H

end SpecAuditWitnesses

namespace Scalar
open Classical Packing Amplification
variable {X : Type*} [Fintype X]

def hit (p : PMF X) (x y : X) := if y = x then (pmfReal p x)⁻¹ else 0

lemma hit_mgf (p : PMF X) (x : X) {s q : ℝ} (hq : 0 < q)
    (hp : q ≤ pmfReal p x) (ht : |s| ≤ q) :
    avg p (fun y => Real.exp (s * hit p x y)) ≤ Real.exp (s + s^2/q) := by
  let a := pmfReal p x
  have ha : 0 < a := hq.trans_le hp
  have HH : |s/a| ≤ 1 := by rw [abs_div,abs_of_pos ha]; exact (div_le_one ha).mpr (ht.trans hp)
  have he (y) : Real.exp (s * hit p x y) =
      1 + (if y = x then Real.exp (s/a) - 1 else 0) := by
    by_cases h : y = x <;> simp [h,hit,a,div_eq_mul_inv]
  simp_rw [he]
  rw [SignTuple.avg_add,avg_const,avg]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have H := mul_le_mul_of_nonneg_left (abs_le.mp (Real.abs_exp_sub_one_sub_id_le HH)).2 ha.le
  have H1 : a * (s/a)^2 = s^2/a := by field_simp
  have H2 : s^2/a ≤ s^2/q := div_le_div_of_nonneg_left (sq_nonneg _) hq hp
  change 1 + a * _ ≤ _
  linarith [mul_div_cancel₀ s ha.ne']


lemma condition (p : Fin n → PMF X) (i : Fin n) (r : PMF X)
    (F : (Fin n → X) → ℝ) :
    avg r (fun x => avg (pmfPi p) (fun y => F (Function.update y i x))) =
      avg (pmfPi (Function.update p i r)) F := by
  let e : (X × (Fin n → X)) ≃ (X × (Fin n → X)) :=
    Function.Involutive.toPerm (fun a => (a.2 i,Function.update a.2 i a.1)) (by
      intro a; simp)
  have he (x : X) (y : Fin n → X) : e (x,y) = (y i,Function.update y i x) := rfl
  rw [← mul_one (avg _ F), ← pmfReal_sum_one (p i),mul_comm]
  unfold avg
  conv_rhs => rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let f := fun a : X × (Fin n → X) =>
    pmfReal (p i) a.1 * (pmfReal (pmfPi (Function.update p i r)) a.2 * F a.2)
  rw [show (∑ x, ∑ y, pmfReal (p i) x * (pmfReal (pmfPi (Function.update p i r)) y * F y)) =
    ∑ a, f a by rw [Fintype.sum_prod_type],← Equiv.sum_comp e f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [he]
  simp only [f,pmfPi_real_apply,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  have hh : ∏ j ∈ Finset.univ.erase i, pmfReal (Function.update p i r j)
      (Function.update y i x j) = ∏ j ∈ Finset.univ.erase i, pmfReal (p j) (y j) :=
    Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  rw [hh]
  ring

lemma swap_weight (p : Fin n → PMF X) (i j : Fin n) (hji : j ≠ i)
    (x u : X) (h : ∀ a, 0 < pmfReal (p j) a)
    (F : (Fin n → X) → ℝ) (hf : ∀ y, F (y ∘ Equiv.swap i j) = F y) :
    avg (pmfPi p) (fun y => hit (p j) u (y j) * F (Function.update y i x)) =
      avg (pmfPi p) (fun y => hit (p j) x (y j) * F (Function.update y i u)) := by
  have H (a b : X) : avg (pmfPi p) (fun y => hit (p j) b (y j) * F (Function.update y i a)) =
      avg (pmfPi p) (fun y => F (Function.update (Function.update y j b) i a)) := by
    conv_lhs => rw [← Function.update_eq_self j p, ← condition]
    simp only [Function.update_self]
    unfold avg
    rw [Finset.sum_eq_single b]
    · simp only [hit,↓reduceIte,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      have := h b
      field_simp
    · intro v _ hv
      simp [hit,hv]
    · simp
  rw [H,H]
  apply congrArg (avg (pmfPi p))
  funext y
  rw [← hf (Function.update (Function.update y j u) i x)]
  congr 1
  funext a
  by_cases h1 : a = i
  · simp [h1,hji]
  by_cases h2 : a = j
  · simp [h2,hji]
  simp [Equiv.swap_apply_of_ne_of_ne h1 h2,h1,h2]

def count (p : Fin n → PMF X) (i : Fin n) (x : X) (y : Fin n → X) :=
  ∑ j ∈ Finset.univ.erase i, hit (p j) x (y j)

lemma linear (p : Fin n → PMF X) (i : Fin n) (x : X)
    (F : (Fin n → X) → ℝ) (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 1) {s q c : ℝ} (hq : 0 < q)
    (hp : ∀ j, q ≤ pmfReal (p j) x) (ht : |s| ≤ q) :
    s * (avg (pmfPi p) (fun y => count p i x y * F y) -
      ((n-1 : ℕ) : ℝ)*c * avg (pmfPi p) F) ≤
      Real.exp (((n-1 : ℕ) : ℝ)*(s + s^2/q - s*c)) := by
  let f := fun (_ : X) j y => s * hit (p j) x y - s*c
  have H := mgf_sum p i f (c := s+s^2/q-s*c) (by
    intro z j _
    unfold f
    simp_rw [sub_eq_add_neg,Real.exp_add,mul_comm _ (Real.exp (-(s*c)))]
    rw [avg_scale,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hit_mgf (p j) x hq (hp j) ht) (by positivity))
  let S := fun y : Fin n → X => ∑ j ∈ Finset.univ.erase i, f (y i) j (y j)
  have he (y) : S y * F y =
      s * (count p i x y * F y - ((n-1 : ℕ) : ℝ)*c * F y) := by
    simp [S,f,count,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.card_erase_of_mem]
    ring
  have h : avg (pmfPi p) (fun y => S y * F y) ≤ _ := le_trans (b :=
      avg (pmfPi p) (fun y => Real.exp (S y))) (avg_mono _ (by
        intro y
        by_cases h : S y ≤ 0
        · exact (mul_nonpos_of_nonpos_of_nonneg h (hF y).1).trans (Real.exp_pos _).le
        · exact (mul_le_of_le_one_right (not_le.mp h).le (hF y).2).trans
            (by linarith [Real.add_one_le_exp (S y)]))) H
  simp_rw [he] at h
  rw [avg_scale,avg_sub,avg_scale _ (((n-1 : ℕ) : ℝ)*c)] at h
  exact h

theorem blanket (p r : Fin n → PMF X) (i : Fin n) (he : ∀ a, a ≠ i → p a = r a)
    (F : (Fin n → X) → ℝ) (hf : ∀ j y, F (y ∘ Equiv.swap i j) = F y)
    (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 1) {ε q δ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hq : 0 < q)
    (hp : ∀ j x, q ≤ pmfReal (p j) x)
    (hs : 16 ≤ ((n-1 : ℕ) : ℝ)*q*ε)
    (hδ : 2 * Real.exp (-(((n-1 : ℕ) : ℝ)*q*ε^2/36)) ≤ δ) :
    avg (pmfPi p) F ≤ Real.exp ε * avg (pmfPi r) F + δ := by
  let G := fun x (y : Fin n → X) => F (Function.update y i x)
  let A := fun x => avg (pmfPi p) (G x)
  let N := ((n-1 : ℕ) : ℝ)
  let t := q*ε/6
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ q := by unfold t; nlinarith
  have hm (x u) :
      avg (pmfPi p) (fun y => count p i u y * G x y) =
        avg (pmfPi p) (fun y => count p i x y * G u y) := by
    unfold count avg
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ)]
    exact Finset.sum_congr rfl fun j hj => swap_weight p i j (Finset.ne_of_mem_erase hj)
      x u (fun a => hq.trans_le (hp j a)) F (hf j)
  have hc (x u) : A x ≤ Real.exp ε * A u + δ := by
    have H := add_le_add
      (linear p i u (G x) (fun y => hF _) (c := 1-ε/3) (s := -t) hq
        (fun j => hp j _) (by rwa [abs_neg,abs_of_pos ht]))
      (linear p i x (G u) (fun y => hF _) (c := 1+ε/3) (s := t) hq
        (fun j => hp j _) (by rwa [abs_of_pos ht]))
    rw [hm,show -t + (-t)^2/q - -t * (1-ε/3) = -(q*ε^2/36) by
      unfold t; field_simp; ring,show t + t^2/q - t * (1+ε/3) = -(q*ε^2/36) by
      unfold t; field_simp; ring,show N * -(q*ε^2/36) = -(N*q*ε^2/36) by ring] at H
    have h1 : t * N * ((1-ε/3)*A x - (1+ε/3)*A u) ≤ δ := by
      unfold N A
      unfold N at H
      linarith only [H,hδ]
    have ha : 0 ≤ A u := Finset.sum_nonneg fun y _ => mul_nonneg (pmfReal_nonneg _ _) (hF _).1
    have h2 : (1+ε/3) * A u ≤ (1-ε/3) * (Real.exp ε * A u) := by
      have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ε)
        (show 0 ≤ 1-ε/3 by linarith)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) ha
    have h3 : 1 ≤ t*N*(1-ε/3) := by
      change 16 ≤ N*q*ε at hs
      have h : 2 ≤ t*N := by unfold t; linarith
      nlinarith
    by_cases h : A x ≤ Real.exp ε * A u
    · exact h.trans (le_add_of_nonneg_right ((by positivity : 0 ≤ 2 * Real.exp _).trans hδ))
    have hn : 0 ≤ N := by unfold N; positivity
    linarith only [h1,mul_le_mul_of_nonneg_left h2 (mul_nonneg ht.le hn),
      mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr (not_le.mp h).le)]
  have heq : Function.update p i (r i) = r := by
    funext j
    by_cases h : j = i <;> simp [h,he]
  have H (x) : A x ≤ Real.exp ε * avg (r i) A + δ := by
    have h := avg_mono (r i) (fun u => hc x u)
    rwa [avg_const,SignTuple.avg_add,avg_scale,avg_const] at h
  have H' := avg_mono (p i) H
  rw [avg_const] at H'
  unfold A G at H'
  rw [condition,condition,heq,Function.update_eq_self] at H'
  exact H'

abbrev Grid (m : ℕ) := Fin (m+1)
variable {m : ℕ}

def scaled (m : ℕ) (x : Ball 1) := (x.val 0 + 1) * m / 2
def left (m : ℕ) (x : Ball 1) := min (m-1) ⌊scaled m x⌋₊
def frac (m : ℕ) (x : Ball 1) := scaled m x - left m x
def val (j : Grid m) : ℝ := 2*j.val / m - 1
def mix (m : ℕ) : ℝ := 1/(m : ℝ)^2

lemma mix_range (hm : 2 ≤ m) : 0 < mix m ∧ mix m ≤ 1/2 := by
  have H : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  unfold mix
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma frac_range (hm : 2 ≤ m) (x : Ball 1) : 0 ≤ frac m x ∧ frac m x ≤ 1 := by
  have h := coord x 0
  have h1 : 0 ≤ scaled m x := by unfold scaled; exact div_nonneg (mul_nonneg (by nlinarith) (by positivity)) (by norm_num)
  have h2 : scaled m x ≤ m := by
    unfold scaled
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : x.val 0 ≤ 1) (Nat.cast_nonneg (α := ℝ) m)]
  unfold frac left
  rw [Nat.cast_min,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  constructor
  · exact sub_nonneg.mpr (min_le_of_right_le (Nat.floor_le h1))
  · rw [sub_le_comm]
    exact le_min (by linarith) (by linarith [Nat.lt_floor_add_one (scaled m x)])

def sample (hm : 2 ≤ m) (x : Ball 1) (b : Bool) : Grid m :=
  ⟨left m x + if b then 1 else 0, by
    have := min_le_left (m-1) ⌊scaled m x⌋₊
    unfold left
    split <;> omega⟩

def rounded (hm : 2 ≤ m) (x : Ball 1) : PMF (Grid m) :=
  (pmfOfReal (bernBit (frac m x)) (bernBit_nonneg (frac_range hm x).1
    (frac_range hm x).2) (bernBit_sum_one _)).map (sample hm x)

def uniform (m : ℕ) := uniformFintypePMF (Grid m)

def channel (hm : 2 ≤ m) (x : Ball 1) : PMF (Grid m) :=
  pmfOfReal (fun y => (1-mix m)*pmfReal (rounded hm x) y + mix m*pmfReal (uniform m) y)
    (fun y => add_nonneg (mul_nonneg (by linarith [(mix_range hm).2]) (pmfReal_nonneg _ _))
      (mul_nonneg (mix_range hm).1.le (pmfReal_nonneg _ _))) (by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,pmfReal_sum_one,pmfReal_sum_one]
        ring)

lemma average (hm : 2 ≤ m) (x : Ball 1) (f : Grid m → ℝ) :
    avg (channel hm x) f = (1-mix m)*avg (rounded hm x) f + mix m*avg (uniform m) f := by
  simp only [avg,channel,pmfReal_pmfOfReal,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]

lemma mean (hm : 2 ≤ m) (x : Ball 1) : avg (rounded hm x) val = x.val 0 := by
  have h : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [rounded,avg_map,avg,Fintype.sum_bool]
  simp [sample,val,pmfReal_pmfOfReal,bernBit,frac,scaled]
  field_simp
  ring

def read (z : Grid m) := (val z - mix m * avg (uniform m) val) / (1 - mix m)

lemma centered (hm : 2 ≤ m) (x : Ball 1) :
    avg (channel hm x) (fun y => read y - x.val 0) = 0 := by
  have H : 0 < 1 - mix m := by linarith [(mix_range hm).2]
  rw [avg_sub,avg_const]
  unfold read
  simp_rw [div_eq_inv_mul]
  rw [avg_scale,avg_sub,avg_const,average,mean]
  field_simp
  ring

lemma rounded_error (hm : 2 ≤ m) (x : Ball 1) :
    avg (rounded hm x) (fun z => (val z - x.val 0)^2) ≤ 4 * mix m := by
  have h : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  unfold rounded
  rw [avg_map]
  refine le_trans (avg_mono _ (g := fun _ => 4 * mix m) ?_) (avg_const _ _).le
  intro b
  have he : val (sample hm x b) - x.val 0 =
      2 * ((if b then (1 : ℝ) else 0) - frac m x) / m := by
    unfold val sample frac scaled
    cases b <;> simp <;> field_simp <;> ring
  have hx : ((if b then (1 : ℝ) else 0) - frac m x)^2 ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := frac_range hm x
    split <;> nlinarith
  rw [he,div_pow,mul_pow,mix,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma variance (hm : 2 ≤ m) (x : Ball 1) :
    avg (channel hm x) (fun z => (read z - x.val 0)^2) ≤ 32 * mix m := by
  have h : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq := mix_range hm
  have hb : avg (uniform m) (fun z => (val z - x.val 0)^2) ≤ 4 := by
    refine le_trans (avg_mono _ (g := fun _ => 4) ?_) (avg_const _ _).le
    intro z
    have hz : (z.val : ℝ) ≤ m := by exact_mod_cast (Nat.le_of_lt_succ z.isLt)
    have H : 2*z.val / (m : ℝ) ≤ 2 := by rw [div_le_iff₀ h]; linarith
    have := coord x 0
    have : 0 ≤ 2*z.val / (m : ℝ) := by positivity
    unfold val
    rw [show (4 : ℝ) = 2^2 by norm_num]
    exact sq_le_sq' (by nlinarith) (by nlinarith)
  have hraw : avg (channel hm x) (fun z => (val z - x.val 0)^2) ≤ 8 * mix m := by
    rw [average]
    nlinarith [mul_le_mul_of_nonneg_left (rounded_error hm x) (show 0 ≤ 1 - mix m by linarith),
      mul_le_mul_of_nonneg_left hb hq.1.le]
  let a := mix m * (avg (uniform m) val - x.val 0)
  have he (z : Grid m) : (val z - x.val 0)^2 =
      (1 - mix m)^2 * (read z - x.val 0)^2 +
      ((2*a*(1-mix m)) * (read z - x.val 0) + a^2) := by
    have hx : 0 < 1 - mix m := by linarith
    unfold read a
    field_simp
    ring
  simp_rw [he] at hraw
  rw [SignTuple.avg_add,avg_scale,SignTuple.avg_add,avg_scale,centered,avg_const] at hraw
  apply le_of_mul_le_mul_left _ (by nlinarith : 0 < (1 - mix m)^2)
  nlinarith [sq_nonneg a,mul_le_mul_of_nonneg_right (show 1/4 ≤ (1 - mix m)^2 by nlinarith) hq.1.le]

def pack (y : Grid m) : BoundedMultiset (Grid m) 1 := ⟨{y},by simp⟩

def protocol (n : ℕ) (hm : 2 ≤ m) : ShuffleProtocol (Ball 1) Unit (Grid m) n 1 :=
  ⟨PMF.pure (),fun _ _ x => (channel hm x).map pack⟩

def observe (y : Fin n → Grid m) := ((),shuffleHist (fun i => pack (y i)))

lemma view_eq (D : Fin n → Ball 1) (hm : 2 ≤ m) :
    (protocol n hm).shuffleViewPMF D =
      (pmfPi (fun i => channel hm (D i))).map observe := by
  unfold ShuffleProtocol.shuffleViewPMF ShuffleProtocol.rawJointPMF protocol jointPMF
  simp only [PMF.pure_bind,PMF.map_comp]
  rw [SignTuple.mapped]
  simp only [PMF.map_comp]
  rfl

lemma observe_swap (i j : Fin n) (y : Fin n → Grid m) :
    observe (y ∘ Equiv.swap i j) = observe y := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  exact Equiv.sum_comp (Equiv.swap i j) (fun a => (pack (y a)).val)

def floorMass (m : ℕ) : ℝ := mix m / (m+1 : ℝ)

theorem private_view (hn : 1 ≤ n) (hm : 2 ≤ m) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hs : 16 ≤ ((n-1 : ℕ) : ℝ)*floorMass m*ε)
    (hδ : 2 * Real.exp (-(((n-1 : ℕ) : ℝ)*floorMass m*ε^2/36)) ≤ δ) :
    (protocol n hm).IsShuffleDP ε δ := by
  let _ : MeasurableSpace (Unit × BoundedMultiset (Grid m) (n*1)) := ⊤
  have hd0 : 0 ≤ δ := le_trans (by positivity) hδ
  refine ⟨fun _ => inferInstance, hε.le,hd0,?_⟩
  intro D E ha S _
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ∀ j, j ≠ i → D j = E j := by
    by_cases h : D = E
    · exact ⟨⟨0, hn⟩, fun _ _ => by rw [h]⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine ⟨i, fun j hj => ?_⟩
    by_contra he
    unfold HammingAdj HammingDist hammingDist at ha
    exact hj (Finset.card_le_one.mp ha j (by simp [he]) i (by simp [hi]))
  let F := fun y : Fin n → Grid m => if observe y ∈ S then (1 : ℝ) else 0
  have H (X : Fin n → Ball 1) : ((protocol n hm).shuffleViewPMF X).toMeasure.real S =
      avg (pmfPi fun j => channel hm (X j)) F := by
    rw [view_eq,measureReal_def,PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
      (Set.to_countable _).measurableSet,pmf_toMeasure_apply_finset]
    simp [F,avg]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_ofReal hd0]
  change ((protocol n hm).shuffleViewPMF D).toMeasure.real S ≤
    Real.exp ε * ((protocol n hm).shuffleViewPMF E).toMeasure.real S + δ
  rw [H,H]
  have hq : 0 < floorMass m := div_pos (mix_range hm).1 (by positivity)
  refine blanket _ _ i (fun j hj => by rw [hi j hj]) F (fun j y => by simp [F,observe_swap])
    (fun y => by unfold F; split <;> norm_num) hε hε' hq ?_ hs hδ
  intro j y
  rw [channel,pmfReal_pmfOfReal]
  refine le_add_of_nonneg_of_le (mul_nonneg (by linarith [(mix_range hm).2]) (pmfReal_nonneg _ _)) ?_
  simp [uniform,pmfReal_uniformFintypePMF,Grid,floorMass,div_eq_mul_inv]

lemma error (hm : 2 ≤ m) (D : Fin n → Ball 1) :
    avg (pmfPi fun i => channel hm (D i))
      (fun y => ((∑ i, read (y i)) - target D 0)^2) ≤ 32*n*mix m := by
  let p := fun i => channel hm (D i)
  let r := fun i (z : Grid m) => read z - (D i).val 0
  have he (y : Fin n → Grid m) : (∑ i, read (y i)) - target D 0 = ∑ i, r i (y i) := by
    simp [r,target,Finset.sum_sub_distrib]
  simp_rw [he]
  have h₂ : avg (pmfPi p) (fun y => (∑ i, r i (y i))^2) = ∑ i, avg (p i) (fun x => (r i x)^2) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [avg_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [avg_sum,Finset.sum_eq_single i]
    · exact avg_pi p i (fun x => r i x * r i x)
    · intro j _ hj
      simp only [avg,pmfPi_real_apply]
      exact cross_zero (fun k => pmfReal (p k)) j i hj (r j) (r i) (centered hm _)
    · simp
  rw [h₂]
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => variance hm (D i)) ?_
  simp
  exact le_of_eq (by ring)
def total : Multiset (Grid m) →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (read))

def analyze (n : ℕ) (_ : Unit) (h : BoundedMultiset (Grid m) (n*1)) : Measure (Vec 1) :=
  Measure.dirac fun _ => (1 / (n : ℝ)) * total h.val

instance (w : Unit) (h : BoundedMultiset (Grid m) (n * 1)) :
    IsProbabilityMeasure (analyze n w h) := by unfold analyze; infer_instance

theorem single_error (D : Fin n → Ball 1) (hn : 0 < n) (hm : 2 ≤ m) :
    singleRisk (protocol n hm) (analyze n) D ≤ ENNReal.ofReal (32 * n * mix m) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let f := fun wh : Unit × BoundedMultiset (Grid m) (n*1) =>
    sqL2Dist 1 (fun _ => total wh.2.val) (target D)
  let P := (protocol n hm).shuffleViewPMF D
  have he : singleRisk (protocol n hm) (analyze n) D = ENNReal.ofReal (avg P f) := by
    unfold singleRisk avg
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (f := fun x => pmfReal P x * f x) (fun _ _ =>
      mul_nonneg (pmfReal_nonneg _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    apply Finset.sum_congr rfl
    intro wh _
    rw [analyze,lintegral_dirac,ENNReal.ofReal_mul (pmfReal_nonneg _ _),
      pmfReal,ENNReal.ofReal_toReal (P.apply_ne_top _),mul_left_comm,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    unfold f sqL2Dist
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  rw [he,show P = _ from view_eq D hm,avg_map]
  apply ENNReal.ofReal_le_ofReal
  have H (y : Fin n → Grid m) : total (observe y).2.val = ∑ i, read (y i) := by
    change total (∑ i, ({y i} : Multiset (Grid m))) = _
    rw [map_sum]
    simp [total]
  simpa only [f,H,sqL2Dist,Fin.sum_univ_one] using error hm D


/-- Stochastic rounding into m intervals. The random report probability
is m⁻². The grid parameter is chosen by taking a cube root. -/
theorem calibrated (hn : 2 ≤ n) {ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hs : 0 < δ)
    (hs' : 1 ≤ Real.log (2/δ))
    (hsize : 576 * Real.log (2/δ) ≤ ((n-1 : ℕ) : ℝ) * ε^2) :
    let A := ((n-1 : ℕ) : ℝ) * ε^2 / (72 * Real.log (2/δ))
    ∃ (m : ℕ) (hm : 2 ≤ m), (protocol n hm).IsShuffleDP ε δ ∧
      ∀ D, singleRisk (protocol n hm) (analyze n) D ≤
        ENNReal.ofReal (128 * n / A^((2 : ℝ)/3)) := by
  intro A
  have hl : 0 < Real.log (2/δ) := by linarith
  have hA : 8 ≤ A := by unfold A; rw [le_div_iff₀ (by positivity)]; linarith
  have ha : 0 < A := by linarith
  let a := A^((1 : ℝ)/3)
  have hc : a^3 = A := by
    unfold a
    rw [← Real.rpow_mul_natCast ha.le]
    norm_num
  have hb : 2 ≤ a := by
    by_contra! h
    linarith [pow_lt_pow_left₀ h (by unfold a; positivity) (by decide : 3 ≠ (0:ℕ))]
  let m := ⌊a⌋₊
  have hm : 2 ≤ m := Nat.le_floor (by simpa using hb)
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hma : (m : ℝ) ≤ a := Nat.floor_le (by linarith)
  have ham : a ≤ 2*m := by linarith [show a < (m : ℝ)+1 from Nat.lt_floor_add_one a]
  have hm3 : (m : ℝ)^3 ≤ A := (pow_le_pow_left₀ (by positivity) hma 3).trans_eq hc
  have hM : 36 * Real.log (2/δ) ≤ ((n-1 : ℕ) : ℝ)*floorMass m*ε^2 := by
    have H := (le_div_iff₀ (by positivity : 0 < 72 * Real.log (2/δ))).mp hm3
    unfold floorMass mix
    field_simp
    linarith [mul_nonneg (mul_nonneg hl.le (sq_nonneg (m : ℝ)))
      (show 0 ≤ (m : ℝ) - 1 by linarith)]
  refine ⟨m,hm,private_view (by omega) hm he he' ?_ ?_,fun D =>
    (single_error D (by omega) hm).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have hq : 0 < floorMass m := div_pos (mix_range hm).1 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (show ε^2 ≤ ε by nlinarith)
      (by positivity : 0 ≤ ((n-1 : ℕ) : ℝ)*floorMass m)]
  · rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm δ,
      ← div_le_iff₀ hs,← Real.log_le_iff_le_exp (by positivity)]
    linarith
  · have hx : A^((2 : ℝ)/3) = a^2 := by
      unfold a
      rw [← Real.rpow_mul_natCast ha.le]
      norm_num
    rw [hx,mix]
    field_simp
    nlinarith [pow_le_pow_left₀ (by linarith) ham 2]

end Scalar

namespace Converse
open Classical Packing
variable {W M Y : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype Y]

abbrev Symbol (M : Type*) := Sym (Option M) 1

omit [Fintype M] [DecidableEq M] in
lemma present (z : Symbol M) (y : Fin n → Symbol M) :
    z.val ≤ (paddedShuffleHist y).val ↔ ∃ i, z = y i := by
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp z.property
  change z.val ≤ ∑ i, (y i).val ↔ _
  rw [ha,Multiset.singleton_le,Multiset.mem_sum]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨b,hb⟩ := Multiset.card_eq_one.mp (y i).property
    rw [hb,Multiset.mem_singleton] at hi
    exact ⟨i,Sym.coe_injective (by change z.val = (y i).val; rw [ha,hb,hi])⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,Finset.mem_univ _,by rw [ha]; simp⟩

def miss (p : PMF Y) (T : Set Y) := avg p (fun y => if y ∈ T then (0 : ℝ) else 1)

lemma miss_range (p : PMF Y) (T : Set Y) : 0 ≤ miss p T ∧ miss p T ≤ 1 := by
  unfold miss
  constructor
  · exact (avg_const p 0).symm.le.trans (avg_mono p (by intro; split <;> norm_num))
  · exact (avg_mono p (g := fun _ => 1) (by intro; split <;> norm_num)).trans (avg_const p 1).le

def absent (T : W → Set (Symbol M)) (U : Set W) : Set (W × Sym (Option M) (n*1)) :=
  {z | z.1 ∈ U ∧ ∀ u ∈ T z.1, ¬ u.val ≤ z.2.val}

variable (P : ShuffleProtocol (Ball d) W M n 1)

lemma absent_prob (D : Fin n → Ball d) (T : W → Set (Symbol M)) (U : Set W) :
    letI : MeasurableSpace (W × Sym (Option M) (n*1)) := ⊤
    (P.paddedShuffleViewPMF D).toMeasure.real (absent T U) =
      avg P.publicCoin (fun w => if w ∈ U then
        ∏ i, miss (P.paddedRandomizer i w (D i)) (T w) else 0) := by
  let _ : MeasurableSpace (W × Sym (Option M) (n*1)) := ⊤
  let f := fun z : W × Sym (Option M) (n*1) => if z ∈ absent T U then (1 : ℝ) else 0
  have he : (P.paddedShuffleViewPMF D).toMeasure.real (absent T U) =
      avg (P.paddedShuffleViewPMF D) f := by
    rw [measureReal_def,pmf_toMeasure_apply_finset]
    simp [avg,f]
  rw [he,ShuffleProtocol.paddedShuffleViewPMF,avg_map,ShuffleProtocol.paddedJointPMF,avg_joint]
  apply congrArg (avg P.publicCoin)
  funext w
  by_cases hw : w ∈ U
  · rw [ite_eq_left hw]
    unfold miss
    rw [← Amplification.prod_avg]
    apply congrArg (avg _)
    funext y
    have H : (w,paddedShuffleHist y) ∈ absent T U ↔ ∀ i, y i ∉ T w := by
      simp only [absent,Set.mem_ofPred_eq,hw,true_and,present]
      exact ⟨fun h i hi => h _ hi ⟨i,rfl⟩,fun h u hu ⟨i,e⟩ => h i (e ▸ hu)⟩
    have hh (i : Fin n) : (if y i ∈ T w then (0 : ℝ) else 1) =
        if y i ∉ T w then 1 else 0 := by rw [ite_not]
    simp only [f,H,hh,Finset.prod_boole,Finset.mem_univ,forall_const]
  · simp [f,absent,hw,avg_const]

def threshold (n : ℕ) := Real.log n / (4 * n)

lemma power_bound (hn : 160 ≤ n) {q : ℝ} (h : 1 - q ≤ threshold n) :
    3/4 ≤ q ∧ 1/(n : ℝ) ≤ q^(n-1) := by
  have hn' : 160 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [threshold,le_div_iff₀ (by positivity)] at h
  have hq : 3/4 ≤ q := by
    by_contra! h'
    nlinarith [Real.log_le_self hn0.le]
  refine ⟨hq,?_⟩
  have hq' : 0 < q := by linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_div (by norm_num) hn0.ne',
    Real.log_one,Real.log_pow]
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hq')
  rw [Real.log_inv] at H
  have ht : -Real.log q ≤ 4 * (1-q) ∨ 1 ≤ q := by
    rcases le_total 1 q with h|h
    · exact Or.inr h
    · left
      have hx : q⁻¹ ≤ 4 * (1-q) + 1 := by rw [inv_le_iff_one_le_mul₀ hq']; nlinarith
      linarith
  rcases ht with H|H
  · rcases le_total q 1 with hq1|hq1
    · have h' := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α := ℝ) (n-1))
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h' ⊢
      linarith
    · exact le_trans (by linarith [log_ge_one hn] : 0 - Real.log n ≤ 0)
        (mul_nonneg (by positivity) (Real.log_nonneg hq1))
  · exact le_trans (by linarith [log_ge_one hn] : 0 - Real.log n ≤ 0)
      (mul_nonneg (by positivity) (Real.log_nonneg H))

def Common := ∀ (i j : Fin n) (w : W) (x : Ball d),
  P.paddedRandomizer i w x = P.paddedRandomizer j w x

lemma test (hn : 160 ≤ n) (hc : Common P)
    {ε δ : ℝ} (hp : P.IsShuffleDP ε δ) (he : ε ≤ 1) (hs : δ ≤ 1/(n : ℝ)^2)
    (i : Fin n) (x b : Ball d) (T : W → Set (Symbol M)) :
    1/16 ≤ avg P.publicCoin (fun w => miss (P.paddedRandomizer i w x) (T w)) +
      (1/threshold n) * avg P.publicCoin
        (fun w => 1 - miss (P.paddedRandomizer i w b) (T w)) := by
  let _ : MeasurableSpace (W × Sym (Option M) (n*1)) := ⊤
  let a := fun w => miss (P.paddedRandomizer i w x) (T w)
  let q := fun w => miss (P.paddedRandomizer i w b) (T w)
  let U := {w | 1-q w ≤ threshold n ∧ a w ≤ 1/8}
  let D := fun _ : Fin n => b
  let E := Function.update D i x
  have hadj : HammingAdj D E := by
    unfold HammingAdj HammingDist hammingDist
    have H (j) (hj : D j ≠ E j) : j = i := by
      by_contra h
      simp [E,h] at hj
    exact Finset.card_le_one.mpr fun j hj k hk =>
      (H j (Finset.mem_filter.mp hj).2).trans (H k (Finset.mem_filter.mp hk).2).symm
  have H := ENNReal.toReal_mono (by finiteness)
    (hp.padded.2.2.2 D E hadj (absent T U) (by trivial))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_ofReal hp.2.2.1,
    ← measureReal_def,← measureReal_def,absent_prob,absent_prob] at H
  let I := fun w => if w ∈ U then (1 : ℝ) else 0
  have hn' : 160 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hU : 1/(4*n : ℝ) * avg P.publicCoin I ≤ δ := by
    apply le_trans _ (sub_le_iff_le_add'.mpr H)
    rw [← avg_scale,← avg_scale,← avg_sub]
    apply avg_mono
    intro w
    by_cases hw : w ∈ U
    · simp only [I,hw,↓reduceIte,mul_one]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (f := fun j => miss (P.paddedRandomizer j w (E j)) (T w))
          _ (Finset.mem_univ i)]
      have hD (j) : miss (P.paddedRandomizer j w (D j)) (T w) = q w := by
        unfold D q; rw [hc j i]
      have hE : E i = x := Function.update_self _ _ _
      have hE' : ∏ j ∈ Finset.univ.erase i, miss (P.paddedRandomizer j w (E j)) (T w) =
          ∏ _j ∈ Finset.univ.erase i, q w := Finset.prod_congr rfl fun j hj => by
        rw [show E j = D j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _,hD]
      rw [hE',hE]
      simp only [hD,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      obtain ⟨hq,hpow⟩ := power_bound hn hw.1
      have ha : Real.exp ε * a w ≤ 3 * (1/8) :=
        mul_le_mul ((Real.exp_le_exp.mpr he).trans (by linarith [Real.exp_one_lt_d9]))
          hw.2 (miss_range _ _).1 (by norm_num)
      change _ ≤ q w * _ - Real.exp ε * (a w * _)
      rw [show (1 : ℝ)/(4*n) = 1/4 * (1/n) by ring]
      linarith [mul_le_mul (show 1/4 ≤ q w - Real.exp ε * a w by linarith)
        hpow (by positivity) (by linarith)]
    · simp [hw,I]
  have hi : avg P.publicCoin I ≤ 1/2 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at hU
    refine hU.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
    field_simp
    linarith
  have ht : 0 < threshold n := div_pos (by linarith [log_ge_one hn]) (by positivity)
  have ht' (w) : 1/8 - (1/8)*I w ≤ a w + (1/threshold n)*(1-q w) := by
    have hq : 0 ≤ 1-q w := sub_nonneg.mpr (miss_range _ _).2
    have ha : 0 ≤ a w := (miss_range _ _).1
    have hb := mul_nonneg (by positivity : 0 ≤ 1/threshold n) hq
    unfold I
    split
    · linarith
    next hw =>
      change ¬(1-q w ≤ threshold n ∧ a w ≤ 1/8) at hw
      by_cases h : 1-q w ≤ threshold n
      · linarith [not_le.mp (fun h' => hw ⟨h,h'⟩ : ¬ a w ≤ 1/8)]
      have H : 1 ≤ 1/threshold n * (1-q w) := by
        rw [one_div,le_inv_mul_iff₀ ht]; linarith
      linarith
  have H' := avg_mono P.publicCoin ht'
  rw [avg_sub,avg_const,avg_scale,SignTuple.avg_add,avg_scale] at H'
  exact le_trans (by linarith) H'

def mark (r : ℝ) (T : Set (Symbol M)) (a : Option M) :=
  if (⟨{a},by simp⟩ : Symbol M) ∈ T then 1+r else 1

omit [Fintype M] [DecidableEq M] in
lemma mark_prod (r : ℝ) (T : Set (Symbol M)) (y : Fin n → Symbol M) :
    (Multiset.map (mark r T) (paddedShuffleHist y).val).prod =
      ∏ j, (1 + r * (1 - if y j ∈ T then (0 : ℝ) else 1)) := by
  change (Multiset.mapAddMonoidHom (mark r T) (∑ j, (y j).val)).prod = _
  rw [map_sum,Multiset.prod_sum]
  apply Finset.prod_congr rfl
  intro j _
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp (y j).property
  have heq : y j = ⟨{a},by simp⟩ := Sym.coe_injective ha
  change (Multiset.map (mark r T) (y j).val).prod = _
  rw [ha,heq]
  by_cases h : (⟨{a},by simp⟩ : Symbol M) ∈ T
  · simp [mark,h]; split <;> first | contradiction | ring
  · simp [mark,h]; split <;> first | contradiction | norm_num

def score (r : ℝ) (T : Set (Symbol M)) (w : W) (h : W × Sym (Option M) (n*1)) :=
  if h.1 = w then (Multiset.map (mark r T) h.2.val).prod else 0

lemma mark_avg (r : ℝ) (T : Set (Symbol M)) (w : W) (D : Fin n → Ball d) :
    avg (P.paddedShuffleViewPMF D) (score r T w) = pmfReal P.publicCoin w *
      ∏ j, (1 + r * (1 - miss (P.paddedRandomizer j w (D j)) T)) := by
  rw [ShuffleProtocol.paddedShuffleViewPMF,avg_map,ShuffleProtocol.paddedJointPMF,avg_joint]
  unfold avg
  rw [Finset.sum_eq_single w]
  · simp only [score,↓reduceIte,mark_prod]
    congr 1
    change avg (pmfPi _) _ = _
    rw [Amplification.prod_avg _ (fun _ z => 1 + r * (1 - if z ∈ T then (0 : ℝ) else 1))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [SignTuple.avg_add,avg_const,avg_scale,avg_sub,avg_const]
    rfl
  · intro v _ hv
    simp [score,hv]
  · simp

theorem pure_test {ε : ℝ} (hp : P.IsShuffleDP ε 0)
    (i : Fin n) (x b : Ball d) (T : W → Set (Symbol M)) :
    1/16 ≤ avg P.publicCoin (fun w => miss (P.paddedRandomizer i w x) (T w)) +
      (1/Real.exp (-ε)) * avg P.publicCoin
        (fun w => 1 - miss (P.paddedRandomizer i w b) (T w)) := by
  let _ : MeasurableSpace (W × Sym (Option M) (n*1)) := ⊤
  let D := fun _ : Fin n => x
  let E := Function.update D i b
  have hadj : HammingAdj D E := by
    unfold HammingAdj HammingDist hammingDist
    have H (j) (hj : D j ≠ E j) : j = i := by
      by_contra h
      simp [E,h] at hj
    exact Finset.card_le_one.mpr fun j hj k hk =>
      (H j (Finset.mem_filter.mp hj).2).trans (H k (Finset.mem_filter.mp hk).2).symm
  let t := Real.exp ε
  let r := 2*t
  have ht : 0 < t := Real.exp_pos _
  have hr : 0 < r := by unfold r; positivity
  rw [show 1/Real.exp (-ε) = Real.exp ε by rw [Real.exp_neg,one_div,inv_inv],← avg_scale,← SignTuple.avg_add]
  conv_lhs => rw [← avg_const P.publicCoin (1/16)]
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : pmfReal P.publicCoin w = 0
  · simp [hw]
  have hw' := lt_of_le_of_ne (pmfReal_nonneg _ _) (Ne.symm hw)
  have he : avg (P.paddedShuffleViewPMF D) (score r (T w) w) ≤
      t * avg (P.paddedShuffleViewPMF E) (score r (T w) w) := by
    unfold avg
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    rw [← mul_assoc]
    have H := hp.padded.2.2.2 D E hadj {z} (measurableSet_singleton _)
    rw [ENNReal.ofReal_zero,add_zero,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at H
    have H' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((P.paddedShuffleViewPMF E).apply_ne_top z)) H
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.le] at H'
    refine mul_le_mul_of_nonneg_right H' ?_
    unfold score
    split
    · apply Multiset.prod_nonneg
      intro a ha
      obtain ⟨u,_,rfl⟩ := Multiset.mem_map.mp ha
      unfold mark
      split <;> linarith
    · exact le_rfl
  let f := fun j y => 1 + r * (1 - miss (P.paddedRandomizer j w y) (T w))
  rw [mark_avg,mark_avg,mul_left_comm t] at he
  have H := le_of_mul_le_mul_left he hw'
  change (∏ j, f j (D j)) ≤ t * ∏ j, f j (E j) at H
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => f j (E j)) (Finset.mem_univ i)] at H
  have H' := Finset.prod_congr (s₁ := Finset.univ.erase i) (f := fun j => f j (E j))
    (g := fun j => f j (D j)) rfl (fun j hj => by simp [E,Finset.ne_of_mem_erase hj])
  rw [H',← mul_assoc,show E i = b from Function.update_self _ _ _] at H
  have hm : 0 < ∏ j ∈ Finset.univ.erase i, f j (D j) :=
    Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hr.le (sub_nonneg.mpr (miss_range _ _).2))
  have hl := le_of_mul_le_mul_right H hm
  unfold f r D at hl
  apply mul_le_mul_of_nonneg_left _ hw'.le
  apply le_of_mul_le_mul_left _ ht
  change t*_ ≤ t * (_ + t * _)
  linarith

variable {m : ℕ} [NeZero m]

def prior (m : ℕ) [NeZero m] : PMF (Fin m × Bool) :=
  jointPMF (uniformFintypePMF (Fin m)) (fun _ => uniformFintypePMF Bool)

def alt (b : Ball d) (c : Fin m → Ball d) (z : Fin m × Bool) := if z.2 then c z.1 else b

lemma prior_avg (f : Fin m × Bool → ℝ) :
    avg (prior m) f = ((∑ i, f (i,true)) + ∑ i, f (i,false)) / (2*m : ℝ) := by
  rw [prior,avg_joint]
  simp [avg,pmfReal_uniformFintypePMF,Finset.sum_add_distrib,← Finset.mul_sum]
  field_simp

lemma decoder (hn : 160 ≤ n) {ε δ t : ℝ} (hp : P.IsShuffleDP ε δ)
    (mode : (δ = 0 ∧ t = Real.exp (-ε)) ∨
      (Common P ∧ ε ≤ 1 ∧ δ ≤ 1/(n : ℝ)^2 ∧ t = threshold n))
    (i : Fin n) (b : Ball d) (c : Fin m → Ball d) {s : ℝ}
    (hs0 : 0 < s) (hm : 4*s ≤ m*t)
    (hsep : ∀ a : Vec d, ∀ j k, sqL2Dist d a (c j).val < s →
        sqL2Dist d a (c k).val < s → j = k)
    (hfar : ∀ a : Vec d, ∀ j, sqL2Dist d a (c j).val < s → 1/4 ≤ sqL2Dist d a b.val)
    (g : W → Symbol M → Vec d) :
    s/32 ≤ avg P.publicCoin (fun w => avg (prior m) fun z =>
      avg (P.paddedRandomizer i w (alt b c z)) fun y =>
        sqL2Dist d (g w y) (alt b c z).val) := by
  let T := fun j w => {y | sqL2Dist d (g w y) (c j).val < s}
  let K := fun w x => P.paddedRandomizer i w x
  let R := fun x => avg P.publicCoin fun w => avg (K w x) fun y => sqL2Dist d (g w y) x.val
  let Q := fun j => avg P.publicCoin fun w => 1 - miss (K w b) (T j w)
  have ht : 0 < t := by
    rcases mode with ⟨_,rfl⟩|⟨_,_,_,rfl⟩
    · exact Real.exp_pos _
    · exact div_pos (by linarith [log_ge_one hn]) (by positivity)
  have h (j) : s/16 ≤ R (c j) + (s/t)*Q j := by
    have H : 1/16 ≤ avg P.publicCoin (fun w => miss (K w (c j)) (T j w)) + (1/t)*Q j := by
      rcases mode with ⟨rfl,rfl⟩|⟨hc,he,hs,rfl⟩
      · exact pure_test P hp i (c j) b (T j)
      · exact test P hn hc hp he hs i (c j) b (T j)
    have hmiss : s * avg P.publicCoin (fun w => miss (K w (c j)) (T j w)) ≤ R (c j) := by
      rw [← avg_scale]
      apply avg_mono
      intro w
      rw [miss,← avg_scale]
      apply avg_mono
      intro y
      split
      · rw [mul_zero]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      next hy => rw [mul_one]; exact not_lt.mp hy
    have H' := mul_le_mul_of_nonneg_left H hs0.le
    change s * _ ≤ s * (_ + 1/t * Q j) at H'
    rw [show s/t = s * (1/t) by ring]
    unfold K at hmiss H'
    linarith
  have hsum : ∑ j, Q j ≤ 4 * R b := by
    unfold Q R
    rw [← avg_sum,← avg_scale]
    apply avg_mono
    intro w
    have heq (j) : 1 - miss (K w b) (T j w) =
        avg (K w b) (fun y => if y ∈ T j w then (1 : ℝ) else 0) := by
      rw [miss]
      conv_lhs => lhs; rw [← avg_const (K w b) 1]
      rw [← avg_sub]
      apply congrArg (avg _)
      funext y
      split <;> norm_num
    simp_rw [heq]
    rw [← avg_sum,← avg_scale]
    apply avg_mono
    intro y
    have hnn : 0 ≤ sqL2Dist d (g w y) b.val := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases h : ∃ j, y ∈ T j w
    · obtain ⟨j,hj⟩ := h
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left hj]
        linarith [hfar _ _ hj]
      · exact fun a _ ha => ite_eq_right (fun hy => ha (hsep _ _ _ hy hj))
      · simp
    · push Not at h
      simp [h,hnn]
  have hb : 0 ≤ R b := by
    unfold R avg
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (pmfReal_nonneg _ _) (Finset.sum_nonneg
      fun _ _ => mul_nonneg (pmfReal_nonneg _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hm' : (s/t)*4 ≤ m := by rw [div_mul_eq_mul_div,div_le_iff₀ ht]; linarith
  have hQ : (s/t) * ∑ j, Q j ≤ m*R b :=
    (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm' hb)
  have H := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at H
  rw [avg_comm,prior_avg]
  change s/32 ≤ ((∑ j, R (c j)) + ∑ _j : Fin m, R b)/(2*m : ℝ)
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    le_div_iff₀ (by positivity)]
  linarith

lemma geometry (hd : 1 ≤ d) {a : ℝ} (ha : 1 ≤ a) :
    ∃ (m : ℕ) (b : Ball d) (c : Fin m → Ball d), 0 < m ∧ a^d ≤ m ∧
      (∀ u : Vec d, ∀ j k, sqL2Dist d u (c j).val < (1/(8*a))^2 →
        sqL2Dist d u (c k).val < (1/(8*a))^2 → j = k) ∧
      ∀ u : Vec d, ∀ j, sqL2Dist d u (c j).val < (1/(8*a))^2 → 1/4 ≤ sqL2Dist d u b.val := by
  have ha' : 0 < a := by linarith
  obtain ⟨m,c,h0,hm,hb,hs⟩ := exists_euclidean_packing hd (by norm_num : (0 : ℝ) < 1/4)
    (by positivity : 0 < 1/(8*a))
  rw [show (1/4 : ℝ) / (2 * (1/(8*a))) = a by field_simp; ring] at hm
  let v : E d := EuclideanSpace.single ⟨0,hd⟩ (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have ball (y : E d) (hy : ‖y‖ ≤ 1) : ∑ j, (y j)^2 ≤ 1 := by
    simpa [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) hy 2
  have near (u : Vec d) (j) (h : sqL2Dist d u (c j).ofLp < (1/(8*a))^2) :
      ‖WithLp.toLp 2 u - c j‖ < 1/(8*a) := by
    have H : ‖WithLp.toLp 2 u - c j‖^2 < (1/(8*a))^2 := by rw [as_sq]; exact h
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) H
  refine ⟨m,⟨v.ofLp,ball _ hv.le⟩,fun i => ⟨(c i).ofLp,ball _ (by linarith [hb i])⟩,h0,hm,?_,?_⟩
  · intro u i j hi hj
    by_contra he
    let x : E d := WithLp.toLp 2 u
    linarith [near u i hi,near u j hj,hs he,norm_sub_le_norm_sub_add_norm_sub (c i) x (c j),
      norm_sub_rev x (c i)]
  · intro u i hi
    let x : E d := WithLp.toLp 2 u
    have h1 : 1/(8*a) ≤ 1/8 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h2 : 1/2 ≤ ‖x - v‖ := by
      linarith [near u i hi,hb i,norm_sub_norm_le v x,norm_sub_norm_le x (c i),norm_sub_rev v x]
    have h3 : 1/4 ≤ ‖x - v‖^2 := by nlinarith
    rw [as_sq] at h3
    exact h3

/-- Absence testing on disjoint balls around packing points. A common
background input pays for every small-ball hit at once. -/
theorem low_dimensional (hn : 160 ≤ n) (hd : 1 ≤ d) {ε δ t : ℝ} (hp : P.IsShuffleDP ε δ)
    (mode : (δ = 0 ∧ t = Real.exp (-ε)) ∨
      (Common P ∧ ε ≤ 1 ∧ δ ≤ 1/(n : ℝ)^2 ∧ t = threshold n))
    {a : ℝ} (ha : 1 ≤ a) (ha' : 1 ≤ t * a^(d+2))
    (A : W → BoundedMultiset M (n*1) → Measure (Vec d))
    [∀ w h, IsProbabilityMeasure (A w h)] :
    ∃ D, ENNReal.ofReal ((n : ℝ)/(2048*a^2)) ≤ singleRisk P A D := by
  obtain ⟨m,b,c,hm,hcard,hsep,hfar⟩ := geometry hd ha
  let : NeZero m := ⟨hm.ne'⟩
  have ha0 : 0 < a := by linarith
  have ht : 0 < t := by
    rcases mode with ⟨_,rfl⟩|⟨_,_,_,rfl⟩
    · exact Real.exp_pos _
    · exact div_pos (by linarith [log_ge_one hn]) (by positivity)
  have hsize : 4*(1/(8*a))^2 ≤ m*t := by
    rw [pow_add] at ha'
    field_simp
    linarith [mul_le_mul_of_nonneg_right hcard (mul_nonneg ht.le (sq_nonneg a))]
  let π := prior m
  let C := alt b c
  let f := fun j => (C j).val
  let K := fun (w : W) (i : Fin n) (x : Fin m × Bool) => P.paddedRandomizer i w (C x)
  let g := fun wh : W × BoundedMultiset M (n*1) => Packing.scaled n (A wh.1 wh.2)
  let B := fun w y => g (unshuffleView (w,y))
  let cost := fun (i : Fin n) (w : W) => avg π fun x => avg (K w i x) fun y =>
    sqL2Dist d (bayes π (K w) f i y) (f x)
  have hi (i : Fin n) : (1/(8*a))^2/32 ≤ avg P.publicCoin (cost i) :=
    decoder P hn hp mode i b c (by positivity) hsize hsep hfar (fun w => bayes π (K w) f i)
  let risk := fun z : Fin n → Fin m × Bool => avg (P.shuffleViewPMF (C ∘ z)) fun wh =>
    sqL2Dist d (g wh) (target (C ∘ z))
  let priorDB := pmfPi fun _ : Fin n => π
  have htot : (n : ℝ)/(2048*a^2) ≤ avg priorDB risk := by
    calc
      _ = ∑ _ : Fin n, (1/(8*a))^2/32 := by simp; ring
      _ ≤ ∑ i, avg P.publicCoin (cost i) := Finset.sum_le_sum fun i _ => hi i
      _ = avg P.publicCoin (fun w => ∑ i, cost i w) := (avg_sum _ cost).symm
      _ ≤ _ := avg_mono P.publicCoin (fun w => product_risk π (K w) f (B w))
      _ = _ := by
        rw [avg_comm]
        apply congrArg (avg priorDB)
        funext z
        unfold risk
        rw [histogram,avg_map,ShuffleProtocol.paddedJointPMF,avg_joint]
        rfl
  obtain ⟨z,hz⟩ := exists_avg_ge priorDB risk htot
  exact ⟨C ∘ z,(ENNReal.ofReal_le_ofReal hz).trans (risk_bridge (by omega) P A _)⟩

/-- For fixed small budgets and polynomial slack, this is the low-dimensional
branch, with no restriction on the dimension in the lower bound. -/
theorem rate (hn : 160 ≤ n) (hd : 1 ≤ d) (hc : Common P)
    {ε δ : ℝ} (hp : P.IsShuffleDP ε δ) (he : ε ≤ 1) (hs : δ ≤ 1/(n : ℝ)^2)
    (A : W → BoundedMultiset M (n*1) → Measure (Vec d))
    [∀ w h, IsProbabilityMeasure (A w h)] :
    ∃ D, ENNReal.ofReal ((n : ℝ) / (2048 * (4*n / Real.log n)^((2 : ℝ)/(d+2 : ℕ)))) ≤
      singleRisk P A D := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log n := by linarith [log_ge_one hn]
  let R := 4 * (n : ℝ) / Real.log n
  let a := R ^ ((1 : ℝ) / ((d+2 : ℕ) : ℝ))
  have hr : 1 ≤ R := by unfold R; rw [le_div_iff₀ hl]; linarith [Real.log_le_self hn0.le]
  have hr' : 0 < R := by linarith
  have ha : 1 ≤ a := Real.one_le_rpow hr (by positivity)
  have hy : a^(d+2) = R := by
    unfold a
    rw [← Real.rpow_mul_natCast hr'.le,one_div,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hx : a^2 = R ^ ((2 : ℝ)/((d+2 : ℕ) : ℝ)) := by
    unfold a
    rw [← Real.rpow_mul_natCast hr'.le]
    congr 1
    push_cast
    ring
  have hh : 1 ≤ threshold n * a^(d+2) := by
    rw [hy]
    unfold threshold R
    field_simp
    exact le_rfl
  have H := low_dimensional P hn hd hp (Or.inr ⟨hc,he,hs,rfl⟩) ha hh A
  rw [hx] at H
  exact H

end Converse

open Classical Filter Asymptotics in
/-- Matching common-kernel scalar bounds. Writing R = 4n/log n,
the squared error on both sides is a constant times n/R^(2/3). -/
theorem scalar_two_sided {ε p : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hp : 2 ≤ p) :
    ∀ᶠ n : ℕ in atTop,
      let δ := (n : ℝ)^(-p)
      let R := 4 * (n : ℝ) / Real.log n
      (∃ (m : ℕ) (hm : 2 ≤ m),
        Converse.Common (Scalar.protocol n hm) ∧ (Scalar.protocol n hm).IsShuffleDP ε δ ∧
        ∀ D, singleRisk (Scalar.protocol n hm) (Scalar.analyze n) D ≤
          ENNReal.ofReal (128 * (576 * (p+1)/ε^2)^((2 : ℝ)/3) * n / R^((2 : ℝ)/3))) ∧
      (∀ {W M : Type} [Fintype W] [Fintype M] [DecidableEq M]
        (P : ShuffleProtocol (Ball 1) W M n 1)
        (A : W → BoundedMultiset M (n*1) → Measure (Vec 1)) [∀ w h, IsProbabilityMeasure (A w h)],
        Converse.Common P → P.IsShuffleDP ε δ →
        ∃ D, ENNReal.ofReal (n / (2048 * R^((2 : ℝ)/3))) ≤ singleRisk P A D) := by
  have hp0 : 0 < p := by linarith
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).def
    (by positivity : 0 < ε^2 / (1152*(p+1)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht, eventually_ge_atTop 160] with n H hn
  intro δ R
  have hl := log_ge_one hn
  have hl' : 0 < Real.log n := by linarith
  have hn' : 160 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hs : 0 < δ := by unfold δ; positivity
  have hlog : Real.log (2/δ) = Real.log 2 + p * Real.log n := by
    rw [Real.log_div (by norm_num) hs.ne']
    unfold δ
    rw [Real.log_rpow hn0]
    ring
  have hlog' : Real.log (2/δ) ≤ (p+1)*Real.log n := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog0 : 1 ≤ Real.log (2/δ) := by
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hL : 0 < Real.log (2/δ) := by linarith
  have hN : (n : ℝ) ≤ 2 * ((n-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith
  constructor
  · have hsize : 576 * Real.log (2/δ) ≤ ((n-1 : ℕ) : ℝ) * ε^2 := by
      simp only [Real.norm_eq_abs,abs_of_pos hl',Real.rpow_one,abs_of_pos hn0] at H
      field_simp at H
      linarith [mul_le_mul_of_nonneg_right hN (sq_nonneg ε)]
    obtain ⟨m,hm,hp',hA⟩ := Scalar.calibrated (by omega) he he' hs hlog0 hsize
    refine ⟨m,hm,fun _ _ _ _ => rfl,hp',fun D => (hA D).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    let C := 576*(p+1)/ε^2
    let T := ((n-1 : ℕ) : ℝ)*ε^2 / (72 * Real.log (2/δ))
    have ht0 : 0 < T := by
      have : 0 < ((n-1 : ℕ) : ℝ) := by linarith
      unfold T; positivity
    have hc : 0 < C := by unfold C; positivity
    have hr : 0 < R := by unfold R; positivity
    have H' : R ≤ C * T := by
      unfold R C T
      field_simp
      linarith [mul_le_mul hN hlog' hL.le (by positivity)]
    have H'' := Real.rpow_le_rpow hr.le H' (by norm_num : (0 : ℝ) ≤ 2/3)
    rw [Real.mul_rpow hc.le ht0.le] at H''
    change 128 * (n : ℝ) / T^((2 : ℝ)/3) ≤ _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left H'' (by positivity)) (by unfold C; exact le_of_eq (by ring))
  · intro W M _ _ _ P A _ hc hp'
    have hδ : δ ≤ 1/(n : ℝ)^2 := by
      unfold δ
      rw [Real.rpow_neg hn0.le,one_div]
      apply inv_anti₀ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n : ℝ)) hp
    simpa [R] using Converse.rate P hn (le_refl 1) hc hp' he' hδ A

namespace Information
open Classical Rectangle
variable {X R Z : Type*} [DecidableEq X] [MeasurableSpace R] [MeasurableSpace Z]
  [Fintype Z] [MeasurableSingletonClass Z] {n k : ℕ}

lemma ratio_log {a t : ℝ} (ht : 1 ≤ t) (ha : a ≤ t) (hb : 1 ≤ t*a) :
    a - 1 - (t-1)^2 ≤ Real.log a := by
  have ht0 : 0 < t := by linarith
  have ha0 : 0 < a := pos_of_mul_pos_right (by linarith : 0 < t*a) ht0.le
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr ha0)
  rw [Real.log_inv] at H
  have h : a⁻¹ ≤ 2 - a + (t-1)^2 := by
    rw [inv_le_iff_one_le_mul₀ ha0]
    have H₁ := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    have H₂ := mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg ha0.le (sq_nonneg (t-1)))
    apply le_of_mul_le_mul_left _ ht0
    linarith
  linarith

variable (B : BlackboardProtocol n k X R Z)

omit [Fintype Z] in
lemma local_ratio {ε : ℝ} (hdp : B.IsPureLDP ε)
    (D E : Fin n → X) (i : Fin n) (z : Transcript n k Z) :
    let a := (B.transcriptMeasure D).real {z}
    let b := (B.transcriptMeasure (Function.update D i (E i))).real {z}
    a ≤ Real.exp ε * b ∧ b ≤ Real.exp ε * a := by
  have ha : HammingAdj D (Function.update D i (E i)) := by
    unfold HammingAdj HammingDist hammingDist
    have H (j) (hj : D j ≠ Function.update D i (E i) j) : j = i := by
      by_contra h
      simp [h] at hj
    exact Finset.card_le_one.mpr fun j hj a ha =>
      (H j (Finset.mem_filter.mp hj).2).trans (H a (Finset.mem_filter.mp ha).2).symm
  have test (u v : Fin n → X) (h : HammingAdj u v) :
      (B.transcriptMeasure u).real {z} ≤ Real.exp ε * (B.transcriptMeasure v).real {z} := by
    have H := ENNReal.toReal_mono (by finiteness) (hdp u v h {z} (measurableSet_singleton _))
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at H
    exact H
  exact ⟨test _ _ ha,test _ _ (hammingAdj_symm ha)⟩

omit [Fintype Z] [DecidableEq X] in
lemma factors (D E : Fin n → X) (z : Transcript n k Z) (hz : (B.transcriptMeasure D).real {z} ≠ 0) :
    ∏ i, ((B.transcriptMeasure (Function.update D i (E i))).real {z} /
      (B.transcriptMeasure D).real {z}) =
    (B.transcriptMeasure E).real {z} / (B.transcriptMeasure D).real {z} := by
  simp_rw [rectangle] at hz ⊢
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at hz
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => w B z j (D j)) (Finset.mem_univ i),
    Function.update_self]
  rw [show (∏ j ∈ Finset.univ.erase i, w B z j (Function.update D i (E i) j)) =
      ∏ j ∈ Finset.univ.erase i, w B z j (D j) from Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  exact mul_div_mul_right _ _ (right_ne_zero_of_mul hz)

/-- A direct likelihood test on the full transcript. It holds for arbitrary
record spaces, without taking a density of the input law. -/
theorem event {ε : ℝ} (he : 0 ≤ ε) (hdp : B.IsPureLDP ε)
    (D E : Fin n → X) (S : Set (Transcript n k Z)) {N : ℝ} (hN : 1 ≤ N) :
    Real.log N * (B.transcriptMeasure D).real S ≤
      N * (B.transcriptMeasure E).real S + n * (Real.exp ε - 1)^2 := by
  let a := fun z => (B.transcriptMeasure D).real {z}
  let b := fun z => (B.transcriptMeasure E).real {z}
  let c := fun i z => (B.transcriptMeasure (Function.update D i (E i))).real {z}
  let f := fun z i => c i z - a z - a z * (Real.exp ε - 1)^2
  have H (z) :
      Real.log N * (if z ∈ S then a z else 0) + ∑ i, f z i ≤
        b z - a z + N * (if z ∈ S then b z else 0) := by
    have ha : 0 ≤ a z := measureReal_nonneg
    have hb : 0 ≤ b z := measureReal_nonneg
    have hdp' (i) : a z ≤ Real.exp ε * c i z ∧ c i z ≤ Real.exp ε * a z :=
      local_ratio B hdp D E i z
    by_cases hz : a z = 0
    · have h0 (i) : c i z = 0 := le_antisymm ((hdp' i).2.trans (by rw [hz,mul_zero]))
        measureReal_nonneg
      simp only [f,h0,hz,zero_mul,sub_zero,Finset.sum_const_zero,ite_self,mul_zero,add_zero]
      split <;> nlinarith
    have ha' := lt_of_le_of_ne ha (Ne.symm hz)
    let r := fun i => c i z / a z
    have hr (i) : 1 ≤ Real.exp ε * r i := by
      unfold r
      rw [← mul_div_assoc,le_div_iff₀ ha',one_mul]
      exact (hdp' i).1
    have hr' (i) : 0 < r i :=
      pos_of_mul_pos_right (zero_lt_one.trans_le (hr i)) (Real.exp_pos _).le
    have hl (i) : f z i ≤ a z * Real.log (r i) := by
      have hh := ratio_log (Real.one_le_exp he) ((div_le_iff₀ ha').mpr (hdp' i).2) (hr i)
      change r i - 1 - _ ≤ Real.log (r i) at hh
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh ha)
      unfold f r
      field_simp
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
    rw [← Finset.mul_sum,← Real.log_prod (fun i _ => (hr' i).ne')] at hsum
    let u := if z ∈ S then N else 1
    have hu : 0 < u := by unfold u; split <;> linarith
    have hprod : 0 < ∏ i, r i := Finset.prod_pos fun i _ => hr' i
    have h1 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (mul_pos hu hprod)) ha
    rw [Real.log_mul hu.ne' hprod.ne'] at h1
    have h2 : a z * ∏ i, r i = b z := by
      rw [show ∏ i, r i = b z / a z from factors B D E z hz,mul_div_cancel₀ _ hz]
    have h3 := congrArg (fun w => u*w) h2
    unfold u at h1 h3
    split_ifs at * <;> (try simp only [Real.log_one] at *) <;> linarith
  have hat (μ : Measure (Transcript n k Z)) [IsProbabilityMeasure μ] :
      (∑ z, if z ∈ S then μ.real {z} else 0) = μ.real S := by
    simpa only [compl_compl] using atoms μ Sᶜ
  have hsum (i) : ∑ z, f z i = -((Real.exp ε - 1)^2) := by
    unfold f c a
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,mass_one,mass_one]
    ring
  have h := Finset.sum_le_sum (s := Finset.univ) fun z _ => H z
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm (f := f)] at h
  simp_rw [hsum] at h
  unfold a b at h
  rw [hat,hat,mass_one,mass_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith

theorem packing {J U : Type*} [Fintype J] [Nonempty J] [MeasurableSpace U]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (P : U → BlackboardProtocol n k X R Z) {ε : ℝ} (he : 0 ≤ ε)
    (hdp : ∀ u, (P u).IsPureLDP ε) (D : U → J → Fin n → X) (E : Fin n → X)
    (S : U → J → Set (Transcript n k Z))
    (hsep : ∀ u, Pairwise (fun i j => Disjoint (S u i) (S u j)))
    (ha : ∀ j, (2/3 : ℝ) ≤ ∫ u, ((P u).transcriptMeasure (D u j)).real (S u j) ∂μ) :
    (2/3 : ℝ) * Real.log (Fintype.card J) ≤ 1 + n * (Real.exp ε - 1)^2 := by
  let N := (Fintype.card J : ℝ)
  have hN : 1 ≤ N := by unfold N; exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  let f := fun u j => ((P u).transcriptMeasure (D u j)).real (S u j)
  have hi (j) : Integrable (fun u => f u j) μ :=
    Integrable.of_integral_ne_zero (ne_of_gt ((by norm_num : (0 : ℝ) < 2/3).trans_le (ha j)))
  obtain ⟨u,hu⟩ := exists_seed_avg_ge_of_integral_ge μ f (2/3) hi ha
  have H := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    event (P u) he (hdp u) (D u j) E (S u j) hN
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at H
  have hsum : ∑ j, ((P u).transcriptMeasure E).real (S u j) ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun _ _ _ _ h => hsep u h)
      (fun j _ => (Set.to_countable (S u j)).measurableSet)]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  change _ ≤ N⁻¹ * _ at hu
  rw [le_inv_mul_iff₀ (by linarith : 0 < N)] at hu
  apply le_of_mul_le_mul_left _ (by linarith : 0 < N)
  unfold f at hu
  change N * (2/3 * Real.log N) ≤ _
  linarith only [H,mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ N),
    mul_le_mul_of_nonneg_left hu (Real.log_nonneg hN)]

end Information

namespace Regression
open Classical Rectangle

variable {L k : ℕ}

lemma coeff_gap {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/4) {a b : ℕ} (hab : a < b)
    (hb : b ≤ L) : 2*ρ^L < ρ^a - ρ^b := by
  have H := pow_le_pow_of_le_one hρ.le (by linarith : ρ ≤ 1) hab
  rw [pow_succ] at H
  have H' := pow_le_pow_of_le_one hρ.le (by linarith : ρ ≤ 1) hb
  nlinarith [mul_le_mul_of_nonneg_left hr (pow_pos hρ a).le,pow_pos hρ b]

def sqSet (ρ : ℝ) (j : Fin (L+1) ↪ Fin d) : Set (Vec d) :=
  {z | risk (weight ρ j) (ρ^L) z - risk (weight ρ j) (ρ^L) (weight ρ j) < (ρ^L)^2/4}

theorem order_separation {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/4)
    {j j' : Fin (L+1) ↪ Fin d} {z : Vec d} (h : z ∈ sqSet ρ j) (h' : z ∈ sqSet ρ j') :
    j = j' := by
  have hc (v : Fin (L+1) ↪ Fin d) (hv : z ∈ sqSet ρ v) (i : Fin d) :
      |z i - weight ρ v i| ≤ ρ^L := by
    have H := Finset.single_le_sum (f := fun a => (z a - weight ρ v a)^2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ i)
    change _ ≤ sqL2Dist d z (weight ρ v) at H
    simp only [sqSet,Set.mem_ofPred_eq,excess] at hv
    exact le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg (ρ^L)]) (by positivity)
  have he (a : Fin L) : j a.castSucc = j' a.castSucc := by
    have H := abs_le.mp (hc j h (j a.castSucc))
    have H' := abs_le.mp (hc j' h' (j a.castSucc))
    unfold weight at H H'
    rw [j.injective.extend_apply] at H
    simp only [Fin.val_castSucc] at H
    by_cases hm : j a.castSucc ∈ Set.range j'
    · obtain ⟨b,hb⟩ := hm
      rw [← hb,j'.injective.extend_apply] at H'
      rw [hb] at H'
      rcases lt_trichotomy a.val b.val with ha|ha|ha
      · linarith [coeff_gap hρ hr ha (by omega : b.val ≤ L)]
      · rw [← hb, show a.castSucc = b from Fin.ext ha]
      · linarith [coeff_gap hρ hr ha (by omega : a.val ≤ L)]
    · rw [Function.extend_apply' _ _ _ hm,Pi.zero_apply] at H'
      linarith [coeff_gap hρ hr a.isLt le_rfl,pow_pos hρ L]
  have hl : j (Fin.last L) = j' (Fin.last L) := by
    by_contra hne
    exact last_separation he hne ρ (ρ^L) z ⟨h,h'⟩
  exact Function.Embedding.ext (Fin.lastCases hl he)

def scoSet (ρ : ℝ) (j : Fin (L+1) ↪ Fin d) : Set (Packing.E d) :=
  {w | ‖w‖ ≤ 1 ∧ population (sparse ρ j) (ρ^L) w -
    population (sparse ρ j) (ρ^L) ((1/2 : ℝ) • sparse ρ j) < (ρ^L)^2 / (4000 * Real.sqrt d)}

theorem sco_order_separation (hd : 1 ≤ d) (hl : 1 ≤ L)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/4)
    {j j' : Fin (L+1) ↪ Fin d} {z : Packing.E d}
    (h : z ∈ scoSet ρ j) (h' : z ∈ scoSet ρ j') : j = j' := by
  have ha : |ρ| ≤ 1/4 := by rwa [abs_of_pos hρ]
  have hb : |ρ^L| ≤ 1/4 := by
    rw [abs_of_pos (pow_pos hρ _)]
    exact (pow_le_of_le_one hρ.le (by linarith) (by omega)).trans hr
  exact order_separation hρ hr (z := fun i => 2 * z i)
    (transfer hd j ha hb _ h.1 h.2) (transfer hd j' ha hb _ h'.1 h'.2)

/-- Averaging integrates over the public seed and the n independent
Gaussian designs and noises. The transcript law integrates private tapes. -/
def success {U R Z : Type*} [MeasurableSpace U] [MeasurableSpace R] [MeasurableSpace Z]
    (μ : Measure U) (P : U → BlackboardProtocol n k (Vec d × ℝ) R Z)
    (ρ : ℝ) (j : Fin (L+1) ↪ Fin d) (S : U → Set (Transcript n k Z)) :=
  ∫ u, ((P u.1).transcriptMeasure (fun i => draw ρ j (u.2 i))).real (S u.1)
    ∂μ.prod (Measure.pi fun _ : Fin n => noise (d+1) 1)

/-- A round-independent information lower bound for either Gaussian
objective. This uses all ordered supports. It does not imply the
round-dependent polynomial lower bounds in the paper. -/
theorem information_lower {U R Z : Type*} [MeasurableSpace U] [MeasurableSpace R]
    [MeasurableSpace Z] [Fintype Z] [MeasurableSingletonClass Z]
    (μ : Measure U) [IsProbabilityMeasure μ]
    (P : U → BlackboardProtocol n k (Vec d × ℝ) R Z)
    {ε ρ : ℝ} (he : 0 ≤ ε) (hdp : ∀ u, (P u).IsPureLDP ε)
    (hρ : 0 < ρ) (hr : ρ ≤ 1/4) (hl : 1 ≤ L) (hd : L+1 ≤ d)
    (ha : (∃ A : U → Transcript n k Z → Vec d, ∀ j : Fin (L+1) ↪ Fin d,
      (2/3 : ℝ) ≤ success μ P ρ j (fun u => A u ⁻¹' sqSet ρ j)) ∨
      (∃ A : U → Transcript n k Z → Packing.E d, ∀ j : Fin (L+1) ↪ Fin d,
      (2/3 : ℝ) ≤ success μ P ρ j (fun u => A u ⁻¹' scoSet ρ j))) :
    (2/3 : ℝ) * Real.log (Fintype.card (Fin (L+1) ↪ Fin d)) ≤ 1 + n * (Real.exp ε - 1)^2 := by
  have hne : Nonempty (Fin (L+1) ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hd)
  let ν := μ.prod (Measure.pi fun _ : Fin n => noise (d+1) 1)
  have := show IsProbabilityMeasure ν by unfold ν; infer_instance
  let D := fun (u : U × (Fin n → Vec (d+1))) (j : Fin (L+1) ↪ Fin d) (i : Fin n) => draw ρ j (u.2 i)
  rcases ha with ⟨A,hA⟩|⟨A,hA⟩
  · exact Information.packing ν (fun u => P u.1) he (fun u => hdp u.1) D (fun _ => (0,0))
      (fun u j => A u.1 ⁻¹' sqSet ρ j) (fun _ _ _ hij =>
        Set.disjoint_left.mpr fun _ h h' => hij (order_separation hρ hr h h')) hA
  · exact Information.packing ν (fun u => P u.1) he (fun u => hdp u.1) D (fun _ => (0,0))
      (fun u j => A u.1 ⁻¹' scoSet ρ j) (fun _ _ _ hij =>
        Set.disjoint_left.mpr fun _ h h' => hij (sco_order_separation (by omega) hl hρ hr h h')) hA

end Regression

namespace Regression

def scale (d : ℕ) := (d : ℝ)^(-(1 : ℝ)/6)

lemma scale_range (hd : 4096 ≤ d) : 0 < scale d ∧ scale d ≤ 1/4 := by
  have hd' : 4096 ≤ (d : ℝ) := by exact_mod_cast hd
  refine ⟨by unfold scale; positivity,?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ (0 : ℕ)) (by norm_num : (0 : ℝ) ≤ 1/4)
  unfold scale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),show -(1 : ℝ)/6 * ((6 : ℕ) : ℝ) = -1 by norm_num,
    Real.rpow_neg_one,inv_le_iff_one_le_mul₀ (by positivity)]
  norm_num
  linarith

lemma scale_exponent {q : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    (d : ℝ) / (scale d ^ (q-1))^2 = (d : ℝ)^(((q : ℝ)+2)/3) := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold scale
  rw [← Real.rpow_mul_natCast hd0.le,← Real.rpow_mul_natCast hd0.le]
  rw [show ((q : ℝ)+2)/3 = 1 - (-(1 : ℝ)/6*((q-1 : ℕ) : ℝ))*((2 : ℕ) : ℝ) by
        rw [Nat.cast_sub hq]; push_cast; ring,Real.rpow_sub hd0,Real.rpow_one]

lemma sample_size {L k : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) (hd : 1 ≤ d)
    {ε : ℝ} (he : 0 < ε) :
    (k : ℝ) * d * groupSize (privacyBias he) (scale d) L k d ≤
      k * d + 12800 * k * Real.log (6 * (k : ℝ) * d) *
      (d : ℝ)^(((ceilDiv L k : ℝ)+2)/3) / (min ε 1)^2 := by
  have hq : 1 ≤ ceilDiv L k := by unfold ceilDiv; exact Nat.div_pos (by omega) hk
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hl := Real.log_nonneg (show 1 ≤ 6 * (k : ℝ) * d by nlinarith)
  rw [← scale_exponent hq hd]
  unfold groupSize
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 12800 * Real.log (6 * (k : ℝ) * d) /
      ((privacyBias he).val * scale d ^ (ceilDiv L k - 1))^2)).le (by positivity)) ?_
  simp only [privacyBias,mul_pow,div_eq_mul_inv,mul_inv]
  ring_nf
  exact le_rfl

/-- Specializing the private one-bit construction to ρ = d^(-1/6)
gives the dimension exponent (⌈L/k⌉ + 2)/3 for both objectives. -/
theorem calibrated_upper {L k : ℕ} (hL : 2 ≤ L) (hk : 1 ≤ k) (hd : 4096 ≤ d)
    {ε : ℝ} (he : 0 < ε) (g₀ : Fin L ↪ Fin d) :
    letI : MeasurableSpace (Fin L ↪ Fin d) := ⊤
    let ρ := scale d
    let m := groupSize (privacyBias he) ρ L k d
    let σ := ρ^(L-1)
    let v := fun a : Fin L ↪ Fin d => (1/2 : ℝ) • sparse ρ a
    (k : ℝ) * d * m ≤ k * d + 12800 * k * Real.log (6 * (k : ℝ) * d) *
      (d : ℝ)^(((ceilDiv L k : ℝ)+2)/3) / (min ε 1)^2 ∧
    (∀ (t : ℕ) (g : Fin L ↪ Fin d) (i : Fin d),
      ProbPureDP (fun s => (cosineBit (privacyBias he) (phase ρ t g i s)).toMeasure)
        (fun _ _ => True) ε) ∧
    ∀ j, (2/3 : ℝ) ≤ (run (privacyBias he) ρ (ceilDiv L k) m g₀ j k).toMeasure.real
      {a | ‖v a‖ ≤ 1 ∧
        risk (weight ρ j) σ (weight ρ a) - risk (weight ρ j) σ (weight ρ j) = 0 ∧
        population (sparse ρ j) σ (v a) - population (sparse ρ j) σ (v j) = 0} := by
  obtain ⟨hρ,hr⟩ := scale_range hd
  refine ⟨sample_size (by omega : 1 ≤ L) hk (by omega : 1 ≤ d) he,
    (private_recovery he hρ hr hk (by omega) le_rfl g₀).1,?_⟩
  exact joint_upper he hρ hr hk (by omega) le_rfl g₀

end Regression

section SpecAuditWitnesses
open Classical Regression Rectangle

theorem gaussian_information_witness {U R Z : Type*} [MeasurableSpace U] [MeasurableSpace R]
    [MeasurableSpace Z] [Fintype Z] [MeasurableSingletonClass Z] {k : ℕ}
    (μ : Measure U) [IsProbabilityMeasure μ]
    (P : U → BlackboardProtocol n k (Vec 4096 × ℝ) R Z)
    (hdp : ∀ u, (P u).IsPureLDP (Real.log (101/100)))
    (ha : (∃ A : U → Transcript n k Z → Vec 4096, ∀ j : Fin 2 ↪ Fin 4096,
      (2/3 : ℝ) ≤ success μ P (1/4) j (fun u => A u ⁻¹' sqSet (1/4) j)) ∨
      (∃ A : U → Transcript n k Z → Packing.E 4096, ∀ j : Fin 2 ↪ Fin 4096,
      (2/3 : ℝ) ≤ success μ P (1/4) j (fun u => A u ⁻¹' scoSet (1/4) j))) :
    96000 ≤ n := by
  have H := information_lower μ P
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 101/100)) hdp
    (by norm_num : (0 : ℝ) < 1/4) le_rfl (le_refl 1) (by decide) ha
  have hc : (2 : ℝ)^23 ≤ (Fintype.card (Fin (1+1) ↪ Fin 4096) : ℝ) := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
    norm_num [Nat.descFactorial_succ]
  have hl := Real.log_le_log (by positivity) hc
  rw [Real.log_pow] at hl
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 101/100)] at H
  push_cast at hl
  exact_mod_cast (show (96000 : ℝ) ≤ n by linarith [Real.log_two_gt_d9])

end SpecAuditWitnesses

namespace Lattice
open Classical Packing

def points (d : ℕ) (m : ℝ) :=
  {z : Fin d → ℤ | ∑ i, (z i : ℝ)^2 ≤ 4 * (d : ℝ) * m^2}

instance (d : ℕ) (m : ℝ) : Fintype (points d m) := by
  apply Set.Finite.fintype
  obtain ⟨B,hB⟩ := exists_nat_gt (4*(d : ℝ)*m^2 + 1)
  refine (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-(B : ℤ)) B)
    (fun _ => Set.finite_Icc _ _)).subset ?_
  intro z hz i _
  have hx := (Finset.single_le_sum (f := fun i => (z i : ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hz
  change (z i : ℝ)^2 ≤ 4 * (d : ℝ) * m^2 at hx
  exact ⟨by exact_mod_cast (show -(B : ℝ) ≤ z i by nlinarith [sq_nonneg ((z i : ℝ)+1/2)]),
    by exact_mod_cast (show (z i : ℝ) ≤ B by nlinarith [sq_nonneg ((z i : ℝ)-1/2)])⟩

instance (d : ℕ) (m : ℝ) : Nonempty (points d m) :=
  ⟨⟨0,by simp [points]; positivity⟩⟩

variable {m : ℝ}

lemma l1 (hm : 2 ≤ m) (z : points d m) : ∑ i, |(z.val i : ℝ)| ≤ 2*d*m := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |(z.val i : ℝ)|) (fun _ => (1 : ℝ))
  simp only [mul_one,sq_abs,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at H
  have hm0 : 0 < m := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  have hz : ∑ i, (z.val i : ℝ)^2 ≤ 4 * (d : ℝ) * m^2 := z.property
  exact H.trans ((mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _)).trans_eq (by ring))

/-- A product geometric measure counts the grid points in the ball
without a dimension-dependent loss from a bounding box. -/
theorem cardinality (d : ℕ) (hm : 2 ≤ m) :
    (Fintype.card (points d m) : ℝ) ≤ (36*m)^d := by
  have hm0 : 0 < m := by linarith
  let r := 1/m
  have hr : 0 < r := by unfold r; positivity
  let μ := Measure.pi fun _ : Fin d => (discLapPMF r hr).toMeasure
  have := show IsProbabilityMeasure μ by unfold μ; infer_instance
  let C := (1 - Real.exp (-r))/(1 + Real.exp (-r))
  have hc : 1/(4*m) ≤ C := by
    have H := Real.add_one_le_exp r
    have he : Real.exp (-r) ≤ m/(m+1) := by
      rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
      unfold r at *
      field_simp at H ⊢
      linarith
    have h' : (m+1)*Real.exp (-r) ≤ m := by linarith [(le_div_iff₀ (by positivity)).mp he]
    have h'' : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    unfold C
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hz (z : points d m) : (1/(36*m))^d ≤ μ.real {z.val} := by
    unfold μ
    rw [measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),discLapPMF_apply,
      ENNReal.toReal_ofReal (discLapWeight_nonneg hr _)]
    unfold discLapWeight
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← Real.exp_sum,← Finset.mul_sum]
    change _ ≤ C^d * Real.exp _
    have hex : Real.exp (-(2 : ℝ)) ≥ 1/9 := by
      rw [Real.exp_neg,ge_iff_le,← one_div,show (2 : ℝ) = 1+1 by norm_num,Real.exp_add]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1])
    rw [show 1/(36*m) = (1/(4*m))*(1/9) by ring,mul_pow]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) hc _) ?_ (by positivity)
      (pow_nonneg (by linarith [show 0 < 1/(4*m) by positivity]) _)
    refine (pow_le_pow_left₀ (by norm_num) hex d).trans ?_
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    unfold r
    field_simp
    linarith [l1 hm z]
  have hs : ∑ z : points d m, μ.real {z.val} ≤ 1 := by
    rw [← measureReal_biUnion_finset (f := fun z : points d m => ({z.val} : Set (Fin d → ℤ)))
      (by intro a _ b _ hab; exact Set.disjoint_singleton.mpr (fun h => hab (Subtype.ext h)))
      (fun z _ => measurableSet_singleton _)]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have H := (Finset.sum_le_sum (s := Finset.univ) fun z _ => hz z).trans hs
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div,inv_pow,← div_eq_mul_inv,
    div_le_iff₀ (by positivity),one_mul] at H
  exact H

def scale (d : ℕ) (m : ℝ) := Real.sqrt d * m

lemma scale_sq (d : ℕ) (m : ℝ) : (scale d m)^2 = d*m^2 := by
  rw [scale,mul_pow,Real.sq_sqrt (by positivity)]

def coin (x : ℝ) := pmfOfReal (bernBit (Int.fract x))
  (bernBit_nonneg (Int.fract_nonneg _) (Int.fract_lt_one _).le) (bernBit_sum_one _)

def quant (x : ℝ) (b : Bool) : ℤ := ⌊x⌋ + if b then 1 else 0

lemma quant_mean (x : ℝ) : avg (coin x) (fun b => (quant x b : ℝ)) = x := by
  rw [avg,Fintype.sum_bool]
  simp [coin,quant,bernBit,pmfReal_pmfOfReal]
  unfold Int.fract
  ring

lemma quant_error (x : ℝ) (b : Bool) : ((quant x b : ℝ) - x)^2 ≤ 1 := by
  rw [show (1 : ℝ) = 1^2 by norm_num]
  apply sq_le_sq' <;> cases b <;> simp [quant] <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]

def round (hm : 2 ≤ m) (x : Ball d) (y : Fin d → Bool) : points d m :=
  ⟨fun i => quant (scale d m * x.val i) (y i),by
    let h := scale d m
    change ∑ i, (quant (h * x.val i) (y i) : ℝ)^2 ≤ _
    have H (i : Fin d) : (quant (h * x.val i) (y i) : ℝ)^2 ≤ 2*h^2 * (x.val i)^2 + 2 := by
      nlinarith [quant_error (h * x.val i) (y i),
        sq_nonneg ((quant (h*x.val i) (y i) : ℝ)-2*h*x.val i)]
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => H i).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    have hx := mul_le_mul_of_nonneg_left x.property (by positivity : 0 ≤ 2*h^2)
    unfold h at *
    rw [scale_sq] at hx ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ m^2 by nlinarith) (Nat.cast_nonneg (α := ℝ) d)]⟩

def val (z : points d m) (i : Fin d) := (z.val i : ℝ) / scale d m

def rounded (hm : 2 ≤ m) (x : Ball d) :=
  (pmfPi (fun i => coin (scale d m * x.val i))).map (round hm x)

lemma mean (hm : 2 ≤ m) (x : Ball d) (i : Fin d) :
    avg (rounded hm x) (fun z => val z i) = x.val i := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; exact Nat.not_lt_zero _ (i.isLt.trans_eq h))
  have hm0 : 0 < m := by linarith
  have hh : 0 < scale d m := by unfold scale; positivity
  rw [rounded,avg_map]
  simp only [val,round,div_eq_inv_mul]
  rw [avg_scale,avg_pi _ i (fun b => (quant (scale d m * x.val i) b : ℝ)),quant_mean]
  field_simp

lemma approx (hd : 1 ≤ d) (hm : 2 ≤ m) (x : Ball d) :
    avg (rounded hm x) (fun z => sqL2Dist d (val z) x.val) ≤ 1/m^2 := by
  have hm0 : 0 < m := by linarith
  have hh : 0 < scale d m := by unfold scale; positivity
  rw [rounded,avg_map]
  refine le_trans (avg_mono _ (g := fun _ => 1/m^2) ?_) (avg_const _ _).le
  intro y
  have H (i) : (val (round hm x y) i - x.val i)^2 ≤ 1/(scale d m)^2 := by
    unfold val round
    rw [div_sub' hh.ne', div_pow]
    exact div_le_div_of_nonneg_right (quant_error _ _) (by positivity)
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => H i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,scale_sq]
  field_simp
  exact le_rfl

def uniform (d : ℕ) (m : ℝ) := uniformFintypePMF (points d m)
def mix (m : ℝ) := 1/m^2

lemma mix_range (hm : 2 ≤ m) : 0 < mix m ∧ mix m ≤ 1/2 := by
  have hm0 : 0 < m := by linarith
  unfold mix
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

def channel (hm : 2 ≤ m) (x : Ball d) : PMF (points d m) :=
  pmfOfReal (fun y => (1-mix m)*pmfReal (rounded hm x) y + mix m*pmfReal (uniform d m) y)
    (fun y => add_nonneg (mul_nonneg (by linarith [(mix_range hm).2]) (pmfReal_nonneg _ _))
      (mul_nonneg (mix_range hm).1.le (pmfReal_nonneg _ _))) (by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,pmfReal_sum_one,pmfReal_sum_one]
        ring)

lemma average (hm : 2 ≤ m) (x : Ball d) (f : points d m → ℝ) :
    avg (channel hm x) f = (1-mix m)*avg (rounded hm x) f + mix m*avg (uniform d m) f := by
  simp only [avg,channel,pmfReal_pmfOfReal,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]

def read (i : Fin d) (z : points d m) :=
  (val z i - mix m * avg (uniform d m) (fun u => val u i)) / (1 - mix m)

lemma centered (hm : 2 ≤ m) (x : Ball d) (i : Fin d) :
    avg (channel hm x) (fun y => read i y - x.val i) = 0 := by
  have H : 0 < 1 - mix m := by linarith [(mix_range hm).2]
  rw [avg_sub,avg_const]
  unfold read
  simp_rw [div_eq_inv_mul]
  rw [avg_scale,avg_sub,avg_const,average,mean]
  field_simp
  ring

lemma variance (hm : 2 ≤ m) (x : Ball d) (i : Fin d) :
    avg (channel hm x) (fun z => (read i z - x.val i)^2) ≤
    4 * avg (channel hm x) (fun z => (val z i - x.val i)^2) := by
  let a := mix m * (avg (uniform d m) (fun u => val u i) - x.val i)
  have he (z : points d m) : (val z i - x.val i)^2 =
      (1 - mix m)^2 * (read i z - x.val i)^2 +
      ((2*a*(1-mix m)) * (read i z - x.val i) + a^2) := by
    have hx : 0 < 1 - mix m := by linarith [(mix_range hm).2]
    unfold read a
    field_simp
    ring
  simp_rw [he]
  rw [SignTuple.avg_add,avg_scale,SignTuple.avg_add,avg_scale,centered,avg_const]
  have hnn : 0 ≤ avg (channel hm x) (fun z => (read i z - x.val i)^2) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (pmfReal_nonneg _ _) (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right
    (show 1/4 ≤ (1 - mix m)^2 by nlinarith [(mix_range hm).2]) hnn,sq_nonneg a]

lemma total_variance (hd : 1 ≤ d) (hm : 2 ≤ m) (x : Ball d) :
    ∑ i, avg (channel hm x) (fun z => (read i z - x.val i)^2) ≤ 44 * mix m := by
  have hm0 : 0 < m := by linarith
  have hb (z : points d m) : sqL2Dist d (val z) x.val ≤ 10 := by
    have hz : ∑ i, (val z i)^2 ≤ 4 := by
      simp only [val,div_pow,← Finset.sum_div,scale_sq]
      rw [div_le_iff₀ (by positivity),← mul_assoc]
      exact z.property
    refine le_trans (b := ∑ i, (2*(val z i)^2 + 2*(x.val i)^2))
      (Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (val z i + x.val i)])) ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    linarith [x.property]
  have hu := (avg_mono (uniform d m) hb).trans (avg_const _ _).le
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => variance hm x i).trans ?_
  rw [← Finset.mul_sum,← avg_sum,average]
  have hq := mix_range hm
  have H : avg (rounded hm x) (fun z => sqL2Dist d (val z) x.val) ≤ mix m := approx hd hm x
  change 4 * ((1-mix m) * avg _ (fun z => sqL2Dist d (val z) x.val) +
    mix m * avg _ (fun z => sqL2Dist d (val z) x.val)) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left H (show 0 ≤ 1 - mix m by linarith),
    mul_le_mul_of_nonneg_left hu hq.1.le]

lemma error (hd : 1 ≤ d) (hm : 2 ≤ m) (D : Fin n → Ball d) :
    avg (pmfPi fun i => channel hm (D i))
      (fun y => sqL2Dist d (fun j => ∑ i, read j (y i)) (target D)) ≤ 44*n*mix m := by
  let p := fun i => channel hm (D i)
  have h (j : Fin d) :
      avg (pmfPi p) (fun y => ((∑ i, read j (y i)) - target D j)^2) =
      ∑ i, avg (p i) (fun x => (read j x - (D i).val j)^2) := by
    let r := fun i (z : points d m) => read j z - (D i).val j
    have he (y : Fin n → points d m) : (∑ i, read j (y i)) - target D j = ∑ i, r i (y i) := by
      simp [r,target,Finset.sum_sub_distrib]
    simp_rw [he]
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [avg_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [avg_sum,Finset.sum_eq_single i]
    · exact avg_pi p i (fun x => r i x * r i x)
    · intro a _ ha
      simp only [avg,pmfPi_real_apply]
      exact cross_zero (fun k => pmfReal (p k)) a i ha (r a) (r i) (centered hm _ _)
    · simp
  unfold sqL2Dist
  rw [avg_sum]
  refine (Finset.sum_congr rfl (fun j _ => h j)).le.trans ?_
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun i _ => total_variance hd hm (D i)) ?_
  simp
  exact le_of_eq (by ring)

def pack (y : points d m) : BoundedMultiset (points d m) 1 := ⟨{y},by simp⟩

def protocol (n d : ℕ) (hm : 2 ≤ m) : ShuffleProtocol (Ball d) Unit (points d m) n 1 :=
  ⟨PMF.pure (),fun _ _ x => (channel hm x).map pack⟩

def observe (y : Fin n → points d m) := ((),shuffleHist (fun i => pack (y i)))

lemma view_eq (D : Fin n → Ball d) (hm : 2 ≤ m) :
    (protocol n d hm).shuffleViewPMF D =
      (pmfPi (fun i => channel hm (D i))).map observe := by
  unfold ShuffleProtocol.shuffleViewPMF ShuffleProtocol.rawJointPMF protocol jointPMF
  simp only [PMF.pure_bind,PMF.map_comp]
  rw [SignTuple.mapped]
  simp only [PMF.map_comp]
  rfl

lemma observe_swap (i j : Fin n) (y : Fin n → points d m) :
    observe (y ∘ Equiv.swap i j) = observe y := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  exact Equiv.sum_comp (Equiv.swap i j) (fun a => (pack (y a)).val)

def floorMass (d : ℕ) (m : ℝ) : ℝ := mix m / Fintype.card (points d m)

theorem private_view (hn : 1 ≤ n) (hm : 2 ≤ m) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hs : 16 ≤ ((n-1 : ℕ) : ℝ)*floorMass d m*ε)
    (hδ : 2 * Real.exp (-(((n-1 : ℕ) : ℝ)*floorMass d m*ε^2/36)) ≤ δ) :
    (protocol n d hm).IsShuffleDP ε δ := by
  let _ : MeasurableSpace (Unit × BoundedMultiset (points d m) (n*1)) := ⊤
  have hd0 : 0 ≤ δ := le_trans (by positivity) hδ
  refine ⟨fun _ => inferInstance, hε.le,hd0,?_⟩
  intro D E ha S _
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ∀ j, j ≠ i → D j = E j := by
    by_cases h : D = E
    · exact ⟨⟨0, hn⟩, fun _ _ => by rw [h]⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine ⟨i, fun j hj => ?_⟩
    by_contra he
    unfold HammingAdj HammingDist hammingDist at ha
    exact hj (Finset.card_le_one.mp ha j (by simp [he]) i (by simp [hi]))
  let F := fun y : Fin n → points d m => if observe y ∈ S then (1 : ℝ) else 0
  have H (X : Fin n → Ball d) : ((protocol n d hm).shuffleViewPMF X).toMeasure.real S =
      avg (pmfPi fun j => channel hm (X j)) F := by
    rw [view_eq,measureReal_def,PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
      (Set.to_countable _).measurableSet,pmf_toMeasure_apply_finset]
    simp [F,avg]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_ofReal hd0]
  change ((protocol n d hm).shuffleViewPMF D).toMeasure.real S ≤
    Real.exp ε * ((protocol n d hm).shuffleViewPMF E).toMeasure.real S + δ
  rw [H,H]
  have hq : 0 < floorMass d m := div_pos (mix_range hm).1 (by positivity)
  refine Scalar.blanket _ _ i (fun j hj => by rw [hi j hj]) F (fun j y => by simp [F,observe_swap])
    (fun y => by unfold F; split <;> norm_num) hε hε' hq ?_ hs hδ
  intro j y
  rw [channel,pmfReal_pmfOfReal]
  refine le_add_of_nonneg_of_le (mul_nonneg (by linarith [(mix_range hm).2]) (pmfReal_nonneg _ _)) ?_
  simp [uniform,pmfReal_uniformFintypePMF,floorMass,div_eq_mul_inv]
def total (j : Fin d) : Multiset (points d m) →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (read j))

def analyze (n : ℕ) (_ : Unit) (h : BoundedMultiset (points d m) (n*1)) : Measure (Vec d) :=
  Measure.dirac fun j => (1 / (n : ℝ)) * total j h.val

instance (w : Unit) (h : BoundedMultiset (points d m) (n * 1)) :
    IsProbabilityMeasure (analyze n w h) := by unfold analyze; infer_instance

theorem single_error (hd : 1 ≤ d) (D : Fin n → Ball d) (hn : 0 < n) (hm : 2 ≤ m) :
    singleRisk (protocol n d hm) (analyze n) D ≤ ENNReal.ofReal (44 * n * mix m) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let f := fun wh : Unit × BoundedMultiset (points d m) (n*1) =>
    sqL2Dist d (fun j => total j wh.2.val) (target D)
  let P := (protocol n d hm).shuffleViewPMF D
  have he : singleRisk (protocol n d hm) (analyze n) D = ENNReal.ofReal (avg P f) := by
    unfold singleRisk avg
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (f := fun x => pmfReal P x * f x) (fun _ _ =>
      mul_nonneg (pmfReal_nonneg _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    apply Finset.sum_congr rfl
    intro wh _
    rw [analyze,lintegral_dirac,ENNReal.ofReal_mul (pmfReal_nonneg _ _),
      pmfReal,ENNReal.ofReal_toReal (P.apply_ne_top _),mul_left_comm,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    unfold f sqL2Dist
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  rw [he,show P = _ from view_eq D hm,avg_map]
  apply ENNReal.ofReal_le_ofReal
  have H (y : Fin n → points d m) (j : Fin d) : total j (observe y).2.val = ∑ i, read j (y i) := by
    change total j (∑ i, ({y i} : Multiset (points d m))) = _
    rw [map_sum]
    simp [total]
  simpa only [f,H] using error hd hm D


/-- Parameter calibration when the privacy budget permits a fine grid. -/
theorem calibrated (hn : 2 ≤ n) (hd : 1 ≤ d) {ε δ : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hs : 0 < δ) (hl : 1 ≤ Real.log (2/δ))
    (hm : 2 ≤ m)
    (hsize : 36 * Real.log (2/δ) * (36*m)^(d+2) ≤ ((n-1 : ℕ) : ℝ) * ε^2) :
    (protocol n d hm).IsShuffleDP ε δ ∧
      ∀ D, singleRisk (protocol n d hm) (analyze n) D ≤ ENNReal.ofReal (44 * n / m^2) := by
  have hm0 : 0 < m := by linarith
  have hl0 : 0 < Real.log (2/δ) := by linarith
  have hq : 0 < floorMass d m := div_pos (mix_range hm).1 (by positivity)
  have H : 36 * Real.log (2/δ) ≤ ((n-1 : ℕ) : ℝ)*floorMass d m*ε^2 := by
    unfold floorMass mix
    field_simp
    rw [pow_add,mul_pow 36 m 2] at hsize
    have H := mul_le_mul_of_nonneg_left (cardinality d hm)
      (by positivity : 0 ≤ 36 * Real.log (2/δ) * m^2)
    linarith [show 0 ≤ (36*m)^d * Real.log (2/δ) * m^2 by positivity]
  refine ⟨private_view (by omega) hm he he' ?_ ?_,fun D =>
    (single_error hd D (by omega) hm).trans_eq (by rw [mix]; congr 1; ring)⟩
  · nlinarith [mul_le_mul_of_nonneg_left (show ε^2 ≤ ε by nlinarith)
      (by positivity : 0 ≤ ((n-1 : ℕ) : ℝ)*floorMass d m)]
  · rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm δ,
      ← div_le_iff₀ hs,← Real.log_le_iff_le_exp (by positivity)]
    linarith

end Lattice

open Classical Filter Asymptotics in
/-- Fixed small positive budget, polynomial slack, all dimensions up to log n.
For a coarse grid scale the sign-tuple construction suffices. -/
theorem common_low_two_sided {ε p : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hp : 2 ≤ p) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log n →
      let δ := (n : ℝ)^(-p)
      let R := 4 * (n : ℝ) / Real.log n
      let C := 288*(p+1)/ε^2
      let rate := (n : ℝ) / R^((2 : ℝ)/((d+2 : ℕ) : ℝ))
      (∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
          (P : ShuffleProtocol (Ball d) Unit M n 1)
          (A : Unit → BoundedMultiset M (n*1) → Measure (Vec d)),
        (∀ w h, IsProbabilityMeasure (A w h)) ∧ Converse.Common P ∧ P.IsShuffleDP ε δ ∧
        ∀ D, singleRisk P A D ≤ ENNReal.ofReal (10^9 * C * rate)) ∧
      (∀ {W M : Type} [Fintype W] [Fintype M] [DecidableEq M]
        (P : ShuffleProtocol (Ball d) W M n 1)
        (A : W → BoundedMultiset M (n*1) → Measure (Vec d)) [∀ w h, IsProbabilityMeasure (A w h)],
        Converse.Common P → P.IsShuffleDP ε δ →
        ∃ D, ENNReal.ofReal (rate/2048) ≤ singleRisk P A D) := by
  have hp0 : 0 < p := by linarith
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def
    (by positivity : 0 < ε^2 / (72*(p+1)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht, eventually_ge_atTop 160,
    SignTuple.eventual_size he hp] with n H hn hsign
  intro d hd hu δ R C rate
  have hl := log_ge_one hn
  have hl' : 0 < Real.log n := by linarith
  have hn' : 160 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hs : 0 < δ := by unfold δ; positivity
  have hlog : Real.log (2/δ) = Real.log 2 + p * Real.log n := by
    rw [Real.log_div (by norm_num) hs.ne']
    unfold δ
    rw [Real.log_rpow hn0]
    ring
  have hlog' : Real.log (2/δ) ≤ (p+1)*Real.log n := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog0 : 1 ≤ Real.log (2/δ) := by
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hL : 0 < Real.log (2/δ) := by linarith
  have hN : (n : ℝ) ≤ 2 * ((n-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith
  constructor
  · let T := ((n-1 : ℕ) : ℝ) * ε^2 / (36 * Real.log (2/δ))
    let a := T ^ (((d+2 : ℕ) : ℝ)⁻¹)
    have hT : Real.sqrt n ≤ T := by
      simp only [Real.norm_eq_abs,abs_of_pos hl',← Real.sqrt_eq_rpow,
        abs_of_nonneg (Real.sqrt_nonneg _)] at H
      field_simp at H
      unfold T
      rw [le_div_iff₀ (by positivity)]
      have H' := mul_le_mul_of_nonneg_right H (Real.sqrt_nonneg n)
      linarith [mul_le_mul_of_nonneg_right hlog' (Real.sqrt_nonneg n),
        mul_le_mul_of_nonneg_right hN (sq_nonneg ε),
        congrArg (fun w => ε^2 * w) (Real.sq_sqrt hn0.le)]
    have ht0 : 0 < T := (Real.sqrt_pos.mpr hn0).trans_le hT
    have hc : 1 ≤ C := by unfold C; rw [le_div_iff₀ (by positivity)]; nlinarith
    have hr : 0 < R := by unfold R; positivity
    have ha : 0 < a := by unfold a; positivity
    have ha' : a^(d+2) = T := Real.rpow_inv_natCast_pow ht0.le (by omega)
    have hR : R ≤ C*T := by
      unfold R C T
      field_simp
      linarith [mul_le_mul hN hlog' hL.le (by positivity)]
    let e := (2 : ℝ) / ((d+2 : ℕ) : ℝ)
    have he0 : 0 < e := by unfold e; positivity
    have he1 : e ≤ 1 := by unfold e; rw [div_le_one (by positivity)]; push_cast; linarith
    have ha2 : T^e = a^2 := by
      unfold a e
      rw [← Real.rpow_mul_natCast ht0.le]
      congr 1
      push_cast
      ring
    have H' : (n : ℝ)/a^2 ≤ C * rate := by
      have hh := Real.rpow_le_rpow hr.le hR he0.le
      rw [Real.mul_rpow (by linarith : 0 ≤ C) ht0.le,ha2] at hh
      have hh' : R^e ≤ C * a^2 := hh.trans (mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le hc he1).trans_eq (Real.rpow_one C)) (sq_nonneg _))
      change _ ≤ C * (n/R^e)
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hh' hn0.le]
    by_cases h : 72 ≤ a
    · let m := a/36
      have hm : 2 ≤ m := by unfold m; linarith
      have hh : 36 * Real.log (2/δ) * (36*m)^(d+2) ≤ ((n-1 : ℕ) : ℝ) * ε^2 := by
        rw [show 36*m = a by unfold m; ring,ha']
        exact (mul_div_cancel₀ _ (by positivity : 36 * Real.log (2/δ) ≠ 0)).le
      obtain ⟨hP,hA⟩ := Lattice.calibrated (by omega) hd he he' hs hlog0 hm hh
      refine ⟨Lattice.points d m,inferInstance,inferInstance,Lattice.protocol n d hm,
        Lattice.analyze n,fun _ _ => inferInstance,fun _ _ _ _ => rfl,hP,fun D =>
          (hA D).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      rw [show 44 * (n : ℝ) / m^2 = 57024 * (n/a^2) by unfold m; ring]
      linarith [show 0 ≤ (n : ℝ)/a^2 by positivity]
    · have hsmall : Real.log n ≤ 15360*d := by
        have h1 := (Real.log_le_log (Real.sqrt_pos.mpr hn0) hT)
        rw [Real.log_sqrt hn0.le,← ha',Real.log_pow] at h1
        have h2 := mul_le_mul_of_nonneg_left ((Real.log_le_self ha.le).trans (not_le.mp h).le)
          (Nat.cast_nonneg (α := ℝ) (d+2))
        push_cast at h1 h2
        linarith [show 1 ≤ (d : ℝ) by exact_mod_cast hd]
      let k := SignTuple.length n
      have hkd : k ≤ d := Nat.ceil_le.mpr (by linarith)
      have hd' : d ≤ n := by exact_mod_cast hu.trans (Real.log_le_self hn0.le)
      have hkl : Real.log n ≤ 15360*k := by
        have : Real.log n / 15360 ≤ k := Nat.le_ceil _
        linarith
      have hk : 0 < k := Nat.cast_pos.mp (show 0 < (k : ℝ) by linarith)
      refine ⟨SignTuple.Msg d k,inferInstance,inferInstance,SignTuple.protocol n d k,
        SignTuple.analyze n,fun _ _ => inferInstance,fun _ _ _ _ => rfl,
        SignTuple.calibration hn he he' hp hsign,fun D =>
          (SignTuple.single_error D (by omega) hk hkd (hkd.trans hd') hkl).trans
            (ENNReal.ofReal_le_ofReal ?_)⟩
      have h3 : (n : ℝ) ≤ 5184 * (n/a^2) := by
        rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left (show a^2 ≤ 5184 by nlinarith) hn0.le]
      refine le_trans (b := 138240 * (n : ℝ)) ?_ (by linarith)
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (hu.trans hkl) hn0.le]
  · intro W M _ _ _ P A _ hc hp'
    have hδ : δ ≤ 1/(n : ℝ)^2 := by
      unfold δ
      rw [Real.rpow_neg hn0.le,one_div]
      apply inv_anti₀ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n : ℝ)) hp
    obtain ⟨D,hD⟩ := Converse.rate P hn hd hc hp' he' hδ A
    refine ⟨D,?_⟩
    rw [show rate/2048 = n / (2048 * R^((2 : ℝ)/((d+2 : ℕ) : ℝ))) by unfold rate; ring]
    exact hD

namespace Lattice
open Classical Packing
variable {m : ℝ}

/-- Local privacy of the lattice channel when exp ε dominates the reciprocal
blanket mass. It implies pure privacy for its shuffled histogram. -/
theorem pure_view (hn : 1 ≤ n) (hm : 2 ≤ m) {ε : ℝ} (hε : 0 ≤ ε)
    (hsize : (36*m)^(d+2) ≤ Real.exp ε) :
    (protocol n d hm).IsShuffleDP ε 0 := by
  let _ : MeasurableSpace (Unit × BoundedMultiset (points d m) (n*1)) := ⊤
  refine ⟨fun _ => inferInstance,hε,le_rfl,?_⟩
  apply PureDP.approxDP
  intro D E ha S _
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ∀ j, j ≠ i → D j = E j := by
    by_cases h : D = E
    · exact ⟨⟨0, hn⟩, fun _ _ => by rw [h]⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine ⟨i, fun j hj => ?_⟩
    by_contra he
    unfold HammingAdj HammingDist hammingDist at ha
    exact hj (Finset.card_le_one.mp ha j (by simp [he]) i (by simp [hi]))
  let F := fun y : Fin n → points d m => if observe y ∈ S then (1 : ℝ) else 0
  have H (X : Fin n → Ball d) : ((protocol n d hm).shuffleViewPMF X).toMeasure.real S =
      avg (pmfPi fun j => channel hm (X j)) F := by
    rw [view_eq,measureReal_def,PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
      (Set.to_countable _).measurableSet,pmf_toMeasure_apply_finset]
    simp [F,avg]

  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  change ((protocol n d hm).shuffleViewPMF D).toMeasure.real S ≤
    Real.exp ε * ((protocol n d hm).shuffleViewPMF E).toMeasure.real S
  rw [H,H,avg,avg,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [← mul_assoc,pmfPi_real_apply,pmfPi_real_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => pmfReal (channel hm (E j)) (y j)) (Finset.mem_univ i)]
  rw [show (∏ j ∈ Finset.univ.erase i, pmfReal (channel hm (D j)) (y j)) =
      ∏ j ∈ Finset.univ.erase i, pmfReal (channel hm (E j)) (y j) from
        Finset.prod_congr rfl fun j hj => by rw [hi j (Finset.ne_of_mem_erase hj)],← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold F; split <;> norm_num)
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => pmfReal_nonneg _ _)
  have hm0 : 0 < m := by linarith
  have hc : (Fintype.card (points d m) : ℝ) * m^2 ≤ Real.exp ε := by
    refine le_trans (mul_le_mul_of_nonneg_right (cardinality d hm) (sq_nonneg _)) ?_
    rw [pow_add] at hsize
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0.le (by linarith) 2)
      (by positivity)).trans hsize
  have hf : 1 ≤ Real.exp ε * floorMass d m := by
    unfold floorMass mix
    field_simp
    linarith
  refine (pmfReal_le_one _ _).trans (hf.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
  rw [channel,pmfReal_pmfOfReal]
  refine le_add_of_nonneg_of_le (mul_nonneg (by linarith [(mix_range hm).2]) (pmfReal_nonneg _ _)) ?_
  simp [uniform,pmfReal_uniformFintypePMF,floorMass,div_eq_mul_inv]

end Lattice

open Classical in
/-- The exponentially small pure-privacy rate. The lower bound allows
heterogeneous randomizers, the upper bound uses a single common kernel. -/
theorem pure_large_two_sided (hn : 160 ≤ n) (hd : 1 ≤ d) {ε : ℝ} (he : 0 ≤ ε)
    (hsize : 72 ≤ Real.exp (ε / ((d+2 : ℕ) : ℝ))) :
    let a := Real.exp (ε / ((d+2 : ℕ) : ℝ))
    (∃ (m : ℝ) (hm : 2 ≤ m),
      Converse.Common (Lattice.protocol n d hm) ∧ (Lattice.protocol n d hm).IsShuffleDP ε 0 ∧
      ∀ D, singleRisk (Lattice.protocol n d hm) (Lattice.analyze n) D ≤
        ENNReal.ofReal (57024 * n / a^2)) ∧
    (∀ {W M : Type} [Fintype W] [Fintype M] [DecidableEq M]
      (P : ShuffleProtocol (Ball d) W M n 1)
      (A : W → BoundedMultiset M (n*1) → Measure (Vec d)) [∀ w h, IsProbabilityMeasure (A w h)],
      P.IsShuffleDP ε 0 → ∃ D, ENNReal.ofReal ((n : ℝ)/(2048*a^2)) ≤ singleRisk P A D) := by
  intro a
  change 72 ≤ a at hsize
  have ha : a^(d+2) = Real.exp ε := by
    unfold a
    rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ (by positivity)]
  constructor
  · have hm : 2 ≤ a/36 := by linarith
    refine ⟨a/36,hm,fun _ _ _ _ => rfl,Lattice.pure_view (by omega) hm he ?_,fun D =>
      (Lattice.single_error hd D (by omega) hm).trans_eq ?_⟩
    · rw [show (36 : ℝ)*(a/36) = a by ring,ha]
    · unfold Lattice.mix
      congr 1
      ring
  · intro W M _ _ _ P A _ hp
    exact Converse.low_dimensional P hn hd hp (Or.inl ⟨rfl,rfl⟩) (by linarith : 1 ≤ a)
      (by rw [ha,← Real.exp_add,neg_add_cancel,Real.exp_zero]) A

open Classical in
/-- Uniform in the dimension, including saturation. The histogram is either
the empty multiset or the shuffled reports of the finite-cap construction. -/
theorem multi_all_dimensions_upper (hn : 160 ≤ n) (hd : 1 ≤ d) {ε δ : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hs : 0 < δ) (hs' : δ ≤ 1/(n : ℝ)^2) :
    ∃ (Q : (Fin n → Ball d) → Measure (Hist d)) (A : Hist d → Vec d),
      ((Q = fun _ => Measure.dirac 0) ∨ ∃ (μ : Measure (Vec d)) (B : ℕ),
        IsProbabilityMeasure μ ∧ Q = fun D => μ.map (view B D)) ∧
      ProbApproxDP Q HammingAdj ε δ ∧ Measurable A ∧ ∀ D,
      (∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D) ≤
        ENNReal.ofReal (520 * min ((n : ℝ)^2) (d * min (d : ℝ) (Real.log (1/δ)) / ε^2)) := by
  rcases le_total ((n : ℝ)^2) (d * min (d : ℝ) (Real.log (1/δ)) / ε^2) with h|h
  · refine ⟨fun _ => Measure.dirac 0,fun _ => 0,Or.inl rfl,
      ⟨fun _ => inferInstance,he.le,hs.le,?_⟩,measurable_const,?_⟩
    · intro _ _ _ s _
      apply le_add_right
      apply le_mul_of_one_le_left'
      simpa using he.le
    · intro D
      rw [lintegral_dirac,min_eq_left h]
      simp only [sqL2Dist,Pi.zero_apply,zero_sub,neg_sq]
      exact ENNReal.ofReal_le_ofReal ((target_sq D).trans (by nlinarith [sq_nonneg (n : ℝ)]))
  · have H := ((div_le_iff₀ (by positivity)).mp h).trans
      (mul_le_of_le_one_right (sq_nonneg _) (show ε^2 ≤ 1 by nlinarith))
    have h1 : (1 : ℝ) ≤ min (d : ℝ) (Real.log (1/δ)) :=
      le_min (by exact_mod_cast hd) (by linarith [log_slack hn hs hs'])
    have hu : d ≤ n^2 := by
      exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d) h1).trans H
    have hu' (hl : (d : ℝ) ≤ Real.log (1/δ)) : d ≤ n := by
      rw [min_eq_left hl] at H
      exact_mod_cast (show (d : ℝ) ≤ n by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨μ,B,hμ,hQ,hA⟩ := multi_unsaturated hn hd he he' hu hu' hs hs'
    refine ⟨_,decode n B,Or.inr ⟨μ,B,hμ,rfl⟩,hQ,measurable_of_countable _,fun D =>
      (hA D).trans_eq ?_⟩
    rw [min_eq_right h]
    congr 1
    ring

open Classical in
/-- Clipped high-dimensional lower bound, without a dimension ceiling. -/
theorem single_high_lower {W M : Type*} [Fintype W] [Fintype M] [DecidableEq M]
    (hn : 160 ≤ n) (hd : Real.log n ≤ (d : ℝ))
    (P : ShuffleProtocol (Ball d) W M n 1)
    (A : W → BoundedMultiset M (n*1) → Measure (Vec d)) [∀ w h, IsProbabilityMeasure (A w h)]
    {ε δ : ℝ} (hp : P.IsShuffleDP ε δ) (he : ε ≤ 1) (hs : δ ≤ 1/(n : ℝ)^2) :
    ∃ D, ENNReal.ofReal (min ((n : ℝ)^2) (n*d/Real.log n) / 10000000) ≤ singleRisk P A D := by
  have hn' : 160 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl := log_ge_one hn
  have hl0 : 0 < Real.log n := by linarith
  have h1 : 1 ≤ d := by exact_mod_cast hl.trans hd
  by_cases h : 400 * (ε + 1 + Real.log n) ≤ d
  · have hδ := hs.trans (one_div_le_one_div_of_le (by positivity : 0 < 8 * (n : ℝ)) (by nlinarith))
    have hh := (thm_A1_sharpened_emp_mse_arbitrary_analyzer (by omega : 2 ≤ n) h1 le_rfl
      (restrictCube h1 P) A (restrict_private h1 hp) hδ).2 hn
    rw [Real.log_mul (Real.exp_pos _).ne' hn0.ne',Real.log_exp,Nat.cast_one,one_mul,
      ← add_assoc] at hh
    obtain ⟨D,hD⟩ := hh h
    refine ⟨corner h1 ∘ D,?_⟩
    change _ ≤ ENNReal.ofReal ((n : ℝ)^2) * empMSEENN (restrictCube h1 P) A D
    refine le_trans ?_ (mul_le_mul_right hD _)
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
    refine le_min ?_ ?_
    · linarith [min_le_left ((n : ℝ)^2) (n*d/Real.log n),sq_nonneg (n : ℝ)]
    · refine (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 10000000)).trans ?_
      have hx : 0 < ε + 1 + Real.log n := by linarith [hp.2.1]
      rw [div_div,show (n : ℝ)^2 * (d/(400*n*(ε+1+Real.log n))) =
        n*d/(400*(ε+1+Real.log n)) by field_simp]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · obtain ⟨D,hD⟩ := Packing.boundary hn hd P A hp he
      (hs.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith)))
    refine ⟨D,(ENNReal.ofReal_le_ofReal ?_).trans hD⟩
    refine (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 10000000)).trans ?_
    rw [div_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left
      (show 8192 * (d : ℝ) ≤ 10000000 * Real.log n by linarith) hn0.le]

open Classical Filter in
theorem single_high_two_sided {ε p : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hp : 2 ≤ p) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, Real.log n ≤ (d : ℝ) →
      let δ := (n : ℝ)^(-p)
      let rate := min ((n : ℝ)^2) (n*d/Real.log n)
      (∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M)
          (P : ShuffleProtocol (Ball d) Unit M n 1)
          (A : Unit → BoundedMultiset M (n*1) → Measure (Vec d)),
        (∀ w h, IsProbabilityMeasure (A w h)) ∧ Converse.Common P ∧ P.IsShuffleDP ε δ ∧
        ∀ D, singleRisk P A D ≤ ENNReal.ofReal (138240 * rate)) ∧
      (∀ {W M : Type} [Fintype W] [Fintype M] [DecidableEq M]
        (P : ShuffleProtocol (Ball d) W M n 1)
        (A : W → BoundedMultiset M (n*1) → Measure (Vec d)) [∀ w h, IsProbabilityMeasure (A w h)],
        P.IsShuffleDP ε δ → ∃ D, ENNReal.ofReal (rate/10000000) ≤ singleRisk P A D) := by
  filter_upwards [single_upper_all he he' hp,eventually_ge_atTop 160] with n H hn
  intro d hd δ rate
  have hn' : (160 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  constructor
  · rcases le_total ((n : ℝ)^2) (n*d/Real.log n) with h|h
    · obtain ⟨hP,hA⟩ := single_saturation_upper (by omega : 1 ≤ n) d he.le
        (by unfold δ; positivity : 0 ≤ δ)
      refine ⟨Unit,inferInstance,inferInstance,constShuffleProtocol (Ball d) n 1,
        fun _ _ => Measure.dirac 0,fun _ _ => inferInstance,
        fun _ _ _ _ => rfl,hP,fun D => (hA D).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      unfold rate
      rw [min_eq_left h]
      nlinarith [sq_nonneg (n : ℝ)]
    · obtain ⟨hP,hA⟩ := H d hd
      refine ⟨SignTuple.Msg d (SignTuple.length n),inferInstance,inferInstance,
        SignTuple.protocol n d (SignTuple.length n),SignTuple.analyze n,
        fun _ _ => inferInstance,fun _ _ _ _ => rfl,hP,fun D => (hA D).trans_eq ?_⟩
      unfold rate
      rw [min_eq_right h]
      congr 1
      ring
  · intro W M _ _ _ P A _ hP
    apply single_high_lower hn hd P A hP he'
    unfold δ
    rw [Real.rpow_neg hn0.le,one_div]
    apply inv_anti₀ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n : ℝ)) hp

open Classical in
/-- Central saturation when both dimension and log inverse slack dominate
the total privacy budget. Replacing a quarter of the records suffices. -/
theorem central_saturation {Y : Type*} [MeasurableSpace Y]
    (hn : 160 ≤ n) (hd : 1 ≤ d) {ε δ : ℝ} (hs : 0 < δ) (hs' : δ ≤ 1/(n : ℝ)^2)
    (hu : (n : ℝ)*ε ≤ d) (hl : (n : ℝ)*ε ≤ Real.log (1/δ))
    (Q : (Fin n → Ball d) → Measure Y) (hp : ProbApproxDP Q HammingAdj ε δ)
    (A : Y → Vec d) (ha : Measurable A) :
    ∃ D, ENNReal.ofReal ((n : ℝ)^2 / 524288) ≤
      ∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D := by
  let t := n / 4
  have ht : 0 < t := by unfold t; omega
  have htn : (1:ℕ)*t ≤ n := by unfold t; omega
  have ht' : 4 * (t : ℝ) ≤ n := by exact_mod_cast (show 4*t ≤ n by unfold t; omega)
  have ht'' : (n : ℝ) ≤ 8 * t := by exact_mod_cast (show n ≤ 8*t by unfold t; omega)
  have hte := mul_le_mul_of_nonneg_right ht' hp.2.1
  have hδ := group_slack hn hs hs' (t := t) (ε := ε)
    (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by linarith)
  obtain ⟨D,hD⟩ := central_blocks hp A ha (by simp : 1*d ≤ d) htn hd ht
    (by linarith [Nat.cast_nonneg (α := ℝ) d]) hδ
  refine ⟨D,(ENNReal.ofReal_le_ofReal ?_).trans hD⟩
  rw [Nat.cast_one,one_mul]
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) ht'' 2]

open Classical in
/-- Combined with the all-dimension finite-cap construction, this gives
both directions when d ≤ nε or log(1/δ) ≥ nε. -/
theorem multi_extended_lower {Y : Type*} [MeasurableSpace Y]
    (hn : 160 ≤ n) (hd : 1 ≤ d) {ε δ : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 0 < δ) (hs' : δ ≤ 1/(n : ℝ)^2)
    (h : (d : ℝ) ≤ n * ε ∨ (n : ℝ)*ε ≤ Real.log (1/δ))
    (Q : (Fin n → Ball d) → Measure Y) (hp : ProbApproxDP Q HammingAdj ε δ)
    (A : Y → Vec d) (ha : Measurable A) :
    ∃ D, ENNReal.ofReal (min ((n : ℝ)^2) (d * min (d : ℝ) (Real.log (1/δ)) / ε^2) / 524288) ≤
      ∫⁻ y, ENNReal.ofReal (sqL2Dist d (A y) (target D)) ∂Q D := by
  by_cases hu : (d : ℝ) ≤ n * ε
  · obtain ⟨D,hD⟩ := (multi_parameterized hn hd he he' hu hs hs').2 Q hp A ha
    refine ⟨D,(ENNReal.ofReal_le_ofReal ?_).trans hD⟩
    rw [mul_comm 524288,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  · obtain ⟨D,hD⟩ := central_saturation hn hd hs hs' (le_of_not_ge hu) (h.resolve_left hu) Q hp A ha
    exact ⟨D,(ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))).trans hD⟩

end
end DPTheory.Distributed

section
#print axioms DPTheory.Distributed.Blocks.direct_sum
#print axioms DPTheory.Distributed.central_blocks
#print axioms DPTheory.Distributed.multi_lower
#print axioms DPTheory.Distributed.zero_budget_lower
#print axioms DPTheory.Distributed.capped_lower
#print axioms DPTheory.Distributed.single_saturation_upper
#print axioms DPTheory.Distributed.single_zero_budget
#print axioms DPTheory.Distributed.blackboard_through_266
#print axioms DPTheory.Distributed.hellinger_split
#print axioms DPTheory.Distributed.Regression.risk_formula
#print axioms DPTheory.Distributed.Regression.excess
#print axioms DPTheory.Distributed.Regression.weight_bound
#print axioms DPTheory.Distributed.Regression.last_separation
#print axioms DPTheory.Distributed.Regression.weighted_geometry
#print axioms DPTheory.Distributed.Regression.weighted_growth
#print axioms DPTheory.Distributed.Regression.sparse_growth
#print axioms DPTheory.Distributed.Regression.weighted_separation
#print axioms DPTheory.Distributed.multi_witness
#print axioms DPTheory.Distributed.regression_witness
#print axioms DPTheory.Distributed.central_packing
#print axioms DPTheory.Distributed.three_round_witness
#print axioms DPTheory.Distributed.two_vs_three_blackboard
#print axioms DPTheory.Distributed.multi_two_sided
#print axioms DPTheory.Distributed.Regression.cosine_private
#print axioms DPTheory.Distributed.Regression.run_error
#print axioms DPTheory.Distributed.Regression.gaussian_upper
#print axioms DPTheory.Distributed.Regression.private_recovery
#print axioms DPTheory.Distributed.gaussian_recovery_witness
#print axioms DPTheory.Distributed.Regression.report_marginal
#print axioms DPTheory.Distributed.Regression.joint_upper
#print axioms DPTheory.Distributed.reject_blind_regression
#print axioms DPTheory.Distributed.Amplification.amplify
#print axioms DPTheory.Distributed.SignTuple.private_view
#print axioms DPTheory.Distributed.SignTuple.single_error
#print axioms DPTheory.Distributed.single_upper
#print axioms DPTheory.Distributed.shuffle_two_sided
#print axioms DPTheory.Distributed.two_sided_witness
#print axioms DPTheory.Distributed.Environment.data_eq
#print axioms DPTheory.Distributed.Environment.one_round_lower
#print axioms DPTheory.Distributed.reject_fixed_profile
#print axioms DPTheory.Distributed.Geometric.private_output
#print axioms DPTheory.Distributed.Geometric.low_dimensional
#print axioms DPTheory.Distributed.multi_parameterized
#print axioms DPTheory.Distributed.central_pure_two_sided
#print axioms DPTheory.Distributed.scalar_multi_witness
#print axioms DPTheory.Distributed.Rectangle.approx_avg
#print axioms DPTheory.Distributed.Rectangle.arbitrary_rounds
#print axioms DPTheory.Distributed.Rectangle.approx_arbitrary_rounds
#print axioms DPTheory.Distributed.long_blackboard_witness
#print axioms DPTheory.Distributed.Scalar.blanket
#print axioms DPTheory.Distributed.Scalar.private_view
#print axioms DPTheory.Distributed.Scalar.single_error
#print axioms DPTheory.Distributed.Scalar.calibrated
#print axioms DPTheory.Distributed.Converse.test
#print axioms DPTheory.Distributed.Converse.low_dimensional
#print axioms DPTheory.Distributed.Converse.rate
#print axioms DPTheory.Distributed.scalar_two_sided
#print axioms DPTheory.Distributed.Information.event
#print axioms DPTheory.Distributed.Information.packing
#print axioms DPTheory.Distributed.Regression.order_separation
#print axioms DPTheory.Distributed.Regression.sco_order_separation
#print axioms DPTheory.Distributed.Regression.information_lower
#print axioms DPTheory.Distributed.Regression.sample_size
#print axioms DPTheory.Distributed.Regression.calibrated_upper
#print axioms DPTheory.Distributed.gaussian_information_witness
#print axioms DPTheory.Distributed.Regression.transfer
#print axioms DPTheory.Distributed.Lattice.cardinality
#print axioms DPTheory.Distributed.Lattice.private_view
#print axioms DPTheory.Distributed.Lattice.single_error
#print axioms DPTheory.Distributed.Lattice.calibrated
#print axioms DPTheory.Distributed.common_low_two_sided
#print axioms DPTheory.Distributed.Converse.pure_test
#print axioms DPTheory.Distributed.Lattice.pure_view
#print axioms DPTheory.Distributed.pure_large_two_sided
#print axioms DPTheory.Distributed.sensitivity_sq
#print axioms DPTheory.Distributed.multi_upper_sq
#print axioms DPTheory.Distributed.multi_unsaturated
#print axioms DPTheory.Distributed.multi_all_dimensions_upper
#print axioms DPTheory.Distributed.single_upper_all
#print axioms DPTheory.Distributed.single_high_lower
#print axioms DPTheory.Distributed.single_high_two_sided
#print axioms DPTheory.Distributed.central_saturation
#print axioms DPTheory.Distributed.multi_extended_lower
#print axioms DPTheory.Distributed.staircase_hierarchy
#print axioms DPTheory.Distributed.gap_unbounded
#print axioms DPTheory.Distributed.transcript_private
#print axioms DPTheory.Distributed.execute_iid
#print axioms DPTheory.Distributed.sensitivity
#print axioms DPTheory.Distributed.multi_error
#print axioms DPTheory.Distributed.multi_upper
#print axioms DPTheory.Distributed.single_lower
#print axioms DPTheory.Distributed.Packing.boundary
#print axioms DPTheory.Distributed.single_full_range
#print axioms DPTheory.Distributed.shuffle_gap
#print axioms DPTheory.Distributed.local_private
#print axioms DPTheory.Distributed.path_error
#print axioms DPTheory.Distributed.staircase_upper
#print axioms DPTheory.Distributed.sequential_lower
#print axioms DPTheory.Distributed.blackboard_lower
#print axioms DPTheory.Distributed.reject_zero
#print axioms DPTheory.Distributed.reject_identity
#print axioms DPTheory.Distributed.reject_blind
#print axioms DPTheory.Distributed.reject_blind_sum
#print axioms DPTheory.Distributed.Packing.exists_euclidean_packing
#print axioms DPTheory.Distributed.shuffle_witness
#print axioms DPTheory.Distributed.boundary_witness
#print axioms DPTheory.Distributed.two_round_witness
#print axioms DPTheory.Distributed.one_round_sequential_witness
#print axioms DPTheory.Distributed.one_round_blackboard_witness
end

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut unsafeExempted : Nat := 0
  let mut partialExempted : Nat := 0
  let isGenCtorIdxImpl (c : Name) (ci : ConstantInfo) : Bool :=
    match c with
    | .str (.str indName "ctorIdx") "_impl" =>
      match env.find? indName, ci with
      | some (.inductInfo _), .defnInfo _ =>
        Lean.Compiler.getImplementedBy? env (.str indName "ctorIdx") == some c
      | _, _ => false
    | _ => false
  let isGenPartialRecHelper (c : Name) (ci : ConstantInfo) : CoreM Bool := do
    match c, ci with
    | .str parent "_unsafe_rec", .defnInfo d =>
      if d.safety != .partial then return false
      match env.find? parent with
      | some (.defnInfo pd) =>
        if pd.safety != .safe || pd.type != d.type || pd.levelParams != d.levelParams then
          return false
        Lean.Meta.isRecursiveDefinition parent
      | _ => return false
    | _, _ => return false
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe then
      if isGenCtorIdxImpl c ci then
        unsafeExempted := unsafeExempted + 1
      else
        throwError "Audit gate failed: unsafe declaration {c}"
    if ci.isPartial then
      if ← liftCoreM <| isGenPartialRecHelper c ci then
        partialExempted := partialExempted + 1
      else
        throwError "Audit gate failed: unexpected partial declaration {c}"
    match ci with
    | .axiomInfo _ =>
      if !allowed.contains c then
        throwError "Audit gate failed: custom axiom {c}"
    | .opaqueInfo _ =>
      throwError "Audit gate failed: opaque declaration {c}"
    | _ => pure ()
    if Lean.isExtern env c then
      throwError "Audit gate failed: extern declaration {c}"
    if let some impl := Lean.Compiler.getImplementedBy? env c then
      let ok := match c with
        | .str indName "ctorIdx" =>
          match env.find? indName with
          | some (.inductInfo _) => impl == .str c "_impl"
          | _ => false
        | _ => false
      if !ok then
        throwError "Audit gate failed: user implemented_by on {c} -> {impl}"
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Audit gate failed: {c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "Audit gate failed: no declarations checked"
  let unsafeNoun := if unsafeExempted == 1 then "helper" else "helpers"
  let partialNoun := if partialExempted == 1 then "helper" else "helpers"
  logInfo m!"DistributedDPSeparations automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
