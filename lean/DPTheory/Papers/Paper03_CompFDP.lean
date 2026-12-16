/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.SubGaussian
meta import Lean.Util.CollectAxioms

/-!
# Paper 3 (Companion P2): Exact `poly(κ)`-Round Computational `f`-DP Tensor Composition via Test-Local Bathtub Simulation

This module formalizes the mathematical engine and main theorems of Paper 3
(`sources/paper2_comp_fdp_book.tex`) on top of the audited `DPTheory` stack:

1. **Modulus of Continuity, Computational `f`-DP & Binary-Observer Tradeoff Equivalence**
   (Definitions 1–2, Proposition 2(1)–(2), Proposition 3(1)):
   * `IsContinuousTradeoff`, `tradeoffModulus`, exact attainment of the modulus of continuity at `0`
     (`tradeoffModulus_bound`), `IsPolyBounded`, `IsNegligible`, `HasPolyLogInvModulus`, and the
     explicit log-inverse modulus bound for `epsDeltaSymTradeoff` (`tradeoffModulus_epsDeltaSym`,
     `tradeoffModulus_epsDeltaSym_exp_neg`, `hasPolyLogInvModulus_epsDeltaSym`).
   * Exact Bernoulli tradeoff characterization (`bernMeasure`, `tradeoffFn_bernMeasure_le_vertex`,
     `tradeoffFn_bernMeasure_ge`), full **Binary-Observer Equivalence**
     (`binary_observer_tradeoff_iff`), exact `(ε, δ)`-IND-CDP recovery with zero `e^ε` slack
     amplification (`binary_observer_epsDelta_iff`, linked to `DPTheory.approxDP_iff_sym_fdp` via
     `approxDP_iff_binary_observer_epsDelta`), and explicit **Definition 1 (`CompFDP`)**.
   * Structural Bernoulli-mixture closure (`bernoulliMixKernel`, `tradeoffFn_bernoulliMixKernel_le`,
     `IsBernoulliMixtureClosed`, satisfiability witness `isBernoulliMixtureClosed_nat_markov`) and
     convexity + `α₀⁻¹`-Lipschitzness of `observerTradeoff`
     (`observerTradeoff_convex_and_lipschitz`).

2. **Canonical Pair `(P_f, Q_f)`, Tensor Product `f₁ ⊗ ⋯ ⊗ fₖ`, and Gaussian DP `G_μ`**
   (Section 2, Eq. (2), Proposition 3(2)):
   * Stieltjes construction of `canonicalP` (= `volume.restrict (Icc 0 1)`, proved in
     `canonicalP_eq_volume_restrict_Icc`) and `canonicalQ f hf` satisfying
     `canonicalQ f hf (Iic a) = ENNReal.ofReal (1 - f a)` for all `a ∈ [0, 1]` (including the atom
     of mass `1 - f 0` at `0`).
   * Exact realization `tradeoffFn_canonicalPair : T(P_f, Q_f) = f` on `[0, 1]`, general continuity
     `continuousOn_tradeoffFn` / `isContinuousTradeoff_tradeoffFn`, and `tensorTradeoff` sanity
     theorems (`isContinuousTradeoff_tensorTradeoff`, `tensorTradeoff_id`, `tensorTradeoff_one`).
   * Gaussian DP `G_μ` (`stdNormalCDF`, `gaussianTradeoff`, `gaussianTradeoff_one_sub_cdf`),
     Proposition 3(2) polynomial log-inverse modulus bound (`tradeoffModulus_gaussianTradeoff_exp_neg`,
     `hasPolyLogInvModulus_gaussian`), and the exact `√k` Gaussian tensor identity
     (`tensorTradeoff_gaussian`, `tensorTradeoff_gaussian_const`).

3. **Test-Local Bathtub `Q̃*`, Exact Unconditional `f`-Privacy, Exact Layer-Cake Gap Identity &
   Global LP Optimality** (Definition 3, Lemma 1, Remark 1):
   * Explicit `bathtubPMF P f hf E` on any finite alphabet `Y`.
   * `bathtub_fdp`: `T(P, Q̃*) ≥ f` pointwise on `[0, 1]` (handling `P(y_(0)) = 0`, ties, and
     `f(0) < 1`).
   * `bathtub_layer_cake_gap`: `E_Q[E] - E_{Q̃*}[E] = ∫_0^{E_max} (f(P_P[E > t]) - P_Q[E ≤ t]) dt`.
   * `bathtub_lp_optimal` & `bathtub_isGreatest_expect`: `Q̃*` globally maximizes `E_{Q̃}[E]` over
     all `Q̃` with `T(P, Q̃) ≥ f`.

4. **Horizontal-Shift Threshold Extraction & Uniform Coin/Threshold Sampling**
   (Lemma 2, Lemma 4 / Appendix B, Proposition 4):
   * `hoeffding_empirical_tail` and `empirical_overshoot_variance_bound`.
   * `horizontal_shift_threshold_extraction_tight` (general `(η, δ₁, δ₂)` budget) and
     `horizontal_shift_threshold_extraction` (symmetric `γ/4` split).
   * `uniform_mc_threshold_extraction` (Proposition 4 without knowing `E_max`).

5. **Backward Canonical-Pair Pullback** (Lemma 3):
   * `adaptiveTranscriptPMF` bridged to `DPTheory.adaptivePi`.
   * `backward_canonical_pullback`: per-round unconditional `f_t`-privacy implies exact
     `(f₁ ⊗ ⋯ ⊗ fₖ)`-privacy of the `k`-round adaptive transcript.

6. **Concrete Non-Uniform Boolean Circuits, Flat Left-to-Right Suffix-Simulation Hybrid,
   Theorem 1, Corollary 1, `(ε, δ)` Corollary & Sharpness Counterexample**
   (Theorem 1, Corollary 1, Proposition 1):
   * `CircuitCostModel`, `PolySizeCircuits`, and derived flat `M(κ)`-parallel threshold closure
     (`polySize_threshold_closure`), plus a concrete non-uniform straight-line DAG Boolean circuit
     instantiation (`BoolCircuit`, `MultiBoolCircuit`, `boolCircuitCostModel`) with proved
     threshold-gate bound (`exists_boolCircuit_threshold`, costing `≤ ∑ sizes + 2 M² + 2`) and
     flat suffix-composition bound (`boolCircuit_suffixCompose_size_le`, costing
     `≤ 2 + ∑ |M_i| + |D|`).
   * Explicit `SuffixMechanismSamplers` for rounds `r ≥ 1` (`M₂, …, M_k`, leaving round `0` = `M₁`
     completely unrestricted) and proved `scoreOfCircuit_realSuffixCircuit`.
   * `hybrid_step_identity`, `exact_k_round_hybrid_dichotomy`, `bounded_class_k_round_tensor_composition`,
     `abstract_class_poly_round_composition` (conditional abstract-class helper), and the abstract
     cost-model formulation (`poly_round_comp_fdp_composition`, `poly_round_comp_gdp_composition`,
     `poly_round_comp_gdp_const_composition`, `poly_round_comp_epsDelta_composition`), which derives
     `M(κ)`-fold threshold closure from `CircuitCostModel` given a flat single-run composed-circuit
     size bound.
   * **End-to-End Concrete Boolean-Circuit Theorem 1 & Corollaries**
     (`RandPolyBoolCircuits`, `BoolCircuitSuffixSamplers`,
     `boolCircuit_poly_round_comp_fdp_composition`, `boolCircuit_poly_round_comp_gdp_composition`,
     `boolCircuit_poly_round_comp_gdp_const_composition`,
     `boolCircuit_poly_round_comp_epsDelta_composition`, plus satisfiability witness
     `boolCircuit_hround_of_unconditional`): assume only *individual* polynomial size bounds on
     the distinguisher `D` and on the suffix mechanism samplers (`∑_{r < k-1} S_r(κ) = poly(κ)`),
     automatically deriving both the flat single-run composed circuit bound (via
     `boolCircuit_suffixCompose_size_le`) and the `M(κ)`-fold threshold bound (via
     `boolCircuitCostModel` / `exists_boolCircuit_threshold`).
   * **Unconditional circuit witnesses**: `witness_boolCircuit_theorem1_fdp` and
     `witness_boolCircuit_cor1_gdp_const` instantiate composition with distinct adaptive
     transcript laws for `κ + 1` rounds. Neither the composition proofs nor these witnesses
     require cryptographic assumptions.
   * **Conditional encryption applications**: `witness_ind_cpa_poly_circuit_composition`
     assumes nonuniform polynomial-circuit IND-CPA for fresh public-key/ciphertext pairs
     and composes independent challenges. Proposition 1 (`unbounded_M2_breaks_comp_k2`)
     instead allows unbounded decryption in round two and assumes indistinguishability
     against the specified round-one class. No secure PKE or PPT implementation is constructed.
   * **Restricted toy example only**: `prop1_nonvacuous` uses one-coordinate observers.
     `toy_xor_encryption_broken_by_two_input_circuit` proves perfect message recovery
     from the joint output, ruling out polynomial-circuit IND-CPA for this example.

## Not Formalized / Scope Notes
The following secondary results and minor constant differences relative to
`sources/paper2_comp_fdp_book.tex` are intentionally out of scope or noted explicitly:
* **Proposition 2(3)** (Appendix A): the `α = 0` endpoint jump counterexample for infinite 1-query
  oracle classes and right-continuous closure `T̄_O`.
* **Remark `rem:app-fixed`**: diagonalization yielding one negligible slack `ν` simultaneously
  across all neighboring dataset pairs `(D, D')` (Theorem 1 is stated per pair `(P, Q)` as in the
  main theorem).
* **Reverse-direction statement in Theorem 1**: symmetric composition `(Q, P)` / `f_j⁻¹` follows
  by swapping `P` and `Q` (when `P`'s suffix rounds are poly-size samplable) and is not duplicated.
* **Theorem 2** (Appendix C.1): general `π`-scheduled adaptive computational composition (including
  Poisson(`p`) subsampling and `k`-of-`T` random allocation corollaries).
* **Coupled `p`-masking amplification** (Appendix C.2): oriented dominating masking, adjacent-base
  replacement masking, and the observable-hiding separation.
* **Single alphabet per `κ` in Theorem 1**: Theorem 1 uses one finite alphabet `Y κ` (or bit-width
  `ℓ κ` in the concrete `BoolCircuit` version) shared across rounds `j < k(κ)` (variable per-round
  alphabets `𝒴_{j,κ}` reduce to this by disjoint union or bit-length padding to `max_j ℓ_j(κ)`).
  Proposition 1 uses mixed transcript types `(PK κ × CT κ) × Bool`.
* **Explicit polynomial constants**: `exists_boolCircuit_threshold` constructs a dynamic-programming
  threshold circuit of gate count `≤ ∑ sizes + 2 M² + 2` (the paper sketches `O(M · S')` with
  linear-in-`M` adder overhead), and `tradeoffModulus_gaussianTradeoff_exp_neg` uses
  `max (Real.exp 1) q` and `Real.log 10` (the paper uses `max 2 q` and `ln 6`). Neither affects
  any polynomial bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace DPTheory
namespace Paper03

/-!
## Section 1: Continuous Tradeoff Functions, Modulus of Continuity & Binary-Observer Equivalence
-/

section ModulusAndBinaryObservers

/-- A continuous valid Dong–Roth–Su tradeoff function on `[0, 1]`: `IsValidTradeoff f` together
with continuity on `[0, 1]` (equivalently right-continuity at `0`). -/
def IsContinuousTradeoff (f : ℝ → ℝ) : Prop :=
  IsValidTradeoff f ∧ ContinuousOn f (Icc (0 : ℝ) 1)

lemma validTradeoff_f_one_eq_zero {f : ℝ → ℝ} (hf : IsValidTradeoff f) : f 1 = 0 := by
  have h := hf.2.2 1 ⟨zero_le_one, le_rfl⟩
  linarith

lemma validTradeoff_f_zero_le_one {f : ℝ → ℝ} (hf : IsValidTradeoff f) : f 0 ≤ 1 := by
  have h := hf.2.2 0 ⟨le_rfl, zero_le_one⟩
  linarith

lemma validTradeoff_f_nonneg {f : ℝ → ℝ} (hf : IsValidTradeoff f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ f t :=
  (hf.2.2 t ht).1

lemma validTradeoff_f_le_one_sub {f : ℝ → ℝ} (hf : IsValidTradeoff f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : f t ≤ 1 - t :=
  (hf.2.2 t ht).2

lemma validTradeoff_f_le_one {f : ℝ → ℝ} (hf : IsValidTradeoff f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : f t ≤ 1 := by
  linarith [validTradeoff_f_le_one_sub hf ht, ht.1]

/-- Exact modulus of continuity of a valid tradeoff function `f` at step `η ∈ [0, 1]`,
attained at the origin: `ω_f(η) = f(0) - f(η)`. -/
def tradeoffModulus (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  f 0 - f η

lemma tradeoffModulus_nonneg {f : ℝ → ℝ} (hf : IsValidTradeoff f) {η : ℝ}
    (hη : η ∈ Icc (0 : ℝ) 1) : 0 ≤ tradeoffModulus f η := by
  unfold tradeoffModulus
  have hle := hf.1 ⟨le_rfl, zero_le_one⟩ hη hη.1
  linarith

/-- For any convex antitone function `f` on `[0, 1]` and `0 ≤ x ≤ y ≤ 1`,
`f x - f y ≤ f 0 - f (y - x)` (the modulus of continuity is attained at `0`). -/
theorem validTradeoff_sub_le_modulus {f : ℝ → ℝ} (hf : IsValidTradeoff f)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    f x - f y ≤ tradeoffModulus f (y - x) := by
  unfold tradeoffModulus
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hlt
    let a : ℝ := x / y
    let b : ℝ := (y - x) / y
    have ha : 0 ≤ a := div_nonneg hx.1 hy_pos.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxy) hy_pos.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hy_pos.ne']
      ring
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 := hf.2.1.2 h0 hy hb ha (by linarith)
    have h2 := hf.2.1.2 h0 hy ha hb hab
    have hcomb1 : b • (0 : ℝ) + a • y = x := by
      simp only [smul_eq_mul, mul_zero, zero_add, a]
      exact div_mul_cancel₀ x hy_pos.ne'
    have hcomb2 : a • (0 : ℝ) + b • y = y - x := by
      simp only [smul_eq_mul, mul_zero, zero_add, b]
      exact div_mul_cancel₀ (y - x) hy_pos.ne'
    rw [hcomb1] at h1
    rw [hcomb2] at h2
    simp only [smul_eq_mul] at h1 h2
    have hsum : f x + f (y - x) ≤ (b + a) * f 0 + (a + b) * f y := by linarith
    rw [show b + a = 1 by linarith, hab] at hsum
    linarith

/-- Modulus of continuity bound: for any valid tradeoff function `f` and `x, y, η ∈ [0, 1]`
with `|x - y| ≤ η`, `|f x - f y| ≤ tradeoffModulus f η`. -/
theorem tradeoffModulus_bound {f : ℝ → ℝ} (hf : IsValidTradeoff f)
    {x y η : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hη : η ∈ Icc (0 : ℝ) 1) (hdist : |x - y| ≤ η) :
    |f x - f y| ≤ tradeoffModulus f η := by
  have hmono_mod : ∀ {d : ℝ}, d ∈ Icc (0 : ℝ) 1 → d ≤ η →
      tradeoffModulus f d ≤ tradeoffModulus f η := fun hd hle => by
    unfold tradeoffModulus
    have := hf.1 hd hη hle
    linarith
  rcases le_total x y with hxy | hyx
  · have hf_ge : f y ≤ f x := hf.1 hx hy hxy
    rw [abs_of_nonneg (sub_nonneg.mpr hf_ge)]
    have hd : y - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1, hy.2]⟩
    have hdle : y - x ≤ η := by
      have := abs_sub_comm x y ▸ hdist
      rwa [abs_of_nonneg (sub_nonneg.mpr hxy)] at this
    exact (validTradeoff_sub_le_modulus hf hx hy hxy).trans (hmono_mod hd hdle)
  · have hf_ge : f x ≤ f y := hf.1 hy hx hyx
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hf_ge)]
    have hd : x - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.1, hx.2]⟩
    have hdle : x - y ≤ η := by
      rwa [abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist
    exact (validTradeoff_sub_le_modulus hf hy hx hyx).trans (hmono_mod hd hdle)

/-- One-sided clamped shift bound used directly in the horizontal-shift Hoeffding lemma:
`f(min 1 (x + η)) ≥ f(x) - tradeoffModulus f η` for `x, η ∈ [0, 1]`. -/
theorem validTradeoff_le_shift_add_modulus {f : ℝ → ℝ} (hf : IsValidTradeoff f)
    {x η : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1) :
    f x - tradeoffModulus f η ≤ f (min 1 (x + η)) := by
  have hm : min 1 (x + η) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (by linarith [hx.1, hη.1]), min_le_left _ _⟩
  have hle : x ≤ min 1 (x + η) := le_min hx.2 (by linarith [hη.1])
  have hdist : |x - min 1 (x + η)| ≤ η := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [min_le_right (1 : ℝ) (x + η)]
  have hb := tradeoffModulus_bound hf hx hm hη hdist
  have hge : f (min 1 (x + η)) ≤ f x := hf.1 hx hm hle
  rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hb
  linarith

/-- Valid continuous tradeoff certificate for `epsDeltaSymTradeoff ε δ` (for `0 ≤ ε`, `0 ≤ δ ≤ 1`). -/
theorem isContinuousTradeoff_epsDeltaSym {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) :
    IsContinuousTradeoff (epsDeltaSymTradeoff ε δ) := by
  have he1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hem1 : Real.exp (-ε) ≤ 1 := by
    rw [Real.exp_neg]
    exact inv_le_one_of_one_le₀ he1
  have hem0 : 0 ≤ Real.exp (-ε) := Real.exp_nonneg (-ε)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x _ y _ hxy
    unfold epsDeltaSymTradeoff
    refine max_le_max (max_le_max le_rfl ?_) ?_
    · have : Real.exp ε * x ≤ Real.exp ε * y :=
        mul_le_mul_of_nonneg_left hxy (Real.exp_nonneg ε)
      linarith
    · exact mul_le_mul_of_nonneg_left (by linarith) hem0
  · unfold epsDeltaSymTradeoff
    have hconv0 : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun _ : ℝ => (0 : ℝ)) :=
      convexOn_const 0 (convex_Icc 0 1)
    have hconv1 : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => 1 - δ - Real.exp ε * t) := by
      refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
      simp only [smul_eq_mul]
      have : 1 - δ - Real.exp ε * (a * x + b * y) =
          a * (1 - δ - Real.exp ε * x) + b * (1 - δ - Real.exp ε * y) := by
        linear_combination -(1 - δ) * hab
      linarith
    have hconv2 : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => Real.exp (-ε) * (1 - δ - t)) := by
      refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
      simp only [smul_eq_mul]
      have : Real.exp (-ε) * (1 - δ - (a * x + b * y)) =
          a * (Real.exp (-ε) * (1 - δ - x)) + b * (Real.exp (-ε) * (1 - δ - y)) := by
        linear_combination -(Real.exp (-ε) * (1 - δ)) * hab
      linarith
    exact (hconv0.sup hconv1).sup hconv2
  · intro t ht
    unfold epsDeltaSymTradeoff
    refine ⟨(le_max_left 0 _).trans (le_max_left _ _), max_le (max_le (by linarith [ht.2]) ?_) ?_⟩
    · have : t ≤ Real.exp ε * t := by nlinarith [ht.1]
      linarith
    · have h1 : Real.exp (-ε) * (1 - δ - t) ≤ Real.exp (-ε) * (1 - t) :=
        mul_le_mul_of_nonneg_left (by linarith) hem0
      have h2 : Real.exp (-ε) * (1 - t) ≤ 1 * (1 - t) :=
        mul_le_mul_of_nonneg_right hem1 (by linarith [ht.2])
      linarith
  · unfold epsDeltaSymTradeoff
    refine Continuous.continuousOn ?_
    fun_prop

/-- **Proposition 3(1) (`prop:app-mod`)**: Explicit log-inverse modulus bound for
`epsDeltaSymTradeoff ε δ`: `ω_{f_{ε,δ}}(η) ≤ exp(ε) * η`. In particular, for `R = ε + log q`,
`ω_{f_{ε,δ}}(exp(-R)) ≤ 1 / q`. -/
theorem tradeoffModulus_epsDeltaSym {ε δ η : ℝ} (hε : 0 ≤ ε) (hδ1 : δ ≤ 1) :
    tradeoffModulus (epsDeltaSymTradeoff ε δ) η ≤ Real.exp ε * η := by
  unfold tradeoffModulus epsDeltaSymTradeoff
  have h1 : Real.exp (-ε) ≤ 1 := by
    rw [Real.exp_neg]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp hε)
  have hf0 : max (max (0 : ℝ) (1 - δ - Real.exp ε * 0)) (Real.exp (-ε) * (1 - δ - 0)) = 1 - δ := by
    have ha : max (0 : ℝ) (1 - δ - Real.exp ε * 0) = 1 - δ := by
      rw [mul_zero, sub_zero, max_eq_right (by linarith)]
    rw [ha, sub_zero, max_eq_left]
    nlinarith
  rw [hf0]
  have hge : 1 - δ - Real.exp ε * η ≤
      max (max (0 : ℝ) (1 - δ - Real.exp ε * η)) (Real.exp (-ε) * (1 - δ - η)) :=
    (le_max_right 0 _).trans (le_max_left _ _)
  linarith

theorem tradeoffModulus_epsDeltaSym_exp_neg {ε δ q : ℝ} (hε : 0 ≤ ε) (hδ1 : δ ≤ 1) (hq : 0 < q) :
    tradeoffModulus (epsDeltaSymTradeoff ε δ) (Real.exp (-(ε + Real.log q))) ≤ 1 / q := by
  have h := tradeoffModulus_epsDeltaSym (ε := ε) (δ := δ) (η := Real.exp (-(ε + Real.log q))) hε hδ1
  have hsimp : Real.exp ε * Real.exp (-(ε + Real.log q)) = 1 / q := by
    rw [← Real.exp_add, show ε + -(ε + Real.log q) = -Real.log q by ring,
        Real.exp_neg, Real.exp_log hq, one_div]
  linarith

/-- A function `g : ℕ → ℝ` is polynomially bounded (`g(κ) = poly(κ)`): there exist constants
`C > 0` and degree `d : ℕ` such that `g(κ) ≤ C * (κ + 1) ^ d` for all `κ`. -/
def IsPolyBounded (g : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ κ : ℕ, g κ ≤ C * ((κ : ℝ) + 1) ^ d

/-- A function `ν : ℕ → ℝ` is negligible (`ν(κ) = negl(κ)`): for every polynomial degree `d : ℕ`,
eventually `ν(κ) ≤ 1 / (κ + 1) ^ d`. -/
def IsNegligible (ν : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, ∃ K : ℕ, ∀ κ ≥ K, ν κ ≤ 1 / ((κ : ℝ) + 1) ^ d

/-- **Definition 2 (`def:poly-mod`): Polynomial Log-Inverse Modulus of Continuity** for a
security-parameter-indexed family of tradeoff curves `{f_{κ, j}}_{j < k(κ)}`. -/
def HasPolyLogInvModulus (k : ℕ → ℕ) (fs : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ d : ℕ, ∃ R : ℕ → ℝ, (∀ κ, 0 < R κ) ∧ IsPolyBounded R ∧
    ∀ κ (j : Fin (k κ)), tradeoffModulus (fs κ j.val) (Real.exp (-R κ)) ≤ 1 / ((κ : ℝ) + 1) ^ d

/-- **Proposition 3(1) (`prop:app-mod`): `(ε, δ)`-Families Satisfy Polynomial Log-Inverse Modulus**.
Any family `{f_{ε_{κ,j}, δ_{κ,j}}}` with `0 ≤ ε_{κ,j} ≤ E(κ) = poly(κ)` and `0 ≤ δ_{κ,j} ≤ 1`
satisfies `HasPolyLogInvModulus` via `R(κ) = E(κ) + log((κ + 1)^d) + 1`. -/
theorem hasPolyLogInvModulus_epsDeltaSym (k : ℕ → ℕ) (ε δ : ℕ → ℕ → ℝ)
    (hε0 : ∀ κ (j : Fin (k κ)), 0 ≤ ε κ j.val)
    (hδ0 : ∀ κ (j : Fin (k κ)), 0 ≤ δ κ j.val)
    (hδ1 : ∀ κ (j : Fin (k κ)), δ κ j.val ≤ 1)
    {E : ℕ → ℝ} (hE0 : ∀ κ, 0 ≤ E κ) (hE_poly : IsPolyBounded E)
    (hε_le : ∀ κ (j : Fin (k κ)), ε κ j.val ≤ E κ) :
    HasPolyLogInvModulus k (fun κ j => epsDeltaSymTradeoff (ε κ j) (δ κ j)) := by
  intro d
  obtain ⟨CE, dE, hCE_pos, hE_le⟩ := hE_poly
  let R : ℕ → ℝ := fun κ => E κ + Real.log (((κ : ℝ) + 1) ^ d) + 1
  refine ⟨R, fun κ => ?_, ?_, fun κ j => ?_⟩
  · have hlog_nn : 0 ≤ Real.log (((κ : ℝ) + 1) ^ d) :=
      Real.log_nonneg (one_le_pow₀ (by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]))
    linarith [hE0 κ]
  · refine ⟨CE + (d : ℝ) + 1, max dE 1, by positivity, fun κ => ?_⟩
    have hkp1 : (1 : ℝ) ≤ (κ : ℝ) + 1 := by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
    have hlog_le : Real.log (((κ : ℝ) + 1) ^ d) ≤ (d : ℝ) * ((κ : ℝ) + 1) := by
      rw [Real.log_pow]
      have h1 : Real.log ((κ : ℝ) + 1) ≤ (κ : ℝ) + 1 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    have hp1 : ((κ : ℝ) + 1) ^ dE ≤ ((κ : ℝ) + 1) ^ (max dE 1) :=
      pow_le_pow_right₀ hkp1 (le_max_left _ _)
    have hp2 : ((κ : ℝ) + 1) ^ 1 ≤ ((κ : ℝ) + 1) ^ (max dE 1) :=
      pow_le_pow_right₀ hkp1 (le_max_right _ _)
    have hp3 : (1 : ℝ) ≤ ((κ : ℝ) + 1) ^ (max dE 1) := one_le_pow₀ hkp1
    have h1 : E κ ≤ CE * ((κ : ℝ) + 1) ^ (max dE 1) :=
      (hE_le κ).trans (mul_le_mul_of_nonneg_left hp1 hCE_pos.le)
    have h2 : (d : ℝ) * ((κ : ℝ) + 1) ≤ (d : ℝ) * ((κ : ℝ) + 1) ^ (max dE 1) := by
      have := mul_le_mul_of_nonneg_left (by simpa using hp2) (Nat.cast_nonneg d)
      exact this
    dsimp only [R]
    linarith
  · have hq_pos : (0 : ℝ) < ((κ : ℝ) + 1) ^ d := by positivity
    have hbase := tradeoffModulus_epsDeltaSym_exp_neg (hε0 κ j) (hδ1 κ j) hq_pos
    have hle_arg : Real.exp (-R κ) ≤ Real.exp (-(ε κ j.val + Real.log (((κ : ℝ) + 1) ^ d))) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp only [R]
      linarith [hε_le κ j]
    have hmem1 : Real.exp (-R κ) ∈ Icc (0 : ℝ) 1 := by
      have hlog_nn : 0 ≤ Real.log (((κ : ℝ) + 1) ^ d) :=
        Real.log_nonneg (one_le_pow₀ (by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]))
      refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
      dsimp only [R]; linarith [hE0 κ]
    have hmem2 : Real.exp (-(ε κ j.val + Real.log (((κ : ℝ) + 1) ^ d))) ∈ Icc (0 : ℝ) 1 := by
      have hlog_nn : 0 ≤ Real.log (((κ : ℝ) + 1) ^ d) :=
        Real.log_nonneg (one_le_pow₀ (by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]))
      refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
      linarith [hε0 κ j]
    have hmono : tradeoffModulus (epsDeltaSymTradeoff (ε κ j.val) (δ κ j.val)) (Real.exp (-R κ)) ≤
        tradeoffModulus (epsDeltaSymTradeoff (ε κ j.val) (δ κ j.val))
          (Real.exp (-(ε κ j.val + Real.log (((κ : ℝ) + 1) ^ d)))) := by
      unfold tradeoffModulus
      have hf := (isContinuousTradeoff_epsDeltaSym (hε0 κ j) (hδ0 κ j)).1
      linarith [hf.1 hmem1 hmem2 hle_arg]
    exact hmono.trans hbase

/-! #### Bernoulli Measures and Binary-Observer Equivalence (Proposition 2 / `prop:app-reg`) -/

/-- Bernoulli probability measure on `Bool` with parameter `p ∈ [0, 1]`, assigning mass `p` to
`true` and `1 - p` to `false`. -/
noncomputable def bernMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

lemma bernMeasure_isProbability {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernMeasure p) := by
  refine ⟨?_⟩
  simp only [bernMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]
  simp

lemma bernMeasure_true {p : ℝ} : bernMeasure p {true} = ENNReal.ofReal p := by
  simp [bernMeasure]

lemma bernMeasure_false {p : ℝ} : bernMeasure p {false} = ENNReal.ofReal (1 - p) := by
  simp [bernMeasure]

lemma integral_bernMeasure {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (φ : Bool → ℝ) :
    ∫ b, φ b ∂(bernMeasure p) = p * φ true + (1 - p) * φ false := by
  have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) := ⟨by simp⟩
  have h1 : Integrable φ (ENNReal.ofReal p • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable φ (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [bernMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), smul_eq_mul, smul_eq_mul]

/-- The deterministic accept test `b ↦ 1_{b = true}` witnesses `T(Bern(p), Bern(q))(p) ≤ 1 - q`. -/
theorem tradeoffFn_bernMeasure_le_vertex {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    tradeoffFn (bernMeasure p) (bernMeasure q) p ≤ 1 - q := by
  have : IsProbabilityMeasure (bernMeasure q) := bernMeasure_isProbability hq
  unfold tradeoffFn
  refine csInf_le ?_ ?_
  · refine ⟨0, ?_⟩
    rintro r ⟨φ, -, hφ01, -, rfl⟩
    rw [integral_bernMeasure hq]
    nlinarith [hq.1, hq.2, (hφ01 true).2, (hφ01 false).2]
  · refine ⟨fun b => if b then 1 else 0, Measurable.of_discrete, fun b => by cases b <;> simp,
      ?_, ?_⟩
    · rw [integral_bernMeasure hp]; simp
    · rw [integral_bernMeasure hq]; simp

/-- **Exact Bernoulli Tradeoff Lower Bound** (core algebraic lemma for Proposition 2(1)):
for any valid tradeoff function `f`, slack `ν ≥ 0`, and `p, q ∈ [0, 1]`, if both vertices
`(p, 1 - q)` and `(1 - p, q)` lie on or above `f - ν`, then the entire curve
`T(Bern(p), Bern(q))` lies pointwise above `(f - ν)_+` on `[0, 1]`. -/
theorem tradeoffFn_bernMeasure_ge {f : ℝ → ℝ} (hf : IsValidTradeoff f) {ν p q : ℝ}
    (hν : 0 ≤ ν) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (h1 : f p - ν ≤ 1 - q) (h2 : f (1 - p) - ν ≤ q) :
    ∀ α ∈ Icc (0 : ℝ) 1, max 0 (f α - ν) ≤ tradeoffFn (bernMeasure p) (bernMeasure q) α := by
  have : IsProbabilityMeasure (bernMeasure p) := bernMeasure_isProbability hp
  have : IsProbabilityMeasure (bernMeasure q) := bernMeasure_isProbability hq
  intro α hα
  refine max_le (tradeoffFn_nonneg (bernMeasure p) (bernMeasure q) hα.1) ?_
  unfold tradeoffFn
  refine le_csInf ?_ ?_
  · exact ⟨1, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      by simpa using hα.1, by simp⟩
  rintro r ⟨φ, _, hφ01, hφP, rfl⟩
  rw [integral_bernMeasure hp] at hφP
  rw [integral_bernMeasure hq]
  set a := φ true
  set b := φ false
  have ha0 : 0 ≤ a := (hφ01 true).1
  have ha1 : a ≤ 1 := (hφ01 true).2
  have hb0 : 0 ≤ b := (hφ01 false).1
  have hb1 : b ≤ 1 := (hφ01 false).2
  have hα_eff : p * a + (1 - p) * b ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by nlinarith [hp.1, hp.2], by nlinarith [hp.1, hp.2]⟩
  have hanti : f α ≤ f (p * a + (1 - p) * b) := hf.1 hα_eff hα hφP
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hf1 : f 1 = 0 := validTradeoff_f_one_eq_zero hf
  have hf0 : f 0 ≤ 1 := validTradeoff_f_zero_le_one hf
  rcases le_total b a with hba | hab
  · have hstep : f (p * a + (1 - p) * b) ≤ b * f 1 + (a - b) * f p + (1 - a) * f 0 := by
      have hcomb_eq : p * a + (1 - p) * b = b * 1 + (a - b) * p + (1 - a) * 0 := by ring
      rw [hcomb_eq]
      have hc := hf.2.1.map_sum_le (t := (Finset.univ : Finset (Fin 3)))
        (w := ![b, a - b, 1 - a]) (p := ![(1 : ℝ), p, 0])
        (by intro i _; fin_cases i <;> simp <;> linarith)
        (by simp [Fin.sum_univ_three])
        (by intro i _; fin_cases i <;> simp [h11, hp, h01])
      simpa [Fin.sum_univ_three, smul_eq_mul, add_assoc] using hc
    have hq_id : 1 - (q * a + (1 - q) * b) = b * 0 + (a - b) * (1 - q) + (1 - a) * 1 := by ring
    have hbound : b * f 1 + (a - b) * f p + (1 - a) * f 0 - ν ≤
        b * 0 + (a - b) * (1 - q) + (1 - a) * 1 := by
      rw [hf1]
      nlinarith
    linarith
  · have h1p : 1 - p ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have hstep : f (p * a + (1 - p) * b) ≤ a * f 1 + (b - a) * f (1 - p) + (1 - b) * f 0 := by
      have hcomb_eq : p * a + (1 - p) * b = a * 1 + (b - a) * (1 - p) + (1 - b) * 0 := by ring
      rw [hcomb_eq]
      have hc := hf.2.1.map_sum_le (t := (Finset.univ : Finset (Fin 3)))
        (w := ![a, b - a, 1 - b]) (p := ![(1 : ℝ), 1 - p, 0])
        (by intro i _; fin_cases i <;> simp <;> linarith)
        (by simp [Fin.sum_univ_three])
        (by intro i _; fin_cases i <;> simp [h11, h1p, h01])
      simpa [Fin.sum_univ_three, smul_eq_mul, add_assoc] using hc
    have hq_id : 1 - (q * a + (1 - q) * b) = a * 0 + (b - a) * q + (1 - b) * 1 := by ring
    have hbound : a * f 1 + (b - a) * f (1 - p) + (1 - b) * f 0 - ν ≤
        a * 0 + (b - a) * q + (1 - b) * 1 := by
      rw [hf1]
      nlinarith
    linarith

/-- A binary observer (randomized binary distinguisher) on measurable space `Y` is a measurable
acceptance probability function `D : Y → ℝ` taking values in `[0, 1]`. Its pushforward on a
probability measure `μ` is `bernMeasure (∫ y, D y ∂μ)`. -/
structure BinaryObserver (Y : Type*) [MeasurableSpace Y] where
  acceptProb : Y → ℝ
  measurable_acceptProb : Measurable acceptProb
  acceptProb_mem_Icc : ∀ y, acceptProb y ∈ Icc (0 : ℝ) 1

/-- Complement binary observer `1 - D`. -/
def BinaryObserver.compl {Y : Type*} [MeasurableSpace Y] (D : BinaryObserver Y) :
    BinaryObserver Y where
  acceptProb := fun y => 1 - D.acceptProb y
  measurable_acceptProb := measurable_const.sub D.measurable_acceptProb
  acceptProb_mem_Icc := fun y =>
    ⟨sub_nonneg.mpr (D.acceptProb_mem_Icc y).2, by linarith [(D.acceptProb_mem_Icc y).1]⟩

/-- Acceptance probability `P[D(μ) = 1] = ∫ y, D(y) dμ`. -/
noncomputable def BinaryObserver.prob {Y : Type*} [MeasurableSpace Y]
    (D : BinaryObserver Y) (μ : Measure Y) : ℝ :=
  ∫ y, D.acceptProb y ∂μ

lemma BinaryObserver.integrable {Y : Type*} [MeasurableSpace Y]
    (D : BinaryObserver Y) (μ : Measure Y) [IsProbabilityMeasure μ] :
    Integrable D.acceptProb μ :=
  Integrable.of_bound D.measurable_acceptProb.aestronglyMeasurable 1
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (D.acceptProb_mem_Icc y).1]
      exact (D.acceptProb_mem_Icc y).2)

lemma BinaryObserver.prob_mem_Icc {Y : Type*} [MeasurableSpace Y]
    (D : BinaryObserver Y) (μ : Measure Y) [IsProbabilityMeasure μ] :
    D.prob μ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun y => (D.acceptProb_mem_Icc y).1, ?_⟩
  calc D.prob μ ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono (D.integrable μ) (integrable_const 1) fun y => (D.acceptProb_mem_Icc y).2
    _ = 1 := by simp

lemma BinaryObserver.prob_compl {Y : Type*} [MeasurableSpace Y]
    (D : BinaryObserver Y) (μ : Measure Y) [IsProbabilityMeasure μ] :
    D.compl.prob μ = 1 - D.prob μ := by
  unfold BinaryObserver.prob BinaryObserver.compl
  rw [integral_sub (integrable_const 1) (D.integrable μ)]
  simp

/-- Induced Bernoulli output distribution `D(μ) ∈ Δ(Bool)`. -/
noncomputable def BinaryObserver.pushMeasure {Y : Type*} [MeasurableSpace Y]
    (D : BinaryObserver Y) (μ : Measure Y) : Measure Bool :=
  bernMeasure (D.prob μ)

/-- Markov kernel representation `Y → Measure Bool` of a `BinaryObserver`. -/
noncomputable def BinaryObserver.toKernel {Y : Type*} [MeasurableSpace Y]
    (D : BinaryObserver Y) : Y → Measure Bool :=
  fun y => bernMeasure (D.acceptProb y)

lemma BinaryObserver.bind_eq_pushMeasure {Y : Type*} [MeasurableSpace Y]
    (D : BinaryObserver Y) (μ : Measure Y) [IsProbabilityMeasure μ] :
    μ.bind D.toKernel = D.pushMeasure μ := by
  classical
  have hmeas : Measurable D.toKernel := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    have hsub : ∀ y, D.toKernel y s =
        (if true ∈ s then ENNReal.ofReal (D.acceptProb y) else 0) +
        (if false ∈ s then ENNReal.ofReal (1 - D.acceptProb y) else 0) := by
      intro y
      simp only [BinaryObserver.toKernel, bernMeasure, add_apply, smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,
        Pi.one_apply, mul_ite, mul_one, mul_zero]
    simp_rw [hsub]
    refine Measurable.add ?_ ?_
    · by_cases ht : true ∈ s
      · simp only [ht, ↓reduceIte]; exact D.measurable_acceptProb.ennreal_ofReal
      · simp [ht]
    · by_cases hf : false ∈ s
      · simp only [hf, ↓reduceIte]; exact (measurable_const.sub D.measurable_acceptProb).ennreal_ofReal
      · simp [hf]
  ext s _
  rw [Measure.bind_apply MeasurableSet.of_discrete hmeas.aemeasurable]
  have hsub : ∀ y, D.toKernel y s =
      (if true ∈ s then ENNReal.ofReal (D.acceptProb y) else 0) +
      (if false ∈ s then ENNReal.ofReal (1 - D.acceptProb y) else 0) := by
    intro y
    simp only [BinaryObserver.toKernel, bernMeasure, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,
      Pi.one_apply, mul_ite, mul_one, mul_zero]
  simp_rw [hsub]
  rw [lintegral_add_left]
  · simp only [BinaryObserver.pushMeasure, bernMeasure, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,
      Pi.one_apply, mul_ite, mul_one, mul_zero]
    congr 1
    · by_cases ht : true ∈ s
      · simp only [ht, ↓reduceIte]
        exact (ofReal_integral_eq_lintegral_ofReal (D.integrable μ)
          (ae_of_all _ fun y => (D.acceptProb_mem_Icc y).1)).symm
      · simp [ht]
    · by_cases hf : false ∈ s
      · simp only [hf, ↓reduceIte]
        have hcomp := (ofReal_integral_eq_lintegral_ofReal (D.compl.integrable μ)
          (ae_of_all _ fun y => (D.compl.acceptProb_mem_Icc y).1)).symm
        change ∫⁻ y, ENNReal.ofReal (1 - D.acceptProb y) ∂μ = ENNReal.ofReal (1 - D.prob μ)
        rw [← D.prob_compl μ]
        exact hcomp
      · simp [hf]
  · by_cases ht : true ∈ s
    · simp only [ht, ↓reduceIte]; exact D.measurable_acceptProb.ennreal_ofReal
    · simp [ht]

/-- **Proposition 2(1) (`prop:app-reg`): Binary-Observer Tradeoff Equivalence**.
For any complement-closed class `O` of binary observers, verifying the full tradeoff-curve
inequality `T(D(P), D(Q))(α) ≥ (f(α) - ν)_+` for all `D ∈ O` and `α ∈ [0, 1]` is *identical*
to verifying the single scalar inequality `1 - P[D(Q) = 1] ≥ f(P[D(P) = 1]) - ν` for all `D ∈ O`. -/
theorem binary_observer_tradeoff_iff {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (O : Set (BinaryObserver Y)) (hcompl : ∀ D ∈ O, D.compl ∈ O)
    {f : ℝ → ℝ} (hf : IsValidTradeoff f) {ν : ℝ} (hν : 0 ≤ ν) :
    (∀ D ∈ O, ∀ α ∈ Icc (0 : ℝ) 1,
      max 0 (f α - ν) ≤ tradeoffFn (D.pushMeasure P) (D.pushMeasure Q) α) ↔
    (∀ D ∈ O, f (D.prob P) - ν ≤ 1 - D.prob Q) := by
  constructor
  · intro h D hD
    have hp := D.prob_mem_Icc P
    have hq := D.prob_mem_Icc Q
    have hT := h D hD (D.prob P) hp
    have hV := tradeoffFn_bernMeasure_le_vertex hp hq
    exact (le_max_right 0 _).trans (hT.trans hV)
  · intro h D hD α hα
    have hp := D.prob_mem_Icc P
    have hq := D.prob_mem_Icc Q
    have h1 := h D hD
    have h2 := h D.compl (hcompl D hD)
    rw [D.prob_compl P, D.prob_compl Q] at h2
    have h2' : f (1 - D.prob P) - ν ≤ D.prob Q := by linarith
    exact tradeoffFn_bernMeasure_ge hf hν hp hq h1 h2' α hα

/-- **Proposition 2(1) Corollary: Exact `(ε, δ)`-IND-CDP Recovery with Zero `e^ε` Slack Blowup**.
On a symmetric pair `(P, Q)` / `(Q, P)` and complement-closed binary observer class `O`,
symmetric `f_{ε,δ}`-IND-CDP with slack `ν` (in both directions) is *identical* to Mironov et al.'s
`(ε, δ + ν)`-IND-CDP `P[D(Q) = 1] ≤ e^ε P[D(P) = 1] + δ + ν` and
`P[D(P) = 1] ≤ e^ε P[D(Q) = 1] + δ + ν` with **zero `e^ε` amplification of `ν`**! -/
theorem binary_observer_epsDelta_iff {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (O : Set (BinaryObserver Y)) (hcompl : ∀ D ∈ O, D.compl ∈ O)
    {ε δ ν : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hν : 0 ≤ ν) :
    ((∀ D ∈ O, ∀ α ∈ Icc (0 : ℝ) 1,
        max 0 (epsDeltaSymTradeoff ε δ α - ν) ≤
          tradeoffFn (D.pushMeasure P) (D.pushMeasure Q) α) ∧
     (∀ D ∈ O, ∀ α ∈ Icc (0 : ℝ) 1,
        max 0 (epsDeltaSymTradeoff ε δ α - ν) ≤
          tradeoffFn (D.pushMeasure Q) (D.pushMeasure P) α)) ↔
    (∀ D ∈ O,
      D.prob Q ≤ Real.exp ε * D.prob P + δ + ν ∧
      D.prob P ≤ Real.exp ε * D.prob Q + δ + ν) := by
  have hf := (isContinuousTradeoff_epsDeltaSym hε hδ0).1
  rw [binary_observer_tradeoff_iff P Q O hcompl hf hν,
      binary_observer_tradeoff_iff Q P O hcompl hf hν]
  have hem1 : Real.exp (-ε) ≤ 1 := by
    rw [Real.exp_neg]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp hε)
  have hem0 : 0 ≤ Real.exp (-ε) := Real.exp_nonneg (-ε)
  constructor
  · rintro ⟨hPQ, hQP⟩ D hD
    have h1 := hPQ D hD
    have h2 := hQP D hD
    unfold epsDeltaSymTradeoff at h1 h2
    have hb1 : 1 - δ - Real.exp ε * D.prob P - ν ≤ 1 - D.prob Q := by
      have hm : 1 - δ - Real.exp ε * D.prob P ≤
          max (max 0 (1 - δ - Real.exp ε * D.prob P)) (Real.exp (-ε) * (1 - δ - D.prob P)) :=
        (le_max_right 0 _).trans (le_max_left _ _)
      linarith
    have hb2 : 1 - δ - Real.exp ε * D.prob Q - ν ≤ 1 - D.prob P := by
      have hm : 1 - δ - Real.exp ε * D.prob Q ≤
          max (max 0 (1 - δ - Real.exp ε * D.prob Q)) (Real.exp (-ε) * (1 - δ - D.prob Q)) :=
        (le_max_right 0 _).trans (le_max_left _ _)
      linarith
    exact ⟨by linarith, by linarith⟩
  · intro h
    have hdir : ∀ (μ νm : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure νm],
        (∀ D ∈ O, D.prob νm ≤ Real.exp ε * D.prob μ + δ + ν ∧
                  D.prob μ ≤ Real.exp ε * D.prob νm + δ + ν) →
        ∀ D ∈ O, epsDeltaSymTradeoff ε δ (D.prob μ) - ν ≤ 1 - D.prob νm := by
      intro μ νm _ _ hpair D hD
      have hD1 := (hpair D hD).1
      have hDc := (hpair D.compl (hcompl D hD)).2
      rw [D.prob_compl μ, D.prob_compl νm] at hDc
      have hq_le1 : D.prob νm ≤ 1 := (D.prob_mem_Icc νm).2
      unfold epsDeltaSymTradeoff
      refine sub_le_iff_le_add.mpr (max_le (max_le (by linarith) (by linarith)) ?_)
      have hstep : 1 - δ - D.prob μ ≤ Real.exp ε * (1 - D.prob νm) + ν := by linarith
      calc
        Real.exp (-ε) * (1 - δ - D.prob μ)
          ≤ Real.exp (-ε) * (Real.exp ε * (1 - D.prob νm) + ν) :=
            mul_le_mul_of_nonneg_left hstep hem0
        _ = (Real.exp (-ε) * Real.exp ε) * (1 - D.prob νm) + Real.exp (-ε) * ν := by ring
        _ = 1 - D.prob νm + Real.exp (-ε) * ν := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ 1 - D.prob νm + 1 * ν := by gcongr
        _ = 1 - D.prob νm + ν := by ring
    exact ⟨hdir P Q h, hdir Q P (fun D hD => ⟨(h D hD).2, (h D hD).1⟩)⟩

/-- **Definition 1 (`def:comp-fdp`): Computational `f`-DP (`f`-IND-CDP)** in the per-family
asymptotic sense: for every distinguisher family `D ∈ O`, there exists a nonnegative negligible
slack `ν : ℕ → ℝ` such that for all `κ` and all `α ∈ [0, 1]`,
`max 0 (f κ α - ν κ) ≤ T(D_κ(P_κ), D_κ(Q_κ))(α)`. -/
def CompFDP {Y : ℕ → Type*} [∀ κ, MeasurableSpace (Y κ)]
    (O : Set (∀ κ, BinaryObserver (Y κ)))
    (P Q : ∀ κ, Measure (Y κ))
    (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ D ∈ O, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
    ∀ κ, ∀ α ∈ Icc (0 : ℝ) 1,
      max 0 (f κ α - ν κ) ≤
        tradeoffFn ((D κ).pushMeasure (P κ)) ((D κ).pushMeasure (Q κ)) α

/-- Exact bridge to `DPTheory.approxDP_iff_sym_fdp`: in the unbounded observer limit (`O = Set.univ`,
slack `ν = 0`), binary-observer `epsDeltaSymTradeoff` characterization coincides identically with
`DPTheory.ApproxDP` and `DPTheory.FDP M Adj (epsDeltaSymTradeoff ε δ)`. -/
theorem approxDP_iff_binary_observer_epsDelta {α β : Type*} [MeasurableSpace β]
    {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} (hsymm : ∀ x y, Adj x y → Adj y x)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) :
    ApproxDP M Adj ε δ ↔
      ∀ x y, Adj x y → ∀ D : BinaryObserver β, ∀ t ∈ Icc (0 : ℝ) 1,
        epsDeltaSymTradeoff ε δ t ≤ tradeoffFn (D.pushMeasure (M y)) (D.pushMeasure (M x)) t := by
  have hcompl : ∀ D ∈ (Set.univ : Set (BinaryObserver β)), D.compl ∈ (Set.univ : Set (BinaryObserver β)) :=
    fun _ _ => trivial
  constructor
  · intro h x y hxy D t ht
    have hfdp := (approxDP_iff_sym_fdp hsymm hδ0).mp h x y hxy t ht
    have hmeas : Measurable D.toKernel := by
      classical
      refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
      have hsub : ∀ z, D.toKernel z s =
          (if true ∈ s then ENNReal.ofReal (D.acceptProb z) else 0) +
          (if false ∈ s then ENNReal.ofReal (1 - D.acceptProb z) else 0) := by
        intro z
        simp only [BinaryObserver.toKernel, bernMeasure, add_apply, smul_apply,
          smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,
          Pi.one_apply, mul_ite, mul_one, mul_zero]
      simp_rw [hsub]
      refine Measurable.add ?_ ?_
      · by_cases ht' : true ∈ s
        · simp only [ht', ↓reduceIte]; exact D.measurable_acceptProb.ennreal_ofReal
        · simp only [ht', ↓reduceIte]; exact measurable_const
      · by_cases hf' : false ∈ s
        · simp only [hf', ↓reduceIte]; exact (measurable_const.sub D.measurable_acceptProb).ennreal_ofReal
        · simp only [hf', ↓reduceIte]; exact measurable_const
    have hprob : ∀ z, IsProbabilityMeasure (D.toKernel z) := fun z =>
      bernMeasure_isProbability (D.acceptProb_mem_Icc z)
    rw [← D.bind_eq_pushMeasure (M y), ← D.bind_eq_pushMeasure (M x)]
    exact hfdp.trans (tradeoffFn_le_bind (M y) (M x) (K := D.toKernel) hmeas ht.1)
  · intro h x y hxy s hs
    have hboth :
        (∀ D ∈ (Set.univ : Set (BinaryObserver β)), ∀ t ∈ Icc (0 : ℝ) 1,
          max 0 (epsDeltaSymTradeoff ε δ t - 0) ≤
            tradeoffFn (D.pushMeasure (M y)) (D.pushMeasure (M x)) t) ∧
        (∀ D ∈ (Set.univ : Set (BinaryObserver β)), ∀ t ∈ Icc (0 : ℝ) 1,
          max 0 (epsDeltaSymTradeoff ε δ t - 0) ≤
            tradeoffFn (D.pushMeasure (M x)) (D.pushMeasure (M y)) t) := by
      refine ⟨fun D _ t ht => ?_, fun D _ t ht => ?_⟩
      · have hnn := (isContinuousTradeoff_epsDeltaSym hε hδ0).1.2.2 t ht
        rw [sub_zero, max_eq_right hnn.1]
        exact h x y hxy D t ht
      · have hnn := (isContinuousTradeoff_epsDeltaSym hε hδ0).1.2.2 t ht
        rw [sub_zero, max_eq_right hnn.1]
        exact h y x (hsymm x y hxy) D t ht
    have hind := (binary_observer_epsDelta_iff (M y) (M x) Set.univ hcompl hε hδ0 le_rfl).mp hboth
    let Ds : BinaryObserver β :=
      ⟨s.indicator (fun _ => (1 : ℝ)), measurable_const.indicator hs,
       fun z => by by_cases hz : z ∈ s <;> simp [hz]⟩
    have hDs := (hind Ds trivial).1
    have hprob_eq : ∀ μ : Measure β, Ds.prob μ = (μ s).toReal := fun μ => by
      unfold BinaryObserver.prob Ds
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [hprob_eq (M x), hprob_eq (M y), add_zero] at hDs
    have hfin_x : (M x) s ≠ ⊤ := measure_ne_top (M x) s
    have hfin_y : (M y) s ≠ ⊤ := measure_ne_top (M y) s
    have hnn_rhs : 0 ≤ Real.exp ε * ((M y) s).toReal + δ :=
      add_nonneg (mul_nonneg (Real.exp_nonneg ε) ENNReal.toReal_nonneg) hδ0
    rw [← ENNReal.ofReal_toReal hfin_x]
    calc ENNReal.ofReal ((M x) s).toReal
        ≤ ENNReal.ofReal (Real.exp ε * ((M y) s).toReal + δ) := ENNReal.ofReal_le_ofReal hDs
      _ = ENNReal.ofReal (Real.exp ε) * (M y) s + ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg ε) ENNReal.toReal_nonneg) hδ0,
              ENNReal.ofReal_mul (Real.exp_nonneg ε), ENNReal.ofReal_toReal hfin_y]

/-- For any general observer class `O` of Markov kernels `K : Y → Measure Z` (with probability
outputs), the observer-restricted tradeoff function `T_O(P, Q)(α) = inf_{K ∈ O} T(P.bind K, Q.bind K)(α)`. -/
noncomputable def observerTradeoff {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (O : Set (Y → Measure Z)) (P Q : Measure Y) (α : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ K ∈ O, r = tradeoffFn (P.bind K) (Q.bind K) α }

/-- Structural flagged Bernoulli-mixture kernel `O_w(y) := (B, O_B(y))` with independent
`B ~ Bern(w)` (Paper 3, Proposition 2(2)). -/
noncomputable def bernoulliMixKernel {Y Z : Type*} [MeasurableSpace Z]
    (K₁ K₂ : Y → Measure Z) (w : ℝ) : Y → Measure (Bool × Z) :=
  fun y =>
    ENNReal.ofReal w • ((Measure.dirac true).prod (K₁ y)) +
    ENNReal.ofReal (1 - w) • ((Measure.dirac false).prod (K₂ y))

lemma measurable_bernoulliMixKernel {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {K₁ K₂ : Y → Measure Z} (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (hK₁p : ∀ y, IsProbabilityMeasure (K₁ y)) (hK₂p : ∀ y, IsProbabilityMeasure (K₂ y))
    (w : ℝ) : Measurable (bernoulliMixKernel K₁ K₂ w) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hval : ∀ y, bernoulliMixKernel K₁ K₂ w y s =
      ENNReal.ofReal w * K₁ y (Prod.mk true ⁻¹' s) +
      ENNReal.ofReal (1 - w) * K₂ y (Prod.mk false ⁻¹' s) := by
    intro y
    have := hK₁p y
    have := hK₂p y
    simp only [bernoulliMixKernel, add_apply, smul_apply, smul_eq_mul]
    congr 2
    · rw [Measure.prod_apply hs, lintegral_dirac]
    · rw [Measure.prod_apply hs, lintegral_dirac]
  simp_rw [hval]
  have hm1 : MeasurableSet (Prod.mk true ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
  have hm2 : MeasurableSet (Prod.mk false ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
  exact ((Measure.measurable_coe hm1).comp hK₁ |>.const_mul _).add
    ((Measure.measurable_coe hm2).comp hK₂ |>.const_mul _)

lemma bind_bernoulliMixKernel {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    {K₁ K₂ : Y → Measure Z} (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (hK₁p : ∀ y, IsProbabilityMeasure (K₁ y)) (hK₂p : ∀ y, IsProbabilityMeasure (K₂ y))
    (w : ℝ) :
    μ.bind (bernoulliMixKernel K₁ K₂ w) =
      ENNReal.ofReal w • ((Measure.dirac true).prod (μ.bind K₁)) +
      ENNReal.ofReal (1 - w) • ((Measure.dirac false).prod (μ.bind K₂)) := by
  have : IsProbabilityMeasure (μ.bind K₁) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hK₁.aemeasurable]; simp⟩
  have : IsProbabilityMeasure (μ.bind K₂) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hK₂.aemeasurable]; simp⟩
  ext s hs
  rw [Measure.bind_apply hs (measurable_bernoulliMixKernel hK₁ hK₂ hK₁p hK₂p w).aemeasurable]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hm1 : MeasurableSet (Prod.mk true ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
  have hm2 : MeasurableSet (Prod.mk false ⁻¹' s) := hs.preimage (measurable_const.prodMk measurable_id)
  have h1 : ∀ y, bernoulliMixKernel K₁ K₂ w y s =
      ENNReal.ofReal w * K₁ y (Prod.mk true ⁻¹' s) +
      ENNReal.ofReal (1 - w) * K₂ y (Prod.mk false ⁻¹' s) := by
    intro y
    have := hK₁p y; have := hK₂p y
    simp only [bernoulliMixKernel, add_apply, smul_apply, smul_eq_mul]
    congr 2
    · rw [Measure.prod_apply hs, lintegral_dirac]
    · rw [Measure.prod_apply hs, lintegral_dirac]
  simp_rw [h1]
  have hm1_k : Measurable (fun y => K₁ y (Prod.mk true ⁻¹' s)) :=
    (Measure.measurable_coe hm1).comp hK₁
  have hm1_f : Measurable (fun y => ENNReal.ofReal w * K₁ y (Prod.mk true ⁻¹' s)) :=
    hm1_k.const_mul _
  have hm2_f : Measurable (fun y => K₂ y (Prod.mk false ⁻¹' s)) :=
    (Measure.measurable_coe hm2).comp hK₂
  rw [lintegral_add_left hm1_f,
      lintegral_const_mul _ hm1_k,
      lintegral_const_mul _ hm2_f,
      ← Measure.bind_apply hm1 hK₁.aemeasurable,
      ← Measure.bind_apply hm2 hK₂.aemeasurable]
  congr 2
  · rw [Measure.prod_apply hs, lintegral_dirac]
  · rw [Measure.prod_apply hs, lintegral_dirac]

/-- **Flagged Bernoulli-Mixture Tradeoff Inequality**: for any pair of measures `(P, Q)` and
Markov kernels `K₁, K₂`, the flagged mixture observer `O_w(y) = (B, K_B(y))` satisfies
`T(O_w(P), O_w(Q))(w α₁ + (1 - w) α₂) ≤ w T(K₁(P), K₁(Q))(α₁) + (1 - w) T(K₂(P), K₂(Q))(α₂)`. -/
theorem tradeoffFn_bernoulliMixKernel_le {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {K₁ K₂ : Y → Measure Z} (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (hK₁p : ∀ y, IsProbabilityMeasure (K₁ y)) (hK₂p : ∀ y, IsProbabilityMeasure (K₂ y))
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1) :
    tradeoffFn (P.bind (bernoulliMixKernel K₁ K₂ w)) (Q.bind (bernoulliMixKernel K₁ K₂ w))
        (w * α₁ + (1 - w) * α₂) ≤
      w * tradeoffFn (P.bind K₁) (Q.bind K₁) α₁ +
      (1 - w) * tradeoffFn (P.bind K₂) (Q.bind K₂) α₂ := by
  have : IsProbabilityMeasure (P.bind K₁) := ⟨by rw [Measure.bind_apply MeasurableSet.univ hK₁.aemeasurable]; simp⟩
  have : IsProbabilityMeasure (P.bind K₂) := ⟨by rw [Measure.bind_apply MeasurableSet.univ hK₂.aemeasurable]; simp⟩
  have : IsProbabilityMeasure (Q.bind K₁) := ⟨by rw [Measure.bind_apply MeasurableSet.univ hK₁.aemeasurable]; simp⟩
  have : IsProbabilityMeasure (Q.bind K₂) := ⟨by rw [Measure.bind_apply MeasurableSet.univ hK₂.aemeasurable]; simp⟩
  have hmix_prob : ∀ y, IsProbabilityMeasure (bernoulliMixKernel K₁ K₂ w y) := fun y => by
    have := hK₁p y; have := hK₂p y
    refine ⟨?_⟩
    simp [bernoulliMixKernel, ← ENNReal.ofReal_add hw.1 (sub_nonneg.mpr hw.2)]
  have : IsProbabilityMeasure (Q.bind (bernoulliMixKernel K₁ K₂ w)) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ (measurable_bernoulliMixKernel hK₁ hK₂ hK₁p hK₂p w).aemeasurable]; simp⟩
  let S₁ : Set ℝ := {r : ℝ | ∃ φ₁ : Z → ℝ, Measurable φ₁ ∧ (∀ z, 0 ≤ φ₁ z ∧ φ₁ z ≤ 1) ∧
    ∫ z, φ₁ z ∂(P.bind K₁) ≤ α₁ ∧ r = 1 - ∫ z, φ₁ z ∂(Q.bind K₁)}
  let S₂ : Set ℝ := {r : ℝ | ∃ φ₂ : Z → ℝ, Measurable φ₂ ∧ (∀ z, 0 ≤ φ₂ z ∧ φ₂ z ≤ 1) ∧
    ∫ z, φ₂ z ∂(P.bind K₂) ≤ α₂ ∧ r = 1 - ∫ z, φ₂ z ∂(Q.bind K₂)}
  have hpair : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₂,
      tradeoffFn (P.bind (bernoulliMixKernel K₁ K₂ w)) (Q.bind (bernoulliMixKernel K₁ K₂ w))
          (w * α₁ + (1 - w) * α₂) ≤ w * r₁ + (1 - w) * r₂ := by
    rintro r₁ ⟨φ₁, hφ₁m, hφ₁01, hφ₁P, rfl⟩ r₂ ⟨φ₂, hφ₂m, hφ₂01, hφ₂P, rfl⟩
    let φ : Bool × Z → ℝ := fun p => if p.1 then φ₁ p.2 else φ₂ p.2
    have hφm : Measurable φ :=
      Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        (hφ₁m.comp measurable_snd) (hφ₂m.comp measurable_snd)
    have hφ01 : ∀ p, 0 ≤ φ p ∧ φ p ≤ 1 := fun ⟨b, z⟩ => by cases b <;> [exact hφ₂01 z; exact hφ₁01 z]
    have hint_mix : ∀ (μ : Measure Y) [IsProbabilityMeasure μ],
        ∫ p, φ p ∂(μ.bind (bernoulliMixKernel K₁ K₂ w)) =
          w * (∫ z, φ₁ z ∂(μ.bind K₁)) + (1 - w) * (∫ z, φ₂ z ∂(μ.bind K₂)) := by
      intro μ _
      have : IsProbabilityMeasure (μ.bind K₁) := ⟨by rw [Measure.bind_apply MeasurableSet.univ hK₁.aemeasurable]; simp⟩
      have : IsProbabilityMeasure (μ.bind K₂) := ⟨by rw [Measure.bind_apply MeasurableSet.univ hK₂.aemeasurable]; simp⟩
      rw [bind_bernoulliMixKernel μ hK₁ hK₂ hK₁p hK₂p w]
      have : IsFiniteMeasure (ENNReal.ofReal w • (Measure.dirac true).prod (μ.bind K₁)) := ⟨by simp⟩
      have : IsFiniteMeasure (ENNReal.ofReal (1 - w) • (Measure.dirac false).prod (μ.bind K₂)) := ⟨by simp⟩
      have hi1 : Integrable φ (ENNReal.ofReal w • (Measure.dirac true).prod (μ.bind K₁)) :=
        Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 p).1]; exact (hφ01 p).2)
      have hi2 : Integrable φ (ENNReal.ofReal (1 - w) • (Measure.dirac false).prod (μ.bind K₂)) :=
        Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 p).1]; exact (hφ01 p).2)
      rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal hw.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hw.2),
          smul_eq_mul, smul_eq_mul]
      have hip1 : Integrable φ ((Measure.dirac true).prod (μ.bind K₁)) :=
        Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 p).1]; exact (hφ01 p).2)
      have hip2 : Integrable φ ((Measure.dirac false).prod (μ.bind K₂)) :=
        Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 p).1]; exact (hφ01 p).2)
      rw [integral_prod _ hip1, integral_prod _ hip2, integral_dirac, integral_dirac]
      simp [φ]
    unfold tradeoffFn
    refine csInf_le ⟨0, ?_⟩ ⟨φ, hφm, hφ01, ?_, ?_⟩
    · rintro r ⟨ψ, hψm, hψ01, -, rfl⟩
      have hint : Integrable ψ (Q.bind (bernoulliMixKernel K₁ K₂ w)) :=
        Integrable.of_bound hψm.aestronglyMeasurable 1 (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hψ01 p).1]; exact (hψ01 p).2)
      have : ∫ p, ψ p ∂(Q.bind (bernoulliMixKernel K₁ K₂ w)) ≤ 1 := by
        calc _ ≤ ∫ _, (1 : ℝ) ∂(Q.bind (bernoulliMixKernel K₁ K₂ w)) :=
              integral_mono hint (integrable_const 1) fun p => (hψ01 p).2
          _ = 1 := by simp
      linarith
    · rw [hint_mix P]; nlinarith [hw.1, hw.2]
    · rw [hint_mix Q]; ring
  have hne1 : S₁.Nonempty :=
    ⟨1, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, by simpa using hα₁.1, by simp⟩
  have hne2 : S₂.Nonempty :=
    ⟨1, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, by simpa using hα₂.1, by simp⟩
  have hstep1 : ∀ r₁ ∈ S₁,
      tradeoffFn (P.bind (bernoulliMixKernel K₁ K₂ w)) (Q.bind (bernoulliMixKernel K₁ K₂ w))
          (w * α₁ + (1 - w) * α₂) ≤ w * r₁ + (1 - w) * tradeoffFn (P.bind K₂) (Q.bind K₂) α₂ := by
    intro r₁ hr₁
    rcases eq_or_lt_of_le (sub_nonneg.mpr hw.2) with h0 | hpos
    · obtain ⟨r₂, hr₂⟩ := hne2
      have := hpair r₁ hr₁ r₂ hr₂
      rw [← h0] at this ⊢; simpa using this
    · have hle : (tradeoffFn (P.bind (bernoulliMixKernel K₁ K₂ w)) (Q.bind (bernoulliMixKernel K₁ K₂ w))
            (w * α₁ + (1 - w) * α₂) - w * r₁) / (1 - w) ≤ sInf S₂ := by
        refine le_csInf hne2 fun r₂ hr₂ => ?_
        rw [div_le_iff₀ hpos]; linarith [hpair r₁ hr₁ r₂ hr₂]
      change _ ≤ w * r₁ + (1 - w) * sInf S₂
      have := (div_le_iff₀ hpos).mp hle; linarith
  rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
  · obtain ⟨r₁, hr₁⟩ := hne1
    have := hstep1 r₁ hr₁; simpa using this
  · have hle : (tradeoffFn (P.bind (bernoulliMixKernel K₁ K₂ w)) (Q.bind (bernoulliMixKernel K₁ K₂ w))
          (w * α₁ + (1 - w) * α₂) - (1 - w) * tradeoffFn (P.bind K₂) (Q.bind K₂) α₂) / w ≤
        sInf S₁ := by
      refine le_csInf hne1 fun r₁ hr₁ => ?_
      rw [div_le_iff₀ hw_pos]; linarith [hstep1 r₁ hr₁]
    change _ ≤ w * sInf S₁ + (1 - w) * tradeoffFn (P.bind K₂) (Q.bind K₂) α₂
    have := (div_le_iff₀ hw_pos).mp hle; linarith

/-- **Structural Bernoulli-Mixture Closure** of an observer class `O` (independent of `P` and `Q`):
for any `K₁, K₂ ∈ O` and `w ∈ [0, 1]`, `O` contains an observer `K ∈ O` whose output decodes via
some measurable map `dec : Z → Bool × Z` to the flagged Bernoulli mixture
`bernoulliMixKernel K₁ K₂ w` (i.e. `O_w(y) = (B, K_B(y))` encoded in `Z`).

*Note on output space cardinality:* Because each flagged mixture pairs an extra flag bit `Bool`
with `Z` and decodes back into the fixed space `Z`, for nonempty `Y` any nonempty structurally
closed class requires an infinite output space `Z` (in the paper the output space varies across
observers; here fixing a single infinite `Z`, such as `ℕ` in `isBernoulliMixtureClosed_nat_markov`,
suffices). -/
def IsBernoulliMixtureClosed {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (O : Set (Y → Measure Z)) : Prop :=
  ∀ K₁ ∈ O, ∀ K₂ ∈ O, ∀ w ∈ Icc (0 : ℝ) 1, ∃ K ∈ O, ∃ dec : Z → Bool × Z,
    Measurable dec ∧ ∀ y, (K y).map dec = bernoulliMixKernel K₁ K₂ w y

/-- Satisfiability witness for `IsBernoulliMixtureClosed`: the class of all Markov kernels into
`Z = ℕ` is structurally Bernoulli-mixture-closed (via `Equiv.boolProdNatEquivNat`). -/
theorem isBernoulliMixtureClosed_nat_markov {Y : Type*} [MeasurableSpace Y] :
    IsBernoulliMixtureClosed
      {K : Y → Measure ℕ | Measurable K ∧ ∀ y, IsProbabilityMeasure (K y)} := by
  intro K₁ h₁ K₂ h₂ w hw
  let e : Bool × ℕ ≃ ℕ := Equiv.boolProdNatEquivNat
  have he : Measurable e := Measurable.of_discrete
  refine ⟨fun y => (bernoulliMixKernel K₁ K₂ w y).map e,
    ⟨(Measure.measurable_map e he).comp (measurable_bernoulliMixKernel h₁.1 h₂.1 h₁.2 h₂.2 w),
      fun y => ?_⟩,
    e.symm, Measurable.of_discrete, fun y => ?_⟩
  · have := h₁.2 y; have := h₂.2 y
    have hprob : IsProbabilityMeasure (bernoulliMixKernel K₁ K₂ w y) := ⟨by
      simp [bernoulliMixKernel, ← ENNReal.ofReal_add hw.1 (sub_nonneg.2 hw.2)]⟩
    exact (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 hprob
  · rw [Measure.map_map Measurable.of_discrete he]; simp

/-- **Proposition 2(2) (`prop:app-reg`): Convexity, Monotonicity, and `α₀⁻¹`-Lipschitzness of
`T_O(P, Q)`** for any nonempty structurally Bernoulli-mixture-closed observer class `O`. -/
theorem observerTradeoff_convex_and_lipschitz {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (O : Set (Y → Measure Z)) (hO_ne : O.Nonempty)
    (hO_meas : ∀ K ∈ O, Measurable K)
    (hO_prob : ∀ K ∈ O, ∀ y, IsProbabilityMeasure (K y))
    (hO_mix : IsBernoulliMixtureClosed O) :
    IsValidTradeoff (observerTradeoff O P Q) ∧
    ∀ α₀ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc α₀ 1, ∀ y ∈ Icc α₀ 1,
      |observerTradeoff O P Q x - observerTradeoff O P Q y| ≤ α₀⁻¹ * |x - y| := by
  have hprob_bind : ∀ K ∈ O, ∀ (μ : Measure Y) [IsProbabilityMeasure μ],
      IsProbabilityMeasure (μ.bind K) := fun K hK μ _ => by
    have := hO_prob K hK
    exact ⟨by rw [Measure.bind_apply MeasurableSet.univ (hO_meas K hK).aemeasurable]; simp⟩
  have hne : ∀ α, { r : ℝ | ∃ K ∈ O, r = tradeoffFn (P.bind K) (Q.bind K) α }.Nonempty := by
    intro α
    obtain ⟨K, hK⟩ := hO_ne
    exact ⟨tradeoffFn (P.bind K) (Q.bind K) α, K, hK, rfl⟩
  have hbdd : ∀ α, 0 ≤ α →
      BddBelow { r : ℝ | ∃ K ∈ O, r = tradeoffFn (P.bind K) (Q.bind K) α } := by
    intro α hα
    refine ⟨0, ?_⟩
    rintro r ⟨K, hK, rfl⟩
    have := hprob_bind K hK Q
    exact tradeoffFn_nonneg (P.bind K) (Q.bind K) hα
  have hvalid : IsValidTradeoff (observerTradeoff O P Q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ h12
      unfold observerTradeoff
      refine le_csInf (hne t₁) ?_
      rintro r ⟨K, hK, rfl⟩
      have := hprob_bind K hK Q
      exact (csInf_le (hbdd t₂ ht₂.1) ⟨K, hK, rfl⟩).trans
        (tradeoffFn_antitone (P.bind K) (Q.bind K) ht₁.1 h12)
    · refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab => ?_⟩
      have hcomb : a * t₁ + b * t₂ ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 ht₁ ht₂ ha hb hab
      have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      have hpair : ∀ r₁ ∈ { r : ℝ | ∃ K ∈ O, r = tradeoffFn (P.bind K) (Q.bind K) t₁ },
          ∀ r₂ ∈ { r : ℝ | ∃ K ∈ O, r = tradeoffFn (P.bind K) (Q.bind K) t₂ },
          observerTradeoff O P Q (a * t₁ + (1 - a) * t₂) ≤ a * r₁ + (1 - a) * r₂ := by
        rintro r₁ ⟨K₁, hK₁, rfl⟩ r₂ ⟨K₂, hK₂, rfl⟩
        obtain ⟨K, hK, dec, hdec_m, hdec_eq⟩ := hO_mix K₁ hK₁ K₂ hK₂ a ha1
        have hmap_bind : ∀ (μ : Measure Y),
            (μ.bind K).map dec = μ.bind (bernoulliMixKernel K₁ K₂ a) := fun μ => by
          rw [Measure.map_bind (hO_meas K hK).aemeasurable hdec_m.aemeasurable]
          congr 1; funext y; exact hdec_eq y
        have : IsProbabilityMeasure (P.bind K) := hprob_bind K hK P
        have : IsProbabilityMeasure (Q.bind K) := hprob_bind K hK Q
        have hdp : tradeoffFn (P.bind K) (Q.bind K) (a * t₁ + (1 - a) * t₂) ≤
            tradeoffFn (P.bind (bernoulliMixKernel K₁ K₂ a)) (Q.bind (bernoulliMixKernel K₁ K₂ a))
              (a * t₁ + (1 - a) * t₂) := by
          rw [← hmap_bind P, ← hmap_bind Q]
          exact tradeoffFn_le_map (P.bind K) (Q.bind K) hdec_m hcomb.1
        have hmix := tradeoffFn_bernoulliMixKernel_le P Q (hO_meas K₁ hK₁) (hO_meas K₂ hK₂)
          (hO_prob K₁ hK₁) (hO_prob K₂ hK₂) ha1 ht₁ ht₂
        exact (csInf_le (hbdd _ hcomb.1) ⟨K, hK, rfl⟩).trans (hdp.trans hmix)
      have hstep1 : ∀ r₁ ∈ { r : ℝ | ∃ K ∈ O, r = tradeoffFn (P.bind K) (Q.bind K) t₁ },
          observerTradeoff O P Q (a * t₁ + (1 - a) * t₂) ≤
            a * r₁ + (1 - a) * observerTradeoff O P Q t₂ := by
        intro r₁ hr₁
        rcases eq_or_lt_of_le hb with h0 | hpos
        · obtain ⟨r₂, hr₂⟩ := hne t₂
          have := hpair r₁ hr₁ r₂ hr₂
          rw [← h0] at this ⊢
          simpa using this
        · have hle : (observerTradeoff O P Q (a * t₁ + (1 - a) * t₂) - a * r₁) / (1 - a) ≤
              observerTradeoff O P Q t₂ := by
            refine le_csInf (hne t₂) fun r₂ hr₂ => ?_
            rw [div_le_iff₀ hpos]
            linarith [hpair r₁ hr₁ r₂ hr₂]
          have := (div_le_iff₀ hpos).mp hle
          linarith
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · obtain ⟨r₁, hr₁⟩ := hne t₁
        have h := hstep1 r₁ hr₁
        simp only [zero_mul, zero_add, sub_zero, one_mul, smul_eq_mul] at h ⊢
        exact h
      · have hle : (observerTradeoff O P Q (a * t₁ + (1 - a) * t₂) -
            (1 - a) * observerTradeoff O P Q t₂) / a ≤ observerTradeoff O P Q t₁ := by
          refine le_csInf (hne t₁) fun r₁ hr₁ => ?_
          rw [div_le_iff₀ ha_pos]
          linarith [hstep1 r₁ hr₁]
        have := (div_le_iff₀ ha_pos).mp hle
        simp only [smul_eq_mul]
        linarith
    · intro t ht
      refine ⟨le_csInf (hne t) ?_, ?_⟩
      · rintro r ⟨K, hK, rfl⟩
        have := hprob_bind K hK Q
        exact tradeoffFn_nonneg (P.bind K) (Q.bind K) ht.1
      · obtain ⟨K, hK⟩ := hO_ne
        have := hprob_bind K hK P
        have := hprob_bind K hK Q
        exact (csInf_le (hbdd t ht.1) ⟨K, hK, rfl⟩).trans
          (tradeoffFn_le_one_sub (P.bind K) (Q.bind K) ht)
  refine ⟨hvalid, fun α₀ hα₀ x hx y hy => ?_⟩
  have hlip_le : ∀ u v : ℝ, u ∈ Icc α₀ 1 → v ∈ Icc α₀ 1 → u ≤ v →
      observerTradeoff O P Q u - observerTradeoff O P Q v ≤ α₀⁻¹ * (v - u) := by
    intro u v hu hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hu_pos : 0 < u := lt_of_lt_of_le hα₀.1 hu.1
      have hv_pos : 0 < v := lt_trans hu_pos hlt
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu_pos.le, hu.2⟩
      have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hv_pos.le, hv.2⟩
      have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hconv := hvalid.2.1.2 h01 hv01
        (div_nonneg (sub_nonneg.mpr huv) hv_pos.le) (div_nonneg hu_pos.le hv_pos.le)
        (by field_simp [hv_pos.ne']; ring)
      have hcomb : ((v - u) / v) • (0 : ℝ) + (u / v) • v = u := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        exact div_mul_cancel₀ u hv_pos.ne'
      rw [hcomb] at hconv
      simp only [smul_eq_mul] at hconv
      have hmul : v * observerTradeoff O P Q u ≤
          (v - u) * observerTradeoff O P Q 0 + u * observerTradeoff O P Q v := by
        have := mul_le_mul_of_nonneg_left hconv hv_pos.le
        field_simp [hv_pos.ne'] at this
        linarith
      have hdiff : u * (observerTradeoff O P Q u - observerTradeoff O P Q v) ≤
          (v - u) * (observerTradeoff O P Q 0 - observerTradeoff O P Q u) := by linarith
      have hg0 : observerTradeoff O P Q 0 ≤ 1 := validTradeoff_f_zero_le_one hvalid
      have hgu : 0 ≤ observerTradeoff O P Q u := validTradeoff_f_nonneg hvalid hu01
      have hle1 : u * (observerTradeoff O P Q u - observerTradeoff O P Q v) ≤ v - u := by nlinarith
      have hle_α0 : α₀ * (observerTradeoff O P Q u - observerTradeoff O P Q v) ≤ v - u := by
        have hnn : 0 ≤ observerTradeoff O P Q u - observerTradeoff O P Q v :=
          sub_nonneg.mpr (hvalid.1 hu01 hv01 huv)
        nlinarith [hu.1]
      calc observerTradeoff O P Q u - observerTradeoff O P Q v
          = α₀⁻¹ * (α₀ * (observerTradeoff O P Q u - observerTradeoff O P Q v)) := by
            field_simp [hα₀.1.ne']
        _ ≤ α₀⁻¹ * (v - u) := mul_le_mul_of_nonneg_left hle_α0 (inv_nonneg.mpr hα₀.1.le)
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans hα₀.1.le hx.1, hx.2⟩
  have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨le_trans hα₀.1.le hy.1, hy.2⟩
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (hvalid.1 hx01 hy01 hxy)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hlip_le x y hx hy hxy
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hvalid.1 hy01 hx01 hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hlip_le y x hy hx hyx

end ModulusAndBinaryObservers

/-!
## Section 2: Canonical Pair `(P_f, Q_f)`, Exact Representation `T(P_f, Q_f) = f`, and Tensor Product
-/

section CanonicalPairAndTensor

/-- The identity (perfect privacy) tradeoff function `id(t) = 1 - t`. -/
def idTradeoff (t : ℝ) : ℝ := 1 - t

theorem isContinuousTradeoff_id : IsContinuousTradeoff idTradeoff := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x _ y _ hxy; simp only [idTradeoff]; linarith
  · refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [idTradeoff, smul_eq_mul]
    have : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by linear_combination -hab
    linarith
  · intro t ht; exact ⟨by simp only [idTradeoff]; linarith [ht.2], le_rfl⟩
  · exact (continuous_const.sub continuous_id).continuousOn

/-- Stieltjes CDF realizing a continuous valid tradeoff function `f` on `[0, 1]`:
`F_f(x) = 0` for `x < 0`, `1 - f(x)` for `x ∈ [0, 1]`, and `1` for `x > 1`.
Note that `F_f(0) = 1 - f(0)` places an atom of mass `1 - f(0)` at `0`, matching Eq. (2) of
Paper 3 (`Q_f([0, a]) = 1 - f(a)` for all `a ∈ [0, 1]`). -/
noncomputable def canonicalStieltjes (f : ℝ → ℝ) (hf : IsContinuousTradeoff f) :
    StieltjesFunction ℝ where
  toFun x := if x < 0 then 0 else if x ≤ 1 then 1 - f x else 1
  mono' := by
    intro x y hxy
    by_cases hx0 : x < 0
    · simp only [hx0, ↓reduceIte]
      by_cases hy0 : y < 0
      · simp [hy0]
      · simp only [hy0, ↓reduceIte]
        by_cases hy1 : y ≤ 1
        · simp only [hy1, ↓reduceIte]
          have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hy0, hy1⟩
          linarith [validTradeoff_f_le_one hf.1 hy_mem]
        · simp [hy1]
    · simp only [hx0, ↓reduceIte]
      have hy0 : ¬ y < 0 := not_lt.mpr (le_trans (not_lt.mp hx0) hxy)
      simp only [hy0, ↓reduceIte]
      by_cases hx1 : x ≤ 1
      · simp only [hx1, ↓reduceIte]
        have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hx0, hx1⟩
        by_cases hy1 : y ≤ 1
        · simp only [hy1, ↓reduceIte]
          have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hy0, hy1⟩
          linarith [hf.1.1 hx_mem hy_mem hxy]
        · simp only [hy1, ↓reduceIte]
          linarith [validTradeoff_f_nonneg hf.1 hx_mem]
      · have hy1 : ¬ y ≤ 1 := not_le.mpr (lt_of_lt_of_le (not_le.mp hx1) hxy)
        simp [hx1, hy1]
  right_continuous' := by
    intro x
    by_cases hx0 : x < 0
    · have hev : (fun y => if y < 0 then (0 : ℝ) else if y ≤ 1 then 1 - f y else 1) =ᶠ[𝓝[Ici x] x]
          fun _ => (0 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx0)] with y hy
        simp [Set.mem_Iio.mp hy]
      exact (continuousWithinAt_const).congr_of_eventuallyEq hev (by simp [hx0])
    · by_cases hx1 : x < 1
      · have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hx0, hx1.le⟩
        have hc : ContinuousWithinAt (fun y => 1 - f y) (Icc (0 : ℝ) 1) x :=
          continuousWithinAt_const.sub (hf.2 x hx_mem)
        have hc_sub : ContinuousWithinAt (fun y => 1 - f y) (Ico x 1) x :=
          hc.mono fun y hy => ⟨le_trans (not_lt.mp hx0) hy.1, hy.2.le⟩
        have hmem_nhds : Ico x 1 ∈ 𝓝[Ici x] x := by
          have h1 : Ici x ∈ 𝓝[Ici x] x := self_mem_nhdsWithin
          have h2 : Iio 1 ∈ 𝓝[Ici x] x := nhdsWithin_le_nhds (Iio_mem_nhds hx1)
          exact Filter.mem_of_superset (Filter.inter_mem h1 h2) fun y ⟨hy1, hy2⟩ => ⟨hy1, hy2⟩
        have hc_ici : ContinuousWithinAt (fun y => 1 - f y) (Ici x) x :=
          (continuousWithinAt_inter' hmem_nhds).mp (hc_sub.mono fun y hy => hy.2)
        have hev : (fun y => if y < 0 then (0 : ℝ) else if y ≤ 1 then 1 - f y else 1) =ᶠ[𝓝[Ici x] x]
            fun y => 1 - f y := by
          filter_upwards [hmem_nhds] with y hy
          have hy0 : ¬ y < 0 := not_lt.mpr (le_trans (not_lt.mp hx0) hy.1)
          simp [hy0, hy.2.le]
        exact hc_ici.congr_of_eventuallyEq hev (by simp [hx0, hx1.le])
      · have hx_ge1 : 1 ≤ x := not_lt.mp hx1
        have hev : (fun y => if y < 0 then (0 : ℝ) else if y ≤ 1 then 1 - f y else 1) =ᶠ[𝓝[Ici x] x]
            fun _ => (1 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hy_ge1 : 1 ≤ y := le_trans hx_ge1 hy
          have hy0 : ¬ y < 0 := not_lt.mpr (by linarith)
          by_cases hy1 : y ≤ 1
          · have hyeq : y = 1 := le_antisymm hy1 hy_ge1
            simp [hyeq, validTradeoff_f_one_eq_zero hf.1]
          · simp [hy0, hy1]
        have hx_val : (if x < 0 then (0 : ℝ) else if x ≤ 1 then 1 - f x else 1) = 1 := by
          by_cases hle : x ≤ 1
          · have hxeq : x = 1 := le_antisymm hle hx_ge1
            simp [hxeq, validTradeoff_f_one_eq_zero hf.1]
          · simp [hx0, hle]
        exact (continuousWithinAt_const).congr_of_eventuallyEq hev hx_val

lemma canonicalStieltjes_apply_of_neg {f : ℝ → ℝ} (hf : IsContinuousTradeoff f) {x : ℝ}
    (hx : x < 0) : canonicalStieltjes f hf x = 0 := by
  change (if x < 0 then 0 else if x ≤ 1 then 1 - f x else 1) = 0
  simp [hx]

lemma canonicalStieltjes_apply_of_mem_Icc {f : ℝ → ℝ} (hf : IsContinuousTradeoff f) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : canonicalStieltjes f hf x = 1 - f x := by
  change (if x < 0 then 0 else if x ≤ 1 then 1 - f x else 1) = 1 - f x
  simp [not_lt.mpr hx.1, hx.2]

lemma canonicalStieltjes_apply_of_gt_one {f : ℝ → ℝ} (hf : IsContinuousTradeoff f) {x : ℝ}
    (hx : 1 < x) : canonicalStieltjes f hf x = 1 := by
  have hx0 : ¬ x < 0 := not_lt.mpr (by linarith)
  change (if x < 0 then 0 else if x ≤ 1 then 1 - f x else 1) = 1
  simp [hx0, not_le.mpr hx]

lemma canonicalStieltjes_tendsto_atBot {f : ℝ → ℝ} (hf : IsContinuousTradeoff f) :
    Tendsto (canonicalStieltjes f hf) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Iio_mem_atBot (0 : ℝ)] with x hx
  exact (canonicalStieltjes_apply_of_neg hf hx).symm

lemma canonicalStieltjes_tendsto_atTop {f : ℝ → ℝ} (hf : IsContinuousTradeoff f) :
    Tendsto (canonicalStieltjes f hf) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioi_mem_atTop (1 : ℝ)] with x hx
  exact (canonicalStieltjes_apply_of_gt_one hf hx).symm

/-- Canonical alternative measure `Q_f` on `ℝ` (supported on `[0, 1]`) with closed-interval CDF
`Q_f((-∞, a]) = 1 - f(a)` for all `a ∈ [0, 1]`. -/
noncomputable def canonicalQ (f : ℝ → ℝ) (hf : IsContinuousTradeoff f) : Measure ℝ :=
  (canonicalStieltjes f hf).measure

/-- Canonical null measure `P_f = Unif([0, 1])` on `ℝ`, realized as `canonicalQ idTradeoff`. -/
noncomputable def canonicalP : Measure ℝ :=
  canonicalQ idTradeoff isContinuousTradeoff_id

instance instIsProbabilityMeasureCanonicalQ (f : ℝ → ℝ) (hf : IsContinuousTradeoff f) :
    IsProbabilityMeasure (canonicalQ f hf) :=
  (canonicalStieltjes f hf).isProbabilityMeasure
    (canonicalStieltjes_tendsto_atBot hf) (canonicalStieltjes_tendsto_atTop hf)

instance instIsProbabilityMeasureCanonicalP : IsProbabilityMeasure canonicalP :=
  instIsProbabilityMeasureCanonicalQ idTradeoff isContinuousTradeoff_id

/-- **Eq. (2) of Paper 3**: For every `a ∈ [0, 1]`, `Q_f((-∞, a]) = 1 - f(a)` (valid even at
`a = 0`, where `Q_f({0}) = 1 - f(0)`). -/
theorem canonicalQ_Iic (f : ℝ → ℝ) (hf : IsContinuousTradeoff f) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    canonicalQ f hf (Iic a) = ENNReal.ofReal (1 - f a) := by
  unfold canonicalQ
  rw [(canonicalStieltjes f hf).measure_Iic (canonicalStieltjes_tendsto_atBot hf) a,
      sub_zero, canonicalStieltjes_apply_of_mem_Icc hf ha]

/-- For every `a ∈ [0, 1]`, `P_f((-∞, a]) = a`. -/
theorem canonicalP_Iic {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    canonicalP (Iic a) = ENNReal.ofReal a := by
  unfold canonicalP
  rw [canonicalQ_Iic idTradeoff isContinuousTradeoff_id ha]
  simp [idTradeoff]

/-- `canonicalP` coincides identically with `Unif([0, 1]) = volume.restrict (Icc 0 1)`. -/
theorem canonicalP_eq_volume_restrict_Icc :
    canonicalP = volume.restrict (Icc (0 : ℝ) 1) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.restrict_apply measurableSet_Iic]
  unfold canonicalP canonicalQ
  rw [(canonicalStieltjes idTradeoff isContinuousTradeoff_id).measure_Iic
        (canonicalStieltjes_tendsto_atBot isContinuousTradeoff_id) x, sub_zero]
  by_cases hx0 : x < 0
  · rw [canonicalStieltjes_apply_of_neg isContinuousTradeoff_id hx0, ENNReal.ofReal_zero]
    have hemp : Iic x ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, _⟩; linarith
    rw [hemp, measure_empty]
  · by_cases hx1 : x ≤ 1
    · have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hx0, hx1⟩
      rw [canonicalStieltjes_apply_of_mem_Icc isContinuousTradeoff_id hx_mem]
      simp only [idTradeoff, sub_sub_cancel]
      have hinter : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 x := by
        ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hx1⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero]
    · rw [canonicalStieltjes_apply_of_gt_one isContinuousTradeoff_id (not_le.mp hx1), ENNReal.ofReal_one]
      have hinter : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
        ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.2.trans (not_le.mp hx1).le, h⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

lemma integral_indicator_Iic_canonicalQ (f : ℝ → ℝ) (hf : IsContinuousTradeoff f) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ u, (Iic a).indicator (fun _ => (1 : ℝ)) u ∂(canonicalQ f hf) = 1 - f a := by
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, canonicalQ_Iic f hf ha,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (validTradeoff_f_le_one hf.1 ha))]

lemma integral_indicator_Iic_canonicalP {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ u, (Iic a).indicator (fun _ => (1 : ℝ)) u ∂canonicalP = a := by
  have h := integral_indicator_Iic_canonicalQ idTradeoff isContinuousTradeoff_id ha
  simpa [canonicalP, idTradeoff] using h

/-- Supporting subgradient slope of a convex antitone function `f` at an interior point
`α ∈ (0, 1)`: there exists `λ ≥ 0` such that on `[0, α]`, `f(u) - f(v) ≥ λ(v - u)` whenever
`0 ≤ u ≤ v ≤ α`, and on `[α, 1]`, `f(u) - f(v) ≤ λ(v - u)` whenever `α ≤ u ≤ v ≤ 1`. -/
private lemma exists_secant_separator {f : ℝ → ℝ} (hf : IsValidTradeoff f) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ l : ℝ, 0 ≤ l ∧
      (∀ u v, 0 ≤ u → u ≤ v → v ≤ α → l * (v - u) ≤ f u - f v) ∧
      (∀ u v, α ≤ u → u ≤ v → v ≤ 1 → f u - f v ≤ l * (v - u)) := by
  -- Use the secant-slope supremum over `[0, α)`: `c = sSup { (f x - f α)/(x - α) | 0 ≤ x < α }`.
  let S : Set ℝ := { s | ∃ x ∈ Ico (0 : ℝ) α, s = (f x - f α) / (x - α) }
  have hS_ne : S.Nonempty := ⟨(f 0 - f α) / (0 - α), 0, ⟨le_rfl, hα0⟩, rfl⟩
  have hslope_le : ∀ x ∈ Ico (0 : ℝ) α, ∀ y ∈ Ioc α (1 : ℝ),
      (f x - f α) / (x - α) ≤ (f y - f α) / (y - α) := by
    intro x hx y hy
    have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, le_trans hx.2.le hα1.le⟩
    have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨le_trans hα0.le hy.1.le, hy.2⟩
    have hxy_pos : 0 < y - x := by linarith [hx.2, hy.1]
    have hαx_pos : 0 < α - x := by linarith [hx.2]
    have hyα_pos : 0 < y - α := by linarith [hy.1]
    have hc := hf.2.1.2 hx_mem hy_mem
      (div_nonneg hyα_pos.le hxy_pos.le) (div_nonneg hαx_pos.le hxy_pos.le)
      (by field_simp [hxy_pos.ne']; ring)
    have hcomb : ((y - α) / (y - x)) • x + ((α - x) / (y - x)) • y = α := by
      simp only [smul_eq_mul]
      field_simp [hxy_pos.ne']
      ring
    rw [hcomb] at hc
    simp only [smul_eq_mul] at hc
    have hmul : (y - x) * f α ≤ (y - α) * f x + (α - x) * f y := by
      have := mul_le_mul_of_nonneg_left hc hxy_pos.le
      field_simp [hxy_pos.ne'] at this
      linarith
    have hcross : (y - α) * (f α - f x) ≤ (α - x) * (f y - f α) := by linarith
    rw [show (f x - f α) / (x - α) = (f α - f x) / (α - x) by
      have h1 : x - α = -(α - x) := by ring
      have h2 : f x - f α = -(f α - f x) := by ring
      rw [h1, h2, neg_div_neg_eq]]
    rw [div_le_div_iff₀ hαx_pos hyα_pos]
    linarith
  have hS_bdd : BddAbove S := by
    refine ⟨(f 1 - f α) / (1 - α), ?_⟩
    rintro s ⟨x, hx, rfl⟩
    exact hslope_le x hx 1 ⟨hα1, le_rfl⟩
  let c : ℝ := sSup S
  have hc_nonpos : c ≤ 0 := by
    refine csSup_le hS_ne ?_
    rintro s ⟨x, hx, rfl⟩
    have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, le_trans hx.2.le hα1.le⟩
    have hα_mem : α ∈ Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
    have hfx : f α ≤ f x := hf.1 hx_mem hα_mem hx.2.le
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hfx) (by linarith [hx.2])
  have hc_ge : ∀ x ∈ Ico (0 : ℝ) α, (f x - f α) / (x - α) ≤ c := fun x hx =>
    le_csSup hS_bdd ⟨x, hx, rfl⟩
  have hc_le : ∀ y ∈ Ioc α (1 : ℝ), c ≤ (f y - f α) / (y - α) := fun y hy =>
    csSup_le hS_ne (by rintro s ⟨x, hx, rfl⟩; exact hslope_le x hx y hy)
  -- Helper: secant monotonicity for convex functions on `[0, 1]`:
  -- for `0 ≤ a < b ≤ d ≤ 1`, `(f b - f a)/(b - a) ≤ (f d - f b)/(d - b)` (when `b < d`)
  -- and `(f b - f a)/(b - a) ≤ (f d - f a)/(d - a)`.
  have hsec_left : ∀ u v, 0 ≤ u → u < v → v ≤ α → (f v - f u) / (v - u) ≤ c := by
    intro u v hu huv hvα
    rcases eq_or_lt_of_le hvα with rfl | hv_lt
    · have := hc_ge u ⟨hu, huv⟩
      have hrewrite : (f u - f v) / (u - v) = (f v - f u) / (v - u) := by
        rw [show u - v = -(v - u) by ring, show f u - f v = -(f v - f u) by ring, neg_div_neg_eq]
      linarith
    · have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu, le_trans huv.le (le_trans hvα hα1.le)⟩
      have hα_mem : α ∈ Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
      have hαu_pos : 0 < α - u := by linarith
      have hvu_pos : 0 < v - u := by linarith
      have hαv_pos : 0 < α - v := by linarith
      have hcv := hf.2.1.2 hu_mem hα_mem
        (div_nonneg hαv_pos.le hαu_pos.le) (div_nonneg hvu_pos.le hαu_pos.le)
        (by field_simp [hαu_pos.ne']; ring)
      have hcomb : ((α - v) / (α - u)) • u + ((v - u) / (α - u)) • α = v := by
        simp only [smul_eq_mul]; field_simp [hαu_pos.ne']; ring
      rw [hcomb] at hcv
      simp only [smul_eq_mul] at hcv
      have hmul : (α - u) * f v ≤ (α - v) * f u + (v - u) * f α := by
        have := mul_le_mul_of_nonneg_left hcv hαu_pos.le
        field_simp [hαu_pos.ne'] at this
        linarith
      have hsec1 : (f v - f u) / (v - u) ≤ (f α - f v) / (α - v) := by
        rw [div_le_div_iff₀ hvu_pos hαv_pos]; linarith
      have hv_ge := hc_ge v ⟨le_trans hu huv.le, hv_lt⟩
      have hrewrite : (f v - f α) / (v - α) = (f α - f v) / (α - v) := by
        rw [show v - α = -(α - v) by ring, show f v - f α = -(f α - f v) by ring, neg_div_neg_eq]
      linarith
  have hsec_right : ∀ u v, α ≤ u → u < v → v ≤ 1 → c ≤ (f v - f u) / (v - u) := by
    intro u v hαu huv hv1
    rcases eq_or_lt_of_le hαu with rfl | hu_gt
    · exact hc_le v ⟨huv, hv1⟩
    · have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨le_trans hα0.le (le_trans hαu huv.le), hv1⟩
      have hα_mem : α ∈ Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
      have hvα_pos : 0 < v - α := by linarith
      have huα_pos : 0 < u - α := by linarith
      have hvu_pos : 0 < v - u := by linarith
      have hcu := hf.2.1.2 hα_mem hv_mem
        (div_nonneg hvu_pos.le hvα_pos.le) (div_nonneg huα_pos.le hvα_pos.le)
        (by field_simp [hvα_pos.ne']; ring)
      have hcomb : ((v - u) / (v - α)) • α + ((u - α) / (v - α)) • v = u := by
        simp only [smul_eq_mul]; field_simp [hvα_pos.ne']; ring
      rw [hcomb] at hcu
      simp only [smul_eq_mul] at hcu
      have hmul : (v - α) * f u ≤ (v - u) * f α + (u - α) * f v := by
        have := mul_le_mul_of_nonneg_left hcu hvα_pos.le
        field_simp [hvα_pos.ne'] at this
        linarith
      have hsec1 : (f u - f α) / (u - α) ≤ (f v - f u) / (v - u) := by
        rw [div_le_div_iff₀ huα_pos hvu_pos]; linarith
      have hu_le := hc_le u ⟨hu_gt, le_trans huv.le hv1⟩
      linarith
  refine ⟨-c, by linarith, ?_, ?_⟩
  · intro u v hu huv hvα
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have h := hsec_left u v hu hlt hvα
      have hpos : 0 < v - u := sub_pos.mpr hlt
      rw [div_le_iff₀ hpos] at h
      linarith
  · intro u v hαu huv hv1
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have h := hsec_right u v hαu hlt hv1
      have hpos : 0 < v - u := sub_pos.mpr hlt
      rw [le_div_iff₀ hpos] at h
      linarith

/-- **Dong–Roth–Su Proposition 2.2 / Paper 3 Eq. (2): Exact Canonical-Pair Representation**.
For every continuous valid tradeoff function `f`, the canonical pair `(canonicalP, canonicalQ f hf)`
realizes `f` identically on `[0, 1]`: `T(P_f, Q_f)(α) = f(α)`. -/
theorem tradeoffFn_canonicalPair (f : ℝ → ℝ) (hf : IsContinuousTradeoff f) :
    ∀ α ∈ Icc (0 : ℝ) 1, tradeoffFn canonicalP (canonicalQ f hf) α = f α := by
  -- First prove the interior lower bound `f α ≤ T(P_f, Q_f)(α)` for `α ∈ (0, 1)`.
  have hlower_open : ∀ α ∈ Ioo (0 : ℝ) 1, f α ≤ tradeoffFn canonicalP (canonicalQ f hf) α := by
    intro α hα
    obtain ⟨l, hl0, hl_left, hl_right⟩ := exists_secant_separator hf.1 hα.1 hα.2
    let F := canonicalStieltjes f hf
    let G := canonicalStieltjes idTradeoff isContinuousTradeoff_id
    -- Helper: Stieltjes increments of `F` vs `l * G` on `Iic α` and `Ioi α`.
    have hF_minus_lG_mono : ∀ x y, x ≤ y → y ≤ α →
        l * (G y - G x) ≤ F y - F x := by
      intro x y hxy hyα
      by_cases hy0 : y < 0
      · have hx0 : x < 0 := lt_of_le_of_lt hxy hy0
        simp [F, G, canonicalStieltjes_apply_of_neg, hx0, hy0]
      · have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hy0, le_trans hyα hα.2.le⟩
        by_cases hx0 : x < 0
        · rw [canonicalStieltjes_apply_of_neg hf hx0,
              canonicalStieltjes_apply_of_neg isContinuousTradeoff_id hx0,
              canonicalStieltjes_apply_of_mem_Icc hf hy_mem,
              canonicalStieltjes_apply_of_mem_Icc isContinuousTradeoff_id hy_mem]
          simp only [idTradeoff, sub_zero, sub_sub_cancel]
          have hstep := hl_left 0 y le_rfl (not_lt.mp hy0) hyα
          have hf0 : f 0 ≤ 1 := validTradeoff_f_zero_le_one hf.1
          linarith
        · have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hx0, le_trans (le_trans hxy hyα) hα.2.le⟩
          rw [canonicalStieltjes_apply_of_mem_Icc hf hx_mem,
              canonicalStieltjes_apply_of_mem_Icc hf hy_mem,
              canonicalStieltjes_apply_of_mem_Icc isContinuousTradeoff_id hx_mem,
              canonicalStieltjes_apply_of_mem_Icc isContinuousTradeoff_id hy_mem]
          simp only [idTradeoff, sub_sub_cancel]
          have hstep := hl_left x y (not_lt.mp hx0) hxy hyα
          linarith
    have hlG_minus_F_mono : ∀ x y, α ≤ x → x ≤ y →
        F y - F x ≤ l * (G y - G x) := by
      intro x y hαx hxy
      have hx0 : 0 ≤ x := le_trans hα.1.le hαx
      have hy0 : 0 ≤ y := le_trans hx0 hxy
      by_cases hx1 : x ≤ 1
      · have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hx1⟩
        by_cases hy1 : y ≤ 1
        · have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hy0, hy1⟩
          rw [canonicalStieltjes_apply_of_mem_Icc hf hx_mem,
              canonicalStieltjes_apply_of_mem_Icc hf hy_mem,
              canonicalStieltjes_apply_of_mem_Icc isContinuousTradeoff_id hx_mem,
              canonicalStieltjes_apply_of_mem_Icc isContinuousTradeoff_id hy_mem]
          simp only [idTradeoff, sub_sub_cancel]
          have hstep := hl_right x y hαx hxy hy1
          linarith
        · have hygt : 1 < y := not_le.mp hy1
          rw [canonicalStieltjes_apply_of_mem_Icc hf hx_mem,
              canonicalStieltjes_apply_of_gt_one hf hygt,
              canonicalStieltjes_apply_of_mem_Icc isContinuousTradeoff_id hx_mem,
              canonicalStieltjes_apply_of_gt_one isContinuousTradeoff_id hygt]
          simp only [idTradeoff, sub_sub_cancel]
          have hstep := hl_right x 1 hαx hx1 le_rfl
          rw [validTradeoff_f_one_eq_zero hf.1] at hstep
          linarith
      · have hxgt : 1 < x := not_le.mp hx1
        have hygt : 1 < y := lt_of_lt_of_le hxgt hxy
        rw [canonicalStieltjes_apply_of_gt_one hf hxgt,
            canonicalStieltjes_apply_of_gt_one hf hygt,
            canonicalStieltjes_apply_of_gt_one isContinuousTradeoff_id hxgt,
            canonicalStieltjes_apply_of_gt_one isContinuousTradeoff_id hygt]
        simp
    -- Construct Stieltjes functions `H₁` on `Iic α` (`F - l*G`) and `H₂` on `Ioi α` (`l*G - F`).
    let H₁ : StieltjesFunction ℝ := {
      toFun := fun x => F (min x α) - l * G (min x α)
      mono' := by
        intro x y hxy
        have h := hF_minus_lG_mono (min x α) (min y α) (min_le_min_right α hxy) (min_le_right y α)
        linarith
      right_continuous' := by
        intro x
        have hmin_rc : ContinuousWithinAt (fun y : ℝ => min y α) (Ici x) x :=
          (continuous_id.min continuous_const).continuousWithinAt
        have hmaps : MapsTo (fun y : ℝ => min y α) (Ici x) (Ici (min x α)) :=
          fun y hy => min_le_min_right α hy
        have h1 : ContinuousWithinAt (fun y => F (min y α)) (Ici x) x :=
          (F.right_continuous (min x α)).comp (f := fun y : ℝ => min y α) hmin_rc hmaps
        have h2 : ContinuousWithinAt (fun y => G (min y α)) (Ici x) x :=
          (G.right_continuous (min x α)).comp (f := fun y : ℝ => min y α) hmin_rc hmaps
        exact h1.sub (continuousWithinAt_const.mul h2)
    }
    let H₂ : StieltjesFunction ℝ := {
      toFun := fun x => l * G (max x α) - F (max x α)
      mono' := by
        intro x y hxy
        have h := hlG_minus_F_mono (max x α) (max y α) (le_max_right x α) (max_le_max_right α hxy)
        linarith
      right_continuous' := by
        intro x
        have hmax_rc : ContinuousWithinAt (fun y : ℝ => max y α) (Ici x) x :=
          (continuous_id.max continuous_const).continuousWithinAt
        have hmaps : MapsTo (fun y : ℝ => max y α) (Ici x) (Ici (max x α)) :=
          fun y hy => max_le_max_right α hy
        have h1 : ContinuousWithinAt (fun y => G (max y α)) (Ici x) x :=
          (G.right_continuous (max x α)).comp (f := fun y : ℝ => max y α) hmax_rc hmaps
        have h2 : ContinuousWithinAt (fun y => F (max y α)) (Ici x) x :=
          (F.right_continuous (max x α)).comp (f := fun y : ℝ => max y α) hmax_rc hmaps
        exact (continuousWithinAt_const.mul h1).sub h2
    }
    have hH₁_bot : Tendsto H₁ atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_atBot (0 : ℝ)] with x hx
      have hmin : min x α = x := min_eq_left (le_trans hx.le hα.1.le)
      change (0 : ℝ) = F (min x α) - l * G (min x α)
      rw [hmin, canonicalStieltjes_apply_of_neg hf hx,
          canonicalStieltjes_apply_of_neg isContinuousTradeoff_id hx]
      ring
    have hH₁_top : Tendsto H₁ atTop (𝓝 (F α - l * G α)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ici_mem_atTop α] with x hx
      change F α - l * G α = F (min x α) - l * G (min x α)
      rw [min_eq_right hx]
    have hH₂_bot : Tendsto H₂ atBot (𝓝 (l * G α - F α)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iic_mem_atBot α] with x hx
      change l * G α - F α = l * G (max x α) - F (max x α)
      rw [max_eq_right hx]
    have hH₂_top : Tendsto H₂ atTop (𝓝 (l * 1 - 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_atTop (1 : ℝ)] with x hx
      have hmax : max x α = x := max_eq_left (le_trans hα.2.le hx.le)
      change l * 1 - 1 = l * G (max x α) - F (max x α)
      rw [hmax, canonicalStieltjes_apply_of_gt_one hf hx,
          canonicalStieltjes_apply_of_gt_one isContinuousTradeoff_id hx]
    have : IsFiniteMeasure H₁.measure := H₁.isFiniteMeasure hH₁_bot hH₁_top
    have : IsFiniteMeasure H₂.measure := H₂.isFiniteMeasure hH₂_bot hH₂_top
    -- Measure domination on `Iic α` and `Ioi α` via `Measure.ext_of_Iic`.
    have hdom_left : ENNReal.ofReal l • canonicalP.restrict (Iic α) ≤
        (canonicalQ f hf).restrict (Iic α) := by
      have heq : (canonicalQ f hf).restrict (Iic α) =
          H₁.measure + ENNReal.ofReal l • canonicalP.restrict (Iic α) := by
        refine Measure.ext_of_Iic _ _ fun x => ?_
        simp only [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic, add_apply, smul_apply,
          smul_eq_mul]
        rw [H₁.measure_Iic hH₁_bot x, sub_zero]
        change F.measure (Iic (min x α)) =
          ENNReal.ofReal (F (min x α) - l * G (min x α)) +
            ENNReal.ofReal l * G.measure (Iic (min x α))
        rw [F.measure_Iic (canonicalStieltjes_tendsto_atBot hf),
            G.measure_Iic (canonicalStieltjes_tendsto_atBot isContinuousTradeoff_id),
            sub_zero, sub_zero]
        have hGnn : 0 ≤ G (min x α) := by
          have := G.mono (show min x α ≥ min (-1) (min x α) by exact min_le_right _ _)
          by_cases hm : min x α < 0
          · rw [canonicalStieltjes_apply_of_neg isContinuousTradeoff_id hm]
          · by_cases hm1 : min x α ≤ 1
            · rw [canonicalStieltjes_apply_of_mem_Icc isContinuousTradeoff_id ⟨not_lt.mp hm, hm1⟩]
              simp only [idTradeoff]; linarith [not_lt.mp hm]
            · rw [canonicalStieltjes_apply_of_gt_one isContinuousTradeoff_id (not_le.mp hm1)]
              exact zero_le_one
        have hH1nn : 0 ≤ F (min x α) - l * G (min x α) := by
          have hbot := hF_minus_lG_mono (min (-1) (min x α)) (min x α) (min_le_right _ _)
            (min_le_right x α)
          have hneg : min (-1) (min x α) < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          rw [canonicalStieltjes_apply_of_neg hf hneg,
              canonicalStieltjes_apply_of_neg isContinuousTradeoff_id hneg] at hbot
          linarith
        rw [← ENNReal.ofReal_mul hl0, ← ENNReal.ofReal_add hH1nn (mul_nonneg hl0 hGnn)]
        ring_nf
      rw [heq]
      exact Measure.le_add_left le_rfl
    have hdom_right : (canonicalQ f hf).restrict (Ioi α) ≤
        ENNReal.ofReal l • canonicalP.restrict (Ioi α) := by
      have : IsFiniteMeasure (ENNReal.ofReal l • canonicalP.restrict (Ioi α)) :=
        ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)]⟩
      have heq : ENNReal.ofReal l • canonicalP.restrict (Ioi α) =
          H₂.measure + (canonicalQ f hf).restrict (Ioi α) := by
        refine Measure.ext_of_Iic _ _ fun x => ?_
        simp only [Measure.restrict_apply measurableSet_Iic, add_apply, smul_apply, smul_eq_mul]
        rw [H₂.measure_Iic hH₂_bot x]
        by_cases hxα : x ≤ α
        · have hemp : Iic x ∩ Ioi α = ∅ := by
            ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false]
            intro ⟨h1, h2⟩; linarith
          rw [hemp, measure_empty, measure_empty, mul_zero, add_zero]
          change 0 = ENNReal.ofReal (l * G (max x α) - F (max x α) - (l * G α - F α))
          rw [max_eq_right hxα, sub_self, ENNReal.ofReal_zero]
        · have hαx : α < x := not_le.mp hxα
          have hioc : Iic x ∩ Ioi α = Ioc α x := by
            ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Ioc]; tauto
          rw [hioc]
          change ENNReal.ofReal l * G.measure (Ioc α x) =
            ENNReal.ofReal (l * G (max x α) - F (max x α) - (l * G α - F α)) +
              F.measure (Ioc α x)
          rw [max_eq_left hαx.le, G.measure_Ioc α x, F.measure_Ioc α x]
          have hFnn : 0 ≤ F x - F α := sub_nonneg.mpr (F.mono hαx.le)
          have hH2nn : 0 ≤ l * G x - F x - (l * G α - F α) := by
            have := hlG_minus_F_mono α x le_rfl hαx.le
            linarith
          rw [← ENNReal.ofReal_mul hl0, ← ENNReal.ofReal_add hH2nn hFnn]
          ring_nf
      rw [heq]
      exact Measure.le_add_left le_rfl
    -- Now prove `f α ≤ 1 - ∫ φ dQ_f` for any measurable `φ : ℝ → [0, 1]` with `∫ φ dP_f ≤ α`.
    unfold tradeoffFn
    refine le_csInf ?_ ?_
    · exact ⟨1, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩,
        by simpa using hα.1.le, by simp⟩
    rintro r ⟨φ, hφm, hφ01, hφP, rfl⟩
    have hα_mem : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
    have hint_P : Integrable φ canonicalP :=
      Integrable.of_bound hφm.aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]; exact (hφ01 x).2)
    have hint_Q : Integrable φ (canonicalQ f hf) :=
      Integrable.of_bound hφm.aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]; exact (hφ01 x).2)
    -- Split `∫ (1 - φ) dQ_f` and `∫ φ dQ_f` along `Iic α` and `Ioi α` using `lintegral`.
    have hleft_ineq : l * (∫ u in Iic α, (1 - φ u) ∂canonicalP) ≤
        ∫ u in Iic α, (1 - φ u) ∂(canonicalQ f hf) := by
      have h1φ_m : Measurable (fun u => ENNReal.ofReal (1 - φ u)) :=
        (measurable_const.sub hφm).ennreal_ofReal
      have hlint := lintegral_mono' hdom_left (le_refl (fun u => ENNReal.ofReal (1 - φ u)))
      rw [lintegral_smul_measure, smul_eq_mul] at hlint
      have hi1 : Integrable (fun u => 1 - φ u) (canonicalP.restrict (Iic α)) :=
        ((integrable_const 1).sub hint_P).restrict
      have hi2 : Integrable (fun u => 1 - φ u) ((canonicalQ f hf).restrict (Iic α)) :=
        ((integrable_const 1).sub hint_Q).restrict
      have hnn : ∀ u, 0 ≤ 1 - φ u := fun u => sub_nonneg.mpr (hφ01 u).2
      rw [← ofReal_integral_eq_lintegral_ofReal hi1 (ae_of_all _ hnn),
          ← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ hnn),
          ← ENNReal.ofReal_mul hl0] at hlint
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnn)).mp hlint
    have hright_ineq : ∫ u in Ioi α, φ u ∂(canonicalQ f hf) ≤
        l * (∫ u in Ioi α, φ u ∂canonicalP) := by
      have hlint := lintegral_mono' hdom_right (le_refl (fun u => ENNReal.ofReal (φ u)))
      rw [lintegral_smul_measure, smul_eq_mul] at hlint
      have hnn : ∀ u, 0 ≤ φ u := fun u => (hφ01 u).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Q.restrict (ae_of_all _ hnn),
          ← ofReal_integral_eq_lintegral_ofReal hint_P.restrict (ae_of_all _ hnn),
          ← ENNReal.ofReal_mul hl0] at hlint
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hl0 (integral_nonneg hnn))).mp hlint
    -- Assemble via `Iic α ∪ Ioi α = univ`.
    have hunion : Iic α ∪ Ioi α = univ := Iic_union_Ioi
    have hdisj : Disjoint (Iic α) (Ioi α) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1 h2
    have hsplit_P : ∫ u, φ u ∂canonicalP =
        (∫ u in Iic α, φ u ∂canonicalP) + ∫ u in Ioi α, φ u ∂canonicalP := by
      rw [← setIntegral_union hdisj measurableSet_Ioi hint_P.integrableOn hint_P.integrableOn,
          hunion, setIntegral_univ]
    have hsplit_Q : ∫ u, φ u ∂(canonicalQ f hf) =
        (∫ u in Iic α, φ u ∂(canonicalQ f hf)) + ∫ u in Ioi α, φ u ∂(canonicalQ f hf) := by
      rw [← setIntegral_union hdisj measurableSet_Ioi hint_Q.integrableOn hint_Q.integrableOn,
          hunion, setIntegral_univ]
    have h1sub_P : ∫ u in Iic α, (1 - φ u) ∂canonicalP =
        α - ∫ u in Iic α, φ u ∂canonicalP := by
      rw [integral_sub (integrable_const 1).restrict hint_P.restrict, setIntegral_const,
          smul_eq_mul, mul_one, Measure.real, canonicalP_Iic hα_mem, ENNReal.toReal_ofReal hα.1.le]
    have h1sub_Q : ∫ u in Iic α, (1 - φ u) ∂(canonicalQ f hf) =
        (1 - f α) - ∫ u in Iic α, φ u ∂(canonicalQ f hf) := by
      rw [integral_sub (integrable_const 1).restrict hint_Q.restrict, setIntegral_const,
          smul_eq_mul, mul_one, Measure.real, canonicalQ_Iic f hf hα_mem,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (validTradeoff_f_le_one hf.1 hα_mem))]
    rw [h1sub_P, h1sub_Q] at hleft_ineq
    have hsub_P : 0 ≤ l * (α - ∫ u, φ u ∂canonicalP) :=
      mul_nonneg hl0 (sub_nonneg.mpr hφP)
    nlinarith
  -- Now conclude equality on all of `[0, 1]` (using continuity at `α = 0` and `f 1 = 0` at `α = 1`).
  intro α hα
  apply le_antisymm
  · unfold tradeoffFn
    refine csInf_le ?_ ?_
    · refine ⟨0, ?_⟩
      rintro r ⟨φ, hφm, hφ01, -, rfl⟩
      have hint : Integrable φ (canonicalQ f hf) :=
        Integrable.of_bound hφm.aestronglyMeasurable 1
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]; exact (hφ01 x).2)
      have hle : ∫ x, φ x ∂(canonicalQ f hf) ≤ 1 := by
        calc ∫ x, φ x ∂(canonicalQ f hf) ≤ ∫ _, (1 : ℝ) ∂(canonicalQ f hf) :=
              integral_mono hint (integrable_const 1) fun x => (hφ01 x).2
          _ = 1 := by simp
      linarith
    · refine ⟨(Iic α).indicator (fun _ => (1 : ℝ)), measurable_const.indicator measurableSet_Iic,
        fun u => by by_cases hu : u ∈ Iic α <;> simp [hu], ?_, ?_⟩
      · rw [integral_indicator_Iic_canonicalP hα]
      · rw [integral_indicator_Iic_canonicalQ f hf hα]; ring
  · rcases eq_or_lt_of_le hα.1 with rfl | hα0
    · -- At `α = 0`: `f(t) ≤ T(P_f, Q_f)(t) ≤ T(P_f, Q_f)(0)` for all `t ∈ (0, 1)`, take `t → 0⁺`.
      have hcont : ContinuousWithinAt f (Ioi (0 : ℝ)) 0 := by
        have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hc := (hf.2 0 h0).mono (show Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 from Ioo_subset_Icc_self)
        have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[Ioi (0 : ℝ)] (0 : ℝ) := by
          have h1 : Ioi (0 : ℝ) ∈ 𝓝[Ioi (0 : ℝ)] 0 := self_mem_nhdsWithin
          have h2 : Iio (1 : ℝ) ∈ 𝓝[Ioi (0 : ℝ)] 0 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
          exact Filter.mem_of_superset (Filter.inter_mem h1 h2) fun y ⟨hy1, hy2⟩ => ⟨hy1, hy2⟩
        exact (continuousWithinAt_inter' hmem).mp (hc.mono fun y hy => hy.2)
      refine le_of_tendsto hcont ?_
      have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[Ioi (0 : ℝ)] (0 : ℝ) := by
        have h1 : Ioi (0 : ℝ) ∈ 𝓝[Ioi (0 : ℝ)] 0 := self_mem_nhdsWithin
        have h2 : Iio (1 : ℝ) ∈ 𝓝[Ioi (0 : ℝ)] 0 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
        exact Filter.mem_of_superset (Filter.inter_mem h1 h2) fun y ⟨hy1, hy2⟩ => ⟨hy1, hy2⟩
      filter_upwards [hmem] with t ht
      exact (hlower_open t ht).trans
        (tradeoffFn_antitone canonicalP (canonicalQ f hf) le_rfl ht.1.le)
    · rcases eq_or_lt_of_le hα.2 with rfl | hα1
      · rw [validTradeoff_f_one_eq_zero hf.1]
        exact tradeoffFn_nonneg canonicalP (canonicalQ f hf) zero_le_one
      · exact hlower_open α ⟨hα0, hα1⟩

/-- **Exact `k`-fold Tensor Product `f₁ ⊗ ⋯ ⊗ fₖ`** (Dong–Roth–Su / Paper 3 Section 2):
defined as the Neyman–Pearson tradeoff function between the `k`-fold product of canonical null
measures `∏_j P_{f_j}` and the `k`-fold product of canonical alternative measures `∏_j Q_{f_j}`. -/
noncomputable def tensorTradeoff (k : ℕ) (fs : Fin k → ℝ → ℝ)
    (hfs : ∀ j, IsContinuousTradeoff (fs j)) (α : ℝ) : ℝ :=
  tradeoffFn
    (Measure.pi fun _ : Fin k => canonicalP)
    (Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j))
    α

/-- The `k`-fold tensor product of continuous valid tradeoff functions is a valid tradeoff
function (`IsValidTradeoff`), inherited directly from `DPTheory.isValidTradeoff_tradeoffFn`. -/
theorem isValidTradeoff_tensorTradeoff (k : ℕ) (fs : Fin k → ℝ → ℝ)
    (hfs : ∀ j, IsContinuousTradeoff (fs j)) :
    IsValidTradeoff (tensorTradeoff k fs hfs) :=
  isValidTradeoff_tradeoffFn _ _

/-- **General Continuity of Neyman–Pearson Tradeoff Functions**: for any two probability measures
`P, Q` on any measurable space `β`, `tradeoffFn P Q` is continuous on all of `[0, 1]`
(interior continuity from convexity, continuity at `1` from `0 ≤ T ≤ 1 - α`, and right-continuity
at `0` via Lebesgue decomposition `Q = Q_s + P.withDensity (∂Q/∂P)` and dominated convergence). -/
theorem continuousOn_tradeoffFn {β : Type*} [MeasurableSpace β]
    (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ContinuousOn (tradeoffFn P Q) (Icc (0 : ℝ) 1) := by
  have hvalid := isValidTradeoff_tradeoffFn P Q
  have hcont_open : ContinuousOn (tradeoffFn P Q) (Ioo (0 : ℝ) 1) := by
    simpa [interior_Icc] using hvalid.2.1.continuousOn_interior
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hdecomp := Q.haveLebesgueDecomposition_add P
    set Qs := Q.singularPart P
    set f := Q.rnDeriv P
    have hmut : Qs.MutuallySingular P := Q.mutuallySingular_singularPart P
    obtain ⟨S, hSm, hQsS, hPSc⟩ := hmut
    have hQs_univ : Qs univ = Qs Sᶜ := by
      have h1 : Qs univ = Qs S + Qs Sᶜ := by
        rw [← measure_union disjoint_compl_right hSm.compl, union_compl_self]
      rw [hQsS, zero_add] at h1
      exact h1
    have hT0_le : tradeoffFn P Q 0 ≤ 1 - (Qs univ).toReal := by
      have h1 : tradeoffFn P Q 0 ≤ 1 - (Q Sᶜ).toReal := by
        unfold tradeoffFn
        refine csInf_le ⟨0, ?_⟩ ⟨Sᶜ.indicator (fun _ => (1 : ℝ)), measurable_const.indicator hSm.compl,
          fun y => by by_cases hy : y ∈ Sᶜ <;> simp [hy], ?_, ?_⟩
        · rintro r ⟨φ, hφm, hφ01, -, rfl⟩
          have hint : Integrable φ Q := Integrable.of_bound hφm.aestronglyMeasurable 1
            (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 y).1]; exact (hφ01 y).2)
          have : ∫ y, φ y ∂Q ≤ 1 := by
            calc ∫ y, φ y ∂Q ≤ ∫ _, (1 : ℝ) ∂Q := integral_mono hint (integrable_const 1) fun y => (hφ01 y).2
              _ = 1 := by simp
          linarith
        · rw [integral_indicator hSm.compl, setIntegral_const, smul_eq_mul, mul_one, Measure.real, hPSc]; simp
        · rw [integral_indicator hSm.compl, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have hQS : Qs univ ≤ Q Sᶜ := by
        rw [hQs_univ, hdecomp]
        exact le_self_add
      have hQS_real : (Qs univ).toReal ≤ (Q Sᶜ).toReal :=
        ENNReal.toReal_mono (measure_ne_top Q Sᶜ) hQS
      linarith
    have hf_meas : Measurable f := Measure.measurable_rnDeriv Q P
    have hf_int_lt : ∫⁻ y, f y ∂P < ⊤ :=
      lt_of_le_of_lt Q.lintegral_rnDeriv_le (measure_lt_top Q univ)
    have hf_int : Integrable (fun y => (f y).toReal) P :=
      integrable_toReal_of_lintegral_ne_top hf_meas.aemeasurable hf_int_lt.ne
    have htail_tendsto : Tendsto (fun M : ℕ => ∫ y, ({y | (M : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal) y ∂P)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : β, (0 : ℝ) ∂P := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun y => (f y).toReal) ?_ hf_int ?_ ?_
      · intro M
        refine hf_int.aestronglyMeasurable.indicator ?_
        exact measurableSet_lt measurable_const hf_meas.ennreal_toReal
      · intro M
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _)]
        exact Set.indicator_le_self' (fun _ _ => ENNReal.toReal_nonneg) y
      · filter_upwards with y
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (f y).toReal) fun M hM => ?_
        have hle : (f y).toReal ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
        simp [Set.indicator_of_notMem, not_lt.mpr hle]
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htail_tendsto) (ε / 2) hε2
    let M' : ℕ := max M 1
    have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
    have htail_lt : ∫ y, ({y | (M' : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal) y ∂P < ε / 2 := by
      have h := hM M' (le_max_left M 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _)] at h
      exact h
    refine ⟨ε / (2 * (M' : ℝ)), by positivity, fun α hα hdist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hα.1] at hdist
    have hT_le : tradeoffFn P Q α ≤ tradeoffFn P Q 0 :=
      hvalid.1 ⟨le_rfl, zero_le_one⟩ hα hα.1
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hT_le)]
    have hTα_ge : 1 - (Qs univ).toReal - ((M' : ℝ) * α + ∫ y, ({y | (M' : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal) y ∂P) ≤
        tradeoffFn P Q α := by
      unfold tradeoffFn
      refine le_csInf ⟨1, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, by simpa using hα.1, by simp⟩ ?_
      rintro r ⟨φ, hφm, hφ01, hφP, rfl⟩
      have hφ_int_Q : Integrable φ Q := Integrable.of_bound hφm.aestronglyMeasurable 1
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 y).1]; exact (hφ01 y).2)
      have hφ_int_P : Integrable φ P := Integrable.of_bound hφm.aestronglyMeasurable 1
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 y).1]; exact (hφ01 y).2)
      have hlint : ∫⁻ y, ENNReal.ofReal (φ y) ∂Q =
          ∫⁻ y, ENNReal.ofReal (φ y) ∂Qs + ∫⁻ y, ENNReal.ofReal (φ y) * f y ∂P := by
        conv_lhs => rw [hdecomp]
        rw [lintegral_add_measure, lintegral_withDensity_eq_lintegral_mul₀ hf_meas.aemeasurable hφm.ennreal_ofReal.aemeasurable]
        congr 1
        refine lintegral_congr fun y => mul_comm _ _
      have hQs_le : ∫⁻ y, ENNReal.ofReal (φ y) ∂Qs ≤ Qs univ := by
        calc ∫⁻ y, ENNReal.ofReal (φ y) ∂Qs ≤ ∫⁻ _ : β, (1 : ℝ≥0∞) ∂Qs :=
              lintegral_mono fun y => by
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (hφ01 y).2
          _ = Qs univ := by simp
      have hP_ac_le : ∫⁻ y, ENNReal.ofReal (φ y) * f y ∂P ≤
          ENNReal.ofReal ((M' : ℝ) * α + ∫ y, ({y | (M' : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal) y ∂P) := by
        have hfae : ∀ᵐ y ∂P, f y ≠ ⊤ := (ae_lt_top hf_meas hf_int_lt.ne).mono fun y hy => hy.ne
        have hpt : ∀ᵐ y ∂P, ENNReal.ofReal (φ y) * f y ≤
            ENNReal.ofReal ((M' : ℝ) * φ y + ({y | (M' : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal) y) := by
          filter_upwards [hfae] with y hy
          rw [← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_mul (hφ01 y).1]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hgt : (M' : ℝ) < (f y).toReal
          · have hmem : y ∈ {y | (M' : ℝ) < (f y).toReal} := hgt
            simp only [Set.indicator_of_mem hmem]
            have h1 : φ y * (f y).toReal ≤ (f y).toReal :=
              mul_le_of_le_one_left ENNReal.toReal_nonneg (hφ01 y).2
            have h2 : 0 ≤ (M' : ℝ) * φ y := mul_nonneg hM'_pos.le (hφ01 y).1
            linarith
          · have hnot : y ∉ {y | (M' : ℝ) < (f y).toReal} := hgt
            simp only [Set.indicator_of_notMem hnot, add_zero]
            have hle : (f y).toReal ≤ (M' : ℝ) := not_lt.mp hgt
            nlinarith [(hφ01 y).1]
        have htail_int : Integrable (({y | (M' : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal)) P :=
          hf_int.indicator (measurableSet_lt measurable_const hf_meas.ennreal_toReal)
        have hsum_int : Integrable (fun y => (M' : ℝ) * φ y +
            ({y | (M' : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal) y) P :=
          (hφ_int_P.const_mul (M' : ℝ)).add htail_int
        calc ∫⁻ y, ENNReal.ofReal (φ y) * f y ∂P
            ≤ ∫⁻ y, ENNReal.ofReal ((M' : ℝ) * φ y + ({y | (M' : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal) y) ∂P :=
              lintegral_mono_ae hpt
          _ = ENNReal.ofReal (∫ y, ((M' : ℝ) * φ y + ({y | (M' : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal) y) ∂P) :=
              (ofReal_integral_eq_lintegral_ofReal hsum_int (ae_of_all _ fun y =>
                add_nonneg (mul_nonneg hM'_pos.le (hφ01 y).1)
                  (Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _))).symm
          _ = ENNReal.ofReal ((M' : ℝ) * ∫ y, φ y ∂P + ∫ y, ({y | (M' : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal) y ∂P) := by
              rw [integral_add (hφ_int_P.const_mul _) htail_int, integral_const_mul]
          _ ≤ ENNReal.ofReal ((M' : ℝ) * α + ∫ y, ({y | (M' : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal) y ∂P) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have := mul_le_mul_of_nonneg_left hφP hM'_pos.le
              linarith
      have hQ_le : ENNReal.ofReal (∫ y, φ y ∂Q) ≤
          ENNReal.ofReal ((Qs univ).toReal + ((M' : ℝ) * α + ∫ y, ({y | (M' : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal) y ∂P)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hφ_int_Q (ae_of_all _ fun y => (hφ01 y).1), hlint]
        have hQs_fin : Qs univ ≠ ⊤ := by
          have : Qs univ ≤ Q univ := by rw [hdecomp]; exact le_self_add
          exact ne_top_of_le_ne_top (measure_ne_top Q univ) this
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (add_nonneg (mul_nonneg hM'_pos.le hα.1)
          (integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _)),
          ENNReal.ofReal_toReal hQs_fin]
        exact add_le_add hQs_le hP_ac_le
      have hQ_real : ∫ y, φ y ∂Q ≤ (Qs univ).toReal + ((M' : ℝ) * α + ∫ y, ({y | (M' : ℝ) < (f y).toReal}).indicator (fun y => (f y).toReal) y ∂P) :=
        (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg (add_nonneg (mul_nonneg hM'_pos.le hα.1)
          (integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _)))).mp hQ_le
      linarith
    have hMα : (M' : ℝ) * α < ε / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M' : ℝ))).mp hdist
      linarith
    linarith
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun y hy hdist => ?_⟩
      have hT1 : tradeoffFn P Q 1 = 0 := validTradeoff_f_one_eq_zero hvalid
      rw [hT1, Real.dist_eq, sub_zero, abs_of_nonneg (hvalid.2.2 y hy).1]
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.2)] at hdist
      linarith [(hvalid.2.2 y hy).2]
    · have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      exact ((hcont_open x hx_ioo).continuousAt (Ioo_mem_nhds hx0 hx1)).continuousWithinAt

/-- Every Neyman–Pearson tradeoff function between probability measures is a continuous valid
tradeoff function (`IsContinuousTradeoff`). -/
theorem isContinuousTradeoff_tradeoffFn {β : Type*} [MeasurableSpace β]
    (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsContinuousTradeoff (tradeoffFn P Q) :=
  ⟨isValidTradeoff_tradeoffFn P Q, continuousOn_tradeoffFn P Q⟩

/-- The `k`-fold tensor product of continuous valid tradeoff functions is itself a continuous valid
tradeoff function (`IsContinuousTradeoff`), so tensor products can be fed back into composition. -/
theorem isContinuousTradeoff_tensorTradeoff (k : ℕ) (fs : Fin k → ℝ → ℝ)
    (hfs : ∀ j, IsContinuousTradeoff (fs j)) :
    IsContinuousTradeoff (tensorTradeoff k fs hfs) :=
  isContinuousTradeoff_tradeoffFn _ _

/-- Sanity lemma: `id ⊗ ⋯ ⊗ id = id` on `[0, 1]` for any `k : ℕ`. -/
theorem tensorTradeoff_id (k : ℕ) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      tensorTradeoff k (fun _ : Fin k => idTradeoff) (fun _ => isContinuousTradeoff_id) α =
        idTradeoff α := by
  intro α hα
  simpa [tensorTradeoff, canonicalP, idTradeoff] using
    tradeoffFn_self (Measure.pi fun _ : Fin k => canonicalP) hα

/-- Sanity lemma: the 1-fold tensor product recovers `f` identically on `[0, 1]`. -/
theorem tensorTradeoff_one (f : ℝ → ℝ) (hf : IsContinuousTradeoff f) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      tensorTradeoff 1 (fun _ : Fin 1 => f) (fun _ => hf) α = f α := by
  intro α hα
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmap_eq : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (Measure.pi fun _ : Fin 1 => μ).map e = μ := fun μ _ => by
    have hmp := measurePreserving_eval (fun _ : Fin 1 => μ) (0 : Fin 1)
    simpa [e, MeasurableEquiv.funUnique] using hmp.map_eq
  have hmap_symm : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      μ.map e.symm = Measure.pi fun _ : Fin 1 => μ := fun μ _ => by
    conv_lhs => rw [← hmap_eq μ]
    rw [Measure.map_map e.symm.measurable e.measurable]
    have hid : (e.symm : ℝ → Fin 1 → ℝ) ∘ e = id := funext fun x => e.symm_apply_apply x
    rw [hid, Measure.map_id]
  have hle1 : tensorTradeoff 1 (fun _ : Fin 1 => f) (fun _ => hf) α ≤ f α := by
    rw [← tradeoffFn_canonicalPair f hf α hα, ← hmap_eq canonicalP, ← hmap_eq (canonicalQ f hf)]
    exact tradeoffFn_le_map _ _ e.measurable hα.1
  have hle2 : f α ≤ tensorTradeoff 1 (fun _ : Fin 1 => f) (fun _ => hf) α := by
    rw [← tradeoffFn_canonicalPair f hf α hα]
    unfold tensorTradeoff
    rw [← hmap_symm canonicalP, ← hmap_symm (canonicalQ f hf)]
    exact tradeoffFn_le_map _ _ e.symm.measurable hα.1
  exact le_antisymm hle1 hle2

/-! #### Gaussian Differential Privacy (`G_μ`), Proposition 3(2) Modulus Bound & Exact `√k` Tensor Law -/

/-- Standard normal cumulative distribution function `Φ(x) = P_{Z ~ N(0, 1)}[Z ≤ x]`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Iic x)

/-- Gaussian DP tradeoff function `G_μ(α) := T(N(0, 1), N(μ, 1))(α)`. -/
noncomputable def gaussianTradeoff (μ : ℝ) (α : ℝ) : ℝ :=
  tradeoffFn (gaussianReal 0 1) (gaussianReal μ 1) α

theorem isContinuousTradeoff_gaussianTradeoff (μ : ℝ) :
    IsContinuousTradeoff (gaussianTradeoff μ) :=
  isContinuousTradeoff_tradeoffFn (gaussianReal 0 1) (gaussianReal μ 1)

lemma gaussianReal_apply_eq_integral (μ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (gaussianReal μ 1).real s = ∫ t in s, gaussianPDFReal μ 1 t := by
  rw [Measure.real, gaussianReal_of_var_ne_zero μ one_ne_zero, withDensity_apply _ hs]
  simp only [gaussianPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal μ 1).integrableOn
        (ae_of_all _ fun t => gaussianPDFReal_nonneg μ 1 t),
      ENNReal.toReal_ofReal (integral_nonneg fun t => gaussianPDFReal_nonneg μ 1 t)]

lemma stdNormalCDF_eq_integral (x : ℝ) :
    stdNormalCDF x = ∫ t in Iic x, gaussianPDFReal 0 1 t :=
  gaussianReal_apply_eq_integral 0 measurableSet_Iic

lemma stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  intro a b hab
  rw [stdNormalCDF_eq_integral, stdNormalCDF_eq_integral]
  have hunion : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab.le).symm
  have hdisj : Disjoint (Iic a) (Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioc.mp h2).1
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        (integrable_gaussianPDFReal 0 1).integrableOn (integrable_gaussianPDFReal 0 1).integrableOn]
  have hpos : 0 < ∫ t in Ioc a b, gaussianPDFReal 0 1 t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_of_all _ fun t => gaussianPDFReal_nonneg 0 1 t)
          (integrable_gaussianPDFReal 0 1).integrableOn]
    have hsup : Function.support (gaussianPDFReal 0 1) = univ := by
      ext t; simp only [Function.mem_support, mem_univ, iff_true]
      exact (show 0 < gaussianPDFReal 0 1 t by unfold gaussianPDFReal; positivity).ne'
    rw [hsup, univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  linarith

lemma stdNormalCDF_continuous : Continuous stdNormalCDF := by
  have hcont : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t) :=
    intervalIntegral.continuous_primitive (fun _ _ => (integrable_gaussianPDFReal 0 1).intervalIntegrable) 0
  have heq : ∀ x : ℝ, stdNormalCDF x = stdNormalCDF 0 + ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t := by
    intro x
    rw [stdNormalCDF_eq_integral, stdNormalCDF_eq_integral]
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx, ← setIntegral_union
            (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioc.mp h2).1)
            measurableSet_Ioc (integrable_gaussianPDFReal 0 1).integrableOn
            (integrable_gaussianPDFReal 0 1).integrableOn, Iic_union_Ioc_eq_Iic hx]
    · rw [intervalIntegral.integral_of_ge hx]
      have h1 : ∫ t in Iic (0 : ℝ), gaussianPDFReal 0 1 t =
          (∫ t in Iic x, gaussianPDFReal 0 1 t) + ∫ t in Ioc x 0, gaussianPDFReal 0 1 t := by
        rw [← setIntegral_union
              (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioc.mp h2).1)
              measurableSet_Ioc (integrable_gaussianPDFReal 0 1).integrableOn
              (integrable_gaussianPDFReal 0 1).integrableOn, Iic_union_Ioc_eq_Iic hx]
      linarith
  have hfun : stdNormalCDF = fun x => stdNormalCDF 0 + ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t :=
    funext heq
  rw [hfun]
  exact continuous_const.add hcont

lemma stdNormalCDF_mem_Ioo (x : ℝ) : stdNormalCDF x ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rw [stdNormalCDF_eq_integral, setIntegral_pos_iff_support_of_nonneg_ae
          (ae_of_all _ fun t => gaussianPDFReal_nonneg 0 1 t)
          (integrable_gaussianPDFReal 0 1).integrableOn]
    have hsup : Function.support (gaussianPDFReal 0 1) = univ := by
      ext t; simp only [Function.mem_support, mem_univ, iff_true]
      exact (show 0 < gaussianPDFReal 0 1 t by unfold gaussianPDFReal; positivity).ne'
    rw [hsup, univ_inter, Real.volume_Iic]
    exact ENNReal.zero_lt_top
  · have h1 : stdNormalCDF x + (gaussianReal 0 1).real (Ioi x) = 1 := by
      unfold stdNormalCDF
      rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
            not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
          Iic_union_Ioi, Measure.real, measure_univ, ENNReal.toReal_one]
    have hpos : 0 < (gaussianReal 0 1).real (Ioi x) := by
      rw [gaussianReal_apply_eq_integral 0 measurableSet_Ioi,
          setIntegral_pos_iff_support_of_nonneg_ae
            (ae_of_all _ fun t => gaussianPDFReal_nonneg 0 1 t)
            (integrable_gaussianPDFReal 0 1).integrableOn]
      have hsup : Function.support (gaussianPDFReal 0 1) = univ := by
        ext t; simp only [Function.mem_support, mem_univ, iff_true]
        exact (show 0 < gaussianPDFReal 0 1 t by unfold gaussianPDFReal; positivity).ne'
      rw [hsup, univ_inter, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    linarith

lemma stdNormalCDF_tendsto_atTop : Tendsto stdNormalCDF atTop (𝓝 1) := by
  have hunion : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
    ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge x
  have h : Tendsto (fun n : ℕ => (gaussianReal 0 1) (Iic (n : ℝ))) atTop (𝓝 ((gaussianReal 0 1) univ)) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop fun m n hmn => Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)
  have hreal : Tendsto (fun n : ℕ => stdNormalCDF (n : ℝ)) atTop (𝓝 1) := by
    have h1 := (ENNReal.continuousAt_toReal (measure_ne_top (gaussianReal 0 1) univ)).tendsto.comp h
    simpa only [Function.comp_def, measure_univ, ENNReal.toReal_one, stdNormalCDF, Measure.real] using h1
  rw [Metric.tendsto_atTop] at hreal ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hreal ε hε
  refine ⟨(N : ℝ), fun x hx => ?_⟩
  have hle1 : stdNormalCDF (N : ℝ) ≤ stdNormalCDF x := stdNormalCDF_strictMono.monotone hx
  have hle2 : stdNormalCDF x ≤ 1 := (stdNormalCDF_mem_Ioo x).2.le
  have hN' := hN N le_rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (stdNormalCDF_mem_Ioo (N : ℝ)).2.le)] at hN'
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle2)]
  linarith

lemma stdNormalCDF_neg (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  have hmap : (gaussianReal 0 1).map (fun t : ℝ => (-1 : ℝ) * t) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
  have h1 : stdNormalCDF (-x) = (gaussianReal 0 1).real (Ici x) := by
    unfold stdNormalCDF
    conv_lhs => rw [Measure.real, ← hmap]
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    have hpre : (fun t : ℝ => (-1 : ℝ) * t) ⁻¹' Iic (-x) = Ici x := by
      ext t; simp [Set.mem_Ici]
    rw [hpre]; rfl
  have h2 : (gaussianReal 0 1).real (Ici x) = (gaussianReal 0 1).real (Ioi x) := by
    rw [gaussianReal_apply_eq_integral 0 measurableSet_Ici,
        gaussianReal_apply_eq_integral 0 measurableSet_Ioi,
        integral_Ici_eq_integral_Ioi]
  have h3 : stdNormalCDF x + (gaussianReal 0 1).real (Ioi x) = 1 := by
    unfold stdNormalCDF
    rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
          not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
        Iic_union_Ioi, Measure.real, measure_univ, ENNReal.toReal_one]
  linarith

lemma stdNormalCDF_tendsto_atBot : Tendsto stdNormalCDF atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1 - stdNormalCDF (-x)) atBot (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (stdNormalCDF_tendsto_atTop.comp tendsto_neg_atBot_atTop)
  rw [sub_self] at h
  refine h.congr fun x => ?_
  rw [stdNormalCDF_neg]; ring

lemma exists_stdNormalCDF_eq {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ∃ z : ℝ, stdNormalCDF z = p := by
  obtain ⟨a, ha⟩ := (stdNormalCDF_tendsto_atBot.eventually (gt_mem_nhds hp.1)).exists
  obtain ⟨b, hb⟩ := (stdNormalCDF_tendsto_atTop.eventually (lt_mem_nhds hp.2)).exists
  have hab : a ≤ b := stdNormalCDF_strictMono.le_iff_le.mp (le_of_lt (ha.trans hb))
  have hmem : p ∈ stdNormalCDF '' Icc a b :=
    intermediate_value_Icc hab stdNormalCDF_continuous.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨hmem.choose, hmem.choose_spec.2⟩

lemma gaussianReal_Iic_eq_stdNormalCDF (μ x : ℝ) :
    (gaussianReal μ 1).real (Iic x) = stdNormalCDF (x - μ) := by
  have hmap : (gaussianReal 0 1).map (fun t : ℝ => t + μ) = gaussianReal μ 1 := by
    simpa using gaussianReal_map_add_const (μ := 0) (v := 1) μ
  rw [Measure.real, ← hmap, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun t : ℝ => t + μ) ⁻¹' Iic x = Iic (x - μ) := by
    ext t; simp only [mem_preimage, mem_Iic]; exact le_sub_iff_add_le.symm
  rw [hpre]; rfl

/-- Exact Neyman–Pearson evaluation of `G_μ` for `μ ≥ 0`: `G_μ(1 - Φ(z)) = Φ(z - μ)` for all `z : ℝ`
(equivalently `G_μ(α) = Φ(Φ⁻¹(1 - α) - μ)` on `(0, 1)`). -/
theorem gaussianTradeoff_one_sub_cdf {μ : ℝ} (hμ : 0 ≤ μ) (z : ℝ) :
    gaussianTradeoff μ (1 - stdNormalCDF z) = stdNormalCDF (z - μ) := by
  have hIoi0 : (gaussianReal 0 1).real (Ioi z) = 1 - stdNormalCDF z := by
    have h1 : stdNormalCDF z + (gaussianReal 0 1).real (Ioi z) = 1 := by
      unfold stdNormalCDF
      rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
            not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
          Iic_union_Ioi, Measure.real, measure_univ, ENNReal.toReal_one]
    linarith
  have hIoiμ : 1 - (gaussianReal μ 1).real (Ioi z) = stdNormalCDF (z - μ) := by
    have h1 : (gaussianReal μ 1).real (Iic z) + (gaussianReal μ 1).real (Ioi z) = 1 := by
      rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
            not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
          Iic_union_Ioi, Measure.real, measure_univ, ENNReal.toReal_one]
    rw [gaussianReal_Iic_eq_stdNormalCDF] at h1
    linarith
  apply le_antisymm
  · unfold gaussianTradeoff tradeoffFn
    refine csInf_le ⟨0, ?_⟩ ⟨(Ioi z).indicator (fun _ => (1 : ℝ)), measurable_const.indicator measurableSet_Ioi,
      fun t => by by_cases ht : t ∈ Ioi z <;> simp [ht], ?_, ?_⟩
    · rintro r ⟨φ, hφm, hφ01, -, rfl⟩
      have hint : Integrable φ (gaussianReal μ 1) := Integrable.of_bound hφm.aestronglyMeasurable 1
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 t).1]; exact (hφ01 t).2)
      have : ∫ t, φ t ∂(gaussianReal μ 1) ≤ 1 := by
        calc _ ≤ ∫ _, (1 : ℝ) ∂(gaussianReal μ 1) := integral_mono hint (integrable_const 1) fun t => (hφ01 t).2
          _ = 1 := by simp
      linarith
    · rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one, hIoi0]
    · rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one, hIoiμ]
  · let l : ℝ := Real.exp (μ * z - μ ^ 2 / 2)
    have hl_pos : 0 < l := Real.exp_pos _
    have hratio : ∀ t : ℝ, gaussianPDFReal μ 1 t = Real.exp (μ * t - μ ^ 2 / 2) * gaussianPDFReal 0 1 t := by
      intro t
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    have hdom_le : (gaussianReal μ 1).restrict (Iic z) ≤ ENNReal.ofReal l • (gaussianReal 0 1).restrict (Iic z) := by
      rw [gaussianReal_of_var_ne_zero μ one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
          restrict_withDensity measurableSet_Iic, restrict_withDensity measurableSet_Iic,
          ← withDensity_smul _ (measurable_gaussianPDF 0 1)]
      refine withDensity_mono ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      simp only [Pi.smul_apply, smul_eq_mul, gaussianPDF_def]
      rw [← ENNReal.ofReal_mul hl_pos.le, hratio t]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (gaussianPDFReal_nonneg 0 1 t))
      have ht' : t ≤ z := ht
      nlinarith
    have hdom_gt : ENNReal.ofReal l • (gaussianReal 0 1).restrict (Ioi z) ≤ (gaussianReal μ 1).restrict (Ioi z) := by
      rw [gaussianReal_of_var_ne_zero μ one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
          restrict_withDensity measurableSet_Ioi, restrict_withDensity measurableSet_Ioi,
          ← withDensity_smul _ (measurable_gaussianPDF 0 1)]
      refine withDensity_mono ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [Pi.smul_apply, smul_eq_mul, gaussianPDF_def]
      rw [← ENNReal.ofReal_mul hl_pos.le, hratio t]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (gaussianPDFReal_nonneg 0 1 t))
      have ht' : z < t := ht
      nlinarith
    unfold gaussianTradeoff tradeoffFn
    refine le_csInf ⟨1, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      by simp [(stdNormalCDF_mem_Ioo z).2.le], by simp⟩ ?_
    rintro r ⟨φ, hφm, hφ01, hφP, rfl⟩
    have hiP : Integrable φ (gaussianReal 0 1) := Integrable.of_bound hφm.aestronglyMeasurable 1
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 t).1]; exact (hφ01 t).2)
    have hiQ : Integrable φ (gaussianReal μ 1) := Integrable.of_bound hφm.aestronglyMeasurable 1
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 t).1]; exact (hφ01 t).2)
    have hleft : ∫ t in Iic z, φ t ∂(gaussianReal μ 1) ≤ l * ∫ t in Iic z, φ t ∂(gaussianReal 0 1) := by
      have hlint := lintegral_mono' hdom_le (le_refl (fun t => ENNReal.ofReal (φ t)))
      rw [lintegral_smul_measure, smul_eq_mul,
          ← ofReal_integral_eq_lintegral_ofReal hiQ.restrict (ae_of_all _ fun t => (hφ01 t).1),
          ← ofReal_integral_eq_lintegral_ofReal hiP.restrict (ae_of_all _ fun t => (hφ01 t).1),
          ← ENNReal.ofReal_mul hl_pos.le] at hlint
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hl_pos.le (integral_nonneg fun t => (hφ01 t).1))).mp hlint
    have hright : l * ∫ t in Ioi z, (1 - φ t) ∂(gaussianReal 0 1) ≤ ∫ t in Ioi z, (1 - φ t) ∂(gaussianReal μ 1) := by
      have hlint := lintegral_mono' hdom_gt (le_refl (fun t => ENNReal.ofReal (1 - φ t)))
      have hi1P : Integrable (fun t => 1 - φ t) ((gaussianReal 0 1).restrict (Ioi z)) :=
        ((integrable_const 1).sub hiP).restrict
      have hi1Q : Integrable (fun t => 1 - φ t) ((gaussianReal μ 1).restrict (Ioi z)) :=
        ((integrable_const 1).sub hiQ).restrict
      rw [lintegral_smul_measure, smul_eq_mul,
          ← ofReal_integral_eq_lintegral_ofReal hi1P (ae_of_all _ fun t => sub_nonneg.mpr (hφ01 t).2),
          ← ofReal_integral_eq_lintegral_ofReal hi1Q (ae_of_all _ fun t => sub_nonneg.mpr (hφ01 t).2),
          ← ENNReal.ofReal_mul hl_pos.le] at hlint
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun t => sub_nonneg.mpr (hφ01 t).2)).mp hlint
    have hdisj : Disjoint (Iic z) (Ioi z) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)
    have hspP : ∫ t, φ t ∂(gaussianReal 0 1) = (∫ t in Iic z, φ t ∂(gaussianReal 0 1)) + ∫ t in Ioi z, φ t ∂(gaussianReal 0 1) := by
      rw [← setIntegral_union hdisj measurableSet_Ioi hiP.integrableOn hiP.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hspQ : ∫ t, φ t ∂(gaussianReal μ 1) = (∫ t in Iic z, φ t ∂(gaussianReal μ 1)) + ∫ t in Ioi z, φ t ∂(gaussianReal μ 1) := by
      rw [← setIntegral_union hdisj measurableSet_Ioi hiQ.integrableOn hiQ.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have h1P : ∫ t in Ioi z, (1 - φ t) ∂(gaussianReal 0 1) = (1 - stdNormalCDF z) - ∫ t in Ioi z, φ t ∂(gaussianReal 0 1) := by
      rw [integral_sub (integrable_const 1).restrict hiP.restrict, setIntegral_const, smul_eq_mul, mul_one, hIoi0]
    have h1Q : ∫ t in Ioi z, (1 - φ t) ∂(gaussianReal μ 1) = (1 - stdNormalCDF (z - μ)) - ∫ t in Ioi z, φ t ∂(gaussianReal μ 1) := by
      rw [integral_sub (integrable_const 1).restrict hiQ.restrict, setIntegral_const, smul_eq_mul, mul_one]
      linarith
    rw [h1P, h1Q] at hright
    nlinarith

lemma gaussianTradeoff_zero_eq_one (μ : ℝ) : gaussianTradeoff μ 0 = 1 := by
  apply le_antisymm (validTradeoff_f_zero_le_one (isContinuousTradeoff_gaussianTradeoff μ).1)
  unfold gaussianTradeoff tradeoffFn
  refine le_csInf ⟨1, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, by simp, by simp⟩ ?_
  rintro r ⟨φ, hφm, hφ01, hφP, rfl⟩
  have hiP : Integrable φ (gaussianReal 0 1) := Integrable.of_bound hφm.aestronglyMeasurable 1
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 t).1]; exact (hφ01 t).2)
  have hzeroP : ∫ t, φ t ∂(gaussianReal 0 1) = 0 :=
    le_antisymm hφP (integral_nonneg fun t => (hφ01 t).1)
  have haeP : φ =ᵐ[gaussianReal 0 1] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t => (hφ01 t).1) hiP).mp hzeroP
  have hac : gaussianReal μ 1 ≪ gaussianReal 0 1 :=
    gaussianReal_absolutelyContinuous μ 0 one_ne_zero
  have haeQ : φ =ᵐ[gaussianReal μ 1] 0 := hac.ae_eq haeP
  have hzeroQ : ∫ t, φ t ∂(gaussianReal μ 1) = 0 := by
    rw [integral_congr_ae haeQ]; simp
  linarith

/-- Gaussian upper tail bound: `1 - Φ(y) ≤ (1/2) * exp(-y^2 / 2)` for all `y ≥ 0`. -/
lemma gaussian_tail_upper {y : ℝ} (hy : 0 ≤ y) :
    1 - stdNormalCDF y ≤ (1 / 2) * Real.exp (-y ^ 2 / 2) := by
  have hIoi : 1 - stdNormalCDF y = ∫ t in Ioi y, gaussianPDFReal 0 1 t := by
    have h1 : stdNormalCDF y + (gaussianReal 0 1).real (Ioi y) = 1 := by
      unfold stdNormalCDF
      rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
            not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
          Iic_union_Ioi, Measure.real, measure_univ, ENNReal.toReal_one]
    rw [gaussianReal_apply_eq_integral 0 measurableSet_Ioi] at h1
    linarith
  have hhalf : ∫ s in Ioi (0 : ℝ), gaussianPDFReal 0 1 s = 1 / 2 := by
    have h0 := stdNormalCDF_neg 0
    rw [neg_zero] at h0
    have h0' : stdNormalCDF 0 = 1 / 2 := by linarith
    have h1 : stdNormalCDF 0 + (gaussianReal 0 1).real (Ioi 0) = 1 := by
      unfold stdNormalCDF
      rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
            not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
          Iic_union_Ioi, Measure.real, measure_univ, ENNReal.toReal_one]
    rw [gaussianReal_apply_eq_integral 0 measurableSet_Ioi] at h1
    linarith
  have hshift : ∫ t in Ioi y, gaussianPDFReal 0 1 t = ∫ s in Ioi (0 : ℝ), gaussianPDFReal 0 1 (s + y) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self (fun t => (Ioi y).indicator (gaussianPDFReal 0 1) t) y]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases hs : 0 < s
    · have hs1 : s ∈ Ioi (0 : ℝ) := hs
      have hs2 : s + y ∈ Ioi y := by simp [Set.mem_Ioi, hs]
      simp [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2]
    · have hs1 : s ∉ Ioi (0 : ℝ) := hs
      have hs2 : s + y ∉ Ioi y := by simp [Set.mem_Ioi]; linarith [not_lt.mp hs]
      simp [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
  rw [hIoi, hshift]
  calc ∫ s in Ioi (0 : ℝ), gaussianPDFReal 0 1 (s + y)
      ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2) * gaussianPDFReal 0 1 s := by
        refine setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).comp_add_right y).integrableOn
          ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _) measurableSet_Ioi ?_
        intro s hs
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        have hexp : -(s + y) ^ 2 / 2 ≤ -y ^ 2 / 2 + (-s ^ 2 / 2) := by
          have hs0 : 0 ≤ s := le_of_lt (Set.mem_Ioi.mp hs)
          nlinarith
        have h1 : Real.exp (-(s + y) ^ 2 / 2) ≤ Real.exp (-y ^ 2 / 2) * Real.exp (-s ^ 2 / 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp
        have hc : 0 ≤ (√(2 * Real.pi))⁻¹ := by positivity
        nlinarith
    _ = Real.exp (-y ^ 2 / 2) * ∫ s in Ioi (0 : ℝ), gaussianPDFReal 0 1 s := integral_const_mul _ _
    _ = (1 / 2) * Real.exp (-y ^ 2 / 2) := by rw [hhalf]; ring

/-- Elementary Gaussian lower tail bound for `z ≥ 1`:
`(1 / 10) * exp(-z^2) ≤ 1 - Φ(z)` (proved by restricting the integral to `[z, z + 1/3]`,
where `(z + 1/3)^2 / 2 ≤ (8/9) z^2 ≤ z^2` and `(1/3) / √(2π) ≥ 1/9 > 1/10`). -/
lemma gaussian_tail_lower {z : ℝ} (hz : 1 ≤ z) :
    (1 / 10 : ℝ) * Real.exp (-z ^ 2) ≤ 1 - stdNormalCDF z := by
  have hIoi : 1 - stdNormalCDF z = ∫ t in Ioi z, gaussianPDFReal 0 1 t := by
    have h1 : stdNormalCDF z + (gaussianReal 0 1).real (Ioi z) = 1 := by
      unfold stdNormalCDF
      rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
            not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
          Iic_union_Ioi, Measure.real, measure_univ, ENNReal.toReal_one]
    rw [gaussianReal_apply_eq_integral 0 measurableSet_Ioi] at h1
    linarith
  rw [hIoi]
  have hsub : Ioc z (z + 1 / 3) ⊆ Ioi z := fun _ ht => ht.1
  have hle1 : ∫ t in Ioc z (z + 1 / 3), gaussianPDFReal 0 1 t ≤ ∫ t in Ioi z, gaussianPDFReal 0 1 t :=
    setIntegral_mono_set (integrable_gaussianPDFReal 0 1).integrableOn
      (ae_of_all _ fun t => gaussianPDFReal_nonneg 0 1 t) (Eventually.of_forall hsub)
  have hconst : ∫ _ in Ioc z (z + 1 / 3), ((√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2)) ≤
      ∫ t in Ioc z (z + 1 / 3), gaussianPDFReal 0 1 t := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc fun t ht => ?_
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have ht1 : 0 ≤ t := by linarith [ht.1]
    have ht2 : t ≤ z + 1 / 3 := ht.2
    nlinarith
  have hval : ∫ _ in Ioc z (z + 1 / 3), ((√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2)) =
      (1 / 3) * (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        show z + 1 / 3 - z = (1 / 3 : ℝ) by ring, ENNReal.toReal_ofReal (by norm_num)]
    ring
  have hpi : (1 / 10 : ℝ) ≤ (1 / 3) * (√(2 * Real.pi))⁻¹ := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have hsq : √(2 * Real.pi) ≤ 3 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    have hpos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hinv : (1 / 3 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
      rw [one_div]; exact inv_anti₀ hpos hsq
    linarith
  have hstep := mul_le_mul_of_nonneg_right hpi (Real.exp_nonneg (-z ^ 2))
  linarith

/-- **Proposition 3(2) (`prop:app-mod`): Explicit Log-Inverse Modulus Bound for `G_μ`**.
For `μ ≥ 0` and `q ≥ 1`, setting `z = μ + √(2 log (max e q))` and `R = z^2 + log 10` yields
`ω_{G_μ}(exp(-R)) ≤ 1 / q`. (Uses `max e q` and `log 10` in place of the paper's `max 2 q` and
`ln 6`; the resulting `R` remains `O(μ² + log q)`.) -/
theorem tradeoffModulus_gaussianTradeoff_exp_neg {μ q : ℝ} (hμ : 0 ≤ μ) (hq : 1 ≤ q) :
    tradeoffModulus (gaussianTradeoff μ)
      (Real.exp (-((μ + Real.sqrt (2 * Real.log (max (Real.exp 1) q))) ^ 2 + Real.log 10))) ≤ 1 / q := by
  let y : ℝ := Real.sqrt (2 * Real.log (max (Real.exp 1) q))
  let z : ℝ := μ + y
  let R : ℝ := z ^ 2 + Real.log 10
  have hlog2 : 1 ≤ Real.log (max (Real.exp 1) q) := by
    have h1 : Real.exp 1 ≤ max (Real.exp 1) q := le_max_left _ _
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h1)).mpr h1
  have hy_ge1 : 1 ≤ y := by
    dsimp only [y]
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hz_ge1 : 1 ≤ z := by dsimp only [z]; linarith
  have hexpR_eq : Real.exp (-R) = (1 / 10 : ℝ) * Real.exp (-z ^ 2) := by
    dsimp only [R]
    rw [neg_add, Real.exp_add, mul_comm, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10), one_div]
  have htail_le : Real.exp (-R) ≤ 1 - stdNormalCDF z := by
    rw [hexpR_eq]; exact gaussian_tail_lower hz_ge1
  have hR_pos : 0 < R := by
    dsimp only [R]
    have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
    positivity
  have hmem1 : Real.exp (-R) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hmem2 : 1 - stdNormalCDF z ∈ Icc (0 : ℝ) 1 := by
    have h := stdNormalCDF_mem_Ioo z
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hG_ge : stdNormalCDF y ≤ gaussianTradeoff μ (Real.exp (-R)) := by
    have h1 : gaussianTradeoff μ (1 - stdNormalCDF z) ≤ gaussianTradeoff μ (Real.exp (-R)) :=
      (isContinuousTradeoff_gaussianTradeoff μ).1.1 hmem1 hmem2 htail_le
    have h2 := gaussianTradeoff_one_sub_cdf hμ z
    have hzy : z - μ = y := by dsimp only [z]; ring
    rw [hzy] at h2
    linarith
  have hupper : 1 - stdNormalCDF y ≤ (1 / 2) * Real.exp (-y ^ 2 / 2) :=
    gaussian_tail_upper (by linarith)
  have hy_sq : y ^ 2 = 2 * Real.log (max (Real.exp 1) q) := Real.sq_sqrt (by linarith)
  have hsimp : (1 / 2) * Real.exp (-y ^ 2 / 2) = 1 / (2 * max (Real.exp 1) q) := by
    rw [hy_sq, show -(2 * Real.log (max (Real.exp 1) q)) / 2 = -Real.log (max (Real.exp 1) q) by ring,
        Real.exp_neg, Real.exp_log (lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _))]
    ring
  have hq_le : 1 / (2 * max (Real.exp 1) q) ≤ 1 / q := by
    refine one_div_le_one_div_of_le (by linarith) ?_
    linarith [le_max_right (Real.exp 1) q]
  unfold tradeoffModulus
  rw [gaussianTradeoff_zero_eq_one]
  linarith

/-- **Proposition 3(2) (`prop:app-mod`): Gaussian Families Satisfy Polynomial Log-Inverse Modulus**.
Any family `{G_{μ_{κ,j}}}` with `0 ≤ μ_{κ,j} ≤ M(κ) = poly(κ)` satisfies `HasPolyLogInvModulus`. -/
theorem hasPolyLogInvModulus_gaussian (k : ℕ → ℕ) (μ : ℕ → ℕ → ℝ)
    (hμ0 : ∀ κ (j : Fin (k κ)), 0 ≤ μ κ j.val)
    {M : ℕ → ℝ} (hM0 : ∀ κ, 0 ≤ M κ) (hM_poly : IsPolyBounded M)
    (hμ_le : ∀ κ (j : Fin (k κ)), μ κ j.val ≤ M κ) :
    HasPolyLogInvModulus k (fun κ j => gaussianTradeoff (μ κ j)) := by
  intro d
  obtain ⟨CM, dM, hCM_pos, hM_le⟩ := hM_poly
  let R : ℕ → ℝ := fun κ =>
    (M κ + Real.sqrt (2 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d)))) ^ 2 + Real.log 10
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  refine ⟨R, fun κ => ?_, ?_, fun κ j => ?_⟩
  · dsimp only [R]; positivity
  · refine ⟨2 * CM ^ 2 + 4 * (d : ℝ) + 4 + Real.log 10, max (2 * dM) 1,
      by positivity, fun κ => ?_⟩
    have hkp1 : (1 : ℝ) ≤ (κ : ℝ) + 1 := by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hlog_nn : 0 ≤ Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d)) :=
      Real.log_nonneg (he1.trans (le_max_left _ _))
    have hsq_split : (M κ + Real.sqrt (2 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d)))) ^ 2 ≤
        2 * (M κ) ^ 2 + 4 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d)) := by
      have hsq := Real.sq_sqrt (by linarith : 0 ≤ 2 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d)))
      nlinarith [sq_nonneg (M κ - Real.sqrt (2 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d))))]
    have hlog_le : Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d)) ≤ (d : ℝ) * ((κ : ℝ) + 1) + 1 := by
      rcases le_total (Real.exp 1) (((κ : ℝ) + 1) ^ d) with hle | hge
      · rw [max_eq_right hle, Real.log_pow]
        have h1 : Real.log ((κ : ℝ) + 1) ≤ (κ : ℝ) + 1 :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
        linarith
      · rw [max_eq_left hge, Real.log_exp]
        have hd0 : 0 ≤ (d : ℝ) * ((κ : ℝ) + 1) := by positivity
        linarith
    have hpM : ((κ : ℝ) + 1) ^ (2 * dM) ≤ ((κ : ℝ) + 1) ^ (max (2 * dM) 1) :=
      pow_le_pow_right₀ hkp1 (le_max_left _ _)
    have hp1 : ((κ : ℝ) + 1) ^ 1 ≤ ((κ : ℝ) + 1) ^ (max (2 * dM) 1) :=
      pow_le_pow_right₀ hkp1 (le_max_right _ _)
    have hp0 : (1 : ℝ) ≤ ((κ : ℝ) + 1) ^ (max (2 * dM) 1) := one_le_pow₀ hkp1
    have hM2 : (M κ) ^ 2 ≤ CM ^ 2 * ((κ : ℝ) + 1) ^ (max (2 * dM) 1) := by
      have h1 : (M κ) ^ 2 ≤ (CM * ((κ : ℝ) + 1) ^ dM) ^ 2 := pow_le_pow_left₀ (hM0 κ) (hM_le κ) 2
      rw [mul_pow, ← pow_mul, mul_comm dM 2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hpM (sq_nonneg CM))
    have hd_term : (d : ℝ) * ((κ : ℝ) + 1) ≤ (d : ℝ) * ((κ : ℝ) + 1) ^ (max (2 * dM) 1) :=
      mul_le_mul_of_nonneg_left (by simpa using hp1) (Nat.cast_nonneg d)
    dsimp only [R]
    nlinarith
  · have hq1 : (1 : ℝ) ≤ ((κ : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)])
    have hbase := tradeoffModulus_gaussianTradeoff_exp_neg (hμ0 κ j) hq1
    have harg_le : Real.exp (-R κ) ≤
        Real.exp (-((μ κ j.val + Real.sqrt (2 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d)))) ^ 2 + Real.log 10)) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp only [R]
      have hnn : 0 ≤ μ κ j.val + Real.sqrt (2 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d))) :=
        add_nonneg (hμ0 κ j) (Real.sqrt_nonneg _)
      have h1 : μ κ j.val + Real.sqrt (2 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d))) ≤
          M κ + Real.sqrt (2 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d))) := by linarith [hμ_le κ j]
      have h2 := pow_le_pow_left₀ hnn h1 2
      linarith
    have hmem1 : Real.exp (-R κ) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by dsimp [R]; linarith [sq_nonneg (M κ + Real.sqrt (2 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d))))])⟩
    have hmem2 : Real.exp (-((μ κ j.val + Real.sqrt (2 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d)))) ^ 2 + Real.log 10)) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (μ κ j.val + Real.sqrt (2 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d))))])⟩
    have hmono : tradeoffModulus (gaussianTradeoff (μ κ j.val)) (Real.exp (-R κ)) ≤
        tradeoffModulus (gaussianTradeoff (μ κ j.val))
          (Real.exp (-((μ κ j.val + Real.sqrt (2 * Real.log (max (Real.exp 1) (((κ : ℝ) + 1) ^ d)))) ^ 2 + Real.log 10))) := by
      unfold tradeoffModulus
      linarith [(isContinuousTradeoff_gaussianTradeoff (μ κ j.val)).1.1 hmem1 hmem2 harg_le]
    exact hmono.trans hbase

private lemma lintegral_pi_prod_real {k : ℕ} (μ : Fin k → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (g : Fin k → ℝ → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) :
    ∫⁻ x : Fin k → ℝ, (∏ j : Fin k, g j (x j)) ∂(Measure.pi μ) =
      ∏ j : Fin k, ∫⁻ t, g j t ∂(μ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmp := measurePreserving_piFinSuccAbove μ (Fin.last k)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
    have hmeas : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        g (Fin.last k) p.1 * ∏ j : Fin k, g j.castSucc (p.2 j)) :=
      ((hg _).comp measurable_fst).mul
        (Finset.measurable_prod _ fun j _ => (hg _).comp ((measurable_pi_apply j).comp measurable_snd))
    have h1 : ∫⁻ x : Fin (k + 1) → ℝ, (∏ j : Fin (k + 1), g j (x j)) ∂(Measure.pi μ) =
        ∫⁻ p : ℝ × (Fin k → ℝ), g (Fin.last k) p.1 * ∏ j : Fin k, g j.castSucc (p.2 j)
          ∂((μ (Fin.last k)).prod (Measure.pi fun j : Fin k => μ j.castSucc)) := by
      have heq : (fun x : Fin (k + 1) → ℝ => ∏ j : Fin (k + 1), g j (x j)) =
          fun x => (fun p : ℝ × (Fin k → ℝ) => g (Fin.last k) p.1 * ∏ j : Fin k, g j.castSucc (p.2 j)) (e x) := by
        funext x
        rw [Fin.prod_univ_castSucc, mul_comm]
        simp [e, MeasurableEquiv.piFinSuccAbove, Fin.init]
      rw [heq, ← lintegral_map hmeas e.measurable]
      have hmap_eq : (Measure.pi μ).map e =
          (μ (Fin.last k)).prod (Measure.pi fun j : Fin k => μ j.castSucc) := by
        rw [hmp.map_eq]
        congr 1; congr 1; funext j; simp [Fin.succAbove_last]
      rw [hmap_eq]
    rw [h1, lintegral_prod _ hmeas.aemeasurable]
    have hinner : ∀ t : ℝ, ∫⁻ z : Fin k → ℝ, g (Fin.last k) t * ∏ j : Fin k, g j.castSucc (z j)
          ∂(Measure.pi fun j : Fin k => μ j.castSucc) =
        g (Fin.last k) t * ∏ j : Fin k, ∫⁻ s, g j.castSucc s ∂(μ j.castSucc) := fun t => by
      have hm_prod : Measurable (fun z : Fin k → ℝ => ∏ j : Fin k, g j.castSucc (z j)) :=
        Finset.measurable_prod _ fun j _ => (hg _).comp (measurable_pi_apply j)
      rw [lintegral_const_mul _ hm_prod,
          ih (fun j => μ j.castSucc) (fun j => g j.castSucc) (fun j => hg j.castSucc)]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (hg _), Fin.prod_univ_castSucc, mul_comm]

/-- Linear combination of independent unit-variance Gaussians on `Fin k → ℝ`. -/
lemma gaussianReal_pi_map_linear {k : ℕ} (m a : Fin k → ℝ) :
    (Measure.pi fun j : Fin k => gaussianReal (m j) 1).map (fun x => ∑ j : Fin k, a j * x j) =
      gaussianReal (∑ j : Fin k, a j * m j) (Real.toNNReal (∑ j : Fin k, (a j) ^ 2)) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.toNNReal_zero, gaussianReal_zero_var]
    ext s hs
    rw [Measure.map_apply measurable_const hs, Measure.dirac_apply' _ hs]
    by_cases h0s : (0 : ℝ) ∈ s <;> simp [h0s]
  | succ k ih =>
    let P := Measure.pi fun j : Fin (k + 1) => gaussianReal (m j) 1
    let X : (Fin (k + 1) → ℝ) → ℝ := fun x => ∑ j : Fin k, a j.castSucc * x j.castSucc
    let Y : (Fin (k + 1) → ℝ) → ℝ := fun x => a (Fin.last k) * x (Fin.last k)
    have hsum_eq : (fun x : Fin (k + 1) → ℝ => ∑ j : Fin (k + 1), a j * x j) = X + Y := by
      funext x; exact Fin.sum_univ_castSucc (fun j => a j * x j)
    rw [hsum_eq]
    have hind_all : iIndepFun (fun (j : Fin (k + 1)) (x : Fin (k + 1) → ℝ) => x j) P :=
      iIndepFun_pi fun _ => aemeasurable_id
    let S₁ : Finset (Fin (k + 1)) := Finset.univ.image Fin.castSucc
    let S₂ : Finset (Fin (k + 1)) := {Fin.last k}
    have hdisj : Disjoint S₁ S₂ := by
      simp [S₁, S₂]
    have hind_sets := hind_all.indepFun_finset S₁ S₂ hdisj (fun j => measurable_pi_apply j)
    have hX_meas : Measurable (fun f : (i : S₁) → ℝ =>
        ∑ j : Fin k, a j.castSucc * f ⟨j.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) :=
      Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_pi_apply _)
    have hY_meas : Measurable (fun f : (i : S₂) → ℝ =>
        a (Fin.last k) * f ⟨Fin.last k, by simp [S₂]⟩) :=
      measurable_const.mul (measurable_pi_apply _)
    have hind_XY : IndepFun X Y P := hind_sets.comp hX_meas hY_meas
    have hproj : MeasurePreserving (fun (x : Fin (k + 1) → ℝ) (j : Fin k) => x j.castSucc) P
        (Measure.pi fun j : Fin k => gaussianReal (m j.castSucc) 1) := by
      have h1 := measurePreserving_piFinSuccAbove (fun j : Fin (k + 1) => gaussianReal (m j) 1) (Fin.last k)
      have h2 := MeasureTheory.measurePreserving_snd (μ := gaussianReal (m (Fin.last k)) 1)
        (ν := Measure.pi fun j : Fin k => gaussianReal (m ((Fin.last k).succAbove j)) 1)
      have hcomp := h2.comp h1
      convert hcomp using 1
      · funext x j; simp [MeasurableEquiv.piFinSuccAbove, Fin.init]
      · congr 1; funext j; simp [Fin.succAbove_last]
    have hX_m : Measurable X := Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j.castSucc)
    have hlawX : HasLaw X (gaussianReal (∑ j : Fin k, a j.castSucc * m j.castSucc)
        (Real.toNNReal (∑ j : Fin k, (a j.castSucc) ^ 2))) P := by
      refine ⟨hX_m.aemeasurable, ?_⟩
      have hfact : X = (fun z : Fin k → ℝ => ∑ j : Fin k, a j.castSucc * z j) ∘ (fun x j => x j.castSucc) := rfl
      have hlin_m : Measurable (fun z : Fin k → ℝ => ∑ j : Fin k, a j.castSucc * z j) :=
        Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
      have hproj_m : Measurable (fun (x : Fin (k + 1) → ℝ) (j : Fin k) => x j.castSucc) :=
        measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc
      rw [hfact, ← Measure.map_map hlin_m hproj_m, hproj.map_eq]
      exact ih (fun j => m j.castSucc) (fun j => a j.castSucc)
    have hY_m : Measurable Y := measurable_const.mul (measurable_pi_apply (Fin.last k))
    have hlawY : HasLaw Y (gaussianReal (a (Fin.last k) * m (Fin.last k))
        (Real.toNNReal ((a (Fin.last k)) ^ 2))) P := by
      refine ⟨hY_m.aemeasurable, ?_⟩
      have hmp := measurePreserving_eval (fun j : Fin (k + 1) => gaussianReal (m j) 1) (Fin.last k)
      have hfact : Y = (fun r : ℝ => a (Fin.last k) * r) ∘ (Function.eval (Fin.last k)) := rfl
      rw [hfact, ← Measure.map_map (by fun_prop : Measurable fun r : ℝ => a (Fin.last k) * r)
            (measurable_pi_apply (Fin.last k)), hmp.map_eq]
      have hmul := gaussianReal_map_const_mul (μ := m (Fin.last k)) (v := 1) (a (Fin.last k))
      convert hmul using 2
      ext; simp [Real.coe_toNNReal _ (sq_nonneg _)]
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind_XY hlawX hlawY
    convert hadd using 1
    · congr 1
      · exact Fin.sum_univ_castSucc (fun j => a j * m j)
      · ext
        rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            NNReal.coe_add,
            Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.coe_toNNReal _ (sq_nonneg _)]
        exact Fin.sum_univ_castSucc (fun j => (a j) ^ 2)

/-- Product-Gaussian Neyman–Pearson collapse:
`T(∏_j N(0, 1), ∏_j N(μ_j, 1))(α) = G_{√(∑_j μ_j²)}(α)` for all `α ∈ [0, 1]`. -/
theorem gaussian_pi_tradeoff_eq {k : ℕ} (μ : Fin k → ℝ) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      tradeoffFn (Measure.pi fun _ : Fin k => gaussianReal 0 1)
                 (Measure.pi fun j : Fin k => gaussianReal (μ j) 1) α =
        gaussianTradeoff (Real.sqrt (∑ j : Fin k, (μ j) ^ 2)) α := by
  let P := Measure.pi fun _ : Fin k => gaussianReal 0 1
  let Q := Measure.pi fun j : Fin k => gaussianReal (μ j) 1
  let s : ℝ := Real.sqrt (∑ j : Fin k, (μ j) ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hsum0 : ∑ j : Fin k, (μ j) ^ 2 = 0 := by
      have h1 : s ^ 2 = ∑ j : Fin k, (μ j) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [← hs0] at h1; linarith
    have hμ0 : ∀ j : Fin k, μ j = 0 := fun j => by
      have hsq : (μ j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hsq
    have hQeq : Q = P := by
      dsimp only [P, Q]; congr 1; funext j; rw [hμ0 j]
    intro α hα
    change tradeoffFn P Q α = gaussianTradeoff s α
    rw [hQeq, ← hs0]
    unfold gaussianTradeoff
    rw [tradeoffFn_self P hα, tradeoffFn_self (gaussianReal 0 1) hα]
  · let a : Fin k → ℝ := fun j => μ j / s
    let L : (Fin k → ℝ) → ℝ := fun x => ∑ j : Fin k, a j * x j
    have hL_meas : Measurable L := Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_pi_apply _)
    have ha_sq : ∑ j : Fin k, (a j) ^ 2 = 1 := by
      have hsum_sq : ∑ j : Fin k, (μ j) ^ 2 = s ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      have : ∑ j : Fin k, (μ j / s) ^ 2 = (∑ j : Fin k, (μ j) ^ 2) / s ^ 2 := by
        simp_rw [div_pow]; rw [Finset.sum_div]
      rw [this, hsum_sq, div_self (pow_ne_zero 2 hs_pos.ne')]
    have ha_dot : ∑ j : Fin k, a j * μ j = s := by
      have hsum_sq : ∑ j : Fin k, (μ j) ^ 2 = s ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      have : ∑ j : Fin k, (μ j / s) * μ j = (∑ j : Fin k, (μ j) ^ 2) / s := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hsum_sq, sq, mul_div_cancel_right₀ s hs_pos.ne']
    have hvar1 : Real.toNNReal (∑ j : Fin k, (a j) ^ 2) = 1 := by
      rw [ha_sq]; exact Real.toNNReal_one
    have hmapP : P.map L = gaussianReal 0 1 := by
      have h := gaussianReal_pi_map_linear (fun _ : Fin k => (0 : ℝ)) a
      rw [hvar1] at h
      simpa only [mul_zero, Finset.sum_const_zero] using h
    have hmapQ : Q.map L = gaussianReal s 1 := by
      have h := gaussianReal_pi_map_linear μ a
      rw [hvar1, ha_dot] at h
      exact h
    -- Express `Q` as a density wrt `P`: `dQ/dP (x) = exp(s * L(x) - s^2 / 2)`.
    have hQ_dens : Q = P.withDensity (fun x => ENNReal.ofReal (Real.exp (s * L x - s ^ 2 / 2))) := by
      have hdens_1d : ∀ (m : ℝ), gaussianReal m 1 =
          (gaussianReal 0 1).withDensity (fun t => ENNReal.ofReal (Real.exp (m * t - m ^ 2 / 2))) := fun m => by
        rw [gaussianReal_of_var_ne_zero m one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
            ← withDensity_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
        congr 1; funext t
        simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hprod_eq : ∀ x : Fin k → ℝ,
          ENNReal.ofReal (Real.exp (s * L x - s ^ 2 / 2)) =
            ∏ j : Fin k, ENNReal.ofReal (Real.exp (μ j * x j - (μ j) ^ 2 / 2)) := fun x => by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le), ← Real.exp_sum]
        congr 2
        have h1 : s * L x = ∑ j : Fin k, μ j * x j := by
          dsimp only [L, a]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by field_simp [hs_pos.ne']
        have h2 : s ^ 2 / 2 = ∑ j : Fin k, (μ j) ^ 2 / 2 := by
          rw [← Finset.sum_div, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        rw [h1, h2, Finset.sum_sub_distrib]
      refine Measure.pi_eq fun sets hsets => ?_
      have hmeas_w : Measurable (fun x : Fin k → ℝ => ENNReal.ofReal (Real.exp (s * L x - s ^ 2 / 2))) := by
        exact ((measurable_const.mul hL_meas).sub measurable_const).exp.ennreal_ofReal
      rw [withDensity_apply _ (MeasurableSet.univ_pi hsets),
          ← lintegral_indicator (MeasurableSet.univ_pi hsets)]
      have hind_eq : (univ.pi sets).indicator (fun x : Fin k → ℝ => ENNReal.ofReal (Real.exp (s * L x - s ^ 2 / 2))) =
          fun x => ∏ j : Fin k, (sets j).indicator (fun t => ENNReal.ofReal (Real.exp (μ j * t - (μ j) ^ 2 / 2))) (x j) := by
        funext x
        by_cases hx : x ∈ univ.pi sets
        · rw [Set.indicator_of_mem hx, hprod_eq x]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Set.indicator_of_mem (hx j trivial)]
        · rw [Set.indicator_of_notMem hx]
          simp only [Set.mem_univ_pi, not_forall] at hx
          obtain ⟨j₀, hj₀⟩ := hx
          exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm
      rw [hind_eq, lintegral_pi_prod_real _ _ (fun j => ((by fun_prop : Measurable fun t => ENNReal.ofReal (Real.exp (μ j * t - (μ j) ^ 2 / 2)))).indicator (hsets j))]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [lintegral_indicator (hsets j), hdens_1d (μ j), withDensity_apply _ (hsets j)]
    -- Prove equality on `(0, 1)` first, then extend to `[0, 1]` by continuity!
    have heq_open : ∀ α ∈ Ioo (0 : ℝ) 1, tradeoffFn P Q α = gaussianTradeoff s α := by
      intro α hα
      apply le_antisymm
      · unfold gaussianTradeoff
        rw [← hmapP, ← hmapQ]
        exact tradeoffFn_le_map P Q hL_meas hα.1.le
      · obtain ⟨z, hz⟩ := exists_stdNormalCDF_eq (p := 1 - α) ⟨by linarith [hα.2], by linarith [hα.1]⟩
        have hα_eq : 1 - stdNormalCDF z = α := by linarith
        rw [← hα_eq, gaussianTradeoff_one_sub_cdf hs_nn z]
        let A : Set (Fin k → ℝ) := L ⁻¹' Iic z
        let B : Set (Fin k → ℝ) := L ⁻¹' Ioi z
        have hAm : MeasurableSet A := measurableSet_Iic.preimage hL_meas
        have hBm : MeasurableSet B := measurableSet_Ioi.preimage hL_meas
        have hPB : P.real B = 1 - stdNormalCDF z := by
          rw [Measure.real, ← Measure.map_apply hL_meas measurableSet_Ioi, hmapP]
          have h1 : stdNormalCDF z + (gaussianReal 0 1).real (Ioi z) = 1 := by
            unfold stdNormalCDF
            rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
                  not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
                Iic_union_Ioi, Measure.real, measure_univ, ENNReal.toReal_one]
          change (gaussianReal 0 1).real (Ioi z) = _
          linarith
        have hQB : Q.real B = 1 - stdNormalCDF (z - s) := by
          rw [Measure.real, ← Measure.map_apply hL_meas measurableSet_Ioi, hmapQ]
          have h1 : (gaussianReal s 1).real (Iic z) + (gaussianReal s 1).real (Ioi z) = 1 := by
            rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
                  not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
                Iic_union_Ioi, Measure.real, measure_univ, ENNReal.toReal_one]
          rw [gaussianReal_Iic_eq_stdNormalCDF] at h1
          change (gaussianReal s 1).real (Ioi z) = _
          linarith
        let l : ℝ := Real.exp (s * z - s ^ 2 / 2)
        have hl_pos : 0 < l := Real.exp_pos _
        have hdom_A : Q.restrict A ≤ ENNReal.ofReal l • P.restrict A := by
          rw [hQ_dens, restrict_withDensity hAm]
          have hsmul : ENNReal.ofReal l • P.restrict A = (P.restrict A).withDensity (fun _ => ENNReal.ofReal l) := by
            rw [withDensity_const]
          rw [hsmul]
          refine withDensity_mono ?_
          filter_upwards [ae_restrict_mem hAm] with x hx
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hx' : L x ≤ z := hx
          nlinarith
        have hdom_B : ENNReal.ofReal l • P.restrict B ≤ Q.restrict B := by
          rw [hQ_dens, restrict_withDensity hBm]
          have hsmul : ENNReal.ofReal l • P.restrict B = (P.restrict B).withDensity (fun _ => ENNReal.ofReal l) := by
            rw [withDensity_const]
          rw [hsmul]
          refine withDensity_mono ?_
          filter_upwards [ae_restrict_mem hBm] with x hx
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hx' : z < L x := hx
          nlinarith
        unfold tradeoffFn
        refine le_csInf ⟨1, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩,
          by simp [(stdNormalCDF_mem_Ioo z).2.le], by simp⟩ ?_
        rintro r ⟨φ, hφm, hφ01, hφP, rfl⟩
        have hiP : Integrable φ P := Integrable.of_bound hφm.aestronglyMeasurable 1
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]; exact (hφ01 x).2)
        have hiQ : Integrable φ Q := Integrable.of_bound hφm.aestronglyMeasurable 1
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]; exact (hφ01 x).2)
        have hleft : ∫ x in A, φ x ∂Q ≤ l * ∫ x in A, φ x ∂P := by
          have hlint := lintegral_mono' hdom_A (le_refl (fun x => ENNReal.ofReal (φ x)))
          rw [lintegral_smul_measure, smul_eq_mul,
              ← ofReal_integral_eq_lintegral_ofReal hiQ.restrict (ae_of_all _ fun x => (hφ01 x).1),
              ← ofReal_integral_eq_lintegral_ofReal hiP.restrict (ae_of_all _ fun x => (hφ01 x).1),
              ← ENNReal.ofReal_mul hl_pos.le] at hlint
          exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hl_pos.le (integral_nonneg fun x => (hφ01 x).1))).mp hlint
        have hright : l * ∫ x in B, (1 - φ x) ∂P ≤ ∫ x in B, (1 - φ x) ∂Q := by
          have hlint := lintegral_mono' hdom_B (le_refl (fun x => ENNReal.ofReal (1 - φ x)))
          have hi1P : Integrable (fun x => 1 - φ x) (P.restrict B) := ((integrable_const 1).sub hiP).restrict
          have hi1Q : Integrable (fun x => 1 - φ x) (Q.restrict B) := ((integrable_const 1).sub hiQ).restrict
          rw [lintegral_smul_measure, smul_eq_mul,
              ← ofReal_integral_eq_lintegral_ofReal hi1P (ae_of_all _ fun x => sub_nonneg.mpr (hφ01 x).2),
              ← ofReal_integral_eq_lintegral_ofReal hi1Q (ae_of_all _ fun x => sub_nonneg.mpr (hφ01 x).2),
              ← ENNReal.ofReal_mul hl_pos.le] at hlint
          exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => sub_nonneg.mpr (hφ01 x).2)).mp hlint
        have hdisj : Disjoint A B :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)
        have hunion : A ∪ B = univ := by
          ext x; simp only [A, B, mem_union, mem_preimage, mem_Iic, mem_Ioi, mem_univ, iff_true]
          exact le_or_gt (L x) z
        have hspP : ∫ x, φ x ∂P = (∫ x in A, φ x ∂P) + ∫ x in B, φ x ∂P := by
          rw [← setIntegral_union hdisj hBm hiP.integrableOn hiP.integrableOn, hunion, setIntegral_univ]
        have hspQ : ∫ x, φ x ∂Q = (∫ x in A, φ x ∂Q) + ∫ x in B, φ x ∂Q := by
          rw [← setIntegral_union hdisj hBm hiQ.integrableOn hiQ.integrableOn, hunion, setIntegral_univ]
        have h1P : ∫ x in B, (1 - φ x) ∂P = (1 - stdNormalCDF z) - ∫ x in B, φ x ∂P := by
          rw [integral_sub (integrable_const 1).restrict hiP.restrict, setIntegral_const, smul_eq_mul, mul_one, hPB]
        have h1Q : ∫ x in B, (1 - φ x) ∂Q = (1 - stdNormalCDF (z - s)) - ∫ x in B, φ x ∂Q := by
          rw [integral_sub (integrable_const 1).restrict hiQ.restrict, setIntegral_const, smul_eq_mul, mul_one, hQB]
        rw [h1P, h1Q] at hright
        nlinarith
    intro α hα
    rcases eq_or_lt_of_le hα.1 with rfl | hα0
    · -- At `α = 0`: both sides are continuous on `[0, 1]` and agree on `(0, 1)`.
      have hcont1 := (continuousOn_tradeoffFn P Q 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self
      have hcont2 := ((isContinuousTradeoff_gaussianTradeoff s).2 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self
      have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
        exact nhdsGT_neBot 0
      exact tendsto_nhds_unique (hcont1.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact heq_open t ht)) hcont2
    · rcases eq_or_lt_of_le hα.2 with rfl | hα1
      · rw [validTradeoff_f_one_eq_zero (isValidTradeoff_tradeoffFn P Q),
            validTradeoff_f_one_eq_zero (isContinuousTradeoff_gaussianTradeoff s).1]
      · exact heq_open α ⟨hα0, hα1⟩

/-- **Exact Gaussian Tensor Identity (Dong–Roth–Su Cor. 3.3 / Paper 3 Section 2)**:
for any `k : ℕ` and nonnegative per-round privacy parameters `μ : Fin k → ℝ`,
`(G_{μ₁} ⊗ ⋯ ⊗ G_{μₖ})(α) = G_{√(∑_j μ_j²)}(α)` for every `α ∈ [0, 1]`. -/
theorem tensorTradeoff_gaussian {k : ℕ} (μ : Fin k → ℝ) (hμ : ∀ j, 0 ≤ μ j) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      tensorTradeoff k (fun j => gaussianTradeoff (μ j))
        (fun j => isContinuousTradeoff_gaussianTradeoff (μ j)) α =
        gaussianTradeoff (Real.sqrt (∑ j : Fin k, (μ j) ^ 2)) α := by
  let Tmap : ℝ → ℝ := fun x => 1 - stdNormalCDF x
  have hTmap_meas : Measurable Tmap := (continuous_const.sub stdNormalCDF_continuous).measurable
  have hTmap_mem : ∀ x, Tmap x ∈ Ioo (0 : ℝ) 1 := fun x =>
    ⟨by linarith [(stdNormalCDF_mem_Ioo x).2], by linarith [(stdNormalCDF_mem_Ioo x).1]⟩
  let Tinv : ℝ → ℝ := fun u =>
    if h : u ∈ Ioo (0 : ℝ) 1 then
      (exists_stdNormalCDF_eq (p := 1 - u) ⟨by linarith [h.2], by linarith [h.1]⟩).choose
    else 0
  have hTinv_spec : ∀ {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1), stdNormalCDF (Tinv u) = 1 - u := by
    intro u hu
    simp only [Tinv, hu, ↓reduceDIte]
    exact (exists_stdNormalCDF_eq (p := 1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).choose_spec
  have hTinv_left : ∀ x : ℝ, Tinv (Tmap x) = x := fun x => by
    apply stdNormalCDF_strictMono.injective
    rw [hTinv_spec (hTmap_mem x)]
    dsimp only [Tmap]; ring
  have hTinv_meas : Measurable Tinv := by
    refine measurable_of_Iic fun x => ?_
    have hpre : Tinv ⁻¹' Iic x =
        (Ioo (0 : ℝ) 1 ∩ Ici (Tmap x)) ∪ (if 0 ≤ x then (Ioo (0 : ℝ) 1)ᶜ else ∅) := by
      ext u
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ici, hu, true_and]
        have hnot : u ∉ (if 0 ≤ x then (Ioo (0 : ℝ) 1)ᶜ else ∅) := by
          split_ifs <;> simp [hu]
        simp only [hnot, or_false]
        rw [← stdNormalCDF_strictMono.le_iff_le, hTinv_spec hu]
        dsimp only [Tmap]; constructor <;> intro h <;> linarith
      · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, hu, false_and, false_or]
        simp only [Tinv, hu, ↓reduceDIte]
        split_ifs with hx0 <;> simp [hu, hx0]
    rw [hpre]
    refine (measurableSet_Ioo.inter measurableSet_Ici).union ?_
    split_ifs
    · exact measurableSet_Ioo.compl
    · exact MeasurableSet.empty
  have hmap_Q : ∀ (m : ℝ), 0 ≤ m →
      (gaussianReal m 1).map Tmap = canonicalQ (gaussianTradeoff m) (isContinuousTradeoff_gaussianTradeoff m) := by
    intro m hm
    refine Measure.ext_of_Iic _ _ fun a => ?_
    rw [Measure.map_apply hTmap_meas measurableSet_Iic]
    unfold canonicalQ
    rw [(canonicalStieltjes (gaussianTradeoff m) (isContinuousTradeoff_gaussianTradeoff m)).measure_Iic
          (canonicalStieltjes_tendsto_atBot _) a, sub_zero]
    by_cases ha0 : a < 0
    · rw [canonicalStieltjes_apply_of_neg _ ha0, ENNReal.ofReal_zero]
      have hemp : Tmap ⁻¹' Iic a = ∅ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        linarith [(hTmap_mem x).1]
      rw [hemp, measure_empty]
    · by_cases ha1 : a ≤ 1
      · have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp ha0, ha1⟩
        rw [canonicalStieltjes_apply_of_mem_Icc _ ha_mem]
        rcases eq_or_lt_of_le ha_mem.1 with rfl | ha_pos
        · rw [gaussianTradeoff_zero_eq_one, sub_self, ENNReal.ofReal_zero]
          have hemp : Tmap ⁻¹' Iic (0 : ℝ) = ∅ := by
            ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
            linarith [(hTmap_mem x).1]
          rw [hemp, measure_empty]
        · rcases eq_or_lt_of_le ha1 with rfl | ha_lt1
          · rw [validTradeoff_f_one_eq_zero (isContinuousTradeoff_gaussianTradeoff m).1, sub_zero, ENNReal.ofReal_one]
            have huniv : Tmap ⁻¹' Iic (1 : ℝ) = univ := by
              ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
              exact (hTmap_mem x).2.le
            rw [huniv, measure_univ]
          · obtain ⟨z, hz⟩ := exists_stdNormalCDF_eq (p := 1 - a) ⟨by linarith, by linarith⟩
            have hpre : Tmap ⁻¹' Iic a = Ici z := by
              ext x
              simp only [mem_preimage, mem_Iic, mem_Ici, Tmap]
              have hle_iff : z ≤ x ↔ stdNormalCDF z ≤ stdNormalCDF x :=
                stdNormalCDF_strictMono.le_iff_le.symm
              rw [hle_iff, hz]
              constructor <;> intro h <;> linarith
            rw [hpre]
            have ha_eq : 1 - stdNormalCDF z = a := by linarith
            rw [← ha_eq, gaussianTradeoff_one_sub_cdf hm z]
            have hici_eq : (gaussianReal m 1) (Ici z) = (gaussianReal m 1) (Ioi z) := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal m 1) (Ici z)),
                  ← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal m 1) (Ioi z))]
              congr 1
              exact (gaussianReal_apply_eq_integral m measurableSet_Ici).trans
                ((integral_Ici_eq_integral_Ioi).trans (gaussianReal_apply_eq_integral m measurableSet_Ioi).symm)
            rw [hici_eq, ← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal m 1) (Ioi z))]
            congr 1
            have h1 : (gaussianReal m 1).real (Iic z) + (gaussianReal m 1).real (Ioi z) = 1 := by
              rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
                    not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
                  Iic_union_Ioi, Measure.real, measure_univ, ENNReal.toReal_one]
            rw [gaussianReal_Iic_eq_stdNormalCDF] at h1
            change (gaussianReal m 1).real (Ioi z) = _
            linarith
      · rw [canonicalStieltjes_apply_of_gt_one _ (not_le.mp ha1), ENNReal.ofReal_one]
        have huniv : Tmap ⁻¹' Iic a = univ := by
          ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
          linarith [(hTmap_mem x).2, not_le.mp ha1]
        rw [huniv, measure_univ]
  have hmap_P : (gaussianReal 0 1).map Tmap = canonicalP := by
    have h0 := hmap_Q 0 le_rfl
    have heq : canonicalQ (gaussianTradeoff 0) (isContinuousTradeoff_gaussianTradeoff 0) = canonicalP := by
      refine Measure.ext_of_Iic _ _ fun a => ?_
      unfold canonicalP canonicalQ
      rw [(canonicalStieltjes _ _).measure_Iic (canonicalStieltjes_tendsto_atBot _) a,
          (canonicalStieltjes _ _).measure_Iic (canonicalStieltjes_tendsto_atBot _) a, sub_zero, sub_zero]
      by_cases ha0 : a < 0
      · rw [canonicalStieltjes_apply_of_neg _ ha0, canonicalStieltjes_apply_of_neg _ ha0]
      · by_cases ha1 : a ≤ 1
        · have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp ha0, ha1⟩
          rw [canonicalStieltjes_apply_of_mem_Icc _ ha_mem, canonicalStieltjes_apply_of_mem_Icc _ ha_mem]
          have hg0 : gaussianTradeoff 0 a = idTradeoff a := tradeoffFn_self (gaussianReal 0 1) ha_mem
          rw [hg0]
        · rw [canonicalStieltjes_apply_of_gt_one _ (not_le.mp ha1), canonicalStieltjes_apply_of_gt_one _ (not_le.mp ha1)]
    exact h0.trans heq
  have hinv_P : canonicalP.map Tinv = gaussianReal 0 1 := by
    rw [← hmap_P, Measure.map_map hTinv_meas hTmap_meas]
    have hid : Tinv ∘ Tmap = id := funext hTinv_left
    rw [hid, Measure.map_id]
  have hinv_Q : ∀ (j : Fin k),
      (canonicalQ (gaussianTradeoff (μ j)) (isContinuousTradeoff_gaussianTradeoff (μ j))).map Tinv =
        gaussianReal (μ j) 1 := fun j => by
    rw [← hmap_Q (μ j) (hμ j), Measure.map_map hTinv_meas hTmap_meas]
    have hid : Tinv ∘ Tmap = id := funext hTinv_left
    rw [hid, Measure.map_id]
  let TmapPi : (Fin k → ℝ) → (Fin k → ℝ) := fun x j => Tmap (x j)
  let TinvPi : (Fin k → ℝ) → (Fin k → ℝ) := fun u j => Tinv (u j)
  have hTmapPi_meas : Measurable TmapPi := measurable_pi_iff.mpr fun j => hTmap_meas.comp (measurable_pi_apply j)
  have hTinvPi_meas : Measurable TinvPi := measurable_pi_iff.mpr fun j => hTinv_meas.comp (measurable_pi_apply j)
  have hpi_mapP : (Measure.pi fun _ : Fin k => gaussianReal 0 1).map TmapPi =
      Measure.pi fun _ : Fin k => canonicalP := by
    have : ∀ j : Fin k, IsProbabilityMeasure ((gaussianReal 0 1).map Tmap) := fun _ => by rw [hmap_P]; infer_instance
    rw [Measure.pi_map_pi (fun _ => hTmap_meas.aemeasurable)]
    congr 1; funext _; exact hmap_P
  have hpi_mapQ : (Measure.pi fun j : Fin k => gaussianReal (μ j) 1).map TmapPi =
      Measure.pi fun j : Fin k => canonicalQ (gaussianTradeoff (μ j)) (isContinuousTradeoff_gaussianTradeoff (μ j)) := by
    have : ∀ j : Fin k, IsProbabilityMeasure ((gaussianReal (μ j) 1).map Tmap) := fun j => by rw [hmap_Q (μ j) (hμ j)]; infer_instance
    rw [Measure.pi_map_pi (fun _ => hTmap_meas.aemeasurable)]
    congr 1; funext j; exact hmap_Q (μ j) (hμ j)
  have hpi_invP : (Measure.pi fun _ : Fin k => canonicalP).map TinvPi =
      Measure.pi fun _ : Fin k => gaussianReal 0 1 := by
    have : ∀ j : Fin k, IsProbabilityMeasure (canonicalP.map Tinv) := fun _ => by rw [hinv_P]; infer_instance
    rw [Measure.pi_map_pi (fun _ => hTinv_meas.aemeasurable)]
    congr 1; funext _; exact hinv_P
  have hpi_invQ : (Measure.pi fun j : Fin k => canonicalQ (gaussianTradeoff (μ j)) (isContinuousTradeoff_gaussianTradeoff (μ j))).map TinvPi =
      Measure.pi fun j : Fin k => gaussianReal (μ j) 1 := by
    have : ∀ j : Fin k, IsProbabilityMeasure ((canonicalQ (gaussianTradeoff (μ j)) (isContinuousTradeoff_gaussianTradeoff (μ j))).map Tinv) :=
      fun j => by rw [hinv_Q j]; infer_instance
    rw [Measure.pi_map_pi (fun _ => hTinv_meas.aemeasurable)]
    congr 1; funext j; exact hinv_Q j
  intro α hα
  rw [← gaussian_pi_tradeoff_eq μ α hα]
  apply le_antisymm
  · unfold tensorTradeoff
    rw [← hpi_invP, ← hpi_invQ]
    exact tradeoffFn_le_map _ _ hTinvPi_meas hα.1
  · unfold tensorTradeoff
    rw [← hpi_mapP, ← hpi_mapQ]
    exact tradeoffFn_le_map _ _ hTmapPi_meas hα.1

/-- Homogeneous `√k` Gaussian tensor law: `(G_μ)^{\otimes k} = G_{√k · μ}` on `[0, 1]` for `μ ≥ 0`. -/
theorem tensorTradeoff_gaussian_const (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      tensorTradeoff k (fun _ : Fin k => gaussianTradeoff μ)
        (fun _ => isContinuousTradeoff_gaussianTradeoff μ) α =
        gaussianTradeoff (Real.sqrt (k : ℝ) * μ) α := by
  intro α hα
  rw [tensorTradeoff_gaussian (fun _ : Fin k => μ) (fun _ => hμ) α hα]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hμ]

end CanonicalPairAndTensor

/-!
## Section 3: Test-Local Bathtub `Q̃*`, Exact Unconditional `f`-Privacy, Layer-Cake Gap & LP Optimality
-/

section TestLocalBathtub

variable {Y : Type*} [Fintype Y]

/-- Finite expectation `E_P[g] = ∑ y, P(y) * g(y)` for a `PMF` on a finite alphabet `Y`. -/
noncomputable def pmfExpect (P : PMF Y) (g : Y → ℝ) : ℝ :=
  ∑ y : Y, (P y).toReal * g y

/-- Superlevel probability `P_P[E > t] = ∑_{E(y) > t} P(y)` on a finite alphabet `Y`. -/
noncomputable def pmfTailProb (P : PMF Y) (E : Y → ℝ) (t : ℝ) : ℝ :=
  ∑ y : Y, if t < E y then (P y).toReal else 0

/-- Sublevel probability `P_P[E ≤ t] = ∑_{E(y) ≤ t} P(y)` on a finite alphabet `Y`. -/
noncomputable def pmfLeProb (P : PMF Y) (E : Y → ℝ) (t : ℝ) : ℝ :=
  ∑ y : Y, if E y ≤ t then (P y).toReal else 0

/-- Event probability `P_P[C = true]` for a deterministic Boolean test `C : Y → Bool`. -/
noncomputable def pmfBoolProb (P : PMF Y) (C : Y → Bool) : ℝ :=
  ∑ y : Y, if C y then (P y).toReal else 0

lemma pmf_sum_toReal (P : PMF Y) : ∑ y : Y, (P y).toReal = 1 := by
  have htsum : ∑ y : Y, P y = 1 := by
    have := P.tsum_coe
    rwa [tsum_fintype] at this
  have hne : ∀ y ∈ (Finset.univ : Finset Y), P y ≠ ⊤ := fun y _ => P.apply_ne_top y
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

lemma integral_pmf_toMeasure [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P : PMF Y) (g : Y → ℝ) :
    ∫ y, g y ∂P.toMeasure = pmfExpect P g := by
  rw [integral_fintype Integrable.of_finite]
  unfold pmfExpect
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton P y (measurableSet_singleton y), smul_eq_mul]

lemma pmfTailProb_add_leProb (P : PMF Y) (E : Y → ℝ) (t : ℝ) :
    pmfTailProb P E t + pmfLeProb P E t = 1 := by
  unfold pmfTailProb pmfLeProb
  rw [← Finset.sum_add_distrib]
  calc ∑ y : Y, ((if t < E y then (P y).toReal else 0) + (if E y ≤ t then (P y).toReal else 0))
      = ∑ y : Y, (P y).toReal := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : t < E y
        · simp [h, not_le.mpr h]
        · simp [h, not_lt.mp h]
    _ = 1 := pmf_sum_toReal P

lemma pmfTailProb_mem_Icc (P : PMF Y) (E : Y → ℝ) (t : ℝ) :
    pmfTailProb P E t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun y _ => by split_ifs <;> positivity, ?_⟩
  calc pmfTailProb P E t ≤ ∑ y : Y, (P y).toReal :=
        Finset.sum_le_sum fun y _ => by split_ifs <;> simp [ENNReal.toReal_nonneg]
    _ = 1 := pmf_sum_toReal P

lemma pmfLeProb_mem_Icc (P : PMF Y) (E : Y → ℝ) (t : ℝ) :
    pmfLeProb P E t ∈ Icc (0 : ℝ) 1 := by
  have h1 := pmfTailProb_add_leProb P E t
  have h2 := pmfTailProb_mem_Icc P E t
  exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

lemma pmfBoolProb_mem_Icc (P : PMF Y) (C : Y → Bool) :
    pmfBoolProb P C ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun y _ => by split_ifs <;> positivity, ?_⟩
  calc pmfBoolProb P C ≤ ∑ y : Y, (P y).toReal :=
        Finset.sum_le_sum fun y _ => by split_ifs <;> simp [ENNReal.toReal_nonneg]
    _ = 1 := pmf_sum_toReal P

lemma pmfTailProb_antitone (P : PMF Y) (E : Y → ℝ) : Antitone (pmfTailProb P E) := by
  intro s t hst
  unfold pmfTailProb
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases ht : t < E y
  · have hs : s < E y := lt_of_le_of_lt hst ht
    simp [hs, ht]
  · by_cases hs : s < E y
    · simp [hs, ht, ENNReal.toReal_nonneg]
    · simp [hs, ht]

/-- Layer-cake identity on a finite alphabet `Y`: for any `E : Y → [0, B]` with `0 ≤ B`,
`E_P[E] = ∫_0^B P_P[E > t] dt`. -/
theorem pmfExpect_eq_integral_tailProb (P : PMF Y) (E : Y → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hE0 : ∀ y, 0 ≤ E y) (hEB : ∀ y, E y ≤ B) :
    pmfExpect P E = ∫ t in (0 : ℝ)..B, pmfTailProb P E t := by
  unfold pmfTailProb pmfExpect
  have hterm : ∀ y : Y,
      IntegrableOn (fun t : ℝ => if t < E y then (P y).toReal else 0) (Ioc 0 B) volume ∧
      ∫ t in Ioc (0 : ℝ) B, (if t < E y then (P y).toReal else 0) = (P y).toReal * E y := by
    intro y
    have heq : EqOn (fun t : ℝ => if t < E y then (P y).toReal else 0)
        ((Ioo (0 : ℝ) (E y)).indicator (fun _ => (P y).toReal)) (Ioc 0 B) := by
      intro t ht
      simp only [Set.indicator_apply, Set.mem_Ioo]
      by_cases h : t < E y
      · simp [h, ht.1]
      · simp [h]
    have hint_ind : IntegrableOn
        ((Ioo (0 : ℝ) (E y)).indicator (fun _ => (P y).toReal)) (Ioc 0 B) volume :=
      (integrableOn_const (by simp : volume (Ioc (0 : ℝ) B) ≠ ∞)).indicator measurableSet_Ioo
    have hint : IntegrableOn (fun t : ℝ => if t < E y then (P y).toReal else 0) (Ioc 0 B) volume :=
      hint_ind.congr_fun (fun t ht => (heq ht).symm) measurableSet_Ioc
    refine ⟨hint, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_indicator measurableSet_Ioo]
    have hinter : Ioc (0 : ℝ) B ∩ Ioo 0 (E y) = Ioo 0 (E y) :=
      Set.inter_eq_right.mpr fun t ht => ⟨ht.1, le_trans ht.2.le (hEB y)⟩
    rw [hinter, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal (hE0 y), mul_comm]
  rw [intervalIntegral.integral_of_le hB,
      integral_finsetSum Finset.univ (fun y _ => (hterm y).1)]
  exact Finset.sum_congr rfl fun y _ => ((hterm y).2).symm

/-- Maximum score `E_max = max_{y ∈ Y} E(y)` on a nonempty finite alphabet `Y`. -/
noncomputable def scoreMax [Nonempty Y] (E : Y → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty E

lemma le_scoreMax [Nonempty Y] (E : Y → ℝ) (y : Y) : E y ≤ scoreMax E :=
  Finset.le_sup' E (Finset.mem_univ y)

lemma scoreMax_mem_Icc [Nonempty Y] {E : Y → ℝ} (hE : ∀ y, E y ∈ Icc (0 : ℝ) 1) :
    scoreMax E ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ⟨le_trans (hE y₀).1 (le_scoreMax E y₀),
    Finset.sup'_le _ _ fun y _ => (hE y).2⟩

/-- Descending enumeration `y_(0), …, y_(N-1)` of `Y` by score `E`:
`i ≤ j → E(y_(j)) ≤ E(y_(i))`. -/
noncomputable def bathtubOrder (E : Y → ℝ) : Fin (Fintype.card Y) ≃ Y :=
  let e := (Fintype.equivFin Y).symm
  (Tuple.sort (fun i : Fin (Fintype.card Y) => OrderDual.toDual (E (e i)))).trans e

lemma bathtubOrder_antitone (E : Y → ℝ) : Antitone (E ∘ bathtubOrder E) := by
  intro i j hij
  exact Tuple.monotone_sort (fun k => OrderDual.toDual (E ((Fintype.equivFin Y).symm k))) hij

lemma bathtubOrder_zero_eq_scoreMax [Nonempty Y] (E : Y → ℝ) :
    E (bathtubOrder E ⟨0, Fintype.card_pos⟩) = scoreMax E := by
  apply le_antisymm (le_scoreMax E _)
  refine Finset.sup'_le _ _ fun y _ => ?_
  have h := bathtubOrder_antitone E (show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card Y)) ≤
    (bathtubOrder E).symm y from Fin.zero_le _)
  simpa using h

/-- Cumulative `P`-mass prefix `s_r = ∑_{i < r} P(y_(i))` (with `s_0 = 0`, `s_N = 1`). -/
noncomputable def bathtubPrefix (P : PMF Y) (E : Y → ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card Y) => i.val < r),
    (P (bathtubOrder E i)).toReal

lemma bathtubPrefix_zero (P : PMF Y) (E : Y → ℝ) : bathtubPrefix P E 0 = 0 := by
  simp [bathtubPrefix]

lemma bathtubPrefix_card (P : PMF Y) (E : Y → ℝ) :
    bathtubPrefix P E (Fintype.card Y) = 1 := by
  unfold bathtubPrefix
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card Y) => i.val < Fintype.card Y) =
      Finset.univ := by
    ext i; simp
  rw [hfilt, Equiv.sum_comp (bathtubOrder E) (fun y => (P y).toReal), pmf_sum_toReal]

lemma bathtubPrefix_succ (P : PMF Y) (E : Y → ℝ) {r : ℕ} (hr : r < Fintype.card Y) :
    bathtubPrefix P E (r + 1) =
      bathtubPrefix P E r + (P (bathtubOrder E ⟨r, hr⟩)).toReal := by
  unfold bathtubPrefix
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card Y) => i.val < r + 1) =
      insert (⟨r, hr⟩ : Fin (Fintype.card Y))
        (Finset.univ.filter (fun i : Fin (Fintype.card Y) => i.val < r)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

lemma bathtubPrefix_mono (P : PMF Y) (E : Y → ℝ) : Monotone (bathtubPrefix P E) := by
  intro r₁ r₂ h12
  unfold bathtubPrefix
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ENNReal.toReal_nonneg)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

lemma bathtubPrefix_mem_Icc (P : PMF Y) (E : Y → ℝ) (r : ℕ) :
    bathtubPrefix P E r ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, ?_⟩
  rw [← bathtubPrefix_card P E]
  unfold bathtubPrefix
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ENNReal.toReal_nonneg)
  intro i _
  simp

/-- **Definition 3 (Paper 3): Test-Local Bathtub weights** pouring probability mass along `f` in
descending `E`-order:
`w(0) = 1 - f(s_1)` and `w(i) = f(s_i) - f(s_{i+1})` for `i ≥ 1`. -/
noncomputable def bathtubWeight (P : PMF Y) (f : ℝ → ℝ) (E : Y → ℝ)
    (i : Fin (Fintype.card Y)) : ℝ :=
  if i.val = 0 then 1 - f (bathtubPrefix P E 1)
  else f (bathtubPrefix P E i.val) - f (bathtubPrefix P E (i.val + 1))

lemma bathtubWeight_nonneg (P : PMF Y) {f : ℝ → ℝ} (hf : IsValidTradeoff f) (E : Y → ℝ)
    (i : Fin (Fintype.card Y)) : 0 ≤ bathtubWeight P f E i := by
  unfold bathtubWeight
  split_ifs
  · linarith [validTradeoff_f_le_one hf (bathtubPrefix_mem_Icc P E 1)]
  · have hle := hf.1 (bathtubPrefix_mem_Icc P E i.val) (bathtubPrefix_mem_Icc P E (i.val + 1))
      (bathtubPrefix_mono P E (Nat.le_succ i.val))
    linarith

/-- Telescoping prefix sum of the Test-Local Bathtub weights:
for every `1 ≤ k ≤ N`, `∑_{i < k} w(i) = 1 - f(s_k)`. -/
lemma bathtubWeight_sum_prefix (P : PMF Y) (f : ℝ → ℝ) (E : Y → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card Y) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card Y) => i.val < k),
      bathtubWeight P f E i = 1 - f (bathtubPrefix P E k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card Y) => i.val < 1) =
          {(⟨0, by omega⟩ : Fin (Fintype.card Y))} := by
        ext i; simp [Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton]
      simp [bathtubWeight]
    · have hm1 : 1 ≤ m := by omega
      have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card Y) => i.val < m + 1) =
          insert (⟨m, by omega⟩ : Fin (Fintype.card Y))
            (Finset.univ.filter (fun i : Fin (Fintype.card Y) => i.val < m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert (by simp), ih hm1 (by omega)]
      simp only [bathtubWeight, hm, ↓reduceIte]
      ring

lemma bathtubWeight_sum_all [Nonempty Y] (P : PMF Y) {f : ℝ → ℝ} (hf : IsValidTradeoff f)
    (E : Y → ℝ) :
    ∑ i : Fin (Fintype.card Y), bathtubWeight P f E i = 1 := by
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card Y) => i.val < Fintype.card Y) =
      Finset.univ := by
    ext i; simp
  rw [← hfilt, bathtubWeight_sum_prefix P f E Fintype.card_pos le_rfl,
      bathtubPrefix_card P E, validTradeoff_f_one_eq_zero hf, sub_zero]

/-- **Definition 3 (Paper 3): The Test-Local Bathtub Distribution `Q̃* ∈ Δ(Y)`** tailored to
`(P, f, E)`. -/
noncomputable def bathtubPMF [Nonempty Y] (P : PMF Y) (f : ℝ → ℝ) (hf : IsValidTradeoff f)
    (E : Y → ℝ) : PMF Y :=
  PMF.ofFintype (fun y => ENNReal.ofReal (bathtubWeight P f E ((bathtubOrder E).symm y))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => bathtubWeight_nonneg P hf E _),
        Equiv.sum_comp (bathtubOrder E).symm (bathtubWeight P f E),
        bathtubWeight_sum_all P hf E, ENNReal.ofReal_one])

lemma bathtubPMF_apply_order [Nonempty Y] (P : PMF Y) {f : ℝ → ℝ} (hf : IsValidTradeoff f)
    (E : Y → ℝ) (i : Fin (Fintype.card Y)) :
    (bathtubPMF P f hf E (bathtubOrder E i)).toReal = bathtubWeight P f E i := by
  simp [bathtubPMF, ENNReal.toReal_ofReal (bathtubWeight_nonneg P hf E i)]

/-- Convex secant-slope monotonicity on `[0, 1]`: for `0 ≤ a ≤ b ≤ c < d ≤ 1`,
`(f a - f b) * (d - c) ≥ (f c - f d) * (b - a)`. -/
private lemma validTradeoff_secant_mono {f : ℝ → ℝ} (hf : IsValidTradeoff f)
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    (f c - f d) * (b - a) ≤ (f a - f b) * (d - c) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · simp
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc_mem : c ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hd_mem : d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hd⟩
  -- Step 1: `(f b - f a)/(b - a) ≤ (f c - f a)/(c - a)`? Handle `b = c` directly.
  have h1 : (f b - f a) * (d - b) ≤ (f d - f b) * (b - a) := by
    have hda_pos : 0 < d - a := by linarith
    have hc1 := hf.2.1.2 ha_mem hd_mem
      (div_nonneg (by linarith : 0 ≤ d - b) hda_pos.le)
      (div_nonneg (by linarith : 0 ≤ b - a) hda_pos.le)
      (by field_simp [hda_pos.ne']; ring)
    have hcomb : ((d - b) / (d - a)) • a + ((b - a) / (d - a)) • d = b := by
      simp only [smul_eq_mul]; field_simp [hda_pos.ne']; ring
    rw [hcomb] at hc1
    simp only [smul_eq_mul] at hc1
    have hmul := mul_le_mul_of_nonneg_left hc1 hda_pos.le
    field_simp [hda_pos.ne'] at hmul
    linarith
  have h2 : (f c - f b) * (d - c) ≤ (f d - f c) * (c - b) := by
    rcases eq_or_lt_of_le hbc with rfl | hbc_lt
    · simp
    have hdb_pos : 0 < d - b := by linarith
    have hc2 := hf.2.1.2 hb_mem hd_mem
      (div_nonneg (by linarith : 0 ≤ d - c) hdb_pos.le)
      (div_nonneg (by linarith : 0 ≤ c - b) hdb_pos.le)
      (by field_simp [hdb_pos.ne']; ring)
    have hcomb : ((d - c) / (d - b)) • b + ((c - b) / (d - b)) • d = c := by
      simp only [smul_eq_mul]; field_simp [hdb_pos.ne']; ring
    rw [hcomb] at hc2
    simp only [smul_eq_mul] at hc2
    have hmul := mul_le_mul_of_nonneg_left hc2 hdb_pos.le
    field_simp [hdb_pos.ne'] at hmul
    linarith
  -- From `h2`: `(f d - f b) * (d - c) ≤ (f d - f c) * (d - b)`.
  have h2' : (f d - f b) * (d - c) ≤ (f d - f c) * (d - b) := by
    have : (f d - f b) * (d - c) = (f d - f c) * (d - c) + (f c - f b) * (d - c) := by ring
    linarith
  have hdb_pos : 0 < d - b := by linarith
  have h3 : (f b - f a) * (d - b) * (d - c) ≤ (f d - f c) * (d - b) * (b - a) := by
    calc (f b - f a) * (d - b) * (d - c)
        ≤ (f d - f b) * (b - a) * (d - c) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = ((f d - f b) * (d - c)) * (b - a) := by ring
      _ ≤ ((f d - f c) * (d - b)) * (b - a) :=
          mul_le_mul_of_nonneg_right h2' (by linarith)
      _ = (f d - f c) * (d - b) * (b - a) := by ring
  nlinarith

/-- **Lemma 1(1) (`lem:bathtub`): Exact Unconditional `f`-Privacy of the Test-Local Bathtub**.
For any finite alphabet `Y`, distribution `P ∈ Δ(Y)`, valid tradeoff function `f`, and score
function `E : Y → ℝ`, the bathtub distribution `Q̃* = bathtubPMF P f hf E` satisfies
`T(P, Q̃*)(α) ≥ f(α)` pointwise for every `α ∈ [0, 1]` (automatically handling `P(y_(0)) = 0`,
tied `E`-values, and `f(0) < 1`). -/
theorem bathtub_fdp [Nonempty Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P : PMF Y) {f : ℝ → ℝ} (hf : IsValidTradeoff f) (E : Y → ℝ) :
    ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoffFn P.toMeasure (bathtubPMF P f hf E).toMeasure α := by
  intro α hα
  unfold tradeoffFn
  refine le_csInf ?_ ?_
  · exact ⟨1, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      by simpa using hα.1, by simp⟩
  rintro val ⟨φ, _, hφ01, hφP, rfl⟩
  rw [integral_pmf_toMeasure] at hφP ⊢
  set N := Fintype.card Y
  have hN : 0 < N := Fintype.card_pos
  -- Reindex both expectations along `bathtubOrder E`.
  let p : Fin N → ℝ := fun i => (P (bathtubOrder E i)).toReal
  let q : Fin N → ℝ := fun i => bathtubWeight P f E i
  let ψ : Fin N → ℝ := fun i => φ (bathtubOrder E i)
  have hp_nn : ∀ i, 0 ≤ p i := fun _ => ENNReal.toReal_nonneg
  have hψ01 : ∀ i, 0 ≤ ψ i ∧ ψ i ≤ 1 := fun i => hφ01 (bathtubOrder E i)
  have hP_eq : pmfExpect P φ = ∑ i : Fin N, p i * ψ i := by
    unfold pmfExpect
    exact (Equiv.sum_comp (bathtubOrder E) (fun y => (P y).toReal * φ y)).symm
  have hQ_eq : pmfExpect (bathtubPMF P f hf E) φ = ∑ i : Fin N, q i * ψ i := by
    unfold pmfExpect
    rw [← Equiv.sum_comp (bathtubOrder E)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bathtubPMF_apply_order P hf E i]
  rw [hP_eq] at hφP
  rw [hQ_eq]
  set α' : ℝ := ∑ i : Fin N, p i * ψ i
  have hα'_mem : α' ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp_nn i) (hψ01 i).1, ?_⟩
    calc α' ≤ ∑ i : Fin N, p i :=
          Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hp_nn i) (hψ01 i).2
      _ = 1 := by
          simpa [p] using (Equiv.sum_comp (bathtubOrder E) (fun y => (P y).toReal)).trans
            (pmf_sum_toReal P)
  -- By antitonicity of `f`, it suffices to prove `f α' ≤ 1 - ∑ q_i ψ_i`.
  suffices hmain : f α' ≤ 1 - ∑ i : Fin N, q i * ψ i from
    (hf.1 hα'_mem hα hφP).trans hmain
  rcases eq_or_lt_of_le hα'_mem.1 with hα0 | hα_pos
  · -- Case `α' = 0`: every `i` with `p i > 0` has `ψ i = 0`.
    have hzero : ∀ i : Fin N, p i * ψ i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hp_nn j) (hψ01 j).1).mp
        hα0.symm i (Finset.mem_univ i)
    have hqψ : ∀ i : Fin N, q i * ψ i ≤ if i.val = 0 then 1 - f 0 else 0 := by
      intro i
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte]
        by_cases hp0 : p i = 0
        · have hs1 : bathtubPrefix P E 1 = 0 := by
            have h := bathtubPrefix_succ P E hN
            rw [bathtubPrefix_zero, zero_add] at h
            have hi_eq : i = ⟨0, hN⟩ := Fin.ext hi0
            rw [← hi_eq] at h
            linarith
          have hqi : q i = 1 - f 0 := by simp only [q, bathtubWeight, hi0, ↓reduceIte, hs1]
          rw [hqi]
          nlinarith [(hψ01 i).2, validTradeoff_f_zero_le_one hf]
        · have hψi : ψ i = 0 := (mul_eq_zero.mp (hzero i)).resolve_left hp0
          rw [hψi, mul_zero]
          linarith [validTradeoff_f_zero_le_one hf]
      · simp only [hi0, ↓reduceIte]
        by_cases hpi : p i = 0
        · have hs_eq : bathtubPrefix P E (i.val + 1) = bathtubPrefix P E i.val := by
            have h := bathtubPrefix_succ P E i.isLt
            have : (⟨i.val, i.isLt⟩ : Fin N) = i := rfl
            rw [this] at h
            change bathtubPrefix P E (i.val + 1) = bathtubPrefix P E i.val + p i at h
            linarith
          have hqi : q i = 0 := by simp only [q, bathtubWeight, hi0, ↓reduceIte, hs_eq, sub_self]
          simp [hqi]
        · have hψi : ψ i = 0 := (mul_eq_zero.mp (hzero i)).resolve_left hpi
          simp [hψi]
    have hsum_le : ∑ i : Fin N, q i * ψ i ≤ 1 - f 0 := by
      calc ∑ i : Fin N, q i * ψ i
          ≤ ∑ i : Fin N, (if i.val = 0 then 1 - f 0 else 0) := Finset.sum_le_sum fun i _ => hqψ i
        _ = ∑ i : Fin N, (if i = ⟨0, hN⟩ then 1 - f 0 else 0) :=
            Finset.sum_congr rfl fun i _ => by
              by_cases h : i = ⟨0, hN⟩
              · subst h; simp
              · have hv : i.val ≠ 0 := fun hv => h (Fin.ext hv)
                simp only [hv, h, ↓reduceIte]
        _ = 1 - f 0 := by
            rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N) (fun i _ hi => by simp only [hi, ↓reduceIte]) (by simp)]
            simp
    rw [← hα0]
    linarith
  · -- Case `0 < α' ≤ 1`: pick the unique index `r : Fin N` with `s_r < α' ≤ s_{r+1}`.
    have hex_ge : ∃ k : ℕ, k ≤ N ∧ α' ≤ bathtubPrefix P E k :=
      ⟨N, le_rfl, by rw [bathtubPrefix_card P E]; exact hα'_mem.2⟩
    let k := Nat.find hex_ge
    have hk_spec : k ≤ N ∧ α' ≤ bathtubPrefix P E k := Nat.find_spec hex_ge
    have hk_pos : 0 < k := by
      by_contra hk0
      have hkeq : k = 0 := by omega
      have := hk_spec.2
      rw [hkeq, bathtubPrefix_zero] at this
      linarith
    let r : Fin N := ⟨k - 1, by omega⟩
    have hr_succ : r.val + 1 = k := by simp [r]; omega
    have hsr_lt : bathtubPrefix P E r.val < α' := by
      by_contra hge
      have hle : α' ≤ bathtubPrefix P E r.val := not_lt.mp hge
      have hmin := Nat.find_min hex_ge (show r.val < k by simp [r]; omega)
      exact hmin ⟨by omega, hle⟩
    have hsr1_ge : α' ≤ bathtubPrefix P E (r.val + 1) := by
      rw [hr_succ]; exact hk_spec.2
    have hpr_eq : p r = bathtubPrefix P E (r.val + 1) - bathtubPrefix P E r.val := by
      have h := bathtubPrefix_succ P E r.isLt
      change bathtubPrefix P E (r.val + 1) = bathtubPrefix P E r.val + p r at h
      linarith
    have hpr_pos : 0 < p r := by linarith
    -- Set negative secant slope `l = (f(s_r) - f(s_{r+1})) / p_r ≥ 0`.
    let l : ℝ := (f (bathtubPrefix P E r.val) - f (bathtubPrefix P E (r.val + 1))) / p r
    have hsr_mem := bathtubPrefix_mem_Icc P E r.val
    have hsr1_mem := bathtubPrefix_mem_Icc P E (r.val + 1)
    have hl_nn : 0 ≤ l := div_nonneg
      (sub_nonneg.mpr (hf.1 hsr_mem hsr1_mem (bathtubPrefix_mono P E (Nat.le_succ _)))) hpr_pos.le
    -- Pointwise comparison of `q_i - l * p_i` against `r`:
    have hterm_lt : ∀ i : Fin N, i.val < r.val → (q i - l * p i) * ψ i ≤ q i - l * p i := by
      intro i hi
      have hpi_eq : p i = bathtubPrefix P E (i.val + 1) - bathtubPrefix P E i.val := by
        have h := bathtubPrefix_succ P E i.isLt
        change bathtubPrefix P E (i.val + 1) = bathtubPrefix P E i.val + p i at h
        linarith
      have hsec := validTradeoff_secant_mono hf
        (bathtubPrefix_mem_Icc P E i.val).1
        (bathtubPrefix_mono P E (Nat.le_succ i.val))
        (bathtubPrefix_mono P E (by omega : i.val + 1 ≤ r.val))
        (bathtubPrefix_mono P E (Nat.le_succ r.val))
        hsr1_mem.2
      have hlpi : l * p i ≤ f (bathtubPrefix P E i.val) - f (bathtubPrefix P E (i.val + 1)) := by
        dsimp only [l]
        rw [div_mul_eq_mul_div, div_le_iff₀ hpr_pos, hpi_eq, hpr_eq]
        exact hsec
      have hqi_ge : f (bathtubPrefix P E i.val) - f (bathtubPrefix P E (i.val + 1)) ≤ q i := by
        dsimp only [q, bathtubWeight]
        split_ifs with h0
        · rw [h0, bathtubPrefix_zero]
          linarith [validTradeoff_f_zero_le_one hf]
        · exact le_rfl
      have hdiff_nn : 0 ≤ q i - l * p i := by linarith
      nlinarith [(hψ01 i).2]
    have hterm_gt : ∀ i : Fin N, r.val < i.val → (q i - l * p i) * ψ i ≤ 0 := by
      intro i hi
      have hi0 : i.val ≠ 0 := by omega
      have hpi_eq : p i = bathtubPrefix P E (i.val + 1) - bathtubPrefix P E i.val := by
        have h := bathtubPrefix_succ P E i.isLt
        change bathtubPrefix P E (i.val + 1) = bathtubPrefix P E i.val + p i at h
        linarith
      have hsec := validTradeoff_secant_mono hf
        hsr_mem.1
        (bathtubPrefix_mono P E (Nat.le_succ r.val))
        (bathtubPrefix_mono P E (by omega : r.val + 1 ≤ i.val))
        (bathtubPrefix_mono P E (Nat.le_succ i.val))
        (bathtubPrefix_mem_Icc P E (i.val + 1)).2
      have hqi_eq : q i = f (bathtubPrefix P E i.val) - f (bathtubPrefix P E (i.val + 1)) := by
        simp only [q, bathtubWeight, hi0, ↓reduceIte]
      have hqi_le : q i ≤ l * p i := by
        rw [hqi_eq]
        dsimp only [l]
        rw [div_mul_eq_mul_div, le_div_iff₀ hpr_pos, hpi_eq, hpr_eq]
        exact hsec
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hqi_le) (hψ01 i).1
    have hterm_eq : (q r - l * p r) * ψ r ≤ if r.val = 0 then 1 - f 0 else 0 := by
      have hlpr : l * p r = f (bathtubPrefix P E r.val) - f (bathtubPrefix P E (r.val + 1)) :=
        div_mul_cancel₀ _ hpr_pos.ne'
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]
        have hqr : q r = 1 - f (bathtubPrefix P E 1) := by
          simp only [q, bathtubWeight, hr0, ↓reduceIte]
        rw [hr0, bathtubPrefix_zero, zero_add] at hlpr
        have hsub : q r - l * p r = 1 - f 0 := by rw [hqr, hlpr]; ring
        rw [hsub]
        nlinarith [(hψ01 r).2, validTradeoff_f_zero_le_one hf]
      · simp only [hr0, ↓reduceIte]
        have hqr : q r = f (bathtubPrefix P E r.val) - f (bathtubPrefix P E (r.val + 1)) := by
          simp only [q, bathtubWeight, hr0, ↓reduceIte]
        rw [hqr, hlpr, sub_self, zero_mul]
    -- Sum `(q i - l * p i) * ψ i` over all `i : Fin N`.
    have hsum_diff : ∑ i : Fin N, (q i - l * p i) * ψ i ≤
        (1 - f (bathtubPrefix P E r.val)) - l * bathtubPrefix P E r.val := by
      have hpt : ∀ i : Fin N, (q i - l * p i) * ψ i ≤
          (if i.val < r.val then q i - l * p i else 0) +
          (if i = r then (if r.val = 0 then 1 - f 0 else 0) else 0) := by
        intro i
        rcases lt_trichotomy i.val r.val with hlt | heq | hgt
        · have hne : i ≠ r := fun h => by omega
          simp only [hlt, ↓reduceIte, hne, add_zero]
          exact hterm_lt i hlt
        · have hi_eq : i = r := Fin.ext heq
          subst hi_eq
          simp only [lt_irrefl, ↓reduceIte, zero_add]
          exact hterm_eq
        · have hne : i ≠ r := fun h => by omega
          have hnotlt : ¬ i.val < r.val := by omega
          simp only [hnotlt, ↓reduceIte, hne, add_zero]
          exact hterm_gt i hgt
      calc ∑ i : Fin N, (q i - l * p i) * ψ i
          ≤ ∑ i : Fin N, ((if i.val < r.val then q i - l * p i else 0) +
              (if i = r then (if r.val = 0 then 1 - f 0 else 0) else 0)) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < r.val), (q i - l * p i)) +
              (if r.val = 0 then 1 - f 0 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_ite_eq' Finset.univ r]
            simp
        _ = (1 - f (bathtubPrefix P E r.val)) - l * bathtubPrefix P E r.val := by
            by_cases hr0 : r.val = 0
            · simp [hr0, bathtubPrefix_zero]
            · simp only [hr0, ↓reduceIte, add_zero]
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
                  bathtubWeight_sum_prefix P f E (by omega) (by omega)]
              rfl
    have hlhs : ∑ i : Fin N, (q i - l * p i) * ψ i = (∑ i : Fin N, q i * ψ i) - l * α' := by
      dsimp only [α']
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hlhs] at hsum_diff
    -- Finally apply convexity of `f` on `[s_r, s_{r+1}]` to `α'`.
    let θ : ℝ := (α' - bathtubPrefix P E r.val) / p r
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hsr_lt.le) hpr_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hpr_pos).mpr (by linarith)
    have hconv := hf.2.1.2 hsr_mem hsr1_mem (sub_nonneg.mpr hθ1) hθ0 (by ring)
    have hcomb : (1 - θ) • bathtubPrefix P E r.val + θ • bathtubPrefix P E (r.val + 1) = α' := by
      simp only [smul_eq_mul, θ]
      have : (1 - (α' - bathtubPrefix P E r.val) / p r) * bathtubPrefix P E r.val +
          ((α' - bathtubPrefix P E r.val) / p r) * bathtubPrefix P E (r.val + 1) =
          bathtubPrefix P E r.val +
            ((α' - bathtubPrefix P E r.val) / p r) *
              (bathtubPrefix P E (r.val + 1) - bathtubPrefix P E r.val) := by ring
      rw [this, ← hpr_eq, div_mul_cancel₀ _ hpr_pos.ne']
      ring
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hchord : (1 - θ) * f (bathtubPrefix P E r.val) + θ * f (bathtubPrefix P E (r.val + 1)) =
        f (bathtubPrefix P E r.val) - l * (α' - bathtubPrefix P E r.val) := by
      dsimp only [θ, l]
      field_simp [hpr_pos.ne']
      ring
    linarith

/-- **Key Superlevel Identity for the Test-Local Bathtub**:
for every `t ∈ [0, E_max)`, `P_{Q̃*}[E > t] = 1 - f(P_P[E > t])` verbatim (even with ties and even
when `P(y_(0)) = 0`). -/
theorem bathtub_superlevel_prob [Nonempty Y] (P : PMF Y) {f : ℝ → ℝ} (hf : IsValidTradeoff f)
    (E : Y → ℝ) {t : ℝ} (ht : t < scoreMax E) :
    pmfTailProb (bathtubPMF P f hf E) E t = 1 - f (pmfTailProb P E t) := by
  set N := Fintype.card Y
  have hN : 0 < N := Fintype.card_pos
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => t < E (bathtubOrder E i))
  have h0_mem : (⟨0, hN⟩ : Fin N) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [bathtubOrder_zero_eq_scoreMax E]
  have hS_down : ∀ i j : Fin N, i ≤ j → j ∈ S → i ∈ S := by
    intro i j hij hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_lt_of_le hj (bathtubOrder_antitone E hij)
  let k := S.card
  have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨⟨0, hN⟩, h0_mem⟩
  have hkN : k ≤ N := by simpa [k] using Finset.card_le_univ S
  -- Any downward-closed subset of `Fin N` of cardinality `k` equals `{i : Fin N | i.val < k}`.
  have hS_eq : S = Finset.univ.filter (fun i : Fin N => i.val < k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : Finset.univ.filter (fun j : Fin N => j.val ≤ i.val) ⊆ S := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hS_down j i hj hi
      have hcard_le : (Finset.univ.filter (fun j : Fin N => j.val ≤ i.val)).card ≤ k :=
        Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter (fun j : Fin N => j.val ≤ i.val)).card = i.val + 1 := by
        have hbij : Finset.univ.filter (fun j : Fin N => j.val ≤ i.val) =
            Finset.Iic i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
        rw [hbij, Fin.card_Iic]
      omega
    · have hcard : (Finset.univ.filter (fun i : Fin N => i.val < k)).card = k := by
        have himg : Finset.univ.filter (fun i : Fin N => i.val < k) =
            (Finset.range k).attach.image (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin N)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range, true_and]
          constructor
          · intro hi; exact ⟨i.val, hi, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ha
        rw [himg, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          exact Subtype.ext (congrArg Fin.val hab)
      omega
  have hP_tail : pmfTailProb P E t = bathtubPrefix P E k := by
    unfold pmfTailProb bathtubPrefix
    rw [← Equiv.sum_comp (bathtubOrder E), ← Finset.sum_filter, ← hS_eq]
  have hQ_tail : pmfTailProb (bathtubPMF P f hf E) E t = 1 - f (bathtubPrefix P E k) := by
    unfold pmfTailProb
    rw [← Equiv.sum_comp (bathtubOrder E), ← Finset.sum_filter]
    have hsum : ∑ i ∈ S, (bathtubPMF P f hf E (bathtubOrder E i)).toReal =
        ∑ i ∈ S, bathtubWeight P f E i :=
      Finset.sum_congr rfl fun i _ => bathtubPMF_apply_order P hf E i
    rw [hsum, hS_eq, bathtubWeight_sum_prefix P f E hk1 hkN]
  rw [hP_tail, hQ_tail]

/-- **Lemma 1(2) (`lem:bathtub`): Exact Layer-Cake Gap Identity**.
For any `P, Q ∈ Δ(Y)`, valid tradeoff function `f`, and score function `E : Y → [0, 1]`,
`E_Q[E] - E_{Q̃*}[E] = ∫_0^{E_max} (f(P_P[E > t]) - P_Q[E ≤ t]) dt`. -/
theorem bathtub_layer_cake_gap [Nonempty Y] (P Q : PMF Y) {f : ℝ → ℝ} (hf : IsValidTradeoff f)
    {E : Y → ℝ} (hE : ∀ y, E y ∈ Icc (0 : ℝ) 1) :
    pmfExpect Q E - pmfExpect (bathtubPMF P f hf E) E =
      ∫ t in (0 : ℝ)..scoreMax E, (f (pmfTailProb P E t) - pmfLeProb Q E t) := by
  have hM0 : 0 ≤ scoreMax E := (scoreMax_mem_Icc hE).1
  have hQ_eq := pmfExpect_eq_integral_tailProb Q E hM0 (fun y => (hE y).1) (le_scoreMax E)
  have hQb_eq := pmfExpect_eq_integral_tailProb (bathtubPMF P f hf E) E hM0
    (fun y => (hE y).1) (le_scoreMax E)
  have hint_Q : IntervalIntegrable (pmfTailProb Q E) volume 0 (scoreMax E) :=
    (pmfTailProb_antitone Q E).intervalIntegrable
  have hint_Qb : IntervalIntegrable (pmfTailProb (bathtubPMF P f hf E) E) volume 0 (scoreMax E) :=
    (pmfTailProb_antitone (bathtubPMF P f hf E) E).intervalIntegrable
  rw [hQ_eq, hQb_eq, ← intervalIntegral.integral_sub hint_Q hint_Qb]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ scoreMax E := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with t ht_ne ht_mem
  have ht_lt : t < scoreMax E := by
    rw [uIoc_of_le hM0] at ht_mem
    exact lt_of_le_of_ne ht_mem.2 ht_ne
  rw [bathtub_superlevel_prob P hf E ht_lt]
  have hadd := pmfTailProb_add_leProb Q E t
  linarith

/-- **Remark 1 (`rem:lp-opt`): Global LP Optimality of the Test-Local Bathtub `Q̃*`**.
For ANY distribution `Q̃ ∈ Δ(Y)` satisfying unconditional `f`-privacy `T(P, Q̃) ≥ f`, we have
`E_{Q̃}[E] ≤ E_{Q̃*}[E]`. -/
theorem bathtub_lp_optimal [Nonempty Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P Q' : PMF Y) {f : ℝ → ℝ} (hf : IsValidTradeoff f)
    {E : Y → ℝ} (hE : ∀ y, E y ∈ Icc (0 : ℝ) 1)
    (hpriv : ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoffFn P.toMeasure Q'.toMeasure α) :
    pmfExpect Q' E ≤ pmfExpect (bathtubPMF P f hf E) E := by
  have hgap := bathtub_layer_cake_gap P Q' hf hE
  have hM0 : 0 ≤ scoreMax E := (scoreMax_mem_Icc hE).1
  suffices hint_nonpos :
      ∫ t in (0 : ℝ)..scoreMax E, (f (pmfTailProb P E t) - pmfLeProb Q' E t) ≤ 0 by linarith
  rw [intervalIntegral.integral_of_le hM0]
  refine integral_nonpos fun t => ?_
  -- Test `φ(y) = 1_{E(y) > t}` has Type I error `P_P[E > t]` and Type II error `P_{Q'}[E ≤ t]`.
  let φ : Y → ℝ := fun y => if t < E y then 1 else 0
  have hφP : ∫ y, φ y ∂P.toMeasure = pmfTailProb P E t := by
    rw [integral_pmf_toMeasure]
    unfold pmfExpect pmfTailProb φ
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have hφQ : 1 - ∫ y, φ y ∂Q'.toMeasure = pmfLeProb Q' E t := by
    rw [integral_pmf_toMeasure]
    have hq : pmfExpect Q' φ = pmfTailProb Q' E t := by
      unfold pmfExpect pmfTailProb φ
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    rw [hq]
    linarith [pmfTailProb_add_leProb Q' E t]
  have hT := hpriv (pmfTailProb P E t) (pmfTailProb_mem_Icc P E t)
  have hle : tradeoffFn P.toMeasure Q'.toMeasure (pmfTailProb P E t) ≤ pmfLeProb Q' E t := by
    unfold tradeoffFn
    refine csInf_le ?_ ?_
    · refine ⟨0, ?_⟩
      rintro r ⟨ψ, _, hψ01, -, rfl⟩
      rw [integral_pmf_toMeasure]
      have h1 : pmfExpect Q' ψ ≤ 1 := by
        calc pmfExpect Q' ψ ≤ ∑ y : Y, (Q' y).toReal :=
              Finset.sum_le_sum fun y _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hψ01 y).2
          _ = 1 := pmf_sum_toReal Q'
      linarith
    · exact ⟨φ, Measurable.of_discrete, fun y => by dsimp [φ]; split_ifs <;> simp,
        le_of_eq hφP, hφQ.symm⟩
  change f (pmfTailProb P E t) - pmfLeProb Q' E t ≤ 0
  linarith

/-- Combined feasibility (`bathtub_fdp`) and global LP optimality (`bathtub_lp_optimal`) of the
Test-Local Bathtub `Q̃*` expressed as a single `IsGreatest` certificate: `E_{Q̃*}[E]` is the exact
maximum of `E_{Q'}[E]` over all `Q' ∈ Δ(Y)` satisfying `T(P, Q') ≥ f`. -/
theorem bathtub_isGreatest_expect [Nonempty Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P : PMF Y) {f : ℝ → ℝ} (hf : IsValidTradeoff f)
    {E : Y → ℝ} (hE : ∀ y, E y ∈ Icc (0 : ℝ) 1) :
    IsGreatest
      { v : ℝ | ∃ Q' : PMF Y,
          (∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoffFn P.toMeasure Q'.toMeasure α) ∧
          v = pmfExpect Q' E }
      (pmfExpect (bathtubPMF P f hf E) E) := by
  refine ⟨⟨bathtubPMF P f hf E, bathtub_fdp P hf E, rfl⟩, ?_⟩
  rintro v ⟨Q', hpriv, rfl⟩
  exact bathtub_lp_optimal P Q' hf hE hpriv

end TestLocalBathtub

/-!
## Section 4: Horizontal-Shift Threshold Extraction & Uniform MC Sampling
(Lemma 2 `lem:hoeffding`, Tightened Lemma `lem:app-tight`, Proposition 4 `prop:app-uniform-mc`)
-/

section HorizontalShiftExtraction

/-- Conversion `Bool → ℝ` mapping `true ↦ 1` and `false ↦ 0`. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

lemma boolToReal_mem_Icc (b : Bool) : boolToReal b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [boolToReal]

lemma boolToReal_sq (b : Bool) : (boolToReal b) ^ 2 = boolToReal b := by
  cases b <;> simp [boolToReal]

lemma measurable_boolToReal : Measurable boolToReal := Measurable.of_discrete

/-- Exact acceptance score `E(y) = E_{ω ~ μ}[B(y; ω)]` of a randomized Boolean circuit family
`B : Y → Ω → Bool` on coin space `(Ω, μ)`. -/
noncomputable def scoreOfCircuit {Y Ω : Type*} [MeasurableSpace Ω]
    (B : Y → Ω → Bool) (μ : Measure Ω) (y : Y) : ℝ :=
  ∫ ω, boolToReal (B y ω) ∂μ

lemma scoreOfCircuit_mem_Icc {Y Ω : Type*} [MeasurableSpace Ω]
    (B : Y → Ω → Bool) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hB : ∀ y, Measurable (B y)) (y : Y) :
    scoreOfCircuit B μ y ∈ Icc (0 : ℝ) 1 := by
  have hint : Integrable (fun ω => boolToReal (B y ω)) μ :=
    Integrable.of_bound (measurable_boolToReal.comp (hB y)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]
        exact (boolToReal_mem_Icc _).2)
  refine ⟨integral_nonneg fun ω => (boolToReal_mem_Icc _).1, ?_⟩
  calc scoreOfCircuit B μ y ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono hint (integrable_const 1) fun ω => (boolToReal_mem_Icc _).2
    _ = 1 := by simp

/-- Empirical Monte Carlo average `Ê_M(y; ρ) = (1/M) ∑_{m=1}^M B(y; ρ_m)` over `M` parallel
coin draws `ρ : Fin M → Ω`. -/
noncomputable def empiricalScore {Y Ω : Type*} (B : Y → Ω → Bool) (M : ℕ) (y : Y) (ρ : Fin M → Ω) : ℝ :=
  (∑ m : Fin M, boolToReal (B y (ρ m))) / (M : ℝ)

/-- Flat `M`-parallel integer-threshold Boolean circuit
`C*(y) := 1[∑_{m=1}^M B(y; ρ_m) ≥ τ]` with zero nesting. -/
def thresholdCircuit {Y Ω : Type*} (B : Y → Ω → Bool) (M : ℕ) (ρ : Fin M → Ω) (τ : ℕ) (y : Y) : Bool :=
  decide (τ ≤ (Finset.univ.filter (fun m : Fin M => B y (ρ m) = true)).card)

lemma empiricalScore_eq_card_div {Y Ω : Type*} (B : Y → Ω → Bool) (M : ℕ) (y : Y) (ρ : Fin M → Ω) :
    empiricalScore B M y ρ =
      ((Finset.univ.filter (fun m : Fin M => B y (ρ m) = true)).card : ℝ) / (M : ℝ) := by
  unfold empiricalScore boolToReal
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  cases B y (ρ m) <;> simp

lemma empiricalScore_mem_Icc {Y Ω : Type*} (B : Y → Ω → Bool) {M : ℕ} (hM : 0 < M)
    (y : Y) (ρ : Fin M → Ω) :
    empiricalScore B M y ρ ∈ Icc (0 : ℝ) 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [empiricalScore_eq_card_div]
  refine ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_one hM_pos).mpr ?_⟩
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)

lemma measurable_empiricalScore {Y Ω : Type*} [MeasurableSpace Ω]
    (B : Y → Ω → Bool) (hB : ∀ y, Measurable (B y)) (M : ℕ) (y : Y) :
    Measurable (empiricalScore B M y) := by
  unfold empiricalScore
  refine (Finset.measurable_sum Finset.univ fun m _ => ?_).div_const _
  exact measurable_boolToReal.comp ((hB y).comp (measurable_pi_apply m))

/-- Exact threshold rounding equivalence: for `M ≥ 1` and `t ≥ 0`, setting `τ := ⌊M * t⌋₊ + 1`
yields `{y | t < Ê_M(y; ρ)} = {y | thresholdCircuit B M ρ τ y = true}`. -/
lemma thresholdCircuit_iff_empiricalScore_gt {Y Ω : Type*} (B : Y → Ω → Bool) {M : ℕ} (hM : 0 < M)
    (ρ : Fin M → Ω) {t : ℝ} (ht : 0 ≤ t) (y : Y) :
    thresholdCircuit B M ρ (Nat.floor ((M : ℝ) * t) + 1) y = true ↔
      t < empiricalScore B M y ρ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [empiricalScore_eq_card_div, lt_div_iff₀' hM_pos]
  unfold thresholdCircuit
  simp only [decide_eq_true_eq]
  set c := (Finset.univ.filter (fun m : Fin M => B y (ρ m) = true)).card
  have hMt : 0 ≤ (M : ℝ) * t := mul_nonneg hM_pos.le ht
  constructor
  · intro hc
    have hlt : Nat.floor ((M : ℝ) * t) < c := by omega
    exact (Nat.floor_lt hMt).mp hlt
  · intro hlt
    have hfl : Nat.floor ((M : ℝ) * t) < c := (Nat.floor_lt hMt).mpr hlt
    omega

/-- **Hoeffding's Inequality for Empirical Circuit Averages**:
under `M ≥ 1` i.i.d. coin draws `μPi M = Measure.pi (fun _ : Fin M => μ)`,
`P[Ê_M(y; ρ) ≥ E(y) + η] ≤ exp(-2 M η²)` for all `η ≥ 0`. -/
theorem hoeffding_empirical_tail {Y Ω : Type*} [MeasurableSpace Ω]
    (B : Y → Ω → Bool) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hB : ∀ y, Measurable (B y)) {M : ℕ} (hM : 0 < M) (y : Y) {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : Fin M => μ).real
      {ρ : Fin M → Ω | scoreOfCircuit B μ y + η ≤ empiricalScore B M y ρ} ≤
      Real.exp (-2 * (M : ℝ) * η ^ 2) := by
  let μPi : Measure (Fin M → Ω) := Measure.pi fun _ : Fin M => μ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let g : Ω → ℝ := fun ω => boolToReal (B y ω)
  have hg_m : Measurable g := measurable_boolToReal.comp (hB y)
  let X : Fin M → (Fin M → Ω) → ℝ := fun m ρ => g (ρ m) - scoreOfCircuit B μ y
  have h_indep : iIndepFun X μPi :=
    iIndepFun_pi (μ := fun _ : Fin M => μ)
      (X := fun _ ω => g ω - scoreOfCircuit B μ y)
      fun _ => (hg_m.sub measurable_const).aemeasurable
  have h_subG : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      HasSubgaussianMGF (X m) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μPi := by
    intro m _
    have hmp : MeasurePreserving (Function.eval m) μPi μ :=
      measurePreserving_eval (fun _ : Fin M => μ) m
    have hint_eq : μPi[fun ρ => g (ρ m)] = scoreOfCircuit B μ y := by
      have hm := (integral_map (μ := μPi) (measurable_pi_apply m).aemeasurable hg_m.aestronglyMeasurable).symm
      rw [hmp.map_eq] at hm
      exact hm
    have hsg := hasSubgaussianMGF_of_mem_Icc (μ := μPi) (X := fun ρ => g (ρ m)) (a := 0) (b := 1)
      (hg_m.comp (measurable_pi_apply m)).aemeasurable
      (ae_of_all _ fun ρ => boolToReal_mem_Icc (B y (ρ m)))
    simpa [X, hint_eq] using hsg
  have hset_eq : {ρ : Fin M → Ω | scoreOfCircuit B μ y + η ≤ empiricalScore B M y ρ} =
      {ρ : Fin M → Ω | (M : ℝ) * η ≤ ∑ m : Fin M, X m ρ} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, empiricalScore, X, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_div_iff₀ hM_pos]
    constructor <;> intro h <;> linarith
  rw [hset_eq]
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep h_subG
    (mul_nonneg hM_pos.le hη)
  refine hhoeff.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
  have hnorm : ((‖(1 : ℝ) - 0‖₊ : ℝ)) = 1 := by simp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hnorm]
  field_simp [hM_pos.ne']

/-- **Variance / Overshoot Control for Empirical Circuit Averages**:
if `E(y) ≤ B_max`, then `E_ρ[(Ê_M(y; ρ) - B_max)_+] ≤ 1 / (2 √M)`. -/
theorem empirical_overshoot_variance_bound {Y Ω : Type*} [MeasurableSpace Ω]
    (B : Y → Ω → Bool) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hB : ∀ y, Measurable (B y)) {M : ℕ} (hM : 0 < M)
    (y : Y) {Bmax : ℝ} (hE_le : scoreOfCircuit B μ y ≤ Bmax) :
    ∫ ρ, max 0 (empiricalScore B M y ρ - Bmax) ∂(Measure.pi fun _ : Fin M => μ) ≤
      1 / (2 * Real.sqrt (M : ℝ)) := by
  let μPi : Measure (Fin M → Ω) := Measure.pi fun _ : Fin M => μ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let g : Ω → ℝ := fun ω => boolToReal (B y ω)
  have hg_m : Measurable g := measurable_boolToReal.comp (hB y)
  let p : ℝ := scoreOfCircuit B μ y
  have hp_mem : p ∈ Icc (0 : ℝ) 1 := scoreOfCircuit_mem_Icc B μ hB y
  let X : Fin M → (Fin M → Ω) → ℝ := fun m ρ => g (ρ m) - p
  let Z : (Fin M → Ω) → ℝ := fun ρ => empiricalScore B M y ρ - p
  have hZ_m : Measurable Z := (measurable_empiricalScore B hB M y).sub measurable_const
  have hZ_bdd : ∀ ρ, |Z ρ| ≤ 1 := fun ρ => by
    have h1 := empiricalScore_mem_Icc B hM y ρ
    rw [abs_le]
    exact ⟨by linarith [h1.1, hp_mem.2], by linarith [h1.2, hp_mem.1]⟩
  have hZ_abs_int : Integrable (fun ρ => |Z ρ|) μPi :=
    Integrable.of_bound (continuous_abs.measurable.comp hZ_m).aestronglyMeasurable 1
      (ae_of_all _ fun ρ => by rw [Real.norm_eq_abs, abs_abs]; exact hZ_bdd ρ)
  have hZ_sq_int : Integrable (fun ρ => (Z ρ) ^ 2) μPi :=
    Integrable.of_bound (hZ_m.pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ρ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        nlinarith [hZ_bdd ρ, abs_nonneg (Z ρ)])
  have hmax_m : Measurable (fun ρ => max 0 (empiricalScore B M y ρ - Bmax)) :=
    measurable_const.max ((measurable_empiricalScore B hB M y).sub measurable_const)
  have hmax_le : ∀ ρ, max 0 (empiricalScore B M y ρ - Bmax) ≤ |Z ρ| := fun ρ => by
    refine max_le (abs_nonneg _) ?_
    have := le_abs_self (Z ρ)
    dsimp only [Z, p] at this ⊢
    linarith
  have hmax_int : Integrable (fun ρ => max 0 (empiricalScore B M y ρ - Bmax)) μPi :=
    Integrable.of_bound hmax_m.aestronglyMeasurable 1
      (ae_of_all _ fun ρ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        exact (hmax_le ρ).trans (hZ_bdd ρ))
  have hstep1 : ∫ ρ, max 0 (empiricalScore B M y ρ - Bmax) ∂μPi ≤ ∫ ρ, |Z ρ| ∂μPi :=
    integral_mono hmax_int hZ_abs_int hmax_le
  set a : ℝ := ∫ ρ, |Z ρ| ∂μPi
  have ha_nn : 0 ≤ a := integral_nonneg fun _ => abs_nonneg _
  have hcs : a ^ 2 ≤ ∫ ρ, (Z ρ) ^ 2 ∂μPi := by
    have hnn : 0 ≤ ∫ ρ, (|Z ρ| - a) ^ 2 ∂μPi := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun ρ => (|Z ρ| - a) ^ 2) =
        fun ρ => (Z ρ ^ 2 - 2 * a * |Z ρ|) + a ^ 2 := by
      funext ρ; rw [sub_sq, sq_abs]; ring
    have hsub_int : Integrable (fun ρ => Z ρ ^ 2 - 2 * a * |Z ρ|) μPi :=
      hZ_sq_int.sub (hZ_abs_int.const_mul (2 * a))
    rw [hexp, integral_add hsub_int (integrable_const _),
        integral_sub hZ_sq_int (hZ_abs_int.const_mul (2 * a)),
        integral_const_mul, integral_const] at hnn
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hnn
    dsimp only [a] at hnn ⊢
    linarith
  have hX_m : ∀ m, Measurable (X m) := fun m => (hg_m.comp (measurable_pi_apply m)).sub measurable_const
  have hX_bdd : ∀ m ρ, |X m ρ| ≤ 1 := fun m ρ => by
    have h1 := boolToReal_mem_Icc (B y (ρ m))
    rw [abs_le]; exact ⟨by linarith [h1.1, hp_mem.2], by linarith [h1.2, hp_mem.1]⟩
  have hX_mul_int : ∀ m₁ m₂, Integrable (fun ρ => X m₁ ρ * X m₂ ρ) μPi := fun m₁ m₂ =>
    Integrable.of_bound ((hX_m m₁).mul (hX_m m₂)).aestronglyMeasurable 1
      (ae_of_all _ fun ρ => by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hX_bdd m₁ ρ, hX_bdd m₂ ρ, abs_nonneg (X m₁ ρ), abs_nonneg (X m₂ ρ)])
  have hcoord_g : ∀ m : Fin M, ∫ ρ, g (ρ m) ∂μPi = p := fun m => by
    have hmp := measurePreserving_eval (fun _ : Fin M => μ) m
    have hm := (integral_map (μ := μPi) (measurable_pi_apply m).aemeasurable hg_m.aestronglyMeasurable).symm
    rw [hmp.map_eq] at hm
    exact hm
  have hX_mean : ∀ m, ∫ ρ, X m ρ ∂μPi = 0 := fun m => by
    have hg_int : Integrable (fun ρ => g (ρ m)) μPi :=
      Integrable.of_bound (hg_m.comp (measurable_pi_apply m)).aestronglyMeasurable 1
        (ae_of_all _ fun ρ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]
          exact (boolToReal_mem_Icc _).2)
    change ∫ ρ, (g (ρ m) - p) ∂μPi = 0
    rw [integral_sub hg_int (integrable_const p), hcoord_g m]
    simp
  have h_indep : iIndepFun X μPi :=
    iIndepFun_pi (μ := fun _ : Fin M => μ)
      (X := fun _ ω => g ω - p) fun _ => (hg_m.sub measurable_const).aemeasurable
  have hcross : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∫ ρ, X m₁ ρ * X m₂ ρ ∂μPi = 0 := by
    intro m₁ m₂ hne
    have hind : IndepFun (X m₁) (X m₂) μPi := h_indep.indepFun hne
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
          (hX_m m₁).aestronglyMeasurable (hX_m m₂).aestronglyMeasurable,
        hX_mean m₁, zero_mul]
  have hdiag : ∀ m : Fin M, ∫ ρ, X m ρ * X m ρ ∂μPi = p * (1 - p) := by
    intro m
    have hrew : (fun ρ => X m ρ * X m ρ) = fun ρ => (1 - 2 * p) * g (ρ m) + p ^ 2 := by
      funext ρ
      have hsq : g (ρ m) * g (ρ m) = g (ρ m) := by
        simpa [sq] using boolToReal_sq (B y (ρ m))
      dsimp only [X]
      calc (g (ρ m) - p) * (g (ρ m) - p) = g (ρ m) * g (ρ m) - 2 * p * g (ρ m) + p ^ 2 := by ring
        _ = g (ρ m) - 2 * p * g (ρ m) + p ^ 2 := by rw [hsq]
        _ = (1 - 2 * p) * g (ρ m) + p ^ 2 := by ring
    have hg_int : Integrable (fun ρ => g (ρ m)) μPi :=
      Integrable.of_bound (hg_m.comp (measurable_pi_apply m)).aestronglyMeasurable 1
        (ae_of_all _ fun ρ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]
          exact (boolToReal_mem_Icc _).2)
    rw [hrew, integral_add (hg_int.const_mul (1 - 2 * p)) (integrable_const _),
        integral_const_mul, hcoord_g m, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  have hZ_eq : ∀ ρ, (Z ρ) ^ 2 = (1 / (M : ℝ) ^ 2) * ∑ m₁ : Fin M, ∑ m₂ : Fin M, X m₁ ρ * X m₂ ρ := by
    intro ρ
    have hZ_sum : Z ρ = (∑ m : Fin M, X m ρ) / (M : ℝ) := by
      dsimp only [Z, empiricalScore, X, g]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hM_pos.ne']
    rw [hZ_sum, div_pow, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [one_div, div_eq_mul_inv, mul_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => by rw [Finset.mul_sum]
  have hvar : ∫ ρ, (Z ρ) ^ 2 ∂μPi ≤ 1 / (4 * (M : ℝ)) := by
    simp_rw [hZ_eq]
    rw [integral_const_mul,
        integral_finsetSum Finset.univ (fun m₁ _ =>
          integrable_finsetSum Finset.univ fun m₂ _ => hX_mul_int m₁ m₂)]
    have hinner : ∀ m₁ : Fin M,
        ∫ ρ, ∑ m₂ : Fin M, X m₁ ρ * X m₂ ρ ∂μPi = p * (1 - p) := by
      intro m₁
      rw [integral_finsetSum Finset.univ (fun m₂ _ => hX_mul_int m₁ m₂),
          Finset.sum_eq_single m₁ (fun m₂ _ hne => hcross m₁ m₂ hne.symm) (by simp),
          hdiag m₁]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp14 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hle : (1 / (M : ℝ) ^ 2) * ((M : ℝ) * (p * (1 - p))) ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) * (1 / 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp14 hM_pos.le) (by positivity)
    calc (1 / (M : ℝ) ^ 2) * ((M : ℝ) * (p * (1 - p)))
        ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) * (1 / 4)) := hle
      _ = 1 / (4 * (M : ℝ)) := by field_simp [hM_pos.ne']
  have ha_le : a ≤ 1 / (2 * Real.sqrt (M : ℝ)) := by
    have hsq_le : a ^ 2 ≤ (1 / (2 * Real.sqrt (M : ℝ))) ^ 2 := by
      have hsq : (1 / (2 * Real.sqrt (M : ℝ))) ^ 2 = 1 / (4 * (M : ℝ)) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hM_pos.le]; ring
      rw [hsq]
      exact hcs.trans hvar
    nlinarith [Real.sqrt_pos.mpr hM_pos, ha_nn, div_nonneg zero_le_one
      (mul_nonneg zero_le_two (Real.sqrt_nonneg (M : ℝ)))]
  exact hstep1.trans ha_le

variable {Y Ω : Type*} [Fintype Y] [MeasurableSpace Ω]

/-- Clamped continuous extension of `f` agreeing with `f` on `[0, 1]`, used to establish joint
measurability in Fubini swaps without assuming global continuity outside `[0, 1]`. -/
private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma clamp01_mem_Icc (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma clamp01_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  unfold clamp01
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- **Core Expected-Integral Lower Bound for Horizontal-Shift Extraction** (Steps 1–3 of Lemma 2
and Tightened Lemma `lem:app-tight`):
under `η, δ₁, δ₂ > 0`, `ω_f(exp(-R)) ≤ δ₁`, `M ≥ max(1/(4 δ₂²), R/(2 η²))`, and
`E_Q[E] - E_{Q̃*}[E] > γ > 0` with `η + δ₁ + δ₂ = θ * γ` (`θ ∈ (0, 1)`),
`E_{ρ ~ μ^M}[ ∫_0^{E_max} (f(P_P[Ê_M > t]) - P_Q[Ê_M ≤ t]) dt ] > (1 - θ) * γ`. -/
theorem horizontal_shift_expected_gap [Nonempty Y]
    (P Q : PMF Y) {f : ℝ → ℝ} (hf : IsContinuousTradeoff f)
    (B : Y → Ω → Bool) (μ : Measure Ω) [IsProbabilityMeasure μ] (hB : ∀ y, Measurable (B y))
    {γ θ η δ₁ δ₂ R : ℝ} {M : ℕ}
    (hγ : 0 < γ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hη : 0 < η) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hsplit : η + δ₁ + δ₂ = θ * γ)
    (hR : 0 < R) (hmod : tradeoffModulus f (Real.exp (-R)) ≤ δ₁)
    (hM_var : 1 / (4 * δ₂ ^ 2) ≤ (M : ℝ)) (hM_hoeff : R / (2 * η ^ 2) ≤ (M : ℝ))
    (hgap : γ < pmfExpect Q (scoreOfCircuit B μ) -
      pmfExpect (bathtubPMF P f hf.1 (scoreOfCircuit B μ)) (scoreOfCircuit B μ)) :
    (1 - θ) * γ <
      ∫ ρ, (∫ t in Ioc (0 : ℝ) (scoreMax (scoreOfCircuit B μ)),
        (f (pmfTailProb P (empiricalScore B M · ρ) t) -
         pmfLeProb Q (empiricalScore B M · ρ) t)) ∂(Measure.pi fun _ : Fin M => μ) := by
  let E : Y → ℝ := scoreOfCircuit B μ
  have hE_mem : ∀ y, E y ∈ Icc (0 : ℝ) 1 := scoreOfCircuit_mem_Icc B μ hB
  let Emax : ℝ := scoreMax E
  have hEmax_mem : Emax ∈ Icc (0 : ℝ) 1 := scoreMax_mem_Icc hE_mem
  have hEQ_le : pmfExpect Q E ≤ Emax := by
    unfold pmfExpect
    calc ∑ y : Y, (Q y).toReal * E y
        ≤ ∑ y : Y, (Q y).toReal * Emax :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_scoreMax E y) ENNReal.toReal_nonneg
      _ = (∑ y : Y, (Q y).toReal) * Emax := (Finset.sum_mul _ _ _).symm
      _ = Emax := by rw [pmf_sum_toReal Q, one_mul]
  have hQb_nn : 0 ≤ pmfExpect (bathtubPMF P f hf.1 E) E :=
    Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (hE_mem y).1
  have hγ_lt_Emax : γ < Emax := by linarith
  have hη_lt_Emax : η < Emax := by nlinarith
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_var
  have hM_pos : 0 < M := Nat.cast_pos.mp hM_pos_real
  let μPi : Measure (Fin M → Ω) := Measure.pi fun _ : Fin M => μ
  let νT : Measure ℝ := volume.restrict (Ioc (0 : ℝ) Emax)
  have hνT_fin : IsFiniteMeasure νT := ⟨by
    simp only [νT, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
  -- Define joint integrands for P-term and Q-term.
  let Fp : (Fin M → Ω) → ℝ → ℝ := fun ρ t => f (pmfTailProb P (empiricalScore B M · ρ) t)
  let Fq : (Fin M → Ω) → ℝ → ℝ := fun ρ t => pmfLeProb Q (empiricalScore B M · ρ) t
  -- Joint measurability and integrability on `μPi.prod νT`.
  have htail_m : Measurable (fun p : (Fin M → Ω) × ℝ => pmfTailProb P (empiricalScore B M · p.1) p.2) := by
    unfold pmfTailProb
    refine Finset.measurable_sum Finset.univ fun y _ => ?_
    have hm_set : MeasurableSet {p : (Fin M → Ω) × ℝ | p.2 < empiricalScore B M y p.1} :=
      measurableSet_lt measurable_snd ((measurable_empiricalScore B hB M y).comp measurable_fst)
    exact Measurable.ite hm_set measurable_const measurable_const
  have hle_m : Measurable (fun p : (Fin M → Ω) × ℝ => pmfLeProb Q (empiricalScore B M · p.1) p.2) := by
    unfold pmfLeProb
    refine Finset.measurable_sum Finset.univ fun y _ => ?_
    have hm_set : MeasurableSet {p : (Fin M → Ω) × ℝ | empiricalScore B M y p.1 ≤ p.2} :=
      measurableSet_le ((measurable_empiricalScore B hB M y).comp measurable_fst) measurable_snd
    exact Measurable.ite hm_set measurable_const measurable_const
  have hFp_m : Measurable (Function.uncurry Fp) := by
    have hcont : Continuous (f ∘ clamp01) :=
      hf.2.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) clamp01_mem_Icc
    have heq : Function.uncurry Fp =
        (f ∘ clamp01) ∘ (fun p : (Fin M → Ω) × ℝ => pmfTailProb P (empiricalScore B M · p.1) p.2) := by
      funext ⟨ρ, t⟩
      simp only [Function.uncurry, Fp, Function.comp_apply]
      rw [clamp01_eq_self (pmfTailProb_mem_Icc P _ t)]
    rw [heq]
    exact hcont.measurable.comp htail_m
  have hFp_int : Integrable (Function.uncurry Fp) (μPi.prod νT) :=
    Integrable.of_bound hFp_m.aestronglyMeasurable 1
      (ae_of_all _ fun ⟨ρ, t⟩ => by
        have hm := pmfTailProb_mem_Icc P (empiricalScore B M · ρ) t
        dsimp only [Function.uncurry, Fp]
        rw [Real.norm_eq_abs, abs_of_nonneg (validTradeoff_f_nonneg hf.1 hm)]
        exact validTradeoff_f_le_one hf.1 hm)
  have hFq_int : Integrable (Function.uncurry Fq) (μPi.prod νT) :=
    Integrable.of_bound hle_m.aestronglyMeasurable 1
      (ae_of_all _ fun ⟨ρ, t⟩ => by
        have hm := pmfLeProb_mem_Icc Q (empiricalScore B M · ρ) t
        dsimp only [Function.uncurry, Fq]
        rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
        exact hm.2)
  -- Step 1: Lower bound on `∫ ρ, ∫ t in Ioc 0 Emax, Fp ρ t`.
  have hP_step :
      (∫ t in (0 : ℝ)..Emax, f (pmfTailProb P E t)) - (η + δ₁) ≤
        ∫ ρ, (∫ t in Ioc (0 : ℝ) Emax, Fp ρ t) ∂μPi := by
    rw [MeasureTheory.integral_integral_swap hFp_int]
    -- Pointwise in `t`: Jensen + Hoeffding + modulus of continuity.
    have hpt : ∀ t : ℝ, f (pmfTailProb P E (t - η)) - δ₁ ≤ ∫ ρ, Fp ρ t ∂μPi := by
      intro t
      let g : (Fin M → Ω) → ℝ := fun ρ => pmfTailProb P (empiricalScore B M · ρ) t
      have hg_m : Measurable g := htail_m.comp (measurable_id.prodMk measurable_const)
      have hg_int : Integrable g μPi :=
        Integrable.of_bound hg_m.aestronglyMeasurable 1
          (ae_of_all _ fun ρ => by
            have hm := pmfTailProb_mem_Icc P (empiricalScore B M · ρ) t
            dsimp only [g]
            rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
      have hfg_int : Integrable (f ∘ g) μPi :=
        Integrable.of_bound (hFp_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
          (ae_of_all _ fun ρ => by
            have hm := pmfTailProb_mem_Icc P (empiricalScore B M · ρ) t
            dsimp only [Function.comp_apply, g]
            rw [Real.norm_eq_abs, abs_of_nonneg (validTradeoff_f_nonneg hf.1 hm)]
            exact validTradeoff_f_le_one hf.1 hm)
      have hjensen : f (∫ ρ, g ρ ∂μPi) ≤ ∫ ρ, Fp ρ t ∂μPi :=
        hf.1.2.1.map_integral_le hf.2 isClosed_Icc
          (ae_of_all _ fun ρ => pmfTailProb_mem_Icc P (empiricalScore B M · ρ) t) hg_int hfg_int
      -- Upper bound `∫ ρ, g ρ ∂μPi ≤ min 1 (P_P[E > t - η] + exp(-R))`.
      have hEg_mem : (∫ ρ, g ρ ∂μPi) ∈ Icc (0 : ℝ) 1 := by
        refine ⟨integral_nonneg fun ρ => (pmfTailProb_mem_Icc P _ t).1, ?_⟩
        calc ∫ ρ, g ρ ∂μPi ≤ ∫ _, (1 : ℝ) ∂μPi :=
              integral_mono hg_int (integrable_const 1) fun ρ => (pmfTailProb_mem_Icc P _ t).2
          _ = 1 := by simp
      have hEg_le : ∫ ρ, g ρ ∂μPi ≤ min 1 (pmfTailProb P E (t - η) + Real.exp (-R)) := by
        refine le_min hEg_mem.2 ?_
        have hterm_int : ∀ y : Y,
            Integrable (fun ρ => if t < empiricalScore B M y ρ then (P y).toReal else 0) μPi := by
          intro y
          have hm : MeasurableSet {ρ | t < empiricalScore B M y ρ} :=
            measurableSet_lt measurable_const (measurable_empiricalScore B hB M y)
          refine Integrable.of_bound (Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable 1
            (ae_of_all _ fun ρ => by
              split_ifs
              · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
                have hle1 : P y ≤ 1 := PMF.coe_le_one P y
                exact (ENNReal.toReal_le_toReal (P.apply_ne_top y) ENNReal.one_ne_top).mpr hle1 |>.trans_eq
                  ENNReal.toReal_one
              · simp)
        dsimp only [g, pmfTailProb]
        rw [integral_finsetSum Finset.univ (fun y _ => hterm_int y)]
        have hsum_split :
            ∑ y : Y, ∫ ρ, (if t < empiricalScore B M y ρ then (P y).toReal else 0) ∂μPi ≤
              ∑ y : Y, ((if t - η < E y then (P y).toReal else 0) + (P y).toReal * Real.exp (-R)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hm_set : MeasurableSet {ρ | t < empiricalScore B M y ρ} :=
            measurableSet_lt measurable_const (measurable_empiricalScore B hB M y)
          have hrew : (fun ρ => if t < empiricalScore B M y ρ then (P y).toReal else 0) =
              {ρ | t < empiricalScore B M y ρ}.indicator (fun _ => (P y).toReal) := by
            funext ρ; simp [Set.indicator_apply]
          rw [hrew, integral_indicator hm_set, setIntegral_const, smul_eq_mul]
          by_cases hgt : t - η < E y
          · simp only [hgt, ↓reduceIte]
            have hprob_le1 : μPi.real {ρ | t < empiricalScore B M y ρ} ≤ 1 := by
              rw [Measure.real]
              have hle : μPi {ρ | t < empiricalScore B M y ρ} ≤ 1 :=
                (measure_mono (subset_univ _)).trans_eq measure_univ
              exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hle |>.trans_eq
                ENNReal.toReal_one
            nlinarith [ENNReal.toReal_nonneg (a := P y), Real.exp_nonneg (-R)]
          · simp only [hgt, ↓reduceIte, zero_add]
            have hle_y : E y ≤ t - η := not_lt.mp hgt
            have hsub : {ρ : Fin M → Ω | t < empiricalScore B M y ρ} ⊆
                {ρ : Fin M → Ω | E y + η ≤ empiricalScore B M y ρ} := fun ρ hρ => by
              simp only [Set.mem_ofPred_eq] at hρ ⊢; linarith
            have hmono_m : μPi.real {ρ | t < empiricalScore B M y ρ} ≤
                μPi.real {ρ | E y + η ≤ empiricalScore B M y ρ} :=
              measureReal_mono hsub
            have hhoeff := hoeffding_empirical_tail B μ hB hM_pos y hη.le
            have hexp_le : Real.exp (-2 * (M : ℝ) * η ^ 2) ≤ Real.exp (-R) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * η ^ 2)).mp hM_hoeff
              linarith
            have hprob_le : μPi.real {ρ | t < empiricalScore B M y ρ} ≤ Real.exp (-R) :=
              hmono_m.trans (hhoeff.trans hexp_le)
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hprob_le ENNReal.toReal_nonneg
        calc ∑ y : Y, ∫ ρ, (if t < empiricalScore B M y ρ then (P y).toReal else 0) ∂μPi
            ≤ ∑ y : Y, ((if t - η < E y then (P y).toReal else 0) + (P y).toReal * Real.exp (-R)) :=
              hsum_split
          _ = (∑ y : Y, if t - η < E y then (P y).toReal else 0) +
                (∑ y : Y, (P y).toReal) * Real.exp (-R) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          _ = (∑ y : Y, if t - η < E y then (P y).toReal else 0) + Real.exp (-R) := by
              rw [pmf_sum_toReal P, one_mul]
      have hmin_mem : min 1 (pmfTailProb P E (t - η) + Real.exp (-R)) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (add_nonneg (pmfTailProb_mem_Icc P E (t - η)).1 (Real.exp_nonneg _)),
         min_le_left _ _⟩
      have hexpR_mem : Real.exp (-R) ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by linarith)⟩
      have h1 := validTradeoff_le_shift_add_modulus hf.1 (pmfTailProb_mem_Icc P E (t - η)) hexpR_mem
      have h2 := hf.1.1 hEg_mem hmin_mem hEg_le
      linarith
    -- Integrate `hpt` over `t ∈ Ioc 0 Emax`.
    have hshift_int : Integrable (fun t => f (pmfTailProb P E (t - η)) - δ₁) νT := by
      have hmono : Monotone (fun t => f (pmfTailProb P E (t - η))) := by
        intro s t hst
        exact hf.1.1 (pmfTailProb_mem_Icc P E (t - η)) (pmfTailProb_mem_Icc P E (s - η))
          (pmfTailProb_antitone P E (by linarith))
      have hint1 : Integrable (fun t => f (pmfTailProb P E (t - η))) νT := by
        have := (hmono.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := Emax))
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hEmax_mem.1] at this
      exact hint1.sub (integrable_const δ₁)
    have houter_int : Integrable (fun t => ∫ ρ, Fp ρ t ∂μPi) νT := hFp_int.integral_prod_right
    have hint_ge : ∫ t in Ioc (0 : ℝ) Emax, (f (pmfTailProb P E (t - η)) - δ₁) ≤
        ∫ t in Ioc (0 : ℝ) Emax, (∫ ρ, Fp ρ t ∂μPi) :=
      integral_mono hshift_int houter_int hpt
    have hmono_fE : Monotone (fun s => f (pmfTailProb P E s)) := fun s t hst =>
      hf.1.1 (pmfTailProb_mem_Icc P E t) (pmfTailProb_mem_Icc P E s) (pmfTailProb_antitone P E hst)
    have hsub_eval :
        ∫ t in Ioc (0 : ℝ) Emax, (f (pmfTailProb P E (t - η)) - δ₁) =
          (∫ s in (-η)..(Emax - η), f (pmfTailProb P E s)) - Emax * δ₁ := by
      have hint1 : Integrable (fun t => f (pmfTailProb P E (t - η))) νT := by
        have hm : Monotone (fun t => f (pmfTailProb P E (t - η))) :=
          fun s t hst => hmono_fE (by linarith)
        have := hm.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := Emax)
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hEmax_mem.1] at this
      rw [integral_sub hint1 (integrable_const δ₁), setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hEmax_mem.1,
          ← intervalIntegral.integral_of_le hEmax_mem.1,
          intervalIntegral.integral_comp_sub_right (fun s => f (pmfTailProb P E s)) η]
      simp
    -- Compare `∫_{-η}^{Emax - η} f(P_P[E > s]) ds` with `∫_0^{Emax} f(P_P[E > s]) ds - η`.
    have hsplit1 :
        ∫ s in (-η)..(Emax - η), f (pmfTailProb P E s) =
          (∫ s in (-η)..0, f (pmfTailProb P E s)) +
            ∫ s in (0 : ℝ)..(Emax - η), f (pmfTailProb P E s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hmono_fE.intervalIntegrable) (hmono_fE.intervalIntegrable)).symm
    have hsplit2 :
        ∫ s in (0 : ℝ)..Emax, f (pmfTailProb P E s) =
          (∫ s in (0 : ℝ)..(Emax - η), f (pmfTailProb P E s)) +
            ∫ s in (Emax - η)..Emax, f (pmfTailProb P E s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hmono_fE.intervalIntegrable) (hmono_fE.intervalIntegrable)).symm
    have hneg_nn : 0 ≤ ∫ s in (-η)..0, f (pmfTailProb P E s) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact integral_nonneg fun s => validTradeoff_f_nonneg hf.1 (pmfTailProb_mem_Icc P E s)
    have hstrip_le : ∫ s in (Emax - η)..Emax, f (pmfTailProb P E s) ≤ η := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hint_s : IntegrableOn (fun s => f (pmfTailProb P E s)) (Ioc (Emax - η) Emax) volume := by
        have := hmono_fE.intervalIntegrable (μ := volume) (a := Emax - η) (b := Emax)
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at this
      calc ∫ s in Ioc (Emax - η) Emax, f (pmfTailProb P E s)
          ≤ ∫ _ in Ioc (Emax - η) Emax, (1 : ℝ) :=
            integral_mono hint_s (integrableOn_const (by simp : volume (Ioc (Emax - η) Emax) ≠ ∞))
              fun s => validTradeoff_f_le_one hf.1 (pmfTailProb_mem_Icc P E s)
        _ = η := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
                show Emax - (Emax - η) = η by ring, ENNReal.toReal_ofReal hη.le]
    have hEmax_δ1 : Emax * δ₁ ≤ δ₁ := by nlinarith [hEmax_mem.2]
    linarith
  -- Step 2: Upper bound on `∫ ρ, ∫ t in Ioc 0 Emax, Fq ρ t` via variance.
  have hQ_step :
      ∫ ρ, (∫ t in Ioc (0 : ℝ) Emax, Fq ρ t) ∂μPi ≤
        (∫ t in (0 : ℝ)..Emax, pmfLeProb Q E t) + δ₂ := by
    -- Compute the inner `t`-integral explicitly for every fixed `ρ`:
    -- `∫_0^{Emax} P_Q[Ê_M ≤ t] dt = Emax - E_Q[min(Ê_M, Emax)]`.
    have hinner_Q : ∀ ρ : Fin M → Ω,
        ∫ t in Ioc (0 : ℝ) Emax, Fq ρ t =
          Emax - pmfExpect Q (fun y => min (empiricalScore B M y ρ) Emax) := by
      intro ρ
      have hadd : ∀ t, Fq ρ t = 1 - pmfTailProb Q (empiricalScore B M · ρ) t := fun t => by
        dsimp only [Fq]; linarith [pmfTailProb_add_leProb Q (empiricalScore B M · ρ) t]
      simp_rw [hadd]
      have htail_int : IntegrableOn (pmfTailProb Q (empiricalScore B M · ρ)) (Ioc 0 Emax) volume := by
        have := (pmfTailProb_antitone Q (empiricalScore B M · ρ)).intervalIntegrable (μ := volume) (a := 0) (b := Emax)
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hEmax_mem.1] at this
      rw [integral_sub (integrableOn_const (by simp : volume (Ioc (0 : ℝ) Emax) ≠ ∞)) htail_int,
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hEmax_mem.1]
      congr 1
      have hae_eq : pmfTailProb Q (empiricalScore B M · ρ) =ᵐ[νT]
          pmfTailProb Q (fun y => min (empiricalScore B M y ρ) Emax) := by
        have hne : ∀ᵐ t ∂volume, t ≠ Emax := by rw [ae_iff]; simp
        have hmem_ioc : ∀ᵐ t ∂νT, t ∈ Ioc (0 : ℝ) Emax := ae_restrict_mem measurableSet_Ioc
        filter_upwards [ae_restrict_of_ae hne, hmem_ioc] with t ht_ne ht_ioc
        have ht_lt : t < Emax := lt_of_le_of_ne ht_ioc.2 ht_ne
        unfold pmfTailProb
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [lt_min_iff, ht_lt]
      rw [integral_congr_ae hae_eq, ← intervalIntegral.integral_of_le hEmax_mem.1]
      exact (pmfExpect_eq_integral_tailProb Q (fun y => min (empiricalScore B M y ρ) Emax)
        hEmax_mem.1 (fun y => le_min (empiricalScore_mem_Icc B hM_pos y ρ).1 hEmax_mem.1)
        (fun _ => min_le_right _ _)).symm
    have hE_Q_exact : ∫ t in (0 : ℝ)..Emax, pmfLeProb Q E t = Emax - pmfExpect Q E := by
      have hadd : ∀ t, pmfLeProb Q E t = 1 - pmfTailProb Q E t := fun t => by
        linarith [pmfTailProb_add_leProb Q E t]
      simp_rw [hadd]
      have htail_int : IntervalIntegrable (pmfTailProb Q E) volume 0 Emax :=
        (pmfTailProb_antitone Q E).intervalIntegrable
      rw [intervalIntegral.integral_sub intervalIntegrable_const htail_int,
          intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
          ← pmfExpect_eq_integral_tailProb Q E hEmax_mem.1 (fun y => (hE_mem y).1) (le_scoreMax E)]
    simp_rw [hinner_Q]
    rw [hE_Q_exact]
    -- Show `∫ ρ, (Emax - E_Q[min(Ê_M, Emax)]) ∂μPi ≤ Emax - E_Q[E] + δ₂`, i.e.,
    -- `∫ ρ, E_Q[E - min(Ê_M, Emax)] ∂μPi ≤ δ₂`.
    have hdiff_id : ∀ ρ y, E y - min (empiricalScore B M y ρ) Emax =
        max 0 (empiricalScore B M y ρ - Emax) + (E y - empiricalScore B M y ρ) := by
      intro ρ y
      rcases le_total (empiricalScore B M y ρ) Emax with hle | hge
      · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
      · rw [min_eq_right hge, max_eq_right (by linarith)]; ring
    have hmean_Ehat : ∀ y : Y, ∫ ρ, empiricalScore B M y ρ ∂μPi = E y := by
      intro y
      unfold empiricalScore
      rw [integral_div, integral_finsetSum Finset.univ]
      · have hcoord : ∀ m : Fin M, ∫ ρ, boolToReal (B y (ρ m)) ∂μPi = E y := fun m => by
          have hmp := measurePreserving_eval (fun _ : Fin M => μ) m
          have hm := (integral_map (μ := μPi) (measurable_pi_apply m).aemeasurable
            (measurable_boolToReal.comp (hB y)).aestronglyMeasurable).symm
          rw [hmp.map_eq] at hm
          exact hm
        simp_rw [hcoord]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hM_pos_real.ne']
      · intro m _
        exact Integrable.of_bound
          (measurable_boolToReal.comp ((hB y).comp (measurable_pi_apply m))).aestronglyMeasurable 1
          (ae_of_all _ fun ρ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]
            exact (boolToReal_mem_Icc _).2)
    have hmin_int : ∀ y : Y, Integrable (fun ρ => (Q y).toReal * min (empiricalScore B M y ρ) Emax) μPi := by
      intro y
      refine Integrable.of_bound
        (measurable_const.mul ((measurable_empiricalScore B hB M y).min measurable_const)).aestronglyMeasurable
        ((Q y).toReal) (ae_of_all _ fun ρ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hm0 : 0 ≤ min (empiricalScore B M y ρ) Emax :=
        le_min (empiricalScore_mem_Icc B hM_pos y ρ).1 hEmax_mem.1
      have hm1 : min (empiricalScore B M y ρ) Emax ≤ 1 :=
        (min_le_left _ _).trans (empiricalScore_mem_Icc B hM_pos y ρ).2
      rw [abs_of_nonneg hm0]
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg hm1
    have hexp_min_int : Integrable (fun ρ => pmfExpect Q (fun y => min (empiricalScore B M y ρ) Emax)) μPi :=
      integrable_finsetSum Finset.univ fun y _ => hmin_int y
    rw [integral_sub (integrable_const Emax) hexp_min_int, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    unfold pmfExpect
    rw [integral_finsetSum Finset.univ fun y _ => hmin_int y]
    suffices hsum_bound :
        ∑ y : Y, (Q y).toReal * E y - ∑ y : Y, ∫ ρ, (Q y).toReal * min (empiricalScore B M y ρ) Emax ∂μPi ≤ δ₂ by
      linarith
    rw [← Finset.sum_sub_distrib]
    have hterm_le : ∀ y : Y,
        (Q y).toReal * E y - ∫ ρ, (Q y).toReal * min (empiricalScore B M y ρ) Emax ∂μPi ≤
          (Q y).toReal * δ₂ := by
      intro y
      rw [integral_const_mul, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hE_int : Integrable (fun ρ => E y - empiricalScore B M y ρ) μPi :=
        (integrable_const _).sub (Integrable.of_bound (measurable_empiricalScore B hB M y).aestronglyMeasurable 1
          (ae_of_all _ fun ρ => by
            have hm := empiricalScore_mem_Icc B hM_pos y ρ
            rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2))
      have hmax_int : Integrable (fun ρ => max 0 (empiricalScore B M y ρ - Emax)) μPi :=
        Integrable.of_bound
          (measurable_const.max ((measurable_empiricalScore B hB M y).sub measurable_const)).aestronglyMeasurable 1
          (ae_of_all _ fun ρ => by
            have hm := empiricalScore_mem_Icc B hM_pos y ρ
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
            exact max_le zero_le_one (by linarith [hm.2, hEmax_mem.1]))
      have hrew : E y - ∫ ρ, min (empiricalScore B M y ρ) Emax ∂μPi =
          ∫ ρ, (E y - min (empiricalScore B M y ρ) Emax) ∂μPi := by
        have hmi : Integrable (fun ρ => min (empiricalScore B M y ρ) Emax) μPi :=
          Integrable.of_bound ((measurable_empiricalScore B hB M y).min measurable_const).aestronglyMeasurable 1
            (ae_of_all _ fun ρ => by
              have hm := empiricalScore_mem_Icc B hM_pos y ρ
              rw [Real.norm_eq_abs, abs_of_nonneg (le_min hm.1 hEmax_mem.1)]
              exact (min_le_left _ _).trans hm.2)
        rw [integral_sub (integrable_const _) hmi, integral_const]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      rw [hrew]
      simp_rw [hdiff_id]
      rw [integral_add hmax_int hE_int,
          integral_sub (integrable_const _) (Integrable.of_bound (measurable_empiricalScore B hB M y).aestronglyMeasurable 1
            (ae_of_all _ fun ρ => by
              have hm := empiricalScore_mem_Icc B hM_pos y ρ
              rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)),
          integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hmean_Ehat y, sub_self, add_zero]
      have hov := empirical_overshoot_variance_bound B μ hB hM_pos y (le_scoreMax E y)
      have hvar_δ2 : 1 / (2 * Real.sqrt (M : ℝ)) ≤ δ₂ := by
        have hsq : 1 / (4 * (M : ℝ)) ≤ δ₂ ^ 2 := by
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * δ₂ ^ 2)).mp hM_var
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (M : ℝ))]
          linarith
        have hsq2 : (1 / (2 * Real.sqrt (M : ℝ))) ^ 2 ≤ δ₂ ^ 2 := by
          have : (1 / (2 * Real.sqrt (M : ℝ))) ^ 2 = 1 / (4 * (M : ℝ)) := by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hM_pos_real.le]; ring
          rwa [this]
        nlinarith [hδ₂, div_nonneg zero_le_one (mul_nonneg zero_le_two (Real.sqrt_nonneg (M : ℝ)))]
      exact hov.trans hvar_δ2
    calc ∑ y : Y, ((Q y).toReal * E y - ∫ ρ, (Q y).toReal * min (empiricalScore B M y ρ) Emax ∂μPi)
        ≤ ∑ y : Y, (Q y).toReal * δ₂ := Finset.sum_le_sum fun y _ => hterm_le y
      _ = (∑ y : Y, (Q y).toReal) * δ₂ := (Finset.sum_mul _ _ _).symm
      _ = δ₂ := by rw [pmf_sum_toReal Q, one_mul]
  -- Step 3: Subtract `hQ_step` from `hP_step` and apply `bathtub_layer_cake_gap`!
  have hsub_outer :
      ∫ ρ, (∫ t in Ioc (0 : ℝ) Emax, (Fp ρ t - Fq ρ t)) ∂μPi =
        (∫ ρ, (∫ t in Ioc (0 : ℝ) Emax, Fp ρ t) ∂μPi) -
          ∫ ρ, (∫ t in Ioc (0 : ℝ) Emax, Fq ρ t) ∂μPi := by
    have hinner_sub : ∀ ρ, ∫ t in Ioc (0 : ℝ) Emax, (Fp ρ t - Fq ρ t) =
        (∫ t in Ioc (0 : ℝ) Emax, Fp ρ t) - ∫ t in Ioc (0 : ℝ) Emax, Fq ρ t := fun ρ => by
      have hp1 : Integrable (Fp ρ) νT := by
        refine Integrable.of_bound (hFp_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (ae_of_all _ fun t => by
            have hm := pmfTailProb_mem_Icc P (empiricalScore B M · ρ) t
            rw [Real.norm_eq_abs, abs_of_nonneg (validTradeoff_f_nonneg hf.1 hm)]
            exact validTradeoff_f_le_one hf.1 hm)
      have hq1 : Integrable (Fq ρ) νT := by
        refine Integrable.of_bound (hle_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (ae_of_all _ fun t => by
            have hm := pmfLeProb_mem_Icc Q (empiricalScore B M · ρ) t
            rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
      exact integral_sub hp1 hq1
    simp_rw [hinner_sub]
    exact integral_sub hFp_int.integral_prod_left hFq_int.integral_prod_left
  have hlc := bathtub_layer_cake_gap P Q hf.1 hE_mem
  have hint_P_E : IntervalIntegrable (fun t => f (pmfTailProb P E t)) volume 0 Emax := by
    have hm : Monotone (fun t => f (pmfTailProb P E t)) := fun s t hst =>
      hf.1.1 (pmfTailProb_mem_Icc P E t) (pmfTailProb_mem_Icc P E s) (pmfTailProb_antitone P E hst)
    exact hm.intervalIntegrable
  have hint_Q_E : IntervalIntegrable (pmfLeProb Q E) volume 0 Emax := by
    have hm : Monotone (pmfLeProb Q E) := fun s t hst => by
      have h1 := pmfTailProb_add_leProb Q E s
      have h2 := pmfTailProb_add_leProb Q E t
      have h3 := pmfTailProb_antitone Q E hst
      linarith
    exact hm.intervalIntegrable
  rw [intervalIntegral.integral_sub hint_P_E hint_Q_E] at hlc
  change (1 - θ) * γ < ∫ ρ, (∫ t in Ioc (0 : ℝ) Emax, (Fp ρ t - Fq ρ t)) ∂μPi
  rw [hsub_outer]
  linarith

/-- **Tightened Horizontal-Shift Threshold Extraction (Lemma 4 / `lem:app-tight`)**:
Under the asymmetric budget `η + δ₁ + δ₂ = θ * γ` (`θ ∈ (0, 1)`), `ω_f(exp(-R)) ≤ δ₁`, and
`M ≥ max(1/(4 δ₂²), R/(2 η²))`, if `E_Q[E] - E_{Q̃*}[E] > γ > 0`, there exist fixed coins
`ρ : Fin M → Ω` and an integer threshold `τ ∈ {1, …, M + 1}` such that the flat deterministic
threshold circuit `C*(y) := 1[∑_{m=1}^M B(y; ρ_m) ≥ τ]` violates `f`-privacy of `(P, Q)` by
strictly more than `(1 - θ) * γ`:
`1 - P_Q[C* = true] < f(P_P[C* = true]) - (1 - θ) * γ`. -/
theorem horizontal_shift_threshold_extraction_tight [Nonempty Y]
    (P Q : PMF Y) {f : ℝ → ℝ} (hf : IsContinuousTradeoff f)
    (B : Y → Ω → Bool) (μ : Measure Ω) [IsProbabilityMeasure μ] (hB : ∀ y, Measurable (B y))
    {γ θ η δ₁ δ₂ R : ℝ} {M : ℕ}
    (hγ : 0 < γ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hη : 0 < η) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hsplit : η + δ₁ + δ₂ = θ * γ)
    (hR : 0 < R) (hmod : tradeoffModulus f (Real.exp (-R)) ≤ δ₁)
    (hM_var : 1 / (4 * δ₂ ^ 2) ≤ (M : ℝ)) (hM_hoeff : R / (2 * η ^ 2) ≤ (M : ℝ))
    (hgap : γ < pmfExpect Q (scoreOfCircuit B μ) -
      pmfExpect (bathtubPMF P f hf.1 (scoreOfCircuit B μ)) (scoreOfCircuit B μ)) :
    ∃ (ρ : Fin M → Ω) (τ : ℕ), 1 ≤ τ ∧ τ ≤ M + 1 ∧
      1 - pmfBoolProb Q (thresholdCircuit B M ρ τ) <
        f (pmfBoolProb P (thresholdCircuit B M ρ τ)) - (1 - θ) * γ := by
  have hexp := horizontal_shift_expected_gap P Q hf B μ hB hγ hθ0 hθ1 hη hδ₁ hδ₂ hsplit hR hmod
    hM_var hM_hoeff hgap
  let E : Y → ℝ := scoreOfCircuit B μ
  have hE_mem : ∀ y, E y ∈ Icc (0 : ℝ) 1 := scoreOfCircuit_mem_Icc B μ hB
  let Emax : ℝ := scoreMax E
  have hEmax_mem : Emax ∈ Icc (0 : ℝ) 1 := scoreMax_mem_Icc hE_mem
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_var
  have hM_pos : 0 < M := Nat.cast_pos.mp hM_pos_real
  let μPi : Measure (Fin M → Ω) := Measure.pi fun _ : Fin M => μ
  -- First extract a realizing pair `(ρ, t)` with `t ∈ Ioc 0 Emax` and `Z(ρ, t) > (1 - θ) * γ`.
  have hex_pair : ∃ (ρ : Fin M → Ω) (t : ℝ), t ∈ Ioc (0 : ℝ) Emax ∧
      (1 - θ) * γ <
        f (pmfTailProb P (empiricalScore B M · ρ) t) -
        pmfLeProb Q (empiricalScore B M · ρ) t := by
    by_contra hno
    push Not at hno
    have hinner_le : ∀ ρ : Fin M → Ω,
        ∫ t in Ioc (0 : ℝ) Emax,
          (f (pmfTailProb P (empiricalScore B M · ρ) t) -
           pmfLeProb Q (empiricalScore B M · ρ) t) ≤ (1 - θ) * γ := by
      intro ρ
      have hint_sub : IntegrableOn
          (fun t => f (pmfTailProb P (empiricalScore B M · ρ) t) -
                    pmfLeProb Q (empiricalScore B M · ρ) t)
          (Ioc (0 : ℝ) Emax) volume := by
        have hm1 : Monotone (fun t => f (pmfTailProb P (empiricalScore B M · ρ) t)) :=
          fun s t hst => hf.1.1 (pmfTailProb_mem_Icc P _ t) (pmfTailProb_mem_Icc P _ s)
            (pmfTailProb_antitone P _ hst)
        have hm2 : Monotone (pmfLeProb Q (empiricalScore B M · ρ)) := fun s t hst => by
          have := pmfTailProb_antitone Q (empiricalScore B M · ρ) hst
          linarith [pmfTailProb_add_leProb Q (empiricalScore B M · ρ) s,
                    pmfTailProb_add_leProb Q (empiricalScore B M · ρ) t]
        have hi1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hEmax_mem.1).mp
          (hm1.intervalIntegrable (μ := volume) (a := 0) (b := Emax))
        have hi2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hEmax_mem.1).mp
          (hm2.intervalIntegrable (μ := volume) (a := 0) (b := Emax))
        exact hi1.sub hi2
      have hle_const : ∫ t in Ioc (0 : ℝ) Emax,
          (f (pmfTailProb P (empiricalScore B M · ρ) t) -
           pmfLeProb Q (empiricalScore B M · ρ) t) ≤
          ∫ _ in Ioc (0 : ℝ) Emax, ((1 - θ) * γ) :=
        setIntegral_mono_on hint_sub
          (integrableOn_const (by simp : volume (Ioc (0 : ℝ) Emax) ≠ ∞))
          measurableSet_Ioc fun t ht => hno ρ t ht
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hEmax_mem.1] at hle_const
      have hpos : 0 ≤ (1 - θ) * γ := mul_nonneg (by linarith) hγ.le
      nlinarith [hEmax_mem.2]
    have houter_le : ∫ ρ, (∫ t in Ioc (0 : ℝ) Emax,
        (f (pmfTailProb P (empiricalScore B M · ρ) t) -
         pmfLeProb Q (empiricalScore B M · ρ) t)) ∂μPi ≤ (1 - θ) * γ := by
      have houter_int : Integrable (fun ρ => ∫ t in Ioc (0 : ℝ) Emax,
          (f (pmfTailProb P (empiricalScore B M · ρ) t) -
           pmfLeProb Q (empiricalScore B M · ρ) t)) μPi := by
        have htail_m : Measurable (fun p : (Fin M → Ω) × ℝ => pmfTailProb P (empiricalScore B M · p.1) p.2) := by
          unfold pmfTailProb
          refine Finset.measurable_sum Finset.univ fun y _ => ?_
          exact Measurable.ite (measurableSet_lt measurable_snd
            ((measurable_empiricalScore B hB M y).comp measurable_fst)) measurable_const measurable_const
        have hle_m : Measurable (fun p : (Fin M → Ω) × ℝ => pmfLeProb Q (empiricalScore B M · p.1) p.2) := by
          unfold pmfLeProb
          refine Finset.measurable_sum Finset.univ fun y _ => ?_
          exact Measurable.ite (measurableSet_le
            ((measurable_empiricalScore B hB M y).comp measurable_fst) measurable_snd) measurable_const measurable_const
        have hFp_m : Measurable (fun p : (Fin M → Ω) × ℝ => f (pmfTailProb P (empiricalScore B M · p.1) p.2)) := by
          have hcont : Continuous (f ∘ clamp01) :=
            hf.2.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) clamp01_mem_Icc
          have heq : (fun p : (Fin M → Ω) × ℝ => f (pmfTailProb P (empiricalScore B M · p.1) p.2)) =
              (f ∘ clamp01) ∘ (fun p : (Fin M → Ω) × ℝ => pmfTailProb P (empiricalScore B M · p.1) p.2) := by
            funext ⟨ρ, t⟩; simp only [Function.comp_apply]; rw [clamp01_eq_self (pmfTailProb_mem_Icc P _ t)]
          rw [heq]; exact hcont.measurable.comp htail_m
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) Emax)) :=
          ⟨by simp [Real.volume_Ioc]⟩
        have hjoint : Integrable (fun p : (Fin M → Ω) × ℝ =>
            f (pmfTailProb P (empiricalScore B M · p.1) p.2) -
            pmfLeProb Q (empiricalScore B M · p.1) p.2)
            (μPi.prod (volume.restrict (Ioc (0 : ℝ) Emax))) :=
          Integrable.of_bound (hFp_m.sub hle_m).aestronglyMeasurable 2
            (ae_of_all _ fun ⟨ρ, t⟩ => by
              have h1 := pmfTailProb_mem_Icc P (empiricalScore B M · ρ) t
              have h2 := pmfLeProb_mem_Icc Q (empiricalScore B M · ρ) t
              rw [Real.norm_eq_abs, abs_le]
              exact ⟨by linarith [validTradeoff_f_nonneg hf.1 h1, h2.2],
                     by linarith [validTradeoff_f_le_one hf.1 h1, h2.1]⟩)
        exact hjoint.integral_prod_left
      calc ∫ ρ, (∫ t in Ioc (0 : ℝ) Emax,
              (f (pmfTailProb P (empiricalScore B M · ρ) t) -
               pmfLeProb Q (empiricalScore B M · ρ) t)) ∂μPi
          ≤ ∫ _, ((1 - θ) * γ) ∂μPi := integral_mono houter_int (integrable_const _) hinner_le
        _ = (1 - θ) * γ := by simp
    linarith
  obtain ⟨ρ, t, ht_mem, hstrict⟩ := hex_pair
  let τ : ℕ := Nat.floor ((M : ℝ) * t) + 1
  have hτ1 : 1 ≤ τ := Nat.succ_le_succ (Nat.zero_le _)
  have hτM : τ ≤ M + 1 := by
    have hle : (M : ℝ) * t ≤ (M : ℝ) := mul_le_of_le_one_right hM_pos_real.le (ht_mem.2.trans hEmax_mem.2)
    have hfl : Nat.floor ((M : ℝ) * t) ≤ M := Nat.floor_le_of_le hle
    omega
  have hP_eq : pmfBoolProb P (thresholdCircuit B M ρ τ) =
      pmfTailProb P (empiricalScore B M · ρ) t := by
    unfold pmfBoolProb pmfTailProb
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [τ]
    simp [thresholdCircuit_iff_empiricalScore_gt B hM_pos ρ ht_mem.1.le y]
  have hQ_eq : 1 - pmfBoolProb Q (thresholdCircuit B M ρ τ) =
      pmfLeProb Q (empiricalScore B M · ρ) t := by
    have hq : pmfBoolProb Q (thresholdCircuit B M ρ τ) =
        pmfTailProb Q (empiricalScore B M · ρ) t := by
      unfold pmfBoolProb pmfTailProb
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [τ]
      simp [thresholdCircuit_iff_empiricalScore_gt B hM_pos ρ ht_mem.1.le y]
    rw [hq]
    linarith [pmfTailProb_add_leProb Q (empiricalScore B M · ρ) t]
  refine ⟨ρ, τ, hτ1, hτM, ?_⟩
  rw [hP_eq, hQ_eq]
  linarith

/-- **Lemma 2 (`lem:hoeffding`): Horizontal-Shift Threshold Extraction** (symmetric `γ/4` budget):
setting `M ≥ max(4/γ², 8R/γ²)` with `ω_f(exp(-R)) ≤ γ/4`, any gap `E_Q[E] - E_{Q̃*}[E] > γ > 0`
yields fixed coins `ρ : Fin M → Ω` and threshold `τ ∈ {1, …, M + 1}` whose flat circuit `C*`
violates `f`-privacy of `(P, Q)` by strictly more than `γ / 4`. -/
theorem horizontal_shift_threshold_extraction [Nonempty Y]
    (P Q : PMF Y) {f : ℝ → ℝ} (hf : IsContinuousTradeoff f)
    (B : Y → Ω → Bool) (μ : Measure Ω) [IsProbabilityMeasure μ] (hB : ∀ y, Measurable (B y))
    {γ R : ℝ} {M : ℕ}
    (hγ : 0 < γ) (hR : 0 < R) (hmod : tradeoffModulus f (Real.exp (-R)) ≤ γ / 4)
    (hM_var : 4 / γ ^ 2 ≤ (M : ℝ)) (hM_hoeff : 8 * R / γ ^ 2 ≤ (M : ℝ))
    (hgap : γ < pmfExpect Q (scoreOfCircuit B μ) -
      pmfExpect (bathtubPMF P f hf.1 (scoreOfCircuit B μ)) (scoreOfCircuit B μ)) :
    ∃ (ρ : Fin M → Ω) (τ : ℕ), 1 ≤ τ ∧ τ ≤ M + 1 ∧
      1 - pmfBoolProb Q (thresholdCircuit B M ρ τ) <
        f (pmfBoolProb P (thresholdCircuit B M ρ τ)) - γ / 4 := by
  have h := horizontal_shift_threshold_extraction_tight P Q hf B μ hB
    (γ := γ) (θ := 3 / 4) (η := γ / 4) (δ₁ := γ / 4) (δ₂ := γ / 4) (R := R) (M := M)
    hγ (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by ring)
    hR hmod
    (by have : 1 / (4 * (γ / 4) ^ 2) = 4 / γ ^ 2 := by field_simp [hγ.ne']
        linarith)
    (by have : R / (2 * (γ / 4) ^ 2) = 8 * R / γ ^ 2 := by field_simp [hγ.ne']; ring
        linarith)
    hgap
  obtain ⟨ρ, τ, h1, h2, h3⟩ := h
  exact ⟨ρ, τ, h1, h2, by linarith⟩

/-- **Proposition 4 (`prop:app-uniform-mc`): Uniform Random Coin & Threshold Sampling Without
Knowing `E_max`**. Drawing `ρ ~ μ^M` and `t ~ Unif((0, 1])` independently hits a
`(γ/8)`-violating threshold `t ≤ E_max` with probability strictly greater than `γ / 8`. -/
theorem uniform_mc_threshold_extraction [Nonempty Y]
    (P Q : PMF Y) {f : ℝ → ℝ} (hf : IsContinuousTradeoff f)
    (B : Y → Ω → Bool) (μ : Measure Ω) [IsProbabilityMeasure μ] (hB : ∀ y, Measurable (B y))
    {γ R : ℝ} {M : ℕ}
    (hγ : 0 < γ) (hR : 0 < R) (hmod : tradeoffModulus f (Real.exp (-R)) ≤ γ / 4)
    (hM_var : 4 / γ ^ 2 ≤ (M : ℝ)) (hM_hoeff : 8 * R / γ ^ 2 ≤ (M : ℝ))
    (hgap : γ < pmfExpect Q (scoreOfCircuit B μ) -
      pmfExpect (bathtubPMF P f hf.1 (scoreOfCircuit B μ)) (scoreOfCircuit B μ)) :
    γ / 8 <
      ((Measure.pi fun _ : Fin M => μ).prod (volume.restrict (Ioc (0 : ℝ) 1))).real
        {p : (Fin M → Ω) × ℝ | p.2 ≤ scoreMax (scoreOfCircuit B μ) ∧
          γ / 8 < f (pmfTailProb P (empiricalScore B M · p.1) p.2) -
                  pmfLeProb Q (empiricalScore B M · p.1) p.2} := by
  let E : Y → ℝ := scoreOfCircuit B μ
  have hE_mem : ∀ y, E y ∈ Icc (0 : ℝ) 1 := scoreOfCircuit_mem_Icc B μ hB
  let Emax : ℝ := scoreMax E
  have hEmax_mem : Emax ∈ Icc (0 : ℝ) 1 := scoreMax_mem_Icc hE_mem
  let μPi : Measure (Fin M → Ω) := Measure.pi fun _ : Fin M => μ
  let U : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hU_prob : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Ioc]⟩
  let prodMeas : Measure ((Fin M → Ω) × ℝ) := μPi.prod U
  let Z : (Fin M → Ω) × ℝ → ℝ := fun p =>
    f (pmfTailProb P (empiricalScore B M · p.1) p.2) -
    pmfLeProb Q (empiricalScore B M · p.1) p.2
  have hI := horizontal_shift_expected_gap P Q hf B μ hB
    (γ := γ) (θ := 3 / 4) (η := γ / 4) (δ₁ := γ / 4) (δ₂ := γ / 4) (R := R) (M := M)
    hγ (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by ring)
    hR hmod
    (by have : 1 / (4 * (γ / 4) ^ 2) = 4 / γ ^ 2 := by field_simp [hγ.ne']
        linarith)
    (by have : R / (2 * (γ / 4) ^ 2) = 8 * R / γ ^ 2 := by field_simp [hγ.ne']; ring
        linarith)
    hgap
  have hI' : γ / 4 < ∫ ρ, (∫ t in Ioc (0 : ℝ) Emax, Z (ρ, t)) ∂μPi := by
    change (1 - 3 / 4) * γ < ∫ ρ, (∫ t in Ioc (0 : ℝ) Emax, Z (ρ, t)) ∂μPi at hI
    linarith
  have hZ_m : Measurable Z := by
    have htail_m : Measurable (fun p : (Fin M → Ω) × ℝ => pmfTailProb P (empiricalScore B M · p.1) p.2) := by
      unfold pmfTailProb
      refine Finset.measurable_sum Finset.univ fun y _ => ?_
      exact Measurable.ite (measurableSet_lt measurable_snd
        ((measurable_empiricalScore B hB M y).comp measurable_fst)) measurable_const measurable_const
    have hle_m : Measurable (fun p : (Fin M → Ω) × ℝ => pmfLeProb Q (empiricalScore B M · p.1) p.2) := by
      unfold pmfLeProb
      refine Finset.measurable_sum Finset.univ fun y _ => ?_
      exact Measurable.ite (measurableSet_le
        ((measurable_empiricalScore B hB M y).comp measurable_fst) measurable_snd) measurable_const measurable_const
    have hFp_m : Measurable (fun p : (Fin M → Ω) × ℝ => f (pmfTailProb P (empiricalScore B M · p.1) p.2)) := by
      have hcont : Continuous (f ∘ clamp01) :=
        hf.2.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) clamp01_mem_Icc
      have heq : (fun p : (Fin M → Ω) × ℝ => f (pmfTailProb P (empiricalScore B M · p.1) p.2)) =
          (f ∘ clamp01) ∘ (fun p : (Fin M → Ω) × ℝ => pmfTailProb P (empiricalScore B M · p.1) p.2) := by
        funext ⟨ρ, t⟩; simp only [Function.comp_apply]; rw [clamp01_eq_self (pmfTailProb_mem_Icc P _ t)]
      rw [heq]; exact hcont.measurable.comp htail_m
    exact hFp_m.sub hle_m
  let A : Set ((Fin M → Ω) × ℝ) := {p | p.2 ≤ Emax ∧ γ / 8 < Z p}
  have hA_m : MeasurableSet A :=
    (measurableSet_le measurable_snd measurable_const).inter (measurableSet_lt measurable_const hZ_m)
  let W : (Fin M → Ω) × ℝ → ℝ := fun p => if p.2 ≤ Emax then Z p else 0
  have hW_m : Measurable W :=
    Measurable.ite (measurableSet_le measurable_snd measurable_const) hZ_m measurable_const
  have hZ_bdd : ∀ p, |Z p| ≤ 2 := fun p => by
    have h1 := pmfTailProb_mem_Icc P (empiricalScore B M · p.1) p.2
    have h2 := pmfLeProb_mem_Icc Q (empiricalScore B M · p.1) p.2
    rw [abs_le]
    exact ⟨by linarith [validTradeoff_f_nonneg hf.1 h1, h2.2],
           by linarith [validTradeoff_f_le_one hf.1 h1, h2.1]⟩
  have hZ_le1 : ∀ p, Z p ≤ 1 := fun p => by
    have h1 := pmfTailProb_mem_Icc P (empiricalScore B M · p.1) p.2
    have h2 := pmfLeProb_mem_Icc Q (empiricalScore B M · p.1) p.2
    linarith [validTradeoff_f_le_one hf.1 h1, h2.1]
  have hW_int : Integrable W prodMeas :=
    Integrable.of_bound hW_m.aestronglyMeasurable 2
      (ae_of_all _ fun p => by
        dsimp only [W]; split_ifs
        · rw [Real.norm_eq_abs]; exact hZ_bdd p
        · simp)
  have hI_eq : ∫ p, W p ∂prodMeas = ∫ ρ, (∫ t in Ioc (0 : ℝ) Emax, Z (ρ, t)) ∂μPi := by
    rw [MeasureTheory.integral_prod W hW_int]
    refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
    dsimp only
    have hrew : (fun t => W (ρ, t)) = (Iic Emax).indicator (fun t => Z (ρ, t)) := by
      funext t; simp [W, Set.indicator_apply]
    rw [hrew, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hinter : Iic Emax ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) Emax := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hEmax_mem.2⟩
    rw [hinter]
  have hpt : ∀ p, W p ≤ A.indicator (fun _ => (1 : ℝ)) p + γ / 8 := fun p => by
    dsimp only [W]
    by_cases h1 : p.2 ≤ Emax
    · simp only [h1, ↓reduceIte]
      by_cases h2 : γ / 8 < Z p
      · have hpA : p ∈ A := ⟨h1, h2⟩
        rw [Set.indicator_of_mem hpA]
        linarith [hZ_le1 p]
      · have hpA : p ∉ A := fun h => h2 h.2
        rw [Set.indicator_of_notMem hpA, zero_add]
        exact not_lt.mp h2
    · simp only [h1, ↓reduceIte]
      have hpA : p ∉ A := fun h => h1 h.1
      rw [Set.indicator_of_notMem hpA, zero_add]
      linarith
  have hind_int : Integrable (fun p => A.indicator (fun _ => (1 : ℝ)) p + γ / 8) prodMeas :=
    ((integrable_const (1 : ℝ)).indicator hA_m).add (integrable_const _)
  have hle_int := integral_mono hW_int hind_int hpt
  rw [hI_eq, integral_add ((integrable_const (1 : ℝ)).indicator hA_m) (integrable_const _),
      integral_indicator hA_m, setIntegral_const, smul_eq_mul, mul_one,
      integral_const] at hle_int
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle_int
  change γ / 8 < (prodMeas A).toReal
  linarith

end HorizontalShiftExtraction

/-!
## Section 5: Adaptive Transcripts and Backward Canonical-Pair Pullback (Lemma 3 `lem:pullback`)
-/

section BackwardPullback

/-- `k`-round adaptive transcript distribution `adaptiveTranscriptPMF P k : PMF (Fin k → Y)`
generated by sequential conditional `PMF` kernels `P j : (Fin j → Y) → PMF Y`. -/
noncomputable def adaptiveTranscriptPMF {Y : Type*}
    (P : ∀ j : ℕ, (Fin j → Y) → PMF Y) : ∀ k : ℕ, PMF (Fin k → Y)
  | 0 => PMF.pure Fin.elim0
  | k + 1 =>
      (adaptiveTranscriptPMF P k).bind fun y_lt =>
        (P k y_lt).map fun y => Fin.snoc (α := fun _ => Y) y_lt y

/-- Exact expectation recursion for `adaptiveTranscriptPMF` on a finite alphabet `Y`:
`E_{y_{1:k+1}}[g] = E_{y_{1:k}}[ E_{y_{k+1} ~ P_k(· | y_{1:k})}[g(y_{1:k}, y_{k+1})] ]`. -/
theorem pmfExpect_adaptiveTranscriptPMF_succ {Y : Type*} [Fintype Y]
    (P : ∀ j : ℕ, (Fin j → Y) → PMF Y) (k : ℕ) (g : (Fin (k + 1) → Y) → ℝ) :
    pmfExpect (adaptiveTranscriptPMF P (k + 1)) g =
      pmfExpect (adaptiveTranscriptPMF P k) fun y_lt =>
        pmfExpect (P k y_lt) fun y => g (Fin.snoc (α := fun _ => Y) y_lt y) := by
  classical
  -- Pointwise PMF formula for `adaptiveTranscriptPMF P (k + 1)`.
  have hval : ∀ z : Fin (k + 1) → Y,
      adaptiveTranscriptPMF P (k + 1) z =
        adaptiveTranscriptPMF P k (Fin.init z) * P k (Fin.init z) (z (Fin.last k)) := by
    intro z
    simp only [adaptiveTranscriptPMF, PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single (Fin.init z)]
    · rw [tsum_eq_single (z (Fin.last k))]
      · simp [Fin.snoc_init_self]
      · intro y hy
        have hne : z ≠ Fin.snoc (α := fun _ => Y) (Fin.init z) y := by
          intro heq
          have hlast := congrArg (fun f => f (Fin.last k)) heq
          simp only [Fin.snoc_last] at hlast
          exact hy hlast.symm
        simp [hne]
    · intro y_lt hy_lt
      refine mul_eq_zero.mpr (Or.inr (tsum_eq_zero_iff.mpr fun y => ?_))
      have hne : z ≠ Fin.snoc (α := fun _ => Y) y_lt y := by
        intro heq
        apply hy_lt
        ext i
        have hi := congrArg (fun f => f i.castSucc) heq
        simpa [Fin.init, Fin.snoc_castSucc] using hi.symm
      exact ite_eq_right hne
  -- Reindex the sum over `Fin (k + 1) → Y` via `(Fin k → Y) × Y ≃ (Fin (k + 1) → Y)`.
  let e : (Fin k → Y) × Y ≃ (Fin (k + 1) → Y) :=
    { toFun := fun p => Fin.snoc (α := fun _ => Y) p.1 p.2
      invFun := fun z => (Fin.init z, z (Fin.last k))
      left_inv := fun ⟨y_lt, y⟩ => by
        ext i
        · simp [Fin.init, Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun z => Fin.snoc_init_self z }
  unfold pmfExpect
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y_lt _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hinit : Fin.init (e (y_lt, y)) = y_lt := by ext i; simp [e, Fin.init, Fin.snoc_castSucc]
  have hlast : (e (y_lt, y)) (Fin.last k) = y := by simp [e, Fin.snoc_last]
  have he_app : e (y_lt, y) = Fin.snoc (α := fun _ => Y) y_lt y := rfl
  rw [hval (e (y_lt, y)), hinit, hlast, he_app, ENNReal.toReal_mul]
  ring

lemma discreteMeasurableSpace_fin_pi {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] (j : ℕ) :
    DiscreteMeasurableSpace (Fin j → Y) := by
  refine ⟨fun s => ?_⟩
  have hsing : ∀ x : Fin j → Y, MeasurableSet ({x} : Set (Fin j → Y)) := fun x => by
    have heq : ({x} : Set (Fin j → Y)) = ⋂ i : Fin j, (fun f : Fin j → Y => f i) ⁻¹' {x i} := by
      ext f; simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i (measurableSet_singleton (x i))
  have hbi : s = ⋃ x ∈ s, ({x} : Set (Fin j → Y)) := by ext f; simp
  rw [hbi]
  exact MeasurableSet.biUnion (Set.to_countable s) fun x _ => hsing x

/-- Direct bridge between `adaptiveTranscriptPMF` and `DPTheory.adaptivePi` from
`DPTheory.Composition`. -/
theorem adaptiveTranscriptPMF_toMeasure_eq_adaptivePi {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P : ∀ j : ℕ, (Fin j → Y) → PMF Y) (k : ℕ) :
    (adaptiveTranscriptPMF P k).toMeasure =
      adaptivePi (fun j (_ : Unit) =>
        Kernel.mk (fun y_lt => (P j y_lt).toMeasure)
          (@Measurable.of_discrete _ _ _ _ (discreteMeasurableSpace_fin_pi j) _))
        k () := by
  induction k with
  | zero =>
    have : DiscreteMeasurableSpace (Fin 0 → Y) := discreteMeasurableSpace_fin_pi 0
    simp only [adaptiveTranscriptPMF, adaptivePi]
    exact PMF.toMeasure_pure Fin.elim0
  | succ k ih =>
    have : DiscreteMeasurableSpace (Fin k → Y) := discreteMeasurableSpace_fin_pi k
    have : DiscreteMeasurableSpace (Fin (k + 1) → Y) := discreteMeasurableSpace_fin_pi (k + 1)
    let κAll : ∀ j : ℕ, Unit → Kernel (Fin j → Y) Y := fun j _ =>
      Kernel.mk (fun y_lt => (P j y_lt).toMeasure)
        (@Measurable.of_discrete _ _ _ _ (discreteMeasurableSpace_fin_pi j) _)
    have hmk : ∀ j x, IsMarkovKernel (κAll j x) :=
      fun j _ => ⟨fun y_lt => PMF.toMeasure.isProbabilityMeasure (P j y_lt)⟩
    have : IsMarkovKernel (κAll k ()) := hmk k ()
    have hprob_μ : IsProbabilityMeasure (adaptivePi κAll k ()) :=
      @instIsProbabilityMeasureAdaptivePi _ _ _ κAll hmk k ()
    change ((adaptiveTranscriptPMF P k).bind fun y_lt =>
        (P k y_lt).map fun y => Fin.snoc (α := fun _ => Y) y_lt y).toMeasure =
      ((adaptivePi κAll k ()).compProd (κAll k ())).map
        (fun p => Fin.snoc (α := fun _ => Y) p.1 p.2)
    rw [pmf_bind_toMeasure, ih]
    ext S hS
    rw [Measure.map_apply measurable_finSnoc hS, Measure.compProd_apply (measurable_finSnoc hS),
        Measure.bind_apply hS Measurable.of_discrete.aemeasurable]
    refine lintegral_congr fun y_lt => ?_
    rw [pmf_map_toMeasure, Measure.map_apply Measurable.of_discrete hS]
    rfl

/-- Measure-preserving decomposition of `Measure.pi` on `Fin (k + 1) → ℝ` into
`(Fin k → ℝ) × ℝ` via `Fin.init` and `Fin.last`. -/
private lemma integral_pi_fin_succ {k : ℕ} (μ : Fin (k + 1) → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (g : (Fin (k + 1) → ℝ) → ℝ)
    (hg : Integrable g (Measure.pi μ)) :
    ∫ x, g x ∂(Measure.pi μ) =
      ∫ u, (∫ x_lt, g (Fin.snoc (α := fun _ => ℝ) x_lt u) ∂(Measure.pi fun j : Fin k => μ j.castSucc))
        ∂(μ (Fin.last k)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have hmp : MeasurePreserving e (Measure.pi μ)
      ((μ (Fin.last k)).prod (Measure.pi fun j : Fin k => μ ((Fin.last k).succAbove j))) :=
    measurePreserving_piFinSuccAbove μ (Fin.last k)
  have he_symm : ∀ (u : ℝ) (x_lt : Fin k → ℝ),
      e.symm (u, x_lt) = Fin.snoc (α := fun _ => ℝ) x_lt u := by
    intro u x_lt
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc_last]
    · intro j
      have hsucc : (Fin.last k).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
      simp only [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc_castSucc]
      rw [← hsucc]
      simp
  have hpi_eq : (Measure.pi fun j : Fin k => μ ((Fin.last k).succAbove j)) =
      (Measure.pi fun j : Fin k => μ j.castSucc) := by
    congr 1; funext j; rw [congrFun Fin.succAbove_last j]
  have hmp' : MeasurePreserving e (Measure.pi μ)
      ((μ (Fin.last k)).prod (Measure.pi fun j : Fin k => μ j.castSucc)) := by
    simpa only [hpi_eq] using hmp
  have hcomp : ∫ x, g x ∂(Measure.pi μ) =
      ∫ p, g (e.symm p) ∂((μ (Fin.last k)).prod (Measure.pi fun j : Fin k => μ j.castSucc)) :=
    (hmp'.symm.integral_comp' g).symm
  have hint_prod : Integrable (fun p : ℝ × (Fin k → ℝ) => g (e.symm p))
      ((μ (Fin.last k)).prod (Measure.pi fun j : Fin k => μ j.castSucc)) :=
    (hmp'.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
  rw [hcomp, MeasureTheory.integral_prod _ hint_prod]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  refine integral_congr_ae (ae_of_all _ fun x_lt => ?_)
  dsimp only
  rw [he_symm u x_lt]

/-- **Pointwise Backward Pullback Induction (Core of Lemma 3 `lem:pullback`)**:
For any measurable test `φ : (Fin k → Y) × U → [0, 1]` on an auxiliary measurable space `U`,
there exists a measurable test `ψ : (Fin k → ℝ) × U → [0, 1]` on canonical coordinates such that,
**pointwise for every `u : U`**:
1. `E_{x ~ P_can^k}[ψ(x, u)] = E_{y ~ P_{1:k}}[φ(y, u)]` (exact Type I preservation),
2. `E_{y ~ Q'_{1:k}}[φ(y, u)] ≤ E_{x ~ ∏ Q_{f_j}}[ψ(x, u)]` (Type II dominance). -/
private theorem backward_pullback_aux {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P Q' : ∀ j : ℕ, (Fin j → Y) → PMF Y)
    (fs : ℕ → ℝ → ℝ) (hfs : ∀ j, IsContinuousTradeoff (fs j)) :
    ∀ (k : ℕ) (U : Type) [MeasurableSpace U]
      (_hpriv : ∀ j < k, ∀ (y_lt : Fin j → Y), ∀ α ∈ Icc (0 : ℝ) 1,
        fs j α ≤ tradeoffFn (P j y_lt).toMeasure (Q' j y_lt).toMeasure α)
      (φ : (Fin k → Y) × U → ℝ) (_hφm : Measurable φ) (_hφ01 : ∀ p, φ p ∈ Icc (0 : ℝ) 1),
      ∃ ψ : (Fin k → ℝ) × U → ℝ,
        Measurable ψ ∧ (∀ p, ψ p ∈ Icc (0 : ℝ) 1) ∧
        (∀ u : U,
          ∫ x, ψ (x, u) ∂(Measure.pi fun _ : Fin k => canonicalP) =
            pmfExpect (adaptiveTranscriptPMF P k) fun y => φ (y, u)) ∧
        (∀ u : U,
          pmfExpect (adaptiveTranscriptPMF Q' k) (fun y => φ (y, u)) ≤
            ∫ x, ψ (x, u) ∂(Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j))) := by
  intro k
  induction k with
  | zero =>
    intro U _ _ φ hφm hφ01
    refine ⟨fun p => φ (Fin.elim0, p.2),
      hφm.comp (measurable_const.prodMk measurable_snd),
      fun p => hφ01 (Fin.elim0, p.2), ?_, ?_⟩
    · intro u
      have huniq : ∀ x : Fin 0 → Y, x = Fin.elim0 := fun x => funext fun i => i.elim0
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      unfold pmfExpect adaptiveTranscriptPMF
      rw [Finset.sum_eq_single Fin.elim0 (fun y _ hy => absurd (huniq y) hy)
            (fun h => absurd (Finset.mem_univ _) h),
          PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    · intro u
      have huniq : ∀ x : Fin 0 → Y, x = Fin.elim0 := fun x => funext fun i => i.elim0
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      unfold pmfExpect adaptiveTranscriptPMF
      rw [Finset.sum_eq_single Fin.elim0 (fun y _ hy => absurd (huniq y) hy)
            (fun h => absurd (Finset.mem_univ _) h),
          PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  | succ k ih =>
    intro U _ hpriv φ hφm hφ01
    have hdisc_k : DiscreteMeasurableSpace (Fin k → Y) := discreteMeasurableSpace_fin_pi k
    -- Define round-`k` conditional acceptance rate `a(y_{<k}, u) = E_{P_k}[φ(snoc y_{<k} ·, u)]`.
    let a : (Fin k → Y) × U → ℝ := fun p =>
      pmfExpect (P k p.1) fun y => φ (Fin.snoc (α := fun _ => Y) p.1 y, p.2)
    have ha_m : Measurable a := by
      classical
      have ha_eq : a = fun p => ∑ y_lt : Fin k → Y,
          if p.1 = y_lt then pmfExpect (P k y_lt) fun y => φ (Fin.snoc (α := fun _ => Y) y_lt y, p.2)
          else 0 := by
        funext ⟨y_lt, u⟩
        rw [Finset.sum_eq_single y_lt (fun z _ hz => ite_eq_right hz.symm)
              (fun h => absurd (Finset.mem_univ _) h)]
        simp [a]
      rw [ha_eq]
      refine Finset.measurable_sum Finset.univ fun y_lt _ => ?_
      have hset : MeasurableSet {p : (Fin k → Y) × U | p.1 = y_lt} :=
        measurable_fst (MeasurableSet.of_discrete (s := {y_lt}))
      refine Measurable.ite hset ?_ measurable_const
      unfold pmfExpect
      refine Finset.measurable_sum Finset.univ fun y _ => ?_
      exact measurable_const.mul (hφm.comp (measurable_const.prodMk measurable_snd))
    have ha_mem : ∀ p, a p ∈ Icc (0 : ℝ) 1 := fun p => by
      refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (hφ01 _).1, ?_⟩
      calc a p ≤ ∑ y : Y, (P k p.1 y).toReal :=
            Finset.sum_le_sum fun y _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hφ01 _).2
        _ = 1 := pmf_sum_toReal (P k p.1)
    -- Define pulled-back test `φ' : (Fin k → Y) × (ℝ × U) → {0, 1}` via `1[u_k ≤ a(y_{<k}, u)]`.
    let φ' : (Fin k → Y) × (ℝ × U) → ℝ := fun p =>
      if p.2.1 ≤ a (p.1, p.2.2) then 1 else 0
    have hφ'_m : Measurable φ' := by
      have hset : MeasurableSet {p : (Fin k → Y) × (ℝ × U) | p.2.1 ≤ a (p.1, p.2.2)} :=
        measurableSet_le (measurable_fst.comp measurable_snd)
          (ha_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      exact Measurable.ite hset measurable_const measurable_const
    have hφ'_01 : ∀ p, φ' p ∈ Icc (0 : ℝ) 1 := fun p => by
      dsimp only [φ']; split_ifs <;> simp
    have hpriv_k : ∀ j < k, ∀ (y_lt : Fin j → Y), ∀ α ∈ Icc (0 : ℝ) 1,
        fs j α ≤ tradeoffFn (P j y_lt).toMeasure (Q' j y_lt).toMeasure α :=
      fun j hj => hpriv j (Nat.lt_succ_of_lt hj)
    obtain ⟨ψ', hψ'm, hψ'01, hψ'P, hψ'Q⟩ := ih (ℝ × U) hpriv_k φ' hφ'_m hφ'_01
    let ψ : (Fin (k + 1) → ℝ) × U → ℝ := fun p => ψ' (Fin.init p.1, (p.1 (Fin.last k), p.2))
    have hinit_m : Measurable (fun x : Fin (k + 1) → ℝ => Fin.init x) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc
    have hψ_m : Measurable ψ :=
      hψ'm.comp ((hinit_m.comp measurable_fst).prodMk
        (((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk measurable_snd))
    have hψ_01 : ∀ p, ψ p ∈ Icc (0 : ℝ) 1 := fun p => hψ'01 _
    refine ⟨ψ, hψ_m, hψ_01, ?_, ?_⟩
    · -- Exact Type I equality under `Measure.pi canonicalP`.
      intro u
      have hint_ψ : Integrable (fun x : Fin (k + 1) → ℝ => ψ (x, u))
          (Measure.pi fun _ : Fin (k + 1) => canonicalP) :=
        Integrable.of_bound (hψ_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hψ_01 (x, u)).1]; exact (hψ_01 (x, u)).2)
      rw [integral_pi_fin_succ (fun _ : Fin (k + 1) => canonicalP) _ hint_ψ]
      have hsnoc_simp : ∀ (uk : ℝ) (x_lt : Fin k → ℝ),
          ψ (Fin.snoc (α := fun _ => ℝ) x_lt uk, u) = ψ' (x_lt, (uk, u)) := fun uk x_lt => by
        have h1 : Fin.init (Fin.snoc (α := fun _ => ℝ) x_lt uk) = x_lt := by
          ext j; simp [Fin.init, Fin.snoc_castSucc]
        have h2 : (Fin.snoc (α := fun _ => ℝ) x_lt uk) (Fin.last k) = uk := Fin.snoc_last _ _
        simp [ψ, h1, h2]
      simp_rw [hsnoc_simp, hψ'P]
      rw [pmfExpect_adaptiveTranscriptPMF_succ]
      unfold pmfExpect
      have hterm_int : ∀ y_lt : Fin k → Y,
          Integrable (fun uk : ℝ => (adaptiveTranscriptPMF P k y_lt).toReal * φ' (y_lt, (uk, u)))
            canonicalP := fun y_lt =>
        Integrable.of_bound
          (measurable_const.mul (hφ'_m.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
          ((adaptiveTranscriptPMF P k y_lt).toReal)
          (ae_of_all _ fun uk => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
                abs_of_nonneg (hφ'_01 _).1]
            exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hφ'_01 _).2)
      rw [integral_finsetSum Finset.univ (fun y_lt _ => hterm_int y_lt)]
      refine Finset.sum_congr rfl fun y_lt _ => ?_
      rw [integral_const_mul]
      congr 1
      have hind : (fun uk : ℝ => φ' (y_lt, (uk, u))) =
          (Iic (a (y_lt, u))).indicator (fun _ => (1 : ℝ)) := by
        funext uk; simp [φ', Set.indicator_apply]
      rw [hind, integral_indicator_Iic_canonicalP (ha_mem (y_lt, u))]
      rfl
    · -- Type II dominance under `Measure.pi canonicalQ`.
      intro u
      have hint_ψ : Integrable (fun x : Fin (k + 1) → ℝ => ψ (x, u))
          (Measure.pi fun j : Fin (k + 1) => canonicalQ (fs j) (hfs j)) :=
        Integrable.of_bound (hψ_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hψ_01 (x, u)).1]; exact (hψ_01 (x, u)).2)
      rw [integral_pi_fin_succ (fun j : Fin (k + 1) => canonicalQ (fs j) (hfs j)) _ hint_ψ]
      have hsnoc_simp : ∀ (uk : ℝ) (x_lt : Fin k → ℝ),
          ψ (Fin.snoc (α := fun _ => ℝ) x_lt uk, u) = ψ' (x_lt, (uk, u)) := fun uk x_lt => by
        have h1 : Fin.init (Fin.snoc (α := fun _ => ℝ) x_lt uk) = x_lt := by
          ext j; simp [Fin.init, Fin.snoc_castSucc]
        have h2 : (Fin.snoc (α := fun _ => ℝ) x_lt uk) (Fin.last k) = uk := Fin.snoc_last _ _
        simp [ψ, h1, h2]
      simp_rw [hsnoc_simp]
      have hterm_int : ∀ y_lt : Fin k → Y,
          Integrable (fun uk : ℝ => (adaptiveTranscriptPMF Q' k y_lt).toReal * φ' (y_lt, (uk, u)))
            (canonicalQ (fs k) (hfs k)) := fun y_lt =>
        Integrable.of_bound
          (measurable_const.mul (hφ'_m.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
          ((adaptiveTranscriptPMF Q' k y_lt).toReal)
          (ae_of_all _ fun uk => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
                abs_of_nonneg (hφ'_01 _).1]
            exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hφ'_01 _).2)
      have hlhs_int : Integrable (fun uk : ℝ => pmfExpect (adaptiveTranscriptPMF Q' k)
          fun y_lt => φ' (y_lt, (uk, u))) (canonicalQ (fs k) (hfs k)) :=
        integrable_finsetSum Finset.univ fun y_lt _ => hterm_int y_lt
      have hrhs_int : Integrable (fun uk : ℝ =>
          ∫ x_lt, ψ' (x_lt, (uk, u)) ∂(Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j)))
          (canonicalQ (fs k) (hfs k)) := by
        have hjoint : Integrable (fun p : ℝ × (Fin k → ℝ) => ψ' (p.2, (p.1, u)))
            ((canonicalQ (fs k) (hfs k)).prod (Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j))) :=
          Integrable.of_bound
            (hψ'm.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))).aestronglyMeasurable 1
            (ae_of_all _ fun p => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hψ'01 _).1]; exact (hψ'01 _).2)
        exact hjoint.integral_prod_left
      -- Step 1: By per-round `f_k`-privacy, `E_{Q'_k}[φ(snoc y_{<k} ·, u)] ≤ 1 - f_k(a(y_{<k}, u))`.
      have hround_k : ∀ y_lt : Fin k → Y,
          pmfExpect (Q' k y_lt) (fun y => φ (Fin.snoc (α := fun _ => Y) y_lt y, u)) ≤
            1 - fs k (a (y_lt, u)) := by
        intro y_lt
        let test : Y → ℝ := fun y => φ (Fin.snoc (α := fun _ => Y) y_lt y, u)
        have hT := hpriv k (Nat.lt_succ_self k) y_lt (a (y_lt, u)) (ha_mem (y_lt, u))
        have hmem : 1 - pmfExpect (Q' k y_lt) test ∈
            { r : ℝ | ∃ χ : Y → ℝ, Measurable χ ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
              ∫ y, χ y ∂(P k y_lt).toMeasure ≤ a (y_lt, u) ∧
              r = 1 - ∫ y, χ y ∂(Q' k y_lt).toMeasure } :=
          ⟨test, Measurable.of_discrete, fun y => hφ01 _,
            by rw [integral_pmf_toMeasure],
            by rw [integral_pmf_toMeasure]⟩
        have hbdd : BddBelow { r : ℝ | ∃ χ : Y → ℝ, Measurable χ ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
            ∫ y, χ y ∂(P k y_lt).toMeasure ≤ a (y_lt, u) ∧
            r = 1 - ∫ y, χ y ∂(Q' k y_lt).toMeasure } := by
          refine ⟨0, ?_⟩
          rintro r ⟨χ, _, hχ01, -, rfl⟩
          rw [integral_pmf_toMeasure]
          have h1 : pmfExpect (Q' k y_lt) χ ≤ 1 := by
            calc pmfExpect (Q' k y_lt) χ ≤ ∑ y : Y, (Q' k y_lt y).toReal :=
                  Finset.sum_le_sum fun y _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hχ01 y).2
              _ = 1 := pmf_sum_toReal _
          linarith
        have hle := hT.trans (csInf_le hbdd hmem)
        linarith
      -- Step 2: Chain `pmfExpect Q'_{k+1} ≤ ∫ uk, pmfExpect Q'_k φ' ≤ ∫ uk, ∫ x_lt, ψ'`.
      rw [pmfExpect_adaptiveTranscriptPMF_succ]
      calc pmfExpect (adaptiveTranscriptPMF Q' k) (fun y_lt =>
              pmfExpect (Q' k y_lt) fun y => φ (Fin.snoc (α := fun _ => Y) y_lt y, u))
          ≤ pmfExpect (adaptiveTranscriptPMF Q' k) (fun y_lt => 1 - fs k (a (y_lt, u))) := by
            unfold pmfExpect
            exact Finset.sum_le_sum fun y_lt _ =>
              mul_le_mul_of_nonneg_left (hround_k y_lt) ENNReal.toReal_nonneg
        _ = ∫ uk, pmfExpect (adaptiveTranscriptPMF Q' k) (fun y_lt => φ' (y_lt, (uk, u)))
              ∂(canonicalQ (fs k) (hfs k)) := by
            unfold pmfExpect
            rw [integral_finsetSum Finset.univ (fun y_lt _ => hterm_int y_lt)]
            refine Finset.sum_congr rfl fun y_lt _ => ?_
            rw [integral_const_mul]
            congr 1
            have hind : (fun uk : ℝ => φ' (y_lt, (uk, u))) =
                (Iic (a (y_lt, u))).indicator (fun _ => (1 : ℝ)) := by
              funext uk; simp [φ', Set.indicator_apply]
            rw [hind, integral_indicator_Iic_canonicalQ (fs k) (hfs k) (ha_mem (y_lt, u))]
        _ ≤ ∫ uk, (∫ x_lt, ψ' (x_lt, (uk, u))
              ∂(Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j)))
              ∂(canonicalQ (fs k) (hfs k)) :=
            integral_mono hlhs_int hrhs_int fun uk => hψ'Q (uk, u)

/-- **Lemma 3 (`lem:pullback`): Backward Canonical-Pair Pullback**.
If `k` adaptive finite-alphabet kernels `(P_j, Q'_j)` satisfy unconditional per-round privacy
`T(P_j(· | y_{<j}), Q'_j(· | y_{<j})) ≥ f_j` for every `j < k` and every prefix `y_{<j}`, then
the joint `k`-round adaptive transcripts satisfy exact tensor composition:
`T(P_{1:k}, Q'_{1:k})(α) ≥ (f₁ ⊗ ⋯ ⊗ fₖ)(α)` for every `α ∈ [0, 1]`. -/
theorem backward_canonical_pullback {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P Q' : ∀ j : ℕ, (Fin j → Y) → PMF Y)
    (k : ℕ) (fs : ℕ → ℝ → ℝ) (hfs : ∀ j, IsContinuousTradeoff (fs j))
    (hpriv : ∀ j < k, ∀ (y_lt : Fin j → Y), ∀ α ∈ Icc (0 : ℝ) 1,
      fs j α ≤ tradeoffFn (P j y_lt).toMeasure (Q' j y_lt).toMeasure α) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      tensorTradeoff k (fun j : Fin k => fs j) (fun j : Fin k => hfs j) α ≤
        tradeoffFn (adaptiveTranscriptPMF P k).toMeasure (adaptiveTranscriptPMF Q' k).toMeasure α := by
  intro α hα
  have : DiscreteMeasurableSpace (Fin k → Y) := discreteMeasurableSpace_fin_pi k
  unfold tradeoffFn
  refine le_csInf ?_ ?_
  · exact ⟨1, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      by simpa using hα.1, by simp⟩
  rintro r ⟨φ, _, hφ01, hφP, rfl⟩
  rw [integral_pmf_toMeasure] at hφP ⊢
  obtain ⟨ψ, hψm, hψ01, hψP, hψQ⟩ :=
    backward_pullback_aux P Q' fs hfs k Unit hpriv (fun p => φ p.1)
      (Measurable.of_discrete.comp measurable_fst) (fun p => hφ01 p.1)
  have hP_eq := hψP ()
  have hQ_le := hψQ ()
  have hmem : 1 - ∫ x, ψ (x, ()) ∂(Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j)) ∈
      { s : ℝ | ∃ χ : (Fin k → ℝ) → ℝ, Measurable χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        ∫ x, χ x ∂(Measure.pi fun _ : Fin k => canonicalP) ≤ α ∧
        s = 1 - ∫ x, χ x ∂(Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j)) } :=
    ⟨fun x => ψ (x, ()), hψm.comp (measurable_id.prodMk measurable_const),
      fun x => hψ01 (x, ()), by linarith, rfl⟩
  have hbdd : BddBelow { s : ℝ | ∃ χ : (Fin k → ℝ) → ℝ, Measurable χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∫ x, χ x ∂(Measure.pi fun _ : Fin k => canonicalP) ≤ α ∧
      s = 1 - ∫ x, χ x ∂(Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j)) } := by
    refine ⟨0, ?_⟩
    rintro s ⟨χ, hχm, hχ01, -, rfl⟩
    have hint : Integrable χ (Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j)) :=
      Integrable.of_bound hχm.aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]; exact (hχ01 x).2)
    have h1 : ∫ x, χ x ∂(Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j)) ≤ 1 := by
      calc ∫ x, χ x ∂(Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j))
          ≤ ∫ _, (1 : ℝ) ∂(Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j)) :=
            integral_mono hint (integrable_const 1) fun x => (hχ01 x).2
        _ = 1 := by simp
    linarith
  have hten : tensorTradeoff k (fun j : Fin k => fs j) (fun j : Fin k => hfs j) α ≤
      1 - ∫ x, ψ (x, ()) ∂(Measure.pi fun j : Fin k => canonicalQ (fs j) (hfs j)) :=
    csInf_le hbdd hmem
  linarith

end BackwardPullback

/-!
## Section 6: Flat Left-to-Right Suffix-Simulation Hybrid, Exact `k`-Round Composition Theorems
(Theorem 1 Core & Asymptotic Theorem 1), and Fresh-`KeyGen` Sharpness Counterexample (Proposition 1)
-/

section HybridComposition

/-- Suffix continuation `suffixRun Q r d y_le : PMF (Fin (r + d) → Y)`: starting from an
`r`-round prefix `y_le : Fin r → Y`, runs rounds `r, r + 1, …, r + d - 1` of the adaptive
mechanism sequence `Q` and returns the completed `(r + d)`-round transcript. -/
noncomputable def suffixRun {Y : Type*} (Q : ∀ j : ℕ, (Fin j → Y) → PMF Y) :
    ∀ (r d : ℕ), (Fin r → Y) → PMF (Fin (r + d) → Y)
  | _, 0, y_le => PMF.pure y_le
  | r, d + 1, y_le =>
      (suffixRun Q r d y_le).bind fun z =>
        (Q (r + d) z).map fun y => Fin.snoc (α := fun _ => Y) z y

/-- Exact factorization of `adaptiveTranscriptPMF` into an `r`-round prefix followed by a
`d`-round real suffix continuation `suffixRun`. -/
theorem adaptiveTranscriptPMF_eq_bind_suffixRun {Y : Type*}
    (Q : ∀ j : ℕ, (Fin j → Y) → PMF Y) (r d : ℕ) :
    adaptiveTranscriptPMF Q (r + d) = (adaptiveTranscriptPMF Q r).bind (suffixRun Q r d) := by
  induction d with
  | zero =>
    simp [suffixRun]
  | succ d ih =>
    change adaptiveTranscriptPMF Q ((r + d) + 1) =
      (adaptiveTranscriptPMF Q r).bind (fun y_le =>
        (suffixRun Q r d y_le).bind fun z =>
          (Q (r + d) z).map fun y => Fin.snoc (α := fun _ => Y) z y)
    rw [adaptiveTranscriptPMF, ih, PMF.bind_bind]

/-- Agreement of `adaptiveTranscriptPMF` when two kernel families agree on all rounds `< m`. -/
lemma adaptiveTranscriptPMF_congr {Y : Type*}
    {Q₁ Q₂ : ∀ j : ℕ, (Fin j → Y) → PMF Y} {m : ℕ}
    (h : ∀ j < m, Q₁ j = Q₂ j) :
    adaptiveTranscriptPMF Q₁ m = adaptiveTranscriptPMF Q₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [adaptiveTranscriptPMF]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

/-- Agreement of `suffixRun` when two kernel families agree on all suffix rounds `≥ r`. -/
lemma suffixRun_congr {Y : Type*}
    {Q₁ Q₂ : ∀ j : ℕ, (Fin j → Y) → PMF Y} {r d : ℕ}
    (h : ∀ j, r ≤ j → j < r + d → Q₁ j = Q₂ j) (y_le : Fin r → Y) :
    suffixRun Q₁ r d y_le = suffixRun Q₂ r d y_le := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [suffixRun]
    rw [ih (fun j hj1 hj2 => h j hj1 (by omega)), h (r + d) (Nat.le_add_right r d) (by omega)]

/-- Expectation identity for `PMF.bind` on finite types:
`E_{p.bind K}[g] = E_{x ~ p}[E_{y ~ K x}[g y]]`. -/
lemma pmfExpect_bind {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF A) (K : A → PMF B) (g : B → ℝ) :
    pmfExpect (p.bind K) g = pmfExpect p (fun a => pmfExpect (K a) g) := by
  unfold pmfExpect
  have hval : ∀ b : B, (p.bind K b).toReal = ∑ a : A, (p a).toReal * (K a b).toReal := fun b => by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) (K a |>.apply_ne_top b))]
    refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
  simp_rw [hval, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Left-to-right hybrid kernel family `hybridKernel Q' Q j`: uses shadow/bathtub kernels `Q'` on
rounds `< j` and real kernels `Q` on rounds `≥ j`. -/
def hybridKernel {Y : Type*} (Q' Q : ∀ r : ℕ, (Fin r → Y) → PMF Y) (j : ℕ) :
    ∀ r : ℕ, (Fin r → Y) → PMF Y :=
  fun r => if r < j then Q' r else Q r

/-- Real-suffix acceptance score functional `E_{j, y_{<j}}(y)` (Paper 3, Section 4, Step 1,
"Real-suffix scores and bathtub kernels"): given prefix `y_{<j} : Fin j → Y` and round-`j` output
`y : Y` (with `j < k`), runs the real suffix rounds `j + 1, …, k - 1` of `Q` and returns the
expected value of `φ : (Fin k → Y) → ℝ`. -/
noncomputable def realSuffixScore {Y : Type*} [Fintype Y]
    (Q : ∀ r : ℕ, (Fin r → Y) → PMF Y) (k : ℕ) {j : ℕ} (hj : j < k)
    (φ : (Fin k → Y) → ℝ) (y_lt : Fin j → Y) (y : Y) : ℝ :=
  pmfExpect (suffixRun Q (j + 1) (k - (j + 1)) (Fin.snoc (α := fun _ => Y) y_lt y))
    fun z => φ (z ∘ Fin.cast (by omega))

lemma realSuffixScore_mem_Icc {Y : Type*} [Fintype Y]
    (Q : ∀ r : ℕ, (Fin r → Y) → PMF Y) (k : ℕ) {j : ℕ} (hj : j < k)
    {φ : (Fin k → Y) → ℝ} (hφ : ∀ z, φ z ∈ Icc (0 : ℝ) 1)
    (y_lt : Fin j → Y) (y : Y) :
    realSuffixScore Q k hj φ y_lt y ∈ Icc (0 : ℝ) 1 := by
  unfold realSuffixScore pmfExpect
  refine ⟨Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (hφ _).1, ?_⟩
  calc ∑ z, ((suffixRun Q (j + 1) (k - (j + 1)) (Fin.snoc y_lt y)) z).toReal *
          φ (z ∘ Fin.cast (by omega))
      ≤ ∑ z, ((suffixRun Q (j + 1) (k - (j + 1)) (Fin.snoc y_lt y)) z).toReal :=
        Finset.sum_le_sum fun z _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hφ _).2
    _ = 1 := pmf_sum_toReal _

private lemma pmfExpect_adaptiveTranscriptPMF_cast {Y : Type*} [Fintype Y]
    (K : ∀ r : ℕ, (Fin r → Y) → PMF Y) {m n : ℕ} (h : m = n) (φ : (Fin n → Y) → ℝ) :
    pmfExpect (adaptiveTranscriptPMF K n) φ =
      pmfExpect (adaptiveTranscriptPMF K m) (fun z => φ (z ∘ Fin.cast h.symm)) := by
  subst h; rfl

/-- **Exact One-Step Hybrid Identity (Eq. (9) of Paper 3)**:
Adjacent left-to-right hybrids `H_j` and `H_{j+1}` share the identical prefix law on rounds `< j`
and the identical real suffix law on rounds `> j`, differing only at round `j`:
`E_{H_j}[φ] - E_{H_{j+1}}[φ] = E_{y_{<j} ~ Q'_{<j}}[ E_{Q_j}[E_{j, y_{<j}}] - E_{Q'_j}[E_{j, y_{<j}}] ]`. -/
theorem hybrid_step_identity {Y : Type*} [Fintype Y]
    (Q' Q : ∀ r : ℕ, (Fin r → Y) → PMF Y) (k : ℕ) {j : ℕ} (hj : j < k)
    (φ : (Fin k → Y) → ℝ) :
    pmfExpect (adaptiveTranscriptPMF (hybridKernel Q' Q j) k) φ -
    pmfExpect (adaptiveTranscriptPMF (hybridKernel Q' Q (j + 1)) k) φ =
      pmfExpect (adaptiveTranscriptPMF Q' j) fun y_lt =>
        pmfExpect (Q j y_lt) (realSuffixScore Q k hj φ y_lt) -
        pmfExpect (Q' j y_lt) (realSuffixScore Q k hj φ y_lt) := by
  have hk_eq : j + 1 + (k - (j + 1)) = k := by omega
  have hexpand : ∀ (m : ℕ) (hm : m = j ∨ m = j + 1),
      pmfExpect (adaptiveTranscriptPMF (hybridKernel Q' Q m) k) φ =
        pmfExpect (adaptiveTranscriptPMF Q' j) fun y_lt =>
          pmfExpect (hybridKernel Q' Q m j y_lt) (realSuffixScore Q k hj φ y_lt) := by
    intro m hm
    rw [pmfExpect_adaptiveTranscriptPMF_cast _ hk_eq φ,
        adaptiveTranscriptPMF_eq_bind_suffixRun, pmfExpect_bind]
    have hsuf_eq : ∀ y_le : Fin (j + 1) → Y,
        suffixRun (hybridKernel Q' Q m) (j + 1) (k - (j + 1)) y_le =
          suffixRun Q (j + 1) (k - (j + 1)) y_le := fun y_le =>
      suffixRun_congr (fun r hr1 _ => by
        unfold hybridKernel
        have hnot : ¬ r < m := by omega
        simp [hnot]) y_le
    simp_rw [hsuf_eq]
    rw [pmfExpect_adaptiveTranscriptPMF_succ]
    have hpref_eq : adaptiveTranscriptPMF (hybridKernel Q' Q m) j = adaptiveTranscriptPMF Q' j :=
      adaptiveTranscriptPMF_congr fun r hr => by
        unfold hybridKernel
        have hlt : r < m := by omega
        simp [hlt]
    rw [hpref_eq]
    rfl
  rw [hexpand j (Or.inl rfl), hexpand (j + 1) (Or.inr rfl)]
  have hj_eq : hybridKernel Q' Q j j = Q j := by simp [hybridKernel]
  have hj1_eq : hybridKernel Q' Q (j + 1) j = Q' j := by simp [hybridKernel]
  rw [hj_eq, hj1_eq]
  unfold pmfExpect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y_lt _ => by ring

/-- Telescoping identity over all `k` rounds:
`E_{Q_{1:k}}[φ] - E_{Q'_{1:k}}[φ] = ∑_{j < k} E_{y_{<j} ~ Q'_{<j}}[ E_{Q_j}[E_{j, y_{<j}}] - E_{Q'_j}[E_{j, y_{<j}}] ]`. -/
theorem hybrid_telescope_identity {Y : Type*} [Fintype Y]
    (Q' Q : ∀ r : ℕ, (Fin r → Y) → PMF Y) (k : ℕ) (φ : (Fin k → Y) → ℝ) :
    pmfExpect (adaptiveTranscriptPMF Q k) φ - pmfExpect (adaptiveTranscriptPMF Q' k) φ =
      ∑ j : Fin k, pmfExpect (adaptiveTranscriptPMF Q' j.val) fun y_lt =>
        pmfExpect (Q j.val y_lt) (realSuffixScore Q k j.isLt φ y_lt) -
        pmfExpect (Q' j.val y_lt) (realSuffixScore Q k j.isLt φ y_lt) := by
  let H : ℕ → ℝ := fun j => pmfExpect (adaptiveTranscriptPMF (hybridKernel Q' Q j) k) φ
  have hH0 : H 0 = pmfExpect (adaptiveTranscriptPMF Q k) φ := by
    dsimp only [H]
    rw [adaptiveTranscriptPMF_congr (Q₁ := hybridKernel Q' Q 0) (Q₂ := Q) fun r _ => by
      simp [hybridKernel]]
  have hHk : H k = pmfExpect (adaptiveTranscriptPMF Q' k) φ := by
    dsimp only [H]
    congr 1
    exact adaptiveTranscriptPMF_congr fun r hr => by simp [hybridKernel, hr]
  have htele : ∀ m : ℕ,
      H 0 - H m = ∑ j ∈ Finset.range m, (H j - H (j + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  rw [← hH0, ← hHk, htele k, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact hybrid_step_identity Q' Q k j.isLt φ

/-- The Test-Local Bathtub kernel sequence `Q̃*_j(· | y_{<j})` tailored to the real-suffix score
`E_{j, y_{<j}}` for rounds `j < k` (and `P j` for `j ≥ k`). -/
noncomputable def hybridBathtubKernels {Y : Type*} [Fintype Y] [Nonempty Y]
    (P Q : ∀ r : ℕ, (Fin r → Y) → PMF Y) (k : ℕ)
    (fs : ℕ → ℝ → ℝ) (hfs : ∀ j, IsContinuousTradeoff (fs j))
    (φ : (Fin k → Y) → ℝ) : ∀ j : ℕ, (Fin j → Y) → PMF Y :=
  fun j y_lt =>
    if hj : j < k then
      bathtubPMF (P j y_lt) (fs j) (hfs j).1 (realSuffixScore Q k hj φ y_lt)
    else P j y_lt

/-- **Theorem 1 Quantitative Core (Exact `k`-Round Hybrid Dichotomy)**:
Fix `k` adaptive rounds on finite alphabet `Y`, adaptive kernels `P, Q`, continuous valid tradeoff
functions `f_0, …, f_{k-1}`, a test `φ : (Fin k → Y) → [0, 1]`, and real-suffix Boolean samplers
`B_j(y_{<j}, · ; ω)` over coin spaces `(Ω_j, μ_j)` realizing `E_{j, y_{<j}}`.
Given budget parameters `γ > 0`, `θ ∈ (0, 1)`, `η + δ₁ + δ₂ = θ * γ`, `R > 0` with
`∀ j < k, ω_{f_j}(exp(-R)) ≤ δ₁`, and `M ≥ max(1/(4 δ₂²), R/(2 η²))`, **either**:
1. The `k`-round adaptive composition satisfies the exact tensor-composition inequality
   `1 - E_{Q_{1:k}}[φ] ≥ (f₁ ⊗ ⋯ ⊗ fₖ)(E_{P_{1:k}}[φ]) - k * γ`, **or**
2. There exist a round `j : Fin k`, a prefix `y_{<j} : Fin j → Y`, `M` fixed suffix coins
   `ρ : Fin M → Ω_j`, and an integer threshold `τ ∈ {1, …, M + 1}` such that the flat
   `M`-parallel threshold circuit `C*(y) := 1[∑_{m=1}^M B_j(y_{<j}, y; ρ_m) ≥ τ]` (zero nesting!)
   violates `f_j`-privacy of `(P_j(· | y_{<j}), Q_j(· | y_{<j}))` by strictly more than `(1 - θ) * γ`. -/
theorem exact_k_round_hybrid_dichotomy {Y : Type*} [Fintype Y] [Nonempty Y]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P Q : ∀ r : ℕ, (Fin r → Y) → PMF Y) (k : ℕ)
    (fs : ℕ → ℝ → ℝ) (hfs : ∀ j, IsContinuousTradeoff (fs j))
    (φ : (Fin k → Y) → ℝ) (hφ : ∀ z, φ z ∈ Icc (0 : ℝ) 1)
    {Ω : Fin k → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (B : ∀ (j : Fin k), (Fin j.val → Y) → Y → Ω j → Bool)
    (hB_meas : ∀ j y_lt y, Measurable (B j y_lt y))
    (hB_score : ∀ (j : Fin k) (y_lt : Fin j.val → Y) (y : Y),
      scoreOfCircuit (B j y_lt) (μ j) y = realSuffixScore Q k j.isLt φ y_lt y)
    {γ θ η δ₁ δ₂ R : ℝ} {M : ℕ}
    (hγ : 0 < γ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hη : 0 < η) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hsplit : η + δ₁ + δ₂ = θ * γ)
    (hR : 0 < R) (hmod : ∀ j : Fin k, tradeoffModulus (fs j.val) (Real.exp (-R)) ≤ δ₁)
    (hM_var : 1 / (4 * δ₂ ^ 2) ≤ (M : ℝ)) (hM_hoeff : R / (2 * η ^ 2) ≤ (M : ℝ)) :
    (tensorTradeoff k (fun j : Fin k => fs j) (fun j : Fin k => hfs j)
        (pmfExpect (adaptiveTranscriptPMF P k) φ) - (k : ℝ) * γ ≤
      1 - pmfExpect (adaptiveTranscriptPMF Q k) φ) ∨
    (∃ (j : Fin k) (y_lt : Fin j.val → Y) (ρ : Fin M → Ω j) (τ : ℕ),
      1 ≤ τ ∧ τ ≤ M + 1 ∧
      1 - pmfBoolProb (Q j.val y_lt) (thresholdCircuit (B j y_lt) M ρ τ) <
        fs j.val (pmfBoolProb (P j.val y_lt) (thresholdCircuit (B j y_lt) M ρ τ)) -
          (1 - θ) * γ) := by
  let Qstar := hybridBathtubKernels P Q k fs hfs φ
  -- Step 1: By Lemma 1(1), every round `j < k` of `Qstar` is unconditionally `f_j`-private.
  have hQstar_priv : ∀ j < k, ∀ (y_lt : Fin j → Y), ∀ α ∈ Icc (0 : ℝ) 1,
      fs j α ≤ tradeoffFn (P j y_lt).toMeasure (Qstar j y_lt).toMeasure α := by
    intro j hj y_lt α hα
    simp only [Qstar, hybridBathtubKernels, hj, ↓reduceDIte]
    exact bathtub_fdp (P j y_lt) (hfs j).1 (realSuffixScore Q k hj φ y_lt) α hα
  -- Step 2: By Lemma 3 (`backward_canonical_pullback`), `H_k = Qstar_{1:k}` obeys exact tensor DP.
  have hHk_bound :
      tensorTradeoff k (fun j : Fin k => fs j) (fun j : Fin k => hfs j)
        (pmfExpect (adaptiveTranscriptPMF P k) φ) ≤
      1 - pmfExpect (adaptiveTranscriptPMF Qstar k) φ := by
    have : DiscreteMeasurableSpace (Fin k → Y) := discreteMeasurableSpace_fin_pi k
    have hα_mem : pmfExpect (adaptiveTranscriptPMF P k) φ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (hφ z).1, ?_⟩
      calc pmfExpect (adaptiveTranscriptPMF P k) φ
          ≤ ∑ z : Fin k → Y, (adaptiveTranscriptPMF P k z).toReal :=
            Finset.sum_le_sum fun z _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hφ z).2
        _ = 1 := pmf_sum_toReal _
    have hpb := backward_canonical_pullback P Qstar k fs hfs hQstar_priv
      (pmfExpect (adaptiveTranscriptPMF P k) φ) hα_mem
    have hmem : 1 - pmfExpect (adaptiveTranscriptPMF Qstar k) φ ∈
        { r : ℝ | ∃ χ : (Fin k → Y) → ℝ, Measurable χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
          ∫ z, χ z ∂(adaptiveTranscriptPMF P k).toMeasure ≤ pmfExpect (adaptiveTranscriptPMF P k) φ ∧
          r = 1 - ∫ z, χ z ∂(adaptiveTranscriptPMF Qstar k).toMeasure } :=
      ⟨φ, Measurable.of_discrete, hφ, by rw [integral_pmf_toMeasure], by rw [integral_pmf_toMeasure]⟩
    have hbdd : BddBelow { r : ℝ | ∃ χ : (Fin k → Y) → ℝ, Measurable χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
        ∫ z, χ z ∂(adaptiveTranscriptPMF P k).toMeasure ≤ pmfExpect (adaptiveTranscriptPMF P k) φ ∧
        r = 1 - ∫ z, χ z ∂(adaptiveTranscriptPMF Qstar k).toMeasure } := by
      refine ⟨0, ?_⟩
      rintro r ⟨χ, _, hχ01, -, rfl⟩
      rw [integral_pmf_toMeasure]
      have h1 : pmfExpect (adaptiveTranscriptPMF Qstar k) χ ≤ 1 := by
        calc pmfExpect (adaptiveTranscriptPMF Qstar k) χ
            ≤ ∑ z : Fin k → Y, (adaptiveTranscriptPMF Qstar k z).toReal :=
              Finset.sum_le_sum fun z _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hχ01 z).2
          _ = 1 := pmf_sum_toReal _
      linarith
    exact hpb.trans (csInf_le hbdd hmem)
  -- Step 3: Dichotomy on whether every single-round gap is ≤ γ or some `(j, y_{<j})` exceeds γ.
  by_cases hall : ∀ (j : Fin k) (y_lt : Fin j.val → Y),
      pmfExpect (Q j.val y_lt) (realSuffixScore Q k j.isLt φ y_lt) -
      pmfExpect (Qstar j.val y_lt) (realSuffixScore Q k j.isLt φ y_lt) ≤ γ
  · left
    have htele := hybrid_telescope_identity Qstar Q k φ
    have hsum_le :
        pmfExpect (adaptiveTranscriptPMF Q k) φ - pmfExpect (adaptiveTranscriptPMF Qstar k) φ ≤
          (k : ℝ) * γ := by
      rw [htele]
      have hround : ∀ j : Fin k,
          pmfExpect (adaptiveTranscriptPMF Qstar j.val) (fun y_lt =>
            pmfExpect (Q j.val y_lt) (realSuffixScore Q k j.isLt φ y_lt) -
            pmfExpect (Qstar j.val y_lt) (realSuffixScore Q k j.isLt φ y_lt)) ≤ γ := fun j => by
        unfold pmfExpect
        calc ∑ y_lt : Fin j.val → Y, (adaptiveTranscriptPMF Qstar j.val y_lt).toReal *
                (pmfExpect (Q j.val y_lt) (realSuffixScore Q k j.isLt φ y_lt) -
                 pmfExpect (Qstar j.val y_lt) (realSuffixScore Q k j.isLt φ y_lt))
            ≤ ∑ y_lt : Fin j.val → Y, (adaptiveTranscriptPMF Qstar j.val y_lt).toReal * γ :=
              Finset.sum_le_sum fun y_lt _ =>
                mul_le_mul_of_nonneg_left (hall j y_lt) ENNReal.toReal_nonneg
          _ = (∑ y_lt : Fin j.val → Y, (adaptiveTranscriptPMF Qstar j.val y_lt).toReal) * γ :=
              (Finset.sum_mul _ _ _).symm
          _ = γ := by rw [pmf_sum_toReal, one_mul]
      calc ∑ j : Fin k, pmfExpect (adaptiveTranscriptPMF Qstar j.val) (fun y_lt =>
              pmfExpect (Q j.val y_lt) (realSuffixScore Q k j.isLt φ y_lt) -
              pmfExpect (Qstar j.val y_lt) (realSuffixScore Q k j.isLt φ y_lt))
          ≤ ∑ _j : Fin k, γ := Finset.sum_le_sum fun j _ => hround j
        _ = (k : ℝ) * γ := by simp
    linarith
  · right
    push Not at hall
    obtain ⟨j, y_lt, hgap_j⟩ := hall
    have hscore_eq : scoreOfCircuit (B j y_lt) (μ j) = realSuffixScore Q k j.isLt φ y_lt :=
      funext (hB_score j y_lt)
    have hQstar_j : Qstar j.val y_lt =
        bathtubPMF (P j.val y_lt) (fs j.val) (hfs j.val).1 (scoreOfCircuit (B j y_lt) (μ j)) := by
      simp only [Qstar, hybridBathtubKernels, j.isLt, ↓reduceDIte, hscore_eq]
    rw [← hscore_eq, hQstar_j] at hgap_j
    obtain ⟨ρ, τ, hτ1, hτM, hviol⟩ :=
      horizontal_shift_threshold_extraction_tight (P j.val y_lt) (Q j.val y_lt) (hfs j.val)
        (B j y_lt) (μ j) (hB_meas j y_lt) hγ hθ0 hθ1 hη hδ₁ hδ₂ hsplit hR (hmod j)
        hM_var hM_hoeff hgap_j
    exact ⟨j, y_lt, ρ, τ, hτ1, hτM, hviol⟩

/-- **Contrapositive Bounded-Class Exact `k`-Round Tensor Composition Theorem**:
Given any complement-closed class `O` of binary distinguishers on transcripts `Fin k → Y`, suppose
that for every `D ∈ O` and every round `j < k` and prefix `y_{<j}`, the real-suffix score of `D`
is sampled by a randomized circuit `B_D` whose flat `M`-parallel threshold circuits
`C* = thresholdCircuit (B_D j y_{<j}) M ρ τ` lie in a round-level distinguisher class `C_round`
satisfying per-round `(f_j - ν)`-privacy with `ν ≤ (1 - θ) * γ` uniformly over all `j < k` and all
prefixes `y_{<j} : Fin j → Y` (including unreachable histories).
Then EVERY `D ∈ O` satisfies the full exact `k`-fold tensor-composition tradeoff curve bound:
`∀ α ∈ [0, 1], max 0 ((f₁ ⊗ ⋯ ⊗ fₖ)(α) - k * γ) ≤ T(D(P_{1:k}), D(Q_{1:k}))(α)`! -/
theorem bounded_class_k_round_tensor_composition {Y : Type*} [Fintype Y] [Nonempty Y]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (P Q : ∀ r : ℕ, (Fin r → Y) → PMF Y) (k : ℕ)
    (fs : ℕ → ℝ → ℝ) (hfs : ∀ j, IsContinuousTradeoff (fs j))
    (O : Set (BinaryObserver (Fin k → Y))) (hO_compl : ∀ D ∈ O, D.compl ∈ O)
    (C_round : Set (Y → Bool))
    {γ θ η δ₁ δ₂ R ν : ℝ} {M : ℕ}
    (hγ : 0 < γ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hη : 0 < η) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hsplit : η + δ₁ + δ₂ = θ * γ)
    (hR : 0 < R) (hmod : ∀ j : Fin k, tradeoffModulus (fs j.val) (Real.exp (-R)) ≤ δ₁)
    (hM_var : 1 / (4 * δ₂ ^ 2) ≤ (M : ℝ)) (hM_hoeff : R / (2 * η ^ 2) ≤ (M : ℝ))
    (hν_le : ν ≤ (1 - θ) * γ)
    -- Every `D ∈ O` admits a real-suffix sampler whose flat `M`-threshold circuits belong to `C_round`.
    (hflat_closure : ∀ D ∈ O, ∃ (Ω : Fin k → Type) (_ : ∀ j, MeasurableSpace (Ω j))
      (μ : ∀ j, Measure (Ω j)) (_ : ∀ j, IsProbabilityMeasure (μ j))
      (B : ∀ (j : Fin k), (Fin j.val → Y) → Y → Ω j → Bool),
      (∀ j y_lt y, Measurable (B j y_lt y)) ∧
      (∀ (j : Fin k) (y_lt : Fin j.val → Y) (y : Y),
        scoreOfCircuit (B j y_lt) (μ j) y = realSuffixScore Q k j.isLt D.acceptProb y_lt y) ∧
      (∀ (j : Fin k) (y_lt : Fin j.val → Y) (ρ : Fin M → Ω j) (τ : ℕ),
        1 ≤ τ → τ ≤ M + 1 → thresholdCircuit (B j y_lt) M ρ τ ∈ C_round))
    -- Uniform per-round computational `f_j`-privacy against `C_round` over ALL prefixes `y_{<j}`.
    (hround_priv : ∀ C ∈ C_round, ∀ (j : Fin k) (y_lt : Fin j.val → Y),
      fs j.val (pmfBoolProb (P j.val y_lt) C) - ν ≤ 1 - pmfBoolProb (Q j.val y_lt) C) :
    ∀ D ∈ O, ∀ α ∈ Icc (0 : ℝ) 1,
      max 0 (tensorTradeoff k (fun j : Fin k => fs j) (fun j : Fin k => hfs j) α - (k : ℝ) * γ) ≤
        tradeoffFn (D.pushMeasure (adaptiveTranscriptPMF P k).toMeasure)
                   (D.pushMeasure (adaptiveTranscriptPMF Q k).toMeasure) α := by
  have : DiscreteMeasurableSpace (Fin k → Y) := discreteMeasurableSpace_fin_pi k
  have hkγ_nn : 0 ≤ (k : ℝ) * γ := mul_nonneg (Nat.cast_nonneg k) hγ.le
  rw [binary_observer_tradeoff_iff (adaptiveTranscriptPMF P k).toMeasure
        (adaptiveTranscriptPMF Q k).toMeasure O hO_compl
        (isValidTradeoff_tensorTradeoff k (fun j => fs j) (fun j => hfs j)) hkγ_nn]
  intro D hD
  obtain ⟨Ω, instM, μ, instP, B, hB_meas, hB_score, hB_mem⟩ := hflat_closure D hD
  have hdich := exact_k_round_hybrid_dichotomy P Q k fs hfs D.acceptProb D.acceptProb_mem_Icc
    μ B hB_meas hB_score hγ hθ0 hθ1 hη hδ₁ hδ₂ hsplit hR hmod hM_var hM_hoeff
  rcases hdich with hgood | ⟨j, y_lt, ρ, τ, hτ1, hτM, hviol⟩
  · unfold BinaryObserver.prob
    rwa [integral_pmf_toMeasure, integral_pmf_toMeasure]
  · exfalso
    have hpriv := hround_priv (thresholdCircuit (B j y_lt) M ρ τ) (hB_mem j y_lt ρ τ hτ1 hτM) j y_lt
    linarith

/-! #### Asymptotic `poly(κ)`-Round Computational Tensor Composition (Theorem 1 `thm:main` & Corollaries) -/

/-- **Conditional Abstract-Class Reduction Helper**:
given arbitrary observer classes `(O_poly, C_poly)` linked by an abstract flat-threshold closure
hypothesis `hflat_closure`, uniform per-round privacy against `C_poly` implies `CompFDP` against
`O_poly` for the `k(κ)`-fold tensor product.

This lemma is *conditional* on `hflat_closure` and serves as the internal analytic engine for
Theorem 1 (`poly_round_comp_fdp_composition`), which **discharges** `hflat_closure` from explicit
circuit cost bounds (`CircuitCostModel`) and poly-size suffix mechanism samplers (`r ≥ 1`). -/
theorem abstract_class_poly_round_composition
    (Y : ℕ → Type) [∀ κ, Fintype (Y κ)] [∀ κ, Nonempty (Y κ)]
    [∀ κ, MeasurableSpace (Y κ)] [∀ κ, DiscreteMeasurableSpace (Y κ)]
    (k : ℕ → ℕ) (hk_poly : IsPolyBounded (fun κ => (k κ : ℝ)))
    (P Q : ∀ κ (r : ℕ), (Fin r → Y κ) → PMF (Y κ))
    (fs : ℕ → ℕ → ℝ → ℝ) (hfs : ∀ κ j, IsContinuousTradeoff (fs κ j))
    (hpoly_mod : HasPolyLogInvModulus k fs)
    (O_poly : Set (∀ κ, BinaryObserver (Fin (k κ) → Y κ)))
    (hO_compl : ∀ D ∈ O_poly, (fun κ => (D κ).compl) ∈ O_poly)
    (C_poly : Set (∀ κ, Y κ → Bool))
    (hflat_closure : ∀ D ∈ O_poly, ∃ (Ω : ∀ κ, Fin (k κ) → Type)
      (_ : ∀ κ j, MeasurableSpace (Ω κ j))
      (μ : ∀ κ j, Measure (Ω κ j)) (_ : ∀ κ j, IsProbabilityMeasure (μ κ j))
      (B : ∀ κ (j : Fin (k κ)), (Fin j.val → Y κ) → Y κ → Ω κ j → Bool),
      (∀ κ j y_lt y, Measurable (B κ j y_lt y)) ∧
      (∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Y κ) (y : Y κ),
        scoreOfCircuit (B κ j y_lt) (μ κ j) y = realSuffixScore (Q κ) (k κ) j.isLt (D κ).acceptProb y_lt y) ∧
      (∀ (M : ℕ → ℕ), IsPolyBounded (fun κ => (M κ : ℝ)) →
        ∀ (sel : ∀ κ, Option (Σ (j : Fin (k κ)), (Fin j.val → Y κ) × (Fin (M κ) → Ω κ j) × ℕ)),
          (fun κ y => match sel κ with
            | none => false
            | some ⟨j, y_lt, ρ, τ⟩ => thresholdCircuit (B κ j y_lt) (M κ) ρ τ y) ∈ C_poly))
    (hround_priv : ∀ C ∈ C_poly, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
      ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Y κ),
        fs κ j.val (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤
          1 - pmfBoolProb (Q κ j.val y_lt) (C κ)) :
    CompFDP O_poly
      (fun κ => (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
      (fun κ => tensorTradeoff (k κ) (fun j => fs κ j) (fun j => hfs κ j)) := by
  classical
  -- First prove the scalar violation bound `∀ D ∈ O_poly, ∀ d, eventually ≤ 1 / (κ + 1)^d`.
  have hscalar_negl : ∀ D ∈ O_poly, ∀ d : ℕ, ∃ K : ℕ, ∀ κ ≥ K,
      tensorTradeoff (k κ) (fun j => fs κ j) (fun j => hfs κ j)
        ((D κ).prob (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure) -
        (1 - (D κ).prob (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure) ≤
      1 / ((κ : ℝ) + 1) ^ d := by
    intro D hD d
    by_contra hcontra
    push Not at hcontra
    -- `hcontra : ∀ K, ∃ κ ≥ K, 1 / (κ + 1)^d < gap(κ)`.
    obtain ⟨Ck, dk, hCk_pos, hk_le⟩ := hk_poly
    -- Choose `γ(κ) = 1 / (2 * (k κ + 1) * (κ + 1)^d)` so `k(κ) * γ(κ) ≤ 1 / (2 * (κ + 1)^d) < 1 / (κ + 1)^d`.
    let γ : ℕ → ℝ := fun κ => 1 / (2 * ((k κ : ℝ) + 1) * ((κ : ℝ) + 1) ^ d)
    have hγ_pos : ∀ κ, 0 < γ κ := fun κ => by positivity
    -- Choose threshold `N₀ > 8 * (Ck + 1)` and degree `d_mod = dk + d + 1` so that for all
    -- `κ ≥ N₀`, `1 / (κ + 1)^d_mod ≤ 1 / (8 * (Ck + 1) * (κ + 1)^(dk + d)) ≤ γ(κ) / 4`.
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * (Ck + 1))
    let d_mod : ℕ := dk + d + 1
    obtain ⟨R, hR_pos, ⟨CR, dR, hCR_pos, hR_le⟩, hR_mod⟩ := hpoly_mod d_mod
    -- Set `M(κ) := Nat.ceil (max (4 / γ(κ)^2) (8 * R(κ) / γ(κ)^2))`.
    let M : ℕ → ℕ := fun κ => Nat.ceil (max (4 / (γ κ) ^ 2) (8 * R κ / (γ κ) ^ 2))
    have hM_poly : IsPolyBounded (fun κ => (M κ : ℝ)) := by
      let A : ℝ := 2 * (Ck + 1)
      have hA_pos : 0 < A := by positivity
      have hinvγ : ∀ κ, 1 / γ κ ≤ A * ((κ : ℝ) + 1) ^ (dk + d) := fun κ => by
        have h1 : (k κ : ℝ) + 1 ≤ (Ck + 1) * ((κ : ℝ) + 1) ^ dk := by
          have hpow1 : (1 : ℝ) ≤ ((κ : ℝ) + 1) ^ dk := one_le_pow₀ (by linarith)
          nlinarith [hk_le κ]
        have h2 : 1 / γ κ = 2 * ((k κ : ℝ) + 1) * ((κ : ℝ) + 1) ^ d := by
          dsimp only [γ]; field_simp
        rw [h2, pow_add]
        have hpow_nn : 0 ≤ ((κ : ℝ) + 1) ^ d := by positivity
        nlinarith [h1]
      refine ⟨(4 + 8 * CR) * A ^ 2 + 1, 2 * (dk + d) + dR, by positivity, fun κ => ?_⟩
      have hkp1 : (1 : ℝ) ≤ (κ : ℝ) + 1 := by linarith
      have hpow_ge1 : ∀ n : ℕ, (1 : ℝ) ≤ ((κ : ℝ) + 1) ^ n := fun n => one_le_pow₀ hkp1
      have hM_lt : (M κ : ℝ) ≤ max (4 / (γ κ) ^ 2) (8 * R κ / (γ κ) ^ 2) + 1 := by
        have hnn : 0 ≤ max (4 / (γ κ) ^ 2) (8 * R κ / (γ κ) ^ 2) :=
          le_max_of_le_left (by positivity)
        exact (Nat.ceil_lt_add_one hnn).le
      have hsq : 1 / (γ κ) ^ 2 ≤ A ^ 2 * ((κ : ℝ) + 1) ^ (2 * (dk + d)) := by
        have h := hinvγ κ
        have h1 : (1 / γ κ) ^ 2 ≤ (A * ((κ : ℝ) + 1) ^ (dk + d)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h 2
        rw [div_pow, one_pow, mul_pow, ← pow_mul, mul_comm (dk + d) 2] at h1
        exact h1
      have hterm1 : 4 / (γ κ) ^ 2 ≤ 4 * A ^ 2 * ((κ : ℝ) + 1) ^ (2 * (dk + d) + dR) := by
        have : 4 / (γ κ) ^ 2 = 4 * (1 / (γ κ) ^ 2) := by ring
        rw [this, pow_add]
        have h1 : 4 * (1 / (γ κ) ^ 2) ≤ 4 * (A ^ 2 * ((κ : ℝ) + 1) ^ (2 * (dk + d))) :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
        have hnn_lhs : 0 ≤ 4 * A ^ 2 * ((κ : ℝ) + 1) ^ (2 * (dk + d)) := by positivity
        calc 4 * (1 / (γ κ) ^ 2)
            ≤ 4 * A ^ 2 * ((κ : ℝ) + 1) ^ (2 * (dk + d)) := by linarith
          _ = 4 * A ^ 2 * ((κ : ℝ) + 1) ^ (2 * (dk + d)) * 1 := (mul_one _).symm
          _ ≤ 4 * A ^ 2 * ((κ : ℝ) + 1) ^ (2 * (dk + d)) * ((κ : ℝ) + 1) ^ dR :=
              mul_le_mul_of_nonneg_left (hpow_ge1 dR) hnn_lhs
          _ = 4 * A ^ 2 * (((κ : ℝ) + 1) ^ (2 * (dk + d)) * ((κ : ℝ) + 1) ^ dR) := by ring
      have hterm2 : 8 * R κ / (γ κ) ^ 2 ≤ 8 * CR * A ^ 2 * ((κ : ℝ) + 1) ^ (2 * (dk + d) + dR) := by
        have : 8 * R κ / (γ κ) ^ 2 = 8 * R κ * (1 / (γ κ) ^ 2) := by ring
        rw [this, pow_add]
        have hR_nn : 0 ≤ R κ := (hR_pos κ).le
        have h1 : 8 * R κ * (1 / (γ κ) ^ 2) ≤
            8 * (CR * ((κ : ℝ) + 1) ^ dR) * (A ^ 2 * ((κ : ℝ) + 1) ^ (2 * (dk + d))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hR_le κ) (by norm_num)) hsq (by positivity) (by positivity)
        linarith
      have hmax_le : max (4 / (γ κ) ^ 2) (8 * R κ / (γ κ) ^ 2) ≤
          (4 + 8 * CR) * A ^ 2 * ((κ : ℝ) + 1) ^ (2 * (dk + d) + dR) := by
        refine max_le ?_ ?_
        · have : 0 ≤ 8 * CR * A ^ 2 * ((κ : ℝ) + 1) ^ (2 * (dk + d) + dR) := by positivity
          linarith
        · have : 0 ≤ 4 * A ^ 2 * ((κ : ℝ) + 1) ^ (2 * (dk + d) + dR) := by positivity
          linarith
      have h1_le : (1 : ℝ) ≤ ((κ : ℝ) + 1) ^ (2 * (dk + d) + dR) := hpow_ge1 _
      linarith
    obtain ⟨Ω, instM, μ, instP, B, hB_meas, hB_score, hB_sel⟩ := hflat_closure D hD
    let Viol (κ : ℕ) : Prop :=
      ∃ (j : Fin (k κ)) (y_lt : Fin j.val → Y κ) (ρ : Fin (M κ) → Ω κ j) (τ : ℕ),
        1 - pmfBoolProb (Q κ j.val y_lt) (thresholdCircuit (B κ j y_lt) (M κ) ρ τ) <
          fs κ j.val (pmfBoolProb (P κ j.val y_lt) (thresholdCircuit (B κ j y_lt) (M κ) ρ τ)) -
            γ κ / 4
    let sel : ∀ κ, Option (Σ (j : Fin (k κ)), (Fin j.val → Y κ) × (Fin (M κ) → Ω κ j) × ℕ) :=
      fun κ =>
        if h : Viol κ then
          let j := Classical.choose h
          let h1 := Classical.choose_spec h
          let y_lt := Classical.choose h1
          let h2 := Classical.choose_spec h1
          let ρ := Classical.choose h2
          let h3 := Classical.choose_spec h2
          let τ := Classical.choose h3
          some ⟨j, y_lt, ρ, τ⟩
        else none
    let Cstar : ∀ κ, Y κ → Bool := fun κ y =>
      match sel κ with
      | none => false
      | some ⟨j, y_lt, ρ, τ⟩ => thresholdCircuit (B κ j y_lt) (M κ) ρ τ y
    have hCstar_mem : Cstar ∈ C_poly := by
      have hmem := hB_sel M hM_poly sel
      convert hmem using 1
      funext κ y
      dsimp only [Cstar]
      cases sel κ with
      | none => rfl
      | some s => rcases s with ⟨j, y_lt, ρ, τ⟩; rfl
    obtain ⟨νC, _, hνC_negl, hνC_bound⟩ := hround_priv Cstar hCstar_mem
    obtain ⟨K₁, hK₁⟩ := hνC_negl (d_mod + 1)
    obtain ⟨κ, hκ_ge, hκ_fail⟩ := hcontra (max N₀ (max K₁ 1))
    have hκ_N0 : N₀ ≤ κ := le_trans (le_max_left _ _) hκ_ge
    have hκ_K1 : K₁ ≤ κ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hκ_ge
    have hκ_1 : 1 ≤ κ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hκ_ge
    have hmod_le : 1 / ((κ : ℝ) + 1) ^ d_mod ≤ γ κ / 4 := by
      have hkp1_pos : (0 : ℝ) < (κ : ℝ) + 1 := by positivity
      have h1 : (k κ : ℝ) + 1 ≤ (Ck + 1) * ((κ : ℝ) + 1) ^ dk := by
        have hpow1 : (1 : ℝ) ≤ ((κ : ℝ) + 1) ^ dk := one_le_pow₀ (by linarith)
        nlinarith [hk_le κ]
      have h2 : 8 * (Ck + 1) ≤ (κ : ℝ) + 1 := by
        have hN : (N₀ : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr hκ_N0
        linarith
      have hdenom : 8 * ((k κ : ℝ) + 1) * ((κ : ℝ) + 1) ^ d ≤ ((κ : ℝ) + 1) ^ d_mod := by
        have hpow_d : 0 ≤ ((κ : ℝ) + 1) ^ d := by positivity
        have hprod_nn : 0 ≤ ((κ : ℝ) + 1) ^ dk * ((κ : ℝ) + 1) ^ d := by positivity
        calc 8 * ((k κ : ℝ) + 1) * ((κ : ℝ) + 1) ^ d
            ≤ 8 * ((Ck + 1) * ((κ : ℝ) + 1) ^ dk) * ((κ : ℝ) + 1) ^ d := by nlinarith
          _ = (8 * (Ck + 1)) * (((κ : ℝ) + 1) ^ dk * ((κ : ℝ) + 1) ^ d) := by ring
          _ ≤ ((κ : ℝ) + 1) * (((κ : ℝ) + 1) ^ dk * ((κ : ℝ) + 1) ^ d) :=
              mul_le_mul_of_nonneg_right h2 hprod_nn
          _ = ((κ : ℝ) + 1) ^ d_mod := by dsimp only [d_mod]; rw [pow_succ, pow_add]; ring
      have hγ4 : γ κ / 4 = 1 / (8 * ((k κ : ℝ) + 1) * ((κ : ℝ) + 1) ^ d) := by
        dsimp only [γ]; field_simp; ring
      rw [hγ4]
      exact one_div_le_one_div_of_le (by positivity) hdenom
    have hM_var : 1 / (4 * (γ κ / 4) ^ 2) ≤ (M κ : ℝ) := by
      have h1 : 1 / (4 * (γ κ / 4) ^ 2) = 4 / (γ κ) ^ 2 := by
        have hne := (hγ_pos κ).ne'; field_simp [hne]
      rw [h1]
      exact (le_max_left _ _).trans (Nat.le_ceil _)
    have hM_hoeff : R κ / (2 * (γ κ / 4) ^ 2) ≤ (M κ : ℝ) := by
      have h1 : R κ / (2 * (γ κ / 4) ^ 2) = 8 * R κ / (γ κ) ^ 2 := by
        have hne := (hγ_pos κ).ne'; field_simp [hne]; ring
      rw [h1]
      exact (le_max_right _ _).trans (Nat.le_ceil _)
    have hdich := exact_k_round_hybrid_dichotomy (P κ) (Q κ) (k κ) (fs κ) (hfs κ)
      (D κ).acceptProb (D κ).acceptProb_mem_Icc (μ κ) (B κ) (hB_meas κ) (hB_score κ)
      (γ := γ κ) (θ := 3 / 4) (η := γ κ / 4) (δ₁ := γ κ / 4) (δ₂ := γ κ / 4)
      (R := R κ) (M := M κ)
      (hγ_pos κ) (by norm_num) (by norm_num)
      (by linarith [hγ_pos κ]) (by linarith [hγ_pos κ]) (by linarith [hγ_pos κ]) (by ring)
      (hR_pos κ) (fun j => (hR_mod κ j).trans hmod_le) hM_var hM_hoeff
    have hviol_κ : Viol κ := by
      rcases hdich with hgood | ⟨j, y_lt, ρ, τ, _, _, hviol⟩
      · exfalso
        have : DiscreteMeasurableSpace (Fin (k κ) → Y κ) := discreteMeasurableSpace_fin_pi (k κ)
        have hprobP : (D κ).prob (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure =
            pmfExpect (adaptiveTranscriptPMF (P κ) (k κ)) (D κ).acceptProb := by
          unfold BinaryObserver.prob; exact integral_pmf_toMeasure _ _
        have hprobQ : (D κ).prob (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure =
            pmfExpect (adaptiveTranscriptPMF (Q κ) (k κ)) (D κ).acceptProb := by
          unfold BinaryObserver.prob; exact integral_pmf_toMeasure _ _
        rw [hprobP, hprobQ] at hκ_fail
        have hkγ_le : (k κ : ℝ) * γ κ ≤ 1 / ((κ : ℝ) + 1) ^ d := by
          have hk_lt : (k κ : ℝ) ≤ (k κ : ℝ) + 1 := by linarith
          have h1 : (k κ : ℝ) * γ κ = ((k κ : ℝ) / (2 * ((k κ : ℝ) + 1))) * (1 / ((κ : ℝ) + 1) ^ d) := by
            dsimp only [γ]; field_simp
          rw [h1]
          have hfrac : (k κ : ℝ) / (2 * ((k κ : ℝ) + 1)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          exact mul_le_of_le_one_left (by positivity) hfrac
        linarith
      · exact ⟨j, y_lt, ρ, τ, by linarith⟩
    have hspec : 1 - pmfBoolProb (Q κ (Classical.choose hviol_κ).val (Classical.choose (Classical.choose_spec hviol_κ)))
          (Cstar κ) <
        fs κ (Classical.choose hviol_κ).val
          (pmfBoolProb (P κ (Classical.choose hviol_κ).val (Classical.choose (Classical.choose_spec hviol_κ)))
            (Cstar κ)) - γ κ / 4 := by
      have hC_eq : Cstar κ = thresholdCircuit
          (B κ (Classical.choose hviol_κ) (Classical.choose (Classical.choose_spec hviol_κ)))
          (M κ)
          (Classical.choose (Classical.choose_spec (Classical.choose_spec hviol_κ)))
          (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hviol_κ)))) := by
        funext y
        simp only [Cstar, sel, hviol_κ, ↓reduceDIte]
      rw [hC_eq]
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hviol_κ)))
    have hpriv_κ := hνC_bound κ (Classical.choose hviol_κ) (Classical.choose (Classical.choose_spec hviol_κ))
    have hνC_lt : νC κ < γ κ / 4 := by
      have h1 := hK₁ κ hκ_K1
      have h2 : 1 / ((κ : ℝ) + 1) ^ (d_mod + 1) < 1 / ((κ : ℝ) + 1) ^ d_mod := by
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        rw [pow_succ ((κ : ℝ) + 1) d_mod]
        have hkp1_gt1 : (1 : ℝ) < (κ : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (κ : ℝ) := Nat.one_le_cast.mpr hκ_1
          linarith
        nlinarith [pow_pos (by positivity : (0 : ℝ) < (κ : ℝ) + 1) d_mod]
      linarith
    linarith
  intro D hD
  let gap : (∀ κ, BinaryObserver (Fin (k κ) → Y κ)) → ℕ → ℝ := fun E κ =>
    max 0 (tensorTradeoff (k κ) (fun j => fs κ j) (fun j => hfs κ j)
        ((E κ).prob (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure) -
      (1 - (E κ).prob (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure))
  let ν : ℕ → ℝ := fun κ => max (gap D κ) (gap (fun κ => (D κ).compl) κ)
  refine ⟨ν, fun κ => le_max_of_le_left (le_max_left 0 _), ?_, ?_⟩
  · intro d
    obtain ⟨K₁, hK₁⟩ := hscalar_negl D hD d
    obtain ⟨K₂, hK₂⟩ := hscalar_negl (fun κ => (D κ).compl) (hO_compl D hD) d
    refine ⟨max K₁ K₂, fun κ hκ => ?_⟩
    have hpos : 0 ≤ 1 / ((κ : ℝ) + 1) ^ d := by positivity
    exact max_le (max_le hpos (hK₁ κ (le_trans (le_max_left _ _) hκ)))
                 (max_le hpos (hK₂ κ (le_trans (le_max_right _ _) hκ)))
  · intro κ α hα
    have : DiscreteMeasurableSpace (Fin (k κ) → Y κ) := discreteMeasurableSpace_fin_pi (k κ)
    let Oκ : Set (BinaryObserver (Fin (k κ) → Y κ)) := {D κ, (D κ).compl}
    have hOκ_compl : ∀ E ∈ Oκ, E.compl ∈ Oκ := by
      rintro E (rfl | rfl)
      · exact Or.inr rfl
      · left
        cases D κ with | mk ap hm h01 =>
        simp only [BinaryObserver.compl]
        congr 1; funext z; ring
    have hν_nn : 0 ≤ ν κ := le_max_of_le_left (le_max_left 0 _)
    have hiff := (binary_observer_tradeoff_iff (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure
      (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure Oκ hOκ_compl
      (isValidTradeoff_tensorTradeoff (k κ) (fun j => fs κ j) (fun j => hfs κ j)) hν_nn).mpr
    refine hiff ?_ (D κ) (Or.inl rfl) α hα
    rintro E (rfl | rfl)
    · have hle : gap D κ ≤ ν κ := le_max_left _ _
      have hge : tensorTradeoff (k κ) (fun j => fs κ j) (fun j => hfs κ j)
          ((D κ).prob (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure) -
          (1 - (D κ).prob (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure) ≤ gap D κ :=
        le_max_right 0 _
      linarith
    · have hle : gap (fun κ => (D κ).compl) κ ≤ ν κ := le_max_right _ _
      have hge : tensorTradeoff (k κ) (fun j => fs κ j) (fun j => hfs κ j)
          (((D κ).compl).prob (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure) -
          (1 - ((D κ).compl).prob (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure) ≤
        gap (fun κ => (D κ).compl) κ :=
        le_max_right 0 _
      linarith

/-! #### Circuit Cost Models, Derived Flat Threshold Closure & Explicit Suffix Samplers -/

/-- A non-uniform circuit cost model on alphabets `Y κ`: assigns every Boolean distinguisher
`Y κ → Bool` a nonnegative circuit size `size κ f` such that the constant `false` circuit has
size `≤ c` and an `M`-parallel threshold circuit over subcircuits `b₁, …, b_M` has flat size
`≤ c * ((∑ m, size κ (b m)) + M^d_thr + 1)` (with `d_thr = 1` for linear threshold circuits or
`d_thr = 2` for DP threshold circuits; instantiated concretely on straight-line Boolean DAGs in
`boolCircuitCostModel` below). -/
structure CircuitCostModel (Y : ℕ → Type) where
  size : ∀ κ, (Y κ → Bool) → ℝ
  c : ℝ
  hc : 0 < c
  d_thr : ℕ
  size_nonneg : ∀ κ f, 0 ≤ size κ f
  size_false_le : ∀ κ, size κ (fun _ => false) ≤ c
  size_threshold_le : ∀ κ (M : ℕ) (b : Fin M → Y κ → Bool) (τ : ℕ),
    size κ (fun y => decide (τ ≤ (Finset.univ.filter fun m => b m y = true).card)) ≤
      c * ((∑ m : Fin M, size κ (b m)) + (M : ℝ) ^ d_thr + 1)

/-- The non-uniform polynomial-size round-level circuit class induced by `cost`:
`C_poly(cost) = { C = {C_κ} | size_κ(C_κ) = poly(κ) }`. -/
def PolySizeCircuits {Y : ℕ → Type} (cost : CircuitCostModel Y) : Set (∀ κ, Y κ → Bool) :=
  { C : ∀ κ, Y κ → Bool | IsPolyBounded (fun κ => cost.size κ (C κ)) }

/-- **Derived Flat `M(κ)`-Parallel Threshold Closure** (zero circuit nesting!):
given a `CircuitCostModel` and any family of single-run suffix circuits `B κ j y_lt (·) ω` whose
size is bounded by a polynomial `S(κ)` uniformly over all `(j, y_{<j}, ω)`, ANY per-`κ` selection
of a flat `M(κ)`-parallel threshold circuit (`M(κ) = poly(κ)`) automatically belongs to
`PolySizeCircuits cost` with size `O(M(κ) · S(κ) + M(κ)^d_thr + 1) = poly(κ)`. -/
theorem polySize_threshold_closure {Y : ℕ → Type} {k : ℕ → ℕ} {Ω : ∀ κ, Fin (k κ) → Type}
    (cost : CircuitCostModel Y)
    (B : ∀ κ (j : Fin (k κ)), (Fin j.val → Y κ) → Y κ → Ω κ j → Bool)
    {S : ℕ → ℝ} (hS0 : ∀ κ, 0 ≤ S κ) (hS : IsPolyBounded S)
    (hBS : ∀ κ j y_lt ω, cost.size κ (fun y => B κ j y_lt y ω) ≤ S κ)
    (M : ℕ → ℕ) (hM : IsPolyBounded (fun κ => (M κ : ℝ)))
    (sel : ∀ κ, Option (Σ (j : Fin (k κ)), (Fin j.val → Y κ) × (Fin (M κ) → Ω κ j) × ℕ)) :
    (fun κ y => match sel κ with
      | none => false
      | some ⟨j, y_lt, ρ, τ⟩ => thresholdCircuit (B κ j y_lt) (M κ) ρ τ y) ∈
      PolySizeCircuits cost := by
  obtain ⟨C₁, d₁, h₁, hM_le⟩ := hM
  obtain ⟨C₂, d₂, h₂, hS_le⟩ := hS
  let Ddeg : ℕ := max (d₁ + d₂) (d₁ * cost.d_thr)
  have hc_pos : 0 < cost.c := cost.hc
  refine ⟨cost.c * (C₁ * C₂ + C₁ ^ cost.d_thr + 1), Ddeg, by positivity, fun κ => ?_⟩
  have hx : (1 : ℝ) ≤ (κ : ℝ) + 1 := by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
  have hMκ : (0 : ℝ) ≤ M κ := Nat.cast_nonneg _
  have hterm1 : (M κ : ℝ) * S κ ≤ C₁ * C₂ * ((κ : ℝ) + 1) ^ Ddeg := by
    have h1 := mul_le_mul (hM_le κ) (hS_le κ) (hS0 κ) (by positivity)
    have hpow : ((κ : ℝ) + 1) ^ d₁ * ((κ : ℝ) + 1) ^ d₂ ≤ ((κ : ℝ) + 1) ^ Ddeg := by
      rw [← pow_add]; exact pow_le_pow_right₀ hx (le_max_left _ _)
    calc (M κ : ℝ) * S κ
        ≤ (C₁ * ((κ : ℝ) + 1) ^ d₁) * (C₂ * ((κ : ℝ) + 1) ^ d₂) := h1
      _ = C₁ * C₂ * (((κ : ℝ) + 1) ^ d₁ * ((κ : ℝ) + 1) ^ d₂) := by ring
      _ ≤ C₁ * C₂ * ((κ : ℝ) + 1) ^ Ddeg := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hterm2 : (M κ : ℝ) ^ cost.d_thr ≤ C₁ ^ cost.d_thr * ((κ : ℝ) + 1) ^ Ddeg := by
    have h1 : (M κ : ℝ) ^ cost.d_thr ≤ (C₁ * ((κ : ℝ) + 1) ^ d₁) ^ cost.d_thr :=
      pow_le_pow_left₀ hMκ (hM_le κ) cost.d_thr
    rw [mul_pow, ← pow_mul] at h1
    have hpow : ((κ : ℝ) + 1) ^ (d₁ * cost.d_thr) ≤ ((κ : ℝ) + 1) ^ Ddeg :=
      pow_le_pow_right₀ hx (le_max_right _ _)
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hterm3 : (1 : ℝ) ≤ ((κ : ℝ) + 1) ^ Ddeg := one_le_pow₀ hx
  have key : (M κ : ℝ) * S κ + (M κ : ℝ) ^ cost.d_thr + 1 ≤
      (C₁ * C₂ + C₁ ^ cost.d_thr + 1) * ((κ : ℝ) + 1) ^ Ddeg := by linarith
  have keyc := mul_le_mul_of_nonneg_left key cost.hc.le
  dsimp only
  rcases sel κ with _ | ⟨j, y_lt, ρ, τ⟩
  · refine (cost.size_false_le κ).trans (le_trans ?_ ((mul_assoc cost.c _ _).symm ▸ keyc))
    exact le_mul_of_one_le_right cost.hc.le (by linarith [mul_nonneg hMκ (hS0 κ), pow_nonneg hMκ cost.d_thr])
  · have h := cost.size_threshold_le κ (M κ) (fun m y => B κ j y_lt y (ρ m)) τ
    have hsum : ∑ m : Fin (M κ), cost.size κ (fun y => B κ j y_lt y (ρ m)) ≤ (M κ : ℝ) * S κ :=
      (Finset.sum_le_sum fun m _ => hBS κ j y_lt (ρ m)).trans (by simp)
    refine le_trans h (le_trans (mul_le_mul_of_nonneg_left (by linarith) cost.hc.le)
      ((mul_assoc cost.c _ _).symm ▸ keyc))

/-- **Explicit Independent-Coin Samplers for Suffix Mechanisms `Q_{2}, …, Q_{k}`** (Hypothesis (2)
of Theorem 1): provides a measurable sampler `sample κ r` on coin space `(Ω κ r, μ κ r)` realizing
round `r + 1` (`Q κ (r + 1)`). Crucially, **round `0` (`M₁`) is completely absent from this
structure**, encoding the exact asymmetry of Paper 3 that `M₁` may be computationally unbounded. -/
structure SuffixMechanismSamplers (Y : ℕ → Type) [∀ κ, Fintype (Y κ)]
    [∀ κ, MeasurableSpace (Y κ)] [∀ κ, DiscreteMeasurableSpace (Y κ)]
    (Q : ∀ κ (r : ℕ), (Fin r → Y κ) → PMF (Y κ)) where
  Ω : ℕ → ℕ → Type
  instM : ∀ κ r, MeasurableSpace (Ω κ r)
  μ : ∀ κ r, Measure (Ω κ r)
  instP : ∀ κ r, IsProbabilityMeasure (μ κ r)
  sample : ∀ κ (r : ℕ), (Fin (r + 1) → Y κ) → Ω κ r → Y κ
  measurable_sample : ∀ κ r z, Measurable (sample κ r z)
  law_sample : ∀ κ r z, (μ κ r).map (sample κ r z) = (Q κ (r + 1) z).toMeasure

attribute [instance] SuffixMechanismSamplers.instM SuffixMechanismSamplers.instP

private lemma eqRec_measurable {A : ℕ → Type} [∀ n, MeasurableSpace (A n)] {a b : ℕ} (h : a = b) :
    Measurable (fun x : A a => h ▸ x) := by
  subst h; exact measurable_id

private lemma eqRec_map {A : ℕ → Type} [∀ n, MeasurableSpace (A n)]
    (ν : ∀ n, Measure (A n)) {a b : ℕ} (h : a = b) :
    (ν a).map (fun x : A a => h ▸ x) = ν b := by
  subst h; simp

/-- Recursive real-suffix execution using fresh independent suffix coins `ω : ∀ i : Fin d, Ω κ (r + i)`:
starting from an `(r + 1)`-round prefix `y_le`, runs suffix rounds `r + 1, …, r + d`. -/
def SuffixMechanismSamplers.runSuffix {Y : ℕ → Type} [∀ κ, Fintype (Y κ)]
    [∀ κ, MeasurableSpace (Y κ)] [∀ κ, DiscreteMeasurableSpace (Y κ)]
    {Q : ∀ κ (r : ℕ), (Fin r → Y κ) → PMF (Y κ)}
    (sam : SuffixMechanismSamplers Y Q) (κ r : ℕ) :
    ∀ (d : ℕ), (Fin (r + 1) → Y κ) → (∀ i : Fin d, sam.Ω κ (r + i.val)) → Fin (r + 1 + d) → Y κ
  | 0, y_le, _ => y_le
  | d + 1, y_le, ω =>
      let z := sam.runSuffix κ r d y_le (fun i => ω i.castSucc)
      let z' : Fin (r + d + 1) → Y κ := z ∘ Fin.cast (Nat.add_right_comm r d 1)
      let y := sam.sample κ (r + d) z' (ω (Fin.last d))
      Fin.snoc (α := fun _ => Y κ) z y

lemma SuffixMechanismSamplers.measurable_runSuffix {Y : ℕ → Type} [∀ κ, Fintype (Y κ)]
    [∀ κ, MeasurableSpace (Y κ)] [∀ κ, DiscreteMeasurableSpace (Y κ)]
    {Q : ∀ κ (r : ℕ), (Fin r → Y κ) → PMF (Y κ)}
    (sam : SuffixMechanismSamplers Y Q) (κ r : ℕ) :
    ∀ (d : ℕ) (y_le : Fin (r + 1) → Y κ), Measurable (sam.runSuffix κ r d y_le)
  | 0, _ => measurable_const
  | d + 1, y_le => by
      have : DiscreteMeasurableSpace (Fin (r + 1 + d) → Y κ) := discreteMeasurableSpace_fin_pi _
      have : DiscreteMeasurableSpace (Fin (r + 1 + (d + 1)) → Y κ) := discreteMeasurableSpace_fin_pi _
      have hz_m : Measurable (fun ω : ∀ i : Fin (d + 1), sam.Ω κ (r + i.val) =>
          sam.runSuffix κ r d y_le (fun i => ω i.castSucc)) :=
        (sam.measurable_runSuffix κ r d y_le).comp
          (measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc)
      let pairFn : (∀ i : Fin (d + 1), sam.Ω κ (r + i.val)) → (Fin (r + 1 + d) → Y κ) × Y κ :=
        fun ω =>
          (sam.runSuffix κ r d y_le (fun i => ω i.castSucc),
           sam.sample κ (r + d)
             ((sam.runSuffix κ r d y_le (fun i => ω i.castSucc)) ∘ Fin.cast (Nat.add_right_comm r d 1))
             (ω (Fin.last d)))
      have hpair_m : Measurable pairFn := by
        intro s _
        rw [show s = ⋃ p ∈ s, ({p} : Set ((Fin (r + 1 + d) → Y κ) × Y κ)) by ext p; simp,
            Set.preimage_iUnion₂]
        refine MeasurableSet.biUnion (Set.to_countable s) fun ⟨z₀, y₀⟩ _ => ?_
        have hpre : pairFn ⁻¹' {(z₀, y₀)} =
            ((fun ω : ∀ i : Fin (d + 1), sam.Ω κ (r + i.val) =>
              sam.runSuffix κ r d y_le (fun i => ω i.castSucc)) ⁻¹' {z₀}) ∩
            ((fun ω : ∀ i : Fin (d + 1), sam.Ω κ (r + i.val) =>
              sam.sample κ (r + d) (z₀ ∘ Fin.cast (Nat.add_right_comm r d 1)) (ω (Fin.last d))) ⁻¹' {y₀}) := by
          ext ω; simp only [pairFn, mem_preimage, mem_singleton_iff, mem_inter_iff, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, hy⟩; exact ⟨rfl, hy⟩
          · rintro ⟨rfl, hy⟩; exact ⟨rfl, hy⟩
        rw [hpre]
        exact (hz_m (measurableSet_singleton z₀)).inter
          (((sam.measurable_sample κ (r + d) (z₀ ∘ Fin.cast (Nat.add_right_comm r d 1))).comp
            (measurable_pi_apply (Fin.last d))) (measurableSet_singleton y₀))
      exact (Measurable.of_discrete (f := fun p : (Fin (r + 1 + d) → Y κ) × Y κ =>
        Fin.snoc (α := fun _ => Y κ) p.1 p.2)).comp hpair_m

private lemma pmf_cast_eq_toMeasure {Y : Type*} [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    {Q : ∀ r : ℕ, (Fin r → Y) → PMF Y} {m n : ℕ} (h : m = n) (z : Fin n → Y) :
    (Q m (z ∘ Fin.cast h)).toMeasure = (Q n z).toMeasure := by
  subst h; rfl

/-- **Exact Pushforward Law of `runSuffix`**: running the independent suffix samplers
`sample κ (r + i)` on product coins `Measure.pi (fun i => μ κ (r + i))` produces the exact
adaptive suffix distribution `(suffixRun (Q κ) (r + 1) d y_le).toMeasure`. -/
theorem SuffixMechanismSamplers.law_runSuffix {Y : ℕ → Type} [∀ κ, Fintype (Y κ)]
    [∀ κ, MeasurableSpace (Y κ)] [∀ κ, DiscreteMeasurableSpace (Y κ)]
    {Q : ∀ κ (r : ℕ), (Fin r → Y κ) → PMF (Y κ)}
    (sam : SuffixMechanismSamplers Y Q) (κ r : ℕ) :
    ∀ (d : ℕ) (y_le : Fin (r + 1) → Y κ),
      (Measure.pi fun i : Fin d => sam.μ κ (r + i.val)).map (sam.runSuffix κ r d y_le) =
        (suffixRun (Q κ) (r + 1) d y_le).toMeasure
  | 0, y_le => by
      have : DiscreteMeasurableSpace (Fin (r + 1 + 0) → Y κ) := discreteMeasurableSpace_fin_pi _
      ext s hs
      rw [Measure.map_apply (sam.measurable_runSuffix κ r 0 y_le) hs,
          suffixRun, PMF.toMeasure_pure_apply _ _ hs]
      by_cases hy : y_le ∈ s <;> simp [SuffixMechanismSamplers.runSuffix, hy]
  | d + 1, y_le => by
      have : DiscreteMeasurableSpace (Fin (r + 1 + d) → Y κ) := discreteMeasurableSpace_fin_pi _
      have : DiscreteMeasurableSpace (Fin (r + 1 + (d + 1)) → Y κ) := discreteMeasurableSpace_fin_pi _
      have ih := sam.law_runSuffix κ r d y_le
      let μPi := Measure.pi fun i : Fin (d + 1) => sam.μ κ (r + i.val)
      let e := MeasurableEquiv.piFinSuccAbove (fun i : Fin (d + 1) => sam.Ω κ (r + i.val)) (Fin.last d)
      have hmp := measurePreserving_piFinSuccAbove (fun i : Fin (d + 1) => sam.μ κ (r + i.val)) (Fin.last d)
      have hsucc_eq : ∀ j : Fin d, r + ((Fin.last d).succAbove j).val = r + j.val := fun j => by
        simp [Fin.succAbove_last]
      let toPref : (∀ j : Fin d, sam.Ω κ (r + ((Fin.last d).succAbove j).val)) →
          (∀ j : Fin d, sam.Ω κ (r + j.val)) :=
        fun f j => (hsucc_eq j) ▸ (f j)
      have htoPref_m : Measurable toPref :=
        measurable_pi_iff.mpr fun j =>
          (eqRec_measurable (A := sam.Ω κ) (hsucc_eq j)).comp (measurable_pi_apply j)
      have htoPref_map : (Measure.pi fun j : Fin d => sam.μ κ (r + ((Fin.last d).succAbove j).val)).map toPref =
          Measure.pi fun j : Fin d => sam.μ κ (r + j.val) := by
        have hsigma : ∀ j : Fin d, SigmaFinite
            ((sam.μ κ (r + ((Fin.last d).succAbove j).val)).map (fun x => (hsucc_eq j) ▸ x)) := fun j => by
          rw [eqRec_map (sam.μ κ) (hsucc_eq j)]; infer_instance
        have h1 := Measure.pi_map_pi (μ := fun j : Fin d => sam.μ κ (r + ((Fin.last d).succAbove j).val))
          (f := fun j x => (hsucc_eq j) ▸ x)
          (fun j => (eqRec_measurable (A := sam.Ω κ) (hsucc_eq j)).aemeasurable)
        refine h1.trans ?_
        congr 1; funext j
        exact eqRec_map (sam.μ κ) (hsucc_eq j)
      refine Measure.ext_of_singleton fun w => ?_
      have hs : MeasurableSet ({w} : Set (Fin (r + 1 + (d + 1)) → Y κ)) := measurableSet_singleton w
      rw [Measure.map_apply (sam.measurable_runSuffix κ r (d + 1) y_le) hs,
          PMF.toMeasure_apply_singleton _ _ hs]
      let g : sam.Ω κ (r + (Fin.last d).val) × (∀ j : Fin d, sam.Ω κ (r + ((Fin.last d).succAbove j).val)) →
          Fin (r + 1 + (d + 1)) → Y κ :=
        fun p =>
          let z := sam.runSuffix κ r d y_le (toPref p.2)
          let y := sam.sample κ (r + d) (z ∘ Fin.cast (Nat.add_right_comm r d 1)) p.1
          Fin.snoc (α := fun _ => Y κ) z y
      have hcomp : sam.runSuffix κ r (d + 1) y_le = g ∘ e := by
        funext ω
        dsimp only [SuffixMechanismSamplers.runSuffix, g, Function.comp_def, toPref]
        have hpref : (fun j : Fin d => (hsucc_eq j) ▸ ((e ω).2 j)) =
            fun j => ω j.castSucc := by
          funext j
          have he2 : (e ω).2 j = ω ((Fin.last d).succAbove j) := rfl
          rw [he2]
          have hsj : (Fin.last d).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
          have hval : ∀ (a : Fin (d + 1)) (ha : a = j.castSucc) (h : r + a.val = r + j.val),
              h ▸ (ω a) = ω j.castSucc := by
            intro a ha h; subst ha; rfl
          exact hval _ hsj (hsucc_eq j)
        have hlast : (e ω).1 = ω (Fin.last d) := rfl
        rw [hpref, hlast]
      have hg_m : Measurable g := by
        have h1 := sam.measurable_runSuffix κ r (d + 1) y_le
        have hg_eq : g = sam.runSuffix κ r (d + 1) y_le ∘ e.symm := by
          funext p; rw [hcomp]; simp
        rw [hg_eq]
        exact h1.comp e.symm.measurable
      have hmeas_pre : μPi (sam.runSuffix κ r (d + 1) y_le ⁻¹' {w}) =
          ((sam.μ κ (r + (Fin.last d).val)).prod
            (Measure.pi fun j : Fin d => sam.μ κ (r + ((Fin.last d).succAbove j).val))) (g ⁻¹' {w}) := by
        rw [hcomp, Set.preimage_comp, ← Measure.map_apply e.measurable (hg_m hs), hmp.map_eq]
      rw [hmeas_pre, Measure.prod_apply_symm (hg_m hs)]
      have hinner : ∀ ω_pref : ∀ j : Fin d, sam.Ω κ (r + ((Fin.last d).succAbove j).val),
          sam.μ κ (r + (Fin.last d).val) ((fun x => (x, ω_pref)) ⁻¹' (g ⁻¹' {w})) =
            ((Q κ (r + 1 + d) (sam.runSuffix κ r d y_le (toPref ω_pref))).map
              (fun y => Fin.snoc (α := fun _ => Y κ) (sam.runSuffix κ r d y_le (toPref ω_pref)) y)) w := by
        intro ω_pref
        set z := sam.runSuffix κ r d y_le (toPref ω_pref)
        have hpre : (fun x => (x, ω_pref)) ⁻¹' (g ⁻¹' {w}) =
            ((fun y => Fin.snoc (α := fun _ => Y κ) z y) ∘
              (sam.sample κ (r + d) (z ∘ Fin.cast (Nat.add_right_comm r d 1)))) ⁻¹' {w} := rfl
        rw [hpre, Set.preimage_comp,
            ← Measure.map_apply (sam.measurable_sample κ (r + d) (z ∘ Fin.cast (Nat.add_right_comm r d 1)))
              (Measurable.of_discrete hs)]
        change (Measure.map (sam.sample κ (r + d) (z ∘ Fin.cast (Nat.add_right_comm r d 1)))
            (sam.μ κ (r + d))) ((fun y => Fin.snoc (α := fun _ => Y κ) z y) ⁻¹' {w}) = _
        rw [sam.law_sample κ (r + d) (z ∘ Fin.cast (Nat.add_right_comm r d 1)),
            pmf_cast_eq_toMeasure (Q := Q κ) (Nat.add_right_comm r d 1) z,
            ← Measure.map_apply (Measurable.of_discrete : Measurable (fun y => Fin.snoc (α := fun _ => Y κ) z y)) hs,
            PMF.toMeasure_map (fun y => Fin.snoc (α := fun _ => Y κ) z y) (Q κ (r + 1 + d) z) Measurable.of_discrete,
            PMF.toMeasure_apply_singleton _ _ hs]
      simp_rw [hinner]
      have hfn_m : Measurable (fun z : Fin (r + 1 + d) → Y κ =>
          ((Q κ (r + 1 + d) z).map (fun y => Fin.snoc (α := fun _ => Y κ) z y)) w) :=
        Measurable.of_discrete
      have hl1 := lintegral_map (μ := Measure.pi fun j : Fin d => sam.μ κ (r + ((Fin.last d).succAbove j).val))
        (hfn_m.comp (sam.measurable_runSuffix κ r d y_le)) htoPref_m
      simp only [Function.comp_apply] at hl1
      rw [← hl1, htoPref_map]
      have hl2 := lintegral_map (μ := Measure.pi fun j : Fin d => sam.μ κ (r + j.val))
        hfn_m (sam.measurable_runSuffix κ r d y_le)
      rw [← hl2, ih, lintegral_pmf_toMeasure]
      simp only [suffixRun, PMF.bind_apply]
      refine tsum_congr fun z => by rw [mul_comm]

/-- Explicit real-suffix Boolean circuit constructed from suffix mechanism samplers `sam` (for
rounds `r ≥ 1`) and a randomized transcript distinguisher `D_circ`:
given `(j, y_{<j}, y)` and fresh coins `(ω_suf, ω_D)`, executes rounds `j + 1, …, k - 1` using
`sam.runSuffix` and evaluates `D_circ` on the resulting full transcript. -/
def realSuffixCircuit {Y : ℕ → Type} [∀ κ, Fintype (Y κ)]
    [∀ κ, MeasurableSpace (Y κ)] [∀ κ, DiscreteMeasurableSpace (Y κ)]
    {k : ℕ → ℕ} {Q : ∀ κ (r : ℕ), (Fin r → Y κ) → PMF (Y κ)}
    (sam : SuffixMechanismSamplers Y Q)
    {Ω_D : ℕ → Type} (D_circ : ∀ κ, (Fin (k κ) → Y κ) → Ω_D κ → Bool)
    (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin j.val → Y κ) (y : Y κ)
    (ω : (∀ i : Fin (k κ - (j.val + 1)), sam.Ω κ (j.val + i.val)) × Ω_D κ) : Bool :=
  D_circ κ ((sam.runSuffix κ j.val (k κ - (j.val + 1)) (Fin.snoc (α := fun _ => Y κ) y_lt y) ω.1) ∘
    Fin.cast (by omega)) ω.2

/-- Exact expectation identity: the score `scoreOfCircuit` of `realSuffixCircuit` over independent
product coins `(μ_suf × μ_D)` equals `realSuffixScore` identically (discharging `hB_score`!). -/
theorem scoreOfCircuit_realSuffixCircuit {Y : ℕ → Type} [∀ κ, Fintype (Y κ)]
    [∀ κ, MeasurableSpace (Y κ)] [∀ κ, DiscreteMeasurableSpace (Y κ)]
    {k : ℕ → ℕ} {Q : ∀ κ (r : ℕ), (Fin r → Y κ) → PMF (Y κ)}
    (sam : SuffixMechanismSamplers Y Q)
    {Ω_D : ℕ → Type} [∀ κ, MeasurableSpace (Ω_D κ)]
    (μ_D : ∀ κ, Measure (Ω_D κ)) [∀ κ, IsProbabilityMeasure (μ_D κ)]
    (D : ∀ κ, BinaryObserver (Fin (k κ) → Y κ))
    (D_circ : ∀ κ, (Fin (k κ) → Y κ) → Ω_D κ → Bool)
    (hD_meas : ∀ κ z, Measurable (D_circ κ z))
    (hD_real : ∀ κ z, (D κ).acceptProb z = ∫ ω_D, boolToReal (D_circ κ z ω_D) ∂(μ_D κ))
    (κ : ℕ) (j : Fin (k κ)) (y_lt : Fin j.val → Y κ) (y : Y κ) :
    scoreOfCircuit (realSuffixCircuit sam D_circ κ j y_lt)
      ((Measure.pi fun i : Fin (k κ - (j.val + 1)) => sam.μ κ (j.val + i.val)).prod (μ_D κ)) y =
      realSuffixScore (Q κ) (k κ) j.isLt (D κ).acceptProb y_lt y := by
  have : DiscreteMeasurableSpace (Fin (j.val + 1 + (k κ - (j.val + 1))) → Y κ) :=
    discreteMeasurableSpace_fin_pi _
  let μSuf := Measure.pi fun i : Fin (k κ - (j.val + 1)) => sam.μ κ (j.val + i.val)
  let run := sam.runSuffix κ j.val (k κ - (j.val + 1)) (Fin.snoc (α := fun _ => Y κ) y_lt y)
  have hrun_m : Measurable run := sam.measurable_runSuffix κ j.val _ _
  have hB_m : Measurable (realSuffixCircuit sam D_circ κ j y_lt y) := by
    intro s _
    rw [show s = ⋃ b ∈ s, ({b} : Set Bool) by ext b; simp, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable s) fun b _ => ?_
    have hpre : (realSuffixCircuit sam D_circ κ j y_lt y) ⁻¹' {b} =
        ⋃ z : Fin (j.val + 1 + (k κ - (j.val + 1))) → Y κ,
          (run ⁻¹' {z}) ×ˢ ((D_circ κ (z ∘ Fin.cast (by omega))) ⁻¹' {b}) := by
      ext ⟨ω₁, ω₂⟩
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_prod, realSuffixCircuit]
      constructor
      · intro hb; exact ⟨run ω₁, rfl, hb⟩
      · rintro ⟨z, rfl, hb⟩; exact hb
    rw [hpre]
    exact MeasurableSet.iUnion fun z =>
      (hrun_m (measurableSet_singleton z)).prod ((hD_meas κ _) (measurableSet_singleton b))
  have hint : Integrable (fun ω => boolToReal (realSuffixCircuit sam D_circ κ j y_lt y ω))
      (μSuf.prod (μ_D κ)) :=
    Integrable.of_bound (measurable_boolToReal.comp hB_m).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]
        exact (boolToReal_mem_Icc _).2)
  unfold scoreOfCircuit
  rw [integral_prod _ hint]
  have hinner : ∀ ω₁, ∫ ω₂, boolToReal (realSuffixCircuit sam D_circ κ j y_lt y (ω₁, ω₂)) ∂(μ_D κ) =
      (D κ).acceptProb ((run ω₁) ∘ Fin.cast (by omega)) := fun ω₁ =>
    (hD_real κ ((run ω₁) ∘ Fin.cast (by omega))).symm
  simp_rw [hinner]
  have hf_m : Measurable (fun z : Fin (j.val + 1 + (k κ - (j.val + 1))) → Y κ =>
      (D κ).acceptProb (z ∘ Fin.cast (by omega))) := Measurable.of_discrete
  rw [← integral_map hrun_m.aemeasurable hf_m.aestronglyMeasurable,
      sam.law_runSuffix κ j.val _ _, integral_pmf_toMeasure]
  rfl

/-- **Theorem 1 (`thm:main`): Exact `poly(κ)`-Round Adaptive Computational `f`-DP Tensor
Composition** (derived from explicit `CircuitCostModel` + poly-size suffix samplers — NO assumed
`hflat_closure`!).

Given:
1. `k(κ) = poly(κ)` adaptive rounds on finite alphabets `Y κ` (uniform alphabet per `κ`; variable
   per-round alphabets embed by disjoint union or padding), equipped with a circuit cost model
   `cost : CircuitCostModel Y` defining `PolySizeCircuits cost`;
2. Independent suffix mechanism samplers `sam : SuffixMechanismSamplers Y Q` for rounds `r ≥ 1`
   (`M₂, …, M_k`, leaving round `0` = `M₁` completely unrestricted!) with poly-bounded suffix size
   `S_suf`, together with a complement-closed class `O_poly` of poly-size randomized transcript
   distinguishers `D` whose flat single-run suffix circuit `y ↦ realSuffixCircuit sam D_circ ...`
   has `cost.size ≤ S_D κ + S_suf κ` (zero nesting);
3. Common uniform per-round computational `f`-privacy against `PolySizeCircuits cost` over all
   rounds `j < k(κ)` and all histories `y_{<j}` (including unreachable histories);
4. Polynomial log-inverse modulus of continuity (`HasPolyLogInvModulus k fs`);

Then the `k(κ)`-round adaptive composition satisfies exact computational
`(f₁ ⊗ ⋯ ⊗ f_{k(κ)})`-`IND-CDP` (`CompFDP`) against `O_poly`. -/
theorem poly_round_comp_fdp_composition
    (Y : ℕ → Type) [∀ κ, Fintype (Y κ)] [∀ κ, Nonempty (Y κ)]
    [∀ κ, MeasurableSpace (Y κ)] [∀ κ, DiscreteMeasurableSpace (Y κ)]
    (cost : CircuitCostModel Y)
    (k : ℕ → ℕ) (hk_poly : IsPolyBounded (fun κ => (k κ : ℝ)))
    (P Q : ∀ κ (r : ℕ), (Fin r → Y κ) → PMF (Y κ))
    (sam : SuffixMechanismSamplers Y Q)
    (S_suf : ℕ → ℝ) (hS_suf0 : ∀ κ, 0 ≤ S_suf κ) (hS_suf_poly : IsPolyBounded S_suf)
    (fs : ℕ → ℕ → ℝ → ℝ) (hfs : ∀ κ j, IsContinuousTradeoff (fs κ j))
    (hpoly_mod : HasPolyLogInvModulus k fs)
    (O_poly : Set (∀ κ, BinaryObserver (Fin (k κ) → Y κ)))
    (hO_compl : ∀ D ∈ O_poly, (fun κ => (D κ).compl) ∈ O_poly)
    -- Hypothesis (1)-(2): every `D ∈ O_poly` is realized by a randomized circuit whose single-run
    -- composition with the real suffix samplers `sam` (`r ≥ 1`) has flat size `≤ S_D κ + S_suf κ`.
    (hO_poly_size : ∀ D ∈ O_poly, ∃ (Ω_D : ℕ → Type) (_ : ∀ κ, MeasurableSpace (Ω_D κ))
      (μ_D : ∀ κ, Measure (Ω_D κ)) (_ : ∀ κ, IsProbabilityMeasure (μ_D κ))
      (D_circ : ∀ κ, (Fin (k κ) → Y κ) → Ω_D κ → Bool)
      (S_D : ℕ → ℝ),
      (∀ κ z, Measurable (D_circ κ z)) ∧
      (∀ κ z, (D κ).acceptProb z = ∫ ω_D, boolToReal (D_circ κ z ω_D) ∂(μ_D κ)) ∧
      (∀ κ, 0 ≤ S_D κ) ∧ IsPolyBounded S_D ∧
      (∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Y κ) ω,
        cost.size κ (fun y => realSuffixCircuit sam D_circ κ j y_lt y ω) ≤ S_D κ + S_suf κ))
    -- Hypothesis (3): common uniform per-round privacy against `PolySizeCircuits cost`.
    (hround_priv : ∀ C ∈ PolySizeCircuits cost, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
      ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Y κ),
        fs κ j.val (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤
          1 - pmfBoolProb (Q κ j.val y_lt) (C κ)) :
    CompFDP O_poly
      (fun κ => (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
      (fun κ => tensorTradeoff (k κ) (fun j => fs κ j) (fun j => hfs κ j)) := by
  refine abstract_class_poly_round_composition Y k hk_poly P Q fs hfs hpoly_mod O_poly hO_compl
    (PolySizeCircuits cost) ?_ hround_priv
  intro D hD
  obtain ⟨Ω_D, instMD, μ_D, instPD, D_circ, S_D, hD_meas, hD_real, hS_D0, hS_D_poly, hflat_size⟩ :=
    hO_poly_size D hD
  refine ⟨fun κ j => (∀ i : Fin (k κ - (j.val + 1)), sam.Ω κ (j.val + i.val)) × Ω_D κ,
    fun κ j => inferInstance,
    fun κ j => (Measure.pi fun i : Fin (k κ - (j.val + 1)) => sam.μ κ (j.val + i.val)).prod (μ_D κ),
    fun κ j => inferInstance,
    fun κ j y_lt y ω => realSuffixCircuit sam D_circ κ j y_lt y ω,
    ?_, ?_, ?_⟩
  · intro κ j y_lt y
    have : DiscreteMeasurableSpace (Fin (j.val + 1 + (k κ - (j.val + 1))) → Y κ) :=
      discreteMeasurableSpace_fin_pi _
    let run := sam.runSuffix κ j.val (k κ - (j.val + 1)) (Fin.snoc (α := fun _ => Y κ) y_lt y)
    have hrun_m : Measurable run := sam.measurable_runSuffix κ j.val _ _
    intro s _
    rw [show s = ⋃ b ∈ s, ({b} : Set Bool) by ext b; simp, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable s) fun b _ => ?_
    have hpre : (realSuffixCircuit sam D_circ κ j y_lt y) ⁻¹' {b} =
        ⋃ z : Fin (j.val + 1 + (k κ - (j.val + 1))) → Y κ,
          (run ⁻¹' {z}) ×ˢ ((D_circ κ (z ∘ Fin.cast (by omega))) ⁻¹' {b}) := by
      ext ⟨ω₁, ω₂⟩
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_prod, realSuffixCircuit]
      constructor
      · intro hb; exact ⟨run ω₁, rfl, hb⟩
      · rintro ⟨z, rfl, hb⟩; exact hb
    rw [hpre]
    exact MeasurableSet.iUnion fun z =>
      (hrun_m (measurableSet_singleton z)).prod ((hD_meas κ _) (measurableSet_singleton b))
  · intro κ j y_lt y
    exact scoreOfCircuit_realSuffixCircuit sam μ_D D D_circ hD_meas hD_real κ j y_lt y
  · intro M hM sel
    have hS_sum_poly : IsPolyBounded (fun κ => S_D κ + S_suf κ) := by
      obtain ⟨C₁, d₁, h₁, hle₁⟩ := hS_D_poly
      obtain ⟨C₂, d₂, h₂, hle₂⟩ := hS_suf_poly
      refine ⟨C₁ + C₂, max d₁ d₂, by positivity, fun κ => ?_⟩
      have hx : (1 : ℝ) ≤ (κ : ℝ) + 1 := by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
      have p1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left d₁ d₂)) h₁.le
      have p2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right d₁ d₂)) h₂.le
      linarith [hle₁ κ, hle₂ κ]
    exact polySize_threshold_closure cost (fun κ j y_lt y ω => realSuffixCircuit sam D_circ κ j y_lt y ω)
      (fun κ => add_nonneg (hS_D0 κ) (hS_suf0 κ)) hS_sum_poly hflat_size M hM sel

/-- **Corollary 1 (`cor:gdp`): Exact `poly(κ)`-Round Computational Gaussian Composition**.
For `k(κ) = poly(κ)` adaptive rounds with per-round `G_{μ_{κ,j}}`-privacy obeying
`0 ≤ μ_{κ,j} ≤ M(κ) = poly(κ)`, the `k(κ)`-round adaptive composition satisfies exact computational
`G_{√(∑_j μ_{κ,j}²)}`-`IND-CDP` (`CompFDP`) without assuming `SIM-CDP`. -/
theorem poly_round_comp_gdp_composition
    (Y : ℕ → Type) [∀ κ, Fintype (Y κ)] [∀ κ, Nonempty (Y κ)]
    [∀ κ, MeasurableSpace (Y κ)] [∀ κ, DiscreteMeasurableSpace (Y κ)]
    (cost : CircuitCostModel Y)
    (k : ℕ → ℕ) (hk_poly : IsPolyBounded (fun κ => (k κ : ℝ)))
    (P Q : ∀ κ (r : ℕ), (Fin r → Y κ) → PMF (Y κ))
    (sam : SuffixMechanismSamplers Y Q)
    (S_suf : ℕ → ℝ) (hS_suf0 : ∀ κ, 0 ≤ S_suf κ) (hS_suf_poly : IsPolyBounded S_suf)
    (μ : ℕ → ℕ → ℝ) (hμ0 : ∀ κ (j : Fin (k κ)), 0 ≤ μ κ j.val)
    {M_μ : ℕ → ℝ} (hM_μ0 : ∀ κ, 0 ≤ M_μ κ) (hM_μ_poly : IsPolyBounded M_μ)
    (hμ_le : ∀ κ (j : Fin (k κ)), μ κ j.val ≤ M_μ κ)
    (O_poly : Set (∀ κ, BinaryObserver (Fin (k κ) → Y κ)))
    (hO_compl : ∀ D ∈ O_poly, (fun κ => (D κ).compl) ∈ O_poly)
    (hO_poly_size : ∀ D ∈ O_poly, ∃ (Ω_D : ℕ → Type) (_ : ∀ κ, MeasurableSpace (Ω_D κ))
      (μ_D : ∀ κ, Measure (Ω_D κ)) (_ : ∀ κ, IsProbabilityMeasure (μ_D κ))
      (D_circ : ∀ κ, (Fin (k κ) → Y κ) → Ω_D κ → Bool)
      (S_D : ℕ → ℝ),
      (∀ κ z, Measurable (D_circ κ z)) ∧
      (∀ κ z, (D κ).acceptProb z = ∫ ω_D, boolToReal (D_circ κ z ω_D) ∂(μ_D κ)) ∧
      (∀ κ, 0 ≤ S_D κ) ∧ IsPolyBounded S_D ∧
      (∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Y κ) ω,
        cost.size κ (fun y => realSuffixCircuit sam D_circ κ j y_lt y ω) ≤ S_D κ + S_suf κ))
    (hround_priv : ∀ C ∈ PolySizeCircuits cost, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
      ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Y κ),
        gaussianTradeoff (μ κ j.val) (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤
          1 - pmfBoolProb (Q κ j.val y_lt) (C κ)) :
    CompFDP O_poly
      (fun κ => (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
      (fun κ => gaussianTradeoff (Real.sqrt (∑ j : Fin (k κ), (μ κ j.val) ^ 2))) := by
  have hmod := hasPolyLogInvModulus_gaussian k μ hμ0 hM_μ0 hM_μ_poly hμ_le
  have hmain := poly_round_comp_fdp_composition Y cost k hk_poly P Q sam S_suf hS_suf0 hS_suf_poly
    (fun κ j => gaussianTradeoff (μ κ j)) (fun κ j => isContinuousTradeoff_gaussianTradeoff (μ κ j))
    hmod O_poly hO_compl hO_poly_size hround_priv
  intro D hD
  obtain ⟨ν, hν0, hνn, hbound⟩ := hmain D hD
  refine ⟨ν, hν0, hνn, fun κ α hα => ?_⟩
  have hten := tensorTradeoff_gaussian (fun j : Fin (k κ) => μ κ j.val) (hμ0 κ) α hα
  dsimp only
  rw [← hten]
  exact hbound κ α hα

/-- Homogeneous `√k` specialization of Corollary 1: `k(κ) = poly(κ)` adaptive rounds of
`G_{μ(κ)}`-`IND-CDP` (with `0 ≤ μ(κ) = poly(κ)`) satisfy exact computational
`G_{√k(κ) · μ(κ)}`-`IND-CDP`. -/
theorem poly_round_comp_gdp_const_composition
    (Y : ℕ → Type) [∀ κ, Fintype (Y κ)] [∀ κ, Nonempty (Y κ)]
    [∀ κ, MeasurableSpace (Y κ)] [∀ κ, DiscreteMeasurableSpace (Y κ)]
    (cost : CircuitCostModel Y)
    (k : ℕ → ℕ) (hk_poly : IsPolyBounded (fun κ => (k κ : ℝ)))
    (P Q : ∀ κ (r : ℕ), (Fin r → Y κ) → PMF (Y κ))
    (sam : SuffixMechanismSamplers Y Q)
    (S_suf : ℕ → ℝ) (hS_suf0 : ∀ κ, 0 ≤ S_suf κ) (hS_suf_poly : IsPolyBounded S_suf)
    (μ : ℕ → ℝ) (hμ0 : ∀ κ, 0 ≤ μ κ) (hμ_poly : IsPolyBounded μ)
    (O_poly : Set (∀ κ, BinaryObserver (Fin (k κ) → Y κ)))
    (hO_compl : ∀ D ∈ O_poly, (fun κ => (D κ).compl) ∈ O_poly)
    (hO_poly_size : ∀ D ∈ O_poly, ∃ (Ω_D : ℕ → Type) (_ : ∀ κ, MeasurableSpace (Ω_D κ))
      (μ_D : ∀ κ, Measure (Ω_D κ)) (_ : ∀ κ, IsProbabilityMeasure (μ_D κ))
      (D_circ : ∀ κ, (Fin (k κ) → Y κ) → Ω_D κ → Bool)
      (S_D : ℕ → ℝ),
      (∀ κ z, Measurable (D_circ κ z)) ∧
      (∀ κ z, (D κ).acceptProb z = ∫ ω_D, boolToReal (D_circ κ z ω_D) ∂(μ_D κ)) ∧
      (∀ κ, 0 ≤ S_D κ) ∧ IsPolyBounded S_D ∧
      (∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Y κ) ω,
        cost.size κ (fun y => realSuffixCircuit sam D_circ κ j y_lt y ω) ≤ S_D κ + S_suf κ))
    (hround_priv : ∀ C ∈ PolySizeCircuits cost, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
      ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Y κ),
        gaussianTradeoff (μ κ) (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤
          1 - pmfBoolProb (Q κ j.val y_lt) (C κ)) :
    CompFDP O_poly
      (fun κ => (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
      (fun κ => gaussianTradeoff (Real.sqrt (k κ : ℝ) * μ κ)) := by
  have h := poly_round_comp_gdp_composition Y cost k hk_poly P Q sam S_suf hS_suf0 hS_suf_poly
    (fun κ _ => μ κ) (fun κ _ => hμ0 κ) hμ0 hμ_poly (fun _ _ => le_rfl)
    O_poly hO_compl hO_poly_size hround_priv
  intro D hD
  obtain ⟨ν, hν0, hνn, hbound⟩ := h D hD
  refine ⟨ν, hν0, hνn, fun κ α hα => ?_⟩
  have hsq : Real.sqrt (∑ _ : Fin (k κ), (μ κ) ^ 2) = Real.sqrt (k κ : ℝ) * μ κ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (hμ0 κ)]
  dsimp only
  rw [← hsq]
  exact hbound κ α hα

/-- **Corollary (Proposition 3(1) + Theorem 1): Exact `poly(κ)`-Round Computational `(ε, δ)`-DP
Tensor Composition** across the entire `ε = poly(κ)` regime (breaking the `e^{∑ ε_j}` wall!). -/
theorem poly_round_comp_epsDelta_composition
    (Y : ℕ → Type) [∀ κ, Fintype (Y κ)] [∀ κ, Nonempty (Y κ)]
    [∀ κ, MeasurableSpace (Y κ)] [∀ κ, DiscreteMeasurableSpace (Y κ)]
    (cost : CircuitCostModel Y)
    (k : ℕ → ℕ) (hk_poly : IsPolyBounded (fun κ => (k κ : ℝ)))
    (P Q : ∀ κ (r : ℕ), (Fin r → Y κ) → PMF (Y κ))
    (sam : SuffixMechanismSamplers Y Q)
    (S_suf : ℕ → ℝ) (hS_suf0 : ∀ κ, 0 ≤ S_suf κ) (hS_suf_poly : IsPolyBounded S_suf)
    (ε δ : ℕ → ℕ → ℝ)
    (hε0 : ∀ κ j, 0 ≤ ε κ j) (hδ0 : ∀ κ j, 0 ≤ δ κ j)
    (hδ1 : ∀ κ (j : Fin (k κ)), δ κ j.val ≤ 1)
    {E : ℕ → ℝ} (hE0 : ∀ κ, 0 ≤ E κ) (hE_poly : IsPolyBounded E)
    (hε_le : ∀ κ (j : Fin (k κ)), ε κ j.val ≤ E κ)
    (O_poly : Set (∀ κ, BinaryObserver (Fin (k κ) → Y κ)))
    (hO_compl : ∀ D ∈ O_poly, (fun κ => (D κ).compl) ∈ O_poly)
    (hO_poly_size : ∀ D ∈ O_poly, ∃ (Ω_D : ℕ → Type) (_ : ∀ κ, MeasurableSpace (Ω_D κ))
      (μ_D : ∀ κ, Measure (Ω_D κ)) (_ : ∀ κ, IsProbabilityMeasure (μ_D κ))
      (D_circ : ∀ κ, (Fin (k κ) → Y κ) → Ω_D κ → Bool)
      (S_D : ℕ → ℝ),
      (∀ κ z, Measurable (D_circ κ z)) ∧
      (∀ κ z, (D κ).acceptProb z = ∫ ω_D, boolToReal (D_circ κ z ω_D) ∂(μ_D κ)) ∧
      (∀ κ, 0 ≤ S_D κ) ∧ IsPolyBounded S_D ∧
      (∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Y κ) ω,
        cost.size κ (fun y => realSuffixCircuit sam D_circ κ j y_lt y ω) ≤ S_D κ + S_suf κ))
    (hround_priv : ∀ C ∈ PolySizeCircuits cost, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
      ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Y κ),
        epsDeltaSymTradeoff (ε κ j.val) (δ κ j.val) (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤
          1 - pmfBoolProb (Q κ j.val y_lt) (C κ)) :
    CompFDP O_poly
      (fun κ => (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
      (fun κ => tensorTradeoff (k κ) (fun j => epsDeltaSymTradeoff (ε κ j) (δ κ j))
        (fun j => isContinuousTradeoff_epsDeltaSym (hε0 κ j) (hδ0 κ j))) :=
  poly_round_comp_fdp_composition Y cost k hk_poly P Q sam S_suf hS_suf0 hS_suf_poly
    (fun κ j => epsDeltaSymTradeoff (ε κ j) (δ κ j))
    (fun κ j => isContinuousTradeoff_epsDeltaSym (hε0 κ j) (hδ0 κ j))
    (hasPolyLogInvModulus_epsDeltaSym k ε δ (fun κ j => hε0 κ j.val) (fun κ j => hδ0 κ j.val)
      hδ1 hE0 hE_poly hε_le)
    O_poly hO_compl hO_poly_size hround_priv

/-! #### Concrete Non-Uniform Straight-Line Boolean Circuit Model (`BoolCircuit`) -/

/-- Boolean gates in a straight-line circuit DAG on `n` input wires (`0, …, n - 1`).
Gate `i` writes wire `n + i` and reads only strictly earlier wires. -/
inductive BoolGate where
  | const (b : Bool)
  | not (w : ℕ)
  | and (w₁ w₂ : ℕ)
  | or (w₁ w₂ : ℕ)
  | xor (w₁ w₂ : ℕ)

def BoolGate.mapWires (f : ℕ → ℕ) : BoolGate → BoolGate
  | .const b => .const b
  | .not w => .not (f w)
  | .and w₁ w₂ => .and (f w₁) (f w₂)
  | .or w₁ w₂ => .or (f w₁) (f w₂)
  | .xor w₁ w₂ => .xor (f w₁) (f w₂)

def evalGate (v : ℕ → Bool) : BoolGate → Bool
  | .const b => b
  | .not w => !(v w)
  | .and w₁ w₂ => v w₁ && v w₂
  | .or w₁ w₂ => v w₁ || v w₂
  | .xor w₁ w₂ => xor (v w₁) (v w₂)

/-- Wire evaluation of a snoc-ordered straight-line DAG `gs` on input `x : Fin n → Bool`. -/
def evalWire {n : ℕ} (x : Fin n → Bool) : List BoolGate → ℕ → Bool
  | [], w => if h : w < n then x ⟨w, h⟩ else false
  | g :: gs, w => if w = n + gs.length then evalGate (evalWire x gs) g else evalWire x gs w

def GateWF (limit : ℕ) : BoolGate → Prop
  | .const _ => True
  | .not w => w < limit
  | .and w₁ w₂ => w₁ < limit ∧ w₂ < limit
  | .or w₁ w₂ => w₁ < limit ∧ w₂ < limit
  | .xor w₁ w₂ => w₁ < limit ∧ w₂ < limit

def DagWF (n : ℕ) : List BoolGate → Prop
  | [] => True
  | g :: gs => GateWF (n + gs.length) g ∧ DagWF n gs

lemma evalWire_cons_of_lt {n : ℕ} (x : Fin n → Bool) (g : BoolGate) (gs : List BoolGate)
    {w : ℕ} (hw : w < n + gs.length) :
    evalWire x (g :: gs) w = evalWire x gs w := by
  simp [evalWire, Nat.ne_of_lt hw]

private lemma evalGate_mapWires (v₁ v₂ : ℕ → Bool) (f : ℕ → ℕ) (g : BoolGate) (limit : ℕ)
    (hwf : GateWF limit g) (hagree : ∀ w < limit, v₁ (f w) = v₂ w) :
    evalGate v₁ (g.mapWires f) = evalGate v₂ g := by
  cases g with
  | const b => rfl
  | not w => simp only [BoolGate.mapWires, evalGate, hagree w hwf]
  | and w₁ w₂ => simp only [BoolGate.mapWires, evalGate, hagree w₁ hwf.1, hagree w₂ hwf.2]
  | or w₁ w₂ => simp only [BoolGate.mapWires, evalGate, hagree w₁ hwf.1, hagree w₂ hwf.2]
  | xor w₁ w₂ => simp only [BoolGate.mapWires, evalGate, hagree w₁ hwf.1, hagree w₂ hwf.2]

def remapWire (n' base : ℕ) (inMap : Fin n' → ℕ) (w : ℕ) : ℕ :=
  if h : w < n' then inMap ⟨w, h⟩ else base + (w - n')

/-- Append a subcircuit DAG `sub` (on `n'` inputs) onto an existing DAG `acc` (on `n` inputs)
by wiring input `i : Fin n'` to existing wire `inMap i`. -/
def appendDag (n n' : ℕ) (inMap : Fin n' → ℕ) (acc : List BoolGate) : List BoolGate → List BoolGate
  | [] => acc
  | g :: gs =>
    g.mapWires (remapWire n' (n + acc.length) inMap) :: appendDag n n' inMap acc gs

lemma appendDag_length (n n' : ℕ) (inMap : Fin n' → ℕ) (acc sub : List BoolGate) :
    (appendDag n n' inMap acc sub).length = sub.length + acc.length := by
  induction sub with
  | nil => simp [appendDag]
  | cons g gs ih => simp [appendDag, ih, Nat.succ_add]

lemma appendDag_wf (n n' : ℕ) (inMap : Fin n' → ℕ) (acc sub : List BoolGate)
    (hacc : DagWF n acc) (hsub : DagWF n' sub) (hin : ∀ i, inMap i < n + acc.length) :
    DagWF n (appendDag n n' inMap acc sub) := by
  induction sub with
  | nil => exact hacc
  | cons g gs ih =>
    have hwf_gs := ih hsub.2
    refine ⟨?_, hwf_gs⟩
    have hrem : ∀ w < n' + gs.length, remapWire n' (n + acc.length) inMap w <
        n + (appendDag n n' inMap acc gs).length := by
      intro w hw; rw [appendDag_length]; unfold remapWire
      split_ifs with hlt
      · exact lt_of_lt_of_le (hin ⟨w, hlt⟩) (by omega)
      · omega
    cases g with
    | const b => trivial
    | not w => exact hrem w hsub.1
    | and w₁ w₂ => exact ⟨hrem w₁ hsub.1.1, hrem w₂ hsub.1.2⟩
    | or w₁ w₂ => exact ⟨hrem w₁ hsub.1.1, hrem w₂ hsub.1.2⟩
    | xor w₁ w₂ => exact ⟨hrem w₁ hsub.1.1, hrem w₂ hsub.1.2⟩

lemma evalWire_appendDag_old {n n' : ℕ} (x : Fin n → Bool) (inMap : Fin n' → ℕ)
    (acc sub : List BoolGate) {w : ℕ} (hw : w < n + acc.length) :
    evalWire x (appendDag n n' inMap acc sub) w = evalWire x acc w := by
  induction sub with
  | nil => rfl
  | cons g gs ih =>
    simp only [appendDag, evalWire, appendDag_length]
    have hne : w ≠ n + (gs.length + acc.length) := by omega
    simp [hne, ih]

lemma evalWire_appendDag {n n' : ℕ} (x : Fin n → Bool) (inMap : Fin n' → ℕ)
    (acc sub : List BoolGate) (hsub : DagWF n' sub) (hin : ∀ i, inMap i < n + acc.length) :
    ∀ w < n' + sub.length,
      evalWire x (appendDag n n' inMap acc sub) (remapWire n' (n + acc.length) inMap w) =
        evalWire (fun i => evalWire x acc (inMap i)) sub w := by
  induction sub with
  | nil =>
    intro w hw; simp only [List.length_nil, add_zero] at hw
    simp only [appendDag, remapWire, hw, ↓reduceDIte, evalWire]
  | cons g gs ih =>
    intro w hw
    have ih' := ih hsub.2
    simp only [appendDag, evalWire, appendDag_length]
    by_cases htop : w = n' + gs.length
    · subst htop
      have hnot : ¬ n' + gs.length < n' := by omega
      have heq : remapWire n' (n + acc.length) inMap (n' + gs.length) = n + (gs.length + acc.length) := by
        unfold remapWire; simp [hnot]; omega
      simp only [heq, ↓reduceIte]
      exact evalGate_mapWires _ _ _ g (n' + gs.length) hsub.1 ih'
    · have hw_lt : w < n' + gs.length := by simp only [List.length_cons] at hw; omega
      have hne : remapWire n' (n + acc.length) inMap w ≠ n + (gs.length + acc.length) := by
        unfold remapWire
        split_ifs with hlt
        · have := hin ⟨w, hlt⟩; omega
        · omega
      simp only [htop, hne, ↓reduceIte]
      exact ih' w hw_lt

/-- A concrete single-output straight-line Boolean circuit DAG on `n` input bits. -/
structure BoolCircuit (n : ℕ) where
  gates : List BoolGate
  out : ℕ
  wf_gates : DagWF n gates
  wf_out : out < n + gates.length

def BoolCircuit.size {n : ℕ} (C : BoolCircuit n) : ℕ := C.gates.length
def BoolCircuit.eval {n : ℕ} (C : BoolCircuit n) (x : Fin n → Bool) : Bool :=
  evalWire x C.gates C.out

/-- A concrete multi-output straight-line Boolean circuit DAG on `n` input bits with `m` output bits
(used to model PPT suffix mechanisms `M_r` outputting bitstrings `Fin ℓ → Bool`). -/
structure MultiBoolCircuit (n m : ℕ) where
  gates : List BoolGate
  outs : Fin m → ℕ
  wf_gates : DagWF n gates
  wf_outs : ∀ i, outs i < n + gates.length

def MultiBoolCircuit.size {n m : ℕ} (C : MultiBoolCircuit n m) : ℕ := C.gates.length
def MultiBoolCircuit.eval {n m : ℕ} (C : MultiBoolCircuit n m) (x : Fin n → Bool) (i : Fin m) : Bool :=
  evalWire x C.gates (C.outs i)

def BoolCircuit.constFalse (n : ℕ) : BoolCircuit n :=
  ⟨[.const false], n, ⟨trivial, trivial⟩, by simp⟩

lemma BoolCircuit.eval_constFalse (n : ℕ) (x : Fin n → Bool) :
    (BoolCircuit.constFalse n).eval x = false := by
  simp [BoolCircuit.eval, BoolCircuit.constFalse, evalWire, evalGate]

/-- Every Boolean function `(Fin n → Bool) → Bool` is realized by some finite `BoolCircuit n`
(by Shannon expansion on `n`). -/
theorem exists_boolCircuit : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool), ∃ C : BoolCircuit n, ∀ x, C.eval x = f x
  | 0, f => by
    refine ⟨⟨[.const (f Fin.elim0)], 0, ⟨trivial, trivial⟩, by simp⟩, fun x => ?_⟩
    have hx : x = Fin.elim0 := funext fun i => i.elim0
    subst hx; simp [BoolCircuit.eval, evalWire, evalGate]
  | n + 1, f => by
    obtain ⟨C₀, hC₀⟩ := exists_boolCircuit (fun y : Fin n → Bool => f (Fin.cons false y))
    obtain ⟨C₁, hC₁⟩ := exists_boolCircuit (fun y : Fin n → Bool => f (Fin.cons true y))
    let inTail : Fin n → ℕ := fun i => i.val + 1
    let g1 := appendDag (n + 1) n inTail [] C₀.gates
    let w0 := remapWire n (n + 1) inTail C₀.out
    let g2 := appendDag (n + 1) n inTail g1 C₁.gates
    let w1 := remapWire n (n + 1 + g1.length) inTail C₁.out
    let wNot := n + 1 + g2.length
    let g3 := BoolGate.not 0 :: g2
    let wA0 := n + 1 + g3.length
    let g4 := BoolGate.and wNot w0 :: g3
    let wA1 := n + 1 + g4.length
    let g5 := BoolGate.and 0 w1 :: g4
    let wOut := n + 1 + g5.length
    let g6 := BoolGate.or wA0 wA1 :: g5
    have hlen1 : g1.length = C₀.gates.length := by simp [g1, appendDag_length]
    have hlen2 : g2.length = C₁.gates.length + g1.length := appendDag_length _ _ _ _ _
    have hwf1 : DagWF (n + 1) g1 :=
      appendDag_wf _ _ _ [] C₀.gates trivial C₀.wf_gates (fun i => by simp [inTail])
    have hwf2 : DagWF (n + 1) g2 :=
      appendDag_wf _ _ _ g1 C₁.gates hwf1 C₁.wf_gates (fun i => by simp [inTail]; omega)
    have hw0_lt : w0 < n + 1 + g1.length := by
      dsimp only [w0]; rw [hlen1]; unfold remapWire
      split_ifs with hlt
      · simp [inTail]; omega
      · have := C₀.wf_out; omega
    have hw1_lt : w1 < n + 1 + g2.length := by
      dsimp only [w1]; rw [hlen2]; unfold remapWire
      split_ifs with hlt
      · simp [inTail]; omega
      · have := C₁.wf_out; omega
    have hwf6 : DagWF (n + 1) g6 := by
      have hg12 : g1.length ≤ g2.length := by rw [hlen2]; omega
      have hw1_g4 : w1 < n + 1 + g4.length := by dsimp only [g4, g3]; simp only [List.length_cons]; omega
      have hw0_g3 : w0 < n + 1 + g3.length := by dsimp only [g3]; simp only [List.length_cons]; omega
      refine ⟨⟨by dsimp [wA0, g5, g4, g3]; simp, by dsimp [wA1, g5, g4, g3]; simp⟩,
        ⟨⟨by omega, hw1_g4⟩,
        ⟨⟨by dsimp [wNot, g3]; simp, hw0_g3⟩,
        ⟨by show 0 < n + 1 + g2.length; omega, hwf2⟩⟩⟩⟩
    refine ⟨⟨g6, wOut, hwf6, by dsimp [wOut, g6]; simp⟩, fun x => ?_⟩
    have hx_eq : x = Fin.cons (x 0) (fun i : Fin n => x i.succ) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp
    have hev0 : evalWire x g1 w0 = C₀.eval (fun i => x i.succ) := by
      have h := evalWire_appendDag x inTail [] C₀.gates C₀.wf_gates (fun i => by simp [inTail]) C₀.out C₀.wf_out
      have harg : (fun i : Fin n => evalWire x [] (inTail i)) = fun i => x i.succ := by
        funext i; simp [evalWire, inTail]; rfl
      rw [harg] at h
      simpa [g1, w0, BoolCircuit.eval] using h
    have hev0' : evalWire x g2 w0 = C₀.eval (fun i => x i.succ) := by
      rw [evalWire_appendDag_old x inTail g1 C₁.gates hw0_lt, hev0]
    have hev1 : evalWire x g2 w1 = C₁.eval (fun i => x i.succ) := by
      have h := evalWire_appendDag x inTail g1 C₁.gates C₁.wf_gates (fun i => by simp [inTail]; omega) C₁.out C₁.wf_out
      have harg : (fun i : Fin n => evalWire x g1 (inTail i)) = fun i => x i.succ := by
        funext i
        rw [evalWire_appendDag_old x inTail [] C₀.gates (by simp [inTail])]
        simp [evalWire, inTail]; rfl
      rw [harg] at h
      simpa [g2, w1, BoolCircuit.eval] using h
    have hx0 : evalWire x g2 0 = x 0 := by
      rw [evalWire_appendDag_old x inTail g1 C₁.gates (by omega),
          evalWire_appendDag_old x inTail [] C₀.gates (by omega)]
      simp [evalWire]
    have hNot : evalWire x g3 wNot = !(x 0) := by
      simp [g3, wNot, evalWire, evalGate, hx0]
    have hA0 : evalWire x g4 wA0 = (!(x 0) && C₀.eval (fun i => x i.succ)) := by
      have hg12 : g1.length ≤ g2.length := by rw [hlen2]; omega
      simp only [g4, wA0, evalWire, ↓reduceIte, evalGate, hNot]
      rw [evalWire_cons_of_lt _ _ _ (lt_of_lt_of_le hw0_lt (by omega)), hev0']
    have hA1 : evalWire x g5 wA1 = (x 0 && C₁.eval (fun i => x i.succ)) := by
      simp only [g5, wA1, evalWire, ↓reduceIte, evalGate]
      rw [evalWire_cons_of_lt _ _ _ (by dsimp [g3]; simp),
          evalWire_cons_of_lt _ _ _ (by omega), hx0,
          evalWire_cons_of_lt _ _ _ (lt_of_lt_of_le hw1_lt (by dsimp [g3]; simp)),
          evalWire_cons_of_lt _ _ _ hw1_lt, hev1]
    have hev_out : evalWire x g6 wOut = ((!(x 0) && C₀.eval (fun i => x i.succ)) || (x 0 && C₁.eval (fun i => x i.succ))) := by
      simp only [g6, wOut, evalWire, ↓reduceIte, evalGate, hA1]
      rw [evalWire_cons_of_lt _ _ _ (by dsimp [wA0, g4, g3]; simp), hA0]
    rw [BoolCircuit.eval, hev_out, hC₀, hC₁]
    conv_rhs => rw [hx_eq]
    cases x 0 <;> simp

/-- One DP row of the concrete `M`-bit threshold circuit: computes
`row(t) = (at least t of the first m + 1 bits are true)` for `0 ≤ t ≤ T` using `2 * T` gates. -/
def buildThresholdRow (n wBit : ℕ) (prevRow : ℕ → ℕ) (wTrue : ℕ) :
    ℕ → List BoolGate → List BoolGate × (ℕ → ℕ)
  | 0, acc => (acc, fun _ => wTrue)
  | t + 1, acc =>
    let (acc1, row) := buildThresholdRow n wBit prevRow wTrue t acc
    let wAnd := n + acc1.length
    let acc2 := BoolGate.and wBit (prevRow t) :: acc1
    let wOr := n + acc2.length
    let acc3 := BoolGate.or (prevRow (t + 1)) wAnd :: acc2
    (acc3, fun s => if s = t + 1 then wOr else row s)

private lemma buildThresholdRow_spec (n wBit : ℕ) (prevRow : ℕ → ℕ) (wTrue : ℕ)
    (T : ℕ) (acc : List BoolGate) (hacc : DagWF n acc)
    (hwBit : wBit < n + acc.length) (hwTrue : wTrue < n + acc.length)
    (hprev : ∀ s ≤ T, prevRow s < n + acc.length) :
    let res := buildThresholdRow n wBit prevRow wTrue T acc
    res.1.length = acc.length + 2 * T ∧
    DagWF n res.1 ∧
    (∀ s ≤ T, res.2 s < n + res.1.length) ∧
    (∀ (x : Fin n → Bool) (w : ℕ), w < n + acc.length → evalWire x res.1 w = evalWire x acc w) ∧
    (∀ (x : Fin n → Bool) (s : ℕ), s ≤ T →
      evalWire x res.1 (res.2 s) =
        if s = 0 then evalWire x acc wTrue
        else (evalWire x acc (prevRow s) || (evalWire x acc wBit && evalWire x acc (prevRow (s - 1))))) := by
  induction T with
  | zero =>
    refine ⟨by simp [buildThresholdRow], hacc, fun s hs => by simp [buildThresholdRow, hwTrue],
      fun _ _ _ => rfl, fun x s hs => by
        have hs0 : s = 0 := by omega
        subst hs0; simp [buildThresholdRow]⟩
  | succ t ih =>
    have ⟨hlen, hwf, hrow_lt, hold, heval⟩ := ih (fun s hs => hprev s (by omega))
    set res1 := buildThresholdRow n wBit prevRow wTrue t acc
    let wAnd := n + res1.1.length
    let acc2 := BoolGate.and wBit (prevRow t) :: res1.1
    let wOr := n + acc2.length
    let acc3 := BoolGate.or (prevRow (t + 1)) wAnd :: acc2
    have hwf2 : DagWF n acc2 := ⟨⟨by omega, lt_of_lt_of_le (hprev t (by omega)) (by omega)⟩, hwf⟩
    have hwf3 : DagWF n acc3 := ⟨⟨lt_of_lt_of_le (hprev (t + 1) le_rfl) (by dsimp [acc2]; simp; omega),
      by dsimp [wAnd, acc2]; simp⟩, hwf2⟩
    refine ⟨by change acc3.length = acc.length + 2 * (t + 1); simp [acc3, acc2, hlen]; omega,
      hwf3, ?_, ?_, ?_⟩
    · intro s hs
      change (if s = t + 1 then wOr else res1.2 s) < n + acc3.length
      split_ifs with hst
      · dsimp [wOr, acc3]; simp
      · exact lt_of_lt_of_le (hrow_lt s (by omega)) (by dsimp [acc3, acc2]; simp; omega)
    · intro x w hw
      change evalWire x acc3 w = evalWire x acc w
      rw [evalWire_cons_of_lt _ _ _ (by dsimp [acc2]; omega),
          evalWire_cons_of_lt _ _ _ (by omega), hold x w hw]
    · intro x s hs
      change evalWire x acc3 (if s = t + 1 then wOr else res1.2 s) = _
      by_cases hst : s = t + 1
      · subst hst
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        have hstep_or : evalWire x acc3 wOr =
            (evalWire x acc2 (prevRow (t + 1)) || evalWire x acc2 wAnd) := by
          dsimp only [acc3, wOr]
          rw [evalWire]; simp [evalGate]
        have hev_prev : evalWire x acc2 (prevRow (t + 1)) = evalWire x acc (prevRow (t + 1)) := by
          rw [evalWire_cons_of_lt _ _ _ (lt_of_lt_of_le (hprev (t + 1) le_rfl) (by omega)),
              hold x _ (hprev (t + 1) le_rfl)]
        have hev_and : evalWire x acc2 wAnd = (evalWire x acc wBit && evalWire x acc (prevRow t)) := by
          dsimp only [acc2, wAnd]
          rw [evalWire]; simp [evalGate, hold x wBit hwBit, hold x (prevRow t) (hprev t (by omega))]
        rw [hstep_or, hev_prev, hev_and]
      · simp only [hst, ↓reduceIte]
        have hs_le : s ≤ t := by omega
        have hlt1 : res1.2 s < n + res1.1.length := hrow_lt s hs_le
        have hlt2 : res1.2 s < n + acc2.length := by dsimp only [acc2]; simp only [List.length_cons]; omega
        dsimp only [acc3]
        rw [evalWire_cons_of_lt _ _ _ hlt2, evalWire_cons_of_lt _ _ _ hlt1]
        exact heval x s hs_le

private lemma evalWire_input {n : ℕ} (x : Fin n → Bool) (gs : List BoolGate) (j : Fin n) :
    evalWire x gs j.val = x j := by
  induction gs with
  | nil => simp [evalWire]
  | cons g tail ih => rw [evalWire_cons_of_lt _ _ _ (by omega), ih]

/-- Concrete `M`-parallel threshold circuit over `M` Boolean subcircuits `b : Fin M → BoolCircuit n`
computing `decide (τ ≤ #{m : Fin M | (b m).eval x = true})` with flat gate count
`≤ (∑ m, (b m).size) + 2 * M^2 + 2` (dynamic-programming construction; polynomial in `M`, in place
of the paper's `O(M · S')` sketch with linear-in-`M` adder overhead). -/
theorem exists_boolCircuit_threshold {n M : ℕ} (b : Fin M → BoolCircuit n) (τ : ℕ) :
    ∃ C : BoolCircuit n,
      (∀ x, C.eval x = decide (τ ≤ (Finset.univ.filter fun m : Fin M => (b m).eval x = true).card)) ∧
      C.size ≤ (∑ m : Fin M, (b m).size) + 2 * M ^ 2 + 2 := by
  -- Step 1: Append subcircuits `b 0, …, b (M-1)` onto `[]` and collect their output wires.
  have hsub : ∀ r (hr : r ≤ M),
      ∃ (gs : List BoolGate) (ws : Fin r → ℕ),
        DagWF n gs ∧
        gs.length = ∑ i : Fin r, (b ⟨i.val, by omega⟩).size ∧
        (∀ i, ws i < n + gs.length) ∧
        (∀ x i, evalWire x gs (ws i) = (b ⟨i.val, by omega⟩).eval x) := by
    intro r
    induction r with
    | zero =>
      intro _; exact ⟨[], fun i => i.elim0, trivial, by simp, fun i => i.elim0, fun _ i => i.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨gs, ws, hwf, hlen, hwlt, hev⟩ := ih (by omega)
      let Cr := b ⟨r, by omega⟩
      let inId : Fin n → ℕ := fun i => i.val
      let gs' := appendDag n n inId gs Cr.gates
      let wNew := remapWire n (n + gs.length) inId Cr.out
      have hin : ∀ i : Fin n, inId i < n + gs.length := fun i => by simp [inId]; omega
      have hwf' : DagWF n gs' := appendDag_wf n n inId gs Cr.gates hwf Cr.wf_gates hin
      have hlen' : gs'.length = ∑ i : Fin (r + 1), (b ⟨i.val, by omega⟩).size := by
        rw [Fin.sum_univ_castSucc]
        dsimp only [gs', Cr]; rw [appendDag_length, hlen]; simp [BoolCircuit.size]; omega
      have hwNew_lt : wNew < n + gs'.length := by
        dsimp only [wNew, gs']; rw [appendDag_length]; unfold remapWire
        split_ifs with hlt
        · simp [inId]; omega
        · have := Cr.wf_out; omega
      refine ⟨gs', fun i => if h : i.val < r then ws ⟨i.val, h⟩ else wNew, hwf', hlen', ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs with hi
        · exact lt_of_lt_of_le (hwlt ⟨i.val, hi⟩) (by dsimp [gs']; rw [appendDag_length]; omega)
        · exact hwNew_lt
      · intro x i
        dsimp only
        split_ifs with hi
        · rw [evalWire_appendDag_old x inId gs Cr.gates (hwlt ⟨i.val, hi⟩), hev x ⟨i.val, hi⟩]
        · have hi_eq : i.val = r := by omega
          have h := evalWire_appendDag x inId gs Cr.gates Cr.wf_gates hin Cr.out Cr.wf_out
          have harg : (fun j : Fin n => evalWire x gs (inId j)) = x :=
            funext fun j => evalWire_input x gs j
          rw [harg] at h
          have hb_eq : (⟨i.val, by omega⟩ : Fin M) = ⟨r, by omega⟩ := Fin.ext hi_eq
          rw [hb_eq]
          exact h
  obtain ⟨gs0, ws, hwf0, hlen0, hwlt0, hev0⟩ := hsub M le_rfl
  -- Step 2: Add constant `false` and `true` wires, then run `M` DP rows of width `M`.
  let wFalse := n + gs0.length
  let gs1 := BoolGate.const false :: gs0
  let wTrue := n + gs1.length
  let gs2 := BoolGate.const true :: gs1
  have hwf2 : DagWF n gs2 := ⟨trivial, ⟨trivial, hwf0⟩⟩
  have hlen2 : gs2.length = gs0.length + 2 := by simp [gs2, gs1]
  have hdp : ∀ m (hm : m ≤ M),
      ∃ (gs : List BoolGate) (row : ℕ → ℕ),
        DagWF n gs ∧
        gs.length = gs2.length + 2 * m * M ∧
        (∀ s ≤ M, row s < n + gs.length) ∧
        (∀ x i, evalWire x gs (ws i) = (b i).eval x) ∧
        (∀ x : Fin n → Bool, evalWire x gs wTrue = true) ∧
        (∀ x s, s ≤ M →
          evalWire x gs (row s) =
            decide (s ≤ (Finset.univ.filter fun i : Fin M => i.val < m ∧ (b i).eval x = true).card)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨gs2, fun s => if s = 0 then wTrue else wFalse, hwf2, by simp, ?_, ?_, ?_, ?_⟩
      · intro s _
        dsimp only
        split_ifs
        · dsimp only [wTrue, gs2]; simp only [List.length_cons]; omega
        · dsimp only [wFalse, gs2, gs1]; simp only [List.length_cons]; omega
      · intro x i
        rw [evalWire_cons_of_lt _ _ _ (lt_of_lt_of_le (hwlt0 i) (by dsimp only [gs1]; simp only [List.length_cons]; omega)),
            evalWire_cons_of_lt _ _ _ (hwlt0 i), hev0 x i]
      · intro x; simp [gs2, wTrue, evalWire, evalGate]
      · intro x s _
        dsimp only
        split_ifs with hs0
        · subst hs0; simp [gs2, wTrue, evalWire, evalGate]
        · rw [evalWire_cons_of_lt _ _ _ (by dsimp only [wFalse, gs1]; simp only [List.length_cons]; omega)]
          simp [gs1, wFalse, evalWire, evalGate, hs0]
    | succ m ih =>
      intro hm
      obtain ⟨gs, row, hwf, hlen, hrow_lt, hws_ev, htrue_ev, hrow_ev⟩ := ih (by omega)
      let i_m : Fin M := ⟨m, by omega⟩
      have hwBit_lt : ws i_m < n + gs.length :=
        lt_of_lt_of_le (hwlt0 i_m) (by omega)
      have hwTrue_lt : wTrue < n + gs.length := by
        dsimp only [wTrue, gs2] at hlen ⊢; simp only [List.length_cons] at hlen ⊢; omega
      have hspec := buildThresholdRow_spec n (ws i_m) row wTrue M gs hwf hwBit_lt hwTrue_lt hrow_lt
      let res := buildThresholdRow n (ws i_m) row wTrue M gs
      refine ⟨res.1, res.2, hspec.2.1, ?_, hspec.2.2.1, ?_, ?_, ?_⟩
      · rw [hspec.1, hlen]; ring
      · intro x i
        rw [hspec.2.2.2.1 x (ws i) (lt_of_lt_of_le (hwlt0 i) (by omega)), hws_ev x i]
      · intro x
        rw [hspec.2.2.2.1 x wTrue hwTrue_lt, htrue_ev x]
      · intro x s hs
        rw [hspec.2.2.2.2 x s hs, htrue_ev x, hws_ev x i_m, hrow_ev x s hs]
        by_cases hs0 : s = 0
        · subst hs0; simp
        · simp only [hs0, ↓reduceIte, hrow_ev x (s - 1) (by omega)]
          have hcard :
              (Finset.univ.filter fun i : Fin M => i.val < m + 1 ∧ (b i).eval x = true).card =
              (Finset.univ.filter fun i : Fin M => i.val < m ∧ (b i).eval x = true).card +
              if (b i_m).eval x = true then 1 else 0 := by
            by_cases hbm : (b i_m).eval x = true
            · simp only [hbm, ↓reduceIte]
              have hins :
                  (Finset.univ.filter fun i : Fin M => i.val < m + 1 ∧ (b i).eval x = true) =
                  insert i_m (Finset.univ.filter fun i : Fin M => i.val < m ∧ (b i).eval x = true) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff, i_m]
                constructor
                · rintro ⟨hlt, hb⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
                  · exact Or.inr ⟨h1, hb⟩
                  · exact Or.inl h2
                · rintro (heq | ⟨hlt, hb⟩)
                  · exact ⟨by omega, by have : i = i_m := Fin.ext heq; rw [this]; exact hbm⟩
                  · exact ⟨by omega, hb⟩
              rw [hins, Finset.card_insert_of_notMem (by simp [i_m])]
            · simp only [ite_eq_right hbm, add_zero]
              congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hlt, hb⟩
                refine ⟨?_, hb⟩
                have hne : i.val ≠ m := fun heq => hbm (by have : i = i_m := Fin.ext heq; rwa [← this])
                omega
              · rintro ⟨hlt, hb⟩; exact ⟨by omega, hb⟩
          rw [hcard]
          cases hbm : (b i_m).eval x
          · simp
          · simp only [↓reduceIte, Bool.true_and]
            refine Bool.eq_iff_iff.mpr ?_
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            omega
  obtain ⟨gsF, rowF, hwfF, hlenF, hrowF_lt, _, _, hrowF_ev⟩ := hdp M le_rfl
  by_cases hτ : τ ≤ M
  · refine ⟨⟨gsF, rowF τ, hwfF, hrowF_lt τ hτ⟩, fun x => ?_, ?_⟩
    · rw [BoolCircuit.eval, hrowF_ev x τ hτ]
      have hfilt : (Finset.univ.filter fun i : Fin M => i.val < M ∧ (b i).eval x = true) =
          (Finset.univ.filter fun i : Fin M => (b i).eval x = true) := by
        ext i; simp
      rw [hfilt]
    · simp only [BoolCircuit.size, hlenF, hlen2, hlen0, sq]
      ring_nf; exact le_rfl
  · -- When `τ > M`, the threshold predicate is identically `false` (size 1).
    refine ⟨BoolCircuit.constFalse n, fun x => ?_, by simp only [BoolCircuit.size, BoolCircuit.constFalse, List.length_singleton]; omega⟩
    rw [BoolCircuit.eval_constFalse]
    have hcard_le : (Finset.univ.filter fun m : Fin M => (b m).eval x = true).card ≤ M :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)
    have hnot : ¬ τ ≤ (Finset.univ.filter fun m : Fin M => (b m).eval x = true).card := by omega
    simp [hnot]

open Classical in
/-- Minimum Boolean gate count needed to compute `f : (Fin n → Bool) → Bool` by a straight-line
`BoolCircuit n`. -/
noncomputable def minBoolCircuitSize {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  (Nat.find (show ∃ s : ℕ, ∃ C : BoolCircuit n, C.size = s ∧ ∀ x, C.eval x = f x from
    let ⟨C, hC⟩ := exists_boolCircuit f; ⟨C.size, C, rfl, hC⟩) : ℝ)

lemma minBoolCircuitSize_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 ≤ minBoolCircuitSize f := by
  unfold minBoolCircuitSize; exact Nat.cast_nonneg _

lemma minBoolCircuitSize_le {n : ℕ} {f : (Fin n → Bool) → Bool} (C : BoolCircuit n)
    (hC : ∀ x, C.eval x = f x) :
    minBoolCircuitSize f ≤ (C.size : ℝ) := by
  classical
  unfold minBoolCircuitSize
  exact_mod_cast Nat.find_min'
    (show ∃ s : ℕ, ∃ C' : BoolCircuit n, C'.size = s ∧ ∀ x, C'.eval x = f x from
      ⟨C.size, C, rfl, hC⟩)
    ⟨C, rfl, hC⟩

open Classical in
/-- **Concrete Non-Uniform Boolean Circuit Cost Model** (`boolCircuitCostModel`):
instantiates `CircuitCostModel` on bitstring alphabets `Y κ = Fin (ℓ κ) → Bool` using exact
minimum gate count over `{const, not, and, or, xor}` straight-line DAGs (`c = 2`, `d_thr = 2`). -/
noncomputable def boolCircuitCostModel (ℓ : ℕ → ℕ) :
    CircuitCostModel (fun κ => Fin (ℓ κ) → Bool) where
  size _ f := minBoolCircuitSize f
  c := 2
  hc := by norm_num
  d_thr := 2
  size_nonneg _ f := minBoolCircuitSize_nonneg f
  size_false_le κ := by
    have h1 : minBoolCircuitSize (fun _ : Fin (ℓ κ) → Bool => false) ≤
        ((BoolCircuit.constFalse (ℓ κ)).size : ℝ) :=
      minBoolCircuitSize_le (BoolCircuit.constFalse (ℓ κ)) (BoolCircuit.eval_constFalse (ℓ κ))
    simp only [BoolCircuit.size, BoolCircuit.constFalse, List.length_singleton, Nat.cast_one] at h1
    linarith
  size_threshold_le κ M b τ := by
    have hspec : ∀ m : Fin M, ∃ C : BoolCircuit (ℓ κ),
        (C.size : ℝ) = minBoolCircuitSize (b m) ∧ ∀ x, C.eval x = b m x := fun m => by
      obtain ⟨C, hsz, hev⟩ := Nat.find_spec
        (show ∃ s : ℕ, ∃ C : BoolCircuit (ℓ κ), C.size = s ∧ ∀ x, C.eval x = b m x from
          let ⟨C, hC⟩ := exists_boolCircuit (b m); ⟨C.size, C, rfl, hC⟩)
      exact ⟨C, by unfold minBoolCircuitSize; exact_mod_cast hsz, hev⟩
    choose circ hcirc_size hcirc_eval using hspec
    obtain ⟨Cthr, hCthr_eval, hCthr_size⟩ := exists_boolCircuit_threshold circ τ
    have hEval : ∀ x, Cthr.eval x =
        decide (τ ≤ (Finset.univ.filter fun m : Fin M => b m x = true).card) := fun x => by
      rw [hCthr_eval x]
      congr 1; congr 1; congr 1
      refine Finset.filter_congr fun m _ => by simp [hcirc_eval m x]
    have hle := minBoolCircuitSize_le Cthr hEval
    have hsz : (Cthr.size : ℝ) ≤ (∑ m : Fin M, ((circ m).size : ℝ)) + 2 * (M : ℝ) ^ 2 + 2 := by
      exact_mod_cast hCthr_size
    have hsum_eq : ∑ m : Fin M, ((circ m).size : ℝ) = ∑ m : Fin M, minBoolCircuitSize (b m) :=
      Finset.sum_congr rfl fun m _ => hcirc_size m
    have hsum_nn : 0 ≤ ∑ m : Fin M, minBoolCircuitSize (b m) :=
      Finset.sum_nonneg fun m _ => minBoolCircuitSize_nonneg (b m)
    rw [hsum_eq] at hsz
    linarith

/-- Split a flat bit index `idx : Fin (a * ℓ)` into round index `Fin a` and bit offset `Fin ℓ`. -/
def splitFlatIdx {a ℓ : ℕ} (idx : Fin (a * ℓ)) : Fin a × Fin ℓ :=
  let hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun h0 => by
    have h := idx.isLt
    simp [h0] at h
  (⟨idx.val / ℓ, Nat.div_lt_of_lt_mul (Nat.mul_comm a ℓ ▸ idx.isLt)⟩,
   ⟨idx.val % ℓ, Nat.mod_lt idx.val hℓ⟩)

/-- Sequential execution of `m` multi-output Boolean suffix circuits `M 0, …, M (m - 1)` starting
from prefix `y_lt : Fin j → Fin ℓ → Bool` and round-`j` bitstring `y : Fin ℓ → Bool`. -/
def evalBoolSuffix {ℓ j d : ℕ}
    (M : ∀ i : Fin d, MultiBoolCircuit ((j + 1 + i.val) * ℓ) ℓ)
    (y_lt : Fin j → Fin ℓ → Bool) (y : Fin ℓ → Bool) :
    ∀ (m : ℕ), m ≤ d → Fin (j + 1 + m) → Fin ℓ → Bool
  | 0, _ => Fin.snoc (α := fun _ => Fin ℓ → Bool) y_lt y
  | m + 1, hm =>
      let prev := evalBoolSuffix M y_lt y m (by omega)
      let flat : Fin ((j + 1 + m) * ℓ) → Bool := fun idx =>
        let p := splitFlatIdx idx
        prev p.1 p.2
      Fin.snoc (α := fun _ => Fin ℓ → Bool) prev ((M ⟨m, by omega⟩).eval flat)

/-- **Concrete Flat Suffix Composition Bound on `BoolCircuit`**:
composing `d` multi-output straight-line suffix mechanism circuits `M_r` (with `ℓ`-bit outputs)
sequentially into a single-output transcript distinguisher `D : BoolCircuit (k * ℓ)` while
hardcoding the prefix `y_{<j}` and fixed coins produces a flat `BoolCircuit ℓ` with **zero nesting**
and total gate count at most `2 + (∑ i : Fin d, (M i).size) + D.size`. -/
theorem boolCircuit_suffixCompose_size_le {ℓ k j d : ℕ} (hk : j + 1 + d = k)
    (M : ∀ i : Fin d, MultiBoolCircuit ((j + 1 + i.val) * ℓ) ℓ)
    (D : BoolCircuit (k * ℓ))
    (y_lt : Fin j → Fin ℓ → Bool) :
    ∃ C : BoolCircuit ℓ,
      C.size ≤ 2 + (∑ i : Fin d, (M i).size) + D.size ∧
      ∀ y : Fin ℓ → Bool,
        C.eval y = D.eval (fun idx =>
          let p := splitFlatIdx (idx.cast (by rw [hk]))
          evalBoolSuffix M y_lt y d le_rfl p.1 p.2) := by
  let gsInit : List BoolGate := [BoolGate.const true, BoolGate.const false]
  have hwfInit : DagWF ℓ gsInit := ⟨trivial, ⟨trivial, trivial⟩⟩
  have hstep : ∀ (m : ℕ) (hm : m ≤ d),
      ∃ (gs : List BoolGate) (wires : Fin (j + 1 + m) → Fin ℓ → ℕ),
        DagWF ℓ gs ∧
        gs.length = 2 + ∑ i : Fin m, (M ⟨i.val, by omega⟩).size ∧
        (∀ r b, wires r b < ℓ + gs.length) ∧
        (∀ y r b, evalWire y gs (wires r b) = evalBoolSuffix M y_lt y m hm r b) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨gsInit, fun r b =>
        if hr : r.val < j then (if y_lt ⟨r.val, hr⟩ b then ℓ + 1 else ℓ) else b.val,
        hwfInit, by simp [gsInit], ?_, ?_⟩
      · intro r b
        dsimp only
        split_ifs <;> [simp [gsInit]; simp [gsInit]; omega]
      · intro y r b
        dsimp only [evalBoolSuffix]
        split_ifs with hr hbit
        · have hsnoc : Fin.snoc (α := fun _ => Fin ℓ → Bool) y_lt y r b = y_lt ⟨r.val, hr⟩ b := by
            conv_lhs => rw [show r = (⟨r.val, hr⟩ : Fin j).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
          simp [gsInit, evalWire, evalGate, hbit, hsnoc]
        · have hsnoc : Fin.snoc (α := fun _ => Fin ℓ → Bool) y_lt y r b = y_lt ⟨r.val, hr⟩ b := by
            conv_lhs => rw [show r = (⟨r.val, hr⟩ : Fin j).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
          have hbf : y_lt ⟨r.val, hr⟩ b = false := Bool.eq_false_iff.mpr hbit
          simp [gsInit, evalWire, evalGate, hbf, hsnoc]
        · have hlast : r = Fin.last j := Fin.ext (by simp only [Fin.val_last]; have := r.isLt; omega)
          rw [hlast, Fin.snoc_last]
          rw [evalWire_cons_of_lt _ _ _ (Nat.lt_succ_of_lt b.isLt),
              evalWire_cons_of_lt _ _ _ b.isLt]
          simp [evalWire]
    | succ m ih =>
      intro hm
      obtain ⟨gs, wires, hwf, hlen, hwlt, hev⟩ := ih (by omega)
      let Mm := M ⟨m, by omega⟩
      let inMap : Fin ((j + 1 + m) * ℓ) → ℕ := fun idx =>
        let p := splitFlatIdx idx
        wires p.1 p.2
      have hin : ∀ idx, inMap idx < ℓ + gs.length := fun idx => hwlt _ _
      let gs' := appendDag ℓ ((j + 1 + m) * ℓ) inMap gs Mm.gates
      have hwf' : DagWF ℓ gs' := appendDag_wf _ _ inMap gs Mm.gates hwf Mm.wf_gates hin
      have hlen' : gs'.length = 2 + ∑ i : Fin (m + 1), (M ⟨i.val, by omega⟩).size := by
        rw [Fin.sum_univ_castSucc]
        dsimp only [gs', Mm]; rw [appendDag_length, hlen]; simp [MultiBoolCircuit.size]; omega
      let wires' : Fin (j + 1 + (m + 1)) → Fin ℓ → ℕ := fun r b =>
        if hr : r.val < j + 1 + m then wires ⟨r.val, hr⟩ b
        else remapWire ((j + 1 + m) * ℓ) (ℓ + gs.length) inMap (Mm.outs b)
      refine ⟨gs', wires', hwf', hlen', ?_, ?_⟩
      · intro r b
        dsimp only [wires']
        split_ifs with hr
        · exact lt_of_lt_of_le (hwlt _ _) (by dsimp [gs']; rw [appendDag_length]; omega)
        · dsimp only [gs']; rw [appendDag_length]; unfold remapWire
          split_ifs with hlt
          · exact lt_of_lt_of_le (hin ⟨Mm.outs b, hlt⟩) (by omega)
          · have hwo : Mm.outs b < (j + 1 + m) * ℓ + Mm.gates.length := Mm.wf_outs b
            omega
      · intro y r b
        dsimp only [wires', evalBoolSuffix]
        split_ifs with hr
        · rw [evalWire_appendDag_old y inMap gs Mm.gates (hwlt _ _), hev y ⟨r.val, hr⟩ b]
          have hr_eq : r = (⟨r.val, hr⟩ : Fin (j + 1 + m)).castSucc := Fin.ext rfl
          conv_rhs => rw [hr_eq, Fin.snoc_castSucc]
        · have hlast : r = Fin.last (j + 1 + m) :=
            Fin.ext (by simp only [Fin.val_last]; have := r.isLt; omega)
          rw [hlast]
          have hsn :
              Fin.snoc (α := fun _ => Fin ℓ → Bool) (evalBoolSuffix M y_lt y m (by omega))
                ((M ⟨m, by omega⟩).eval fun idx =>
                  evalBoolSuffix M y_lt y m (by omega) (splitFlatIdx idx).1 (splitFlatIdx idx).2)
                (Fin.last (j + 1 + m)) =
              (M ⟨m, by omega⟩).eval fun idx =>
                evalBoolSuffix M y_lt y m (by omega) (splitFlatIdx idx).1 (splitFlatIdx idx).2 :=
            @Fin.snoc_last (j + 1 + m) (fun _ => Fin ℓ → Bool) _ _
          rw [congrFun hsn b]
          have h := evalWire_appendDag y inMap gs Mm.gates Mm.wf_gates hin (Mm.outs b) (Mm.wf_outs b)
          rw [h]
          unfold MultiBoolCircuit.eval
          congr 1; funext idx
          exact hev y _ _
  obtain ⟨gs, wires, hwf, hlen, hwlt, hev⟩ := hstep d le_rfl
  let inD : Fin (k * ℓ) → ℕ := fun idx =>
    let p := splitFlatIdx (idx.cast (by rw [hk]))
    wires p.1 p.2
  have hinD : ∀ idx, inD idx < ℓ + gs.length := fun idx => hwlt _ _
  let gsF := appendDag ℓ (k * ℓ) inD gs D.gates
  let outF := remapWire (k * ℓ) (ℓ + gs.length) inD D.out
  have hwfF : DagWF ℓ gsF := appendDag_wf _ _ inD gs D.gates hwf D.wf_gates hinD
  have houtF : outF < ℓ + gsF.length := by
    dsimp only [outF, gsF]; rw [appendDag_length]; unfold remapWire
    split_ifs with hlt
    · exact lt_of_lt_of_le (hinD ⟨D.out, hlt⟩) (by omega)
    · have := D.wf_out; omega
  refine ⟨⟨gsF, outF, hwfF, houtF⟩, ?_, fun y => ?_⟩
  · have hsum_eq : (∑ i : Fin d, (M ⟨i.val, i.isLt⟩).size) = ∑ i : Fin d, (M i).size := rfl
    simp only [BoolCircuit.size, gsF, appendDag_length, hlen, hsum_eq]; omega
  · have h := evalWire_appendDag y inD gs D.gates D.wf_gates hinD D.out D.wf_out
    rw [BoolCircuit.eval, h]
    unfold BoolCircuit.eval
    congr 1; funext idx
    exact hev y _ _

/-! #### End-to-End Concrete Boolean-Circuit Theorem 1, Corollary 1 (GDP) & `(ε, δ)` Corollary -/

/-- Flatten an `a`-round transcript of `ℓ`-bit strings into a single `a * ℓ`-bit vector. -/
def flattenTranscript {a ℓ : ℕ} (z : Fin a → Fin ℓ → Bool) : Fin (a * ℓ) → Bool :=
  fun idx => z (splitFlatIdx idx).1 (splitFlatIdx idx).2

/-- Negate the output wire of a `BoolCircuit` using a single `NOT` gate. -/
def BoolCircuit.bnot {n : ℕ} (C : BoolCircuit n) : BoolCircuit n :=
  ⟨.not C.out :: C.gates, n + C.gates.length, ⟨C.wf_out, C.wf_gates⟩, by simp⟩

lemma BoolCircuit.eval_bnot {n : ℕ} (C : BoolCircuit n) (x : Fin n → Bool) :
    C.bnot.eval x = !C.eval x := by
  simp [BoolCircuit.bnot, BoolCircuit.eval, evalWire, evalGate]

lemma BoolCircuit.size_bnot {n : ℕ} (C : BoolCircuit n) : C.bnot.size = C.size + 1 := by
  simp [BoolCircuit.bnot, BoolCircuit.size]

/-- Genuine `O_poly` on bitstring transcripts: randomized families of non-uniform `BoolCircuit`s
(with coins hard-wired per coin outcome `ω` and a uniform polynomial gate-count bound `S κ`)
acting on the flattened `k κ * ℓ κ`-bit transcript. -/
def RandPolyBoolCircuits (k ℓ : ℕ → ℕ) :
    Set (∀ κ, BinaryObserver (Fin (k κ) → Fin (ℓ κ) → Bool)) :=
  {D | ∃ (Ω : ℕ → Type) (_ : ∀ κ, MeasurableSpace (Ω κ)) (μ : ∀ κ, Measure (Ω κ))
      (_ : ∀ κ, IsProbabilityMeasure (μ κ)) (C : ∀ κ, Ω κ → BoolCircuit (k κ * ℓ κ)) (S : ℕ → ℝ),
      (∀ κ z, Measurable fun ω => (C κ ω).eval (flattenTranscript z)) ∧
      (∀ κ z, (D κ).acceptProb z = ∫ ω, boolToReal ((C κ ω).eval (flattenTranscript z)) ∂(μ κ)) ∧
      (∀ κ, 0 ≤ S κ) ∧ IsPolyBounded S ∧ ∀ κ ω, ((C κ ω).size : ℝ) ≤ S κ}

/-- Concrete PPT suffix mechanism samplers for rounds `r + 1` (`M₂, …, M_k`): each round `r + 1` of
`Q` is sampled by an `ℓ κ`-bit-output `MultiBoolCircuit` per coin outcome `ω`, with its own
per-round gate-count bound `S κ r`. Round `0` (`M₁`) is completely unrestricted. -/
structure BoolCircuitSuffixSamplers (ℓ : ℕ → ℕ)
    (Q : ∀ κ (r : ℕ), (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)) where
  Ω : ℕ → ℕ → Type
  instM : ∀ κ r, MeasurableSpace (Ω κ r)
  μ : ∀ κ r, Measure (Ω κ r)
  instP : ∀ κ r, IsProbabilityMeasure (μ κ r)
  C : ∀ κ r, Ω κ r → MultiBoolCircuit ((r + 1) * ℓ κ) (ℓ κ)
  meas : ∀ κ r z, Measurable fun ω => (C κ r ω).eval (flattenTranscript z)
  law : ∀ κ r z,
    (μ κ r).map (fun ω => (C κ r ω).eval (flattenTranscript z)) = (Q κ (r + 1) z).toMeasure
  S : ℕ → ℕ → ℝ
  S_nonneg : ∀ κ r, 0 ≤ S κ r
  size_le : ∀ κ r ω, ((C κ r ω).size : ℝ) ≤ S κ r

/-- Forget the circuit gate bounds to obtain an abstract `SuffixMechanismSamplers`. -/
def BoolCircuitSuffixSamplers.toSuffixSamplers {ℓ : ℕ → ℕ}
    {Q : ∀ κ (r : ℕ), (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)}
    (cs : BoolCircuitSuffixSamplers ℓ Q) :
    SuffixMechanismSamplers (fun κ => Fin (ℓ κ) → Bool) Q where
  Ω := cs.Ω
  instM := cs.instM
  μ := cs.μ
  instP := cs.instP
  sample κ r z ω := (cs.C κ r ω).eval (flattenTranscript z)
  measurable_sample := cs.meas
  law_sample := cs.law

/-- Input-arity cast for a multi-output Boolean circuit. -/
def MultiBoolCircuit.castInput {n n' m : ℕ} (h : n = n') (C : MultiBoolCircuit n m) :
    MultiBoolCircuit n' m := h ▸ C

lemma MultiBoolCircuit.castInput_size {n n' m : ℕ} (h : n = n') (C : MultiBoolCircuit n m) :
    (MultiBoolCircuit.castInput h C).size = C.size := by
  subst h; rfl

lemma MultiBoolCircuit.castInput_eval_flat {a a' l m : ℕ} (h : a = a')
    (C : MultiBoolCircuit (a * l) m) (z : Fin a' → Fin l → Bool) :
    (MultiBoolCircuit.castInput (by rw [h]) C : MultiBoolCircuit (a' * l) m).eval
        (flattenTranscript z) =
      C.eval (flattenTranscript (z ∘ Fin.cast h)) := by
  subst h; rfl

/-- The abstract `runSuffix` of `cs.toSuffixSamplers` coincides identically with concrete
`evalBoolSuffix`. -/
lemma BoolCircuitSuffixSamplers.runSuffix_eq_evalBoolSuffix
    {ℓ : ℕ → ℕ} {Q : ∀ κ (r : ℕ), (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool)}
    (cs : BoolCircuitSuffixSamplers ℓ Q) (κ j d : ℕ)
    (y_lt : Fin j → Fin (ℓ κ) → Bool) (y : Fin (ℓ κ) → Bool)
    (ω : ∀ i : Fin d, cs.Ω κ (j + i.val)) : ∀ m (hm : m ≤ d),
    cs.toSuffixSamplers.runSuffix κ j m (Fin.snoc (α := fun _ => Fin (ℓ κ) → Bool) y_lt y)
      (fun i => ω ⟨i.val, by omega⟩) =
    evalBoolSuffix
      (fun i : Fin d =>
        MultiBoolCircuit.castInput (by rw [Nat.add_right_comm]) (cs.C κ (j + i.val) (ω i)))
      y_lt y m hm
  | 0, _ => rfl
  | m + 1, hm => by
    have ih := cs.runSuffix_eq_evalBoolSuffix κ j d y_lt y ω m (by omega)
    have ih' : cs.toSuffixSamplers.runSuffix κ j m
        (Fin.snoc (α := fun _ => Fin (ℓ κ) → Bool) y_lt y)
        (fun i => (fun i : Fin (m + 1) => ω ⟨i.val, by omega⟩) i.castSucc) = _ := ih
    simp only [SuffixMechanismSamplers.runSuffix, evalBoolSuffix]
    rw [ih']
    congr 1
    exact (MultiBoolCircuit.castInput_eval_flat (Nat.add_right_comm j m 1)
      (cs.C κ (j + m) (ω ⟨m, by omega⟩)) _).symm

/-- **Theorem 1 (Concrete End-to-End Boolean Circuits)**:
Assumes ONLY *individual* polynomial gate-count bounds on the transcript distinguisher
`D ∈ RandPolyBoolCircuits k ℓ` and on the suffix mechanism samplers
`cs : BoolCircuitSuffixSamplers ℓ Q` (`∑_{r < k(κ) - 1} cs.S κ r = poly(κ)`), with NO hypothesis
on any composed or thresholded circuit. Automatically derives:
1. Complement closure of `RandPolyBoolCircuits k ℓ` (via one `NOT` gate `BoolCircuit.bnot`);
2. The flat zero-nesting single-run suffix-composition bound (via `boolCircuit_suffixCompose_size_le`);
3. The `M(κ)`-fold parallel threshold closure (via `boolCircuitCostModel` and
   `exists_boolCircuit_threshold`);
concluding exact computational `(f₁ ⊗ ⋯ ⊗ f_{k(κ)})`-`IND-CDP` (`CompFDP`). -/
theorem boolCircuit_poly_round_comp_fdp_composition
    (ℓ k : ℕ → ℕ) (hk_poly : IsPolyBounded (fun κ => (k κ : ℝ)))
    (P Q : ∀ κ (r : ℕ), (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool))
    (cs : BoolCircuitSuffixSamplers ℓ Q)
    (hS_poly : IsPolyBounded (fun κ => ∑ r ∈ Finset.range (k κ - 1), cs.S κ r))
    (fs : ℕ → ℕ → ℝ → ℝ) (hfs : ∀ κ j, IsContinuousTradeoff (fs κ j))
    (hpoly_mod : HasPolyLogInvModulus k fs)
    (hround_priv : ∀ C ∈ PolySizeCircuits (boolCircuitCostModel ℓ),
      ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
        ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Fin (ℓ κ) → Bool),
          fs κ j.val (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤
            1 - pmfBoolProb (Q κ j.val y_lt) (C κ)) :
    CompFDP (RandPolyBoolCircuits k ℓ)
      (fun κ => (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
      (fun κ => tensorTradeoff (k κ) (fun j => fs κ j) (fun j => hfs κ j)) := by
  have hSsum : IsPolyBounded (fun κ => 2 + ∑ r ∈ Finset.range (k κ - 1), cs.S κ r) := by
    obtain ⟨C, d, hC, h⟩ := hS_poly
    refine ⟨2 + C, d, by positivity, fun κ => ?_⟩
    have : (1 : ℝ) ≤ ((κ : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)])
    nlinarith [h κ]
  refine poly_round_comp_fdp_composition (fun κ => Fin (ℓ κ) → Bool) (boolCircuitCostModel ℓ)
    k hk_poly P Q cs.toSuffixSamplers
    (fun κ => 2 + ∑ r ∈ Finset.range (k κ - 1), cs.S κ r)
    (fun κ => add_nonneg zero_le_two (Finset.sum_nonneg fun r _ => cs.S_nonneg κ r))
    hSsum fs hfs hpoly_mod (RandPolyBoolCircuits k ℓ) ?_ ?_ hround_priv
  · rintro D ⟨Ω, iM, μ, iP, C, S, hm, hD, h0, hp, hsz⟩
    refine ⟨Ω, iM, μ, iP, fun κ ω => (C κ ω).bnot, fun κ => S κ + 1, fun κ z => ?_, fun κ z => ?_,
      fun κ => by linarith [h0 κ], ?_, fun κ ω => ?_⟩
    · simp only [BoolCircuit.eval_bnot]; exact Measurable.of_discrete.comp (hm κ z)
    · have hint : Integrable (fun ω => boolToReal ((C κ ω).eval (flattenTranscript z))) (μ κ) :=
        Integrable.of_bound (measurable_boolToReal.comp (hm κ z)).aestronglyMeasurable 1
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (boolToReal_mem_Icc _).1]
            exact (boolToReal_mem_Icc _).2)
      have hflip : ∀ ω, boolToReal ((C κ ω).bnot.eval (flattenTranscript z)) =
          1 - boolToReal ((C κ ω).eval (flattenTranscript z)) := by
        intro ω; rw [BoolCircuit.eval_bnot]
        cases (C κ ω).eval (flattenTranscript z) <;> simp [boolToReal]
      simp only [hflip, BinaryObserver.compl, hD]
      rw [integral_sub (integrable_const _) hint]; simp
    · obtain ⟨c, d, hc, h⟩ := hp
      refine ⟨c + 1, d, by positivity, fun κ => ?_⟩
      have : (1 : ℝ) ≤ ((κ : ℝ) + 1) ^ d :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)])
      linarith [h κ]
    · rw [BoolCircuit.size_bnot]; push_cast; linarith [hsz κ ω]
  · rintro D ⟨Ω, iM, μ, iP, C, S, hm, hD, h0, hp, hsz⟩
    refine ⟨Ω, iM, μ, iP, fun κ z ω => (C κ ω).eval (flattenTranscript z), S, hm, hD, h0, hp,
      fun κ j y_lt ω => ?_⟩
    obtain ⟨G, hGs, hGe⟩ := boolCircuit_suffixCompose_size_le (ℓ := ℓ κ) (k := k κ) (j := j.val)
      (d := k κ - (j.val + 1)) (by omega)
      (fun i => MultiBoolCircuit.castInput (by rw [Nat.add_right_comm])
        (cs.C κ (j.val + i.val) (ω.1 i)))
      (C κ ω.2) y_lt
    have hle : minBoolCircuitSize
        (fun y => realSuffixCircuit cs.toSuffixSamplers
          (fun κ z ω => (C κ ω).eval (flattenTranscript z)) κ j y_lt y ω) ≤ G.size := by
      refine minBoolCircuitSize_le G fun y => ?_
      rw [hGe y]
      have hr := cs.runSuffix_eq_evalBoolSuffix κ j.val (k κ - (j.val + 1)) y_lt y ω.1 _ le_rfl
      simp only [realSuffixCircuit]
      congr 1
      funext idx
      simp only [flattenTranscript, Function.comp]
      rw [← hr]
      congr 1
    refine hle.trans ?_
    have h1 : (G.size : ℝ) ≤
        2 + (∑ i : Fin (k κ - (j.val + 1)), ((cs.C κ (j.val + i.val) (ω.1 i)).size : ℝ)) +
          (C κ ω.2).size := by
      have := hGs
      simp only [MultiBoolCircuit.castInput_size] at this
      exact_mod_cast this
    have h2 : (∑ i : Fin (k κ - (j.val + 1)), ((cs.C κ (j.val + i.val) (ω.1 i)).size : ℝ)) ≤
        ∑ r ∈ Finset.range (k κ - 1), cs.S κ r := by
      calc _ ≤ ∑ i : Fin (k κ - (j.val + 1)), cs.S κ (j.val + i.val) :=
              Finset.sum_le_sum fun i _ => cs.size_le _ _ _
        _ = ∑ i ∈ Finset.range (k κ - (j.val + 1)), cs.S κ (j.val + i) :=
              Fin.sum_univ_eq_sum_range (fun i => cs.S κ (j.val + i)) _
        _ = ∑ r ∈ Finset.Ico j.val (k κ - 1), cs.S κ r := by
              rw [Finset.sum_Ico_eq_sum_range]; congr 2; omega
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
              simp only [Finset.mem_Ico, Finset.mem_range] at *; omega)
              fun r _ _ => cs.S_nonneg κ r
    have := hsz κ ω.2
    linarith

/-- Joint satisfiability sanity check for `boolCircuit_poly_round_comp_fdp_composition`:
every unconditionally `f`-private adaptive mechanism satisfies the per-round privacy hypothesis
against `PolySizeCircuits (boolCircuitCostModel ℓ)` with `ν ≡ 0`. -/
theorem boolCircuit_hround_of_unconditional (ℓ k : ℕ → ℕ)
    (P Q : ∀ κ (r : ℕ), (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool))
    (fs : ℕ → ℕ → ℝ → ℝ)
    (h : ∀ κ (j : Fin (k κ)) (z : Fin j.val → Fin (ℓ κ) → Bool) (C : (Fin (ℓ κ) → Bool) → Bool),
      fs κ j.val (pmfBoolProb (P κ j.val z) C) ≤ 1 - pmfBoolProb (Q κ j.val z) C) :
    ∀ C ∈ PolySizeCircuits (boolCircuitCostModel ℓ),
      ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
        ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Fin (ℓ κ) → Bool),
          fs κ j.val (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤
            1 - pmfBoolProb (Q κ j.val y_lt) (C κ) :=
  fun C _ => ⟨fun _ => 0, fun _ => le_rfl, fun _ => ⟨0, fun _ _ => by positivity⟩,
    fun κ j z => by simpa using h κ j z (C κ)⟩

/-- **Corollary 1 (Concrete End-to-End Boolean Circuits, Heterogeneous GDP)**:
`k(κ) = poly(κ)` adaptive rounds with poly-size suffix circuits `cs` and per-round
`G_{μ_{κ,j}}`-privacy (`0 ≤ μ_{κ,j} ≤ M_μ(κ) = poly(κ)`) satisfy exact computational
`G_{√(∑_j μ_{κ,j}²)}`-`IND-CDP` against `RandPolyBoolCircuits k ℓ`. -/
theorem boolCircuit_poly_round_comp_gdp_composition
    (ℓ k : ℕ → ℕ) (hk_poly : IsPolyBounded (fun κ => (k κ : ℝ)))
    (P Q : ∀ κ (r : ℕ), (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool))
    (cs : BoolCircuitSuffixSamplers ℓ Q)
    (hS_poly : IsPolyBounded (fun κ => ∑ r ∈ Finset.range (k κ - 1), cs.S κ r))
    (μ : ℕ → ℕ → ℝ) (hμ0 : ∀ κ (j : Fin (k κ)), 0 ≤ μ κ j.val)
    {M_μ : ℕ → ℝ} (hM_μ0 : ∀ κ, 0 ≤ M_μ κ) (hM_μ_poly : IsPolyBounded M_μ)
    (hμ_le : ∀ κ (j : Fin (k κ)), μ κ j.val ≤ M_μ κ)
    (hround_priv : ∀ C ∈ PolySizeCircuits (boolCircuitCostModel ℓ),
      ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
        ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Fin (ℓ κ) → Bool),
          gaussianTradeoff (μ κ j.val) (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤
            1 - pmfBoolProb (Q κ j.val y_lt) (C κ)) :
    CompFDP (RandPolyBoolCircuits k ℓ)
      (fun κ => (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
      (fun κ => gaussianTradeoff (Real.sqrt (∑ j : Fin (k κ), (μ κ j.val) ^ 2))) := by
  have hmod := hasPolyLogInvModulus_gaussian k μ hμ0 hM_μ0 hM_μ_poly hμ_le
  have hmain := boolCircuit_poly_round_comp_fdp_composition ℓ k hk_poly P Q cs hS_poly
    (fun κ j => gaussianTradeoff (μ κ j))
    (fun κ j => isContinuousTradeoff_gaussianTradeoff (μ κ j)) hmod hround_priv
  intro D hD
  obtain ⟨ν, hν0, hνn, hbound⟩ := hmain D hD
  refine ⟨ν, hν0, hνn, fun κ α hα => ?_⟩
  have hten := tensorTradeoff_gaussian (fun j : Fin (k κ) => μ κ j.val) (hμ0 κ) α hα
  dsimp only
  rw [← hten]
  exact hbound κ α hα

/-- **Corollary 1 (Concrete End-to-End Boolean Circuits, Homogeneous `√k` GDP)**:
`k(κ) = poly(κ)` adaptive rounds with poly-size suffix circuits `cs` and per-round
`G_{μ(κ)}`-privacy (`0 ≤ μ(κ) = poly(κ)`) satisfy exact computational
`G_{√k(κ) · μ(κ)}`-`IND-CDP` against `RandPolyBoolCircuits k ℓ`. -/
theorem boolCircuit_poly_round_comp_gdp_const_composition
    (ℓ k : ℕ → ℕ) (hk_poly : IsPolyBounded (fun κ => (k κ : ℝ)))
    (P Q : ∀ κ (r : ℕ), (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool))
    (cs : BoolCircuitSuffixSamplers ℓ Q)
    (hS_poly : IsPolyBounded (fun κ => ∑ r ∈ Finset.range (k κ - 1), cs.S κ r))
    (μ : ℕ → ℝ) (hμ0 : ∀ κ, 0 ≤ μ κ) (hμ_poly : IsPolyBounded μ)
    (hround_priv : ∀ C ∈ PolySizeCircuits (boolCircuitCostModel ℓ),
      ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
        ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Fin (ℓ κ) → Bool),
          gaussianTradeoff (μ κ) (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤
            1 - pmfBoolProb (Q κ j.val y_lt) (C κ)) :
    CompFDP (RandPolyBoolCircuits k ℓ)
      (fun κ => (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
      (fun κ => gaussianTradeoff (Real.sqrt (k κ : ℝ) * μ κ)) := by
  have h := boolCircuit_poly_round_comp_gdp_composition ℓ k hk_poly P Q cs hS_poly
    (fun κ _ => μ κ) (fun κ _ => hμ0 κ) hμ0 hμ_poly (fun _ _ => le_rfl) hround_priv
  intro D hD
  obtain ⟨ν, hν0, hνn, hbound⟩ := h D hD
  refine ⟨ν, hν0, hνn, fun κ α hα => ?_⟩
  have hsq : Real.sqrt (∑ _ : Fin (k κ), (μ κ) ^ 2) = Real.sqrt (k κ : ℝ) * μ κ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (hμ0 κ)]
  dsimp only
  rw [← hsq]
  exact hbound κ α hα

/-- **`(ε, δ)`-Composition Corollary (Concrete End-to-End Boolean Circuits)**:
`k(κ) = poly(κ)` adaptive rounds with poly-size suffix circuits `cs` and per-round
`f_{ε_{κ,j}, δ_{κ,j}}`-privacy (`0 ≤ ε_{κ,j} ≤ E(κ) = poly(κ)`, `0 ≤ δ_{κ,j} ≤ 1`) satisfy exact
computational `(f_{ε_1, δ_1} ⊗ ⋯ ⊗ f_{ε_k, δ_k})`-`IND-CDP` against `RandPolyBoolCircuits k ℓ`. -/
theorem boolCircuit_poly_round_comp_epsDelta_composition
    (ℓ k : ℕ → ℕ) (hk_poly : IsPolyBounded (fun κ => (k κ : ℝ)))
    (P Q : ∀ κ (r : ℕ), (Fin r → Fin (ℓ κ) → Bool) → PMF (Fin (ℓ κ) → Bool))
    (cs : BoolCircuitSuffixSamplers ℓ Q)
    (hS_poly : IsPolyBounded (fun κ => ∑ r ∈ Finset.range (k κ - 1), cs.S κ r))
    (ε δ : ℕ → ℕ → ℝ)
    (hε0 : ∀ κ j, 0 ≤ ε κ j) (hδ0 : ∀ κ j, 0 ≤ δ κ j)
    (hδ1 : ∀ κ (j : Fin (k κ)), δ κ j.val ≤ 1)
    {E : ℕ → ℝ} (hE0 : ∀ κ, 0 ≤ E κ) (hE_poly : IsPolyBounded E)
    (hε_le : ∀ κ (j : Fin (k κ)), ε κ j.val ≤ E κ)
    (hround_priv : ∀ C ∈ PolySizeCircuits (boolCircuitCostModel ℓ),
      ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
        ∀ κ (j : Fin (k κ)) (y_lt : Fin j.val → Fin (ℓ κ) → Bool),
          epsDeltaSymTradeoff (ε κ j.val) (δ κ j.val) (pmfBoolProb (P κ j.val y_lt) (C κ)) - ν κ ≤
            1 - pmfBoolProb (Q κ j.val y_lt) (C κ)) :
    CompFDP (RandPolyBoolCircuits k ℓ)
      (fun κ => (adaptiveTranscriptPMF (P κ) (k κ)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (Q κ) (k κ)).toMeasure)
      (fun κ => tensorTradeoff (k κ) (fun j => epsDeltaSymTradeoff (ε κ j) (δ κ j))
        (fun j => isContinuousTradeoff_epsDeltaSym (hε0 κ j) (hδ0 κ j))) :=
  boolCircuit_poly_round_comp_fdp_composition ℓ k hk_poly P Q cs hS_poly
    (fun κ j => epsDeltaSymTradeoff (ε κ j) (δ κ j))
    (fun κ j => isContinuousTradeoff_epsDeltaSym (hε0 κ j) (hδ0 κ j))
    (hasPolyLogInvModulus_epsDeltaSym k ε δ (fun κ j => hε0 κ j.val) (fun κ j => hδ0 κ j.val)
      hδ1 hE0 hE_poly hε_le)
    hround_priv

/-! #### Sharpness of PPT Suffix Hypothesis: Fresh-`KeyGen` Counterexample at `k = 2` (Proposition 1) -/

/-- Helper lemma for Proposition 1: if a round-1 mechanism `M₁ : Bool → PMF (PK × CT)` admits a
deterministic recovery map `decrypt : PK × CT → Bool` on its support, then the round-2 mechanism
`M₂(_ , y₁) := pure (decrypt y₁)` is unconditionally `id`-private for every fixed `y₁`, yet the
2-round composition `M₁ ∘ M₂` completely reveals `w` to the 1-wire observer `D(y₁, y₂) := y₂`
(`T(D(M₁₂(0)), D(M₁₂(1)))(0) = 0`). -/
theorem decryptable_transcript_reveals_input
    {PK CT : Type*} [Countable PK] [Countable CT]
    [MeasurableSpace PK] [DiscreteMeasurableSpace PK]
    [MeasurableSpace CT] [DiscreteMeasurableSpace CT]
    (M₁ : Bool → PMF (PK × CT))
    (decrypt : PK × CT → Bool)
    (hcorrect : ∀ (w : Bool) (y₁ : PK × CT), M₁ w y₁ ≠ 0 → decrypt y₁ = w) :
    -- Round 2 ignores `w`, outputting `decrypt y₁` deterministically:
    let M₂ : Bool → PK × CT → PMF Bool := fun _ y₁ => PMF.pure (decrypt y₁)
    let M₁₂ : Bool → PMF ((PK × CT) × Bool) :=
      fun w => (M₁ w).bind fun y₁ => (M₂ w y₁).map fun y₂ => (y₁, y₂)
    let D : BinaryObserver ((PK × CT) × Bool) :=
      ⟨fun p => boolToReal p.2, measurable_boolToReal.comp measurable_snd, fun p => boolToReal_mem_Icc p.2⟩
    -- (1) Round 2 is unconditionally `id`-private for every fixed transcript `y₁`:
    (∀ y₁ α, α ∈ Icc (0 : ℝ) 1 →
      tradeoffFn (M₂ false y₁).toMeasure (M₂ true y₁).toMeasure α = idTradeoff α) ∧
    -- (2) The 2-round composition `M₁ ∘ M₂` completely breaks privacy (`T(D(M₁₂(0)), D(M₁₂(1)))(0) = 0`):
    (D.prob (M₁₂ false).toMeasure = 0 ∧ D.prob (M₁₂ true).toMeasure = 1 ∧
      tradeoffFn (D.pushMeasure (M₁₂ false).toMeasure)
                 (D.pushMeasure (M₁₂ true).toMeasure) 0 = 0) := by
  intro M₂ M₁₂ D
  have hdisc_prod : DiscreteMeasurableSpace ((PK × CT) × Bool) := by
    refine ⟨fun s => ?_⟩
    have hsing : ∀ p : (PK × CT) × Bool, MeasurableSet ({p} : Set ((PK × CT) × Bool)) := by
      rintro ⟨⟨pk, ct⟩, b⟩
      have heq : ({((pk, ct), b)} : Set ((PK × CT) × Bool)) =
          (({pk} ×ˢ {ct}) ×ˢ {b}) := by ext ⟨⟨x, y⟩, z⟩; simp
      rw [heq]
      exact ((measurableSet_singleton pk).prod (measurableSet_singleton ct)).prod (measurableSet_singleton b)
    have hbi : s = ⋃ p ∈ s, ({p} : Set ((PK × CT) × Bool)) := by ext p; simp
    rw [hbi]
    exact MeasurableSet.biUnion (Set.to_countable s) fun p _ => hsing p
  have hprob0 : D.prob (M₁₂ false).toMeasure = 0 := by
    have hzero : ∀ p : (PK × CT) × Bool, M₁₂ false p ≠ 0 → p.2 = false := by
      rintro ⟨y₁, y₂⟩ hne
      simp only [M₁₂, M₂, PMF.bind_apply, PMF.map_apply, PMF.pure_apply] at hne
      by_contra hy₂
      have hy₂_true : y₂ = true := by cases y₂ <;> simp_all
      apply hne
      refine tsum_eq_zero_iff.mpr fun z => ?_
      by_cases hz : M₁ false z = 0
      · simp [hz]
      · have hdec : decrypt z = false := hcorrect false z hz
        rw [mul_eq_zero]
        right
        refine tsum_eq_zero_iff.mpr fun b => ?_
        by_cases hb : b = false
        · subst hb; simp [hy₂_true]
        · simp [hdec, hb]
    have hlint : ∫⁻ p, ENNReal.ofReal (D.acceptProb p) ∂(M₁₂ false).toMeasure = 0 := by
      rw [lintegral_pmf_toMeasure]
      refine tsum_eq_zero_iff.mpr fun p => ?_
      by_cases hp : M₁₂ false p = 0
      · simp [hp]
      · simp [D, boolToReal, hzero p hp]
    have hof : ENNReal.ofReal (D.prob (M₁₂ false).toMeasure) = 0 := by
      unfold BinaryObserver.prob
      rw [ofReal_integral_eq_lintegral_ofReal (D.integrable _)
            (ae_of_all _ fun p => (D.acceptProb_mem_Icc p).1), hlint]
    have hnn : 0 ≤ D.prob (M₁₂ false).toMeasure := (D.prob_mem_Icc _).1
    have hle : D.prob (M₁₂ false).toMeasure ≤ 0 := ENNReal.ofReal_eq_zero.mp hof
    linarith
  have hprob1 : D.prob (M₁₂ true).toMeasure = 1 := by
    have hone : ∀ p : (PK × CT) × Bool, M₁₂ true p ≠ 0 → p.2 = true := by
      rintro ⟨y₁, y₂⟩ hne
      simp only [M₁₂, M₂, PMF.bind_apply, PMF.map_apply, PMF.pure_apply] at hne
      by_contra hy₂
      have hy₂_false : y₂ = false := by cases y₂ <;> simp_all
      apply hne
      refine tsum_eq_zero_iff.mpr fun z => ?_
      by_cases hz : M₁ true z = 0
      · simp [hz]
      · have hdec : decrypt z = true := hcorrect true z hz
        rw [mul_eq_zero]
        right
        refine tsum_eq_zero_iff.mpr fun b => ?_
        by_cases hb : b = true
        · subst hb; simp [hy₂_false]
        · simp [hdec, hb]
    have hlint : ∫⁻ p, ENNReal.ofReal (D.acceptProb p) ∂(M₁₂ true).toMeasure = 1 := by
      rw [lintegral_pmf_toMeasure]
      calc ∑' p, ENNReal.ofReal (D.acceptProb p) * M₁₂ true p
          = ∑' p, M₁₂ true p := by
            refine tsum_congr fun p => ?_
            by_cases hp : M₁₂ true p = 0
            · simp [hp]
            · simp [D, boolToReal, hone p hp]
        _ = 1 := (M₁₂ true).tsum_coe
    have hof : ENNReal.ofReal (D.prob (M₁₂ true).toMeasure) = ENNReal.ofReal 1 := by
      unfold BinaryObserver.prob
      rw [ofReal_integral_eq_lintegral_ofReal (D.integrable _)
            (ae_of_all _ fun p => (D.acceptProb_mem_Icc p).1), hlint, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff (D.prob_mem_Icc _).1 zero_le_one).mp hof
  refine ⟨fun y₁ α hα => tradeoffFn_self (M₂ false y₁).toMeasure hα, hprob0, hprob1, ?_⟩
  unfold BinaryObserver.pushMeasure
  rw [hprob0, hprob1]
  have : IsProbabilityMeasure (bernMeasure 1) := bernMeasure_isProbability ⟨zero_le_one, le_rfl⟩
  apply le_antisymm
  · have hle := tradeoffFn_bernMeasure_le_vertex (p := 0) (q := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    linarith
  · exact tradeoffFn_nonneg (bernMeasure 0) (bernMeasure 1) le_rfl

/-- Public-key encryption scheme `(KeyGen, Enc, Dec)` with perfect correctness over bit messages
`Bool`. -/
structure PKE (PK SK CT : Type) where
  keyGen : PMF (PK × SK)
  enc : PK → Bool → PMF CT
  dec : SK → CT → Bool
  correct : ∀ pk sk, keyGen (pk, sk) ≠ 0 → ∀ w c, enc pk w c ≠ 0 → dec sk c = w

/-- Round-1 fresh-`KeyGen` mechanism `M₁(w)`: samples `(pk, sk) ← KeyGen`, encrypts `c ← Enc(pk, w)`,
and outputs `(pk, c)`. -/
noncomputable def PKE.M₁ {PK SK CT : Type} (E : PKE PK SK CT) (w : Bool) : PMF (PK × CT) :=
  E.keyGen.bind fun p => (E.enc p.1 w).map fun c => (p.1, c)

open Classical in
/-- Unbounded exhaustive-search decryption: given `(pk, c)`, finds a matching secret key `sk`
consistent with `pk` (in the support of `KeyGen`) and outputs `Dec(sk, c)`. -/
noncomputable def PKE.brute {PK SK CT : Type} (E : PKE PK SK CT) (y : PK × CT) : Bool :=
  if h : ∃ sk, E.keyGen (y.1, sk) ≠ 0 then E.dec h.choose y.2 else false

theorem PKE.brute_correct {PK SK CT : Type} (E : PKE PK SK CT) (w : Bool) (y : PK × CT)
    (hy : E.M₁ w y ≠ 0) : E.brute y = w := by
  have hy' : y ∈ (E.M₁ w).support := hy
  simp only [PKE.M₁, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy'
  obtain ⟨⟨pk, sk⟩, hk, c, hc, rfl⟩ := hy'
  have h : ∃ sk, E.keyGen (pk, sk) ≠ 0 := ⟨sk, hk⟩
  simp only [PKE.brute, h, ↓reduceDIte]
  exact E.correct pk _ h.choose_spec w c hc

/-- Unbounded round-2 mechanism `M₂(w, y₁)`: ignores `w` and outputs `brute y₁`. -/
noncomputable def PKE.M₂ {PK SK CT : Type} (E : PKE PK SK CT) (_ : Bool) (y₁ : PK × CT) : PMF Bool :=
  PMF.pure (E.brute y₁)

/-- 2-round adaptive composition `M₁ ∘ M₂` for the fresh-`KeyGen` PKE counterexample. -/
noncomputable def PKE.M₁₂ {PK SK CT : Type} (E : PKE PK SK CT) (w : Bool) : PMF ((PK × CT) × Bool) :=
  (E.M₁ w).bind fun y₁ => (E.M₂ w y₁).map fun y₂ => (y₁, y₂)

/-- The trivial 1-wire observer projecting the second coordinate `Bool` of a pair `A × Bool`. -/
def wire2 (A : Type*) [MeasurableSpace A] : BinaryObserver (A × Bool) :=
  ⟨fun p => boolToReal p.2, measurable_boolToReal.comp measurable_snd, fun p => boolToReal_mem_Icc p.2⟩

/-- **Proposition 1 (`prop:keygen`): Unbounded `M₂` Breaks Computational Composition at `k = 2`**.
Given a family `E = {E_κ}` of perfectly correct public-key encryption schemes whose fresh-`KeyGen`
ciphertexts `(pk, Enc pk 0)` and `(pk, Enc pk 1)` are asymptotically IND-CPA indistinguishable
against a distinguisher class `O₁`:
1. Round 1 (`M₁`) satisfies computational `id`-DP (`CompFDP O₁ ... (fun _ => idTradeoff)`).
2. Round 2 (`M₂`, which ignores `w` and exhaustively decrypts `c` under a valid `sk`) is
   **unconditionally** `id`-private (`T(M₂(0, y₁), M₂(1, y₁))(α) = 1 - α`) for every `κ, y₁, α`.
3. Yet for every `κ`, the trivial 1-wire distinguisher `wire2` achieves
   `T(wire2(M₁₂(0)), wire2(M₁₂(1)))(0) = 0`, and **no** observer class `O₁₂` containing `wire2`
   can satisfy `CompFDP O₁₂ M₁₂(0) M₁₂(1) (id ⊗ id)` with any negligible slack `ν`. -/
theorem unbounded_M2_breaks_comp_k2
    (PK SK CT : ℕ → Type) [∀ κ, Countable (PK κ)] [∀ κ, Countable (CT κ)]
    [∀ κ, MeasurableSpace (PK κ)] [∀ κ, DiscreteMeasurableSpace (PK κ)]
    [∀ κ, MeasurableSpace (CT κ)] [∀ κ, DiscreteMeasurableSpace (CT κ)]
    (E : ∀ κ, PKE (PK κ) (SK κ) (CT κ))
    (O₁ : Set (∀ κ, BinaryObserver (PK κ × CT κ)))
    -- Asymptotic IND-CPA security of the fresh-KeyGen PKE family against `O₁`:
    (hcpa : ∀ D ∈ O₁, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧ ∀ κ,
      |(D κ).prob ((E κ).M₁ false).toMeasure - (D κ).prob ((E κ).M₁ true).toMeasure| ≤ ν κ) :
    -- (1) Round 1 (`M₁`) is computationally `id`-private (`CompFDP`) against `O₁`:
    CompFDP O₁
      (fun κ => ((E κ).M₁ false).toMeasure)
      (fun κ => ((E κ).M₁ true).toMeasure)
      (fun _ => idTradeoff) ∧
    -- (2) Round 2 (`M₂`) is unconditionally `id`-private for every `κ` and every `y₁`:
    (∀ κ y₁, ∀ α ∈ Icc (0 : ℝ) 1,
      tradeoffFn ((E κ).M₂ false y₁).toMeasure ((E κ).M₂ true y₁).toMeasure α = idTradeoff α) ∧
    -- (3) The 1-wire observer `wire2` breaks composition at `α = 0` for every `κ`, refuting
    -- `CompFDP` for `id ⊗ id` against any class `O₁₂` containing `wire2`:
    ((∀ κ, tradeoffFn ((wire2 (PK κ × CT κ)).pushMeasure ((E κ).M₁₂ false).toMeasure)
                      ((wire2 (PK κ × CT κ)).pushMeasure ((E κ).M₁₂ true).toMeasure) 0 = 0) ∧
     (∀ O₁₂ : Set (∀ κ, BinaryObserver ((PK κ × CT κ) × Bool)),
        (fun κ => wire2 (PK κ × CT κ)) ∈ O₁₂ →
        ¬ CompFDP O₁₂
            (fun κ => ((E κ).M₁₂ false).toMeasure)
            (fun κ => ((E κ).M₁₂ true).toMeasure)
            (fun _ => tensorTradeoff 2 (fun _ => idTradeoff) (fun _ => isContinuousTradeoff_id)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨ν, h0, hn, hb⟩ := hcpa D hD
    refine ⟨ν, h0, hn, fun κ α hα => ?_⟩
    have := abs_le.mp (hb κ)
    exact tradeoffFn_bernMeasure_ge isContinuousTradeoff_id.1 (h0 κ)
      ((D κ).prob_mem_Icc _) ((D κ).prob_mem_Icc _)
      (by simp only [idTradeoff]; linarith) (by simp only [idTradeoff]; linarith) α hα
  · intro κ y₁ α hα
    exact (decryptable_transcript_reveals_input (E κ).M₁ (E κ).brute
      (fun w y h => (E κ).brute_correct w y h)).1 y₁ α hα
  · intro κ
    exact (decryptable_transcript_reveals_input (E κ).M₁ (E κ).brute
      (fun w y h => (E κ).brute_correct w y h)).2.2.2
  · intro O₁₂ hwire hcomp
    obtain ⟨ν, _, hn, hb⟩ := hcomp (fun κ => wire2 (PK κ × CT κ)) hwire
    obtain ⟨K, hK⟩ := hn 1
    have h1 := hK (K + 1) (by omega)
    have h2 := hb (K + 1) 0 ⟨le_rfl, zero_le_one⟩
    have hbr := (decryptable_transcript_reveals_input (E (K + 1)).M₁ (E (K + 1)).brute
      (fun w y h => (E (K + 1)).brute_correct w y h)).2.2.2
    have hT : tensorTradeoff 2 (fun _ => idTradeoff) (fun _ => isContinuousTradeoff_id) 0 = 1 := by
      rw [tensorTradeoff_id 2 0 ⟨le_rfl, zero_le_one⟩]; simp [idTradeoff]
    have h3 : (1 : ℝ) - ν (K + 1) ≤ 0 := by
      dsimp only at h2
      rw [hT] at h2
      exact ((le_max_right _ _).trans h2).trans_eq hbr
    have h4 : 1 / (((K + 1 : ℕ) : ℝ) + 1) ^ 1 < 1 := by
      rw [pow_one, div_lt_one (by positivity)]
      push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    linarith

/-- Sanity check confirming that plaintext transmission (`PK = Unit`, `CT = Bool`, `enc _ w = pure w`)
fails the IND-CPA hypothesis of `unbounded_M2_breaks_comp_k2` for any class `O₁` containing the
1-wire observer `wire2 Unit`. -/
theorem plaintext_fails_ind_cpa
    (O₁ : Set (∀ _ : ℕ, BinaryObserver (Unit × Bool)))
    (hwire : (fun _ => wire2 Unit) ∈ O₁) :
    let E_plain : PKE Unit Unit Bool :=
      ⟨PMF.pure ((), ()), fun _ w => PMF.pure w, fun _ c => c,
       fun _ _ _ w c hc => by
         simp only [PMF.pure_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hc
         exact hc.1⟩
    ¬ (∀ D ∈ O₁, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧ ∀ κ,
        |(D κ).prob (E_plain.M₁ false).toMeasure - (D κ).prob (E_plain.M₁ true).toMeasure| ≤ ν κ) := by
  intro E_plain hcpa
  obtain ⟨ν, _, hn, hb⟩ := hcpa (fun _ => wire2 Unit) hwire
  obtain ⟨K, hK⟩ := hn 1
  have h1 := hK (K + 1) (by omega)
  have h2 := hb (K + 1)
  have hM₁ : ∀ w : Bool, E_plain.M₁ w = PMF.pure ((), w) := fun w => by
    ext ⟨u, b⟩
    simp [PKE.M₁, E_plain, PMF.map_apply, PMF.pure_apply]
  have hprob : ∀ w : Bool, (wire2 Unit).prob (E_plain.M₁ w).toMeasure = boolToReal w := fun w => by
    rw [hM₁ w]
    unfold BinaryObserver.prob
    rw [integral_pmf_toMeasure]
    cases w <;> simp [pmfExpect, PMF.pure_apply, wire2, boolToReal, Fintype.sum_prod_type]
  rw [hprob false, hprob true] at h2
  simp only [boolToReal, Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_one] at h2
  have h4 : 1 / (((K + 1 : ℕ) : ℝ) + 1) ^ 1 < 1 := by
    rw [pow_one, div_lt_one (by positivity)]
    push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  linarith

/-- The public IND-CPA challenge as a bit string, in public-key then ciphertext order.
Each call draws a fresh key pair and fresh encryption randomness. -/
noncomputable def PKE.challengeBits {p c : ℕ} {SK : Type}
    (E : PKE (Fin p → Bool) SK (Fin c → Bool)) (w : Bool) : PMF (Fin (p + c) → Bool) :=
  (E.M₁ w).map fun y => Fin.append y.1 y.2

/-- A fixed coin outcome selects output wires from two constant gates. -/
private def fixedOutputCircuit {m : ℕ} (n : ℕ) (y : Fin m → Bool) : MultiBoolCircuit n m :=
  ⟨[.const true, .const false], fun i => if y i then n + 1 else n,
    ⟨trivial, trivial, trivial⟩, fun i => by split <;> simp⟩

private lemma fixedOutputCircuit_eval {m n : ℕ} (y : Fin m → Bool) (x : Fin n → Bool) :
    (fixedOutputCircuit n y).eval x = y := by
  funext i
  cases h : y i <;> simp [MultiBoolCircuit.eval, fixedOutputCircuit, h, evalWire, evalGate]

/-- Independent rounds draw their bit strings from the sampler's coin distribution.
This uses the model's arbitrary coin laws and makes no uniform sampling-time claim. -/
private noncomputable def independentBitSamplers (ℓ : ℕ → ℕ)
    (Q : ∀ κ, PMF (Fin (ℓ κ) → Bool)) :
    BoolCircuitSuffixSamplers ℓ (fun κ _ _ => Q κ) where
  Ω κ _ := Fin (ℓ κ) → Bool
  instM _ _ := inferInstance
  μ κ _ := (Q κ).toMeasure
  instP _ _ := inferInstance
  C κ r := fixedOutputCircuit ((r + 1) * ℓ κ)
  meas _ _ _ := Measurable.of_discrete
  law _ _ _ := by simp only [fixedOutputCircuit_eval, Measure.map_id']
  S _ _ := 2
  S_nonneg _ _ := zero_le_two
  size_le _ _ _ := by simp [MultiBoolCircuit.size, fixedOutputCircuit]

/-- **Conditional IND-CPA application of Theorem 1**. Assume negligible distinguishing
advantage on fresh public-key/ciphertext pairs for every nonuniform polynomial-size
Boolean circuit family. Repeating the challenge with independent keys for any polynomial
number of rounds gives computational identity-tensor privacy against randomized polynomial
transcript circuits. Perfect correctness is part of `PKE`. Security is a hypothesis,
as in the paper's Proposition 1, and is never inferred from the one-coordinate example. -/
theorem witness_ind_cpa_poly_circuit_composition
    (p c k : ℕ → ℕ) (hk : IsPolyBounded (fun κ => (k κ : ℝ)))
    {SK : ℕ → Type} (E : ∀ κ, PKE (Fin (p κ) → Bool) (SK κ) (Fin (c κ) → Bool))
    (hcpa : ∀ C ∈ PolySizeCircuits (boolCircuitCostModel (fun κ => p κ + c κ)),
      ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧ ∀ κ,
        |pmfBoolProb ((E κ).challengeBits false) (C κ) -
         pmfBoolProb ((E κ).challengeBits true) (C κ)| ≤ ν κ) :
    CompFDP (RandPolyBoolCircuits k (fun κ => p κ + c κ))
      (fun κ => (adaptiveTranscriptPMF (fun _ _ => (E κ).challengeBits false) (k κ)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (fun _ _ => (E κ).challengeBits true) (k κ)).toMeasure)
      (fun κ => tensorTradeoff (k κ) (fun _ => idTradeoff) (fun _ => isContinuousTradeoff_id)) := by
  refine boolCircuit_poly_round_comp_fdp_composition (fun κ => p κ + c κ) k hk
    (fun κ _ _ => (E κ).challengeBits false) (fun κ _ _ => (E κ).challengeBits true)
    (independentBitSamplers _ (fun κ => (E κ).challengeBits true)) ?_
    (fun _ _ => idTradeoff) (fun _ _ => isContinuousTradeoff_id) ?_ ?_
  · obtain ⟨a, d, ha, hb⟩ := hk
    refine ⟨2 * a, d, by positivity, fun κ => ?_⟩
    change (∑ _ ∈ Finset.range (k κ - 1), (2 : ℝ)) ≤ _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hle : ((k κ - 1 : ℕ) : ℝ) ≤ k κ := by exact_mod_cast Nat.sub_le (k κ) 1
    linarith [hb κ]
  · intro d
    refine ⟨fun κ => ((κ : ℝ) + 1) ^ d, fun κ => by positivity,
      ⟨1, d, zero_lt_one, fun _ => by simp⟩, fun κ _ => ?_⟩
    simp only [tradeoffModulus, idTradeoff, sub_zero, sub_sub_cancel, Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
      (by linarith [Real.add_one_le_exp (((κ : ℝ) + 1) ^ d)])
  · intro C hC
    obtain ⟨ν, h0, hn, hb⟩ := hcpa C hC
    refine ⟨ν, h0, hn, fun κ _ _ => ?_⟩
    simp only [idTradeoff]
    linarith [(abs_le.mp (hb κ)).1]

/-! #### Toy example restricted to one-coordinate observers

The public key equals the secret key. Each marginal hides the bit, while the pair
reveals it exactly. These results only illustrate the observer-class parameter of
`unbounded_M2_breaks_comp_k2` and cannot witness polynomial-circuit IND-CPA.
-/

/-- Uniform bit for the restricted example. -/
noncomputable def unifBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ => (2 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])

/-- Insecure toy `PKE` publishing its pad (`pk = sk ~ Unif(Bool)`, `c = w xor pk`). -/
noncomputable def otpPKE : PKE Bool Bool Bool where
  keyGen := unifBoolPMF.map fun b => (b, b)
  enc pk w := PMF.pure (xor w pk)
  dec sk c := xor c sk
  correct := by
    intro pk sk h w c hc
    have h' : (pk, sk) ∈ (unifBoolPMF.map fun b => (b, b)).support := h
    rw [PMF.mem_support_map_iff] at h'
    obtain ⟨b, _, hb⟩ := h'
    cases hb
    have hc' : c ∈ (PMF.pure (xor w pk)).support := hc
    rw [PMF.mem_support_pure_iff] at hc'
    subst hc'
    cases w <;> cases pk <;> rfl

/-- Observer class reading at most one coordinate of `Bool × Bool` (contains the killer test
`wire2 Bool` that refutes plaintext transmission in `plaintext_fails_ind_cpa`). -/
def oneCoordObservers : Set (∀ _ : ℕ, BinaryObserver (Bool × Bool)) :=
  {D | ∀ κ, (∃ g : Bool → ℝ, ∀ p, (D κ).acceptProb p = g p.1) ∨
            (∃ g : Bool → ℝ, ∀ p, (D κ).acceptProb p = g p.2)}

lemma wire2_mem_oneCoordObservers : (fun _ => wire2 Bool) ∈ oneCoordObservers :=
  fun _ => Or.inr ⟨boolToReal, fun _ => rfl⟩

lemma otpPKE_M₁ (w : Bool) : otpPKE.M₁ w = unifBoolPMF.map fun b => (b, xor w b) := by
  simp only [PKE.M₁, otpPKE, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- **Negative control**. A two-input XOR recovers the message with probability one
for each message separately. The two-gate DAG buffers its XOR output with an AND.
The second DAG proves the same fact using only the original OR, AND and NOT gates. -/
theorem toy_xor_encryption_broken_by_two_input_circuit :
    let recovers := fun C : BoolCircuit 2 => ∀ m : Bool,
      ((otpPKE.M₁ m).map fun y => C.eval ![y.1, y.2]) m = 1
    (∃ C : BoolCircuit 2, C.size = 2 ∧ recovers C) ∧
    (∃ C : BoolCircuit 2, C.size = 4 ∧ recovers C) := by
  intro recovers
  have recover (C : BoolCircuit 2) (h : ∀ b m : Bool, C.eval ![b, xor m b] = m) :
      recovers C := by
    intro m
    rw [otpPKE_M₁, PMF.map_comp]
    have heq : (fun y : Bool × Bool => C.eval ![y.1, y.2]) ∘ (fun b => (b, xor m b)) =
        Function.const Bool m := funext fun b => h b m
    rw [heq, PMF.map_const, PMF.pure_apply_self]
  constructor
  · let C : BoolCircuit 2 := ⟨[.and 2 2, .xor 0 1], 3, by simp [DagWF, GateWF], by decide⟩
    exact ⟨C, rfl, recover C (by intro b m; cases b <;> cases m <;> rfl)⟩
  · let C : BoolCircuit 2 :=
      ⟨[.and 2 4, .not 3, .and 0 1, .or 0 1], 5, by simp [DagWF, GateWF], by decide⟩
    exact ⟨C, rfl, recover C (by intro b m; cases b <;> cases m <;> rfl)⟩

/-- Marginal indistinguishability only. Despite the historical name, this gives no
IND-CPA guarantee against circuits that read both coordinates. -/
lemma otpPKE_ind_cpa : ∀ D ∈ oneCoordObservers, ∃ ν : ℕ → ℝ, (∀ κ, 0 ≤ ν κ) ∧ IsNegligible ν ∧
    ∀ κ, |(D κ).prob (otpPKE.M₁ false).toMeasure - (D κ).prob (otpPKE.M₁ true).toMeasure| ≤ ν κ := by
  intro D hD
  refine ⟨fun _ => 0, fun _ => le_rfl, fun _ => ⟨0, fun _ _ => by positivity⟩, fun κ => ?_⟩
  have hkey : ∀ w, (D κ).prob (otpPKE.M₁ w).toMeasure =
      (1 / 2) * (D κ).acceptProb (false, w) + (1 / 2) * (D κ).acceptProb (true, !w) := by
    intro w
    unfold BinaryObserver.prob
    rw [integral_pmf_toMeasure, otpPKE_M₁]
    cases w <;>
      simp [pmfExpect, Fintype.sum_prod_type, unifBoolPMF, PMF.ofFintype_apply,
        ENNReal.toReal_inv, Finset.filter_insert, Finset.filter_singleton] <;> ring
  rw [hkey, hkey]
  rcases hD κ with ⟨g, hg⟩ | ⟨g, hg⟩ <;> simp only [hg, Bool.not_false, Bool.not_true]
  · simp
  · rw [abs_le]; constructor <;> linarith

/-- Restricted instance of Proposition 1 for `oneCoordObservers` only. The toy scheme
fails circuit IND-CPA by `toy_xor_encryption_broken_by_two_input_circuit`. For unconditional
circuit composition witnesses see `witness_boolCircuit_theorem1_fdp` and
`witness_boolCircuit_cor1_gdp_const`. -/
theorem prop1_nonvacuous :
    CompFDP oneCoordObservers
      (fun _ => (otpPKE.M₁ false).toMeasure)
      (fun _ => (otpPKE.M₁ true).toMeasure)
      (fun _ => idTradeoff) ∧
    (∀ (_ : ℕ) y₁, ∀ α ∈ Icc (0 : ℝ) 1,
      tradeoffFn (otpPKE.M₂ false y₁).toMeasure (otpPKE.M₂ true y₁).toMeasure α = idTradeoff α) ∧
    ((∀ _ : ℕ, tradeoffFn ((wire2 (Bool × Bool)).pushMeasure (otpPKE.M₁₂ false).toMeasure)
                          ((wire2 (Bool × Bool)).pushMeasure (otpPKE.M₁₂ true).toMeasure) 0 = 0) ∧
     (∀ O₁₂ : Set (∀ _ : ℕ, BinaryObserver ((Bool × Bool) × Bool)),
        (fun _ => wire2 (Bool × Bool)) ∈ O₁₂ →
        ¬ CompFDP O₁₂
            (fun _ => (otpPKE.M₁₂ false).toMeasure)
            (fun _ => (otpPKE.M₁₂ true).toMeasure)
            (fun _ => tensorTradeoff 2 (fun _ => idTradeoff) (fun _ => isContinuousTradeoff_id)))) :=
  unbounded_M2_breaks_comp_k2 (fun _ => Bool) (fun _ => Bool) (fun _ => Bool)
    (fun _ => otpPKE) oneCoordObservers otpPKE_ind_cpa

end HybridComposition

/-!
## SpecAudit Non-Vacuity Witnesses & Anti-Gaming Negative Controls
-/

section SpecAuditWitnesses

/-- Bernoulli PMF on `Bool` with parameter `p ∈ [0, 1]`. -/
noncomputable def witnessBernBoolPMF (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]
    simp)

/-- 1-bit Bernoulli PMF on `Fin 1 → Bool` with parameter `p ∈ [0, 1]`. -/
noncomputable def witnessBitPMF (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : PMF (Fin 1 → Bool) :=
  (witnessBernBoolPMF p hp).map (fun b _ => b)

private lemma witnessBitPMF_pmfBoolProb (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (C : (Fin 1 → Bool) → Bool) :
    pmfBoolProb (witnessBitPMF p hp) C =
      (if C (fun _ => true) then p else 0) + (if C (fun _ => false) then 1 - p else 0) := by
  have heq_univ : (Finset.univ : Finset (Fin 1 → Bool)) =
      {(fun _ : Fin 1 => true), (fun _ : Fin 1 => false)} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx : x 0
    · right; funext i; fin_cases i; exact hx
    · left; funext i; fin_cases i; exact hx
  have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := fun h => by
    have := congrFun h 0; simp at this
  have hval_t : witnessBitPMF p hp (fun _ => true) = ENNReal.ofReal p := by
    unfold witnessBitPMF witnessBernBoolPMF
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have htf : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := hne
    simp [PMF.ofFintype_apply, htf]
  have hval_f : witnessBitPMF p hp (fun _ => false) = ENNReal.ofReal (1 - p) := by
    unfold witnessBitPMF witnessBernBoolPMF
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have hft : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := hne.symm
    simp [PMF.ofFintype_apply, hft]
  unfold pmfBoolProb
  rw [heq_univ, Finset.sum_pair hne, hval_t, hval_f,
      ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

/-- Concrete uniform 1-bit per-round mechanism `P` for adaptive `BoolCircuit` witnesses. -/
noncomputable def witnessUnifAdaptiveP :
    ∀ (_κ r : ℕ), (Fin r → Fin 1 → Bool) → PMF (Fin 1 → Bool) :=
  fun _ _ _ => witnessBitPMF (1 / 2) ⟨by norm_num, by norm_num⟩

/-- Concrete adaptive 1-bit XOR mechanism `Q(q)`: round `0` outputs `Bern(q)`, and every round
`r + 1` outputs `z 0 0 ⊕ ω` where `ω ~ Bern(q)` (genuinely depending on the prior transcript). -/
noncomputable def witnessXorAdaptiveQ (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
    ∀ (_κ r : ℕ), (Fin r → Fin 1 → Bool) → PMF (Fin 1 → Bool)
  | _, 0, _ => witnessBitPMF q hq
  | _, _ + 1, z =>
      if z 0 0 then witnessBitPMF (1 - q) ⟨sub_nonneg.mpr hq.2, by linarith [hq.1]⟩
      else witnessBitPMF q hq

/-- Concrete `BoolCircuitSuffixSamplers` (at most 1 gate per round) realizing `witnessXorAdaptiveQ`
for any bias `q ∈ [0, 1]`. -/
noncomputable def witnessXorSuffixSamplers (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
    BoolCircuitSuffixSamplers (fun _ => 1) (witnessXorAdaptiveQ q hq) where
  Ω _ _ := Bool
  instM _ _ := inferInstance
  μ _ _ := (witnessBernBoolPMF q hq).toMeasure
  instP _ _ := inferInstance
  C _ r ω :=
    if ω then
      ⟨[.not 0], fun _ => (r + 1) * 1, ⟨by simp [GateWF], trivial⟩, fun _ => by simp⟩
    else
      ⟨[], fun _ => 0, trivial, fun _ => by simp⟩
  meas _ _ _ := Measurable.of_discrete
  law _ r z := by
    have heval : ∀ ω : Bool,
        (if ω then
          (⟨[.not 0], fun _ => (r + 1) * 1, ⟨by simp [GateWF], trivial⟩, fun _ => by simp⟩ :
            MultiBoolCircuit ((r + 1) * 1) 1)
         else
          (⟨[], fun _ => 0, trivial, fun _ => by simp⟩ :
            MultiBoolCircuit ((r + 1) * 1) 1)).eval (flattenTranscript z) =
        (fun _ : Fin 1 => xor ω (z 0 0)) := by
      intro ω
      funext i
      have hflat0 : flattenTranscript z ⟨0, by simp⟩ = z 0 0 := by
        simp [flattenTranscript, splitFlatIdx]
      cases ω with
      | false =>
        simpa [MultiBoolCircuit.eval, evalWire] using hflat0
      | true =>
        simp only [↓reduceIte, MultiBoolCircuit.eval, evalWire, List.length_nil, add_zero,
          evalGate, Bool.true_xor]
        have hlt : 0 < (r + 1) * 1 := by simp
        simp only [hlt, ↓reduceDIte]
        exact congrArg Bool.not hflat0
    simp_rw [heval]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
    congr 1
    ext x
    have hx_eq : x = (fun _ : Fin 1 => x 0) := by funext i; fin_cases i; rfl
    rw [hx_eq]
    cases hz : z 0 0 with
    | false =>
      simp only [witnessXorAdaptiveQ, hz, Bool.false_eq_true, ↓reduceIte, witnessBitPMF]
      have hf : (fun ω (_ : Fin 1) => xor ω false) = (fun b (_ : Fin 1) => b) := by
        funext ω _; simp
      rw [hf]
    | true =>
      simp only [witnessXorAdaptiveQ, hz, ↓reduceIte, witnessBitPMF, PMF.map_apply,
        tsum_fintype, Fintype.sum_bool, witnessBernBoolPMF, PMF.ofFintype_apply]
      cases hxb : x 0 with
      | false =>
        have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h => by
          have := congrFun h 0; simp at this
        simp [hne]
      | true =>
        have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := fun h => by
          have := congrFun h 0; simp at this
        simp [hne]
  S _ _ := 1
  S_nonneg _ _ := zero_le_one
  size_le _ _ ω := by
    cases ω <;> simp [MultiBoolCircuit.size]

private lemma witness_isPolyBounded_succ : IsPolyBounded (fun κ => ((κ + 1 : ℕ) : ℝ)) :=
  ⟨1, 1, zero_lt_one, fun κ => by push_cast; nlinarith⟩

private lemma witness_isPolyBounded_sum_ones :
    IsPolyBounded (fun κ => ∑ _r ∈ Finset.range ((κ + 1) - 1), (1 : ℝ)) :=
  ⟨1, 1, zero_lt_one, fun κ => by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, pow_one, one_mul]
    have hle : (κ + 1) - 1 ≤ κ + 1 := by omega
    have hcast : (((κ + 1) - 1 : ℕ) : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hcast ⊢
    exact hcast⟩

private lemma witness_unconditional_bit_privacy
    (f : ℝ → ℝ) (hf : IsValidTradeoff f) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1)
    (hmid : f (1 / 2) ≤ min q (1 - q)) :
    ∀ (κ : ℕ) (j : Fin (κ + 1)) (z : Fin j.val → Fin 1 → Bool) (C : (Fin 1 → Bool) → Bool),
      f (pmfBoolProb (witnessUnifAdaptiveP κ j.val z) C) ≤
        1 - pmfBoolProb (witnessXorAdaptiveQ q hq κ j.val z) C := by
  intro κ j z C
  have hP := witnessBitPMF_pmfBoolProb (1 / 2) ⟨by norm_num, by norm_num⟩ C
  have hQ_bound : ∀ p : ℝ, ∀ hp : p ∈ Icc (0 : ℝ) 1, f (1 / 2) ≤ min p (1 - p) →
      f (pmfBoolProb (witnessBitPMF (1 / 2) ⟨by norm_num, by norm_num⟩) C) ≤
        1 - pmfBoolProb (witnessBitPMF p hp) C := by
    intro p hp hmin
    rw [hP, witnessBitPMF_pmfBoolProb p hp C]
    cases ht : C (fun _ => true) <;> cases hfl : C (fun _ => false)
    · simp [validTradeoff_f_zero_le_one hf]
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h12]
      have := le_min_iff.mp hmin
      linarith
    · simp only [↓reduceIte, Bool.false_eq_true, add_zero]
      have := le_min_iff.mp hmin
      linarith
    · simp only [↓reduceIte]
      have hsum1 : (1 / 2 : ℝ) + (1 - 1 / 2) = 1 := by norm_num
      have hsum2 : p + (1 - p) = 1 := by ring
      rw [hsum1, hsum2, validTradeoff_f_one_eq_zero hf]
      linarith
  rcases j with ⟨jval, hjlt⟩
  cases jval with
  | zero =>
    exact hQ_bound q hq hmid
  | succ r =>
    dsimp only [witnessUnifAdaptiveP, witnessXorAdaptiveQ]
    split_ifs
    · refine hQ_bound (1 - q) ⟨sub_nonneg.mpr hq.2, by linarith [hq.1]⟩ ?_
      have hswap : min (1 - q) (1 - (1 - q)) = min q (1 - q) := by
        rw [sub_sub_cancel, min_comm]
      rw [hswap]; exact hmid
    · exact hQ_bound q hq hmid

/-- **Unconditional Non-Vacuity Witness for Concrete `BoolCircuit` Theorem 1 (`boolCircuit_poly_round_comp_fdp_composition`)**:
Instantiates Theorem 1 on a concrete genuinely adaptive `k(κ) = κ + 1`-round `1`-bit mechanism pair
`(witnessUnifAdaptiveP, witnessXorAdaptiveQ (2/3))` (distinct distributions `P ≠ Q` with 1-gate XOR
suffix samplers) under `f = epsDeltaSymTradeoff (Real.log 2) 0`, with zero existential hiding. -/
theorem witness_boolCircuit_theorem1_fdp :
    let hq : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    witnessUnifAdaptiveP 0 0 Fin.elim0 ≠ witnessXorAdaptiveQ (2 / 3) hq 0 0 Fin.elim0 ∧
    CompFDP (RandPolyBoolCircuits (fun κ => κ + 1) (fun _ => 1))
      (fun κ => (adaptiveTranscriptPMF (witnessUnifAdaptiveP κ) (κ + 1)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (witnessXorAdaptiveQ (2 / 3) hq κ) (κ + 1)).toMeasure)
      (fun κ => tensorTradeoff (κ + 1)
        (fun _ => epsDeltaSymTradeoff (Real.log 2) 0)
        (fun _ => isContinuousTradeoff_epsDeltaSym (Real.log_nonneg (by norm_num)) le_rfl)) := by
  intro hq
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hneq : witnessUnifAdaptiveP 0 0 Fin.elim0 ≠ witnessXorAdaptiveQ (2 / 3) hq 0 0 Fin.elim0 := by
    intro heq
    have hval := congrArg (fun p => pmfBoolProb p (fun x => x 0)) heq
    dsimp only [witnessUnifAdaptiveP, witnessXorAdaptiveQ] at hval
    rw [witnessBitPMF_pmfBoolProb, witnessBitPMF_pmfBoolProb] at hval
    simp at hval
    norm_num at hval
  refine ⟨hneq, ?_⟩
  have hmid : epsDeltaSymTradeoff (Real.log 2) 0 (1 / 2) ≤ min (2 / 3 : ℝ) (1 - 2 / 3) := by
    unfold epsDeltaSymTradeoff
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hpriv := boolCircuit_hround_of_unconditional (fun _ => 1) (fun κ => κ + 1)
    witnessUnifAdaptiveP (witnessXorAdaptiveQ (2 / 3) hq)
    (fun _ _ => epsDeltaSymTradeoff (Real.log 2) 0)
    (witness_unconditional_bit_privacy _ (isContinuousTradeoff_epsDeltaSym hlog2 le_rfl).1 (2 / 3) hq hmid)
  exact boolCircuit_poly_round_comp_fdp_composition (fun _ => 1) (fun κ => κ + 1)
    witness_isPolyBounded_succ
    witnessUnifAdaptiveP (witnessXorAdaptiveQ (2 / 3) hq)
    (witnessXorSuffixSamplers (2 / 3) hq)
    witness_isPolyBounded_sum_ones
    (fun _ _ => epsDeltaSymTradeoff (Real.log 2) 0)
    (fun _ _ => isContinuousTradeoff_epsDeltaSym hlog2 le_rfl)
    (hasPolyLogInvModulus_epsDeltaSym (fun κ => κ + 1) (fun _ _ => Real.log 2) (fun _ _ => 0)
      (fun _ _ => hlog2) (fun _ _ => le_rfl) (fun _ _ => zero_le_one)
      (E := fun _ => Real.log 2) (fun _ => hlog2)
      ⟨Real.log 2 + 1, 0, by positivity, fun _ => by simp⟩ (fun _ _ => le_rfl))
    hpriv

private lemma stdNormalCDF_zero_eq_half : stdNormalCDF 0 = 1 / 2 := by
  have h := stdNormalCDF_neg 0
  rw [neg_zero] at h
  linarith

private lemma gaussianTradeoff_half_eq {μ : ℝ} (hμ : 0 ≤ μ) :
    gaussianTradeoff μ (1 / 2) = 1 - stdNormalCDF μ := by
  have h1 := gaussianTradeoff_one_sub_cdf hμ 0
  rw [stdNormalCDF_zero_eq_half, zero_sub, stdNormalCDF_neg] at h1
  norm_num at h1
  exact h1

/-- **Unconditional Non-Vacuity Witness for Concrete `BoolCircuit` Corollary 1 (Homogeneous `√k` GDP)**:
Instantiates `boolCircuit_poly_round_comp_gdp_const_composition` at `k(κ) = κ + 1`, `ℓ(κ) = 1`,
`μ(κ) = 1` on `(witnessUnifAdaptiveP, witnessXorAdaptiveQ (stdNormalCDF 1))` (with `P ≠ Q`). -/
theorem witness_boolCircuit_cor1_gdp_const :
    let q : ℝ := stdNormalCDF 1
    let hq : q ∈ Icc (0 : ℝ) 1 := ⟨(stdNormalCDF_mem_Ioo 1).1.le, (stdNormalCDF_mem_Ioo 1).2.le⟩
    witnessUnifAdaptiveP 0 0 Fin.elim0 ≠ witnessXorAdaptiveQ q hq 0 0 Fin.elim0 ∧
    CompFDP (RandPolyBoolCircuits (fun κ => κ + 1) (fun _ => 1))
      (fun κ => (adaptiveTranscriptPMF (witnessUnifAdaptiveP κ) (κ + 1)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (witnessXorAdaptiveQ q hq κ) (κ + 1)).toMeasure)
      (fun κ => gaussianTradeoff (Real.sqrt ((κ + 1 : ℕ) : ℝ) * 1)) := by
  intro q hq
  have hq_gt : 1 / 2 < q := by
    rw [← stdNormalCDF_zero_eq_half]
    exact stdNormalCDF_strictMono (by norm_num : (0 : ℝ) < 1)
  have hneq : witnessUnifAdaptiveP 0 0 Fin.elim0 ≠ witnessXorAdaptiveQ q hq 0 0 Fin.elim0 := by
    intro heq
    have hval := congrArg (fun p => pmfBoolProb p (fun x => x 0)) heq
    dsimp only [witnessUnifAdaptiveP, witnessXorAdaptiveQ] at hval
    rw [witnessBitPMF_pmfBoolProb, witnessBitPMF_pmfBoolProb] at hval
    simp at hval
    linarith
  refine ⟨hneq, ?_⟩
  have hmid : gaussianTradeoff 1 (1 / 2) ≤ min q (1 - q) := by
    rw [gaussianTradeoff_half_eq zero_le_one]
    exact le_min (by linarith) le_rfl
  have hpriv := boolCircuit_hround_of_unconditional (fun _ => 1) (fun κ => κ + 1)
    witnessUnifAdaptiveP (witnessXorAdaptiveQ q hq)
    (fun _ _ => gaussianTradeoff 1)
    (witness_unconditional_bit_privacy _ (isContinuousTradeoff_gaussianTradeoff 1).1 q hq hmid)
  exact boolCircuit_poly_round_comp_gdp_const_composition (fun _ => 1) (fun κ => κ + 1)
    witness_isPolyBounded_succ
    witnessUnifAdaptiveP (witnessXorAdaptiveQ q hq)
    (witnessXorSuffixSamplers q hq)
    witness_isPolyBounded_sum_ones
    (fun _ => 1) (fun _ => zero_le_one) ⟨1, 0, zero_lt_one, fun _ => by simp⟩
    hpriv

/-- **Non-Vacuity Witness for Concrete `BoolCircuit` Corollary 1 (Heterogeneous GDP)**:
Instantiates `boolCircuit_poly_round_comp_gdp_composition` at `k(κ) = κ + 1`, `ℓ(κ) = 1` with
genuinely heterogeneous round parameters `μ(κ, 0) = 1` and `μ(κ, j + 1) = 2`. -/
theorem witness_boolCircuit_cor1_gdp_heterogeneous :
    let q : ℝ := stdNormalCDF 1
    let hq : q ∈ Icc (0 : ℝ) 1 := ⟨(stdNormalCDF_mem_Ioo 1).1.le, (stdNormalCDF_mem_Ioo 1).2.le⟩
    let μ : ℕ → ℕ → ℝ := fun _ j => if j = 0 then 1 else 2
    CompFDP (RandPolyBoolCircuits (fun κ => κ + 1) (fun _ => 1))
      (fun κ => (adaptiveTranscriptPMF (witnessUnifAdaptiveP κ) (κ + 1)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (witnessXorAdaptiveQ q hq κ) (κ + 1)).toMeasure)
      (fun κ => gaussianTradeoff (Real.sqrt (∑ j : Fin (κ + 1), (μ κ j.val) ^ 2))) := by
  intro q hq μ
  have hq_gt : 1 / 2 < q := by
    rw [← stdNormalCDF_zero_eq_half]
    exact stdNormalCDF_strictMono (by norm_num : (0 : ℝ) < 1)
  have hcdf_le : stdNormalCDF 1 ≤ stdNormalCDF 2 :=
    (stdNormalCDF_strictMono (by norm_num : (1 : ℝ) < 2)).le
  have hpriv_uncond : ∀ (κ : ℕ) (j : Fin (κ + 1)) (z : Fin j.val → Fin 1 → Bool)
      (C : (Fin 1 → Bool) → Bool),
      gaussianTradeoff (μ κ j.val) (pmfBoolProb (witnessUnifAdaptiveP κ j.val z) C) ≤
        1 - pmfBoolProb (witnessXorAdaptiveQ q hq κ j.val z) C := by
    intro κ j z C
    have hmid : gaussianTradeoff (μ κ j.val) (1 / 2) ≤ min q (1 - q) := by
      dsimp only [μ]
      split_ifs
      · rw [gaussianTradeoff_half_eq zero_le_one]
        exact le_min (by linarith) le_rfl
      · rw [gaussianTradeoff_half_eq (by norm_num : (0 : ℝ) ≤ 2)]
        exact le_min (by linarith) (by linarith)
    exact witness_unconditional_bit_privacy _ (isContinuousTradeoff_gaussianTradeoff (μ κ j.val)).1
      q hq hmid κ j z C
  exact boolCircuit_poly_round_comp_gdp_composition (fun _ => 1) (fun κ => κ + 1)
    witness_isPolyBounded_succ
    witnessUnifAdaptiveP (witnessXorAdaptiveQ q hq)
    (witnessXorSuffixSamplers q hq)
    witness_isPolyBounded_sum_ones
    μ (fun _ j => by dsimp [μ]; split_ifs <;> norm_num)
    (M_μ := fun _ => 2) (fun _ => by norm_num) ⟨2, 0, by norm_num, fun _ => by simp⟩
    (fun _ j => by dsimp [μ]; split_ifs <;> norm_num)
    (boolCircuit_hround_of_unconditional (fun _ => 1) (fun κ => κ + 1)
      witnessUnifAdaptiveP (witnessXorAdaptiveQ q hq)
      (fun κ j => gaussianTradeoff (μ κ j)) hpriv_uncond)

/-- **Non-Vacuity Witness for Concrete `BoolCircuit` `(ε, δ)`-Composition Corollary**:
Instantiates `boolCircuit_poly_round_comp_epsDelta_composition` at `k(κ) = κ + 1`, `ℓ(κ) = 1`,
`ε(κ, j) = log 2`, `δ(κ, j) = 0` on `(witnessUnifAdaptiveP, witnessXorAdaptiveQ (2/3))`. -/
theorem witness_boolCircuit_cor_epsDelta :
    let hq : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    CompFDP (RandPolyBoolCircuits (fun κ => κ + 1) (fun _ => 1))
      (fun κ => (adaptiveTranscriptPMF (witnessUnifAdaptiveP κ) (κ + 1)).toMeasure)
      (fun κ => (adaptiveTranscriptPMF (witnessXorAdaptiveQ (2 / 3) hq κ) (κ + 1)).toMeasure)
      (fun κ => tensorTradeoff (κ + 1)
        (fun _ => epsDeltaSymTradeoff (Real.log 2) 0)
        (fun _ => isContinuousTradeoff_epsDeltaSym (Real.log_nonneg (by norm_num)) le_rfl)) := by
  intro hq
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmid : epsDeltaSymTradeoff (Real.log 2) 0 (1 / 2) ≤ min (2 / 3 : ℝ) (1 - 2 / 3) := by
    unfold epsDeltaSymTradeoff
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hpriv := boolCircuit_hround_of_unconditional (fun _ => 1) (fun κ => κ + 1)
    witnessUnifAdaptiveP (witnessXorAdaptiveQ (2 / 3) hq)
    (fun _ _ => epsDeltaSymTradeoff (Real.log 2) 0)
    (witness_unconditional_bit_privacy _ (isContinuousTradeoff_epsDeltaSym hlog2 le_rfl).1 (2 / 3) hq hmid)
  exact boolCircuit_poly_round_comp_epsDelta_composition (fun _ => 1) (fun κ => κ + 1)
    witness_isPolyBounded_succ
    witnessUnifAdaptiveP (witnessXorAdaptiveQ (2 / 3) hq)
    (witnessXorSuffixSamplers (2 / 3) hq)
    witness_isPolyBounded_sum_ones
    (fun _ _ => Real.log 2) (fun _ _ => 0)
    (fun _ _ => hlog2) (fun _ _ => le_rfl) (fun _ _ => zero_le_one)
    (E := fun _ => Real.log 2) (fun _ => hlog2)
    ⟨Real.log 2 + 1, 0, by positivity, fun _ => by simp⟩ (fun _ _ => le_rfl)
    hpriv

/-- **Non-Vacuity Witness for Core Engine (`bathtub_fdp`, `bathtub_lp_optimal`, `backward_canonical_pullback`)**:
Concrete 2-element (`Bool`) instantiation showing `bathtubPMF` satisfies unconditional `f`-privacy
and LP optimality, and `backward_canonical_pullback` yields exact 2-round tensor composition. -/
theorem witness_bathtub_and_backward_pullback :
    let hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    let f := epsDeltaSymTradeoff (Real.log 2) 0
    let hf := isContinuousTradeoff_epsDeltaSym hlog2 le_rfl
    let P := witnessBernBoolPMF (1 / 2) ⟨by norm_num, by norm_num⟩
    let E : Bool → ℝ := boolToReal
    (∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoffFn P.toMeasure (bathtubPMF P f hf.1 E).toMeasure α) ∧
    (∀ Q' : PMF Bool, (∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeoffFn P.toMeasure Q'.toMeasure α) →
      pmfExpect Q' E ≤ pmfExpect (bathtubPMF P f hf.1 E) E) ∧
    (∀ α ∈ Icc (0 : ℝ) 1,
      tensorTradeoff 2 (fun _ => f) (fun _ => hf) α ≤
        tradeoffFn
          (adaptiveTranscriptPMF (fun _ _ => P) 2).toMeasure
          (adaptiveTranscriptPMF (fun _ _ => bathtubPMF P f hf.1 E) 2).toMeasure α) := by
  intro hlog2 f hf P E
  have hbt := bathtub_fdp P hf.1 E
  refine ⟨hbt, ?_, ?_⟩
  · intro Q' hQ'
    exact bathtub_lp_optimal P Q' hf.1 (fun y => boolToReal_mem_Icc y) hQ'
  · exact backward_canonical_pullback (fun _ _ => P) (fun _ _ => bathtubPMF P f hf.1 E) 2
      (fun _ => f) (fun _ => hf) (fun _ _ _ α hα => hbt α hα)

/-- **Anti-Gaming Negative Control (`unnoised_transcript_fails_boolCircuit_compFDP`)**:
Deterministic unnoised transcripts `P_det = pure (all-false)` vs `Q_det = pure (all-true)` over
`k(κ) = κ + 1` rounds of `1`-bit outputs FAIL `CompFDP (RandPolyBoolCircuits (fun κ => κ + 1) (fun _ => 1))`
for BOTH `G_{√(κ+1)}` and `f_{log 2, 0}^{⊗(κ+1)}`, proved by exhibiting the concrete 0-gate wire-0
distinguisher inside `RandPolyBoolCircuits`. This confirms `RandPolyBoolCircuits` is genuinely
non-vacuous and catches unnoised leakage. -/
theorem unnoised_transcript_fails_boolCircuit_compFDP :
    let k : ℕ → ℕ := fun κ => κ + 1
    let ℓ : ℕ → ℕ := fun _ => 1
    let P_det : ∀ κ, Measure (Fin (k κ) → Fin (ℓ κ) → Bool) :=
      fun κ => (PMF.pure (fun (_ : Fin (k κ)) (_ : Fin (ℓ κ)) => false)).toMeasure
    let Q_det : ∀ κ, Measure (Fin (k κ) → Fin (ℓ κ) → Bool) :=
      fun κ => (PMF.pure (fun (_ : Fin (k κ)) (_ : Fin (ℓ κ)) => true)).toMeasure
    ¬ CompFDP (RandPolyBoolCircuits k ℓ) P_det Q_det
        (fun κ => gaussianTradeoff (Real.sqrt ((k κ : ℕ) : ℝ))) ∧
    ¬ CompFDP (RandPolyBoolCircuits k ℓ) P_det Q_det
        (fun κ => tensorTradeoff (k κ)
          (fun _ => epsDeltaSymTradeoff (Real.log 2) 0)
          (fun _ => isContinuousTradeoff_epsDeltaSym (Real.log_nonneg (by norm_num)) le_rfl)) := by
  intro k ℓ P_det Q_det
  let wire0 : ∀ κ, BinaryObserver (Fin (k κ) → Fin (ℓ κ) → Bool) := fun κ =>
    ⟨fun z => boolToReal (z 0 0),
     measurable_boolToReal.comp ((measurable_pi_apply 0).comp (measurable_pi_apply 0)),
     fun z => boolToReal_mem_Icc (z 0 0)⟩
  have hwire0_mem : wire0 ∈ RandPolyBoolCircuits k ℓ := by
    refine ⟨fun _ => Unit, fun _ => inferInstance, fun _ => Measure.dirac (), fun _ => inferInstance,
      fun κ _ => ⟨[], 0, trivial, by simp [k, ℓ]⟩, fun _ => 0,
      fun _ _ => measurable_const, fun κ z => ?_, fun _ => le_rfl,
      ⟨1, 0, zero_lt_one, fun _ => by simp⟩, fun _ _ => by simp [BoolCircuit.size]⟩
    have hev : (⟨[], 0, trivial, by simp [k, ℓ]⟩ : BoolCircuit (k κ * ℓ κ)).eval (flattenTranscript z) =
        z 0 0 := by
      simp [BoolCircuit.eval, evalWire, flattenTranscript, splitFlatIdx, k, ℓ]
    simp [wire0, hev]
  have hT0 : ∀ κ,
      tradeoffFn ((wire0 κ).pushMeasure (P_det κ)) ((wire0 κ).pushMeasure (Q_det κ)) 0 = 0 := by
    intro κ
    have hp0 : (wire0 κ).prob (P_det κ) = 0 := by
      unfold BinaryObserver.prob P_det
      rw [PMF.toMeasure_pure, integral_dirac]
      simp [wire0, boolToReal]
    have hq1 : (wire0 κ).prob (Q_det κ) = 1 := by
      unfold BinaryObserver.prob Q_det
      rw [PMF.toMeasure_pure, integral_dirac]
      simp [wire0, boolToReal]
    unfold BinaryObserver.pushMeasure
    rw [hp0, hq1]
    have : IsProbabilityMeasure (bernMeasure 1) := bernMeasure_isProbability ⟨zero_le_one, le_rfl⟩
    exact le_antisymm
      (by linarith [tradeoffFn_bernMeasure_le_vertex (p := 0) (q := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩])
      (tradeoffFn_nonneg (bernMeasure 0) (bernMeasure 1) le_rfl)
  have hrefute : ∀ (f : ℕ → ℝ → ℝ), (∀ κ, f κ 0 = 1) →
      ¬ CompFDP (RandPolyBoolCircuits k ℓ) P_det Q_det f := by
    intro f hf0 hcomp
    obtain ⟨ν, _, hn, hb⟩ := hcomp wire0 hwire0_mem
    obtain ⟨K, hK⟩ := hn 1
    have h1 := hK (K + 1) (by omega)
    have h2 := hb (K + 1) 0 ⟨le_rfl, zero_le_one⟩
    rw [hf0 (K + 1), hT0 (K + 1)] at h2
    have h3 : (1 : ℝ) - ν (K + 1) ≤ 0 := (le_max_right _ _).trans h2
    have h4 : 1 / (((K + 1 : ℕ) : ℝ) + 1) ^ 1 < 1 := by
      rw [pow_one, div_lt_one (by positivity)]
      push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    linarith
  refine ⟨hrefute _ (fun κ => gaussianTradeoff_zero_eq_one _), hrefute _ (fun κ => ?_)⟩
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hf := isContinuousTradeoff_epsDeltaSym hlog2 le_rfl
  have hf0 : epsDeltaSymTradeoff (Real.log 2) 0 0 = 1 := by
    unfold epsDeltaSymTradeoff
    rw [mul_zero, sub_zero, sub_zero, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hQ_ac : canonicalQ (epsDeltaSymTradeoff (Real.log 2) 0) hf ≪ canonicalP := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hPs => ?_
    have hT0_pair : tradeoffFn canonicalP (canonicalQ (epsDeltaSymTradeoff (Real.log 2) 0) hf) 0 = 1 := by
      rw [tradeoffFn_canonicalPair _ hf 0 ⟨le_rfl, zero_le_one⟩, hf0]
    have hle : tradeoffFn canonicalP (canonicalQ (epsDeltaSymTradeoff (Real.log 2) 0) hf) 0 ≤
        1 - (canonicalQ (epsDeltaSymTradeoff (Real.log 2) 0) hf).real s := by
      unfold tradeoffFn
      refine csInf_le ?_ ?_
      · refine ⟨0, ?_⟩
        rintro r ⟨φ, hφm, hφ01, -, rfl⟩
        have h1 : ∫ x, φ x ∂canonicalQ (epsDeltaSymTradeoff (Real.log 2) 0) hf ≤
            ∫ _, (1 : ℝ) ∂canonicalQ (epsDeltaSymTradeoff (Real.log 2) 0) hf :=
          integral_mono (Integrable.of_bound hφm.aestronglyMeasurable 1
            (ae_of_all _ fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]; exact (hφ01 x).2))
            (integrable_const 1) fun x => (hφ01 x).2
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
        linarith
      · refine ⟨s.indicator (1 : ℝ → ℝ), measurable_const.indicator hs, fun x => ?_, ?_, ?_⟩
        · by_cases hx : x ∈ s <;> simp [hx]
        · rw [integral_indicator_one hs, Measure.real, hPs, ENNReal.toReal_zero]
        · rw [integral_indicator_one hs]
    rw [hT0_pair] at hle
    have hq_zero : (canonicalQ (epsDeltaSymTradeoff (Real.log 2) 0) hf).real s = 0 :=
      le_antisymm (by linarith) measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hq_zero |>.resolve_right (measure_ne_top _ _)
  have hpi_ac : ∀ (n : ℕ),
      (Measure.pi fun _ : Fin n => canonicalQ (epsDeltaSymTradeoff (Real.log 2) 0) hf) ≪
      (Measure.pi fun _ : Fin n => canonicalP) := by
    intro n
    induction n with
    | zero =>
      refine Measure.AbsolutelyContinuous.mk fun s hs hPs => ?_
      by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ s
      · have hs_univ : s = Set.univ := by ext x; simp [Subsingleton.elim x Fin.elim0, h0]
        rw [hs_univ, measure_univ] at hPs
        exact absurd hPs one_ne_zero
      · have hs_empty : s = ∅ := by ext x; simp [Subsingleton.elim x Fin.elim0, h0]
        rw [hs_empty, measure_empty]
    | succ m ih =>
      have heq : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
          (Measure.pi fun _ : Fin (m + 1) => μ) =
            (μ.prod (Measure.pi fun _ : Fin m => μ)).map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm := by
        intro μ _
        have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
        exact hmp.symm.map_eq.symm
      rw [heq (canonicalQ (epsDeltaSymTradeoff (Real.log 2) 0) hf), heq canonicalP]
      exact (hQ_ac.prod ih).map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.measurable
  apply le_antisymm
  · exact validTradeoff_f_zero_le_one (isContinuousTradeoff_tensorTradeoff _ _ _).1
  · unfold tensorTradeoff tradeoffFn
    refine le_csInf ?_ ?_
    · exact ⟨1, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, by simp, by simp⟩
    rintro r ⟨φ, hφm, hφ01, hφP, rfl⟩
    have hintP : Integrable φ (Measure.pi fun _ : Fin (k κ) => canonicalP) :=
      Integrable.of_bound hφm.aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 x).1]; exact (hφ01 x).2)
    have hP0 : ∫ x, φ x ∂(Measure.pi fun _ : Fin (k κ) => canonicalP) = 0 :=
      le_antisymm hφP (integral_nonneg fun x => (hφ01 x).1)
    have haeP : φ =ᵐ[Measure.pi fun _ : Fin (k κ) => canonicalP] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => (hφ01 x).1) hintP).mp hP0
    have haeQ : φ =ᵐ[Measure.pi fun _ : Fin (k κ) => canonicalQ (epsDeltaSymTradeoff (Real.log 2) 0) hf] 0 :=
      (hpi_ac (k κ)).ae_eq haeP
    rw [integral_congr_ae haeQ, Pi.zero_def, integral_zero, sub_zero]

/-- **Anti-Gaming Negative Control (`zero_measure_not_probApproxDP_paper03`)**:
The zero measure fails `DPTheory.ProbApproxDP` on any nonempty domain, confirming that
probability-measure-enforced DP definitions cannot be trivially satisfied by the zero measure. -/
theorem zero_measure_not_probApproxDP_paper03 {α β : Type*} [Nonempty α] [MeasurableSpace β]
    (Adj : α → α → Prop) (ε δ : ℝ) :
    ¬ ProbApproxDP (fun _ : α => (0 : Measure β)) Adj ε δ := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty α›
  have h1 : (0 : Measure β) Set.univ = 1 := (h.1 x).measure_univ
  simp at h1

end SpecAuditWitnesses

end Paper03
end DPTheory

/-!
## Exhaustive Axiom Printouts and Automated Allowlist Gate (`{propext, Classical.choice, Quot.sound}`)
-/

#print axioms DPTheory.Paper03.tradeoffModulus_bound
#print axioms DPTheory.Paper03.tradeoffModulus_epsDeltaSym
#print axioms DPTheory.Paper03.tradeoffModulus_epsDeltaSym_exp_neg
#print axioms DPTheory.Paper03.hasPolyLogInvModulus_epsDeltaSym
#print axioms DPTheory.Paper03.tradeoffFn_bernMeasure_ge
#print axioms DPTheory.Paper03.binary_observer_tradeoff_iff
#print axioms DPTheory.Paper03.binary_observer_epsDelta_iff
#print axioms DPTheory.Paper03.approxDP_iff_binary_observer_epsDelta
#print axioms DPTheory.Paper03.tradeoffFn_bernoulliMixKernel_le
#print axioms DPTheory.Paper03.isBernoulliMixtureClosed_nat_markov
#print axioms DPTheory.Paper03.observerTradeoff_convex_and_lipschitz
#print axioms DPTheory.Paper03.canonicalQ_Iic
#print axioms DPTheory.Paper03.canonicalP_Iic
#print axioms DPTheory.Paper03.canonicalP_eq_volume_restrict_Icc
#print axioms DPTheory.Paper03.tradeoffFn_canonicalPair
#print axioms DPTheory.Paper03.continuousOn_tradeoffFn
#print axioms DPTheory.Paper03.isValidTradeoff_tensorTradeoff
#print axioms DPTheory.Paper03.isContinuousTradeoff_tensorTradeoff
#print axioms DPTheory.Paper03.tensorTradeoff_id
#print axioms DPTheory.Paper03.tensorTradeoff_one
#print axioms DPTheory.Paper03.gaussianTradeoff_one_sub_cdf
#print axioms DPTheory.Paper03.tradeoffModulus_gaussianTradeoff_exp_neg
#print axioms DPTheory.Paper03.hasPolyLogInvModulus_gaussian
#print axioms DPTheory.Paper03.tensorTradeoff_gaussian
#print axioms DPTheory.Paper03.tensorTradeoff_gaussian_const
#print axioms DPTheory.Paper03.bathtub_fdp
#print axioms DPTheory.Paper03.bathtub_superlevel_prob
#print axioms DPTheory.Paper03.bathtub_layer_cake_gap
#print axioms DPTheory.Paper03.bathtub_lp_optimal
#print axioms DPTheory.Paper03.bathtub_isGreatest_expect
#print axioms DPTheory.Paper03.hoeffding_empirical_tail
#print axioms DPTheory.Paper03.empirical_overshoot_variance_bound
#print axioms DPTheory.Paper03.horizontal_shift_expected_gap
#print axioms DPTheory.Paper03.horizontal_shift_threshold_extraction_tight
#print axioms DPTheory.Paper03.horizontal_shift_threshold_extraction
#print axioms DPTheory.Paper03.uniform_mc_threshold_extraction
#print axioms DPTheory.Paper03.adaptiveTranscriptPMF_toMeasure_eq_adaptivePi
#print axioms DPTheory.Paper03.backward_canonical_pullback
#print axioms DPTheory.Paper03.hybrid_step_identity
#print axioms DPTheory.Paper03.hybrid_telescope_identity
#print axioms DPTheory.Paper03.exact_k_round_hybrid_dichotomy
#print axioms DPTheory.Paper03.bounded_class_k_round_tensor_composition
#print axioms DPTheory.Paper03.abstract_class_poly_round_composition
#print axioms DPTheory.Paper03.polySize_threshold_closure
#print axioms DPTheory.Paper03.SuffixMechanismSamplers.law_runSuffix
#print axioms DPTheory.Paper03.scoreOfCircuit_realSuffixCircuit
#print axioms DPTheory.Paper03.poly_round_comp_fdp_composition
#print axioms DPTheory.Paper03.poly_round_comp_gdp_composition
#print axioms DPTheory.Paper03.poly_round_comp_gdp_const_composition
#print axioms DPTheory.Paper03.poly_round_comp_epsDelta_composition
#print axioms DPTheory.Paper03.exists_boolCircuit
#print axioms DPTheory.Paper03.exists_boolCircuit_threshold
#print axioms DPTheory.Paper03.boolCircuitCostModel
#print axioms DPTheory.Paper03.boolCircuit_suffixCompose_size_le
#print axioms DPTheory.Paper03.boolCircuit_poly_round_comp_fdp_composition
#print axioms DPTheory.Paper03.boolCircuit_hround_of_unconditional
#print axioms DPTheory.Paper03.boolCircuit_poly_round_comp_gdp_composition
#print axioms DPTheory.Paper03.boolCircuit_poly_round_comp_gdp_const_composition
#print axioms DPTheory.Paper03.boolCircuit_poly_round_comp_epsDelta_composition
#print axioms DPTheory.Paper03.decryptable_transcript_reveals_input
#print axioms DPTheory.Paper03.unbounded_M2_breaks_comp_k2
#print axioms DPTheory.Paper03.plaintext_fails_ind_cpa
#print axioms DPTheory.Paper03.witness_ind_cpa_poly_circuit_composition
#print axioms DPTheory.Paper03.toy_xor_encryption_broken_by_two_input_circuit
#print axioms DPTheory.Paper03.prop1_nonvacuous
#print axioms DPTheory.Paper03.witness_boolCircuit_theorem1_fdp
#print axioms DPTheory.Paper03.witness_boolCircuit_cor1_gdp_const
#print axioms DPTheory.Paper03.witness_boolCircuit_cor1_gdp_heterogeneous
#print axioms DPTheory.Paper03.witness_boolCircuit_cor_epsDelta
#print axioms DPTheory.Paper03.witness_bathtub_and_backward_pullback
#print axioms DPTheory.Paper03.unnoised_transcript_fails_boolCircuit_compFDP
#print axioms DPTheory.Paper03.zero_measure_not_probApproxDP_paper03

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe && !(c.toString.endsWith ".ctorIdx._impl") then
      throwError "Paper03 audit gate failed: unsafe declaration {c}"
    if ci.isPartial && !(c.toString.endsWith "._unsafe_rec") then
      throwError "Paper03 audit gate failed: partial declaration {c}"
    if let some impl := Lean.Compiler.getImplementedBy? env c then
      unless impl == c.str "_impl" && c.toString.endsWith ".ctorIdx" do
        throwError "Paper03 audit gate failed: @[implemented_by] declaration {c} -> {impl}"
    if Lean.isExtern env c then
      throwError "Paper03 audit gate failed: @[extern] declaration {c}"
    match ci with
    | .axiomInfo _ =>
      throwError "Paper03 audit gate failed: custom axiom {c} declared in module"
    | .opaqueInfo _ =>
      throwError "Paper03 audit gate failed: opaque declaration {c} declared in module"
    | _ => pure ()
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Paper03 audit gate failed: {c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "Paper03 audit gate failed: no declarations checked"
  logInfo m!"Paper03_CompFDP automated axiom gate PASSED: {checked} declarations checked; all axioms ⊆ \{propext, Classical.choice, Quot.sound}; zero user-written unsafe/partial/opaque/implemented_by/extern (exempting only compiler-generated ._unsafe_rec and *.ctorIdx._impl)."
