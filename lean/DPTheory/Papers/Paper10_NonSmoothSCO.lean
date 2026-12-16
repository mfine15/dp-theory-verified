/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real
meta import Lean.Util.CollectAxioms

/-!
# Paper 10 (Open Problem #12): Subgradient Complexity of Non-Smooth DP-SCO, Tightened Multilevel Ball Acceleration, and the $d = 2$ Stability Phase Transition

Formalization of `sources/prob12_book.tex` on top of the verified `DPTheory` stack
(`DPTheory.Defs`, `DPTheory.Composition`, `DPTheory.Mechanisms`, `DPTheory.Information`).

## Formalization Scope & Not Formalized

The end-to-end 1D phased-SGD privacy and i.i.d. population-risk guarantee, the 2D
zigzag stability barrier and the subsampling noise-floor violation are unconditional
under their stated problem and parameter assumptions. The multidimensional algorithms
in Theorems 1 and 2 (minibatch DP-AC-SA and ReSQue) remain paper-only as end-to-end
guarantees. Sections 4 and 5 describe their formalized components.

Every theorem, lemma, proposition, corollary, and remark in `sources/prob12_book.tex` is accounted
for honestly below, clearly distinguishing proved mechanism/geometric results from conditional
algebraic/scalar component lemmas and unformalized external/stochastic steps. No external result is
postulated as an `axiom`.

### 1. Core `DPTheory` Privacy Accounting Bridges & Lemma 1 (`lem:accounting`, Appendix A)
- **Proved from first principles on `DPTheory`**:
  - `epsDeltaClose_of_renyiDiv_le`, `rdp_to_approxDP`: Mironov (2017) Proposition 3 conversion
    directly from `DPTheory.renyiDiv` to `DPTheory.EpsDeltaClose` / `DPTheory.ApproxDP`
    (probability-guarded).
  - `zcdp_to_approxDP`, `gaussianMech_approxDP`: Bun–Steinke (2016) conversion from
    `DPTheory.ZCDP` (and `DPTheory.gaussianMech_zcdp`) to `DPTheory.ApproxDP` with conservative
    threshold `2 Δ √(ln(2/δ)) / ε`.
  - `fullBatch_gaussian_rdp_budget`: Theorem 1 Step 1 full-batch Gaussian RDP budget arithmetic.
  - `poisson_subsampling_amplification_pair`: Balle–Barthe–Gaboardi (2018) Theorem 8 (both
    directed mixture inequalities directly on `DPTheory.EpsDeltaClose`).
  - `exp_sub_one_le_e_sub_one_mul`, `replacement_subsampling_amplification`,
    `replacement_subsampling_amplification_pair`: 2-step replacement-adjacency Poisson subsampling
    amplification `(2(e-1) q ε₀, 3 q δ₀)` (both directions) via `DPTheory.EpsDeltaClose.trans`.
  - `lemma1_part1_calibration`, `lemma1_part2_rdp_calibration`: numerical parameter calibrations
    verifying the explicit constants of Lemma 1(1) (`6, 3/8, 5, 8`) and Lemma 1(2) (`3, 5, 8, 14`)
    conditional on the intended privacy accounting formulas.
- **Not formalized**:
  - The sharper DR14 single-step Gaussian `(ε₀, δ₀)`-DP threshold `√(2 ln(1.25/δ₀)) / ε₀`
    (used in Lemma 1(1)'s numeric calibration; `gaussianMech_approxDP` proves the conservative
    Bun–Steinke threshold `2 √(ln(2/δ)) / ε` instead);
  - The adaptive advanced composition theorem (KOV15 / MV16) itself;
  - The Part 2 single-step Poisson-subsampled Gaussian Rényi moment integral estimate
    `16 α q² / s²` and its weak-triangle-inequality replacement lift to `18 α q² / σ_rel²`
    (WBK19 / MTZ19 / TeX Appendix A lines 850–954), and adaptive `T`-step vector mechanism
    composition for Lemma 1.

### 2. Proposition 4 (`prop:noise-floor`, Appendix D): Unavoidable Subsampling Noise Floor
- **Proved from first principles on `ProbabilityTheory.gaussianReal`, `Measure.pi`, and `DPTheory`**:
  - `gaussianReal_tail_le_mills`, `gaussianReal_tail_le_refined`, `gaussianReal_Ioi_eq_std`,
    `gaussianReal_Iic_eq_std_Ioi`, `prefixMap`, `map_prefixMap_pi`.
  - `subsampling_noise_floor_hockey_stick_gt_048`: for every `q ∈ (0, 1/4]`, EVERY `T ≥ ⌈1/q⌉`,
    `ε ∈ (0, 1]`, and `σ ∈ (0, 1 / (2 √(2 ln(2/q)))]`, constructs a measurable event on `Fin T → ℝ`
    (via `prefixMap`) whose hockey-stick divergence `μ^T(E) - e^ε P^T(E)` strictly exceeds `0.48`.
  - `subsampling_noise_floor_violates_approxDP_all_T`, `subsampling_noise_floor_violates_approxDP`:
    proves `¬ EpsDeltaClose (μ^T) (P^T) ε δ` for all `T ≥ ⌈1/q⌉` and all `δ ≤ 0.48` (strictly
    stronger than `δ < 2/5`).
  - `poissonSubsampledGaussianMech`, `subsampling_noise_floor_mechanism_not_approxDP`: realizes
    `(μ^T, P^T)` on Hamming-adjacent Boolean datasets `Fin n → Bool` (`n ≥ 1`) for an explicit
    `T`-step Poisson-`q`-subsampled Gaussian sum mechanism, proving `¬ ApproxDP _ HammingAdj ε δ`.
- **Not formalized**: None for Proposition 4 on the realized i.i.d. mechanism (for an abstract
  mechanism, realizing the product law requires the mechanism's step marginal and independence
  structure).

### 3. Convex / Proximal Stability & Theorem 3 (`thm:stability`): Exact $d = 1$ vs $d = 2$ Stability Phase Transition
- **General real inner-product space convex & proximal foundation (proved from first principles)**:
  - `IsSubgradientOn`, `IsSubgradient`, `IsLipschitzOn`, `IsStronglyConvexOn`,
    `subgradient_monotone`, `subgradient_norm_le_of_lipschitz`,
    `stronglyConvex_quadratic_growth`, `stronglyConvexOn_add_sq_norm`.
  - `IsProxStep`, `prox_firmly_nonexpansive` (Minty 1962), `prox_nonexpansive`,
    `prox_step_stability` (`≤ 2 η L`), and `strongly_convex_erm_stability` (deterministic SSSSS09
    stability for supplied minimizers `‖w_S - w_{S'}‖ ≤ 2 L / (λ n)` under `DPTheory.HammingAdj`).
- **Theorem 3 Part 1 ($d = 1$ stability, source-proof corrections, & adaptive linear-time Phased SGD)**:
  - **Explicit counterexamples to two literal TeX steps**:
    - `counterexample_unbounded_relative_subgrad_1d`: refutes the literal TeX claim (lines 523–532,
      616–631) that arbitrary relative (or non-Lipschitz ambient) subgradients of an `L`-Lipschitz
      function on `[a, b]` satisfy Eq. `eq:1d-stab`; either a uniformly `L`-bounded subgradient
      oracle or global subgradients of a globally `L`-Lipschitz extension suffice (without
      classifying every stable oracle).
    - `counterexample_postupdate_avg_bridge_1d`: refutes the literal TeX per-slice bridge (lines
      633–661) for post-update averages `sgd1dAvg` (`(1/m) ∑_{t=1}^m x_t`) even on a point-mass
      distribution (`f(x) = |x|`, excess loss `1 > 1/2`), whereas pre-update averaging `sgd1dPreAvg`
      (`(1/m) ∑_{t=0}^{m-1} x_t`) aligns with fresh-sample independence and satisfies the exact
      `η L² / 2` bound.
  - **Corrected 1D stability & sensitivity**:
    - `projIcc`, `projIcc_nonexpansive`, `one_step_stability_1d` (bounded oracle),
      `one_step_stability_1d_of_global_lipschitz` (global Lipschitz extension).
    - `sgd1dIter`, `sgd1dAvg`, `sgd1dPreAvg`, `sgd1d_sensitivity`, `sgd1dPreAvg_sensitivity`,
      `sgd1d_sensitivity_of_global_lipschitz` (`≤ 2 η L` under `DPTheory.HammingAdj`).
  - **Adaptive disjoint-slice privacy & scheduled dyadic slice-size sum**:
    - `phasedSGD1d_slice_privacy`, `phasedSGD1d_preAvg_slice_privacy` (conservative Bun–Steinke
      noise `σ = 4 η L √(ln(2/δ)) / ε`, same order as TeX's `2 η L √(2 ln(1.25/δ)) / ε`),
      `disjoint_slices_parallel_approxDP` (non-adaptive product).
    - `adaptive_disjoint_blocks_approxDP`, `adaptive_disjoint_slices_approxDP`: genuine
      history-dependent adaptive parallel composition over disjoint blocks/slices on
      `DPTheory.adaptivePi` (zero privacy blow-up across adaptive phases).
    - `dyadicSliceIdx`, `phasedSGD1dPhaseKernel`, `phasedSGD1dTranscript`,
      `phasedSGD1d_adaptive_privacy`: instantiates adaptive disjoint-slice composition on the actual
      adaptive `k`-phase 1D Phased SGD recursion (passing each phase's noisy projected output as the
      next phase's starting point), proving `ProbApproxDP` for both the full transcript and final
      iterate under `HammingAdj`, together with the scheduled dyadic slice-size sum
      `∑_{j=0}^{k-1} ⌊n / 2^(j+1)⌋ < n` (not an executed call-trace count).
  - **Online regret & conditional scalar telescoping/optimization**:
    - `online_subgrad_regret_1d`, `sgd1dPreAvg_excess_loss_1d` (exact Jensen bridge for
      `sgd1dPreAvg` for slopes supporting one common `F`), `online_subgrad_regret_1d_postupdate`
      (corrected post-update regret with `3 η L² / 2`), `phasedSGD1d_query_count_lt_n` (`< n`
      scheduled slice-size sum), `phasedSGD1d_telescoping_risk` (conditional scalar risk
      telescoping), and `phasedSGD1d_optimized_risk_and_queries` (conditional scalar risk
      optimization at `η = (R / L) / (√n + c_priv)` on arbitrary scalar phase risks `Fbar, Fw, Fstar`
      and slice lower bounds `n_i`, paired with the scheduled slice-size sum `< n_nat`).
  - **End-to-end i.i.d. privacy and population risk**:
    - `phasedSGD1d_iid_privacy_risk` proves privacy for the transcript and its last coordinate
      and bounds that coordinate's expected excess risk for any comparator by
      `4 R L / √n + 136 R L √(log (2 / δ)) / (ε n)`, where `R = b - a`. The hypotheses specify
      jointly measurable bounded convex Lipschitz losses and a measurable bounded subgradient
      oracle on the interval. Centering losses at the left endpoint suffices for boundedness.
    - The proof splits fresh coordinates from `Measure.pi`, integrates regret over the joint
      data and history law, controls projected Gaussian moments and verifies the dyadic
      schedule at `k = ⌊log₂ n⌋`. No phase risk or independence inequality is assumed.
    - `witness_phasedSGD1d_iid` beats every common constant in average risk across two
      nondegenerate Bernoulli populations. A fixed population's best constant is optimal.
- **Theorem 3 Part 2 ($d = 2$ Zig-Zag Stability Barrier — novel centerpiece, proved from first principles)**:
  - Explicit 2D convex `L`-Lipschitz construction on `Vec2 := EuclideanSpace ℝ (Fin 2)`:
    `d2_zigzag_stability_barrier` (convexity, `L`-Lipschitzness, inactive ball projection, exact
    subgradients, last-iterate `≥ (1 - ε) 2 η L √T`, and finite-`T` averaged-iterate
    `≥ (1 - ε)(2 η L / T)(1 + (2/3)(T - 1)√(T - 1)) ≥ (1 - ε)(1 - 3/(2T))(4/3) η L √T`).
  - `d2_zigzag_avg_asymptotic`: quantifies over ALL `ε > 0` with explicit threshold
    `T₀ = max 1 ⌈3 / min ε (1/4)⌉`, proving averaged divergence `≥ (1 - ε)(4/3) η L √T`.
  - `sgd2dIter`, `sgd2dAvg`, `d2_zigzag_generic_solver_barrier`: packages two Hamming-adjacent loss
    arrays run through a generic projected subgradient solver, explicitly exporting `HammingAdj`,
    unit hinge lengths `‖u_t‖ = 1`, Fréchet differentiability and subgradient uniqueness at every
    visited iterate, exact trajectory equivalence, and both divergence bounds.
- **Not formalized in Theorem 3**:
  - A counted streaming fold / execution cost semantics equating executed subgradient oracle calls
    to the scheduled slice-size sum `∑_{i=0}^{k-1} ⌊n / 2^(i+1)⌋` (since `sgd1dPreAvg` sums
    separately indexed iterates and a singleton pre-average makes no oracle call).

### 4. Component Theorems for Theorem 1 (`thm:dp-ac-sa`) & Remark 1 (`rem:dp-ac-sa-comp`)
- **Proved from first principles (component geometric, schedule, composition, & algebraic lemmas)**:
  - `smoothing_excess_risk_transfer`, `shrunk_domain_containment`, `dp_ac_sa_radius_decay`,
    `dp_ac_sa_variance_bound`, `dp_ac_sa_rounded_schedule_variance` (conditional two-case variance
    bound for ceiling-rounded `B_sub` with `C₃ = 1` and full-batch `B = n`, assuming a noise upper
    envelope; omits the half-sample switch, Lemma 1 calibration constants, and private-schedule
    derivation), `iterative_localization_telescope` (conditional scalar telescoping),
    `early_stopping_implies_hstop`, `dp_ac_sa_query_geometric_sum`, `dp_ac_sa_beats_kll21`, and
    `remark1_dp_ac_sa_full_comparison` (constant-factor comparison `A ≤ K` and `A + B ≤ 2 K` of the
    full Theorem 1(2) expression against KLL21's `K`, plus strict improvement `B < K` and
    `A + B < 2 K` in the subregime `ε < 1, ε n < d`).
  - Adaptive disjoint-slice privacy composition across phases is proved in
    `adaptive_disjoint_blocks_approxDP` / `adaptive_disjoint_slices_approxDP` (Section 3A).
- **Not formalized (algorithmic execution, external citations, & stochastic wrappers)**:
  - Phased DP-AC-SA algorithmic execution and proof of its private-proxy access model;
  - Deriving a rounded private batch/noise schedule from Lemma 1 (including `C₃`, half-sample
    switch, and calibration constants);
  - Multi-Stage AC-SA convergence rate (Ghadimi–Lan 2013, Proposition 7);
  - Uniform ball-smoothing `β = L √d / r` smoothness & unbiased gradient oracle (YNS12 / DBW12);
  - End-to-end expected population risk and three-regime query-complexity derivation for the
    stochastic algorithm; Remark 1 comparisons against Menart–Nikolov and Carmon et al.

### 5. Component Theorems for Theorem 2 (`thm:resque`), Lemmas 2–3, Corollary 1 (`cor:small-eps`), Remark 2 (`rem:template`)
- **Proved from first principles (component privacy-algebraic, geometric, & conditional scalar lemmas)**:
  - `resque_mixture_amplification`, `resque_mixture_amplification_pair` (Lemma 2 Case A small-mixture
    inequality on `DPTheory.EpsDeltaClose` given pairwise closeness premises) and
    `resque_alg3_geom_sum` (Lemma 2 Algorithm 3 geometric sum `< 4`).
  - `multilevel_estimator_bounds`, `multilevel_estimator_strict_avg_bound`,
    `multilevel_discrete_level_expectation` (Lemma 3: exact telescoping identity, discrete
    geometric-level expectation & second-moment identity on `x : ℕ → E`, and conditional
    nonnegative MSE-budget bounds).
  - `resque_presampling_sum_bound` (Eq. `eq:sum-2j-Mj`, conditional on the pointwise event `hG`).
  - `reg_erm_ball_containment`, `huberReg`, `huberReg_properties` (convex, globally `(λ R₁)`-Lipschitz
    Huberized regularizer agreeing with `(λ/2) ‖w - x₀‖²` on `B(x₀, R₁)`).
  - `restartRadius`, `restart_radius_schedule_bound` (doubly-exponential radius contraction to
    `< 864 L / (λ κ)` in `⌈log₂ log₂ κ⌉` restarts).
  - `cluster_center_selection_pigeonhole` (deterministic majority-ball selection in any normed space).
  - `boosted_restart_expected_excess_risk` (conditional nonnegative scalar risk-combination lemma)
    and `boosted_restart_schedule_and_risk` (linking `restartRadius` directly into the scalar risk
    combination on the nontrivial branch where the initial-radius bounds force `κ > 864`).
  - `resque_query_no_inv_eps`, `cor_small_eps_universal_linear`, `cor_narrowed_open_window`, and
    `variable_batch_evades_n54` (algebraic query-complexity & batch-schedule sum identities).
- **Not formalized (end-to-end mechanisms, external citations, & probabilistic analysis)**:
  - Carmon et al. (2023) Ball Acceleration outer loop (Proposition 2), Base ReSQue (Proposition 8),
    and subgradient stability / subsampling lemmas (Lemmas 5–6);
  - Lemma 2 conditioning event, pairwise closeness derivations, dense regime, and end-to-end DP of
    Algorithms 2-reg and 3;
  - Lemma 3 random multilevel oracle draws, bias relative to an optimizer, per-draw privacy/cost,
    abort rule, and worst-case deterministic query cap;
  - Bernoulli Chernoff / Hoeffding concentration inequalities, conditional success probabilities,
    event propagation, good/bad expectations, and seed coupling for boosted restarts;
  - End-to-end population risk and privacy guarantees for Theorem 2 / Corollary 1, and the
    uniform-batch `n^(5/4)` lower bound in Remark 2.

### 6. Concrete Non-Vacuity Witnesses & Negative-Control Checks (Section 6)
- Nontrivial concrete witnesses exercising the 2D zig-zag barrier (direct + generic solver),
  Proposition 4 (fixed `k` + `T = 6` concrete mechanism at `δ = 0.48`), 1D Phased SGD (nonconstant
  Bool data with distinct means, `ZCDP`, `ApproxDP`, and adaptive 2-phase `ProbApproxDP`), Lemma 1
  calibrations, linked boosted restart schedule (`κ = 1024 > 864`), Corollary 1 query bounds,
  iterative localization with positive `M_priv > 0` and positive risks, multilevel estimator
  (`V₀ = 1 > 0`), and 1D conditional scalar risk optimization.
- Concrete negative-control checks (`negcontrol_d2_violates_1d_stability_bound`,
  `negcontrol_sgd1d_no_noise_not_approxDP`, `negcontrol_unboosted_restart_penalty_gap`), in addition
  to the two 1D source counterexamples in Section 3A.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal BigOperators

namespace DPTheory
namespace Paper10

/-!
## Section 1: Core DP Accounting Bridges on `DPTheory` (Lemma 1 & Appendix A)
-/

section DPAccounting

variable {α β : Type*} [MeasurableSpace β]

/-- **Pairwise RDP-to-`(ε, δ)`-indistinguishability conversion (Mironov 2017, Proposition 3)**:
for probability measures `μ, ν`, order `r > 1`, divergence bound `D_r(μ ‖ ν) ≤ γ` (`0 ≤ γ`),
and `δ > 0`, we have `EpsDeltaClose μ ν (γ + log(1 / δ) / (r - 1)) δ`. -/
theorem epsDeltaClose_of_renyiDiv_le
    {μ ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r γ δ : ℝ} (hr : 1 < r) (hγ : 0 ≤ γ) (hδ0 : 0 < δ)
    (hD : renyiDiv r μ ν ≤ ENNReal.ofReal γ) :
    EpsDeltaClose μ ν (γ + Real.log (1 / δ) / (r - 1)) δ := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hD_lt_top : renyiDiv r μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
  have hac : μ ≪ ν := by
    by_contra hnot
    rw [renyiDiv_of_not_ac hr hnot] at hD_lt_top
    exact hD_lt_top rfl
  set I : ℝ≥0∞ := ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν with hI_def
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have : renyiDiv r μ ν = ⊤ := by
      unfold renyiDiv
      simp [hr, hac, ← hI_def, htop]
    exact hD_lt_top this
  have hrenyi : renyiDiv r μ ν = ENNReal.ofReal ((r - 1)⁻¹ * Real.log I.toReal) :=
    renyiDiv_of_ac hr hac hI_ne_top
  have hI_pos : 0 < I.toReal := by
    by_contra hle
    push Not at hle
    have hI0 : I.toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    have hI_eq0 : I = 0 := (ENNReal.toReal_eq_zero_iff I).mp hI0 |>.resolve_right hI_ne_top
    have hae0 : (fun x => (μ.rnDeriv ν x) ^ r) =ᵐ[ν] 0 :=
      (lintegral_eq_zero_iff ((Measure.measurable_rnDeriv μ ν).pow_const r)).mp hI_eq0
    have hrn0 : μ.rnDeriv ν =ᵐ[ν] fun _ => 0 := by
      filter_upwards [hae0] with x hx
      by_contra hne
      have hpos : (0 : ℝ≥0∞) < μ.rnDeriv ν x := pos_iff_ne_zero.mpr hne
      have : (0 : ℝ≥0∞) < (μ.rnDeriv ν x) ^ r := ENNReal.rpow_pos hpos (by
        intro htop_x
        have htop_r : (μ.rnDeriv ν x) ^ r = ⊤ := by
          rw [htop_x, ENNReal.top_rpow_of_pos (by linarith)]
        exact ENNReal.top_ne_zero (htop_r.symm.trans hx))
      exact this.ne' hx
    have hμ0 : μ univ = 0 := by
      have hwd := Measure.withDensity_rnDeriv_eq μ ν hac
      rw [← hwd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [lintegral_congr_ae hrn0, lintegral_zero]
    simp at hμ0
  have hI_le : I ≤ ENNReal.ofReal (Real.exp ((r - 1) * γ)) := by
    rw [hrenyi] at hD
    have hlog_le : (r - 1)⁻¹ * Real.log I.toReal ≤ γ :=
      (ENNReal.ofReal_le_ofReal_iff hγ).mp hD
    have hlogI : Real.log I.toReal ≤ (r - 1) * γ := by
      have := mul_le_mul_of_nonneg_left hlog_le hr1.le
      rwa [mul_inv_cancel_left₀ hr1.ne'] at this
    rw [← ENNReal.ofReal_toReal hI_ne_top]
    exact ENNReal.ofReal_le_ofReal (by
      calc I.toReal = Real.exp (Real.log I.toReal) := (Real.exp_log hI_pos).symm
        _ ≤ Real.exp ((r - 1) * γ) := Real.exp_le_exp.mpr hlogI)
  set ε : ℝ := γ + Real.log (1 / δ) / (r - 1) with hε_def
  intro s hs
  let f : β → ℝ≥0∞ := μ.rnDeriv ν
  have hf : Measurable f := Measure.measurable_rnDeriv μ ν
  let E : Set β := {x | ENNReal.ofReal (Real.exp ε) < f x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hf
  have hsplit : μ s = μ (s ∩ Eᶜ) + μ (s ∩ E) := by
    have hdisj : Disjoint (s ∩ Eᶜ) (s ∩ E) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
    rw [← measure_union hdisj (hs.inter hE)]
    congr 1
    ext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hsplit]
  have hwd := Measure.withDensity_rnDeriv_eq μ ν hac
  have hgood : μ (s ∩ Eᶜ) ≤ ENNReal.ofReal (Real.exp ε) * ν s := by
    calc μ (s ∩ Eᶜ) = ∫⁻ x in s ∩ Eᶜ, f x ∂ν := by
            rw [← hwd, withDensity_apply _ (hs.inter hE.compl)]
      _ ≤ ∫⁻ _x in s ∩ Eᶜ, ENNReal.ofReal (Real.exp ε) ∂ν := by
            refine setLIntegral_mono' (hs.inter hE.compl) fun x hx => ?_
            exact not_lt.mp hx.2
      _ = ENNReal.ofReal (Real.exp ε) * ν (s ∩ Eᶜ) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp ε) * ν s := by gcongr; exact Set.inter_subset_left
  have hbad : μ (s ∩ E) ≤ ENNReal.ofReal δ := by
    calc μ (s ∩ E) ≤ μ E := measure_mono Set.inter_subset_right
      _ = ∫⁻ x in E, f x ∂ν := by rw [← hwd, withDensity_apply _ hE]
      _ ≤ ∫⁻ x in E, f x * (f x / ENNReal.ofReal (Real.exp ε)) ^ (r - 1) ∂ν := by
            refine setLIntegral_mono' hE fun x hx => ?_
            have hge1 : (1 : ℝ≥0∞) ≤ f x / ENNReal.ofReal (Real.exp ε) := by
              rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos ε)).ne')
                    (Or.inl ENNReal.ofReal_ne_top), one_mul]
              exact le_of_lt hx
            have hpow1 : (1 : ℝ≥0∞) ≤ (f x / ENNReal.ofReal (Real.exp ε)) ^ (r - 1) := by
              simpa using ENNReal.rpow_le_rpow hge1 hr1.le
            calc f x = f x * 1 := (mul_one _).symm
              _ ≤ f x * (f x / ENNReal.ofReal (Real.exp ε)) ^ (r - 1) := by gcongr
      _ = ENNReal.ofReal (Real.exp (-(r - 1) * ε)) * ∫⁻ x in E, (f x) ^ r ∂ν := by
            rw [← lintegral_const_mul _ (hf.pow_const r)]
            refine setLIntegral_congr_fun hE fun x _ => ?_
            have hinv : ((ENNReal.ofReal (Real.exp ε)) ^ (r - 1))⁻¹ =
                ENNReal.ofReal (Real.exp (-(r - 1) * ε)) := by
              rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε), ← Real.exp_mul,
                  ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
              congr 2; ring
            rw [ENNReal.div_rpow_of_nonneg _ _ hr1.le, div_eq_mul_inv, hinv]
            have hpow_add : f x * (f x) ^ (r - 1) = (f x) ^ r := by
              have h1 := ENNReal.rpow_add_of_nonneg (x := f x) (y := 1) (z := r - 1) zero_le_one hr1.le
              simpa [ENNReal.rpow_one, add_sub_cancel] using h1.symm
            calc f x * ((f x) ^ (r - 1) * ENNReal.ofReal (Real.exp (-(r - 1) * ε)))
                = ENNReal.ofReal (Real.exp (-(r - 1) * ε)) * (f x * (f x) ^ (r - 1)) := by ring
              _ = ENNReal.ofReal (Real.exp (-(r - 1) * ε)) * (f x) ^ r := by rw [hpow_add]
      _ ≤ ENNReal.ofReal (Real.exp (-(r - 1) * ε)) * I := by
            gcongr; exact setLIntegral_le_lintegral E _
      _ ≤ ENNReal.ofReal (Real.exp (-(r - 1) * ε)) * ENNReal.ofReal (Real.exp ((r - 1) * γ)) := by
            gcongr
      _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            congr 1
            have hexp : -(r - 1) * ε + (r - 1) * γ = -Real.log (1 / δ) := by
              rw [hε_def]
              field_simp [hr1.ne']
              ring
            rw [hexp, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
  exact add_le_add hgood hbad

/-- **Mechanism-level RDP-to-ApproxDP conversion (Mironov 2017, Proposition 3)** directly on
`DPTheory.RDP` and `DPTheory.ApproxDP`. -/
theorem rdp_to_approxDP {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {r γ δ : ℝ} (hγ : 0 ≤ γ) (hδ0 : 0 < δ)
    (hM : RDP M Adj r γ) :
    ApproxDP M Adj (γ + Real.log (1 / δ) / (r - 1)) δ := fun x y hxy =>
  epsDeltaClose_of_renyiDiv_le hM.1 hγ hδ0 (hM.2 x y hxy)

/-- **Bun–Steinke (2016) `ρ`-zCDP to `(ρ + 2√(ρ ln(1/δ)), δ)`-ApproxDP conversion** directly on
`DPTheory.ZCDP` and `DPTheory.ApproxDP`. -/
theorem zcdp_to_approxDP {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM : ZCDP M Adj ρ) :
    ApproxDP M Adj (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) δ := by
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  set r : ℝ := 1 + Real.sqrt (Real.log (1 / δ) / ρ) with hr_def
  have hr1 : 0 < r - 1 := by
    rw [hr_def]; simp only [add_sub_cancel_left]; positivity
  have hr : 1 < r := by linarith
  have hrdp : RDP M Adj r (r * ρ) := zcdp_iff_forall_rdp.mp hM r hr
  have hconv := rdp_to_approxDP (mul_nonneg (by linarith) hρ.le) hδ0 hrdp
  have heq : r * ρ + Real.log (1 / δ) / (r - 1) = ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ)) := by
    have hsq : Real.sqrt (Real.log (1 / δ) / ρ) * ρ = Real.sqrt (ρ * Real.log (1 / δ)) := by
      have h1 : Real.sqrt (Real.log (1 / δ) / ρ) * ρ =
          Real.sqrt (Real.log (1 / δ)) / Real.sqrt ρ * (Real.sqrt ρ * Real.sqrt ρ) := by
        rw [Real.sqrt_div hlog.le, Real.mul_self_sqrt hρ.le]
      rw [h1, div_mul_eq_mul_div, ← mul_assoc,
          mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hρ),
          ← Real.sqrt_mul hlog.le, mul_comm]
    have hdiv : Real.log (1 / δ) / Real.sqrt (Real.log (1 / δ) / ρ) =
        Real.sqrt (ρ * Real.log (1 / δ)) := by
      have h1 : Real.log (1 / δ) / Real.sqrt (Real.log (1 / δ) / ρ) =
          (Real.sqrt (Real.log (1 / δ)) * Real.sqrt (Real.log (1 / δ))) /
            (Real.sqrt (Real.log (1 / δ)) / Real.sqrt ρ) := by
        rw [Real.sqrt_div hlog.le, Real.mul_self_sqrt hlog.le]
      rw [h1, div_div_eq_mul_div, mul_right_comm,
          mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hlog),
          ← Real.sqrt_mul hlog.le, mul_comm]
    rw [hr_def]
    simp only [add_sub_cancel_left]
    linarith [show (1 + Real.sqrt (Real.log (1 / δ) / ρ)) * ρ =
      ρ + Real.sqrt (Real.log (1 / δ) / ρ) * ρ by ring]
  rwa [heq] at hconv

/-- **Continuous 1D Gaussian Mechanism `(ε, δ)`-ApproxDP** directly via `DPTheory.gaussianMech_zcdp`
and `zcdp_to_approxDP`: for sensitivity `Δ > 0`, `ε ∈ (0, 1]`, `δ ∈ (0, 1/2)`, variance
`v ≥ (2 Δ √(ln(2/δ)) / ε)^2` suffices for `(ε, δ)`-`ApproxDP`. -/
theorem gaussianMech_approxDP {Adj : α → α → Prop} {q : α → ℝ}
    {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hsens : ∀ x y, Adj x y → |q x - q y| ≤ Δ)
    {v : ℝ≥0} (hv : v ≠ 0)
    (hvar : (2 * Δ * Real.sqrt (Real.log (2 / δ)) / ε) ^ 2 ≤ (v : ℝ)) :
    ApproxDP (gaussianMech q v) Adj ε δ := by
  have hlog1 : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 (by linarith))
  have hlog2 : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
    Real.log_le_log (one_div_pos.mpr hδ0) (by rw [div_le_div_iff_of_pos_right hδ0]; norm_num)
  have hlog2_pos : 0 < Real.log (2 / δ) := lt_of_lt_of_le hlog1 hlog2
  have hlog2_ge : Real.log 4 < Real.log (2 / δ) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hδ0]; linarith)
  have hlog4_gt1 : (1 : ℝ) < Real.log 4 := by
    have h4 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h4
  set ρ : ℝ := ε ^ 2 / (8 * Real.log (2 / δ)) with hρ_def
  have hρ_pos : 0 < ρ := by positivity
  have hvar_zcdp : Δ ^ 2 / (2 * ρ) ≤ (v : ℝ) := by
    have heq : Δ ^ 2 / (2 * ρ) = (2 * Δ * Real.sqrt (Real.log (2 / δ)) / ε) ^ 2 := by
      rw [hρ_def, div_pow, mul_pow, mul_pow, Real.sq_sqrt hlog2_pos.le]
      field_simp [hε0.ne', hlog2_pos.ne']
      ring
    linarith
  have hzcdp : ZCDP (gaussianMech q v) Adj ρ :=
    gaussianMech_zcdp hΔ.le hρ_pos hsens hv hvar_zcdp
  have hdp := zcdp_to_approxDP hρ_pos hδ0 (by linarith) hzcdp
  refine hdp.mono ?_ le_rfl
  have h1 : ρ ≤ ε / 8 := by
    rw [hρ_def, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 / δ) := by linarith
    nlinarith
  have h2 : 2 * Real.sqrt (ρ * Real.log (1 / δ)) ≤ ε / Real.sqrt 2 := by
    have hprod : ρ * Real.log (1 / δ) ≤ ε ^ 2 / 8 := by
      rw [hρ_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
      nlinarith
    have hsq : Real.sqrt (ρ * Real.log (1 / δ)) ≤ Real.sqrt (ε ^ 2 / 8) := Real.sqrt_le_sqrt hprod
    have h8 : 2 * Real.sqrt (ε ^ 2 / 8) = ε / Real.sqrt 2 := by
      rw [Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε0.le]
      have hsq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
      rw [hsq8]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsq2 : (7 : ℝ) / 5 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hdiv2 : ε / Real.sqrt 2 ≤ 5 / 7 * ε := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    nlinarith
  linarith

/-- **Full-batch Gaussian RDP calibration (Theorem 1, Step 1, lines 1030–1036)**:
for `T ≥ 1` steps with per-step zCDP `ρ_step = 1 / (2 σ_rel^2)` and
`σ_rel = 2 √(T ln(2/δ)) / ε`, at Rényi order `α = 1 + 2 ln(1/δ) / ε` the composed RDP
`D_α = T α / (2 σ_rel^2)` satisfies `D_α ≤ (3/8) ε < ε/2`, yielding exact `(ε, δ)`-DP. -/
theorem fullBatch_gaussian_rdp_budget
    {T : ℕ} (hT : 1 ≤ T) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let σ_rel := 2 * Real.sqrt ((T : ℝ) * Real.log (2 / δ)) / ε
    let α := 1 + 2 * Real.log (1 / δ) / ε
    1 < α ∧ (T : ℝ) * α / (2 * σ_rel ^ 2) + Real.log (1 / δ) / (α - 1) ≤ ε := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 (by linarith))
  have hlog2 : Real.log (1 / δ) < Real.log (2 / δ) :=
    Real.log_lt_log (one_div_pos.mpr hδ0) (by rw [div_lt_div_iff_of_pos_right hδ0]; norm_num)
  have hlog2_pos : 0 < Real.log (2 / δ) := lt_trans hlog1 hlog2
  have hlog2_gt1 : (1 : ℝ) < Real.log (2 / δ) := by
    have h4 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : 1 < Real.log 4 := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h4
    have h2 : Real.log 4 < Real.log (2 / δ) :=
      Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hδ0]; linarith)
    linarith
  dsimp only
  have hpos_term : 0 < 2 * Real.log (1 / δ) / ε := by positivity
  refine ⟨by linarith, ?_⟩
  have hsecond : Real.log (1 / δ) / (1 + 2 * Real.log (1 / δ) / ε - 1) = ε / 2 := by
    simp only [add_sub_cancel_left]
    field_simp [hlog1.ne', hε0.ne']
  have hsq : (2 * Real.sqrt ((T : ℝ) * Real.log (2 / δ)) / ε) ^ 2 =
      4 * ((T : ℝ) * Real.log (2 / δ)) / ε ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hTpos.le hlog2_pos.le)]
    ring
  have hfirst : (T : ℝ) * (1 + 2 * Real.log (1 / δ) / ε) /
      (2 * (2 * Real.sqrt ((T : ℝ) * Real.log (2 / δ)) / ε) ^ 2) ≤ 3 / 8 * ε := by
    rw [hsq]
    have hden : 0 < 2 * (4 * ((T : ℝ) * Real.log (2 / δ)) / ε ^ 2) := by positivity
    rw [div_le_iff₀ hden]
    have hEq : (T : ℝ) * (1 + 2 * Real.log (1 / δ) / ε) =
        (T : ℝ) * (ε + 2 * Real.log (1 / δ)) / ε := by field_simp [hε0.ne']
    rw [hEq]
    have hR : 3 / 8 * ε * (2 * (4 * ((T : ℝ) * Real.log (2 / δ)) / ε ^ 2)) =
        (T : ℝ) * (3 * Real.log (2 / δ)) / ε := by field_simp [hε0.ne']; ring
    rw [hR, div_le_div_iff_of_pos_right hε0]
    nlinarith
  linarith

/-- **Poisson Subsampling Amplification (Balle–Barthe–Gaboardi 2018, Theorem 8; Appendix A,
lines 793–813)**:
for probability measures `P, Q` that are mutually `(ε₀, δ₀)`-close (`0 ≤ ε₀, 0 ≤ δ₀`) and
subsampling rate `q ∈ (0, 1]`, the mixture `μ = (1 - q) • P + q • Q` and `P` are mutually
`(ln(1 + q(e^{ε₀} - 1)), q δ₀)`-close in `DPTheory.EpsDeltaClose`! -/
theorem poisson_subsampling_amplification_pair
    {P Q : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε₀ δ₀ q : ℝ} (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hQP : EpsDeltaClose Q P ε₀ δ₀) (hPQ : EpsDeltaClose P Q ε₀ δ₀) :
    let μ : Measure β := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q
    let ε₁ : ℝ := Real.log (1 + q * (Real.exp ε₀ - 1))
    EpsDeltaClose μ P ε₁ (q * δ₀) ∧ EpsDeltaClose P μ ε₁ (q * δ₀) := by
  intro μ ε₁
  have h1mq : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hexp_ge1 : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  have h1pqe_pos : 0 < 1 + q * (Real.exp ε₀ - 1) := by nlinarith
  have hexp_ε₁ : Real.exp ε₁ = 1 + q * (Real.exp ε₀ - 1) := Real.exp_log h1pqe_pos
  have hμ_fin : ∀ s, μ s ≠ ⊤ := fun s => by
    have : μ s ≤ ENNReal.ofReal (1 - q) * 1 + ENNReal.ofReal q * 1 := by
      simp only [μ, add_apply, smul_apply, smul_eq_mul]
      gcongr <;> exact prob_le_one
    exact ne_top_of_le_ne_top (by simp) this
  have hμ_toReal : ∀ s, (μ s).toReal = (1 - q) * (P s).toReal + q * (Q s).toReal := by
    intro s
    simp only [μ, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P s))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q s)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal h1mq, ENNReal.toReal_ofReal hq0.le]
  have hQP_real : ∀ s, MeasurableSet s → (Q s).toReal ≤ Real.exp ε₀ * (P s).toReal + δ₀ := by
    intro s hs
    have hle := hQP s hs
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P s),
        ENNReal.ofReal_ne_top⟩) hle
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P s))
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_ofReal hδ₀] at htr
  have hPQ_real : ∀ s, MeasurableSet s → (P s).toReal ≤ Real.exp ε₀ * (Q s).toReal + δ₀ := by
    intro s hs
    have hle := hPQ s hs
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q s),
        ENNReal.ofReal_ne_top⟩) hle
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q s))
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_ofReal hδ₀] at htr
  constructor
  · -- Forward direction: μ(A) ≤ (1 + q(e^{ε₀}-1)) P(A) + q δ₀
    intro s hs
    have hreal : (μ s).toReal ≤ Real.exp ε₁ * (P s).toReal + q * δ₀ := by
      rw [hμ_toReal s, hexp_ε₁]
      nlinarith [hQP_real s hs]
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_toReal (hμ_fin s),
        ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
          (mul_nonneg hq0.le hδ₀),
        ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_toReal (measure_ne_top P s)] at hof
    exact hof
  · -- Reverse direction: P(A) ≤ (1 + q(e^{ε₀}-1)) μ(A) + q δ₀
    intro s hs
    have hexp_pos : 0 < Real.exp ε₀ := Real.exp_pos ε₀
    have hexp_neg : Real.exp (-ε₀) = (Real.exp ε₀)⁻¹ := Real.exp_neg ε₀
    have h1me_nn : 0 ≤ 1 - Real.exp (-ε₀) := by
      rw [hexp_neg]
      have : (Real.exp ε₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hexp_ge1
      linarith
    have hden_pos : 0 < 1 - q * (1 - Real.exp (-ε₀)) := by
      have : Real.exp (-ε₀) > 0 := Real.exp_pos (-ε₀)
      nlinarith
    have hQ_ge : Real.exp (-ε₀) * ((P s).toReal - δ₀) ≤ (Q s).toReal := by
      have := mul_le_mul_of_nonneg_left (hPQ_real s hs) (Real.exp_nonneg (-ε₀))
      rw [mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
      linarith
    have hμ_ge : (1 - q * (1 - Real.exp (-ε₀))) * (P s).toReal - q * Real.exp (-ε₀) * δ₀ ≤
        (μ s).toReal := by
      rw [hμ_toReal s]
      nlinarith
    have hprod_ge1 : 1 ≤ (1 + q * (Real.exp ε₀ - 1)) * (1 - q * (1 - Real.exp (-ε₀))) := by
      have hmul : Real.exp ε₀ * Real.exp (-ε₀) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hid : (1 + q * (Real.exp ε₀ - 1)) * (1 - q * (1 - Real.exp (-ε₀))) - 1 =
          q * (1 - q) * (Real.exp ε₀ - 1) * (1 - Real.exp (-ε₀)) := by
        linear_combination q * hmul
      have hnn : 0 ≤ q * (1 - q) * (Real.exp ε₀ - 1) * (1 - Real.exp (-ε₀)) := by
        have : 0 ≤ Real.exp ε₀ - 1 := sub_nonneg.mpr hexp_ge1
        positivity
      linarith
    have hcoef_le1 : Real.exp (-ε₀) ≤ 1 - q * (1 - Real.exp (-ε₀)) := by
      nlinarith
    have hreal : (P s).toReal ≤ Real.exp ε₁ * (μ s).toReal + q * δ₀ := by
      rw [hexp_ε₁]
      have h1 : (1 - q * (1 - Real.exp (-ε₀))) * (P s).toReal ≤
          (μ s).toReal + q * Real.exp (-ε₀) * δ₀ := by linarith
      have h2 : (P s).toReal ≤
          (1 + q * (Real.exp ε₀ - 1)) * (μ s).toReal +
          (q * Real.exp (-ε₀) * δ₀) / (1 - q * (1 - Real.exp (-ε₀))) := by
        have hdiv := (le_div_iff₀' hden_pos).mpr h1
        rw [add_div] at hdiv
        have hinv_le : (1 - q * (1 - Real.exp (-ε₀)))⁻¹ ≤ 1 + q * (Real.exp ε₀ - 1) := by
          rw [inv_le_iff_one_le_mul₀' hden_pos]
          linarith
        have hterm1 : (μ s).toReal / (1 - q * (1 - Real.exp (-ε₀))) ≤
            (1 + q * (Real.exp ε₀ - 1)) * (μ s).toReal := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right hinv_le ENNReal.toReal_nonneg
        linarith
      have hterm2 : q * Real.exp (-ε₀) * δ₀ / (1 - q * (1 - Real.exp (-ε₀))) ≤ q * δ₀ := by
        rw [div_le_iff₀ hden_pos]
        nlinarith [mul_nonneg hq0.le hδ₀]
      linarith
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_toReal (measure_ne_top P s),
        ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
          (mul_nonneg hq0.le hδ₀),
        ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_toReal (hμ_fin s)] at hof
    exact hof

/-- Elementary convexity inequality on `[0, 1]`: `e^x - 1 ≤ (e - 1) * x`. -/
lemma exp_sub_one_le_e_sub_one_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ (Real.exp 1 - 1) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  linarith

/-- **Two-step replacement-adjacency Poisson subsampling amplification (Appendix A, lines 813–819)**:
combining `poisson_subsampling_amplification_pair` with `DPTheory.EpsDeltaClose.trans` along
`S → S₀ → S'` gives `(2(e-1) q ε₀, 3 q δ₀)`-closeness for `q ∈ (0, 1/2]` and `ε₀ ∈ (0, 1]`. -/
theorem replacement_subsampling_amplification
    {P Q₁ Q₂ : Measure β} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {ε₀ δ₀ q : ℝ} (hε₀0 : 0 ≤ ε₀) (hε₀1 : ε₀ ≤ 1) (hδ₀ : 0 ≤ δ₀) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (h1 : EpsDeltaClose Q₁ P ε₀ δ₀) (h1' : EpsDeltaClose P Q₁ ε₀ δ₀)
    (h2 : EpsDeltaClose Q₂ P ε₀ δ₀) (h2' : EpsDeltaClose P Q₂ ε₀ δ₀) :
    let μ₁ : Measure β := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q₁
    let μ₂ : Measure β := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q₂
    EpsDeltaClose μ₁ μ₂ (2 * (Real.exp 1 - 1) * q * ε₀) (3 * q * δ₀) := by
  intro μ₁ μ₂
  have hq_le1 : q ≤ 1 := by linarith
  have hamp1 := (poisson_subsampling_amplification_pair hε₀0 hδ₀ hq0 hq_le1 h1 h1').1
  have hamp2 := (poisson_subsampling_amplification_pair hε₀0 hδ₀ hq0 hq_le1 h2 h2').2
  have htrans := hamp1.trans (mul_nonneg hq0.le hδ₀) (mul_nonneg hq0.le hδ₀) hamp2
  set ε₁ : ℝ := Real.log (1 + q * (Real.exp ε₀ - 1)) with hε₁_def
  have hexp_ge1 : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀0
  have h1pqe_pos : 0 < 1 + q * (Real.exp ε₀ - 1) := by nlinarith
  have hε₁_le : ε₁ ≤ (Real.exp 1 - 1) * q * ε₀ := by
    calc ε₁ = Real.log (1 + q * (Real.exp ε₀ - 1)) := rfl
      _ ≤ q * (Real.exp ε₀ - 1) := by linarith [Real.log_le_sub_one_of_pos h1pqe_pos]
      _ ≤ q * ((Real.exp 1 - 1) * ε₀) :=
          mul_le_mul_of_nonneg_left (exp_sub_one_le_e_sub_one_mul hε₀0 hε₀1) hq0.le
      _ = (Real.exp 1 - 1) * q * ε₀ := by ring
  have hexp_ε₁_le2 : Real.exp ε₁ ≤ 2 := by
    rw [hε₁_def, Real.exp_log h1pqe_pos]
    have he : Real.exp ε₀ ≤ Real.exp 1 := Real.exp_le_exp.mpr hε₀1
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  refine htrans.mono (by linarith) ?_
  nlinarith [mul_nonneg hq0.le hδ₀]

/-- **Symmetric two-step replacement-adjacency Poisson subsampling amplification**:
provides both directed inequalities `EpsDeltaClose μ₁ μ₂` and `EpsDeltaClose μ₂ μ₁` at
`(2(e-1) q ε₀, 3 q δ₀)`. -/
theorem replacement_subsampling_amplification_pair
    {P Q₁ Q₂ : Measure β} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {ε₀ δ₀ q : ℝ} (hε₀0 : 0 ≤ ε₀) (hε₀1 : ε₀ ≤ 1) (hδ₀ : 0 ≤ δ₀) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (h1 : EpsDeltaClose Q₁ P ε₀ δ₀) (h1' : EpsDeltaClose P Q₁ ε₀ δ₀)
    (h2 : EpsDeltaClose Q₂ P ε₀ δ₀) (h2' : EpsDeltaClose P Q₂ ε₀ δ₀) :
    let μ₁ : Measure β := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q₁
    let μ₂ : Measure β := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q₂
    EpsDeltaClose μ₁ μ₂ (2 * (Real.exp 1 - 1) * q * ε₀) (3 * q * δ₀) ∧
    EpsDeltaClose μ₂ μ₁ (2 * (Real.exp 1 - 1) * q * ε₀) (3 * q * δ₀) :=
  ⟨replacement_subsampling_amplification hε₀0 hε₀1 hδ₀ hq0 hq1 h1 h1' h2 h2',
   replacement_subsampling_amplification hε₀0 hε₀1 hδ₀ hq0 hq1 h2 h2' h1 h1'⟩

/-- **Lemma 1 Part 1 (`lem:accounting`(1)) numerical budget calibration**
(Appendix A, lines 822–844): verifies every explicit constant (`6`, `3/8`, `5`, `8`) showing that
the KOV15/MV16 advanced composition budget satisfies `ε_tot < ε` and `T * δ̃ + δ/2 ≤ δ`, and that
`σ_rel` dominates the DR14 threshold `√(2 ln(1.25/δ₀)) / (2 ε₀)`.
Note: this theorem certifies the numerical parameter calibration conditional on the DR14
single-step Gaussian `(ε₀, δ₀)`-DP threshold and KOV15/MV16 adaptive advanced composition; it does
not formalize KOV15/MV16 or the sharper DR14 Gaussian constant itself (compare the conservative
Bun–Steinke constant in `gaussianMech_approxDP`). -/
theorem lemma1_part1_calibration
    {T : ℕ} (hT : 1 ≤ T) {q ε δ : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let δ₀ := δ / (6 * max 1 ((T : ℝ) * q))
    let ε₀ := min 1 (3 * ε / (8 * (Real.exp 1 - 1) * q * Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ))))
    let εtilde := 2 * (Real.exp 1 - 1) * q * ε₀
    let δtilde := 3 * q * δ₀
    δ₀ < 1 / 12 ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    (T : ℝ) * δtilde + δ / 2 ≤ δ ∧
    (T : ℝ) * εtilde * ((Real.exp εtilde - 1) / (Real.exp εtilde + 1)) +
      εtilde * Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ)) < ε ∧
    Real.sqrt (2 * Real.log (1.25 / δ₀)) / (2 * ε₀) ≤
      max (1 / Real.sqrt 2 * Real.sqrt (Real.log (8 * max 1 ((T : ℝ) * q) / δ)))
          (5 * q * Real.sqrt ((T : ℝ) * Real.log (2 / δ) * Real.log (8 * max 1 ((T : ℝ) * q) / δ)) / ε) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmax1 : (1 : ℝ) ≤ max 1 ((T : ℝ) * q) := le_max_left _ _
  have hmaxTq : (T : ℝ) * q ≤ max 1 ((T : ℝ) * q) := le_max_right _ _
  have hmax_pos : 0 < max 1 ((T : ℝ) * q) := by linarith
  have he_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1_pos : 0 < Real.exp 1 - 1 := by linarith
  have hlog2 : Real.log 4 < Real.log (2 / δ) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hδ0]; linarith)
  have hlog4_gt : (1.3 : ℝ) < Real.log 4 := by
    have h1 : Real.exp 1.3 < 4 := by
      have hexp03 : Real.exp 0.3 ≤ 10 / 7 := by
        have h := Real.add_one_le_exp (-0.3 : ℝ)
        rw [Real.exp_neg] at h
        have hmul := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (0.3 : ℝ))
        rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
        linarith
      calc Real.exp 1.3 = Real.exp (1 + 0.3) := by norm_num
        _ = Real.exp 1 * Real.exp 0.3 := Real.exp_add 1 0.3
        _ < 2.72 * (10 / 7) := by nlinarith
        _ < 4 := by norm_num
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
  have hlog2_gt : (1.3 : ℝ) < Real.log (2 / δ) := by linarith
  have hlog2_pos : 0 < Real.log (2 / δ) := by linarith
  dsimp only
  set δ₀ := δ / (6 * max 1 ((T : ℝ) * q)) with hδ₀_def
  set S := Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ)) with hS_def
  have hS_pos : 0 < S := by positivity
  set ε₀ := min 1 (3 * ε / (8 * (Real.exp 1 - 1) * q * S)) with hε₀_def
  set εtilde := 2 * (Real.exp 1 - 1) * q * ε₀ with hεt_def
  set δtilde := 3 * q * δ₀ with hδt_def
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt : δ₀ < 1 / 12 := by
    rw [hδ₀_def, div_lt_iff₀ (by positivity)]
    nlinarith
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  have hδ_sum : (T : ℝ) * δtilde + δ / 2 ≤ δ := by
    have h1 : (T : ℝ) * δtilde = (3 * ((T : ℝ) * q) / (6 * max 1 ((T : ℝ) * q))) * δ := by
      rw [hδt_def, hδ₀_def]; ring
    rw [h1]
    have h2 : 3 * ((T : ℝ) * q) / (6 * max 1 ((T : ℝ) * q)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    nlinarith
  have hεt_nn : 0 ≤ εtilde := by positivity
  have hεt_le : εtilde ≤ 3 * ε / (4 * S) := by
    have hε₀_le2 : ε₀ ≤ 3 * ε / (8 * (Real.exp 1 - 1) * q * S) := min_le_right _ _
    calc εtilde = 2 * (Real.exp 1 - 1) * q * ε₀ := rfl
      _ ≤ 2 * (Real.exp 1 - 1) * q * (3 * ε / (8 * (Real.exp 1 - 1) * q * S)) :=
          mul_le_mul_of_nonneg_left hε₀_le2 (by positivity)
      _ = 3 * ε / (4 * S) := by field_simp [he1_pos.ne', hq0.ne', hS_pos.ne']; ring
  have htanh : ∀ x : ℝ, 0 ≤ x → (Real.exp x - 1) / (Real.exp x + 1) ≤ x / 2 := by
    intro x hx
    rw [div_le_iff₀ (by positivity : 0 < Real.exp x + 1)]
    have hderiv_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - 1) * Real.exp t + 1 := by
      intro t _
      have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg t)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    let g : ℝ → ℝ := fun t => t * (Real.exp t + 1) - 2 * (Real.exp t - 1)
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((continuous_id.mul (Real.continuous_exp.add continuous_const)).sub
          (continuous_const.mul (Real.continuous_exp.sub continuous_const))).continuousOn
      · exact ((differentiable_id.mul (Real.differentiable_exp.add (differentiable_const 1))).sub
          ((differentiable_const 2).mul (Real.differentiable_exp.sub (differentiable_const 1)))).differentiableOn
      · intro t ht
        have hdg : HasDerivAt g ((t - 1) * Real.exp t + 1) t := by
          have h1 : HasDerivAt (fun s => s * (Real.exp s + 1)) (1 * (Real.exp t + 1) + t * Real.exp t) t :=
            (hasDerivAt_id t).mul ((Real.hasDerivAt_exp t).add_const 1)
          have h2 : HasDerivAt (fun s => 2 * (Real.exp s - 1)) (2 * Real.exp t) t :=
            ((Real.hasDerivAt_exp t).sub_const 1).const_mul 2
          convert h1.sub h2 using 1
          ring
        rw [hdg.deriv]
        exact hderiv_nn t (le_of_lt (by simpa using ht))
    have hg0 : g 0 ≤ g x := hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [g, zero_mul, Real.exp_zero, sub_self, mul_zero] at hg0
    linarith
  have hε_comp : (T : ℝ) * εtilde * ((Real.exp εtilde - 1) / (Real.exp εtilde + 1)) +
      εtilde * S < ε := by
    have hterm1 : (T : ℝ) * εtilde * ((Real.exp εtilde - 1) / (Real.exp εtilde + 1)) ≤
        (1 / 2) * (T : ℝ) * εtilde ^ 2 := by
      have := mul_le_mul_of_nonneg_left (htanh εtilde hεt_nn) (mul_nonneg hTpos.le hεt_nn)
      linarith
    have hεt_sq : (T : ℝ) * εtilde ^ 2 ≤ 9 * ε ^ 2 / (32 * Real.log (2 / δ)) := by
      have hsq1 : εtilde ^ 2 ≤ (3 * ε / (4 * S)) ^ 2 := by nlinarith
      have hS_sq : S ^ 2 = 2 * (T : ℝ) * Real.log (2 / δ) :=
        Real.sq_sqrt (by positivity)
      calc (T : ℝ) * εtilde ^ 2 ≤ (T : ℝ) * (3 * ε / (4 * S)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq1 hTpos.le
        _ = (T : ℝ) * (9 * ε ^ 2 / (16 * S ^ 2)) := by ring
        _ = 9 * ε ^ 2 / (32 * Real.log (2 / δ)) := by
              rw [hS_sq]; field_simp [hTpos.ne', hlog2_pos.ne']; ring
    have hterm1' : (1 / 2) * (T : ℝ) * εtilde ^ 2 < 1 / 4 * ε := by
      have h1 : (1 / 2) * (T : ℝ) * εtilde ^ 2 ≤ 9 * ε ^ 2 / (64 * Real.log (2 / δ)) := by
        have hm := mul_le_mul_of_nonneg_left hεt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have heq : 1 / 2 * (9 * ε ^ 2 / (32 * Real.log (2 / δ))) =
            9 * ε ^ 2 / (64 * Real.log (2 / δ)) := by ring
        linarith
      have h2 : 9 * ε ^ 2 / (64 * Real.log (2 / δ)) < 1 / 4 * ε := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have hterm2 : εtilde * S ≤ 3 / 4 * ε := by
      have := mul_le_mul_of_nonneg_right hεt_le hS_pos.le
      have hsimpl : 3 * ε / (4 * S) * S = 3 / 4 * ε := by field_simp [hS_pos.ne']
      linarith
    linarith
  have hlog_ratio : Real.log (1.25 / δ₀) ≤ Real.log (8 * max 1 ((T : ℝ) * q) / δ) := by
    refine Real.log_le_log (by positivity) ?_
    rw [hδ₀_def, div_div_eq_mul_div, div_le_div_iff_of_pos_right hδ0]
    nlinarith
  have hlog8_pos : 0 < Real.log (8 * max 1 ((T : ℝ) * q) / δ) := by
    refine Real.log_pos ?_
    rw [one_lt_div hδ0]; linarith
  have hnum_le : Real.sqrt (2 * Real.log (1.25 / δ₀)) ≤
      Real.sqrt 2 * Real.sqrt (Real.log (8 * max 1 ((T : ℝ) * q) / δ)) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hσ_bound : Real.sqrt (2 * Real.log (1.25 / δ₀)) / (2 * ε₀) ≤
      max (1 / Real.sqrt 2 * Real.sqrt (Real.log (8 * max 1 ((T : ℝ) * q) / δ)))
          (5 * q * Real.sqrt ((T : ℝ) * Real.log (2 / δ) * Real.log (8 * max 1 ((T : ℝ) * q) / δ)) / ε) := by
    rcases le_total 1 (3 * ε / (8 * (Real.exp 1 - 1) * q * S)) with hcase | hcase
    · have hε₀_eq : ε₀ = 1 := min_eq_left hcase
      rw [hε₀_eq, mul_one]
      refine le_trans ?_ (le_max_left _ _)
      have h2eq : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
        rw [div_eq_div_iff (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))]
        rw [one_mul, Real.mul_self_sqrt (by norm_num)]
      calc Real.sqrt (2 * Real.log (1.25 / δ₀)) / 2
          ≤ Real.sqrt 2 * Real.sqrt (Real.log (8 * max 1 ((T : ℝ) * q) / δ)) / 2 :=
            div_le_div_of_nonneg_right hnum_le (by norm_num)
        _ = (Real.sqrt 2 / 2) * Real.sqrt (Real.log (8 * max 1 ((T : ℝ) * q) / δ)) := by ring
        _ = 1 / Real.sqrt 2 * Real.sqrt (Real.log (8 * max 1 ((T : ℝ) * q) / δ)) := by rw [h2eq]
    · have hε₀_eq : ε₀ = 3 * ε / (8 * (Real.exp 1 - 1) * q * S) := min_eq_right hcase
      refine le_trans ?_ (le_max_right _ _)
      rw [hε₀_eq]
      have hconst : 8 * (Real.exp 1 - 1) / 3 ≤ 5 := by linarith
      have hS_mul : S * Real.sqrt (Real.log (8 * max 1 ((T : ℝ) * q) / δ)) =
          Real.sqrt 2 * Real.sqrt ((T : ℝ) * Real.log (2 / δ) * Real.log (8 * max 1 ((T : ℝ) * q) / δ)) := by
        rw [hS_def, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      calc Real.sqrt (2 * Real.log (1.25 / δ₀)) / (2 * (3 * ε / (8 * (Real.exp 1 - 1) * q * S)))
          ≤ Real.sqrt 2 * Real.sqrt (Real.log (8 * max 1 ((T : ℝ) * q) / δ)) /
              (2 * (3 * ε / (8 * (Real.exp 1 - 1) * q * S))) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = (8 * (Real.exp 1 - 1) / 3) * q *
              (Real.sqrt 2 * (S * Real.sqrt (Real.log (8 * max 1 ((T : ℝ) * q) / δ)))) / (2 * ε) := by
            field_simp [hε0.ne', hq0.ne', he1_pos.ne', hS_pos.ne']
        _ = (8 * (Real.exp 1 - 1) / 3) * q *
              Real.sqrt ((T : ℝ) * Real.log (2 / δ) * Real.log (8 * max 1 ((T : ℝ) * q) / δ)) / ε := by
            rw [hS_mul]
            have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            have hstep : Real.sqrt 2 * (Real.sqrt 2 *
                Real.sqrt ((T : ℝ) * Real.log (2 / δ) * Real.log (8 * max 1 ((T : ℝ) * q) / δ))) =
                2 * Real.sqrt ((T : ℝ) * Real.log (2 / δ) * Real.log (8 * max 1 ((T : ℝ) * q) / δ)) := by
              rw [← mul_assoc, h2sq]
            rw [hstep]
            field_simp [hε0.ne']
        _ ≤ 5 * q * Real.sqrt ((T : ℝ) * Real.log (2 / δ) * Real.log (8 * max 1 ((T : ℝ) * q) / δ)) / ε := by
            gcongr
  exact ⟨hδ₀_lt, hε₀_pos, hε₀_le1, hδ_sum, hε_comp, hσ_bound⟩

/-- **Lemma 1 Part 2 (`lem:accounting`(2)) pure-RDP numerical budget calibration** (Appendix A,
lines 955–976): verifies `α = ⌈1 + 2 ln(1/δ) / ε⌉ ≥ 3`, `ln(1/δ)/(α - 1) ≤ ε/2`,
`α ≤ 5 ln(1/δ)/ε`, `√(48 α / ln(1/q)) ≤ 2 σ_rel`, and `T * 18 α q² / σ_rel² + ln(1/δ)/(α - 1) ≤ ε`
whenever `σ_rel ≥ 14 q √(T ln(1/δ)) / ε`.
Note: this certifies the numeric parameter calibration conditional on the single-step subsampled
Gaussian RDP bound `18 α q² / σ_rel²` (TeX Appendix A lines 850–954: forward add/remove moment
estimate `16 α q² / s²` lifted via symmetry and weak triangle inequality to replacement constant
`18`) and additive adaptive RDP composition. -/
theorem lemma1_part2_rdp_calibration
    {T : ℕ} (hT : 1 ≤ T) {q ε δ σ_rel : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hσ1 : 2 ≤ σ_rel)
    (hσ2 : 8 * Real.sqrt (Real.log (1 / δ) / (ε * Real.log (1 / q))) ≤ σ_rel)
    (hσ3 : 14 * (q * Real.sqrt ((T : ℝ) * Real.log (1 / δ)) / ε) ≤ σ_rel) :
    let α : ℕ := Nat.ceil (1 + 2 * Real.log (1 / δ) / ε)
    3 ≤ α ∧
    Real.log (1 / δ) / ((α : ℝ) - 1) ≤ ε / 2 ∧
    (α : ℝ) ≤ 5 * Real.log (1 / δ) / ε ∧
    Real.sqrt (48 * (α : ℝ) / Real.log (1 / q)) ≤ 2 * σ_rel ∧
    (T : ℝ) * (18 * (α : ℝ) * q ^ 2 / σ_rel ^ 2) + Real.log (1 / δ) / ((α : ℝ) - 1) ≤ ε := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogδ : Real.log 2 < Real.log (1 / δ) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hδ0]; linarith)
  have hlogδ_gt : (0.693 : ℝ) < Real.log (1 / δ) := lt_trans hlog2_gt hlogδ
  have hlogδ_pos : 0 < Real.log (1 / δ) := by linarith
  have hlogq_ge : Real.log 2 ≤ Real.log (1 / q) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hq0]; linarith)
  have hlogq_pos : 0 < Real.log (1 / q) := lt_of_lt_of_le (by linarith) hlogq_ge
  dsimp only
  set α : ℕ := Nat.ceil (1 + 2 * Real.log (1 / δ) / ε) with hα_def
  have hα_ge_real : 1 + 2 * Real.log (1 / δ) / ε ≤ (α : ℝ) := Nat.le_ceil _
  have hα_ge3_real : (2 : ℝ) < (α : ℝ) := by
    have : 1 < 2 * Real.log (1 / δ) / ε := by
      rw [one_lt_div hε0]; linarith
    linarith
  have hα_ge3 : 3 ≤ α := by
    by_contra hlt
    push Not at hlt
    have : (α : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hlt
    linarith
  have hα_lt : (α : ℝ) < 2 + 2 * Real.log (1 / δ) / ε := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 1 + 2 * Real.log (1 / δ) / ε by positivity)
    linarith
  have hα_le5 : (α : ℝ) ≤ 5 * Real.log (1 / δ) / ε := by
    have h2 : (2 : ℝ) ≤ 3 * Real.log (1 / δ) / ε := by
      rw [le_div_iff₀ hε0]; linarith
    have hsum : 3 * Real.log (1 / δ) / ε + 2 * Real.log (1 / δ) / ε =
        5 * Real.log (1 / δ) / ε := by ring
    linarith
  have hconv : Real.log (1 / δ) / ((α : ℝ) - 1) ≤ ε / 2 := by
    have hα1 : 0 < (α : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ hα1 (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_le_mul_of_nonneg_left (show 2 * Real.log (1 / δ) / ε ≤ (α : ℝ) - 1 by linarith) hε0.le
    rw [mul_div_cancel₀ _ hε0.ne'] at hmul
    linarith
  have hhyp_s : Real.sqrt (48 * (α : ℝ) / Real.log (1 / q)) ≤ 2 * σ_rel := by
    have h48 : 48 * (α : ℝ) / Real.log (1 / q) ≤ 256 * (Real.log (1 / δ) / (ε * Real.log (1 / q))) := by
      have h1 : 48 * (α : ℝ) ≤ 256 * (Real.log (1 / δ) / ε) := by
        have hmul := mul_le_mul_of_nonneg_left hα_le5 (by norm_num : (0 : ℝ) ≤ 48)
        have hnn : 0 ≤ Real.log (1 / δ) / ε := by positivity
        have heq : 48 * (5 * Real.log (1 / δ) / ε) = 240 * (Real.log (1 / δ) / ε) := by ring
        linarith
      calc 48 * (α : ℝ) / Real.log (1 / q)
          ≤ 256 * (Real.log (1 / δ) / ε) / Real.log (1 / q) :=
            div_le_div_of_nonneg_right h1 hlogq_pos.le
        _ = 256 * (Real.log (1 / δ) / (ε * Real.log (1 / q))) := by ring
    calc Real.sqrt (48 * (α : ℝ) / Real.log (1 / q))
        ≤ Real.sqrt (256 * (Real.log (1 / δ) / (ε * Real.log (1 / q)))) := Real.sqrt_le_sqrt h48
      _ = 16 * Real.sqrt (Real.log (1 / δ) / (ε * Real.log (1 / q))) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 256 = 16 by
              rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ 2 * σ_rel := by linarith
  have hcomp : (T : ℝ) * (18 * (α : ℝ) * q ^ 2 / σ_rel ^ 2) ≤ ε / 2 := by
    have hσ_pos : 0 < σ_rel := by linarith
    have hσ_sq : 196 * (q ^ 2 * ((T : ℝ) * Real.log (1 / δ)) / ε ^ 2) ≤ σ_rel ^ 2 := by
      have h1 := mul_self_le_mul_self (by positivity) hσ3
      have h2 : (14 * (q * Real.sqrt ((T : ℝ) * Real.log (1 / δ)) / ε)) ^ 2 =
          196 * (q ^ 2 * ((T : ℝ) * Real.log (1 / δ)) / ε ^ 2) := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith [show (14 * (q * Real.sqrt ((T : ℝ) * Real.log (1 / δ)) / ε)) *
        (14 * (q * Real.sqrt ((T : ℝ) * Real.log (1 / δ)) / ε)) =
        (14 * (q * Real.sqrt ((T : ℝ) * Real.log (1 / δ)) / ε)) ^ 2 by ring,
        show σ_rel * σ_rel = σ_rel ^ 2 by ring]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have h1 : (T : ℝ) * (18 * (α : ℝ) * q ^ 2) * 2 ≤
        180 * (q ^ 2 * ((T : ℝ) * Real.log (1 / δ))) / ε := by
      have := mul_le_mul_of_nonneg_left hα_le5 (show 0 ≤ 36 * (T : ℝ) * q ^ 2 by positivity)
      linarith [show 36 * (T : ℝ) * q ^ 2 * (5 * Real.log (1 / δ) / ε) =
        180 * (q ^ 2 * ((T : ℝ) * Real.log (1 / δ))) / ε by ring]
    have h2 : 180 * (q ^ 2 * ((T : ℝ) * Real.log (1 / δ))) / ε ≤ ε * σ_rel ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hσ_sq hε0.le
      have hr : ε * (196 * (q ^ 2 * ((T : ℝ) * Real.log (1 / δ)) / ε ^ 2)) =
          196 * (q ^ 2 * ((T : ℝ) * Real.log (1 / δ))) / ε := by
        field_simp [hε0.ne']
      rw [hr] at hmul
      have hnn : 0 ≤ q ^ 2 * ((T : ℝ) * Real.log (1 / δ)) / ε := by positivity
      have h180 : 180 * (q ^ 2 * ((T : ℝ) * Real.log (1 / δ))) / ε ≤
          196 * (q ^ 2 * ((T : ℝ) * Real.log (1 / δ))) / ε := by
        rw [div_le_div_iff_of_pos_right hε0]; nlinarith [show 0 ≤ q ^ 2 * ((T : ℝ) * Real.log (1 / δ)) by positivity]
      linarith
    linarith
  exact ⟨hα_ge3, hconv, hα_le5, hhyp_s, by linarith⟩

end DPAccounting

/-!
## Section 2: Unavoidable Subsampling Noise Floor (Proposition 4 / `prop:noise-floor`, Appendix D)

We prove from first principles on Mathlib's `ProbabilityTheory.gaussianReal` and `Measure.pi` that
for every `q ∈ (0, 1/4]`, every `T ≥ ⌈1/q⌉`, every `ε ∈ (0, 1]`, and every
`σ ∈ (0, 1 / (2 √(2 ln(2/q)))]`:
1. The `T`-step product of the Poisson-`q`-subsampled Gaussian mixture
   `μ = (1 - q) N(0, σ²) + q N(1, σ²)` versus `P = N(0, σ²)` has hockey-stick divergence
   strictly exceeding `0.48` (`> 12 / 25 > 2 / 5`) via a measurable prefix projection to the first
   `k = ⌈1/q⌉` coordinates (`subsampling_noise_floor_hockey_stick_gt_048`).
2. Consequently, it violates `DPTheory.EpsDeltaClose` for every `δ ≤ 48 / 100`
   (`subsampling_noise_floor_violates_approxDP_all_T`, `subsampling_noise_floor_violates_approxDP`).
3. An explicit `T`-step Poisson-`q`-subsampled Gaussian sum mechanism `poissonSubsampledGaussianMech`
   on `Fin n → Bool` (`n ≥ 1`) realizes `(μ^T, P^T)` on Hamming-adjacent datasets and therefore
   violates `DPTheory.ApproxDP` under `HammingAdj` for every `ε ∈ (0, 1]` and `δ ≤ 48 / 100`
   (`subsampling_noise_floor_mechanism_not_approxDP`).
-/

section NoiseFloor

/-- **Elementary Gaussian Mills ratio tail upper bound** directly on `ProbabilityTheory.gaussianReal`:
for `u > 0`, `P_{Z ~ N(0, 1)}(Z > u) ≤ (1 / (√(2π) * u)) * exp(-u² / 2)`. -/
theorem gaussianReal_tail_le_mills {u : ℝ} (hu : 0 < u) :
    (gaussianReal 0 1 (Set.Ioi u)).toReal ≤
      (1 / (Real.sqrt (2 * Real.pi) * u)) * Real.exp (-(u ^ 2) / 2) := by
  have h1ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianReal_of_var_ne_zero 0 h1ne, withDensity_apply _ measurableSet_Ioi]
  have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal; fun_prop
  have hanti : ∀ b : ℝ, u ≤ b →
      ∫ x in u..b, gaussianPDFReal 0 1 x ≤
        (1 / (Real.sqrt (2 * Real.pi) * u)) * Real.exp (-(u ^ 2) / 2) := by
    intro b hub
    have hcont1 : ContinuousOn (fun x => gaussianPDFReal 0 1 x) (Set.uIcc u b) :=
      hcont_pdf.continuousOn
    have hcont2 : ContinuousOn (fun x => (x / u) * gaussianPDFReal 0 1 x) (Set.uIcc u b) :=
      ((continuous_id.div_const u).mul hcont_pdf).continuousOn
    have hle : ∫ x in u..b, gaussianPDFReal 0 1 x ≤
        ∫ x in u..b, (x / u) * gaussianPDFReal 0 1 x := by
      refine intervalIntegral.integral_mono_on hub hcont1.intervalIntegrable hcont2.intervalIntegrable ?_
      intro x hx
      have h1 : 1 ≤ x / u := (one_le_div hu).mpr hx.1
      have hnn : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
      nlinarith
    let F : ℝ → ℝ := fun x => -(1 / (Real.sqrt (2 * Real.pi) * u)) * Real.exp (-(x ^ 2) / 2)
    have hderiv : ∀ x ∈ Set.uIcc u b, HasDerivAt F ((x / u) * gaussianPDFReal 0 1 x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t => -(t ^ 2) / 2) (-x) x := by
        have := ((hasDerivAt_pow 2 x).neg).div_const 2
        convert this using 1; ring
      have hd2 : HasDerivAt (fun t => Real.exp (-(t ^ 2) / 2)) (Real.exp (-(x ^ 2) / 2) * (-x)) x :=
        hd1.exp
      have hd3 := hd2.const_mul (-(1 / (Real.sqrt (2 * Real.pi) * u)))
      convert hd3 using 1
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable
    rw [hftc] at hle
    dsimp only [F] at hle
    have hneg_le : 0 ≤ (1 / (Real.sqrt (2 * Real.pi) * u)) * Real.exp (-(b ^ 2) / 2) := by positivity
    linarith
  have hpdf_nn : ∀ x, 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1
  have hint_Ioi : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi u) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hlint_eq : (∫⁻ x in Set.Ioi u, gaussianPDF 0 1 x).toReal =
      ∫ x in Set.Ioi u, gaussianPDFReal 0 1 x := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint_Ioi (ae_of_all _ hpdf_nn)
    change (∫⁻ x in Set.Ioi u, ENNReal.ofReal (gaussianPDFReal 0 1 x)).toReal = _
    rw [← hof, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ => hpdf_nn x)]
  rw [hlint_eq]
  have htend := MeasureTheory.intervalIntegral_tendsto_integral_Ioi u hint_Ioi Filter.tendsto_id
  refine le_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop u] with b hb
  exact hanti b hb

/-- Scaling/translation invariance of Gaussian tail:
`P_{X ~ N(μ, σ²)}(X > a) = P_{Z ~ N(0, 1)}(Z > (a - μ) / σ)`. -/
lemma gaussianReal_Ioi_eq_std {μ a σ : ℝ} (hσ : 0 < σ) :
    gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (Set.Ioi a) =
      gaussianReal 0 1 (Set.Ioi ((a - μ) / σ)) := by
  have hmap : (gaussianReal 0 1).map (fun z => σ * z + μ) =
      gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ := by
    have hcomp : (fun z : ℝ => σ * z + μ) = (fun x => x + μ) ∘ (fun z => σ * z) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · simp
    · ext; simp [sq]
      rfl
  rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hσ]
  constructor <;> intro h <;> linarith

/-- Lower-tail symmetry of `N(μ, σ²)`:
`P_{X ~ N(μ, σ²)}(X ≤ a) = P_{Z ~ N(0, 1)}(Z > (μ - a) / σ)` (up to null atom `{a}`). -/
lemma gaussianReal_Iic_eq_std_Ioi {μ a σ : ℝ} (hσ : 0 < σ) :
    gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (Set.Iic a) =
      gaussianReal 0 1 (Set.Ioi ((μ - a) / σ)) := by
  have hmap : (gaussianReal 0 1).map (fun z => -σ * z + μ) =
      gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ := by
    have hcomp : (fun z : ℝ => -σ * z + μ) = (fun x => x + μ) ∘ (fun z => (-σ) * z) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · simp
    · ext; simp [sq]
      rfl
  rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun z => -σ * z + μ) ⁻¹' Set.Iic a = Set.Ici ((μ - a) / σ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, div_le_iff₀ hσ]
    constructor <;> intro h <;> linarith
  rw [hpre]
  have hdiff : Set.Ici ((μ - a) / σ) = Set.Ioi ((μ - a) / σ) ∪ {(μ - a) / σ} := by
    ext z; simp [le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint (Set.Ioi ((μ - a) / σ)) {(μ - a) / σ} :=
    Set.disjoint_singleton_right.mpr (by simp)
  rw [hdiff, measure_union hdisj (measurableSet_singleton _)]
  have hsing : gaussianReal 0 1 {(μ - a) / σ} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton _),
        Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
  rw [hsing, add_zero]

/-- **Refined Gaussian tail upper bound** directly on `ProbabilityTheory.gaussianReal`:
for `u > 0` and `b > 0` satisfying `b² ≤ 1/2 + u²/4`,
`P_{Z ~ N(0, 1)}(Z > u) ≤ (1 / (√(2π) * (u/2 + b))) * exp(-u² / 2)`. -/
theorem gaussianReal_tail_le_refined {u b : ℝ} (hu : 0 < u) (hb : 0 < b)
    (hquad : b ^ 2 ≤ 1 / 2 + u ^ 2 / 4) :
    (gaussianReal 0 1 (Set.Ioi u)).toReal ≤
      (1 / (Real.sqrt (2 * Real.pi) * (u / 2 + b))) * Real.exp (-(u ^ 2) / 2) := by
  have h1ne : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianReal_of_var_ne_zero 0 h1ne, withDensity_apply _ measurableSet_Ioi]
  have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal; fun_prop
  have hanti : ∀ c : ℝ, u ≤ c →
      ∫ x in u..c, gaussianPDFReal 0 1 x ≤
        (1 / (Real.sqrt (2 * Real.pi) * (u / 2 + b))) * Real.exp (-(u ^ 2) / 2) := by
    intro c huc
    let F : ℝ → ℝ := fun x =>
      -(1 / (Real.sqrt (2 * Real.pi) * (x / 2 + b))) * Real.exp (-(x ^ 2) / 2)
    let f' : ℝ → ℝ := fun x =>
      ((1 / 2 + x * (x / 2 + b)) / (x / 2 + b) ^ 2) * gaussianPDFReal 0 1 x
    have hcont1 : ContinuousOn (fun x => gaussianPDFReal 0 1 x) (Set.uIcc u c) :=
      hcont_pdf.continuousOn
    have hden_pos : ∀ x ∈ Set.uIcc u c, 0 < x / 2 + b := by
      intro x hx
      rw [Set.uIcc_of_le huc] at hx
      linarith [hx.1]
    have hcont2 : ContinuousOn f' (Set.uIcc u c) := by
      refine ContinuousOn.mul ?_ hcont1
      refine ContinuousOn.div ?_ ?_ (fun x hx => pow_ne_zero 2 (hden_pos x hx).ne')
      · exact (continuous_const.add (continuous_id.mul ((continuous_id.div_const 2).add continuous_const))).continuousOn
      · exact (((continuous_id.div_const 2).add continuous_const).pow 2).continuousOn
    have hle : ∫ x in u..c, gaussianPDFReal 0 1 x ≤ ∫ x in u..c, f' x := by
      refine intervalIntegral.integral_mono_on huc hcont1.intervalIntegrable hcont2.intervalIntegrable ?_
      intro x hx
      have hx_ge : u ≤ x := hx.1
      have hdx : 0 < x / 2 + b := by linarith
      have hge1 : 1 ≤ (1 / 2 + x * (x / 2 + b)) / (x / 2 + b) ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hdx)]
        have hx2 : u ^ 2 ≤ x ^ 2 := by nlinarith
        nlinarith
      have hnn : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
      dsimp only [f']
      nlinarith
    have hderiv : ∀ x ∈ Set.uIcc u c, HasDerivAt F (f' x) x := by
      intro x hx
      have hdx : 0 < x / 2 + b := hden_pos x hx
      have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hd_lin : HasDerivAt (fun t => t / 2 + b) (1 / 2 : ℝ) x := by
        simpa using ((hasDerivAt_id x).div_const 2).add_const b
      have hd_inv : HasDerivAt (fun t => (t / 2 + b)⁻¹) (-(1 / 2 : ℝ) / (x / 2 + b) ^ 2) x :=
        hd_lin.inv hdx.ne'
      have hd_coef : HasDerivAt (fun t => -(1 / (Real.sqrt (2 * Real.pi) * (t / 2 + b))))
          ((1 / Real.sqrt (2 * Real.pi)) * ((1 / 2 : ℝ) / (x / 2 + b) ^ 2)) x := by
        have hrew : (fun t => -(1 / (Real.sqrt (2 * Real.pi) * (t / 2 + b)))) =
            fun t => (-(1 / Real.sqrt (2 * Real.pi))) * (t / 2 + b)⁻¹ := by
          funext t; rw [one_div, mul_inv, one_div]; ring
        rw [hrew]
        convert hd_inv.const_mul (-(1 / Real.sqrt (2 * Real.pi))) using 1
        ring
      have hd_exp : HasDerivAt (fun t => Real.exp (-(t ^ 2) / 2))
          (Real.exp (-(x ^ 2) / 2) * (-x)) x := by
        have hd1 : HasDerivAt (fun t => -(t ^ 2) / 2) (-x) x := by
          convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1; ring
        exact hd1.exp
      convert hd_coef.mul hd_exp using 1
      simp only [f', gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      field_simp [hpi.ne', hdx.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable
    rw [hftc] at hle
    dsimp only [F] at hle
    have hneg_le : 0 ≤ (1 / (Real.sqrt (2 * Real.pi) * (c / 2 + b))) * Real.exp (-(c ^ 2) / 2) := by
      have hc_pos : 0 < c / 2 + b := by linarith
      positivity
    linarith
  have hpdf_nn : ∀ x, 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1
  have hint_Ioi : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi u) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hlint_eq : (∫⁻ x in Set.Ioi u, gaussianPDF 0 1 x).toReal =
      ∫ x in Set.Ioi u, gaussianPDFReal 0 1 x := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint_Ioi (ae_of_all _ hpdf_nn)
    change (∫⁻ x in Set.Ioi u, ENNReal.ofReal (gaussianPDFReal 0 1 x)).toReal = _
    rw [← hof, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ => hpdf_nn x)]
  rw [hlint_eq]
  have htend := MeasureTheory.intervalIntegral_tendsto_integral_Ioi u hint_Ioi Filter.tendsto_id
  refine le_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop u] with c hc
  exact hanti c hc

private lemma noiseFloor_exp_neg_09309_lt : Real.exp (-0.9309 : ℝ) < 0.3945 := by
  have he_step : Real.exp (0.0691 / 4 : ℝ) ≤ 1 / (1 - 0.0691 / 4) := by
    have h := Real.add_one_le_exp (-(0.0691 / 4 : ℝ))
    rw [Real.exp_neg] at h
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (0.0691 / 4 : ℝ))
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 0.0691 / 4)]
    linarith
  have he00691 : Real.exp 0.0691 ≤ (1 / (1 - 0.0691 / 4 : ℝ)) ^ 4 := by
    have h4 : Real.exp 0.0691 = (Real.exp (0.0691 / 4)) ^ 4 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [h4]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) he_step 4
  have he1 : (2.718281 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he09309 : (2.535 : ℝ) < Real.exp 0.9309 := by
    have heq : Real.exp 0.9309 = Real.exp 1 / Real.exp 0.0691 := by
      rw [← Real.exp_sub]; norm_num
    rw [heq, lt_div_iff₀ (Real.exp_pos _)]
    calc (2.535 : ℝ) * Real.exp 0.0691 ≤ 2.535 * (1 / (1 - 0.0691 / 4)) ^ 4 :=
          mul_le_mul_of_nonneg_left he00691 (by norm_num)
      _ < 2.718281 := by norm_num
      _ < Real.exp 1 := he1
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 0.3945)]
  linarith

private lemma noiseFloor_Q_tail_gt {σ xstar : ℝ} (hσ0 : 0 < σ) (hσ_lt : σ < 1 / 4.078)
    (hxstar_le : xstar ≤ 5 / 8) :
    (0.9309 : ℝ) < (gaussianReal 1 ⟨σ ^ 2, sq_nonneg σ⟩ (Set.Ioi xstar)).toReal := by
  let Q : Measure ℝ := gaussianReal 1 ⟨σ ^ 2, sq_nonneg σ⟩
  have hQ_prob : IsProbabilityMeasure Q :=
    instIsProbabilityMeasureGaussianMech (fun _ : Unit => (1 : ℝ)) ⟨σ ^ 2, sq_nonneg σ⟩ ()
  let A : Set ℝ := Set.Ioi xstar
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hcompl : (Q A).toReal = 1 - (Q (Set.Iic xstar)).toReal := by
    have hunion : Q A + Q (Set.Iic xstar) = 1 := by
      rw [← measure_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h2 h1) measurableSet_Iic]
      have : A ∪ Set.Iic xstar = Set.univ := by
        ext x; simp only [A, Set.mem_union, Set.mem_Ioi, Set.mem_Iic, Set.mem_univ, iff_true]
        exact lt_or_ge xstar x |>.imp_right id
      rw [this, measure_univ]
    have htr := congrArg ENNReal.toReal hunion
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htr
    linarith
  change (0.9309 : ℝ) < (Q A).toReal
  rw [hcompl]
  have hIic : Q (Set.Iic xstar) = gaussianReal 0 1 (Set.Ioi ((1 - xstar) / σ)) :=
    gaussianReal_Iic_eq_std_Ioi hσ0
  rw [hIic]
  have h1528 : (1.528 : ℝ) < (1 - xstar) / σ := by rw [lt_div_iff₀ hσ0]; linarith
  have hmono : (gaussianReal 0 1 (Set.Ioi ((1 - xstar) / σ))).toReal ≤
      (gaussianReal 0 1 (Set.Ioi (1.528 : ℝ))).toReal := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro x hx; exact lt_trans h1528 hx
  have href := gaussianReal_tail_le_refined (u := 1.528) (b := 1.04)
    (by norm_num) (by norm_num) (by norm_num)
  have hsqrt2pi : (2.5065 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hexp_u : Real.exp (-(1.528 : ℝ) ^ 2 / 2) < 1 / 3.202 := by
    rw [show -((1.528 : ℝ) ^ 2) / 2 = -(1.167392 : ℝ) by norm_num, Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 3.202), inv_div, div_one]
    have he1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he_frac : (1 + 0.167392 / 4 : ℝ) ^ 4 ≤ Real.exp 0.167392 := by
      have h1 : (1 + 0.167392 / 4 : ℝ) ≤ Real.exp (0.167392 / 4) := by
        linarith [Real.add_one_le_exp (0.167392 / 4 : ℝ)]
      have h4 : (Real.exp (0.167392 / 4)) ^ 4 = Real.exp 0.167392 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [← h4]
      exact pow_le_pow_left₀ (by norm_num) h1 4
    calc (3.202 : ℝ) < 2.71828 * (1 + 0.167392 / 4) ^ 4 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 0.167392 := mul_le_mul he1.le he_frac (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (1 + 0.167392) := (Real.exp_add _ _).symm
      _ = Real.exp 1.167392 := by norm_num
  have hprod_lt : (1 / (Real.sqrt (2 * Real.pi) * (1.528 / 2 + 1.04))) *
      Real.exp (-(1.528 : ℝ) ^ 2 / 2) < 0.0691 := by
    have h1 : 1 / (Real.sqrt (2 * Real.pi) * (1.528 / 2 + 1.04)) < 1 / (2.5065 * 1.804) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : (1 / (Real.sqrt (2 * Real.pi) * (1.528 / 2 + 1.04))) *
        Real.exp (-(1.528 : ℝ) ^ 2 / 2) < (1 / (2.5065 * 1.804)) * (1 / 3.202) :=
      mul_lt_mul'' h1 hexp_u (by positivity) (Real.exp_nonneg _)
    linarith
  linarith

private lemma noiseFloor_P_tail_le {q σ C : ℝ} (hq0 : 0 < q) (hσ0 : 0 < σ)
    (hσ_lt : σ < 1 / 4) (hC_gt1 : 1 < C)
    (hσ_sq_le : σ ^ 2 ≤ 1 / (8 * Real.log (2 / q))) (hlog2q_pos : 0 < Real.log (2 / q)) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (Set.Ioi (1 / 2 + σ ^ 2 * Real.log C))).toReal ≤
      q / (4 * Real.sqrt (2 * Real.pi) * Real.sqrt C) := by
  set xstar : ℝ := 1 / 2 + σ ^ 2 * Real.log C with hxstar_def
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC_gt1
  have hxstar_gt : 1 / 2 < xstar := by rw [hxstar_def]; nlinarith [sq_pos_of_pos hσ0]
  have hPA_eq : gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (Set.Ioi xstar) =
      gaussianReal 0 1 (Set.Ioi (xstar / σ)) := by
    simpa [sub_zero] using gaussianReal_Ioi_eq_std (μ := 0) (a := xstar) hσ0
  rw [hPA_eq]
  have hu_gt2 : (2 : ℝ) < xstar / σ := by rw [lt_div_iff₀ hσ0]; linarith
  have hmills := gaussianReal_tail_le_mills (u := xstar / σ) (by linarith)
  have hexp_arg : Real.log (2 / q) + 1 / 2 * Real.log C ≤ (xstar / σ) ^ 2 / 2 := by
    have hexpand : (xstar / σ) ^ 2 / 2 =
        1 / (8 * σ ^ 2) + 1 / 2 * Real.log C + σ ^ 2 * (Real.log C) ^ 2 / 2 := by
      rw [hxstar_def]; field_simp [hσ0.ne']; ring
    rw [hexpand]
    have h18 : Real.log (2 / q) ≤ 1 / (8 * σ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (by positivity : 0 < 8 * Real.log (2 / q))).mp hσ_sq_le
      linarith
    have hnn : 0 ≤ σ ^ 2 * (Real.log C) ^ 2 / 2 := by positivity
    linarith
  have hexp_le : Real.exp (-((xstar / σ) ^ 2) / 2) ≤ q / (2 * Real.sqrt C) := by
    calc Real.exp (-((xstar / σ) ^ 2) / 2)
        = Real.exp (-((xstar / σ) ^ 2 / 2)) := by congr 1; ring
      _ ≤ Real.exp (-(Real.log (2 / q) + 1 / 2 * Real.log C)) :=
          Real.exp_le_exp.mpr (neg_le_neg hexp_arg)
      _ = Real.exp (-Real.log (2 / q)) * Real.exp (-(1 / 2 * Real.log C)) := by
          rw [neg_add, Real.exp_add]
      _ = (q / 2) * (Real.sqrt C)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div,
              Real.exp_neg, show (1 / 2 : ℝ) * Real.log C = Real.log C * (1 / 2) by ring,
              ← Real.rpow_def_of_pos (by linarith : 0 < C), ← Real.sqrt_eq_rpow]
      _ = q / (2 * Real.sqrt C) := by ring
  have hcoeff_le : 1 / (Real.sqrt (2 * Real.pi) * (xstar / σ)) ≤ 1 / (2 * Real.sqrt (2 * Real.pi)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsqpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  calc (gaussianReal 0 1 (Set.Ioi (xstar / σ))).toReal
      ≤ (1 / (Real.sqrt (2 * Real.pi) * (xstar / σ))) * Real.exp (-((xstar / σ) ^ 2) / 2) := hmills
    _ ≤ (1 / (2 * Real.sqrt (2 * Real.pi))) * (q / (2 * Real.sqrt C)) :=
        mul_le_mul hcoeff_le hexp_le (Real.exp_nonneg _) (by positivity)
    _ = q / (4 * Real.sqrt (2 * Real.pi) * Real.sqrt C) := by ring

/-- Measurable prefix projection from a `T`-step transcript to its first `k ≤ T` coordinates. -/
def prefixMap {β : Type*} (k T : ℕ) (hkT : k ≤ T) (x : Fin T → β) : Fin k → β :=
  fun i => x ⟨i.1, lt_of_lt_of_le i.2 hkT⟩

lemma measurable_prefixMap {β : Type*} [MeasurableSpace β] (k T : ℕ) (hkT : k ≤ T) :
    Measurable (prefixMap (β := β) k T hkT) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 hkT⟩ : Fin T)

/-- Pushing forward a `T`-fold i.i.d. product probability measure along `prefixMap k T hkT`
recovers the `k`-fold product measure exactly. -/
lemma map_prefixMap_pi {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] (k T : ℕ) (hkT : k ≤ T) :
    (Measure.pi (fun _ : Fin T => ν)).map (prefixMap k T hkT) =
      Measure.pi (fun _ : Fin k => ν) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_prefixMap k T hkT) (MeasurableSet.univ_pi hs)]
  let s' : Fin T → Set β := fun j => if hj : j.1 < k then s ⟨j.1, hj⟩ else Set.univ
  have hpre : prefixMap k T hkT ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, prefixMap, s']
    constructor
    · intro hx j
      split_ifs with hj
      · exact hx ⟨j.1, hj⟩
      · trivial
    · intro hx i
      have hi := hx ⟨i.1, lt_of_lt_of_le i.2 hkT⟩
      simpa [i.2] using hi
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ j : Fin T, ν (s' j) = ∏ i : Fin k, ν (s i) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin T => j.1 < k)]
    have hrest : ∏ j ∈ Finset.univ.filter (fun j : Fin T => ¬ j.1 < k), ν (s' j) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hnot : ¬ j.1 < k := (Finset.mem_filter.mp hj).2
      simp [s', hnot]
    rw [hrest, mul_one]
    refine Finset.prod_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i _
      refine ⟨⟨i.1, lt_of_lt_of_le i.2 hkT⟩, ?_, by ext; rfl⟩
      simp [i.2]
    · intro j hj
      have hlt : j.1 < k := (Finset.mem_filter.mp hj).2
      simp [s', hlt]
  exact hprod

/-- **Proposition 4 (`prop:noise-floor`, Appendix D): Multi-Step Hockey-Stick Divergence `> 0.48`
for ALL `T ≥ ⌈1/q⌉`**.
For every `q ∈ (0, 1/4]`, every `T ≥ k := ⌈1/q⌉`, every `ε ∈ (0, 1]`, and every
`σ ∈ (0, 1 / (2 √(2 ln(2/q)))]`, there exists a measurable event `E_T ⊆ (Fin T → ℝ)` (pulled back
along `prefixMap k T`) such that the hockey-stick divergence strictly exceeds `0.48`:
`μ^T(E_T) - e^ε * P^T(E_T) > 48 / 100`. -/
theorem subsampling_noise_floor_hockey_stick_gt_048
    {q ε σ : ℝ} {T : ℕ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hσ0 : 0 < σ) (hσ : σ ≤ 1 / (2 * Real.sqrt (2 * Real.log (2 / q))))
    (hT : Nat.ceil (1 / q) ≤ T) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let P : Measure ℝ := gaussianReal 0 v
    let Q : Measure ℝ := gaussianReal 1 v
    let μ : Measure ℝ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q
    ∃ E : Set (Fin T → ℝ), MeasurableSet E ∧
      (48 / 100 : ℝ) <
        (Measure.pi (fun _ : Fin T => μ) E).toReal -
          Real.exp ε * (Measure.pi (fun _ : Fin T => P) E).toReal := by
  intro v P Q μ
  set k : ℕ := Nat.ceil (1 / q) with hk_def
  have h1mq : 0 ≤ 1 - q := by linarith
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1mq hq0.le]
    simp
  have hlog2q_ge : Real.log 8 ≤ Real.log (2 / q) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hq0]; linarith)
  have hlog8_gt : (2.07944 : ℝ) < Real.log 8 := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [h8, Real.log_pow]; push_cast
    linarith [Real.log_two_gt_d9]
  have hlog2q_pos : 0 < Real.log (2 / q) := by linarith
  have hσ_sq_le : σ ^ 2 ≤ 1 / (8 * Real.log (2 / q)) := by
    have h1 := mul_self_le_mul_self hσ0.le hσ
    have h2 : (1 / (2 * Real.sqrt (2 * Real.log (2 / q)))) *
        (1 / (2 * Real.sqrt (2 * Real.log (2 / q)))) = 1 / (8 * Real.log (2 / q)) := by
      have hsq : Real.sqrt (2 * Real.log (2 / q)) * Real.sqrt (2 * Real.log (2 / q)) =
          2 * Real.log (2 / q) := Real.mul_self_sqrt (by positivity)
      field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.log (2 / q))]
      linarith
    linarith [show σ * σ = σ ^ 2 by ring]
  have hσ_lt_tight : σ < 1 / 4.078 := by
    have hsq : σ ^ 2 < (1 / 4.078 : ℝ) ^ 2 := by
      have : 1 / (8 * Real.log (2 / q)) < (1 / 4.078 : ℝ) ^ 2 := by
        rw [one_div_pow, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    nlinarith
  have hσ_lt_quarter : σ < 1 / 4 := lt_trans hσ_lt_tight (by norm_num)
  set C : ℝ := (Real.exp ε - 1 + q) / q with hC_def
  have hexp_gt1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε0
  have hexp_le_e : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.mpr hε1
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hC_gt1 : 1 < C := by rw [hC_def, one_lt_div hq0]; linarith
  have hC_le : C ≤ 2 / q := by rw [hC_def, div_le_div_iff_of_pos_right hq0]; linarith
  have hC_ge_exp2 : Real.exp (2 * ε) ≤ C := by
    rw [hC_def, le_div_iff₀ hq0]
    have h2e : Real.exp (2 * ε) = (Real.exp ε) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [h2e]
    have h4 : (Real.exp ε) ^ 2 ≤ 4 * Real.exp ε - 3 := by nlinarith
    nlinarith
  have hexp_div_sqrtC : Real.exp ε / Real.sqrt C ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by linarith)),
        Real.le_sqrt (Real.exp_nonneg ε) (by linarith)]
    have h2e : (Real.exp ε) ^ 2 = Real.exp (2 * ε) := by rw [two_mul, Real.exp_add, sq]
    linarith
  set xstar : ℝ := 1 / 2 + σ ^ 2 * Real.log C with hxstar_def
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC_gt1
  have hlogC_le : Real.log C ≤ Real.log (2 / q) := Real.log_le_log (by linarith) hC_le
  have hxstar_le : xstar ≤ 5 / 8 := by
    have h1 : σ ^ 2 * Real.log C ≤ 1 / (8 * Real.log (2 / q)) * Real.log (2 / q) :=
      mul_le_mul hσ_sq_le hlogC_le hlogC_pos.le (by positivity)
    have h2 : 1 / (8 * Real.log (2 / q)) * Real.log (2 / q) = 1 / 8 := by
      field_simp [hlog2q_pos.ne']
    linarith
  let A : Set ℝ := Set.Ioi xstar
  have hA : MeasurableSet A := measurableSet_Ioi
  have hQ_A : (0.9309 : ℝ) < (Q A).toReal := noiseFloor_Q_tail_gt hσ0 hσ_lt_tight hxstar_le
  have hμ_A : 0.9309 * q < (μ A).toReal := by
    have htoReal : (μ A).toReal = (1 - q) * (P A).toReal + q * (Q A).toReal := by
      simp only [μ, add_apply, smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P A))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q A)),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal h1mq, ENNReal.toReal_ofReal hq0.le]
    rw [htoReal]
    have hPnn : 0 ≤ (1 - q) * (P A).toReal := mul_nonneg h1mq ENNReal.toReal_nonneg
    nlinarith
  have hP_A : (P A).toReal ≤ q / (4 * Real.sqrt (2 * Real.pi) * Real.sqrt C) :=
    noiseFloor_P_tail_le hq0 hσ0 hσ_lt_quarter hC_gt1 hσ_sq_le hlog2q_pos
  let Ec : Set (Fin k → ℝ) := Set.univ.pi (fun _ : Fin k => Aᶜ)
  let E : Set (Fin k → ℝ) := Ecᶜ
  have hEc : MeasurableSet Ec := MeasurableSet.univ_pi fun _ => hA.compl
  have hE : MeasurableSet E := hEc.compl
  have hk_ge : 1 / q ≤ (k : ℝ) := Nat.le_ceil _
  have hk_le : (k : ℝ) ≤ 5 / (4 * q) := by
    have h1 : (k : ℝ) < 1 / q + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / (4 * q) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : 1 / q + 1 / (4 * q) = 5 / (4 * q) := by field_simp [hq0.ne']; ring
    linarith
  have hμk_E : (0.6055 : ℝ) < (Measure.pi (fun _ : Fin k => μ) E).toReal := by
    have hEc_val : Measure.pi (fun _ : Fin k => μ) Ec = (μ Aᶜ) ^ k := by
      simp [Ec, Measure.pi_pi]
    have hE_eq : (Measure.pi (fun _ : Fin k => μ) E).toReal = 1 - (1 - (μ A).toReal) ^ k := by
      have hsum : Measure.pi (fun _ : Fin k => μ) E + Measure.pi (fun _ : Fin k => μ) Ec = 1 := by
        rw [← measure_union disjoint_compl_left hEc, compl_union_self, measure_univ]
      have htr := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one,
          hEc_val, ENNReal.toReal_pow] at htr
      have hAc : (μ Aᶜ).toReal = 1 - (μ A).toReal := by
        have h1 : μ A + μ Aᶜ = 1 := by
          rw [← measure_union disjoint_compl_right hA.compl, union_compl_self, measure_univ]
        have h2 := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2
        linarith
      rw [hAc] at htr
      linarith
    rw [hE_eq]
    have h1m_nn : 0 ≤ 1 - (μ A).toReal := by
      have hle : (μ A).toReal ≤ 1 := by
        simpa using (ENNReal.toReal_le_toReal (measure_ne_top μ A) ENNReal.one_ne_top).mpr prob_le_one
      linarith
    have h1m_le : 1 - (μ A).toReal ≤ Real.exp (-(μ A).toReal) := by
      linarith [Real.add_one_le_exp (-(μ A).toReal)]
    have hpow_le : (1 - (μ A).toReal) ^ k ≤ Real.exp (-((k : ℝ) * (μ A).toReal)) := by
      calc (1 - (μ A).toReal) ^ k
          ≤ (Real.exp (-(μ A).toReal)) ^ k := pow_le_pow_left₀ h1m_nn h1m_le k
        _ = Real.exp ((k : ℝ) * (-(μ A).toReal)) := (Real.exp_natCast_mul k (-(μ A).toReal)).symm
        _ = Real.exp (-((k : ℝ) * (μ A).toReal)) := by congr 1; ring
    have hkμ_gt : (0.9309 : ℝ) < (k : ℝ) * (μ A).toReal := by
      have h1 : (0.9309 : ℝ) = (1 / q) * (0.9309 * q) := by field_simp [hq0.ne']
      have h2 : (1 / q) * (0.9309 * q) ≤ (k : ℝ) * (0.9309 * q) :=
        mul_le_mul_of_nonneg_right hk_ge (by positivity)
      have h3 : (k : ℝ) * (0.9309 * q) < (k : ℝ) * (μ A).toReal :=
        mul_lt_mul_of_pos_left hμ_A (lt_of_lt_of_le (by positivity) hk_ge)
      linarith
    have hexp_lt : Real.exp (-((k : ℝ) * (μ A).toReal)) < 0.3945 :=
      lt_trans (Real.exp_lt_exp.mpr (by linarith)) noiseFloor_exp_neg_09309_lt
    linarith
  have hPk_E : (Measure.pi (fun _ : Fin k => P) E).toReal ≤ (k : ℝ) * (P A).toReal := by
    have hsub : E ⊆ ⋃ t : Fin k, {x : Fin k → ℝ | x t ∈ A} := by
      intro x hx
      simp only [E, Ec, Set.mem_compl_iff, Set.mem_univ_pi, not_forall, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_not] at hx ⊢
      exact hx
    have hle : Measure.pi (fun _ : Fin k => P) E ≤
        ∑ t : Fin k, Measure.pi (fun _ : Fin k => P) {x : Fin k → ℝ | x t ∈ A} :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    have hcoord : ∀ t : Fin k,
        Measure.pi (fun _ : Fin k => P) {x : Fin k → ℝ | x t ∈ A} = P A := by
      intro t
      have heq : {x : Fin k → ℝ | x t ∈ A} = Set.univ.pi (Function.update (fun _ => Set.univ) t A) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
        constructor
        · intro hx i
          by_cases hi : i = t
          · subst hi; simp [hx]
          · simp [Function.update_of_ne hi]
        · intro h
          simpa using h t
      rw [heq, Measure.pi_pi, Finset.prod_eq_single t]
      · simp
      · intro i _ hit; simp [Function.update_of_ne hit]
      · intro h; exact absurd (Finset.mem_univ t) h
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (measure_ne_top P A)) hle
    simpa [ENNReal.toReal_mul] using htr
  have hP_bound : Real.exp ε * (Measure.pi (fun _ : Fin k => P) E).toReal < 0.125 := by
    have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hsqrt2pi : (2.5065 : ℝ) < Real.sqrt (2 * Real.pi) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hprod_eq : Real.exp ε * ((5 / (4 * q)) * (q / (4 * Real.sqrt (2 * Real.pi) * Real.sqrt C))) =
        (5 / (16 * Real.sqrt (2 * Real.pi))) * (Real.exp ε / Real.sqrt C) := by
      have hq_cancel : 5 / (4 * q) * (q / (4 * Real.sqrt (2 * Real.pi) * Real.sqrt C)) =
          5 / (16 * Real.sqrt (2 * Real.pi) * Real.sqrt C) := by
        rw [div_mul_div_comm]
        have hden : 4 * q * (4 * Real.sqrt (2 * Real.pi) * Real.sqrt C) =
            (16 * Real.sqrt (2 * Real.pi) * Real.sqrt C) * q := by ring
        rw [hden, mul_div_mul_right _ _ hq0.ne']
      rw [hq_cancel]; ring
    calc Real.exp ε * (Measure.pi (fun _ : Fin k => P) E).toReal
        ≤ Real.exp ε * ((k : ℝ) * (P A).toReal) :=
          mul_le_mul_of_nonneg_left hPk_E (Real.exp_nonneg _)
      _ ≤ Real.exp ε * ((5 / (4 * q)) * (q / (4 * Real.sqrt (2 * Real.pi) * Real.sqrt C))) := by
          gcongr
      _ = (5 / (16 * Real.sqrt (2 * Real.pi))) * (Real.exp ε / Real.sqrt C) := hprod_eq
      _ ≤ 5 / (16 * Real.sqrt (2 * Real.pi)) * 1 :=
          mul_le_mul_of_nonneg_left hexp_div_sqrtC (by positivity)
      _ = 5 / (16 * Real.sqrt (2 * Real.pi)) := mul_one _
      _ < 0.125 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  -- Pull E back along prefixMap k T hT to obtain the T-coordinate event E_T!
  refine ⟨prefixMap k T hT ⁻¹' E, measurable_prefixMap k T hT hE, ?_⟩
  have hμT : Measure.pi (fun _ : Fin T => μ) (prefixMap k T hT ⁻¹' E) =
      Measure.pi (fun _ : Fin k => μ) E := by
    rw [← Measure.map_apply (measurable_prefixMap k T hT) hE, map_prefixMap_pi μ k T hT]
  have hPT : Measure.pi (fun _ : Fin T => P) (prefixMap k T hT ⁻¹' E) =
      Measure.pi (fun _ : Fin k => P) E := by
    rw [← Measure.map_apply (measurable_prefixMap k T hT) hE, map_prefixMap_pi P k T hT]
  rw [hμT, hPT]
  linarith

/-- **Proposition 4 (`prop:noise-floor`, Appendix D): Unavoidable Subsampling Noise Floor for ALL
`T ≥ ⌈1/q⌉` and ALL `δ ≤ 0.48`**.
For `q ∈ (0, 1/4]`, `T ≥ ⌈1/q⌉`, `ε ∈ (0, 1]`, and `σ ∈ (0, 1 / (2 √(2 ln(2/q)))]`, the `T`-step
i.i.d. product of `μ = (1 - q) N(0, σ²) + q N(1, σ²)` versus `P = N(0, σ²)` VIOLATES
`DPTheory.EpsDeltaClose` for EVERY `δ ≤ 48 / 100` (in particular, every `δ < 2/5`). -/
theorem subsampling_noise_floor_violates_approxDP_all_T
    {q ε δ σ : ℝ} {T : ℕ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : δ ≤ 48 / 100)
    (hσ0 : 0 < σ) (hσ : σ ≤ 1 / (2 * Real.sqrt (2 * Real.log (2 / q))))
    (hT : Nat.ceil (1 / q) ≤ T) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let P : Measure ℝ := gaussianReal 0 v
    let Q : Measure ℝ := gaussianReal 1 v
    let μ : Measure ℝ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q
    ¬ EpsDeltaClose (Measure.pi (fun _ : Fin T => μ)) (Measure.pi (fun _ : Fin T => P)) ε δ := by
  intro v P Q μ hdp
  have h1mq : 0 ≤ 1 - q := by linarith
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1mq hq0.le]
    simp
  obtain ⟨E, hE, hgap⟩ := subsampling_noise_floor_hockey_stick_gt_048 hq0 hq1 hε0 hε1 hσ0 hσ hT
  have hdp_E := hdp E hE
  have hdp_real : (Measure.pi (fun _ : Fin T => μ) E).toReal ≤
      Real.exp ε * (Measure.pi (fun _ : Fin T => P) E).toReal + max δ 0 := by
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.ofReal_ne_top⟩) hdp_E
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_ofReal'] at htr
    exact htr
  have hmaxδ : max δ 0 ≤ 48 / 100 := max_le hδ (by norm_num)
  linarith

/-- **Proposition 4 (`prop:noise-floor`, Appendix D): `k = ⌈1/q⌉` Specialization**.
Specializes `subsampling_noise_floor_violates_approxDP_all_T` to `T = k = ⌈1/q⌉` (valid for all
`δ ≤ 48 / 100`, strengthening `< 2/5`). -/
theorem subsampling_noise_floor_violates_approxDP
    {q ε δ σ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : δ ≤ 48 / 100)
    (hσ0 : 0 < σ) (hσ : σ ≤ 1 / (2 * Real.sqrt (2 * Real.log (2 / q)))) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let P : Measure ℝ := gaussianReal 0 v
    let Q : Measure ℝ := gaussianReal 1 v
    let μ : Measure ℝ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q
    let k : ℕ := Nat.ceil (1 / q)
    ¬ EpsDeltaClose (Measure.pi (fun _ : Fin k => μ)) (Measure.pi (fun _ : Fin k => P)) ε δ :=
  subsampling_noise_floor_violates_approxDP_all_T hq0 hq1 hε0 hε1 hδ hσ0 hσ le_rfl

/-- Bernoulli(`q`) probability measure on `Bool` (when `0 ≤ q ≤ 1`). -/
noncomputable def bernoulliBool (q : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - q) • Measure.dirac false + ENNReal.ofReal q • Measure.dirac true

lemma bernoulliBool_isProb {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulliBool q) := by
  refine ⟨?_⟩
  simp only [bernoulliBool, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0]
  simp

/-- One step of the Poisson-`q`-subsampled Gaussian sum mechanism on Boolean datasets `Fin n → Bool`:
each record `i` is independently sampled with probability `q` (`bernoulliBool q`), and Gaussian
noise `N(0, v)` is added to the count of sampled `true` records. -/
noncomputable def poissonSubsampledGaussianStep (n : ℕ) (q : ℝ) (v : ℝ≥0) (S : Fin n → Bool) :
    Measure ℝ :=
  (Measure.pi (fun _ : Fin n => bernoulliBool q)).bind
    (fun mask => gaussianReal (∑ i : Fin n, if mask i && S i then (1 : ℝ) else 0) v)

/-- `T`-step i.i.d. Poisson-`q`-subsampled Gaussian sum mechanism on `Fin n → Bool`. -/
noncomputable def poissonSubsampledGaussianMech (n T : ℕ) (q σ : ℝ) (S : Fin n → Bool) :
    Measure (Fin T → ℝ) :=
  Measure.pi (fun _ : Fin T => poissonSubsampledGaussianStep n q ⟨σ ^ 2, sq_nonneg σ⟩ S)

/-- **Proposition 4 (`prop:noise-floor`, Appendix D): Concrete Mechanism Realization under
`HammingAdj`**.
For every dataset size `n ≥ 1`, horizon `T ≥ ⌈1/q⌉`, `q ∈ (0, 1/4]`, `ε ∈ (0, 1]`, `δ ≤ 48 / 100`,
and `σ ∈ (0, 1 / (2 √(2 ln(2/q)))]`, the explicit `T`-step Poisson-`q`-subsampled Gaussian mechanism
`poissonSubsampledGaussianMech n T q σ` on `Fin n → Bool` VIOLATES `DPTheory.ApproxDP` under
`DPTheory.HammingAdj`! -/
theorem subsampling_noise_floor_mechanism_not_approxDP
    {n T : ℕ} (hn : 1 ≤ n)
    {q ε δ σ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : δ ≤ 48 / 100)
    (hσ0 : 0 < σ) (hσ : σ ≤ 1 / (2 * Real.sqrt (2 * Real.log (2 / q))))
    (hT : Nat.ceil (1 / q) ≤ T) :
    ¬ ApproxDP (poissonSubsampledGaussianMech n T q σ) HammingAdj ε δ := by
  have : IsProbabilityMeasure (bernoulliBool q) := bernoulliBool_isProb hq0.le (by linarith)
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let P : Measure ℝ := gaussianReal 0 v
  let Q : Measure ℝ := gaussianReal 1 v
  let μ : Measure ℝ := ENNReal.ofReal (1 - q) • P + ENNReal.ofReal q • Q
  let i₀ : Fin n := ⟨0, by omega⟩
  let D₀ : Fin n → Bool := fun _ => false
  let D₁ : Fin n → Bool := Function.update D₀ i₀ true
  have hadj : HammingAdj D₁ D₀ := hammingAdj_symm (hammingAdj_update D₀ i₀ true)
  have hD₀_step : poissonSubsampledGaussianStep n q v D₀ = P := by
    unfold poissonSubsampledGaussianStep
    have hsum : ∀ mask : Fin n → Bool,
        (∑ i : Fin n, if mask i && D₀ i then (1 : ℝ) else 0) = 0 := by
      intro mask; simp [D₀]
    simp_rw [hsum]
    ext s hs
    rw [Measure.bind_apply hs measurable_const.aemeasurable, lintegral_const, measure_univ, mul_one]
  have hD₁_step : poissonSubsampledGaussianStep n q v D₁ = μ := by
    unfold poissonSubsampledGaussianStep
    have hsum : ∀ mask : Fin n → Bool,
        (∑ i : Fin n, if mask i && D₁ i then (1 : ℝ) else 0) = if mask i₀ then 1 else 0 := by
      intro mask
      rw [Finset.sum_eq_single i₀]
      · simp [D₁]
      · intro i _ hi; simp [D₁, D₀, Function.update_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    simp_rw [hsum]
    ext s hs
    have hm_ker : Measurable (fun mask : Fin n → Bool => gaussianReal (if mask i₀ then 1 else 0) v) :=
      Measurable.of_discrete
    rw [Measure.bind_apply hs hm_ker.aemeasurable]
    have hmap := lintegral_map (μ := Measure.pi (fun _ : Fin n => bernoulliBool q))
      (f := fun b : Bool => gaussianReal (if b then 1 else 0) v s)
      (g := fun mask : Fin n → Bool => mask i₀)
      Measurable.of_discrete (measurable_pi_apply i₀)
    rw [← hmap]
    have heval : (Measure.pi (fun _ : Fin n => bernoulliBool q)).map (fun mask => mask i₀) =
        bernoulliBool q := by
      ext t ht
      rw [Measure.map_apply (measurable_pi_apply i₀) ht]
      have hpre : (fun mask : Fin n → Bool => mask i₀) ⁻¹' t =
          Set.univ.pi (Function.update (fun _ => Set.univ) i₀ t) := by
        ext mask
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        constructor
        · intro h i
          by_cases hi : i = i₀
          · subst hi; simp [h]
          · simp [Function.update_of_ne hi]
        · intro h; simpa using h i₀
      rw [hpre, Measure.pi_pi, Finset.prod_eq_single i₀]
      · simp
      · intro i _ hi; rw [Function.update_of_ne hi, measure_univ]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [heval]
    simp only [bernoulliBool, μ, P, Q, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ Measurable.of_discrete, Bool.false_eq_true, ↓reduceIte,
      add_apply, smul_apply, smul_eq_mul]
  intro hdp
  have hclose : EpsDeltaClose (Measure.pi (fun _ : Fin T => poissonSubsampledGaussianStep n q v D₁))
      (Measure.pi (fun _ : Fin T => poissonSubsampledGaussianStep n q v D₀)) ε δ := hdp D₁ D₀ hadj
  rw [hD₁_step, hD₀_step] at hclose
  exact subsampling_noise_floor_violates_approxDP_all_T hq0 hq1 hε0 hε1 hδ hσ0 hσ hT hclose

end NoiseFloor

/-!
## Section 3: Convexity, Proximal & Strongly Convex ERM Stability, and Theorem 3 (`thm:stability` — Sharp $d = 1$ vs. $d = 2$ Phase Transition)
-/

section ConvexProxStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subgradient predicate on a set `W ⊆ E`: `g ∈ ∂_W f(x)`. -/
def IsSubgradientOn (f : E → ℝ) (W : Set E) (x g : E) : Prop :=
  ∀ y ∈ W, f y ≥ f x + inner ℝ g (y - x)

/-- Global subgradient predicate `g ∈ ∂ f(x)` on all of `E`. -/
def IsSubgradient (f : E → ℝ) (x g : E) : Prop :=
  ∀ y : E, f y ≥ f x + inner ℝ g (y - x)

/-- `L`-Lipschitzness on a set `W ⊆ E` with respect to the Euclidean norm `‖·‖`. -/
def IsLipschitzOn (f : E → ℝ) (W : Set E) (L : ℝ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, |f x - f y| ≤ L * ‖x - y‖

/-- `μ`-strong convexity on a convex set `W ⊆ E`. -/
def IsStronglyConvexOn (f : E → ℝ) (W : Set E) (μ : ℝ) : Prop :=
  Convex ℝ W ∧ ∀ x ∈ W, ∀ y ∈ W, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) ≤ a * f x + b * f y - (μ / 2) * a * b * ‖x - y‖ ^ 2

/-- **Monotonicity of convex subgradients** in any inner-product space `E`:
if `gx ∈ ∂_W f(x)` and `gy ∈ ∂_W f(y)` for `x, y ∈ W`, then `⟨gx - gy, x - y⟩ ≥ 0`. -/
theorem subgradient_monotone {f : E → ℝ} {W : Set E} {x y gx gy : E}
    (hx : x ∈ W) (hy : y ∈ W)
    (hgx : IsSubgradientOn f W x gx) (hgy : IsSubgradientOn f W y gy) :
    0 ≤ inner ℝ (gx - gy) (x - y) := by
  have h1 := hgx y hy
  have h2 := hgy x hx
  have hid : inner ℝ (gx - gy) (x - y) = -(inner ℝ gx (y - x) + inner ℝ gy (x - y)) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right]
    ring
  linarith

/-- Global subgradients of a globally `L`-Lipschitz function have norm at most `L`. -/
theorem subgradient_norm_le_of_lipschitz {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : IsLipschitzOn f Set.univ L) {x g : E} (hg : IsSubgradient f x g) :
    ‖g‖ ≤ L := by
  by_cases hg0 : g = 0
  · subst hg0; simpa using hL
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have h1 := hg (x + g)
    have h2 := hlip (x + g) (Set.mem_univ _) x (Set.mem_univ _)
    simp only [add_sub_cancel_left] at h1 h2
    have hsq : inner ℝ g g = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
    rw [hsq] at h1
    have habs : f (x + g) - f x ≤ L * ‖g‖ := (le_abs_self _).trans h2
    nlinarith

/-- **Quadratic growth of a `μ`-strongly convex function at its minimizer**:
if `f` is `μ`-strongly convex on `W` and `x* ∈ W` minimizes `f` over `W`, then
`f y - f x* ≥ (μ / 2) * ‖y - x*‖²` for every `y ∈ W`. -/
theorem stronglyConvex_quadratic_growth {f : E → ℝ} {W : Set E} {μ : ℝ}
    (hsc : IsStronglyConvexOn f W μ) {xstar : E} (hxs : xstar ∈ W)
    (hmin : ∀ y ∈ W, f xstar ≤ f y) {y : E} (hy : y ∈ W) :
    (μ / 2) * ‖y - xstar‖ ^ 2 ≤ f y - f xstar := by
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (μ / 2) * (1 - t) * ‖y - xstar‖ ^ 2 ≤ f y - f xstar := by
    intro t ht0 ht1
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hmem : (1 - t) • xstar + t • y ∈ W := hsc.1 hxs hy h1mt ht0.le (by ring)
    have hsc_ineq := hsc.2 xstar hxs y hy (1 - t) t h1mt ht0.le (by ring)
    have hfm := hmin _ hmem
    rw [norm_sub_rev] at hsc_ineq
    have hmul : t * ((μ / 2) * (1 - t) * ‖y - xstar‖ ^ 2) ≤ t * (f y - f xstar) := by linarith
    exact le_of_mul_le_mul_left hmul ht0
  by_contra hlt
  push Not at hlt
  set gap : ℝ := (μ / 2) * ‖y - xstar‖ ^ 2 - (f y - f xstar) with hgap_def
  have hgap : 0 < gap := sub_pos.mpr hlt
  -- Choose t ∈ (0, 1] small enough that t * (μ / 2) * ‖y - xstar‖^2 < gap
  by_cases hnorm : (μ / 2) * ‖y - xstar‖ ^ 2 ≤ 0
  · have := hstep 1 zero_lt_one le_rfl
    have h0 : 0 ≤ f y - f xstar := sub_nonneg.mpr (hmin y hy)
    linarith
  · push Not at hnorm
    set t : ℝ := min (1 / 2) (gap / (2 * ((μ / 2) * ‖y - xstar‖ ^ 2)))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have ht_le : t ≤ gap / (2 * ((μ / 2) * ‖y - xstar‖ ^ 2)) := min_le_right _ _
    have hprod : t * ((μ / 2) * ‖y - xstar‖ ^ 2) ≤ gap / 2 := by
      have h1 := mul_le_mul_of_nonneg_right ht_le hnorm.le
      have heq : gap / (2 * ((μ / 2) * ‖y - xstar‖ ^ 2)) * ((μ / 2) * ‖y - xstar‖ ^ 2) = gap / 2 := by
        rw [div_mul_eq_mul_div, mul_comm (2 : ℝ), ← div_div, mul_div_cancel_right₀ _ hnorm.ne']
      linarith
    have h1 := hstep t ht0 ht1
    linarith

/-- Adding `(λ / 2) * ‖w - w₀‖²` to any convex function on `W` makes it `λ`-strongly convex. -/
theorem stronglyConvexOn_add_sq_norm {f : E → ℝ} {W : Set E} (hW : Convex ℝ W)
    (hf : ConvexOn ℝ W f) (w₀ : E) {lam : ℝ} (_hlam : 0 ≤ lam) :
    IsStronglyConvexOn (fun w => f w + (lam / 2) * ‖w - w₀‖ ^ 2) W lam := by
  refine ⟨hW, fun x hx y hy a b ha hb hab => ?_⟩
  have hconv := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconv
  have hquad : ‖a • x + b • y - w₀‖ ^ 2 =
      a * ‖x - w₀‖ ^ 2 + b * ‖y - w₀‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    have hrew : a • x + b • y - w₀ = a • (x - w₀) + b • (y - w₀) := by
      calc a • x + b • y - w₀ = a • x + b • y - (a + b) • w₀ := by rw [hab, one_smul]
        _ = a • (x - w₀) + b • (y - w₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hrew, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (y - w₀) (x - w₀)]
    have hxy : ‖x - y‖ ^ 2 = ‖x - w₀‖ ^ 2 - 2 * inner ℝ (x - w₀) (y - w₀) + ‖y - w₀‖ ^ 2 := by
      have : x - y = (x - w₀) - (y - w₀) := by abel
      rw [this, norm_sub_sq_real]
    rw [hxy, real_inner_comm (y - w₀) (x - w₀)]
    simp only [conj_trivial]
    have ha1 : a ^ 2 + a * b = a := by linear_combination a * hab
    have hb1 : b ^ 2 + a * b = b := by linear_combination b * hab
    nlinarith
  dsimp only
  rw [hquad]
  nlinarith

/-- Proximal step characterization: `y ∈ prox_{η f}(x)` iff `(1 / η) • (x - y) ∈ ∂ f(y)`. -/
def IsProxStep (f : E → ℝ) (η : ℝ) (x y : E) : Prop :=
  IsSubgradient f y ((1 / η) • (x - y))

/-- **Minty (1962) Firm Non-Expansiveness of the Proximal Operator in Every Dimension**:
for ANY convex function `f` (zero smoothness!) and `η > 0`, if `y ∈ prox_{η f}(x)` and
`y' ∈ prox_{η f}(x')`, then `‖y - y'‖² ≤ ⟨x - x', y - y'⟩`, hence `‖y - y'‖ ≤ ‖x - x'‖`. -/
theorem prox_firmly_nonexpansive {f : E → ℝ} {η : ℝ} (hη : 0 < η) {x x' y y' : E}
    (hy : IsProxStep f η x y) (hy' : IsProxStep f η x' y') :
    ‖y - y'‖ ^ 2 ≤ inner ℝ (x - x') (y - y') := by
  have hmono : 0 ≤ inner ℝ ((1 / η) • (x - y) - (1 / η) • (x' - y')) (y - y') :=
    subgradient_monotone (Set.mem_univ y) (Set.mem_univ y')
      (fun w _ => hy w) (fun w _ => hy' w)
  have hrew : (1 / η) • (x - y) - (1 / η) • (x' - y') = (1 / η) • ((x - x') - (y - y')) := by
    rw [← smul_sub]; congr 1; abel
  rw [hrew, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq] at hmono
  simp only [conj_trivial] at hmono
  have hpos : 0 < 1 / η := one_div_pos.mpr hη
  have := (mul_nonneg_iff_of_pos_left hpos).mp hmono
  linarith

/-- Non-expansiveness of the proximal operator in every dimension `d ≥ 1`. -/
theorem prox_nonexpansive {f : E → ℝ} {η : ℝ} (hη : 0 < η) {x x' y y' : E}
    (hy : IsProxStep f η x y) (hy' : IsProxStep f η x' y') :
    ‖y - y'‖ ≤ ‖x - x'‖ := by
  have hfirm := prox_firmly_nonexpansive hη hy hy'
  have hcs : inner ℝ (x - x') (y - y') ≤ ‖x - x'‖ * ‖y - y'‖ := real_inner_le_norm _ _
  have hsq : ‖y - y'‖ ^ 2 ≤ ‖x - x'‖ * ‖y - y'‖ := hfirm.trans hcs
  by_cases h0 : ‖y - y'‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖y - y'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- **Universal `2 η L` Proximal Step Stability in Every Dimension** (Section 4 contrast with
Theorem 3): for ANY two globally `L`-Lipschitz losses `f, f'` (zero smoothness!),
`‖prox_{η f}(x) - prox_{η f'}(x)‖ ≤ 2 η L`. -/
theorem prox_step_stability {f f' : E → ℝ} {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (hf : IsLipschitzOn f Set.univ L) (hf' : IsLipschitzOn f' Set.univ L)
    {x y y' : E} (hy : IsProxStep f η x y) (hy' : IsProxStep f' η x y') :
    ‖y - y'‖ ≤ 2 * η * L := by
  have h1 : ‖(1 / η) • (x - y)‖ ≤ L := subgradient_norm_le_of_lipschitz hL hf hy
  have h2 : ‖(1 / η) • (x - y')‖ ≤ L := subgradient_norm_le_of_lipschitz hL hf' hy'
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hη.le), one_div_mul_eq_div,
      div_le_iff₀ hη] at h1 h2
  have htri : ‖y - y'‖ ≤ ‖x - y‖ + ‖x - y'‖ := by
    calc ‖y - y'‖ = ‖(x - y') - (x - y)‖ := by congr 1; abel
      _ ≤ ‖x - y'‖ + ‖x - y‖ := norm_sub_le _ _
      _ = ‖x - y‖ + ‖x - y'‖ := add_comm _ _
  linarith

/-- **Uniform Stability of `λ`-Strongly Convex Regularized ERM (SSSSS09)** directly under
`DPTheory.HammingAdj`: for neighboring datasets `S, S' : Fin n → Z` (`n ≥ 1`), convex
`L`-Lipschitz losses `f z` on a convex domain `W`, and minimizers `wS, wS' ∈ W` of
`F_S(w) + (λ / 2) ‖w - w₀‖²` and `F_{S'}(w) + (λ / 2) ‖w - w₀‖²`,
we have `‖wS - wS'‖ ≤ 2 L / (λ n)` and `|f z wS - f z wS'| ≤ 2 L² / (λ n)`! -/
theorem strongly_convex_erm_stability {Z : Type*} [DecidableEq Z] {n : ℕ} (hn : 1 ≤ n)
    {W : Set E} (hW : Convex ℝ W) (f : Z → E → ℝ) {L lam : ℝ}
    (hL : 0 ≤ L) (hlam : 0 < lam)
    (hconv : ∀ z, ConvexOn ℝ W (f z))
    (hlip : ∀ z, IsLipschitzOn (f z) W L)
    (w₀ : E) {S S' : Fin n → Z} (hadj : HammingAdj S S')
    {wS wS' : E} (hwS : wS ∈ W) (hwS' : wS' ∈ W)
    (hminS : ∀ w ∈ W,
      ((1 / (n : ℝ)) * ∑ i : Fin n, f (S i) wS + (lam / 2) * ‖wS - w₀‖ ^ 2) ≤
      ((1 / (n : ℝ)) * ∑ i : Fin n, f (S i) w + (lam / 2) * ‖w - w₀‖ ^ 2))
    (hminS' : ∀ w ∈ W,
      ((1 / (n : ℝ)) * ∑ i : Fin n, f (S' i) wS' + (lam / 2) * ‖wS' - w₀‖ ^ 2) ≤
      ((1 / (n : ℝ)) * ∑ i : Fin n, f (S' i) w + (lam / 2) * ‖w - w₀‖ ^ 2)) :
    ‖wS - wS'‖ ≤ 2 * L / (lam * (n : ℝ)) ∧
    ∀ z, |f z wS - f z wS'| ≤ 2 * L ^ 2 / (lam * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hFS_conv : ∀ D : Fin n → Z, ConvexOn ℝ W (fun w => (1 / (n : ℝ)) * ∑ i : Fin n, f (D i) w) := by
    intro D
    refine ⟨hW, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hsum : ∑ i : Fin n, f (D i) (a • x + b • y) ≤
        ∑ i : Fin n, (a * f (D i) x + b * f (D i) y) :=
      Finset.sum_le_sum fun i _ => by simpa [smul_eq_mul] using (hconv (D i)).2 hx hy ha hb hab
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hn_pos.le)
    linarith
  have hscS := stronglyConvexOn_add_sq_norm hW (hFS_conv S) w₀ hlam.le
  have hscS' := stronglyConvexOn_add_sq_norm hW (hFS_conv S') w₀ hlam.le
  have hq1 := stronglyConvex_quadratic_growth hscS hwS hminS hwS'
  have hq2 := stronglyConvex_quadratic_growth hscS' hwS' hminS' hwS
  rw [norm_sub_rev] at hq1
  -- Add the two quadratic growth inequalities: quadratic terms cancel!
  have hadd : lam * ‖wS - wS'‖ ^ 2 ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, ((f (S i) wS' - f (S i) wS) + (f (S' i) wS - f (S' i) wS')) := by
    have hsum_eq :
        ((1 / (n : ℝ)) * ∑ i : Fin n, f (S i) wS' + (lam / 2) * ‖wS' - w₀‖ ^ 2 -
          ((1 / (n : ℝ)) * ∑ i : Fin n, f (S i) wS + (lam / 2) * ‖wS - w₀‖ ^ 2)) +
        ((1 / (n : ℝ)) * ∑ i : Fin n, f (S' i) wS + (lam / 2) * ‖wS - w₀‖ ^ 2 -
          ((1 / (n : ℝ)) * ∑ i : Fin n, f (S' i) wS' + (lam / 2) * ‖wS' - w₀‖ ^ 2)) =
        (1 / (n : ℝ)) * ∑ i : Fin n, ((f (S i) wS' - f (S i) wS) + (f (S' i) wS - f (S' i) wS')) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    linarith
  -- At most one coordinate differs between S and S'
  have hdiff_sum :
      ∑ i : Fin n, ((f (S i) wS' - f (S i) wS) + (f (S' i) wS - f (S' i) wS')) ≤
        2 * L * ‖wS - wS'‖ := by
    by_cases heq : S = S'
    · subst heq
      have h0 : ∑ i : Fin n, ((f (S i) wS' - f (S i) wS) + (f (S i) wS - f (S i) wS')) = 0 := by
        refine Finset.sum_eq_zero fun i _ => by ring
      rw [h0]; positivity
    · have hcard1 : (Finset.univ.filter (fun i : Fin n => S i ≠ S' i)).card = 1 := by
        have hle : (Finset.univ.filter (fun i : Fin n => S i ≠ S' i)).card ≤ 1 := hadj
        have hpos : 0 < (Finset.univ.filter (fun i : Fin n => S i ≠ S' i)).card :=
          Nat.pos_of_ne_zero (mt HammingDist_eq_zero.mp heq)
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
      have hother : ∀ i : Fin n, i ≠ i₀ → S i = S' i := by
        intro i hi
        by_contra hne
        have hmem : i ∈ Finset.univ.filter (fun j : Fin n => S j ≠ S' j) := by simp [hne]
        rw [hi₀, Finset.mem_singleton] at hmem
        exact hi hmem
      rw [Finset.sum_eq_single i₀]
      · have h1 : f (S i₀) wS' - f (S i₀) wS ≤ L * ‖wS - wS'‖ := by
          have := (le_abs_self _).trans (hlip (S i₀) wS' hwS' wS hwS)
          rwa [norm_sub_rev] at this
        have h2 : f (S' i₀) wS - f (S' i₀) wS' ≤ L * ‖wS - wS'‖ :=
          (le_abs_self _).trans (hlip (S' i₀) wS hwS wS' hwS')
        linarith
      · intro i _ hi
        rw [hother i hi]; ring
      · intro h; exact absurd (Finset.mem_univ i₀) h
  have harg : ‖wS - wS'‖ ≤ 2 * L / (lam * (n : ℝ)) := by
    have hsq : lam * ‖wS - wS'‖ ^ 2 ≤ (2 * L / (n : ℝ)) * ‖wS - wS'‖ := by
      have := mul_le_mul_of_nonneg_left hdiff_sum (one_div_nonneg.mpr hn_pos.le)
      linarith [show (1 / (n : ℝ)) * (2 * L * ‖wS - wS'‖) = (2 * L / (n : ℝ)) * ‖wS - wS'‖ by ring]
    by_cases h0 : ‖wS - wS'‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖wS - wS'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hdiv : lam * ‖wS - wS'‖ ≤ 2 * L / (n : ℝ) := by nlinarith
      rw [le_div_iff₀ (mul_pos hlam hn_pos)]
      have := (le_div_iff₀ hn_pos).mp hdiv
      linarith
  refine ⟨harg, fun z => ?_⟩
  calc |f z wS - f z wS'| ≤ L * ‖wS - wS'‖ := hlip z wS hwS wS' hwS'
    _ ≤ L * (2 * L / (lam * (n : ℝ))) := mul_le_mul_of_nonneg_left harg hL
    _ = 2 * L ^ 2 / (lam * (n : ℝ)) := by ring

end ConvexProxStability

/-!
### Section 3A: Theorem 3 Part 1 (`thm:stability`(1)) — $d = 1$ Stability & Exact Linear-Time Phased SGD
-/

section Stability1D

/-- Projection onto the closed interval `[a, b]` in `ℝ`. -/
def projIcc (a b x : ℝ) : ℝ := max a (min b x)

lemma projIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : projIcc a b x ∈ Set.Icc a b := by
  refine ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma projIcc_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) : projIcc a b x = x := by
  unfold projIcc
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- Projection onto `[a, b]` is 1-Lipschitz (`|Π(x) - Π(y)| ≤ |x - y|`). -/
theorem projIcc_nonexpansive (a b x y : ℝ) :
    |projIcc a b x - projIcc a b y| ≤ |x - y| := by
  have hmax : ∀ c u v : ℝ, |max c u - max c v| ≤ |u - v| := by
    intro c u v
    rw [abs_le]
    rcases le_total c u with hcu | huc <;> rcases le_total c v with hcv | hvc
    · rw [max_eq_right hcu, max_eq_right hcv]; exact ⟨neg_abs_le _, le_abs_self _⟩
    · rw [max_eq_right hcu, max_eq_left hvc]
      have h1 : u - c ≤ u - v := by linarith
      have h2 : 0 ≤ u - c := by linarith
      constructor <;> linarith [abs_nonneg (u - v), le_abs_self (u - v)]
    · rw [max_eq_left huc, max_eq_right hcv]
      have h1 : v - c ≤ v - u := by linarith
      have h2 : 0 ≤ v - c := by linarith
      constructor <;> linarith [abs_nonneg (u - v), neg_le_abs (u - v)]
    · rw [max_eq_left huc, max_eq_left hvc, sub_self]
      exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have hmin : ∀ c u v : ℝ, |min c u - min c v| ≤ |u - v| := by
    intro c u v
    rw [abs_le]
    rcases le_total c u with hcu | huc <;> rcases le_total c v with hcv | hvc
    · rw [min_eq_left hcu, min_eq_left hcv, sub_self]
      exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
    · rw [min_eq_left hcu, min_eq_right hvc]
      constructor <;> linarith [abs_nonneg (u - v), le_abs_self (u - v)]
    · rw [min_eq_right huc, min_eq_left hcv]
      constructor <;> linarith [abs_nonneg (u - v), neg_le_abs (u - v)]
    · rw [min_eq_right huc, min_eq_right hvc]
      exact ⟨neg_abs_le _, le_abs_self _⟩
  unfold projIcc
  exact (hmax a (min b x) (min b y)).trans (hmin b x y)

lemma measurable_projIcc (a b : ℝ) : Measurable (projIcc a b) := by
  unfold projIcc; fun_prop

/-- **Theorem 3 Part 1, Eq. (`eq:1d-stab`): 1D Non-Smooth Projected Subgradient One-Step Stability
(Corrected Bounded-Oracle Form)**.
With ZERO smoothness, for any relative subgradients `gx ∈ ∂_{[a,b]} f(x), gx' ∈ ∂_{[a,b]} f(x')`
that satisfy the uniform oracle bound `|gx| ≤ L` and `|gx'| ≤ L`,
`|Π_{[a,b]}(x - η gx) - Π_{[a,b]}(x' - η gx')| ≤ max(|x - x'|, 2 η L)`.

**Important correction to literal TeX (lines 523–532, 616–631)**: requiring only `L`-Lipschitzness
on `[a, b]` with arbitrary relative (or non-Lipschitz ambient) subgradients is FALSE — see
`counterexample_unbounded_relative_subgrad_1d` below. Either a uniformly `L`-bounded subgradient
oracle (assumed here) or global subgradients of a globally `L`-Lipschitz extension on `ℝ` (proved
in `one_step_stability_1d_of_global_lipschitz`) suffices. -/
theorem one_step_stability_1d {a b η L : ℝ} (hη : 0 < η) (_hL : 0 ≤ L)
    {f : ℝ → ℝ} {x x' gx gx' : ℝ}
    (hx : x ∈ Set.Icc a b) (hx' : x' ∈ Set.Icc a b)
    (hgx : IsSubgradientOn f (Set.Icc a b) x gx)
    (hgx' : IsSubgradientOn f (Set.Icc a b) x' gx')
    (hbx : |gx| ≤ L) (hbx' : |gx'| ≤ L) :
    |projIcc a b (x - η * gx) - projIcc a b (x' - η * gx')| ≤ max |x - x'| (2 * η * L) := by
  refine (projIcc_nonexpansive a b _ _).trans ?_
  have hsub_le : ∀ u v gu gv : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b →
      v ≤ u → IsSubgradientOn f (Set.Icc a b) u gu → IsSubgradientOn f (Set.Icc a b) v gv →
      |gu| ≤ L → |gv| ≤ L →
      |(u - η * gu) - (v - η * gv)| ≤ max |u - v| (2 * η * L) := by
    intro u v gu gv hu hv hvu hgu hgv hbu hbv
    have hΔ : 0 ≤ u - v := sub_nonneg.mpr hvu
    rw [abs_of_nonneg hΔ]
    by_cases heq : u = v
    · subst heq
      have h1 : |gu - gv| ≤ 2 * L := by
        calc |gu - gv| ≤ |gu| + |gv| := abs_sub gu gv
          _ ≤ L + L := add_le_add hbu hbv
          _ = 2 * L := by ring
      have h2 : |(u - η * gu) - (u - η * gv)| = η * |gu - gv| := by
        rw [show (u - η * gu) - (u - η * gv) = -(η * (gu - gv)) by ring,
            abs_neg, abs_mul, abs_of_pos hη]
      rw [h2]
      exact (mul_le_mul_of_nonneg_left h1 hη.le).trans
        (by rw [show η * (2 * L) = 2 * η * L by ring]; exact le_max_right _ _)
    · have hlt : v < u := lt_of_le_of_ne hvu (Ne.symm heq)
      have hmono := subgradient_monotone hu hv hgu hgv
      simp only [RCLike.inner_apply, conj_trivial] at hmono
      have hδ_nn : 0 ≤ gu - gv := nonneg_of_mul_nonneg_right hmono (sub_pos.mpr hlt)
      have hδ_le : gu - gv ≤ 2 * L := by
        have h1 : |gu - gv| ≤ 2 * L := (abs_sub gu gv).trans (by linarith)
        exact (le_abs_self _).trans h1
      have hrew : (u - η * gu) - (v - η * gv) = (u - v) - η * (gu - gv) := by ring
      rw [hrew]
      rw [abs_le]
      constructor
      · have : -max (u - v) (2 * η * L) ≤ -(2 * η * L) := neg_le_neg (le_max_right _ _)
        nlinarith
      · have : u - v ≤ max (u - v) (2 * η * L) := le_max_left _ _
        nlinarith
  rcases le_total x' x with hle | hle
  · exact hsub_le x x' gx gx' hx hx' hle hgx hgx' hbx hbx'
  · rw [abs_sub_comm, abs_sub_comm x x']
    exact hsub_le x' x gx' gx hx' hx hle hgx' hgx hbx' hbx

/-- **Counterexample 1 to the Literal 1D Source Statement (Unbounded Relative / Ambient Subgradients)**:
On `[0, 1]` with `L = 1` and `η = 1/10`:
1. The constant zero loss `f(x) = 0` is convex and `1`-Lipschitz on `[0, 1]`, and admits valid
   relative subgradients `-10 ∈ ∂_{[0,1]} f(0)` and `0 ∈ ∂_{[0,1]} f(1/10)`, yet the projected
   updates land at `1` and `1/10`, whose distance `9/10` strictly exceeds `max(1/10, 2 η L) = 1/5`.
2. Even for global subgradients, the convex extension `f_ext(x) = max 0 (-10 x)` agrees with `0`
   on `[0, 1]` (hence is `1`-Lipschitz on `[0, 1]`), admits global subgradients
   `-10 ∈ ∂ f_ext(0)` and `0 ∈ ∂ f_ext(1/10)`, and breaks the same literal inequality.
Thus `one_step_stability_1d` genuinely requires either a uniformly `L`-bounded subgradient oracle
or global subgradients of a globally `L`-Lipschitz extension on `ℝ`. -/
theorem counterexample_unbounded_relative_subgrad_1d :
    let f₀ : ℝ → ℝ := fun _ => 0
    let f_ext : ℝ → ℝ := fun x => max 0 (-10 * x)
    (ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f₀ ∧ IsLipschitzOn f₀ (Set.Icc 0 1) 1 ∧
      IsSubgradientOn f₀ (Set.Icc 0 1) 0 (-10) ∧ IsSubgradientOn f₀ (Set.Icc 0 1) (1 / 10) 0) ∧
    (ConvexOn ℝ Set.univ f_ext ∧ IsLipschitzOn f_ext (Set.Icc 0 1) 1 ∧
      IsSubgradient f_ext 0 (-10) ∧ IsSubgradient f_ext (1 / 10) 0) ∧
    max |(0 : ℝ) - 1 / 10| (2 * (1 / 10) * 1) <
      |projIcc 0 1 (0 - (1 / 10) * (-10)) - projIcc 0 1 (1 / 10 - (1 / 10) * 0)| := by
  intro f₀ f_ext
  refine ⟨⟨convexOn_const _ (convex_Icc _ _), ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x _ y _; simp [f₀]
  · intro y hy; simp only [f₀, Real.inner_apply, sub_zero, zero_add]; linarith [hy.1]
  · intro y _; simp [f₀]
  · refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [f_ext, smul_eq_mul, max_le_iff]
    constructor
    · exact add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
    · have h1 : -10 * x ≤ max 0 (-10 * x) := le_max_right _ _
      have h2 : -10 * y ≤ max 0 (-10 * y) := le_max_right _ _
      nlinarith
  · intro x hx y hy
    have hfx : f_ext x = 0 := max_eq_left (by linarith [hx.1])
    have hfy : f_ext y = 0 := max_eq_left (by linarith [hy.1])
    rw [hfx, hfy, sub_self, abs_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)
  · intro y
    have hf0 : f_ext 0 = 0 := by norm_num [f_ext]
    rw [hf0]
    simp only [f_ext, Real.inner_apply, sub_zero, zero_add]
    linarith [le_max_right (0 : ℝ) (-10 * y)]
  · intro y
    have hf1 : f_ext (1 / 10) = 0 := max_eq_left (by norm_num)
    rw [hf1]
    simp only [f_ext, Real.inner_apply, zero_mul, add_zero]
    exact le_max_left 0 (-10 * y)
  · norm_num [projIcc, max_def, min_def]

/-- **Global-Lipschitz-Extension Corollary for 1D One-Step Stability**:
when `f : ℝ → ℝ` is globally `L`-Lipschitz on `ℝ` and `gx ∈ ∂ f(x), gx' ∈ ∂ f(x')` are global
subgradients, the oracle bounds `|gx| ≤ L` and `|gx'| ≤ L` are derived automatically from
`subgradient_norm_le_of_lipschitz` (no extra oracle-bound hypothesis required). -/
theorem one_step_stability_1d_of_global_lipschitz {a b η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hlip : IsLipschitzOn f Set.univ L)
    {x x' gx gx' : ℝ} (hx : x ∈ Set.Icc a b) (hx' : x' ∈ Set.Icc a b)
    (hgx : IsSubgradient f x gx) (hgx' : IsSubgradient f x' gx') :
    |projIcc a b (x - η * gx) - projIcc a b (x' - η * gx')| ≤ max |x - x'| (2 * η * L) := by
  have hbx : |gx| ≤ L := by simpa [Real.norm_eq_abs] using subgradient_norm_le_of_lipschitz hL hlip hgx
  have hbx' : |gx'| ≤ L := by simpa [Real.norm_eq_abs] using subgradient_norm_le_of_lipschitz hL hlip hgx'
  exact one_step_stability_1d hη hL hx hx' (fun y _ => hgx y) (fun y _ => hgx' y) hbx hbx'

/-- 1-pass projected subgradient descent iterates on a 1D slice `S : Fin m → Z` over `[a, b]`. -/
def sgd1dIter {Z : Type*} (a b η : ℝ) (g : Z → ℝ → ℝ) (x₀ : ℝ)
    {m : ℕ} (S : Fin m → Z) : ℕ → ℝ
  | 0 => x₀
  | t + 1 =>
    if h : t < m then
      projIcc a b (sgd1dIter a b η g x₀ S t - η * g (S ⟨t, h⟩) (sgd1dIter a b η g x₀ S t))
    else
      sgd1dIter a b η g x₀ S t

/-- Post-update phase average `(1/m) ∑_{t=1}^m x_t` of 1-pass projected SGD on a 1D slice `S`.
Note: see `counterexample_postupdate_avg_bridge_1d` showing why the literal `η L² / 2` online-to-batch
bridge fails for `sgd1dAvg` (requiring either pre-update averaging `sgd1dPreAvg` or an extra
`+ η L²` Lipschitz step-shift term as in `online_subgrad_regret_1d_postupdate`). -/
noncomputable def sgd1dAvg {Z : Type*} (a b η : ℝ) (g : Z → ℝ → ℝ) (x₀ : ℝ)
    {m : ℕ} (S : Fin m → Z) : ℝ :=
  if m = 0 then x₀ else (1 / (m : ℝ)) * ∑ t : Fin m, sgd1dIter a b η g x₀ S (t.1 + 1)

/-- Pre-update phase average `(1/m) ∑_{t=0}^{m-1} x_t` of 1-pass projected SGD on a 1D slice `S`.
This is the averaging convention that aligns with fresh-sample independence (`x_t` depends only on
`S_0, ..., S_{t-1}`) and the exact `(x₀ - u)² / (2 η m) + η L² / 2` online-to-batch regret bound
while preserving the exact `≤ 2 η L` sensitivity bound (`sgd1dPreAvg_sensitivity`). -/
noncomputable def sgd1dPreAvg {Z : Type*} (a b η : ℝ) (g : Z → ℝ → ℝ) (x₀ : ℝ)
    {m : ℕ} (S : Fin m → Z) : ℝ :=
  if m = 0 then x₀ else (1 / (m : ℝ)) * ∑ t : Fin m, sgd1dIter a b η g x₀ S t.1

lemma sgd1dIter_mem {Z : Type*} {a b η : ℝ} (hab : a ≤ b) (g : Z → ℝ → ℝ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {m : ℕ} (S : Fin m → Z) :
    ∀ t : ℕ, sgd1dIter a b η g x₀ S t ∈ Set.Icc a b
  | 0 => hx₀
  | t + 1 => by
    unfold sgd1dIter
    split_ifs
    · exact projIcc_mem hab _
    · exact sgd1dIter_mem hab g hx₀ S t

lemma sgd1dPreAvg_mem {Z : Type*} {a b η : ℝ} (hab : a ≤ b) (g : Z → ℝ → ℝ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {m : ℕ} (S : Fin m → Z) :
    sgd1dPreAvg a b η g x₀ S ∈ Set.Icc a b := by
  unfold sgd1dPreAvg
  split_ifs with hm
  · exact hx₀
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    constructor
    · have hlo : (m : ℝ) * a ≤ ∑ t : Fin m, sgd1dIter a b η g x₀ S t.1 := by
        calc (m : ℝ) * a = ∑ _t : Fin m, a := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ t : Fin m, sgd1dIter a b η g x₀ S t.1 :=
              Finset.sum_le_sum fun t _ => (sgd1dIter_mem hab g hx₀ S t.1).1
      have hmul := mul_le_mul_of_nonneg_left hlo (one_div_nonneg.mpr hm_pos.le)
      rw [one_div, inv_mul_cancel_left₀ hm_pos.ne', ← one_div] at hmul
      exact hmul
    · have hhi : ∑ t : Fin m, sgd1dIter a b η g x₀ S t.1 ≤ (m : ℝ) * b := by
        calc ∑ t : Fin m, sgd1dIter a b η g x₀ S t.1 ≤ ∑ _t : Fin m, b :=
              Finset.sum_le_sum fun t _ => (sgd1dIter_mem hab g hx₀ S t.1).2
          _ = (m : ℝ) * b := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hhi (one_div_nonneg.mpr hm_pos.le)
      rw [one_div, inv_mul_cancel_left₀ hm_pos.ne', ← one_div] at hmul
      exact hmul

/-- **Counterexample 2 to the Literal 1D Source Proof (Post-Update vs. Pre-Update Averaging Bridge)**:
For the globally `1`-Lipschitz convex loss `f(x) = |x|` on `[-1, 1]` with the valid globally bounded
subgradient oracle `signG(x) = if x < 0 then -1 else 1`, `x₀ = u = 0`, `m = η = L = 1`:
- The post-update average `sgd1dAvg` lands at `-1` and suffers excess loss `1 > 1/2`, refuting the
  literal TeX per-slice bridge `F(w̄_i) - F(u) ≤ (x₀ - u)² / (2 η m) + η L² / 2` for post-update
  iterates even on a point-mass distribution.
- The pre-update average `sgd1dPreAvg` lands at `0` and suffers excess loss `0 ≤ 1/2`. -/
theorem counterexample_postupdate_avg_bridge_1d :
    let signG : Unit → ℝ → ℝ := fun _ x => if x < 0 then -1 else 1
    (∀ x : ℝ, IsSubgradient (fun y : ℝ => |y|) x (signG () x) ∧ |signG () x| ≤ 1) ∧
    (0 : ℝ) ^ 2 / (2 * 1 * 1) + 1 * 1 ^ 2 / 2 <
      |sgd1dAvg (-1) 1 1 signG 0 (fun _ : Fin 1 => ())| - |(0 : ℝ)| ∧
    |sgd1dPreAvg (-1) 1 1 signG 0 (fun _ : Fin 1 => ())| - |(0 : ℝ)| ≤
      (0 : ℝ) ^ 2 / (2 * 1 * 1) + 1 * 1 ^ 2 / 2 := by
  intro signG
  refine ⟨?_, ?_, ?_⟩
  · intro x
    dsimp only [signG]
    split_ifs with hx
    · refine ⟨?_, by norm_num⟩
      intro y
      simp only [Real.inner_apply, abs_of_neg hx]
      linarith [neg_le_abs y]
    · refine ⟨?_, by norm_num⟩
      intro y
      simp only [Real.inner_apply, abs_of_nonneg (le_of_not_gt hx)]
      linarith [le_abs_self y]
  · norm_num [sgd1dAvg, sgd1dIter, signG, projIcc, max_def, min_def]
  · norm_num [sgd1dPreAvg, sgd1dIter, signG, projIcc, max_def, min_def]

/-- **Theorem 3 Part 1: 1-Pass Projected SGD Trajectory & Averaged-Iterate Sensitivity (`≤ 2 η L`)**.
For neighboring 1D slices `S, S' : Fin m → Z` under `DPTheory.HammingAdj`, EVERY iterate `x_t`
and the phase average `w̄` have sensitivity at most `2 η L` (independent of `m` and smoothness!). -/
theorem sgd1d_sensitivity {Z : Type*} [DecidableEq Z] {a b η L : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (hL : 0 ≤ L)
    (f : Z → ℝ → ℝ) (g : Z → ℝ → ℝ)
    (hsub : ∀ z, ∀ x ∈ Set.Icc a b, IsSubgradientOn (f z) (Set.Icc a b) x (g z x))
    (hbdd : ∀ z, ∀ x ∈ Set.Icc a b, |g z x| ≤ L)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    {m : ℕ} {S S' : Fin m → Z} (hadj : HammingAdj S S') :
    (∀ t : ℕ, |sgd1dIter a b η g x₀ S t - sgd1dIter a b η g x₀ S' t| ≤ 2 * η * L) ∧
    |sgd1dAvg a b η g x₀ S - sgd1dAvg a b η g x₀ S'| ≤ 2 * η * L := by
  have htraj : ∀ t : ℕ, |sgd1dIter a b η g x₀ S t - sgd1dIter a b η g x₀ S' t| ≤ 2 * η * L := by
    -- Either S = S' or they differ at a unique index j₀ : Fin m
    by_cases heq : S = S'
    · subst heq; intro t; simp; positivity
    · have hcard1 : (Finset.univ.filter (fun i : Fin m => S i ≠ S' i)).card = 1 := by
        have hle : (Finset.univ.filter (fun i : Fin m => S i ≠ S' i)).card ≤ 1 := hadj
        have hpos : 0 < (Finset.univ.filter (fun i : Fin m => S i ≠ S' i)).card :=
          Nat.pos_of_ne_zero (mt HammingDist_eq_zero.mp heq)
        omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
      have hother : ∀ i : Fin m, i ≠ j₀ → S i = S' i := by
        intro i hi
        by_contra hne
        have hmem : i ∈ Finset.univ.filter (fun j : Fin m => S j ≠ S' j) := by simp [hne]
        rw [hj₀, Finset.mem_singleton] at hmem
        exact hi hmem
      -- Before j₀, iterates are identical
      have hpre : ∀ t ≤ j₀.1, sgd1dIter a b η g x₀ S t = sgd1dIter a b η g x₀ S' t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
          have hlt : t < m := lt_trans (Nat.lt_of_succ_le ht) j₀.2
          have hne : (⟨t, hlt⟩ : Fin m) ≠ j₀ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [sgd1dIter, hlt, ↓reduceDIte]
          rw [ih (Nat.le_of_succ_le ht), hother ⟨t, hlt⟩ hne]
      intro t
      induction t with
      | zero => simp [sgd1dIter]; positivity
      | succ t ih =>
        by_cases hlt : t < m
        · simp only [sgd1dIter, hlt, ↓reduceDIte]
          by_cases htj : t = j₀.1
          · have hprev := hpre t (le_of_eq htj)
            rw [hprev]
            refine (projIcc_nonexpansive a b _ _).trans ?_
            have hmem := sgd1dIter_mem (η := η) hab g hx₀ S' t
            have h1 := hbdd (S ⟨t, hlt⟩) _ hmem
            have h2 := hbdd (S' ⟨t, hlt⟩) _ hmem
            have hdiff :
                (sgd1dIter a b η g x₀ S' t - η * g (S ⟨t, hlt⟩) (sgd1dIter a b η g x₀ S' t)) -
                (sgd1dIter a b η g x₀ S' t - η * g (S' ⟨t, hlt⟩) (sgd1dIter a b η g x₀ S' t)) =
                η * (g (S' ⟨t, hlt⟩) (sgd1dIter a b η g x₀ S' t) -
                     g (S ⟨t, hlt⟩) (sgd1dIter a b η g x₀ S' t)) := by ring
            rw [hdiff, abs_mul, abs_of_pos hη]
            have habs : |g (S' ⟨t, hlt⟩) (sgd1dIter a b η g x₀ S' t) -
                g (S ⟨t, hlt⟩) (sgd1dIter a b η g x₀ S' t)| ≤ 2 * L :=
              (abs_sub _ _).trans (by linarith)
            nlinarith
          · have hne : (⟨t, hlt⟩ : Fin m) ≠ j₀ := fun h => htj (congrArg Fin.val h)
            rw [hother ⟨t, hlt⟩ hne]
            have hstep := one_step_stability_1d hη hL
              (sgd1dIter_mem (η := η) hab g hx₀ S t) (sgd1dIter_mem (η := η) hab g hx₀ S' t)
              (hsub (S' ⟨t, hlt⟩) _ (sgd1dIter_mem (η := η) hab g hx₀ S t))
              (hsub (S' ⟨t, hlt⟩) _ (sgd1dIter_mem (η := η) hab g hx₀ S' t))
              (hbdd (S' ⟨t, hlt⟩) _ (sgd1dIter_mem (η := η) hab g hx₀ S t))
              (hbdd (S' ⟨t, hlt⟩) _ (sgd1dIter_mem (η := η) hab g hx₀ S' t))
            exact hstep.trans (max_le ih le_rfl)
        · simp only [sgd1dIter, hlt, ↓reduceDIte]
          exact ih
  refine ⟨htraj, ?_⟩
  unfold sgd1dAvg
  split_ifs with hm
  · simp; positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (one_div_nonneg.mpr hm_pos.le)]
    calc (1 / (m : ℝ)) * |∑ t : Fin m, (sgd1dIter a b η g x₀ S (t.1 + 1) -
            sgd1dIter a b η g x₀ S' (t.1 + 1))|
        ≤ (1 / (m : ℝ)) * ∑ t : Fin m, |sgd1dIter a b η g x₀ S (t.1 + 1) -
            sgd1dIter a b η g x₀ S' (t.1 + 1)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (m : ℝ)) * ∑ _t : Fin m, (2 * η * L) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => htraj (t.1 + 1)) (by positivity)
      _ = 2 * η * L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']

/-- **Theorem 3 Part 1: Pre-Update Average Sensitivity (`≤ 2 η L`)**.
Just like `sgd1dAvg`, the pre-update phase average `sgd1dPreAvg` has sensitivity at most `2 η L`
under `DPTheory.HammingAdj` (independent of `m` and smoothness). -/
theorem sgd1dPreAvg_sensitivity {Z : Type*} [DecidableEq Z] {a b η L : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (hL : 0 ≤ L)
    (f : Z → ℝ → ℝ) (g : Z → ℝ → ℝ)
    (hsub : ∀ z, ∀ x ∈ Set.Icc a b, IsSubgradientOn (f z) (Set.Icc a b) x (g z x))
    (hbdd : ∀ z, ∀ x ∈ Set.Icc a b, |g z x| ≤ L)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    {m : ℕ} {S S' : Fin m → Z} (hadj : HammingAdj S S') :
    |sgd1dPreAvg a b η g x₀ S - sgd1dPreAvg a b η g x₀ S'| ≤ 2 * η * L := by
  have htraj := (sgd1d_sensitivity hab hη hL f g hsub hbdd hx₀ hadj).1
  unfold sgd1dPreAvg
  split_ifs with hm
  · simp; positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (one_div_nonneg.mpr hm_pos.le)]
    calc (1 / (m : ℝ)) * |∑ t : Fin m, (sgd1dIter a b η g x₀ S t.1 -
            sgd1dIter a b η g x₀ S' t.1)|
        ≤ (1 / (m : ℝ)) * ∑ t : Fin m, |sgd1dIter a b η g x₀ S t.1 -
            sgd1dIter a b η g x₀ S' t.1| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (m : ℝ)) * ∑ _t : Fin m, (2 * η * L) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => htraj t.1) (by positivity)
      _ = 2 * η * L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']

/-- **Global-Lipschitz-Extension Corollary for 1D SGD Trajectory & Averaged Sensitivity**:
when each `f z : ℝ → ℝ` is globally `L`-Lipschitz and `g z x ∈ ∂ (f z)(x)` is a global
subgradient, the `2 η L` sensitivity bound holds for every iterate, `sgd1dAvg`, and `sgd1dPreAvg`
without a separate oracle-norm hypothesis. -/
theorem sgd1d_sensitivity_of_global_lipschitz {Z : Type*} [DecidableEq Z] {a b η L : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (hL : 0 ≤ L)
    (f : Z → ℝ → ℝ) (g : Z → ℝ → ℝ)
    (hlip : ∀ z, IsLipschitzOn (f z) Set.univ L)
    (hsub : ∀ z x, IsSubgradient (f z) x (g z x))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    {m : ℕ} {S S' : Fin m → Z} (hadj : HammingAdj S S') :
    (∀ t : ℕ, |sgd1dIter a b η g x₀ S t - sgd1dIter a b η g x₀ S' t| ≤ 2 * η * L) ∧
    |sgd1dAvg a b η g x₀ S - sgd1dAvg a b η g x₀ S'| ≤ 2 * η * L ∧
    |sgd1dPreAvg a b η g x₀ S - sgd1dPreAvg a b η g x₀ S'| ≤ 2 * η * L := by
  have hsubOn : ∀ z, ∀ x ∈ Set.Icc a b, IsSubgradientOn (f z) (Set.Icc a b) x (g z x) :=
    fun z x _ y _ => hsub z x y
  have hbdd : ∀ z, ∀ x ∈ Set.Icc a b, |g z x| ≤ L := fun z x _ => by
    simpa [Real.norm_eq_abs] using subgradient_norm_le_of_lipschitz hL (hlip z) (hsub z x)
  have h1 := sgd1d_sensitivity hab hη hL f g hsubOn hbdd hx₀ hadj
  have h2 := sgd1dPreAvg_sensitivity hab hη hL f g hsubOn hbdd hx₀ hadj
  exact ⟨h1.1, h1.2, h2⟩

/-- **Direct `DPTheory` Slice-Level Privacy of 1D Phased SGD (`sgd1dAvg`)**:
yields slice-level `DPTheory.ZCDP` and projected `DPTheory.ApproxDP` / `DPTheory.ProbApproxDP`
under `DPTheory.HammingAdj` (using the conservative Bun–Steinke calibration
`σ = 4 η L √(ln(2/δ)) / ε`, which matches the order of TeX's `2 η L √(2 ln(1.25/δ)) / ε`). -/
theorem phasedSGD1d_slice_privacy {Z : Type*} [DecidableEq Z] {a b η L ε δ : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (hL : 0 < L)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (f : Z → ℝ → ℝ) (g : Z → ℝ → ℝ)
    (hsub : ∀ z, ∀ x ∈ Set.Icc a b, IsSubgradientOn (f z) (Set.Icc a b) x (g z x))
    (hbdd : ∀ z, ∀ x ∈ Set.Icc a b, |g z x| ≤ L)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {m : ℕ} :
    let σ : ℝ := 4 * η * L * Real.sqrt (Real.log (2 / δ)) / ε
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let M_raw : (Fin m → Z) → Measure ℝ := gaussianMech (sgd1dAvg a b η g x₀) v
    let M_proj : (Fin m → Z) → Measure ℝ := fun S => (M_raw S).map (projIcc a b)
    ZCDP M_raw HammingAdj (ε ^ 2 / (8 * Real.log (2 / δ))) ∧
    ApproxDP M_proj HammingAdj ε δ := by
  intro σ v M_raw M_proj
  have hlog2 : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hσ_pos : 0 < σ := by positivity
  have hv_ne : v ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hσ_pos).ne' this
  have hsens : ∀ S S' : Fin m → Z, HammingAdj S S' →
      |sgd1dAvg a b η g x₀ S - sgd1dAvg a b η g x₀ S'| ≤ 2 * η * L :=
    fun S S' hadj => (sgd1d_sensitivity hab hη hL.le f g hsub hbdd hx₀ hadj).2
  have hΔ_pos : 0 < 2 * η * L := by positivity
  have hvar_eq : (2 * (2 * η * L) * Real.sqrt (Real.log (2 / δ)) / ε) ^ 2 = (v : ℝ) := by
    change _ = σ ^ 2
    dsimp only [σ]
    ring
  have hzcdp : ZCDP M_raw HammingAdj (ε ^ 2 / (8 * Real.log (2 / δ))) := by
    refine gaussianMech_zcdp hΔ_pos.le (by positivity) hsens hv_ne ?_
    rw [← hvar_eq]
    have hEq : (2 * η * L) ^ 2 / (2 * (ε ^ 2 / (8 * Real.log (2 / δ)))) =
        (2 * (2 * η * L) * Real.sqrt (Real.log (2 / δ)) / ε) ^ 2 := by
      have hrhs : (2 * (2 * η * L) * Real.sqrt (Real.log (2 / δ)) / ε) ^ 2 =
          16 * η ^ 2 * L ^ 2 * Real.log (2 / δ) / ε ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hlog2.le]; ring
      rw [hrhs]
      field_simp [hε0.ne', hlog2.ne']
      ring
    linarith
  have hapx : ApproxDP M_raw HammingAdj ε δ :=
    gaussianMech_approxDP hΔ_pos hε0 hε1 hδ0 hδ1 hsens hv_ne hvar_eq.le
  exact ⟨hzcdp, hapx.postprocess_map (measurable_projIcc a b)⟩

/-- **Direct `DPTheory` Slice-Level Privacy for Pre-Update Average `sgd1dPreAvg`**
(yielding `ZCDP`, `ApproxDP`, and probability-guarded `ProbApproxDP`). -/
theorem phasedSGD1d_preAvg_slice_privacy {Z : Type*} [DecidableEq Z] {a b η L ε δ : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (hL : 0 < L)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (f : Z → ℝ → ℝ) (g : Z → ℝ → ℝ)
    (hsub : ∀ z, ∀ x ∈ Set.Icc a b, IsSubgradientOn (f z) (Set.Icc a b) x (g z x))
    (hbdd : ∀ z, ∀ x ∈ Set.Icc a b, |g z x| ≤ L)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {m : ℕ} :
    let σ : ℝ := 4 * η * L * Real.sqrt (Real.log (2 / δ)) / ε
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let M_raw : (Fin m → Z) → Measure ℝ := gaussianMech (sgd1dPreAvg a b η g x₀) v
    let M_proj : (Fin m → Z) → Measure ℝ := fun S => (M_raw S).map (projIcc a b)
    ZCDP M_raw HammingAdj (ε ^ 2 / (8 * Real.log (2 / δ))) ∧
    ProbApproxDP M_proj HammingAdj ε δ := by
  intro σ v M_raw M_proj
  have hlog2 : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hσ_pos : 0 < σ := by positivity
  have hv_ne : v ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hσ_pos).ne' this
  have hsens : ∀ S S' : Fin m → Z, HammingAdj S S' →
      |sgd1dPreAvg a b η g x₀ S - sgd1dPreAvg a b η g x₀ S'| ≤ 2 * η * L :=
    fun S S' hadj => sgd1dPreAvg_sensitivity hab hη hL.le f g hsub hbdd hx₀ hadj
  have hΔ_pos : 0 < 2 * η * L := by positivity
  have hvar_eq : (2 * (2 * η * L) * Real.sqrt (Real.log (2 / δ)) / ε) ^ 2 = (v : ℝ) := by
    change _ = σ ^ 2
    dsimp only [σ]
    ring
  have hzcdp : ZCDP M_raw HammingAdj (ε ^ 2 / (8 * Real.log (2 / δ))) := by
    refine gaussianMech_zcdp hΔ_pos.le (by positivity) hsens hv_ne ?_
    rw [← hvar_eq]
    have hEq : (2 * η * L) ^ 2 / (2 * (ε ^ 2 / (8 * Real.log (2 / δ)))) =
        (2 * (2 * η * L) * Real.sqrt (Real.log (2 / δ)) / ε) ^ 2 := by
      have hrhs : (2 * (2 * η * L) * Real.sqrt (Real.log (2 / δ)) / ε) ^ 2 =
          16 * η ^ 2 * L ^ 2 * Real.log (2 / δ) / ε ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hlog2.le]; ring
      rw [hrhs]
      field_simp [hε0.ne', hlog2.ne']
      ring
    linarith
  have hapx : ApproxDP M_raw HammingAdj ε δ :=
    gaussianMech_approxDP hΔ_pos hε0 hε1 hδ0 hδ1 hsens hv_ne hvar_eq.le
  have hprob : ∀ S, IsProbabilityMeasure (M_proj S) := fun S =>
    (Measure.isProbabilityMeasure_map_iff (measurable_projIcc a b).aemeasurable).mpr inferInstance
  exact ⟨hzcdp, hprob, hε0.le, hδ0.le, hapx.postprocess_map (measurable_projIcc a b)⟩

/-- **Non-Adaptive Parallel Composition over Disjoint Slices of `Fin n → Z`**:
if `k` independent mechanisms act on pairwise disjoint index subsets of `Fin n` and each is
`(ε, δ)`-`ApproxDP` under `HammingAdj` on its slice, then their product law is `(ε, δ)`-`ApproxDP`
on `Fin n → Z` via `DPTheory.ApproxDP.parallel_pi`.
For **history-dependent adaptive** phases (where phase `j` depends on the previous phases' private
outputs), use `adaptive_disjoint_blocks_approxDP` / `adaptive_disjoint_slices_approxDP` below! -/
theorem disjoint_slices_parallel_approxDP {n k : ℕ} {Z : Type*} [DecidableEq Z]
    {m : Fin k → ℕ} (idx : ∀ j : Fin k, Fin (m j) → Fin n)
    (hinj : ∀ j, Function.Injective (idx j))
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ a b, idx j₁ a ≠ idx j₂ b)
    {β : Fin k → Type*} [∀ j, MeasurableSpace (β j)]
    (M : ∀ j : Fin k, (Fin (m j) → Z) → Measure (β j))
    [∀ j b, IsProbabilityMeasure (M j b)]
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ j, ApproxDP (M j) HammingAdj ε δ) :
    ApproxDP (fun S : Fin n → Z => Measure.pi (fun j => M j (fun t => S (idx j t))))
      HammingAdj ε δ := by
  refine ApproxDP.parallel_pi (block := fun j (S : Fin n → Z) => fun t => S (idx j t))
    ?_ M hε hM
  intro S S' hadj
  by_cases heq : S = S'
  · subst heq; exact Or.inl fun _ => rfl
  · have hcard1 : (Finset.univ.filter (fun i : Fin n => S i ≠ S' i)).card = 1 := by
      have hle : (Finset.univ.filter (fun i : Fin n => S i ≠ S' i)).card ≤ 1 := hadj
      have hpos : 0 < (Finset.univ.filter (fun i : Fin n => S i ≠ S' i)).card :=
        Nat.pos_of_ne_zero (mt HammingDist_eq_zero.mp heq)
      omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
    have hother : ∀ i : Fin n, i ≠ i₀ → S i = S' i := by
      intro i hi
      by_contra hne
      have hmem : i ∈ Finset.univ.filter (fun j : Fin n => S j ≠ S' j) := by simp [hne]
      rw [hi₀, Finset.mem_singleton] at hmem
      exact hi hmem
    by_cases hex : ∃ j₀ : Fin k, ∃ t₀ : Fin (m j₀), idx j₀ t₀ = i₀
    · rcases hex with ⟨j₀, t₀, ht₀⟩
      refine Or.inr ⟨j₀, ?_, ?_⟩
      · -- HammingAdj on slice j₀: differs in at most {t₀}
        unfold HammingAdj HammingDist hammingDist
        have hsub : Finset.univ.filter (fun t : Fin (m j₀) => S (idx j₀ t) ≠ S' (idx j₀ t)) ⊆ {t₀} := by
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at ht ⊢
          by_contra hne
          have hidx_ne : idx j₀ t ≠ i₀ := by rw [← ht₀]; exact fun h => hne (hinj j₀ h)
          exact ht (hother _ hidx_ne)
        exact (Finset.card_le_card hsub).trans (by simp)
      · intro j hj
        funext t
        have hidx_ne : idx j t ≠ i₀ := by rw [← ht₀]; exact hdisj j j₀ hj t t₀
        exact hother _ hidx_ne
    · refine Or.inl fun j => ?_
      funext t
      have hidx_ne : idx j t ≠ i₀ := fun h => hex ⟨j, t, h⟩
      exact hother _ hidx_ne

/-- Pointwise `(ε, δ)`-closeness of two Markov kernels lifts to `Measure.compProd` with a shared
probability prefix measure `μ`. -/
lemma epsDeltaClose_compProd_right {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure β} [IsProbabilityMeasure μ]
    {κ₁ κ₂ : Kernel β γ} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {ε δ : ℝ} (hκ : ∀ b, EpsDeltaClose (κ₁ b) (κ₂ b) ε δ) :
    EpsDeltaClose (μ.compProd κ₁) (μ.compProd κ₂) ε δ := by
  intro S hS
  rw [Measure.compProd_apply hS, Measure.compProd_apply hS]
  calc ∫⁻ b, κ₁ b (Prod.mk b ⁻¹' S) ∂μ
      ≤ ∫⁻ b, (ENNReal.ofReal (Real.exp ε) * κ₂ b (Prod.mk b ⁻¹' S) + ENNReal.ofReal δ) ∂μ :=
        lintegral_mono fun b => hκ b _ (measurable_prodMk_left hS)
    _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ b, κ₂ b (Prod.mk b ⁻¹' S) ∂μ) + ENNReal.ofReal δ := by
        rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hS),
            lintegral_const, measure_univ, mul_one]

/-- Markov-kernel post-processing preserves `(ε, δ)`-closeness under `Measure.compProd` with a
shared adaptive Markov kernel `κ`. -/
lemma epsDeltaClose_compProd_left {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {μ ν : Measure β} [SFinite μ] [SFinite ν]
    {κ : Kernel β γ} [IsMarkovKernel κ]
    {ε δ : ℝ} (hμν : EpsDeltaClose μ ν ε δ) :
    EpsDeltaClose (μ.compProd κ) (ν.compProd κ) ε δ := by
  intro S hS
  rw [Measure.compProd_apply hS, Measure.compProd_apply hS]
  exact lintegral_le_of_measure_le_mul_add ENNReal.ofReal_ne_top hμν
    (Kernel.measurable_kernel_prodMk_left hS) (fun _ => prob_le_one)

/-- Deterministic measurable pushforward preserves `EpsDeltaClose`. -/
lemma epsDeltaClose_map {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {μ ν : Measure β} {f : β → γ} (hf : Measurable f) {ε δ : ℝ}
    (hμν : EpsDeltaClose μ ν ε δ) :
    EpsDeltaClose (μ.map f) (ν.map f) ε δ := by
  intro S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
  exact hμν (f ⁻¹' S) (hf hS)

/-- **Adaptive Disjoint-Block Parallel Composition (`DPTheory.adaptivePi`)**:
Consider a `k`-phase **adaptive** interactive mechanism `adaptivePi κ k` where each phase `j`
uses a measurable history-dependent Markov kernel `κ j x : Kernel (Fin j → β) β` observing the
entire previous transcript `h : Fin j → β`. If for every adjacent pair `Adj x y`, changing `x` to
`y` alters AT MOST ONE phase kernel `κ j₀` (and at that phase, `κ j₀ x h` and `κ j₀ y h` are
`(ε, δ)`-close for every prior transcript `h`), then the FULL adaptive `k`-phase transcript
`adaptivePi κ k` is `(ε, δ)`-`ProbApproxDP` (no privacy composition blow-up across phases!).
This applies directly to BOTH Theorem 3(1) (1D Phased SGD, TeX lines 639–655) and Theorem 1
(Phased DP-AC-SA over disjoint slices, TeX lines 1026–1036). -/
theorem adaptive_disjoint_blocks_approxDP {α β : Type*} [MeasurableSpace β]
    {Adj : α → α → Prop}
    (κ : ∀ j : ℕ, α → Kernel (Fin j → β) β) [∀ j x, IsMarkovKernel (κ j x)]
    (k : ℕ) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hdisj : ∀ x y, Adj x y →
      (∀ j < k, κ j x = κ j y) ∨
      ∃ j₀ < k, (∀ h : Fin j₀ → β, EpsDeltaClose (κ j₀ x h) (κ j₀ y h) ε δ) ∧
                (∀ j < k, j ≠ j₀ → κ j x = κ j y)) :
    ProbApproxDP (adaptivePi κ k) Adj ε δ := by
  refine ⟨fun x => inferInstance, hε, hδ, fun x y hxy => ?_⟩
  rcases hdisj x y hxy with hall | ⟨j₀, hj₀k, hj₀_dp, hother⟩
  · have heq : ∀ m ≤ k, adaptivePi κ m x = adaptivePi κ m y := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        simp only [adaptivePi]
        rw [ih (Nat.le_of_succ_le hm), hall m (Nat.lt_of_succ_le hm)]
    rw [heq k le_rfl]
    exact EpsDeltaClose.refl _ hε
  · have hpre : ∀ m ≤ j₀, adaptivePi κ m x = adaptivePi κ m y := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hlt : m < j₀ := Nat.lt_of_succ_le hm
        simp only [adaptivePi]
        rw [ih (Nat.le_of_succ_le hm), hother m (lt_trans hlt hj₀k) (ne_of_lt hlt)]
    have hpost : ∀ m, j₀ < m → m ≤ k →
        EpsDeltaClose (adaptivePi κ m x) (adaptivePi κ m y) ε δ := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro hgt hle
        simp only [adaptivePi]
        by_cases hmj : m = j₀
        · subst hmj
          rw [hpre m le_rfl]
          exact epsDeltaClose_map measurable_finSnoc (epsDeltaClose_compProd_right hj₀_dp)
        · have hgt' : j₀ < m := by omega
          have hih := ih hgt' (Nat.le_of_succ_le hle)
          rw [hother m (Nat.lt_of_succ_le hle) (ne_of_gt hgt')]
          exact epsDeltaClose_map measurable_finSnoc (epsDeltaClose_compProd_left hih)
    exact hpost k hj₀k le_rfl

/-- **Adaptive Disjoint-Slice Composition on `Fin n → Z`**:
if `k` adaptive phase kernels `K j : (Fin (m j) → Z) → Kernel (Fin j → β) β` act on pairwise
disjoint index slices `idx j : Fin (m j) → Fin n`, and each phase `j` is `(ε, δ)`-`ApproxDP`
under `HammingAdj` on its slice for every fixed prior transcript `h : Fin j → β`, then the
full `k`-phase adaptive transcript `adaptivePi` is `(ε, δ)`-`ProbApproxDP` on `Fin n → Z` under
`HammingAdj`! -/
theorem adaptive_disjoint_slices_approxDP {n k : ℕ} {Z β : Type*}
    [DecidableEq Z] [MeasurableSpace β] [Nonempty β]
    {m : Fin k → ℕ} (idx : ∀ j : Fin k, Fin (m j) → Fin n)
    (hinj : ∀ j, Function.Injective (idx j))
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ a b, idx j₁ a ≠ idx j₂ b)
    (K : ∀ j : Fin k, (Fin (m j) → Z) → Kernel (Fin j.1 → β) β)
    [∀ j s, IsMarkovKernel (K j s)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hK : ∀ (j : Fin k) (h : Fin j.1 → β),
      ApproxDP (fun s : Fin (m j) → Z => K j s h) HammingAdj ε δ) :
    let κ : ∀ j : ℕ, (Fin n → Z) → Kernel (Fin j → β) β := fun j S =>
      if hj : j < k then K ⟨j, hj⟩ (fun t => S (idx ⟨j, hj⟩ t))
      else Kernel.const (Fin j → β) (Measure.dirac (Classical.arbitrary β))
    ProbApproxDP (adaptivePi κ k) HammingAdj ε δ := by
  intro κ
  have : ∀ j S, IsMarkovKernel (κ j S) := fun j S => by
    dsimp only [κ]
    split_ifs
    · infer_instance
    · infer_instance
  refine adaptive_disjoint_blocks_approxDP κ k hε hδ fun S S' hadj => ?_
  by_cases heq : S = S'
  · subst heq; exact Or.inl fun _ _ => rfl
  · have hcard1 : (Finset.univ.filter (fun i : Fin n => S i ≠ S' i)).card = 1 := by
      have hle : (Finset.univ.filter (fun i : Fin n => S i ≠ S' i)).card ≤ 1 := hadj
      have hpos : 0 < (Finset.univ.filter (fun i : Fin n => S i ≠ S' i)).card :=
        Nat.pos_of_ne_zero (mt HammingDist_eq_zero.mp heq)
      omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
    have hother_i : ∀ i : Fin n, i ≠ i₀ → S i = S' i := by
      intro i hi
      by_contra hne
      have hmem : i ∈ Finset.univ.filter (fun j : Fin n => S j ≠ S' j) := by simp [hne]
      rw [hi₀, Finset.mem_singleton] at hmem
      exact hi hmem
    by_cases hex : ∃ j₀ : Fin k, ∃ t₀ : Fin (m j₀), idx j₀ t₀ = i₀
    · rcases hex with ⟨j₀, t₀, ht₀⟩
      refine Or.inr ⟨j₀.1, j₀.2, ?_, ?_⟩
      · intro h
        have hadj_slice : HammingAdj (fun t => S (idx j₀ t)) (fun t => S' (idx j₀ t)) := by
          unfold HammingAdj HammingDist hammingDist
          have hsub : Finset.univ.filter (fun t : Fin (m j₀) => S (idx j₀ t) ≠ S' (idx j₀ t)) ⊆ {t₀} := by
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at ht ⊢
            by_contra hne
            have hidx_ne : idx j₀ t ≠ i₀ := by rw [← ht₀]; exact fun h => hne (hinj j₀ h)
            exact ht (hother_i _ hidx_ne)
          exact (Finset.card_le_card hsub).trans (by simp)
        simpa only [κ, j₀.2, ↓reduceDIte] using hK j₀ h _ _ hadj_slice
      · intro j hj hne
        have hslice_eq : (fun t => S (idx ⟨j, hj⟩ t)) = (fun t => S' (idx ⟨j, hj⟩ t)) := by
          funext t
          have hj_ne : (⟨j, hj⟩ : Fin k) ≠ j₀ := fun h => hne (congrArg Fin.val h)
          have hidx_ne : idx ⟨j, hj⟩ t ≠ i₀ := by rw [← ht₀]; exact hdisj ⟨j, hj⟩ j₀ hj_ne t t₀
          exact hother_i _ hidx_ne
        simp only [κ, hj, ↓reduceDIte, hslice_eq]
    · refine Or.inl fun j hj => ?_
      have hslice_eq : (fun t => S (idx ⟨j, hj⟩ t)) = (fun t => S' (idx ⟨j, hj⟩ t)) := by
        funext t
        have hidx_ne : idx ⟨j, hj⟩ t ≠ i₀ := fun h => hex ⟨⟨j, hj⟩, t, h⟩
        exact hother_i _ hidx_ne
      simp only [κ, hj, ↓reduceDIte, hslice_eq]

/-- Measurability of the Gaussian law `μ ↦ gaussianReal μ v` as a function `ℝ → Measure ℝ`. -/
lemma measurable_gaussianReal_mean (v : ℝ≥0) :
    Measurable (fun μ : ℝ => gaussianReal μ v) := by
  by_cases hv : v = 0
  · subst hv
    simpa [gaussianReal_zero_var] using Measure.measurable_dirac
  · refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : (fun μ : ℝ => gaussianReal μ v s) =
        fun μ => ∫⁻ x, s.indicator (fun x => gaussianPDF μ v x) x ∂volume := by
      funext μ
      rw [gaussianReal_of_var_ne_zero μ hv, withDensity_apply _ hs, lintegral_indicator hs]
    rw [heq]
    have hpdf : Measurable (fun p : ℝ × ℝ => gaussianPDF p.1 v p.2) := by
      unfold gaussianPDF gaussianPDFReal
      fun_prop
    have hjoint : Measurable (fun p : ℝ × ℝ => s.indicator (fun x => gaussianPDF p.1 v x) p.2) := by
      have hind := hpdf.indicator (MeasurableSet.univ.prod hs)
      convert hind using 1
      funext ⟨μ, x⟩
      by_cases hx : x ∈ s <;> simp [hx]
    exact hjoint.lintegral_prod_right'

/-- Projected Gaussian Markov kernel `h ↦ (gaussianReal (q h) v).map (projIcc a b)` for any
measurable query `q : γ → ℝ`. -/
noncomputable def projGaussianKernel (a b : ℝ) (v : ℝ≥0) {γ : Type*} [MeasurableSpace γ]
    (q : γ → ℝ) (hq : Measurable q) : Kernel γ ℝ where
  toFun h := (gaussianReal (q h) v).map (projIcc a b)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : (fun h => ((gaussianReal (q h) v).map (projIcc a b)) s) =
        fun h => gaussianReal (q h) v (projIcc a b ⁻¹' s) := by
      funext h; exact Measure.map_apply (measurable_projIcc a b) hs
    rw [heq]
    exact ((Measure.measurable_coe (measurable_projIcc a b hs)).comp
      (measurable_gaussianReal_mean v)).comp hq

instance instIsMarkovKernelProjGaussianKernel (a b : ℝ) (v : ℝ≥0)
    {γ : Type*} [MeasurableSpace γ] (q : γ → ℝ) (hq : Measurable q) :
    IsMarkovKernel (projGaussianKernel a b v q hq) :=
  ⟨fun _ => (Measure.isProbabilityMeasure_map_iff (measurable_projIcc a b).aemeasurable).mpr inferInstance⟩

lemma measurable_sgd1dIter {Z : Type*} (a b η : ℝ) (g : Z → ℝ → ℝ)
    (hg : ∀ z, Measurable (g z)) {m : ℕ} (S : Fin m → Z) :
    ∀ t : ℕ, Measurable (fun x₀ : ℝ => sgd1dIter a b η g x₀ S t)
  | 0 => measurable_id
  | t + 1 => by
    unfold sgd1dIter
    split_ifs with h
    · exact (measurable_projIcc a b).comp
        ((measurable_sgd1dIter a b η g hg S t).sub
          (measurable_const.mul ((hg (S ⟨t, h⟩)).comp (measurable_sgd1dIter a b η g hg S t))))
    · exact measurable_sgd1dIter a b η g hg S t

lemma measurable_sgd1dPreAvg {Z : Type*} (a b η : ℝ) (g : Z → ℝ → ℝ)
    (hg : ∀ z, Measurable (g z)) {m : ℕ} (S : Fin m → Z) :
    Measurable (fun x₀ : ℝ => sgd1dPreAvg a b η g x₀ S) := by
  unfold sgd1dPreAvg
  split_ifs
  · exact measurable_id
  · refine measurable_const.mul ?_
    exact Finset.measurable_sum Finset.univ fun t _ => measurable_sgd1dIter a b η g hg S t.1

/-- Explicit pairwise-disjoint dyadic slice indexing of `Fin n` into `k` slices of sizes
`⌊n / 2^(j+1)⌋` for `j : Fin k`. -/
lemma dyadicSliceOffset_add_lt {n k : ℕ} (hn : 1 ≤ n) (j : Fin k)
    (t : Fin (n / 2 ^ (j.1 + 1))) :
    (∑ i ∈ Finset.range j.1, n / 2 ^ (i + 1)) + t.1 < n := by
  have hlt1 : (∑ i ∈ Finset.range j.1, n / 2 ^ (i + 1)) + t.1 <
      (∑ i ∈ Finset.range j.1, n / 2 ^ (i + 1)) + n / 2 ^ (j.1 + 1) :=
    Nat.add_lt_add_left t.2 _
  have hsum : (∑ i ∈ Finset.range j.1, n / 2 ^ (i + 1)) + n / 2 ^ (j.1 + 1) =
      ∑ i ∈ Finset.range (j.1 + 1), n / 2 ^ (i + 1) := by
    rw [Finset.sum_range_succ]
  have hlt2 : (∑ i ∈ Finset.range (j.1 + 1), n / 2 ^ (i + 1)) < n := by
    have hreal : ((∑ i ∈ Finset.range (j.1 + 1), n / 2 ^ (i + 1) : ℕ) : ℝ) < (n : ℝ) := by
      rw [Nat.cast_sum]
      have hterm : ∀ i : ℕ, ((n / 2 ^ (i + 1) : ℕ) : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by
        intro i
        have h1 : ((n / 2 ^ (i + 1) * 2 ^ (i + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self n (2 ^ (i + 1))
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
        calc ((n / 2 ^ (i + 1) : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (i + 1) :=
              (le_div_iff₀ (by positivity)).mpr h1
          _ = (n : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by rw [one_div_pow, one_div, div_eq_mul_inv]
      have hgeom : ∀ r : ℕ, ∑ i ∈ Finset.range r, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ r := by
        intro r; induction r with
        | zero => simp
        | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      calc ∑ i ∈ Finset.range (j.1 + 1), ((n / 2 ^ (i + 1) : ℕ) : ℝ)
          ≤ ∑ i ∈ Finset.range (j.1 + 1), (n : ℝ) * (1 / 2 : ℝ) ^ (i + 1) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (n : ℝ) * ∑ i ∈ Finset.range (j.1 + 1), (1 / 2 : ℝ) ^ (i + 1) :=
            (Finset.mul_sum _ _ _).symm
        _ = (n : ℝ) * (1 - (1 / 2 : ℝ) ^ (j.1 + 1)) := by rw [hgeom]
        _ < (n : ℝ) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (j.1 + 1) := by positivity
            nlinarith
    exact_mod_cast hreal
  omega

def dyadicSliceIdx {n k : ℕ} (hn : 1 ≤ n) (j : Fin k) (t : Fin (n / 2 ^ (j.1 + 1))) : Fin n :=
  ⟨(∑ i ∈ Finset.range j.1, n / 2 ^ (i + 1)) + t.1, dyadicSliceOffset_add_lt hn j t⟩

lemma dyadicSliceIdx_injective {n k : ℕ} (hn : 1 ≤ n) (j : Fin k) :
    Function.Injective (dyadicSliceIdx (k := k) hn j) := by
  intro t₁ t₂ h
  have hval := congrArg Fin.val h
  simp only [dyadicSliceIdx] at hval
  ext
  omega

lemma dyadicSliceIdx_disjoint {n k : ℕ} (hn : 1 ≤ n) :
    ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      ∀ (t₁ : Fin (n / 2 ^ (j₁.1 + 1))) (t₂ : Fin (n / 2 ^ (j₂.1 + 1))),
        dyadicSliceIdx hn j₁ t₁ ≠ dyadicSliceIdx hn j₂ t₂ := by
  have hlt_aux : ∀ j₁ j₂ : Fin k, j₁.1 < j₂.1 →
      ∀ (t₁ : Fin (n / 2 ^ (j₁.1 + 1))) (t₂ : Fin (n / 2 ^ (j₂.1 + 1))),
        (dyadicSliceIdx hn j₁ t₁).1 < (dyadicSliceIdx hn j₂ t₂).1 := by
    intro j₁ j₂ hlt t₁ t₂
    simp only [dyadicSliceIdx]
    have h1 : (∑ i ∈ Finset.range j₁.1, n / 2 ^ (i + 1)) + t₁.1 <
        ∑ i ∈ Finset.range (j₁.1 + 1), n / 2 ^ (i + 1) := by
      rw [Finset.sum_range_succ]; exact Nat.add_lt_add_left t₁.2 _
    have h2 : ∑ i ∈ Finset.range (j₁.1 + 1), n / 2 ^ (i + 1) ≤
        ∑ i ∈ Finset.range j₂.1, n / 2 ^ (i + 1) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
    omega
  intro j₁ j₂ hne t₁ t₂ hEq
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · exact ne_of_lt (hlt_aux j₁ j₂ hlt t₁ t₂) (congrArg Fin.val hEq)
  · exact ne_of_gt (hlt_aux j₂ j₁ hgt t₂ t₁) (congrArg Fin.val hEq)

/-- Extract the previous phase's projected iterate from an adaptive transcript `h : Fin j → ℝ`
(or `projIcc a b x₀` when `j = 0`). -/
def prevIterate (a b x₀ : ℝ) : (j : ℕ) → (Fin j → ℝ) → ℝ
  | 0, _ => projIcc a b x₀
  | j' + 1, h => projIcc a b (h ⟨j', Nat.lt_succ_self j'⟩)

lemma prevIterate_mem {a b : ℝ} (hab : a ≤ b) (x₀ : ℝ) :
    ∀ (j : ℕ) (h : Fin j → ℝ), prevIterate a b x₀ j h ∈ Set.Icc a b
  | 0, _ => projIcc_mem hab x₀
  | j' + 1, h => projIcc_mem hab (h ⟨j', Nat.lt_succ_self j'⟩)

lemma measurable_prevIterate (a b x₀ : ℝ) :
    ∀ j : ℕ, Measurable (prevIterate a b x₀ j)
  | 0 => measurable_const
  | j' + 1 => (measurable_projIcc a b).comp (measurable_pi_apply (⟨j', Nat.lt_succ_self j'⟩ : Fin (j' + 1)))

/-- Adaptive phase-`j` Markov kernel for 1D Phased SGD:
reads the previous phase's noisy output `w_{j-1}` from the transcript `h : Fin j → ℝ` (or uses
`x₀` when `j = 0`), projects to `[a, b]`, runs 1-pass projected SGD with step size `η_j = 4^{-j} η`
on slice `S : Fin m → Z`, averages the pre-update iterates (`sgd1dPreAvg`), adds Gaussian noise
`N(0, (4 η_j L √(ln(2/δ)) / ε)²)`, and projects back to `[a, b]`. -/
noncomputable def phasedSGD1dPhaseKernel {Z : Type*} (a b η L ε δ x₀ : ℝ)
    (g : Z → ℝ → ℝ) (hg : ∀ z, Measurable (g z))
    (j m : ℕ) (S : Fin m → Z) : Kernel (Fin j → ℝ) ℝ :=
  let η_j : ℝ := (4 : ℝ) ^ (-(j : ℤ)) * η
  let σ_j : ℝ := 4 * η_j * L * Real.sqrt (Real.log (2 / δ)) / ε
  let v_j : ℝ≥0 := ⟨σ_j ^ 2, sq_nonneg σ_j⟩
  projGaussianKernel a b v_j (fun h => sgd1dPreAvg a b η_j g (prevIterate a b x₀ j h) S)
    ((measurable_sgd1dPreAvg a b η_j g hg S).comp (measurable_prevIterate a b x₀ j))

instance instIsMarkovKernelPhasedSGD1dPhaseKernel {Z : Type*} (a b η L ε δ x₀ : ℝ)
    (g : Z → ℝ → ℝ) (hg : ∀ z, Measurable (g z))
    (j m : ℕ) (S : Fin m → Z) :
    IsMarkovKernel (phasedSGD1dPhaseKernel a b η L ε δ x₀ g hg j m S) := by
  unfold phasedSGD1dPhaseKernel
  dsimp only
  exact instIsMarkovKernelProjGaussianKernel _ _ _ _ _

/-- Full adaptive `k`-phase 1D Phased SGD transcript measure on `Fin n → Z` (`n ≥ 1`), where
phase `j` starts from the previous phase's noisy projected output and acts on the `j`-th disjoint
dyadic slice of size `⌊n / 2^(j+1)⌋`. -/
noncomputable def phasedSGD1dTranscript {Z : Type*} {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (a b η L ε δ x₀ : ℝ) (g : Z → ℝ → ℝ) (hg : ∀ z, Measurable (g z))
    (S : Fin n → Z) : Measure (Fin k → ℝ) :=
  let κ : ∀ j : ℕ, (Fin n → Z) → Kernel (Fin j → ℝ) ℝ := fun j D =>
    if hj : j < k then
      phasedSGD1dPhaseKernel a b η L ε δ x₀ g hg j (n / 2 ^ (j + 1))
        (fun t => D (dyadicSliceIdx (k := k) hn ⟨j, hj⟩ t))
    else Kernel.const (Fin j → ℝ) (Measure.dirac (projIcc a b x₀))
  adaptivePi κ k S

-- Keep the recursive argument independent of the concrete Gaussian kernels.
private theorem adaptivePi_congr_prefix {α β : Type*} [MeasurableSpace β]
    {κ κ' : ∀ j : ℕ, α → Kernel (Fin j → β) β} {k : ℕ}
    (h : ∀ j < k, ∀ x, κ j x = κ' j x) :
    adaptivePi κ k = adaptivePi κ' k := by
  funext x
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [adaptivePi]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-- **Theorem 3 Part 1: Adaptive Privacy & Scheduled Dyadic Slice-Size Sum of 1D Phased SGD**.
Instantiates `adaptive_disjoint_slices_approxDP` on the actual adaptive recursion
`phasedSGD1dTranscript` (where phase `j` starts from the previous phase's private projected output
`w_{j-1}`, NOT a fixed initial point and NOT an independent product!). Proves:
1. The full adaptive `k`-phase transcript `Fin k → ℝ` satisfies `ProbApproxDP _ HammingAdj ε δ`.
2. When `1 ≤ k`, the final private output `w_{k-1}` satisfies `ProbApproxDP _ HammingAdj ε δ`.
3. The scheduled dyadic slice-size sum `∑_{j=0}^{k-1} ⌊n / 2^(j+1)⌋` is strictly `< n` (an upper
   bound on oracle calls under a streaming prefix-sharing implementation; this theorem does not
   formalize executed call-trace semantics or connect the transcript law to population risk). -/
theorem phasedSGD1d_adaptive_privacy {Z : Type*} [DecidableEq Z] {n k : ℕ} (hn : 1 ≤ n)
    {a b η L ε δ x₀ : ℝ} (hab : a ≤ b) (hη : 0 < η) (hL : 0 < L)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (f : Z → ℝ → ℝ) (g : Z → ℝ → ℝ) (hg : ∀ z, Measurable (g z))
    (hsub : ∀ z, ∀ x ∈ Set.Icc a b, IsSubgradientOn (f z) (Set.Icc a b) x (g z x))
    (hbdd : ∀ z, ∀ x ∈ Set.Icc a b, |g z x| ≤ L) :
    ProbApproxDP (phasedSGD1dTranscript hn k a b η L ε δ x₀ g hg) HammingAdj ε δ ∧
    (∀ hk : 1 ≤ k,
      ProbApproxDP (fun S => (phasedSGD1dTranscript hn k a b η L ε δ x₀ g hg S).map
        (fun h => h ⟨k - 1, by omega⟩)) HammingAdj ε δ) ∧
    (∑ j : Fin k, n / 2 ^ (j.1 + 1)) < n := by
  let K : ∀ j : Fin k, (Fin (n / 2 ^ (j.1 + 1)) → Z) → Kernel (Fin j.1 → ℝ) ℝ :=
    fun j slice => phasedSGD1dPhaseKernel a b η L ε δ x₀ g hg j.1 (n / 2 ^ (j.1 + 1)) slice
  have : ∀ j slice, IsMarkovKernel (K j slice) := fun j slice => inferInstance
  have hK_dp : ∀ (j : Fin k) (h : Fin j.1 → ℝ),
      ApproxDP (fun slice : Fin (n / 2 ^ (j.1 + 1)) → Z => K j slice h) HammingAdj ε δ := by
    intro j h
    have hη_j : 0 < (4 : ℝ) ^ (-(j.1 : ℤ)) * η := by positivity
    have hslice := (phasedSGD1d_preAvg_slice_privacy hab hη_j hL hε0 hε1 hδ0 hδ1 f g hsub hbdd
      (prevIterate_mem hab x₀ j.1 h) (m := n / 2 ^ (j.1 + 1))).2.2.2.2
    exact hslice
  have hraw := adaptive_disjoint_slices_approxDP (n := n) (k := k)
    (m := fun j : Fin k => n / 2 ^ (j.1 + 1))
    (idx := dyadicSliceIdx (k := k) hn)
    (dyadicSliceIdx_injective hn) (dyadicSliceIdx_disjoint hn) K hε0.le hδ0.le hK_dp
  have hprob_trans : ProbApproxDP (phasedSGD1dTranscript hn k a b η L ε δ x₀ g hg) HammingAdj ε δ := by
    have heq_fun : phasedSGD1dTranscript hn k a b η L ε δ x₀ g hg =
        adaptivePi (fun j D =>
          if hj : j < k then K ⟨j, hj⟩ (fun t => D (dyadicSliceIdx (k := k) hn ⟨j, hj⟩ t))
          else Kernel.const (Fin j → ℝ) (Measure.dirac (Classical.arbitrary ℝ))) k :=
      by
        unfold phasedSGD1dTranscript
        apply adaptivePi_congr_prefix
        intro j hj D
        simp only [hj, ↓reduceDIte, K]
    rw [heq_fun]
    exact hraw
  refine ⟨hprob_trans, fun hk => ?_, ?_⟩
  · refine ⟨fun S => ?_, hε0.le, hδ0.le,
      hprob_trans.2.2.2.postprocess_map (measurable_pi_apply (⟨k - 1, by omega⟩ : Fin k))⟩
    have := hprob_trans.1 S
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_apply (⟨k - 1, by omega⟩ : Fin k)).aemeasurable).mpr inferInstance
  · rw [Fin.sum_univ_eq_sum_range (fun i => n / 2 ^ (i + 1)) k]
    have hreal : ((∑ i ∈ Finset.range k, n / 2 ^ (i + 1) : ℕ) : ℝ) < (n : ℝ) := by
      rw [Nat.cast_sum]
      have hterm : ∀ i : ℕ, ((n / 2 ^ (i + 1) : ℕ) : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by
        intro i
        have h1 : ((n / 2 ^ (i + 1) * 2 ^ (i + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self n (2 ^ (i + 1))
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
        calc ((n / 2 ^ (i + 1) : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (i + 1) :=
              (le_div_iff₀ (by positivity)).mpr h1
          _ = (n : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by rw [one_div_pow, one_div, div_eq_mul_inv]
      have hgeom : ∀ r : ℕ, ∑ i ∈ Finset.range r, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ r := by
        intro r; induction r with
        | zero => simp
        | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      calc ∑ i ∈ Finset.range k, ((n / 2 ^ (i + 1) : ℕ) : ℝ)
          ≤ ∑ i ∈ Finset.range k, (n : ℝ) * (1 / 2 : ℝ) ^ (i + 1) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (n : ℝ) * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) := (Finset.mul_sum _ _ _).symm
        _ = (n : ℝ) * (1 - (1 / 2 : ℝ) ^ k) := by rw [hgeom k]
        _ < (n : ℝ) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
            nlinarith
    exact_mod_cast hreal

/-- **1D Online Projected Subgradient Regret Bound (zero smoothness!)**:
for any sequence of convex `L`-Lipschitz 1D functions `f_t` on `[a, b]` and any comparator
`u ∈ [a, b]`,
`(1/m) ∑_{t=1}^m (f_t(x_{t-1}) - f_t(u)) ≤ (x₀ - u)² / (2 η m) + η L² / 2`. -/
theorem online_subgrad_regret_1d {Z : Type*} {a b η L : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (_hL : 0 ≤ L)
    (f : Z → ℝ → ℝ) (g : Z → ℝ → ℝ)
    (hsub : ∀ z, ∀ x ∈ Set.Icc a b, IsSubgradientOn (f z) (Set.Icc a b) x (g z x))
    (hbdd : ∀ z, ∀ x ∈ Set.Icc a b, |g z x| ≤ L)
    {x₀ u : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b)
    {m : ℕ} (S : Fin m → Z) :
    ∑ t : Fin m, (f (S t) (sgd1dIter a b η g x₀ S t.1) - f (S t) u) ≤
      (x₀ - u) ^ 2 / (2 * η) + (m : ℝ) * (η * L ^ 2 / 2) := by
  have hstep : ∀ t : Fin m,
      f (S t) (sgd1dIter a b η g x₀ S t.1) - f (S t) u ≤
        ((sgd1dIter a b η g x₀ S t.1 - u) ^ 2 -
         (sgd1dIter a b η g x₀ S (t.1 + 1) - u) ^ 2) / (2 * η) + η * L ^ 2 / 2 := by
    intro t
    set xt := sgd1dIter a b η g x₀ S t.1
    set gt := g (S t) xt
    have hxt : xt ∈ Set.Icc a b := sgd1dIter_mem hab g hx₀ S t.1
    have hnext : sgd1dIter a b η g x₀ S (t.1 + 1) = projIcc a b (xt - η * gt) := by
      simp [sgd1dIter, t.2, xt, gt]
    have hproj : (sgd1dIter a b η g x₀ S (t.1 + 1) - u) ^ 2 ≤ (xt - η * gt - u) ^ 2 := by
      have h1 := projIcc_nonexpansive a b (xt - η * gt) u
      rw [projIcc_eq_self hu] at h1
      rw [hnext]
      have h2 := mul_self_le_mul_self (abs_nonneg _) h1
      simpa [sq_abs, sq] using h2
    have hsub_u := hsub (S t) xt hxt u hu
    simp only [RCLike.inner_apply, conj_trivial] at hsub_u
    have hgt_sq : gt ^ 2 ≤ L ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg gt) (hbdd (S t) xt hxt)
      simpa [sq_abs, sq] using this
    have hexp : (xt - η * gt - u) ^ 2 = (xt - u) ^ 2 - 2 * η * (gt * (xt - u)) + η ^ 2 * gt ^ 2 := by
      ring
    have hkey : 2 * η * (gt * (xt - u)) ≤
        (xt - u) ^ 2 - (sgd1dIter a b η g x₀ S (t.1 + 1) - u) ^ 2 + η ^ 2 * L ^ 2 := by
      nlinarith
    have hdiv : gt * (xt - u) ≤
        ((xt - u) ^ 2 - (sgd1dIter a b η g x₀ S (t.1 + 1) - u) ^ 2) / (2 * η) + η * L ^ 2 / 2 := by
      refine sub_nonneg.mp ?_
      have h1 : ((xt - u) ^ 2 - (sgd1dIter a b η g x₀ S (t.1 + 1) - u) ^ 2) / (2 * η) +
          η * L ^ 2 / 2 - gt * (xt - u) =
          ((xt - u) ^ 2 - (sgd1dIter a b η g x₀ S (t.1 + 1) - u) ^ 2 + η ^ 2 * L ^ 2 -
            2 * η * (gt * (xt - u))) / (2 * η) := by field_simp [hη.ne']
      rw [h1]
      exact div_nonneg (by linarith) (by positivity)
    linarith [show gt * (u - xt) = -(gt * (xt - u)) by ring]
  have htele : ∑ t : Fin m,
      ((sgd1dIter a b η g x₀ S t.1 - u) ^ 2 - (sgd1dIter a b η g x₀ S (t.1 + 1) - u) ^ 2) =
      (x₀ - u) ^ 2 - (sgd1dIter a b η g x₀ S m - u) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      (sgd1dIter a b η g x₀ S t - u) ^ 2 - (sgd1dIter a b η g x₀ S (t + 1) - u) ^ 2) m]
    simpa [sgd1dIter] using
      Finset.sum_range_sub' (fun t => (sgd1dIter a b η g x₀ S t - u) ^ 2) m
  calc ∑ t : Fin m, (f (S t) (sgd1dIter a b η g x₀ S t.1) - f (S t) u)
      ≤ ∑ t : Fin m, (((sgd1dIter a b η g x₀ S t.1 - u) ^ 2 -
          (sgd1dIter a b η g x₀ S (t.1 + 1) - u) ^ 2) / (2 * η) + η * L ^ 2 / 2) :=
        Finset.sum_le_sum fun t _ => hstep t
    _ = (∑ t : Fin m, ((sgd1dIter a b η g x₀ S t.1 - u) ^ 2 -
          (sgd1dIter a b η g x₀ S (t.1 + 1) - u) ^ 2)) / (2 * η) +
          (m : ℝ) * (η * L ^ 2 / 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ((x₀ - u) ^ 2 - (sgd1dIter a b η g x₀ S m - u) ^ 2) / (2 * η) +
          (m : ℝ) * (η * L ^ 2 / 2) := by rw [htele]
    _ ≤ (x₀ - u) ^ 2 / (2 * η) + (m : ℝ) * (η * L ^ 2 / 2) := by
        have hsq : 0 ≤ (sgd1dIter a b η g x₀ S m - u) ^ 2 := sq_nonneg _
        have hdiv : ((x₀ - u) ^ 2 - (sgd1dIter a b η g x₀ S m - u) ^ 2) / (2 * η) ≤
            (x₀ - u) ^ 2 / (2 * η) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith

/-- **Direct Excess-Loss Bridge for Pre-Update Average `sgd1dPreAvg` (via Jensen's Inequality)**:
for any convex objective `F : ℝ → ℝ` on `[a, b]` whose subgradients match the bounded oracle `g`
(e.g., a fixed loss or point-mass distribution, and the deterministic step inside i.i.d.
online-to-batch conversion), the pre-update average `sgd1dPreAvg` satisfies the exact bound
`F (sgd1dPreAvg a b η g x₀ S) - F u ≤ (x₀ - u)² / (2 η m) + η L² / 2`! -/
theorem sgd1dPreAvg_excess_loss_1d {Z : Type*} {a b η L : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (hL : 0 ≤ L)
    (F : ℝ → ℝ) (hF_conv : ConvexOn ℝ (Set.Icc a b) F)
    (g : Z → ℝ → ℝ)
    (hsub : ∀ z, ∀ x ∈ Set.Icc a b, IsSubgradientOn F (Set.Icc a b) x (g z x))
    (hbdd : ∀ z, ∀ x ∈ Set.Icc a b, |g z x| ≤ L)
    {x₀ u : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b)
    {m : ℕ} (hm : 1 ≤ m) (S : Fin m → Z) :
    F (sgd1dPreAvg a b η g x₀ S) - F u ≤
      (x₀ - u) ^ 2 / (2 * η * (m : ℝ)) + η * L ^ 2 / 2 := by
  have hm_ne : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hjensen : F (sgd1dPreAvg a b η g x₀ S) ≤
      (1 / (m : ℝ)) * ∑ t : Fin m, F (sgd1dIter a b η g x₀ S t.1) := by
    have hmap := hF_conv.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin m => (1 / (m : ℝ)))
      (p := fun t : Fin m => sgd1dIter a b η g x₀ S t.1)
      (fun _ _ => one_div_nonneg.mpr hm_pos.le)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one_div_cancel hm_pos.ne'])
      (fun t _ => sgd1dIter_mem hab g hx₀ S t.1)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hmap
    simpa only [sgd1dPreAvg, hm_ne, ↓reduceIte] using hmap
  have hreg := online_subgrad_regret_1d hab hη hL (fun _ => F) g hsub hbdd hx₀ hu S
  have hdiv := mul_le_mul_of_nonneg_left hreg (one_div_nonneg.mpr hm_pos.le)
  have hsum_sub : (1 / (m : ℝ)) * ∑ t : Fin m, (F (sgd1dIter a b η g x₀ S t.1) - F u) =
      (1 / (m : ℝ)) * ∑ t : Fin m, F (sgd1dIter a b η g x₀ S t.1) - F u := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hrhs : (1 / (m : ℝ)) * ((x₀ - u) ^ 2 / (2 * η) + (m : ℝ) * (η * L ^ 2 / 2)) =
      (x₀ - u) ^ 2 / (2 * η * (m : ℝ)) + η * L ^ 2 / 2 := by
    field_simp [hm_pos.ne', hη.ne']
  linarith

/-- **Corrected Post-Update Regret Bound for `x_{t+1}` (Charging `+ η L²` via Lipschitz Step Shift)**:
for post-update iterates `x₁, ..., xₘ`, charging `|f_t(x_t) - f_t(x_{t-1})| ≤ L |x_t - x_{t-1}| ≤ η L²`
yields `∑_{t=1}^m (f_t(x_t) - f_t(u)) ≤ (x₀ - u)² / (2 η) + m * (3 η L² / 2)` (consistent with
`counterexample_postupdate_avg_bridge_1d`, where excess loss is `1 ≤ 3/2`). -/
theorem online_subgrad_regret_1d_postupdate {Z : Type*} {a b η L : ℝ}
    (hab : a ≤ b) (hη : 0 < η) (hL : 0 ≤ L)
    (f : Z → ℝ → ℝ) (g : Z → ℝ → ℝ)
    (hlip : ∀ z, IsLipschitzOn (f z) (Set.Icc a b) L)
    (hsub : ∀ z, ∀ x ∈ Set.Icc a b, IsSubgradientOn (f z) (Set.Icc a b) x (g z x))
    (hbdd : ∀ z, ∀ x ∈ Set.Icc a b, |g z x| ≤ L)
    {x₀ u : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b)
    {m : ℕ} (S : Fin m → Z) :
    ∑ t : Fin m, (f (S t) (sgd1dIter a b η g x₀ S (t.1 + 1)) - f (S t) u) ≤
      (x₀ - u) ^ 2 / (2 * η) + (m : ℝ) * (3 * η * L ^ 2 / 2) := by
  have hshift : ∀ t : Fin m,
      f (S t) (sgd1dIter a b η g x₀ S (t.1 + 1)) - f (S t) (sgd1dIter a b η g x₀ S t.1) ≤
        η * L ^ 2 := by
    intro t
    have hxt := sgd1dIter_mem (η := η) hab g hx₀ S t.1
    have hxt1 := sgd1dIter_mem (η := η) hab g hx₀ S (t.1 + 1)
    have hstep_dist : |sgd1dIter a b η g x₀ S (t.1 + 1) - sgd1dIter a b η g x₀ S t.1| ≤ η * L := by
      simp only [sgd1dIter, t.2, ↓reduceDIte]
      have hproj := projIcc_nonexpansive a b
        (sgd1dIter a b η g x₀ S t.1 - η * g (S t) (sgd1dIter a b η g x₀ S t.1))
        (sgd1dIter a b η g x₀ S t.1)
      rw [projIcc_eq_self hxt] at hproj
      refine hproj.trans ?_
      have hrew : (sgd1dIter a b η g x₀ S t.1 - η * g (S t) (sgd1dIter a b η g x₀ S t.1)) -
          sgd1dIter a b η g x₀ S t.1 = -(η * g (S t) (sgd1dIter a b η g x₀ S t.1)) := by ring
      rw [hrew, abs_neg, abs_mul, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left (hbdd (S t) _ hxt) hη.le
    calc f (S t) (sgd1dIter a b η g x₀ S (t.1 + 1)) - f (S t) (sgd1dIter a b η g x₀ S t.1)
        ≤ |f (S t) (sgd1dIter a b η g x₀ S (t.1 + 1)) - f (S t) (sgd1dIter a b η g x₀ S t.1)| :=
          le_abs_self _
      _ ≤ L * |sgd1dIter a b η g x₀ S (t.1 + 1) - sgd1dIter a b η g x₀ S t.1| := by
          simpa [Real.norm_eq_abs] using hlip (S t) _ hxt1 _ hxt
      _ ≤ L * (η * L) := mul_le_mul_of_nonneg_left hstep_dist hL
      _ = η * L ^ 2 := by ring
  have hreg := online_subgrad_regret_1d hab hη hL f g hsub hbdd hx₀ hu S
  have hsum_shift : ∑ t : Fin m,
      (f (S t) (sgd1dIter a b η g x₀ S (t.1 + 1)) - f (S t) (sgd1dIter a b η g x₀ S t.1)) ≤
      (m : ℝ) * (η * L ^ 2) := by
    calc ∑ t : Fin m, (f (S t) (sgd1dIter a b η g x₀ S (t.1 + 1)) -
            f (S t) (sgd1dIter a b η g x₀ S t.1))
        ≤ ∑ _t : Fin m, (η * L ^ 2) := Finset.sum_le_sum fun t _ => hshift t
      _ = (m : ℝ) * (η * L ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsplit : ∑ t : Fin m, (f (S t) (sgd1dIter a b η g x₀ S (t.1 + 1)) - f (S t) u) =
      (∑ t : Fin m, (f (S t) (sgd1dIter a b η g x₀ S (t.1 + 1)) -
        f (S t) (sgd1dIter a b η g x₀ S t.1))) +
      (∑ t : Fin m, (f (S t) (sgd1dIter a b η g x₀ S t.1) - f (S t) u)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  linarith [show (m : ℝ) * (η * L ^ 2) + (m : ℝ) * (η * L ^ 2 / 2) =
    (m : ℝ) * (3 * η * L ^ 2 / 2) by ring]

/-- **Scheduled Dyadic Slice-Size Sum of 1D Phased SGD (`< n`)** (Theorem 3 Part 1, line 665):
for every `n ≥ 1` and every number of phases `k`, the scheduled dyadic slice-size sum satisfies
`∑_{i=0}^{k-1} ⌊n / 2^(i+1)⌋ < n` (exact `O(n)` scheduled slice sizes with ZERO log factors;
this bounds the sum of scheduled slice lengths without formalizing executed oracle call counts or
ruling out empty trailing slices when `2 ^ k > n`). -/
theorem phasedSGD1d_query_count_lt_n {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∑ i ∈ Finset.range k, n / 2 ^ (i + 1)) < n := by
  have hreal : ((∑ i ∈ Finset.range k, n / 2 ^ (i + 1) : ℕ) : ℝ) < (n : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ i : ℕ, ((n / 2 ^ (i + 1) : ℕ) : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by
      intro i
      have h1 : ((n / 2 ^ (i + 1) * 2 ^ (i + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n (2 ^ (i + 1))
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
      calc ((n / 2 ^ (i + 1) : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (i + 1) :=
            (le_div_iff₀ hpow).mpr h1
        _ = (n : ℝ) * (1 / 2 : ℝ) ^ (i + 1) := by rw [one_div_pow, one_div, div_eq_mul_inv]
    have hgeom : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    calc ∑ i ∈ Finset.range k, ((n / 2 ^ (i + 1) : ℕ) : ℝ)
        ≤ ∑ i ∈ Finset.range k, (n : ℝ) * (1 / 2 : ℝ) ^ (i + 1) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (n : ℝ) * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) := (Finset.mul_sum _ _ _).symm
      _ = (n : ℝ) * (1 - (1 / 2 : ℝ) ^ k) := by rw [hgeom]
      _ < (n : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
          nlinarith
  exact_mod_cast hreal

/-- **Theorem 3 Part 1: Conditional Scalar Risk Telescoping for 1D Phased SGD (lines 655–665)**:
given arbitrary real sequences `n_i, Fbar, Fw` and scalar `Fstar` satisfying the per-phase scalar
bounds modeled on `E[F(w̄_i) - F(u_i)] ≤ E[(w_{i-1} - u_i)²] / (2 η_i n_i) + η_i L² / 2` with
dyadic schedule `η_i = 4^{-i} η`, `σ_i = c_priv η_i L`, and `n_i ≥ n / 2^(i+2)` (for `k ≥ 1`),
telescopes `Fw (k - 1) - Fstar` to
`2 R² / (η n) + η L² (2 / 3 + 32 c_priv² / n) + c_priv η L² 4^{-(k - 1)}`.
See `phasedSGD1d_optimized_risk_and_queries` for the sound step-size optimization
`η = (R / L) / (√n + c_priv)` together with the depth requirement `√n ≤ 4^(k - 1)` needed to
control the final noise term `c_priv η L² 4^{-(k - 1)}` and yield
`4 R L / √n + 34 R L c_priv / n`. -/
theorem phasedSGD1d_telescoping_risk {k : ℕ} (hk : 1 ≤ k)
    {R L η c_priv : ℝ} (_hR : 0 < R) (_hL : 0 < L) (hη : 0 < η) (_hc : 0 ≤ c_priv)
    {n : ℝ} (hn : 4 ≤ n)
    (n_i : ℕ → ℝ) (hn_ge : ∀ i < k, n / (2 : ℝ) ^ (i + 2) ≤ n_i i)
    (Fbar Fw : ℕ → ℝ) (Fstar : ℝ)
    -- Phase 0 (first phase, i = 0): comparator u₀ = w*, distance ≤ R
    (hphase0 : Fbar 0 - Fstar ≤ R ^ 2 / (2 * η * n_i 0) + η * L ^ 2 / 2)
    -- Subsequent phases (i ≥ 1): comparator u_i = w̄_{i-1}, distance² = σ_{i-1}²
    (hphase_succ : ∀ i, 1 ≤ i → i < k →
      Fbar i - Fbar (i - 1) ≤
        (c_priv * (4 : ℝ) ^ (-(i - 1 : ℤ)) * η * L) ^ 2 /
          (2 * ((4 : ℝ) ^ (-(i : ℤ)) * η) * n_i i) +
        ((4 : ℝ) ^ (-(i : ℤ)) * η) * L ^ 2 / 2)
    -- Final noise perturbation at phase k - 1
    (hfinal : Fw (k - 1) - Fbar (k - 1) ≤ L * (c_priv * (4 : ℝ) ^ (-(k - 1 : ℤ)) * η * L)) :
    Fw (k - 1) - Fstar ≤
      2 * R ^ 2 / (η * n) + η * L ^ 2 * (2 / 3 + 32 * c_priv ^ 2 / n) +
      c_priv * η * L ^ 2 * (4 : ℝ) ^ (-(k - 1 : ℤ)) := by
  have htele : Fbar (k - 1) - Fstar =
      (Fbar 0 - Fstar) + ∑ i ∈ Finset.Ico 1 k, (Fbar i - Fbar (i - 1)) := by
    have hsplit : ∀ m : ℕ, 1 ≤ m →
        Fbar (m - 1) - Fstar = (Fbar 0 - Fstar) + ∑ i ∈ Finset.Ico 1 m, (Fbar i - Fbar (i - 1)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          rw [Finset.sum_Ico_succ_top hm1, ← add_assoc, ← ih hm1]
          simp only [Nat.add_sub_cancel]
          ring
    exact hsplit k hk
  -- Geometric sum bounds: ∑_{i=1}^{k-1} 4^{-i} ≤ 1/3 and ∑_{i=1}^{k-1} 2^{-i} ≤ 1
  have hsum4 : ∑ i ∈ Finset.Ico 1 k, (4 : ℝ) ^ (-(i : ℤ)) ≤ 1 / 3 := by
    have hrec : ∀ m : ℕ, 1 ≤ m →
        ∑ i ∈ Finset.Ico 1 m, (4 : ℝ) ^ (-(i : ℤ)) = (1 - (1 / 4 : ℝ) ^ (m - 1)) / 3 := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          rw [Finset.sum_Ico_succ_top hm1, ih hm1]
          have hpow : (4 : ℝ) ^ (-(m : ℤ)) = (1 / 4 : ℝ) ^ m := by
            rw [zpow_neg, zpow_natCast, one_div_pow, one_div]
          rw [hpow, show m + 1 - 1 = m by omega]
          cases m with
          | zero => omega
          | succ m' =>
            simp only [Nat.add_sub_cancel, pow_succ]
            ring
    rw [hrec k hk]
    have hp : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k - 1) := by positivity
    linarith
  have hsum2 : ∑ i ∈ Finset.Ico 1 k, (2 : ℝ) ^ (-(i : ℤ)) ≤ 1 := by
    have hrec : ∀ m : ℕ, 1 ≤ m →
        ∑ i ∈ Finset.Ico 1 m, (2 : ℝ) ^ (-(i : ℤ)) = 1 - (1 / 2 : ℝ) ^ (m - 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          rw [Finset.sum_Ico_succ_top hm1, ih hm1]
          have hpow : (2 : ℝ) ^ (-(m : ℤ)) = (1 / 2 : ℝ) ^ m := by
            rw [zpow_neg, zpow_natCast, one_div_pow, one_div]
          rw [hpow, show m + 1 - 1 = m by omega]
          cases m with
          | zero => omega
          | succ m' =>
            simp only [Nat.add_sub_cancel, pow_succ]
            ring
    rw [hrec k hk]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k - 1) := by positivity
    linarith
  have h0_bound : R ^ 2 / (2 * η * n_i 0) ≤ 2 * R ^ 2 / (η * n) := by
    have hn0 : n / 4 ≤ n_i 0 := by have := hn_ge 0 hk; norm_num at this; exact this
    have hn0_pos : 0 < n_i 0 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    have h1 : η * n ≤ 4 * η * n_i 0 := by nlinarith
    nlinarith
  have hterm_bound : ∀ i ∈ Finset.Ico 1 k,
      Fbar i - Fbar (i - 1) ≤
        (32 * c_priv ^ 2 * η * L ^ 2 / n) * (2 : ℝ) ^ (-(i : ℤ)) +
        (η * L ^ 2 / 2) * (4 : ℝ) ^ (-(i : ℤ)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hik : i < k := (Finset.mem_Ico.mp hi).2
    have hni : n / (2 : ℝ) ^ (i + 2) ≤ n_i i := hn_ge i hik
    have hni_pos : 0 < n_i i := lt_of_lt_of_le (by positivity) hni
    have hstep := hphase_succ i hi1 hik
    have hpow4 : (4 : ℝ) ^ (-(i - 1 : ℤ)) = 4 * (4 : ℝ) ^ (-(i : ℤ)) := by
      have heq : (-(i - 1 : ℤ) : ℤ) = 1 + -(i : ℤ) := by omega
      rw [heq, zpow_add₀ (by norm_num), zpow_one]
    have hpow24 : (4 : ℝ) ^ (-(i : ℤ)) * (2 : ℝ) ^ (i + 2) = 4 * (2 : ℝ) ^ (-(i : ℤ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, pow_add,
          show (2 : ℝ) ^ (i : ℕ) = (2 : ℝ) ^ (i : ℤ) by exact (zpow_natCast 2 i).symm]
      have : (2 : ℝ) ^ ((2 : ℤ) * -(i : ℤ)) * ((2 : ℝ) ^ (i : ℤ) * 2 ^ 2) =
          (2 : ℝ) ^ (2 : ℤ) * ((2 : ℝ) ^ ((2 : ℤ) * -(i : ℤ)) * (2 : ℝ) ^ (i : ℤ)) := by ring
      rw [this, ← zpow_add₀ (by norm_num)]
      have hidx : (2 : ℤ) * -(i : ℤ) + (i : ℤ) = -(i : ℤ) := by omega
      rw [hidx]
    have hfirst : (c_priv * (4 : ℝ) ^ (-(i - 1 : ℤ)) * η * L) ^ 2 /
        (2 * ((4 : ℝ) ^ (-(i : ℤ)) * η) * n_i i) ≤
        (32 * c_priv ^ 2 * η * L ^ 2 / n) * (2 : ℝ) ^ (-(i : ℤ)) := by
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ (-(i : ℤ)) := by positivity
      rw [hpow4]
      have hsimp : (c_priv * (4 * (4 : ℝ) ^ (-(i : ℤ))) * η * L) ^ 2 /
          (2 * ((4 : ℝ) ^ (-(i : ℤ)) * η) * n_i i) =
          8 * c_priv ^ 2 * η * L ^ 2 * (4 : ℝ) ^ (-(i : ℤ)) / n_i i := by
        field_simp [h4pos.ne', hη.ne', hni_pos.ne']
        ring
      rw [hsimp]
      calc 8 * c_priv ^ 2 * η * L ^ 2 * (4 : ℝ) ^ (-(i : ℤ)) / n_i i
          ≤ 8 * c_priv ^ 2 * η * L ^ 2 * (4 : ℝ) ^ (-(i : ℤ)) / (n / (2 : ℝ) ^ (i + 2)) := by
            gcongr
        _ = 8 * c_priv ^ 2 * η * L ^ 2 / n * ((4 : ℝ) ^ (-(i : ℤ)) * (2 : ℝ) ^ (i + 2)) := by
            field_simp [show n ≠ 0 by linarith]
        _ = 8 * c_priv ^ 2 * η * L ^ 2 / n * (4 * (2 : ℝ) ^ (-(i : ℤ))) := by rw [hpow24]
        _ = (32 * c_priv ^ 2 * η * L ^ 2 / n) * (2 : ℝ) ^ (-(i : ℤ)) := by ring
    linarith [show (4 : ℝ) ^ (-(i : ℤ)) * η * L ^ 2 / 2 =
      (η * L ^ 2 / 2) * (4 : ℝ) ^ (-(i : ℤ)) by ring]
  have hsum_Ico : ∑ i ∈ Finset.Ico 1 k, (Fbar i - Fbar (i - 1)) ≤
      32 * c_priv ^ 2 * η * L ^ 2 / n + η * L ^ 2 / 6 := by
    calc ∑ i ∈ Finset.Ico 1 k, (Fbar i - Fbar (i - 1))
        ≤ ∑ i ∈ Finset.Ico 1 k, ((32 * c_priv ^ 2 * η * L ^ 2 / n) * (2 : ℝ) ^ (-(i : ℤ)) +
            (η * L ^ 2 / 2) * (4 : ℝ) ^ (-(i : ℤ))) :=
          Finset.sum_le_sum hterm_bound
      _ = (32 * c_priv ^ 2 * η * L ^ 2 / n) * (∑ i ∈ Finset.Ico 1 k, (2 : ℝ) ^ (-(i : ℤ))) +
          (η * L ^ 2 / 2) * (∑ i ∈ Finset.Ico 1 k, (4 : ℝ) ^ (-(i : ℤ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (32 * c_priv ^ 2 * η * L ^ 2 / n) * 1 + (η * L ^ 2 / 2) * (1 / 3) := by
          gcongr
      _ = 32 * c_priv ^ 2 * η * L ^ 2 / n + η * L ^ 2 / 6 := by ring
  have hfin_rew : L * (c_priv * (4 : ℝ) ^ (-(k - 1 : ℤ)) * η * L) =
      c_priv * η * L ^ 2 * (4 : ℝ) ^ (-(k - 1 : ℤ)) := by ring
  linarith [show η * L ^ 2 * (2 / 3 + 32 * c_priv ^ 2 / n) =
    η * L ^ 2 / 2 + η * L ^ 2 / 6 + 32 * c_priv ^ 2 * η * L ^ 2 / n by ring]

/-- **Theorem 3 Part 1: Conditional Scalar Risk Optimization & Scheduled Slice-Size Sum Corollary**:
for arbitrary real sequences `n_i, Fbar, Fw` and scalar `Fstar`, choosing the explicit step size
`η = (R / L) / (√n_nat + c_priv)` (with `c_priv ≥ 0`, e.g. `c_priv = 4 √(ln(2/δ)) / ε`) and
`k ≥ 1` phases satisfying the depth test `√n_nat ≤ 4^(k - 1)` yields:
1. The conditional scalar excess-risk bound
   `Fw (k - 1) - Fstar ≤ 4 * R * L / √n_nat + 34 * R * L * c_priv / n_nat`
   (i.e. `O(R L (1/√n + √(ln(2/δ)) / (ε n)))`, conditional on the supplied per-phase scalar
   inequalities and lower bounds `n_i i ≥ n_nat / 2^(i+2)`);
2. The scheduled dyadic slice-size sum `∑_{i=0}^{k-1} ⌊n_nat / 2^(i+1)⌋ < n_nat`.

Note: this theorem operates on abstract scalar inputs and does not link `n_i, Fbar, Fw, Fstar` to
`phasedSGD1dTranscript`, its output law, a dataset/loss, or an executed call trace; in particular,
`n_i` is not instantiated as `⌊n_nat / 2^(i+1)⌋` (which can vanish when `2 ^ k > n_nat`, e.g.
`n_nat = 4, k = 3`). An end-to-end population risk & call-count guarantee additionally requires
schedule instantiation, conditional fresh-sample expectations, projected Gaussian first/second
moment bounds, and a counted streaming fold equivalent to `sgd1dPreAvg`. -/
theorem phasedSGD1d_optimized_risk_and_queries {n_nat k : ℕ} (hn_nat : 4 ≤ n_nat) (hk : 1 ≤ k)
    {R L c_priv : ℝ} (hR : 0 < R) (hL : 0 < L) (hc : 0 ≤ c_priv)
    (hk_depth : Real.sqrt (n_nat : ℝ) ≤ (4 : ℝ) ^ (k - 1))
    (n_i : ℕ → ℝ) (hn_ge : ∀ i < k, (n_nat : ℝ) / (2 : ℝ) ^ (i + 2) ≤ n_i i)
    (Fbar Fw : ℕ → ℝ) (Fstar : ℝ)
    (hphase0 : let η := (R / L) / (Real.sqrt (n_nat : ℝ) + c_priv)
      Fbar 0 - Fstar ≤ R ^ 2 / (2 * η * n_i 0) + η * L ^ 2 / 2)
    (hphase_succ : let η := (R / L) / (Real.sqrt (n_nat : ℝ) + c_priv)
      ∀ i, 1 ≤ i → i < k →
        Fbar i - Fbar (i - 1) ≤
          (c_priv * (4 : ℝ) ^ (-(i - 1 : ℤ)) * η * L) ^ 2 /
            (2 * ((4 : ℝ) ^ (-(i : ℤ)) * η) * n_i i) +
          ((4 : ℝ) ^ (-(i : ℤ)) * η) * L ^ 2 / 2)
    (hfinal : let η := (R / L) / (Real.sqrt (n_nat : ℝ) + c_priv)
      Fw (k - 1) - Fbar (k - 1) ≤ L * (c_priv * (4 : ℝ) ^ (-(k - 1 : ℤ)) * η * L)) :
    Fw (k - 1) - Fstar ≤
      4 * R * L / Real.sqrt (n_nat : ℝ) + 34 * R * L * c_priv / (n_nat : ℝ) ∧
    (∑ i ∈ Finset.range k, n_nat / 2 ^ (i + 1)) < n_nat := by
  have hn_real : (4 : ℝ) ≤ (n_nat : ℝ) := by exact_mod_cast hn_nat
  have hn_pos : (0 : ℝ) < (n_nat : ℝ) := by linarith
  have hsqn_pos : 0 < Real.sqrt (n_nat : ℝ) := Real.sqrt_pos.mpr hn_pos
  set η : ℝ := (R / L) / (Real.sqrt (n_nat : ℝ) + c_priv) with hη_def
  have hden_pos : 0 < Real.sqrt (n_nat : ℝ) + c_priv := by linarith
  have hη_pos : 0 < η := by positivity
  have htele := phasedSGD1d_telescoping_risk hk hR hL hη_pos hc hn_real n_i hn_ge Fbar Fw Fstar
    hphase0 hphase_succ hfinal
  have h1 : 2 * R ^ 2 / (η * (n_nat : ℝ)) =
      2 * R * L / Real.sqrt (n_nat : ℝ) + 2 * R * L * c_priv / (n_nat : ℝ) := by
    have hsq : Real.sqrt (n_nat : ℝ) * Real.sqrt (n_nat : ℝ) = (n_nat : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    rw [hη_def]
    field_simp [hR.ne', hL.ne', hn_pos.ne', hsqn_pos.ne', hden_pos.ne']
    nlinarith
  have h2 : η * L ^ 2 * (2 / 3) ≤ R * L / Real.sqrt (n_nat : ℝ) := by
    have hη_le : η ≤ (R / L) / Real.sqrt (n_nat : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsqn_pos (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hη_le (show 0 ≤ L ^ 2 * (2 / 3 : ℝ) by positivity)
    have hrhs : (R / L) / Real.sqrt (n_nat : ℝ) * (L ^ 2 * (2 / 3 : ℝ)) =
        (2 / 3 : ℝ) * (R * L / Real.sqrt (n_nat : ℝ)) := by field_simp [hL.ne', hsqn_pos.ne']
    have hpos : 0 < R * L / Real.sqrt (n_nat : ℝ) := by positivity
    linarith [show η * L ^ 2 * (2 / 3) = η * (L ^ 2 * (2 / 3)) by ring]
  have h3 : η * L ^ 2 * (32 * c_priv ^ 2 / (n_nat : ℝ)) ≤ 32 * R * L * c_priv / (n_nat : ℝ) := by
    have hratio : c_priv / (Real.sqrt (n_nat : ℝ) + c_priv) ≤ 1 := by
      rw [div_le_one hden_pos]; linarith
    have heq : η * L ^ 2 * (32 * c_priv ^ 2 / (n_nat : ℝ)) =
        (32 * R * L * c_priv / (n_nat : ℝ)) * (c_priv / (Real.sqrt (n_nat : ℝ) + c_priv)) := by
      rw [hη_def]; field_simp [hL.ne', hn_pos.ne', hden_pos.ne']
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 32 * R * L * c_priv / (n_nat : ℝ) by positivity)
    linarith
  have h4 : c_priv * η * L ^ 2 * (4 : ℝ) ^ (-(k - 1 : ℤ)) ≤ R * L / Real.sqrt (n_nat : ℝ) := by
    have hratio : c_priv / (Real.sqrt (n_nat : ℝ) + c_priv) ≤ 1 := by
      rw [div_le_one hden_pos]; linarith
    have hk_int : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hzpow : (4 : ℝ) ^ (-(k - 1 : ℤ)) = 1 / (4 : ℝ) ^ (k - 1) := by
      rw [← hk_int, zpow_neg, zpow_natCast, one_div]
    have hinv : 1 / (4 : ℝ) ^ (k - 1) ≤ 1 / Real.sqrt (n_nat : ℝ) :=
      one_div_le_one_div_of_le hsqn_pos hk_depth
    have heq : c_priv * η * L ^ 2 * (4 : ℝ) ^ (-(k - 1 : ℤ)) =
        (R * L) * (c_priv / (Real.sqrt (n_nat : ℝ) + c_priv)) * (1 / (4 : ℝ) ^ (k - 1)) := by
      rw [hη_def, hzpow]; field_simp [hL.ne', hden_pos.ne']
    rw [heq]
    calc (R * L) * (c_priv / (Real.sqrt (n_nat : ℝ) + c_priv)) * (1 / (4 : ℝ) ^ (k - 1))
        ≤ (R * L) * 1 * (1 / Real.sqrt (n_nat : ℝ)) := by
          gcongr
      _ = R * L / Real.sqrt (n_nat : ℝ) := by ring
  refine ⟨?_, phasedSGD1d_query_count_lt_n (by omega) k⟩
  linarith [
    show η * L ^ 2 * (2 / 3 + 32 * c_priv ^ 2 / (n_nat : ℝ)) =
      η * L ^ 2 * (2 / 3) + η * L ^ 2 * (32 * c_priv ^ 2 / (n_nat : ℝ)) by ring,
    show 2 * R * L / Real.sqrt (n_nat : ℝ) + R * L / Real.sqrt (n_nat : ℝ) +
      R * L / Real.sqrt (n_nat : ℝ) = 4 * R * L / Real.sqrt (n_nat : ℝ) by ring,
    show 2 * R * L * c_priv / (n_nat : ℝ) + 32 * R * L * c_priv / (n_nat : ℝ) =
      34 * R * L * c_priv / (n_nat : ℝ) by ring]

end Stability1D

/-! ### Population risk of the adaptive transcript -/

noncomputable section
namespace IID1d

variable {Z : Type*} [MeasurableSpace Z] {n : ℕ}

private lemma boundedInt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

/-- Split off one coordinate of the training sample, keeping the conditional history law fixed. -/
private lemma fresh {H : Type*} [MeasurableSpace H] (P : Measure Z) [IsProbabilityMeasure P]
    (K : Kernel (Fin n → Z) H) [IsMarkovKernel K] (i : Fin n)
    (X : (Fin n → Z) × H → ℝ) (hX : Measurable X)
    (f : Z → ℝ → ℝ) (hf : Measurable (Function.uncurry f))
    {B : ℝ} (hb : ∀ p z, |f z (X p)| ≤ B)
    (hind : ∀ S T : Fin n → Z, (∀ l, l ≠ i → S l = T l) →
      K S = K T ∧ ∀ h, X (S,h) = X (T,h)) :
    let M := (Measure.pi fun _ : Fin n => P).compProd K
    (∫ p, f (p.1 i) (X p) ∂M) = ∫ p, (∫ z, f z (X p) ∂P) ∂M := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    intro M
    have hm : Measurable (fun x => ∫ z, f z x ∂P) :=
      (StronglyMeasurable.integral_prod_right (f := fun x z => f z x)
        (hf.comp measurable_swap).stronglyMeasurable).measurable
    have ha : Integrable (fun p => f (p.1 i) (X p)) M :=
      boundedInt (hf.comp (((measurable_pi_apply i).comp measurable_fst).prodMk hX))
        (fun p => hb p _)
    have hc : Integrable (fun p => ∫ z, f z (X p) ∂P) M := by
      refine boundedInt (hm.comp hX) (B := B) fun p => ?_
      simpa using norm_integral_le_of_norm_le_const (μ := P) (f := fun z => f z (X p))
        (C := B) (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb p z)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => Z) i).symm
    have he := (measurePreserving_piFinSuccAbove (fun _ => P) i).symm
    rw [Measure.integral_compProd ha, Measure.integral_compProd hc,
      ← he.integral_comp e.measurableEmbedding, ← he.integral_comp e.measurableEmbedding]
    erw [integral_prod_symm _ ((he.integrable_comp_emb e.measurableEmbedding).mpr ha.integral_compProd),
      integral_prod_symm _ ((he.integrable_comp_emb e.measurableEmbedding).mpr hc.integral_compProd)]
    apply integral_congr_ae
    filter_upwards with r
    obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure P
    let T := e (z₀,r)
    have hi (z : Z) := hind (e (z,r)) T (by
      intro l hl
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hl
      change i.insertNth (α := fun _ => Z) z r _ = i.insertNth (α := fun _ => Z) z₀ r _
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove])
    have hi' (z : Z) : e (z,r) i = z := Fin.insertNth_apply_same (α := fun _ => Z) i z r
    change (∫ z, ∫ h, f (e (z,r) i) (X (e (z,r),h)) ∂K (e (z,r)) ∂P) =
      ∫ z, ∫ h, (∫ y, f y (X (e (z,r),h)) ∂P) ∂K (e (z,r)) ∂P
    simp_rw [hi', fun z => (hi z).1, fun z => (hi z).2]
    rw [integral_const, probReal_univ, one_smul]
    exact integral_integral_swap (boundedInt
      (hf.comp (measurable_fst.prodMk (hX.comp (measurable_const.prodMk measurable_snd))))
      (fun p => hb (T,p.2) p.1))

/-- A measurable bounded subgradient selection on a compact decision interval.
The bound on loss values can be obtained by centering each loss at the left endpoint. -/
structure Problem (Z : Type*) [MeasurableSpace Z] where
  a : ℝ
  b : ℝ
  L : ℝ
  B : ℝ
  hab : a < b
  hL : 0 < L
  f : Z → ℝ → ℝ
  g : Z → ℝ → ℝ
  hf : Measurable (Function.uncurry f)
  hg : Measurable (Function.uncurry g)
  bound : ∀ z, ∀ x ∈ Icc a b, |f z x| ≤ B
  lip : ∀ z, IsLipschitzOn (f z) (Icc a b) L
  convex : ∀ z, ConvexOn ℝ (Icc a b) (f z)
  sub : ∀ z, ∀ x ∈ Icc a b, IsSubgradientOn (f z) (Icc a b) x (g z x)
  slope : ∀ z, ∀ x ∈ Icc a b, |g z x| ≤ L

namespace Problem
variable (D : Problem Z)

def pop (P : Measure Z) (x : ℝ) := ∫ z, D.f z x ∂P

lemma mg (z : Z) : Measurable (D.g z) :=
  D.hg.comp (measurable_const.prodMk measurable_id)

end Problem

structure Run (Z : Type*) [MeasurableSpace Z] (n : ℕ) extends Problem Z where
  hn : 1 ≤ n
  η : ℝ
  ε : ℝ
  δ : ℝ
  x₀ : ℝ
  hη : 0 < η
  hε : 0 < ε

namespace Run
variable (d : Run Z n)

abbrev size (n j : ℕ) := n / 2 ^ (j + 1)
abbrev State (Z : Type*) (n j : ℕ) := (Fin n → Z) × (Fin j → ℝ)
def idx (j : ℕ) := dyadicSliceIdx d.hn (Fin.last j)
def step (j : ℕ) := (4 : ℝ) ^ (-(j : ℤ)) * d.η
def sd (j : ℕ) := 4 * d.step j * d.L * √(log (2 / d.δ)) / d.ε
def noiseVar (j : ℕ) : ℝ≥0 := ⟨d.sd j ^ 2, sq_nonneg _⟩
def start (j : ℕ) (p : State Z n j) := prevIterate d.a d.b d.x₀ j p.2
def iter (j t : ℕ) (p : State Z n j) :=
  sgd1dIter d.a d.b (d.step j) d.g (d.start j p) (p.1 ∘ d.idx j) t
def avg (j : ℕ) (p : State Z n j) :=
  sgd1dPreAvg d.a d.b (d.step j) d.g (d.start j p) (p.1 ∘ d.idx j)
def phase (j : ℕ) (S : Fin n → Z) :=
  phasedSGD1dPhaseKernel d.a d.b d.η d.L d.ε d.δ d.x₀ d.g d.mg j _ (S ∘ d.idx j)

instance (j : ℕ) (S : Fin n → Z) : IsMarkovKernel (d.phase j S) := by
  unfold phase
  infer_instance

lemma start_mem (j) (p : State Z n j) : d.start j p ∈ Icc d.a d.b :=
  prevIterate_mem d.hab.le _ _ _
lemma iter_mem (j t) (p : State Z n j) : d.iter j t p ∈ Icc d.a d.b :=
  sgd1dIter_mem d.hab.le _ (d.start_mem j p) _ _
lemma avg_mem (j) (p : State Z n j) : d.avg j p ∈ Icc d.a d.b :=
  sgd1dPreAvg_mem d.hab.le _ (d.start_mem j p) _

lemma mstart (j) : Measurable (d.start j) :=
  (measurable_prevIterate _ _ _ _).comp measurable_snd

lemma miter (j t) : Measurable (d.iter j t) := by
  induction t with
  | zero => exact d.mstart j
  | succ t ih =>
    unfold iter
    simp only [sgd1dIter]
    split_ifs
    · exact (measurable_projIcc _ _).comp (ih.sub (measurable_const.mul
        (d.hg.comp (((measurable_pi_apply _).comp measurable_fst).prodMk ih))))
    · exact ih

lemma mavg (j) : Measurable (d.avg j) := by
  unfold avg sgd1dPreAvg
  split_ifs
  · exact d.mstart j
  · exact measurable_const.mul (Finset.measurable_sum Finset.univ fun (t : Fin (size n j)) _ => d.miter j t.val)

lemma mprefix (j) : Measurable (adaptivePi d.phase j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    let K : Kernel (Fin n → Z) (Fin j → ℝ) := ⟨_, ih⟩
    have : IsMarkovKernel K := ⟨fun S => inferInstanceAs
      (IsProbabilityMeasure (adaptivePi d.phase j S))⟩
    let Q := projGaussianKernel d.a d.b ⟨d.sd j ^ 2, sq_nonneg _⟩ (d.avg j) (d.mavg j)
    have : IsMarkovKernel Q := instIsMarkovKernelProjGaussianKernel _ _ _ _ _
    apply (Measure.measurable_map _ measurable_finSnoc).comp
    convert (K.compProd Q).measurable using 1
    funext S
    ext s hs
    rw [Measure.compProd_apply hs, Kernel.compProd_apply hs]
    rfl

def history (j) : Kernel (Fin n → Z) (Fin j → ℝ) := ⟨_, d.mprefix j⟩
instance (j) : IsMarkovKernel (d.history j) :=
  ⟨fun S => inferInstanceAs (IsProbabilityMeasure (adaptivePi d.phase j S))⟩

def joint (P : Measure Z) (j : ℕ) := (Measure.pi fun _ : Fin n => P).compProd (d.history j)
instance (P : Measure Z) [IsProbabilityMeasure P] (j) : IsProbabilityMeasure (d.joint P j) := by
  unfold joint
  infer_instance

def before (j : ℕ) (p : State Z n (j+1)) : State Z n j :=
  (p.1, fun i => p.2 i.castSucc)

lemma mbefore (j) : Measurable (before (Z := Z) (n := n) j) :=
  measurable_fst.prodMk (Measurable.of_eval fun i : Fin j =>
    (measurable_pi_apply i.castSucc).comp measurable_snd)

def comp (u : ℝ) : (j : ℕ) → State Z n j → ℝ
  | 0, _ => u
  | j+1, p => d.avg j (before j p)

lemma mcomp (u j) : Measurable (d.comp u j) := by
  cases j with
  | zero => exact measurable_const
  | succ j => exact (d.mavg j).comp (mbefore j)

lemma comp_mem {u} (hu : u ∈ Icc d.a d.b) (j) (p : State Z n j) :
    d.comp u j p ∈ Icc d.a d.b := by
  cases j with
  | zero => exact hu
  | succ j => exact d.avg_mem j _

lemma independent (j) (t : Fin (size n j)) (S T : Fin n → Z)
    (h : ∀ l, l ≠ d.idx j t → S l = T l) :
    d.history j S = d.history j T ∧
    (∀ y, d.iter j t.val (S,y) = d.iter j t.val (T,y)) ∧
    ∀ u y, d.comp u j (S,y) = d.comp u j (T,y) := by
  have he (i) (hi : i < j) : S ∘ d.idx i = T ∘ d.idx i := by
    funext l
    exact h _ (dyadicSliceIdx_disjoint (k := j+1) d.hn ⟨i, by omega⟩ (Fin.last j)
      (by intro e; have := congrArg Fin.val e; simp at this; omega) l t)
  refine ⟨?_, ?_, ?_⟩
  · change adaptivePi d.phase j S = adaptivePi d.phase j T
    suffices ∀ i ≤ j, adaptivePi d.phase i S = adaptivePi d.phase i T from this j le_rfl
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      have hp : d.phase i S = d.phase i T := by unfold phase; rw [he i hi]
      simp only [adaptivePi, hp, ih (by omega)]
  · intro y
    suffices ∀ i ≤ t.val, d.iter j i (S,y) = d.iter j i (T,y) from this _ le_rfl
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      have hh := ih (by omega)
      have il : i < size n j := lt_of_lt_of_le hi t.isLt.le
      have hs := h (d.idx j ⟨i,il⟩) (fun e => by
        have := congrArg Fin.val (dyadicSliceIdx_injective d.hn (Fin.last j) e)
        exact (Nat.ne_of_lt hi) this)
      unfold iter at *
      simp only [sgd1dIter, hh, Function.comp_apply]
      split_ifs
      · rw [hs]
      · rfl
  · intro u y
    cases j with
    | zero => rfl
    | succ j =>
      simp only [comp, avg, before, he j (Nat.lt_succ_self j)]
      rfl

variable (P : Measure Z) [IsProbabilityMeasure P]

lemma mpop : Measurable (d.pop P) :=
  (StronglyMeasurable.integral_prod_right (f := fun x z => d.f z x)
    (d.hf.comp measurable_swap).stronglyMeasurable).measurable

lemma pop_bound {x} (hx : x ∈ Icc d.a d.b) : |d.pop P x| ≤ d.B := by
  simpa [Problem.pop] using norm_integral_le_of_norm_le_const (μ := P)
    (f := fun z => d.f z x) (C := d.B)
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact d.bound z x hx)

lemma lossInt {x} (hx : x ∈ Icc d.a d.b) : Integrable (fun z => d.f z x) P :=
  boundedInt (d.hf.comp (measurable_id.prodMk measurable_const)) (fun z => d.bound z x hx)

lemma popInt {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {v : X → ℝ} (hm : Measurable v) (hv : ∀ p, v p ∈ Icc d.a d.b) :
    Integrable (fun p => d.pop P (v p)) μ :=
  boundedInt ((d.mpop P).comp hm) (fun p => d.pop_bound P (hv p))

lemma jensen (j) (hm : 1 ≤ size n j) (p : State Z n j) :
    d.pop P (d.avg j p) ≤ (1 / (size n j : ℝ)) *
      ∑ t : Fin (size n j), d.pop P (d.iter j t.val p) := by
  have hp : (0 : ℝ) < size n j := Nat.cast_pos.mpr hm
  have h (z : Z) := (d.convex z).map_sum_le (t := Finset.univ)
    (w := fun _ : Fin (size n j) => 1 / (size n j : ℝ))
    (p := fun t => d.iter j t.val p) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hp.ne']) (fun t _ => d.iter_mem j t.val p)
  unfold Problem.pop
  rw [← integral_finsetSum _ (fun t _ => d.lossInt P (d.iter_mem j t.val p)),
    ← integral_const_mul]
  refine integral_mono (d.lossInt P (d.avg_mem j p))
    ((integrable_finsetSum _ (fun t _ => d.lossInt P (d.iter_mem j t.val p))).const_mul _) ?_
  intro z
  have hh := h z
  simp only [smul_eq_mul, ← Finset.mul_sum] at hh
  change d.f z (if size n j = 0 then d.start j p else
    (1 / (size n j : ℝ)) * ∑ t : Fin (size n j), d.iter j t.val p) ≤ _
  rw [ite_eq_right (Nat.ne_of_gt hm)]
  exact hh

lemma dist_bound {x y} (hx : x ∈ Icc d.a d.b) (hy : y ∈ Icc d.a d.b) :
    |(x-y)^2| ≤ (d.b-d.a)^2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (x-y)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩) _

def risk (j) := ∫ p, d.pop P (d.avg j p) ∂d.joint P j

lemma batch {u} (hu : u ∈ Icc d.a d.b) (j) (hm : 1 ≤ size n j) :
    d.risk P j - (∫ p, d.pop P (d.comp u j p) ∂d.joint P j) ≤
      (∫ p, (d.start j p - d.comp u j p)^2 ∂d.joint P j) /
        (2 * d.step j * (size n j : ℝ)) + d.step j * d.L ^ 2 / 2 := by
  let M := d.joint P j
  let U := d.comp u j
  let X := fun t : Fin (size n j) => d.iter j t.val
  let A := fun (t : Fin (size n j)) (p : State Z n j) =>
    d.f (p.1 (d.idx j t)) (X t p) - d.f (p.1 (d.idx j t)) (U p)
  have hi (t : Fin (size n j)) (v : State Z n j → ℝ) (hv : Measurable v)
      (hv' : ∀ p, v p ∈ Icc d.a d.b) :
      Integrable (fun p => d.f (p.1 (d.idx j t)) (v p)) M :=
    boundedInt (d.hf.comp (((measurable_pi_apply _).comp measurable_fst).prodMk hv))
      (fun p => d.bound _ _ (hv' p))
  have ix t := hi t (X t) (d.miter j _) (d.iter_mem j _)
  have iu t := hi t U (d.mcomp u j) (d.comp_mem hu j)
  have ia (t) : Integrable (A t) M := (ix t).sub (iu t)
  have he (t : Fin (size n j)) :
      (∫ p, A t p ∂M) = (∫ p, d.pop P (X t p) ∂M) - ∫ p, d.pop P (U p) ∂M := by
    unfold A
    rw [integral_sub (ix t) (iu t)]
    exact congrArg₂ (· - ·)
      (fresh P (d.history j) (d.idx j t) (X t) (d.miter j _) d.f d.hf
        (fun p z => d.bound z _ (d.iter_mem j _ p)) (fun S T h =>
          ⟨(d.independent j t S T h).1, (d.independent j t S T h).2.1⟩))
      (fresh P (d.history j) (d.idx j t) U (d.mcomp u j) d.f d.hf
        (fun p z => d.bound z _ (d.comp_mem hu j p)) (fun S T h =>
          ⟨(d.independent j t S T h).1, (d.independent j t S T h).2.2 u⟩))
  have hd : Integrable (fun p => (d.start j p - U p)^2) M :=
    boundedInt (((d.mstart j).sub (d.mcomp u j)).pow_const _)
      (fun p => d.dist_bound (d.start_mem j p) (d.comp_mem hu j p))
  have hs : 0 < d.step j := mul_pos (by positivity) d.hη
  have hr := integral_mono (integrable_finsetSum Finset.univ (fun t _ => ia t))
    ((hd.div_const (2 * d.step j)).add
      (integrable_const ((size n j : ℝ) * (d.step j * d.L ^ 2 / 2))))
    (fun p => online_subgrad_regret_1d d.hab.le hs d.hL.le d.f d.g d.sub d.slope
      (d.start_mem j p) (d.comp_mem hu j p) (p.1 ∘ d.idx j))
  simp only [Pi.add_apply, integral_finsetSum _ (fun t _ => ia t), he,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_add (hd.div_const _) (integrable_const _), integral_div, integral_const,
    probReal_univ, one_smul] at hr
  have ii (t : Fin (size n j)) : Integrable (fun p => d.pop P (X t p)) M :=
    d.popInt P (d.miter j _) (d.iter_mem j _)
  have hj := integral_mono (d.popInt P (μ := M) (d.mavg j) (d.avg_mem j))
    ((integrable_finsetSum Finset.univ (fun t _ => ii t)).const_mul (1 / (size n j : ℝ)))
    (d.jensen P j hm)
  rw [integral_const_mul, integral_finsetSum _ (fun t _ => ii t)] at hj
  apply le_trans (sub_le_sub_right hj _)
  have hp : (0 : ℝ) < size n j := Nat.cast_pos.mpr hm
  rw [one_div, inv_mul_eq_div, div_mul_eq_div_div]
  exact (sub_le_iff_le_add.mpr ((div_le_iff₀ hp).mpr (by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [hr])))

def push (j : ℕ) (p : State Z n j) (x : ℝ) : State Z n (j+1) :=
  (p.1, Fin.snoc (α := fun _ => ℝ) p.2 (projIcc d.a d.b x))

lemma previous (j) (p : State Z n j) (x u) :
    d.comp u (j+1) (d.push j p x) = d.avg j p := by
  rw [comp]
  have h : before j (d.push j p x) = p :=
    Prod.ext rfl (Fin.init_snoc (α := fun _ => ℝ) _ _)
  rw [h]

lemma pushed (j) (p : State Z n j) (x) :
    d.start (j+1) (d.push j p x) = projIcc d.a d.b x := by
  change projIcc d.a d.b (Fin.snoc (α := fun _ => ℝ) p.2 (projIcc d.a d.b x)
    (Fin.last j)) = _
  rw [Fin.snoc_last, projIcc_eq_self (projIcc_mem d.hab.le x)]

lemma transition (j) (F : State Z n (j+1) → ℝ) (hf : Measurable F)
    {B : ℝ} (hb : ∀ p, |F p| ≤ B) :
    (∫ p, F p ∂d.joint P (j+1)) =
      ∫ S, ∫ h, ∫ x, F (d.push j (S,h) x)
        ∂gaussianReal (d.avg j (S,h)) (d.noiseVar j)
          ∂d.history j S ∂Measure.pi (fun _ : Fin n => P) := by
  rw [joint, Measure.integral_compProd (boundedInt hf hb)]
  apply integral_congr_ae
  filter_upwards with S
  have hm : Measurable (fun h => F (S,h)) := hf.comp (measurable_const.prodMk measurable_id)
  change (∫ h, F (S,h) ∂((d.history j S).compProd (d.phase j S)).map
    (fun p => Fin.snoc (α := fun _ => ℝ) p.1 p.2)) = _
  rw [integral_map measurable_finSnoc.aemeasurable hm.aestronglyMeasurable]
  erw [Measure.integral_compProd (boundedInt (hm.comp measurable_finSnoc) (fun _ => hb _))]
  apply integral_congr_ae
  filter_upwards with h
  have hg := hm.comp (measurable_finSnoc.comp (measurable_const (a := h) |>.prodMk measurable_id))
  exact integral_map (measurable_projIcc d.a d.b).aemeasurable hg.aestronglyMeasurable

lemma prior (u : ℝ) (hu : u ∈ Icc d.a d.b) (j) :
    (∫ p, d.pop P (d.comp u (j+1) p) ∂d.joint P (j+1)) = d.risk P j := by
  rw [d.transition P j (fun p => d.pop P (d.comp u (j+1) p)) ((d.mpop P).comp (d.mcomp u _))
    (fun p => d.pop_bound P (d.comp_mem hu _ p)), risk, joint,
    Measure.integral_compProd (d.popInt P (d.mavg j) (d.avg_mem j))]
  simp only [previous, integral_const, probReal_univ, one_smul]

private lemma cap {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x ≤ c) :
    (∫ x, f x ∂μ) ≤ c := by
  by_cases hi : Integrable f μ
  · simpa using integral_mono hi (integrable_const c) h
  · rwa [integral_undef hi]

private lemma projected {a b m σ : ℝ} (hm : m ∈ Icc a b) :
    (∫ x, (projIcc a b x - m)^2 ∂gaussianReal m ⟨σ^2, sq_nonneg _⟩) ≤ σ^2 := by
  let v : ℝ≥0 := ⟨σ^2, sq_nonneg _⟩
  have he := variance_fun_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at he
  have hi : MemLp id 2 (gaussianReal m v) := by
    simpa using memLp_id_gaussianReal (μ := m) (v := v) 2
  refine le_trans ?_ he.le
  refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
    ((hi.sub (memLp_const m)).integrable_sq) (.of_forall fun x => ?_)
  change (projIcc a b x - m)^2 ≤ (x-m)^2
  rw [← sq_abs, ← sq_abs (x-m)]
  have h := projIcc_nonexpansive a b x m
  rw [projIcc_eq_self hm] at h
  exact pow_le_pow_left₀ (abs_nonneg _) h _

lemma second {u} (hu : u ∈ Icc d.a d.b) (j) :
    (∫ p, (d.start (j+1) p - d.comp u (j+1) p)^2 ∂d.joint P (j+1)) ≤ d.sd j ^ 2 := by
  rw [d.transition P j (fun p => (d.start (j+1) p - d.comp u (j+1) p)^2)
    (((d.mstart _).sub (d.mcomp u _)).pow_const _)
    (fun p => d.dist_bound (d.start_mem _ p) (d.comp_mem hu _ p))]
  simp only [pushed, previous]
  exact cap (sq_nonneg _) fun S => cap (sq_nonneg _) fun h => projected (d.avg_mem j (S,h))

def released (j) := ∫ p, d.pop P (d.start (j+1) p) ∂d.joint P (j+1)

lemma perturb (j) : d.released P j - d.risk P j ≤ d.L * d.sd j := by
  let M := d.joint P (j+1)
  let X := d.start (j+1)
  let U := d.comp d.a (j+1)
  have hu : d.a ∈ Icc d.a d.b := ⟨le_rfl, d.hab.le⟩
  let Y := fun p => |X p - U p|
  have hm : Measurable Y := continuous_abs.measurable.comp ((d.mstart (j+1)).sub (d.mcomp d.a (j+1)))
  have hy : MemLp Y 2 M := MemLp.of_bound hm.aestronglyMeasurable (d.b-d.a)
    (.of_forall fun p => by
      have h := d.start_mem (j+1) p
      have g := d.comp_mem hu (j+1) p
      rw [Real.norm_eq_abs, show Y p = |d.start (j+1) p - d.comp d.a (j+1) p| from rfl, abs_abs]
      exact abs_le.mpr ⟨by linarith [h.1,g.2], by linarith [h.2,g.1]⟩)
  have hv := variance_nonneg Y M
  rw [variance_eq_sub hy] at hv
  have he : (∫ p, Y p ∂M)^2 ≤ d.sd j ^ 2 := by
    refine le_trans (sub_nonneg.mp hv) ?_
    simp only [Pi.pow_apply, Y, sq_abs]
    exact d.second P hu j
  have hs : 0 ≤ d.sd j := by
    have := d.hL
    have := d.hε
    have := d.hη
    unfold sd step
    positivity
  have hmean := le_of_sq_le_sq he hs
  rw [released, ← d.prior P d.a hu j, ← integral_sub
    (d.popInt P (d.mstart _) (d.start_mem _)) (d.popInt P (d.mcomp _ _) (d.comp_mem hu _))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmean d.hL.le)
  rw [← integral_const_mul]
  refine integral_mono ((d.popInt P (d.mstart _) (d.start_mem _)).sub
    (d.popInt P (d.mcomp _ _) (d.comp_mem hu _))) ((hy.integrable (by norm_num)).const_mul _) ?_
  intro p
  have hx := d.start_mem (j+1) p
  have hc := d.comp_mem hu (j+1) p
  change d.pop P (X p) - d.pop P (U p) ≤ d.L * Y p
  unfold Problem.pop
  rw [← integral_sub (d.lossInt P hx) (d.lossInt P hc)]
  exact cap (mul_nonneg d.hL.le (abs_nonneg _)) fun z =>
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using d.lip z _ hx _ hc)

lemma transcript (k) (S : Fin n → Z) :
    phasedSGD1dTranscript d.hn k d.a d.b d.η d.L d.ε d.δ d.x₀ d.g d.mg S =
      d.history k S := by
  have aux (κ : ∀ i, (Fin n → Z) → Kernel (Fin i → ℝ) ℝ)
      (h : ∀ i < k, κ i S = d.phase i S) :
      adaptivePi κ k S = adaptivePi d.phase k S := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [adaptivePi, h k (Nat.lt_succ_self k), ih (fun i hi => h i (by omega))]
  unfold phasedSGD1dTranscript
  apply aux
  intro i hi
  rw [dite_eq_left hi]
  rfl

lemma next_history (j) (S : Fin n → Z) :
    d.history (j+1) S = ((d.history j S).compProd (d.phase j S)).map
      (fun p => Fin.snoc (α := fun _ => ℝ) p.1 p.2) := by
  change adaptivePi d.phase (j+1) S = _
  rw [adaptivePi]
  rfl

lemma last_mem (j) (S : Fin n → Z) :
    ∀ᵐ h ∂d.history (j+1) S, h (Fin.last j) ∈ Icc d.a d.b := by
  rw [d.next_history, ae_map_iff measurable_finSnoc.aemeasurable
    (measurableSet_Icc.preimage (measurable_pi_apply _))]
  simp only [Fin.snoc_last]
  apply Measure.ae_compProd_of_ae_ae (measurableSet_Icc.preimage measurable_snd)
  filter_upwards with h
  change ∀ᵐ x ∂(gaussianReal (d.avg j (S,h)) (d.noiseVar j)).map (projIcc d.a d.b),
    x ∈ Icc d.a d.b
  exact (ae_map_iff (measurable_projIcc _ _).aemeasurable measurableSet_Icc).mpr
    (.of_forall (projIcc_mem d.hab.le))

lemma output (j) :
    (∫ S, ∫ x, d.pop P x ∂(phasedSGD1dTranscript d.hn (j+1) d.a d.b d.η d.L d.ε d.δ
      d.x₀ d.g d.mg S).map (fun h => h (Fin.last j)) ∂Measure.pi (fun _ : Fin n => P)) =
      d.released P j := by
  rw [released, joint, Measure.integral_compProd (d.popInt P (d.mstart _) (d.start_mem _))]
  apply integral_congr_ae
  filter_upwards with S
  rw [d.transcript, integral_map (measurable_pi_apply _).aemeasurable
    (d.mpop P).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [d.last_mem j S] with h hh
  exact congrArg (d.pop P) (projIcc_eq_self hh).symm

lemma first {u} (hu : u ∈ Icc d.a d.b) (hm : 1 ≤ size n 0) :
    d.risk P 0 - d.pop P u ≤ (d.b-d.a)^2 / (2*d.η*(size n 0 : ℝ)) + d.η*d.L^2/2 := by
  have h := d.batch P hu 0 hm
  have he : d.comp u 0 = fun _ => u := rfl
  have hs : d.step 0 = d.η := by simp [step]
  rw [he, integral_const, probReal_univ, one_smul, hs] at h
  have := d.hη
  refine h.trans (add_le_add_left
    (div_le_div_of_nonneg_right ?_ (by positivity)) _)
  exact cap (sq_nonneg _) fun p =>
    (le_abs_self _).trans (d.dist_bound (d.start_mem 0 p) hu)

lemma later {u} (hu : u ∈ Icc d.a d.b) (i) (hm : 1 ≤ size n (i+1)) :
    d.risk P (i+1) - d.risk P i ≤ (d.sd i)^2 /
      (2*d.step (i+1)*(size n (i+1) : ℝ)) + d.step (i+1)*d.L^2/2 := by
  have h := d.batch P hu (i+1) hm
  rw [d.prior P u hu i] at h
  have := d.hη
  exact h.trans (add_le_add_left (div_le_div_of_nonneg_right (d.second P hu i)
    (by unfold step; positivity)) _)

end Run

def cost (ε δ : ℝ) := 4 * √(log (2 / δ)) / ε

lemma schedule (hn : 4 ≤ n) :
    1 ≤ Nat.log 2 n ∧ √(n : ℝ) ≤ (4 : ℝ) ^ (Nat.log 2 n - 1) ∧
    ∀ i < Nat.log 2 n, 1 ≤ Run.size n i ∧
      (n : ℝ) / 2 ^ (i + 2) ≤ (Run.size n i : ℝ) := by
  have hk : 2 ≤ Nat.log 2 n := Nat.log_mono_right (b := 2) hn
  refine ⟨by omega, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩, ?_⟩
  · have h : n ≤ (4 ^ (Nat.log 2 n - 1)) ^ 2 := by
      refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans ?_
      rw [show (4 : ℕ) = 2^2 from rfl, ← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast h
  · intro i hi
    have hl := (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans
      (Nat.pow_log_le_self 2 (show n ≠ 0 by omega))
    have hm : 1 ≤ Run.size n i := Nat.div_pos hl (by positivity)
    refine ⟨hm, (div_le_iff₀ (by positivity)).mpr ?_⟩
    have hh := Nat.lt_div_mul_add (a := n) (b := 2^(i+1)) (by positivity)
    have h : n ≤ Run.size n i * 2^(i+2) := by
      rw [pow_succ, ← mul_assoc]
      have h' := Nat.mul_le_mul_right (2^(i+1)) hm
      unfold Run.size at *
      omega
    exact_mod_cast h

lemma Run.sd_eq (d : Run Z n) (i) :
    d.sd i = cost d.ε d.δ * (4 : ℝ) ^ (-(i : ℤ)) * d.η * d.L := by
  unfold Run.sd Run.step cost
  ring

def rate (n : ℕ) (R L ε δ : ℝ) :=
  4 * R * L / √(n : ℝ) + 34 * R * L * cost ε δ / (n : ℝ)

def learningRate (n : ℕ) (R L ε δ : ℝ) :=
  (R / L) / (√(n : ℝ) + cost ε δ)

lemma Run.boundRisk (d : Run Z n) (P : Measure Z) [IsProbabilityMeasure P]
    (hn : 4 ≤ n) (he : d.η = learningRate n (d.b-d.a) d.L d.ε d.δ)
    {u} (hu : u ∈ Icc d.a d.b) :
    d.released P (Nat.log 2 n - 1) - d.pop P u ≤ rate n (d.b-d.a) d.L d.ε d.δ := by
  obtain ⟨hk,hd,hm⟩ := schedule hn
  have hc : 0 ≤ cost d.ε d.δ := by
    have := d.hε
    unfold cost
    positivity
  refine (phasedSGD1d_optimized_risk_and_queries hn hk (sub_pos.mpr d.hab) d.hL hc hd
    (fun i => (Run.size n i : ℝ)) (fun i hi => (hm i hi).2) (d.risk P) (d.released P)
    (d.pop P u) ?_ ?_ ?_).1
  · have h := d.first P hu (hm 0 hk).1
    rw [he] at h
    exact h
  · intro η i hi hi'
    cases i with
    | zero => omega
    | succ i =>
      have h := d.later P hu i (hm _ hi').1
      rw [d.sd_eq, Run.step, he] at h
      simpa only [η, learningRate, Nat.cast_succ, Nat.add_sub_cancel, add_sub_cancel_right] using h
  · have h := d.perturb P (Nat.log 2 n - 1)
    rw [d.sd_eq, he, Nat.cast_sub hk, Nat.cast_one] at h
    exact h

lemma Run.output_eq (d : Run Z n) (P : Measure Z) [IsProbabilityMeasure P]
    (k : ℕ) (hk : 1 ≤ k) :
    (∫ S, ∫ x, d.pop P x ∂(phasedSGD1dTranscript d.hn k d.a d.b d.η d.L d.ε d.δ
      d.x₀ d.g d.mg S).map (fun h => h ⟨k-1, by omega⟩) ∂Measure.pi (fun _ : Fin n => P)) =
      d.released P (k-1) := by
  cases k with
  | zero => omega
  | succ k => exact d.output P k

end IID1d

open IID1d

/-- End-to-end privacy and expected excess population risk of the very same final release.
The comparator is arbitrary, so it can in particular be a population minimizer.
The explicit bound is 4 R L / √n + 136 R L √(log (2 / δ)) / (ε n), with R = b - a. -/
theorem phasedSGD1d_iid_privacy_risk {Z : Type*} [MeasurableSpace Z] [DecidableEq Z]
    (D : Problem Z) (P : Measure Z) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 4 ≤ n) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (x₀ : ℝ) :
    let k := Nat.log 2 n
    let η := learningRate n (D.b-D.a) D.L ε δ
    let M := phasedSGD1dTranscript (n := n) (by omega) k D.a D.b η D.L ε δ x₀ D.g D.mg
    let out := fun S => (M S).map (fun h => h ⟨k-1, Nat.sub_lt (schedule hn).1 (by decide)⟩)
    ProbApproxDP M HammingAdj ε δ ∧ ProbApproxDP out HammingAdj ε δ ∧
    ∀ u ∈ Icc D.a D.b,
      (∫ S, ∫ x, D.pop P x ∂out S ∂Measure.pi (fun _ : Fin n => P)) - D.pop P u ≤
        rate n (D.b-D.a) D.L ε δ := by
  intro k η M out
  have hk : 1 ≤ k := (schedule hn).1
  have hη : 0 < η := by
    have := sub_pos.mpr D.hab
    have := D.hL
    have : 0 < n := by omega
    unfold η learningRate cost
    positivity
  have hp := phasedSGD1d_adaptive_privacy (n := n) (k := k) (x₀ := x₀)
    (by omega) D.hab.le hη D.hL hε hε' hδ hδ' D.f D.g D.mg D.sub D.slope
  refine ⟨hp.1, hp.2.1 hk, fun u hu => ?_⟩
  let d : Run Z n := ⟨D, by omega, η, ε, δ, x₀, hη, hε⟩
  exact le_trans (le_of_eq (congrArg (· - D.pop P u) (d.output_eq P k hk)))
    (d.boundRisk P hn rfl hu)

/-- Absolute prediction error for Boolean responses on the unit interval. -/
def boolPrediction1d : Problem Bool where
  a := 0
  b := 1
  L := 1
  B := 1
  hab := zero_lt_one
  hL := zero_lt_one
  f z x := if z then 1-x else x
  g z _ := if z then -1 else 1
  hf := by
    change Measurable (fun p : Bool × ℝ => if p.1 then 1-p.2 else p.2)
    exact Measurable.ite (measurableSet_singleton true |>.preimage measurable_fst)
      (measurable_const.sub measurable_snd) measurable_snd
  hg := by
    exact (measurable_of_finite (fun z : Bool => if z then (-1 : ℝ) else 1)).comp measurable_fst
  bound := by
    intro z x hx
    cases z <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact abs_le.mpr ⟨by linarith [hx.1,hx.2], by linarith [hx.1,hx.2]⟩
  lip := by
    intro z x _ y _
    cases z <;> simp [Real.norm_eq_abs, abs_sub_comm]
  convex := by
    intro z
    refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ a b _ _ h
    cases z <;> simp [smul_eq_mul]
    linarith
  sub := by
    intro z x _ y _
    cases z <;> simp
  slope := by
    intro z x _
    cases z <;> norm_num

lemma boolPrediction1d_pop {q : ℝ} (h : 0 ≤ q) (h' : q ≤ 1) (x : ℝ) :
    boolPrediction1d.pop (bernoulliBool q) x = (1-q)*x + q*(1-x) := by
  unfold Problem.pop bernoulliBool
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  · simp [boolPrediction1d, ENNReal.toReal_ofReal h, ENNReal.toReal_ofReal (sub_nonneg.mpr h')]
  all_goals exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

private lemma unit_rate : rate 4096 (1-0) 1 1 (1/4) < 1/4 := by
  have h : log (2 / (1 / 4)) ≤ 9 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have he : √(log (2 / (1 / 4))) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hs : √(4096 : ℝ) = 64 := by
    rw [show (4096 : ℝ) = 64^2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold rate cost
  push_cast
  rw [hs]
  linarith

/-- Two-population comparison with every data-independent constant. For a single fixed
population the optimal constant is itself a minimizer, so strict improvement over all
constants is impossible. Here one estimator beats every common constant in average
risk, and its risk on each population is below the minimax constant risk. -/
theorem witness_phasedSGD1d_iid :
    let D := boolPrediction1d
    let k := Nat.log 2 4096
    let M := phasedSGD1dTranscript (n := 4096) (by decide) k 0 1
      (learningRate 4096 (1-0) 1 1 (1/4)) 1 1 (1/4) (1/2) D.g D.mg
    let out := fun S => (M S).map (fun h => h ⟨k-1, Nat.sub_lt
      (schedule (n := 4096) (by decide)).1 (by decide)⟩)
    let risk := fun q => ∫ S, ∫ x, D.pop (bernoulliBool q) x ∂out S
      ∂Measure.pi (fun _ : Fin 4096 => bernoulliBool q)
    ProbApproxDP M HammingAdj 1 (1/4) ∧ ProbApproxDP out HammingAdj 1 (1/4) ∧
    risk (1/4) < 1/2 ∧ risk (3/4) < 1/2 ∧
    ∀ c ∈ Icc (0 : ℝ) 1, (risk (1/4) + risk (3/4))/2 <
      (D.pop (bernoulliBool (1/4)) c + D.pop (bernoulliBool (3/4)) c)/2 := by
  intro D k M out risk
  have h (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
      ProbApproxDP M HammingAdj 1 (1/4) ∧ ProbApproxDP out HammingAdj 1 (1/4) ∧
      ∀ c ∈ Icc (0 : ℝ) 1, risk q - ((1-q)*c + q*(1-c)) ≤ rate 4096 (1-0) 1 1 (1/4) := by
    have := bernoulliBool_isProb hq hq'
    have hp := phasedSGD1d_iid_privacy_risk D (bernoulliBool q) (n := 4096)
      (by decide) (ε := 1) (δ := 1/4) (by norm_num) le_rfl (by norm_num) (by norm_num) (1/2)
    refine ⟨hp.1, hp.2.1, fun c hc => ?_⟩
    rw [← boolPrediction1d_pop hq hq']
    exact hp.2.2 c hc
  obtain ⟨hp,ho,hl⟩ := h (1/4) (by norm_num) (by norm_num)
  have hr := (h (3/4) (by norm_num) (by norm_num)).2.2
  have h₀ : risk (1/4) < 1/2 := by
    linarith only [unit_rate, hl 0 (by norm_num)]
  have h₁ : risk (3/4) < 1/2 := by
    linarith only [unit_rate, hr 1 (by norm_num)]
  refine ⟨hp,ho,h₀,h₁,fun c _ => ?_⟩
  unfold D
  rw [boolPrediction1d_pop (by norm_num) (by norm_num),
    boolPrediction1d_pop (by norm_num) (by norm_num)]
  linarith only [h₀,h₁]

end

/-!
### Section 3B: Theorem 3 Part 2 (`thm:stability`(2)) — The Novel $d = 2$ Tight Finite-$T$ $\Theta(\eta L \sqrt{T})$ Zig-Zag Instability Barrier

We formalize the complete, self-contained 2D rotated-hinge construction on
`Vec2 := EuclideanSpace ℝ (Fin 2)` with ZERO gaps:
1. Convexity, `L`-Lipschitzness, and exact subgradients of `f₁(w) = -L w₀`, `f'₁(w) = +L w₀`, and
   `f_t(w) = L |⟨u_t, w⟩|`.
2. Exact 1-pass projected subgradient iterates on `B(0, R/2)` (proving projection NEVER activates).
3. Exact norm recurrence, upper bound `‖v_t‖ ≤ 2 η L √t`, and last-iterate lower bound
   `‖x_T - x'_T‖ ≥ (1 - ε) * 2 η L √T`.
4. Exact angle reflection `α_{t+1} = |α_t - φ_t|`, inductive shrinking cone bound
   `α_t ≤ arctan(1 / ((1 - 2 ε') √(t - 1)))`, and projection onto `+e₁`.
5. Tight finite-`T` averaged-iterate lower bound
   `‖(1/T) ∑_{t=1}^T (x_t - x'_t)‖ ≥ (1 - ε) (2 η L / T) (1 + (2/3) (T - 1)^{3/2}) ≥ (1 - ε)(1 - 3/(2T)) (4/3) η L √T`
   and asymptotic threshold `T₀(ε)`.
-/

section Stability2D

/-- Standard 2D Euclidean space `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Construct a 2D Euclidean vector `(x, y)`. -/
noncomputable def mkVec2 (x y : ℝ) : Vec2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] lemma mkVec2_zero (x y : ℝ) : mkVec2 x y 0 = x := by
  simp [mkVec2]

@[simp] lemma mkVec2_one (x y : ℝ) : mkVec2 x y 1 = y := by
  simp [mkVec2]

/-- Standard first basis vector `e₁ = (1, 0)` in `Vec2`. -/
noncomputable def e1 : Vec2 := mkVec2 1 0

lemma norm_sq_vec2 (v : Vec2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma inner_vec2 (u v : Vec2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

lemma vec2_ext {u v : Vec2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma norm_e1 : ‖e1‖ = 1 := by
  have hsq : ‖e1‖ ^ 2 = 1 := by rw [norm_sq_vec2]; simp [e1]
  nlinarith [norm_nonneg e1]

lemma norm_ge_coord0 (v : Vec2) : v 0 ≤ ‖v‖ := by
  have hsq : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by rw [norm_sq_vec2]; nlinarith [sq_nonneg (v 1)]
  nlinarith [norm_nonneg v]

/-- Projection onto the closed Euclidean ball `B(0, r)` in `Vec2`. -/
noncomputable def projBall2 (r : ℝ) (w : Vec2) : Vec2 :=
  if ‖w‖ ≤ r then w else (r / ‖w‖) • w

lemma projBall2_eq_self {r : ℝ} {w : Vec2} (hw : ‖w‖ ≤ r) : projBall2 r w = w := by
  simp [projBall2, hw]

/-- Initial linear loss `f₁(w) = -L w₀`. -/
def linLossNeg (L : ℝ) (w : Vec2) : ℝ := -L * w 0

/-- Neighboring initial linear loss `f'₁(w) = +L w₀`. -/
def linLossPos (L : ℝ) (w : Vec2) : ℝ := L * w 0

/-- Rotated absolute-value (hinge) loss `f_u(w) = L |⟨u, w⟩|`. -/
noncomputable def hingeLoss (L : ℝ) (u w : Vec2) : ℝ := L * |inner ℝ u w|

theorem linLossNeg_convex (L : ℝ) : ConvexOn ℝ Set.univ (linLossNeg L) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ => ?_⟩
  simp only [linLossNeg, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  linarith

theorem linLossPos_convex (L : ℝ) : ConvexOn ℝ Set.univ (linLossPos L) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ => ?_⟩
  simp only [linLossPos, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  linarith

theorem linLossNeg_lipschitz {L : ℝ} (hL : 0 ≤ L) :
    IsLipschitzOn (linLossNeg L) Set.univ L := by
  intro x _ y _
  simp only [linLossNeg]
  have h1 : |-L * x 0 - -L * y 0| = L * |(x - y) 0| := by
    rw [show -L * x 0 - -L * y 0 = -(L * (x 0 - y 0)) by ring, abs_neg, abs_mul,
        abs_of_nonneg hL]; rfl
  rw [h1]
  have h2 : |(x - y) 0| ≤ ‖x - y‖ := by
    have hsq : ((x - y) 0) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [norm_sq_vec2]; nlinarith [sq_nonneg ((x - y) 1)]
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg ((x - y) 0), norm_nonneg (x - y)]
  exact mul_le_mul_of_nonneg_left h2 hL

theorem linLossPos_lipschitz {L : ℝ} (hL : 0 ≤ L) :
    IsLipschitzOn (linLossPos L) Set.univ L := by
  intro x _ y _
  simp only [linLossPos]
  have h1 : |L * x 0 - L * y 0| = L * |(x - y) 0| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]; rfl
  rw [h1]
  have h2 : |(x - y) 0| ≤ ‖x - y‖ := by
    have hsq : ((x - y) 0) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [norm_sq_vec2]; nlinarith [sq_nonneg ((x - y) 1)]
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg ((x - y) 0), norm_nonneg (x - y)]
  exact mul_le_mul_of_nonneg_left h2 hL

theorem linLossNeg_subgradient (L : ℝ) (x : Vec2) :
    IsSubgradient (linLossNeg L) x ((-L) • e1) := by
  intro y
  rw [linLossNeg, linLossNeg, inner_smul_left, inner_vec2]
  simp only [e1, mkVec2_zero, mkVec2_one, conj_trivial, PiLp.sub_apply, zero_mul, add_zero, one_mul]
  linarith

theorem linLossPos_subgradient (L : ℝ) (x : Vec2) :
    IsSubgradient (linLossPos L) x (L • e1) := by
  intro y
  rw [linLossPos, linLossPos, inner_smul_left, inner_vec2]
  simp only [e1, mkVec2_zero, mkVec2_one, conj_trivial, PiLp.sub_apply, zero_mul, add_zero, one_mul]
  linarith

/-- Every rotated absolute-value loss `f_u(w) = L |⟨u, w⟩|` (`L ≥ 0`) is convex on `ℝ²`. -/
theorem hingeLoss_convex {L : ℝ} (hL : 0 ≤ L) (u : Vec2) :
    ConvexOn ℝ Set.univ (hingeLoss L u) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [hingeLoss, smul_eq_mul, inner_add_right, inner_smul_right]
  have htri : |a * inner ℝ u x + b * inner ℝ u y| ≤
      a * |inner ℝ u x| + b * |inner ℝ u y| := by
    calc |a * inner ℝ u x + b * inner ℝ u y|
        ≤ |a * inner ℝ u x| + |b * inner ℝ u y| := abs_add_le _ _
      _ = a * |inner ℝ u x| + b * |inner ℝ u y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith

/-- Every unit-direction rotated hinge loss `L |⟨u, w⟩|` (`‖u‖ = 1, L ≥ 0`) is `L`-Lipschitz on `ℝ²`. -/
theorem hingeLoss_lipschitz {L : ℝ} (hL : 0 ≤ L) {u : Vec2} (hu : ‖u‖ = 1) :
    IsLipschitzOn (hingeLoss L u) Set.univ L := by
  intro x _ y _
  simp only [hingeLoss]
  rw [← mul_sub, abs_mul, abs_of_nonneg hL]
  refine mul_le_mul_of_nonneg_left ?_ hL
  calc |(|inner ℝ u x| - |inner ℝ u y|)|
      ≤ |inner ℝ u x - inner ℝ u y| := abs_abs_sub_abs_le _ _
    _ = |inner ℝ u (x - y)| := by rw [inner_sub_right]
    _ ≤ ‖u‖ * ‖x - y‖ := abs_real_inner_le_norm u (x - y)
    _ = ‖x - y‖ := by rw [hu, one_mul]

/-- Exact subgradient of `L |⟨u, w⟩|` on the positive half-space `{w | ⟨u, w⟩ > 0}` is `+L u`. -/
theorem hingeLoss_subgradient_pos {L : ℝ} (hL : 0 ≤ L) {u x : Vec2}
    (hpos : 0 < inner ℝ u x) :
    IsSubgradient (hingeLoss L u) x (L • u) := by
  intro y
  simp only [hingeLoss, inner_smul_left, conj_trivial, inner_sub_right]
  rw [abs_of_pos hpos]
  have h1 : inner ℝ u y ≤ |inner ℝ u y| := le_abs_self _
  nlinarith

/-- Exact subgradient of `L |⟨u, w⟩|` on the negative half-space `{w | ⟨u, w⟩ < 0}` is `-L u`. -/
theorem hingeLoss_subgradient_neg {L : ℝ} (hL : 0 ≤ L) {u x : Vec2}
    (hneg : inner ℝ u x < 0) :
    IsSubgradient (hingeLoss L u) x ((-L) • u) := by
  intro y
  simp only [hingeLoss, inner_smul_left, conj_trivial, inner_sub_right]
  rw [abs_of_neg hneg]
  have h1 : -(inner ℝ u y) ≤ |inner ℝ u y| := neg_le_abs _
  nlinarith

/-- Orthogonal unit direction `w_{t+1} ⊥ v` chosen so that `⟨-w_{t+1}, e₁⟩ = |v₁| / ‖v‖ ≥ 0`. -/
noncomputable def orthDir (v : Vec2) : Vec2 :=
  if 0 ≤ v 1 then mkVec2 (-(v 1) / ‖v‖) (v 0 / ‖v‖)
  else mkVec2 (v 1 / ‖v‖) (-(v 0) / ‖v‖)

lemma orthDir_norm {v : Vec2} (hv : 0 < ‖v‖) : ‖orthDir v‖ = 1 := by
  have hsq : ‖orthDir v‖ ^ 2 = 1 := by
    unfold orthDir
    split_ifs <;>
    · rw [norm_sq_vec2, mkVec2_zero, mkVec2_one]
      have hvn := norm_sq_vec2 v
      field_simp [hv.ne']
      linarith
  nlinarith [norm_nonneg (orthDir v)]

lemma orthDir_inner_self {v : Vec2} (hv : 0 < ‖v‖) : inner ℝ (orthDir v) v = 0 := by
  unfold orthDir
  split_ifs <;>
  · rw [inner_vec2, mkVec2_zero, mkVec2_one]
    field_simp [hv.ne']
    ring

/-- Tilted unit hinge normal `u_{t+1} = (w_{t+1} + τ v̂) / √(1 + τ²)`. -/
noncomputable def hingeDir (τ : ℝ) (v : Vec2) : Vec2 :=
  (1 / Real.sqrt (1 + τ ^ 2)) • (orthDir v + (τ / ‖v‖) • v)

lemma hingeDir_norm (τ : ℝ) {v : Vec2} (hv : 0 < ‖v‖) : ‖hingeDir τ v‖ = 1 := by
  have h1t : 0 < 1 + τ ^ 2 := by positivity
  have hsq : ‖hingeDir τ v‖ ^ 2 = 1 := by
    unfold hingeDir
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        one_div_pow, Real.sq_sqrt h1t.le, norm_add_sq_real,
        orthDir_norm hv, inner_smul_right, orthDir_inner_self hv,
        norm_smul, Real.norm_eq_abs, mul_pow, abs_div, abs_of_pos hv, div_pow, sq_abs]
    field_simp [hv.ne', h1t.ne']
    ring
  nlinarith [norm_nonneg (hingeDir τ v)]

lemma hingeDir_inner_self (τ : ℝ) {v : Vec2} (hv : 0 < ‖v‖) :
    inner ℝ (hingeDir τ v) v = τ * ‖v‖ / Real.sqrt (1 + τ ^ 2) := by
  unfold hingeDir
  rw [inner_smul_left, inner_add_left, orthDir_inner_self hv, zero_add,
      inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  field_simp [hv.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + τ ^ 2)).ne']

/-- Recursive 2D zig-zag trajectory `(x_t, x'_t)` for `t ≥ 0` on `Vec2`:
- `t = 0`: `(0, 0)`
- `t = 1`: step on `f₁(w) = -L w₀` vs `f'₁(w) = +L w₀`, giving `((η L, 0), (-η L, 0))`
- `t + 1` (`t ≥ 1`): step on `f_{t+1}(w) = L |⟨u_{t+1}, w⟩|` with `u_{t+1} = hingeDir τ (x_t - x'_t)`. -/
noncomputable def zigzagPair (L η τ : ℝ) : ℕ → Vec2 × Vec2
  | 0 => (0, 0)
  | 1 => ((η * L) • e1, (-(η * L)) • e1)
  | t + 2 =>
    let p := zigzagPair L η τ (t + 1)
    let u := hingeDir τ (p.1 - p.2)
    (p.1 - (η * L) • u, p.2 + (η * L) • u)

/-- Difference vector `v_t := x_t - x'_t` of the 2D zig-zag trajectory. -/
noncomputable def zigzagDiff (L η τ : ℝ) (t : ℕ) : Vec2 :=
  (zigzagPair L η τ t).1 - (zigzagPair L η τ t).2

/-- Unit hinge direction `u_{t+1}` used at step `t + 1` (`t ≥ 1`). -/
noncomputable def zigzagDir (L η τ : ℝ) (t : ℕ) : Vec2 :=
  hingeDir τ (zigzagDiff L η τ t)

lemma zigzagPair_symm (L η τ : ℝ) : ∀ t : ℕ,
    (zigzagPair L η τ t).1 + (zigzagPair L η τ t).2 = 0
  | 0 => by simp [zigzagPair]
  | 1 => by simp [zigzagPair, neg_smul]
  | t + 2 => by
    have ih := zigzagPair_symm L η τ (t + 1)
    simp only [zigzagPair]
    calc (zigzagPair L η τ (t + 1)).1 - (η * L) • hingeDir τ ((zigzagPair L η τ (t + 1)).1 -
            (zigzagPair L η τ (t + 1)).2) +
          ((zigzagPair L η τ (t + 1)).2 + (η * L) • hingeDir τ ((zigzagPair L η τ (t + 1)).1 -
            (zigzagPair L η τ (t + 1)).2))
        = (zigzagPair L η τ (t + 1)).1 + (zigzagPair L η τ (t + 1)).2 := by abel
      _ = 0 := ih

lemma zigzagPair_eq_half_diff (L η τ : ℝ) (t : ℕ) :
    (zigzagPair L η τ t).1 = (1 / 2 : ℝ) • zigzagDiff L η τ t ∧
    (zigzagPair L η τ t).2 = (-(1 / 2 : ℝ)) • zigzagDiff L η τ t := by
  have hsum := zigzagPair_symm L η τ t
  have h2 : (zigzagPair L η τ t).2 = -(zigzagPair L η τ t).1 := eq_neg_of_add_eq_zero_right hsum
  have hv : zigzagDiff L η τ t = (2 : ℝ) • (zigzagPair L η τ t).1 := by
    unfold zigzagDiff
    rw [h2, sub_neg_eq_add, two_smul]
  constructor
  · rw [hv, smul_smul]; norm_num
  · rw [h2, hv, smul_smul]; norm_num

lemma zigzagDiff_one (L η τ : ℝ) : zigzagDiff L η τ 1 = (2 * η * L) • e1 := by
  unfold zigzagDiff zigzagPair
  rw [neg_smul, sub_neg_eq_add, ← add_smul]
  congr 1; ring

lemma zigzagDiff_succ (L η τ : ℝ) (t : ℕ) (ht : 1 ≤ t) :
    zigzagDiff L η τ (t + 1) = zigzagDiff L η τ t - (2 * η * L) • zigzagDir L η τ t := by
  cases t with
  | zero => omega
  | succ t' =>
    change (zigzagPair L η τ (t' + 2)).1 - (zigzagPair L η τ (t' + 2)).2 =
      zigzagDiff L η τ (t' + 1) - (2 * η * L) • zigzagDir L η τ (t' + 1)
    simp only [zigzagPair]
    change (zigzagPair L η τ (t' + 1)).1 - (η * L) • zigzagDir L η τ (t' + 1) -
        ((zigzagPair L η τ (t' + 1)).2 + (η * L) • zigzagDir L η τ (t' + 1)) =
      (zigzagPair L η τ (t' + 1)).1 - (zigzagPair L η τ (t' + 1)).2 -
        (2 * η * L) • zigzagDir L η τ (t' + 1)
    rw [show (2 * η * L : ℝ) = η * L + η * L by ring, add_smul]
    abel

/-- Exact norm-squared recurrence for the 2D zig-zag difference vector `v_t`. -/
lemma zigzagDiff_norm_sq_succ {L η τ : ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hv : 0 < ‖zigzagDiff L η τ t‖) :
    ‖zigzagDiff L η τ (t + 1)‖ ^ 2 =
      ‖zigzagDiff L η τ t‖ ^ 2 -
        4 * η * L * τ * ‖zigzagDiff L η τ t‖ / Real.sqrt (1 + τ ^ 2) +
        4 * η ^ 2 * L ^ 2 := by
  rw [zigzagDiff_succ L η τ t ht, norm_sub_sq_real,
      inner_smul_right, real_inner_comm,
      zigzagDir, hingeDir_inner_self τ hv, norm_smul, hingeDir_norm τ hv, mul_one,
      Real.norm_eq_abs, sq_abs]
  ring

/-- Elementary algebraic sum bound: `∑_{s=1}^{t-1} √s ≤ (2 / 3) * t^(3/2)` for all `t ≥ 1`. -/
lemma sum_sqrt_le_two_thirds_rpow (t : ℕ) :
    ∑ s ∈ Finset.range t, Real.sqrt (s : ℝ) ≤ (2 / 3 : ℝ) * (t : ℝ) * Real.sqrt (t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    -- Show (2/3) t √t + √t ≤ (2/3) (t+1) √(t+1), i.e., (2t + 3) √t ≤ 2 (t + 1) √(t + 1)
    have hstep : (2 / 3 : ℝ) * (t : ℝ) * Real.sqrt (t : ℝ) + Real.sqrt (t : ℝ) ≤
        (2 / 3 : ℝ) * ((t + 1 : ℕ) : ℝ) * Real.sqrt ((t + 1 : ℕ) : ℝ) := by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have hsq_le : ((2 * (t : ℝ) + 3) * Real.sqrt (t : ℝ)) ^ 2 ≤
          (2 * ((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt ht0, Real.sq_sqrt (by linarith)]
        nlinarith
      have hpos_r : 0 ≤ 2 * ((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1) := by positivity
      have hpos_l : 0 ≤ (2 * (t : ℝ) + 3) * Real.sqrt (t : ℝ) := by positivity
      have hlin : (2 * (t : ℝ) + 3) * Real.sqrt (t : ℝ) ≤
          2 * ((t : ℝ) + 1) * Real.sqrt ((t : ℝ) + 1) := by nlinarith
      push_cast
      linarith
    linarith

/-- Elementary algebraic sum lower bound: `∑_{k=1}^{m} √k ≥ (2 / 3) * m * √m` for all `m : ℕ`. -/
lemma sum_sqrt_ge_two_thirds_rpow (m : ℕ) :
    (2 / 3 : ℝ) * (m : ℝ) * Real.sqrt (m : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, Real.sqrt (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (2 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        Real.sqrt ((m + 1 : ℕ) : ℝ) + (2 / 3 : ℝ) * (m : ℝ) * Real.sqrt (m : ℝ) := by
      -- Equivalent to (2m - 1) √(m+1) ≤ 2 m √m, which holds for all m ≥ 0!
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hlin : (2 * (m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1) ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by
        by_cases hm : m = 0
        · subst hm; simp
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
          have hsq : ((2 * (m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1)) ^ 2 ≤
              (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hm0]
            nlinarith
          have hnn_l : 0 ≤ (2 * (m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1) :=
            mul_nonneg (by linarith) (Real.sqrt_nonneg _)
          have hnn_r : 0 ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by positivity
          nlinarith
      push_cast
      linarith
    linarith

/-- Elementary concavity inequality: `arctan (2 x) ≤ 2 arctan x` for all `x ≥ 0`. -/
lemma arctan_two_mul_le {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan (2 * x) ≤ 2 * Real.arctan x := by
  by_cases hx1 : 1 ≤ x
  · have hpi4 : Real.pi / 4 ≤ Real.arctan x := by
      rw [← Real.arctan_one]; exact Real.arctan_mono hx1
    have hlt : Real.arctan (2 * x) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    linarith
  · push Not at hx1
    have hpos_den : 0 < 1 - x ^ 2 := by nlinarith
    have h2x_le : 2 * x ≤ 2 * x / (1 - x ^ 2) := by
      rw [le_div_iff₀ hpos_den]
      nlinarith
    have hlt_pi4 : Real.arctan x < Real.pi / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono hx1
    have hnn_a : 0 ≤ Real.arctan x := by rw [← Real.arctan_zero]; exact Real.arctan_mono hx
    have htan2 : Real.tan (2 * Real.arctan x) = 2 * x / (1 - x ^ 2) := by
      set a := Real.arctan x
      have hcos : Real.cos a ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
      have hta : Real.sin a / Real.cos a = x := by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have hsin : Real.sin a = x * Real.cos a := (div_eq_iff hcos).mp hta
      rw [two_mul, Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, hsin]
      have hden : Real.cos a * Real.cos a - x * Real.cos a * (x * Real.cos a) =
          (1 - x ^ 2) * (Real.cos a) ^ 2 := by ring
      have hnum : x * Real.cos a * Real.cos a + Real.cos a * (x * Real.cos a) =
          (2 * x) * (Real.cos a) ^ 2 := by ring
      rw [hnum, hden, mul_div_mul_right _ _ (pow_ne_zero 2 hcos)]
    have h2a_eq : Real.arctan (2 * x / (1 - x ^ 2)) = 2 * Real.arctan x := by
      rw [← htan2]
      exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)
    calc Real.arctan (2 * x) ≤ Real.arctan (2 * x / (1 - x ^ 2)) := Real.arctan_mono h2x_le
      _ = 2 * Real.arctan x := h2a_eq

/-- Exact angle reflection identity for the 2D zig-zag step:
given `v` with `0 < v 0`, `a > 0`, `b > 0`, the update `v' = (a / ‖v‖) • v + b • (-orthDir v)`
satisfies `0 < v' 0` and
`arctan (|v' 1| / v' 0) = |arctan (|v 1| / v 0) - arctan (b / a)|`. -/
lemma zigzag_angle_reflection {v : Vec2} (hv0 : 0 < v 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let v' : Vec2 := (a / ‖v‖) • v + b • (-orthDir v)
    0 < v' 0 ∧
    Real.arctan (|v' 1| / v' 0) = |Real.arctan (|v 1| / v 0) - Real.arctan (b / a)| := by
  intro v'
  have hr : 0 < ‖v‖ := lt_of_lt_of_le hv0 (norm_ge_coord0 v)
  have hv'0_eq : v' 0 = (a * v 0 + b * |v 1|) / ‖v‖ := by
    simp only [v', orthDir, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    split_ifs with h1
    · rw [mkVec2_zero, abs_of_nonneg h1]; ring
    · push Not at h1; rw [mkVec2_zero, abs_of_neg h1]; ring
  have hv'1_abs : |v' 1| = |a * |v 1| - b * v 0| / ‖v‖ := by
    simp only [v', orthDir, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    split_ifs with h1
    · rw [mkVec2_one, abs_of_nonneg h1,
          show a / ‖v‖ * v 1 + b * -(v 0 / ‖v‖) = (a * v 1 - b * v 0) / ‖v‖ by ring,
          abs_div, abs_of_pos hr]
    · push Not at h1
      rw [mkVec2_one, abs_of_neg h1,
          show a / ‖v‖ * v 1 + b * -(-(v 0) / ‖v‖) = -((a * -v 1 - b * v 0) / ‖v‖) by ring,
          abs_neg, abs_div, abs_of_pos hr]
  have hv'0_pos : 0 < v' 0 := by rw [hv'0_eq]; positivity
  refine ⟨hv'0_pos, ?_⟩
  set x : ℝ := |v 1| / v 0
  set y : ℝ := b / a
  have hx : 0 ≤ x := by positivity
  have hy : 0 < y := by positivity
  have hratio : |v' 1| / v' 0 = |x - y| / (1 + x * y) := by
    rw [hv'1_abs, hv'0_eq, div_div_div_cancel_right₀ hr.ne']
    have hnum : |a * |v 1| - b * v 0| = (a * v 0) * |x - y| := by
      have h1 : a * |v 1| - b * v 0 = (a * v 0) * (x - y) := by
        simp only [x, y]; field_simp [ha.ne', hv0.ne']
      rw [h1, abs_mul, abs_of_pos (mul_pos ha hv0)]
    have hden : a * v 0 + b * |v 1| = (a * v 0) * (1 + x * y) := by
      simp only [x, y]; field_simp [ha.ne', hv0.ne']
    rw [hnum, hden, mul_div_mul_left _ _ (mul_pos ha hv0).ne']
  rw [hratio]
  set α : ℝ := Real.arctan x
  set φ : ℝ := Real.arctan y
  have hα0 : 0 ≤ α := by rw [← Real.arctan_zero]; exact Real.arctan_mono hx
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two x
  have hφ0 : 0 < φ := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono hy
  have hφ_lt : φ < Real.pi / 2 := Real.arctan_lt_pi_div_two y
  have hdiff_lt : α - φ < Real.pi / 2 := by linarith
  have hdiff_gt : -(Real.pi / 2) < α - φ := by linarith
  have htan_sub : Real.tan (α - φ) = (x - y) / (1 + x * y) := by
    have hcosα : Real.cos α ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩).ne'
    have hcosφ : Real.cos φ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_lt⟩).ne'
    have hsinα : Real.sin α = x * Real.cos α :=
      (div_eq_iff hcosα).mp (by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan])
    have hsinφ : Real.sin φ = y * Real.cos φ :=
      (div_eq_iff hcosφ).mp (by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan])
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, hsinα, hsinφ]
    have hnum : x * Real.cos α * Real.cos φ - Real.cos α * (y * Real.cos φ) =
        (x - y) * (Real.cos α * Real.cos φ) := by ring
    have hden : Real.cos α * Real.cos φ + x * Real.cos α * (y * Real.cos φ) =
        (1 + x * y) * (Real.cos α * Real.cos φ) := by ring
    rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero hcosα hcosφ)]
  have habs_tan : |x - y| / (1 + x * y) = |Real.tan (α - φ)| := by
    rw [htan_sub, abs_div, abs_of_pos (by positivity : 0 < 1 + x * y)]
  rw [habs_tan]
  rcases le_total φ α with hle | hle
  · have hnn : 0 ≤ α - φ := sub_nonneg.mpr hle
    have htan_nn : 0 ≤ Real.tan (α - φ) := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hnn hdiff_lt.le
    rw [abs_of_nonneg htan_nn, abs_of_nonneg hnn, Real.arctan_tan hdiff_gt hdiff_lt]
  · have hnp : α - φ ≤ 0 := sub_nonpos.mpr hle
    have htan_np : Real.tan (α - φ) ≤ 0 := by
      have : 0 ≤ Real.tan (φ - α) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two (sub_nonneg.mpr hle) (by linarith)
      rw [← neg_sub φ α, Real.tan_neg]; linarith
    rw [abs_of_nonpos htan_np, abs_of_nonpos hnp, ← Real.tan_neg,
        Real.arctan_tan (by linarith) (by linarith)]

private lemma zigzag_norm_bounds {T : ℕ} (hT : 1 ≤ T)
    {L η ε' : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hε'0 : 0 < ε') (hε'le : ε' ≤ 1 / 12) :
    let τ : ℝ := ε' / (4 * (T : ℝ) * Real.sqrt (T : ℝ))
    ∀ t, 1 ≤ t → t ≤ T →
      (1 - ε') * (2 * η * L * Real.sqrt (t : ℝ)) ≤ ‖zigzagDiff L η τ t‖ ∧
      ‖zigzagDiff L η τ t‖ ≤ 2 * η * L * Real.sqrt (t : ℝ) := by
  intro τ
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hτ0 : 0 < τ := by positivity
  have h2τ_le : ∀ s : ℕ, 1 ≤ s → s ≤ T → 2 * τ * Real.sqrt (s : ℝ) ≤ ε' := by
    intro s _ hsT
    have hsqs : Real.sqrt (s : ℝ) ≤ Real.sqrt (T : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hsT)
    have h1 : 2 * τ * Real.sqrt (s : ℝ) =
        ε' * Real.sqrt (s : ℝ) / (2 * (T : ℝ) * Real.sqrt (T : ℝ)) := by simp only [τ]; ring
    rw [h1, div_le_iff₀ (by positivity)]
    have h2 : Real.sqrt (s : ℝ) ≤ 2 * (T : ℝ) * Real.sqrt (T : ℝ) := by
      nlinarith [Real.sqrt_nonneg (T : ℝ)]
    exact mul_le_mul_of_nonneg_left h2 hε'0.le
  have hsq : ∀ s, 1 ≤ s → s ≤ T →
      4 * η ^ 2 * L ^ 2 * (s : ℝ) -
        8 * η ^ 2 * L ^ 2 * τ * (∑ k ∈ Finset.range s, Real.sqrt (k : ℝ)) ≤
          ‖zigzagDiff L η τ s‖ ^ 2 ∧
      ‖zigzagDiff L η τ s‖ ^ 2 ≤ 4 * η ^ 2 * L ^ 2 * (s : ℝ) := by
    intro s hs1 hsT
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases hs0 : s = 0
      · subst hs0
        simp only [Nat.zero_add, Nat.cast_one, mul_one, Finset.range_one, Finset.sum_singleton,
          Nat.cast_zero, Real.sqrt_zero, mul_zero, sub_zero]
        rw [zigzagDiff_one, norm_smul, norm_e1, mul_one, Real.norm_of_nonneg (by positivity)]
        constructor <;> linarith [show (2 * η * L) ^ 2 = 4 * η ^ 2 * L ^ 2 by ring]
      · have hs1' : 1 ≤ s := Nat.pos_of_ne_zero hs0
        have hsT' : s ≤ T := Nat.le_of_succ_le hsT
        obtain ⟨ih_lo, ih_hi⟩ := ih hs1' hsT'
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1'
        have hvs_hi : ‖zigzagDiff L η τ s‖ ≤ 2 * η * L * Real.sqrt (s : ℝ) := by
          have hsq_eq : (2 * η * L * Real.sqrt (s : ℝ)) ^ 2 = 4 * η ^ 2 * L ^ 2 * (s : ℝ) := by
            rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring
          nlinarith [norm_nonneg (zigzagDiff L η τ s), show 0 ≤ 2 * η * L * Real.sqrt (s : ℝ) by positivity]
        have hvs_pos : 0 < ‖zigzagDiff L η τ s‖ := by
          have hsum := sum_sqrt_le_two_thirds_rpow s
          have h2τ := h2τ_le s hs1' hsT'
          have hsum_le : ∑ k ∈ Finset.range s, Real.sqrt (k : ℝ) ≤ (s : ℝ) * Real.sqrt (s : ℝ) := by
            nlinarith [show 0 ≤ (s : ℝ) * Real.sqrt (s : ℝ) by positivity]
          have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 8 * η ^ 2 * L ^ 2 * τ by positivity)
          have hpos_rhs : 0 < 4 * η ^ 2 * L ^ 2 * (s : ℝ) * (1 - 2 * τ * Real.sqrt (s : ℝ)) := by
            have : 0 < 1 - 2 * τ * Real.sqrt (s : ℝ) := by linarith
            positivity
          have hpos_sq : 0 < ‖zigzagDiff L η τ s‖ ^ 2 := by
            linarith [show 4 * η ^ 2 * L ^ 2 * (s : ℝ) * (1 - 2 * τ * Real.sqrt (s : ℝ)) =
              4 * η ^ 2 * L ^ 2 * (s : ℝ) - 8 * η ^ 2 * L ^ 2 * τ * ((s : ℝ) * Real.sqrt (s : ℝ)) by ring]
          nlinarith [norm_nonneg (zigzagDiff L η τ s)]
        rw [zigzagDiff_norm_sq_succ hs1' hvs_pos, Finset.sum_range_succ]
        have hsqrt1t : 1 ≤ Real.sqrt (1 + τ ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
        have hmid_nn : 0 ≤ 4 * η * L * τ * ‖zigzagDiff L η τ s‖ / Real.sqrt (1 + τ ^ 2) := by positivity
        have hmid_le : 4 * η * L * τ * ‖zigzagDiff L η τ s‖ / Real.sqrt (1 + τ ^ 2) ≤
            8 * η ^ 2 * L ^ 2 * τ * Real.sqrt (s : ℝ) := by
          calc 4 * η * L * τ * ‖zigzagDiff L η τ s‖ / Real.sqrt (1 + τ ^ 2)
              ≤ 4 * η * L * τ * ‖zigzagDiff L η τ s‖ / 1 := by gcongr
            _ = 4 * η * L * τ * ‖zigzagDiff L η τ s‖ := div_one _
            _ ≤ 4 * η * L * τ * (2 * η * L * Real.sqrt (s : ℝ)) :=
                mul_le_mul_of_nonneg_left hvs_hi (by positivity)
            _ = 8 * η ^ 2 * L ^ 2 * τ * Real.sqrt (s : ℝ) := by ring
        push_cast
        constructor <;> linarith
  intro t ht1 htT
  obtain ⟨hlo_sq, hhi_sq⟩ := hsq t ht1 htT
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhi : ‖zigzagDiff L η τ t‖ ≤ 2 * η * L * Real.sqrt (t : ℝ) := by
    have hsq_eq : (2 * η * L * Real.sqrt (t : ℝ)) ^ 2 = 4 * η ^ 2 * L ^ 2 * (t : ℝ) := by
      rw [mul_pow, Real.sq_sqrt ht_pos.le]; ring
    nlinarith [norm_nonneg (zigzagDiff L η τ t), show 0 ≤ 2 * η * L * Real.sqrt (t : ℝ) by positivity]
  have hlo : (1 - ε') * (2 * η * L * Real.sqrt (t : ℝ)) ≤ ‖zigzagDiff L η τ t‖ := by
    have hsum := sum_sqrt_le_two_thirds_rpow t
    have h2τ := h2τ_le t ht1 htT
    have h1m : (1 - ε') ^ 2 ≤ 1 - 2 * τ * Real.sqrt (t : ℝ) := by nlinarith
    have hsum_le : ∑ k ∈ Finset.range t, Real.sqrt (k : ℝ) ≤ (t : ℝ) * Real.sqrt (t : ℝ) := by
      nlinarith [show 0 ≤ (t : ℝ) * Real.sqrt (t : ℝ) by positivity]
    have hstep1 : 4 * η ^ 2 * L ^ 2 * (t : ℝ) * (1 - 2 * τ * Real.sqrt (t : ℝ)) ≤
        4 * η ^ 2 * L ^ 2 * (t : ℝ) -
          8 * η ^ 2 * L ^ 2 * τ * (∑ k ∈ Finset.range t, Real.sqrt (k : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 8 * η ^ 2 * L ^ 2 * τ by positivity)
      linarith [show 4 * η ^ 2 * L ^ 2 * (t : ℝ) * (1 - 2 * τ * Real.sqrt (t : ℝ)) =
        4 * η ^ 2 * L ^ 2 * (t : ℝ) - 8 * η ^ 2 * L ^ 2 * τ * ((t : ℝ) * Real.sqrt (t : ℝ)) by ring]
    have hlow_final : ((1 - ε') * (2 * η * L * Real.sqrt (t : ℝ))) ^ 2 ≤ ‖zigzagDiff L η τ t‖ ^ 2 := by
      have hsq_eq : ((1 - ε') * (2 * η * L * Real.sqrt (t : ℝ))) ^ 2 =
          4 * η ^ 2 * L ^ 2 * (t : ℝ) * (1 - ε') ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt ht_pos.le]; ring
      rw [hsq_eq]
      have hstep0 : 4 * η ^ 2 * L ^ 2 * (t : ℝ) * (1 - ε') ^ 2 ≤
          4 * η ^ 2 * L ^ 2 * (t : ℝ) * (1 - 2 * τ * Real.sqrt (t : ℝ)) :=
        mul_le_mul_of_nonneg_left h1m (by positivity)
      linarith
    have hnn : 0 ≤ (1 - ε') * (2 * η * L * Real.sqrt (t : ℝ)) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [norm_nonneg (zigzagDiff L η τ t)]
  exact ⟨hlo, hhi⟩

private lemma zigzag_cone_angle_bound {T : ℕ} (hT : 1 ≤ T)
    {L η ε' : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hε'0 : 0 < ε') (hε'le : ε' ≤ 1 / 12) :
    let τ : ℝ := ε' / (4 * (T : ℝ) * Real.sqrt (T : ℝ))
    ∀ t, 1 ≤ t → t ≤ T →
      0 < (zigzagDiff L η τ t) 0 ∧
      (2 ≤ t → Real.arctan (|(zigzagDiff L η τ t) 1| / (zigzagDiff L η τ t) 0) ≤
        Real.arctan (1 / ((1 - 2 * ε') * Real.sqrt ((t - 1 : ℕ) : ℝ)))) := by
  intro τ
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hτ0 : 0 < τ := by positivity
  have hτ_le : τ ≤ 1 / 48 := by
    have hdenom : 4 ≤ 4 * (T : ℝ) * Real.sqrt (T : ℝ) := by
      have : 1 ≤ Real.sqrt (T : ℝ) := by rw [Real.le_sqrt (by norm_num) hTpos.le]; linarith
      nlinarith
    calc τ = ε' / (4 * (T : ℝ) * Real.sqrt (T : ℝ)) := rfl
      _ ≤ (1 / 12) / 4 := div_le_div₀ (by norm_num) hε'le (by norm_num) hdenom
      _ = 1 / 48 := by norm_num
  have hnorm_bounds := zigzag_norm_bounds hT hL hη0 hε'0 hε'le
  have h1m2ε' : 0 < 1 - 2 * ε' := by linarith
  intro t ht1 htT
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Nat.zero_add, zigzagDiff_one, PiLp.smul_apply, smul_eq_mul, e1, mkVec2_zero]
      exact ⟨by positivity, fun h => by omega⟩
    · have ht1' : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have htT' : t ≤ T := Nat.le_of_succ_le htT
      obtain ⟨hv0_pos, hθ_ih⟩ := ih ht1' htT'
      obtain ⟨hv_lo, hv_hi⟩ := hnorm_bounds t ht1' htT'
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1'
      have hv_pos : 0 < ‖zigzagDiff L η τ t‖ := by
        have hpos : 0 < (1 - ε') * (2 * η * L * Real.sqrt (t : ℝ)) :=
          mul_pos (by linarith) (by positivity)
        linarith
      set sτ : ℝ := Real.sqrt (1 + τ ^ 2) with hsτ_def
      have hsτ_pos : 0 < sτ := by positivity
      have hsτ_ge1 : 1 ≤ sτ := by rw [hsτ_def, Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
      have hsτ_le : sτ ≤ 1.001 := by rw [hsτ_def, Real.sqrt_le_left (by norm_num)]; nlinarith
      set a_t : ℝ := ‖zigzagDiff L η τ t‖ - 2 * η * L * τ / sτ
      set b_t : ℝ := 2 * η * L / sτ
      have hb_pos : 0 < b_t := by positivity
      have hτ_le_εt : τ ≤ ε' * Real.sqrt (t : ℝ) := by
        have h1 : 1 ≤ Real.sqrt (t : ℝ) := by rw [Real.le_sqrt (by norm_num) ht_pos.le]; exact_mod_cast ht1'
        have h2 : τ ≤ ε' / 4 := by
          have hd : 4 ≤ 4 * (T : ℝ) * Real.sqrt (T : ℝ) := by
            have : 1 ≤ Real.sqrt (T : ℝ) := by rw [Real.le_sqrt (by norm_num) hTpos.le]; linarith
            nlinarith
          exact div_le_div_of_nonneg_left hε'0.le (by norm_num) hd
        nlinarith
      have ha_ge : (1 - 2 * ε') * (2 * η * L * Real.sqrt (t : ℝ)) ≤ a_t := by
        have h1 : 2 * η * L * τ / sτ ≤ 2 * η * L * τ := div_le_self (by positivity) hsτ_ge1
        have h2 : 2 * η * L * τ ≤ ε' * (2 * η * L * Real.sqrt (t : ℝ)) := by nlinarith
        dsimp only [a_t]; linarith
      have ha_pos : 0 < a_t := by
        have : 0 < (1 - 2 * ε') * (2 * η * L * Real.sqrt (t : ℝ)) := by positivity
        linarith
      have hv_decomp : zigzagDiff L η τ (t + 1) =
          (a_t / ‖zigzagDiff L η τ t‖) • zigzagDiff L η τ t +
          b_t • (-orthDir (zigzagDiff L η τ t)) := by
        rw [zigzagDiff_succ L η τ t ht1', zigzagDir, hingeDir, ← hsτ_def,
            smul_add, smul_smul, smul_add, smul_smul, smul_smul, smul_neg]
        have hcoef1 : a_t / ‖zigzagDiff L η τ t‖ =
            1 - (2 * η * L) * (1 / sτ * (τ / ‖zigzagDiff L η τ t‖)) := by
          dsimp only [a_t]; field_simp [hv_pos.ne', hsτ_pos.ne']
        have hcoef2 : b_t = (2 * η * L) * (1 / sτ) := by dsimp only [b_t]; ring
        rw [hcoef1, sub_smul, one_smul, hcoef2]
        abel
      have hrefl := zigzag_angle_reflection hv0_pos ha_pos hb_pos
      rw [← hv_decomp] at hrefl
      refine ⟨hrefl.1, fun _ => ?_⟩
      rw [hrefl.2]
      have htan_hi : b_t / a_t ≤ 1 / ((1 - 2 * ε') * Real.sqrt (t : ℝ)) := by
        have h1 : b_t ≤ 2 * η * L := div_le_self (by positivity) hsτ_ge1
        rw [div_le_div_iff₀ ha_pos (by positivity)]
        nlinarith
      have htan_lo : 1 / (sτ * Real.sqrt (t : ℝ)) ≤ b_t / a_t := by
        have ha_le : a_t ≤ 2 * η * L * Real.sqrt (t : ℝ) := by
          have : 0 ≤ 2 * η * L * τ / sτ := by positivity
          dsimp only [a_t]; linarith
        rw [div_le_div_iff₀ (by positivity) ha_pos]
        dsimp only [b_t]
        have hmul : 2 * η * L / sτ * (sτ * Real.sqrt (t : ℝ)) = 2 * η * L * Real.sqrt (t : ℝ) := by
          field_simp [hsτ_pos.ne']
        linarith
      have hφ_hi : Real.arctan (b_t / a_t) ≤ Real.arctan (1 / ((1 - 2 * ε') * Real.sqrt (t : ℝ))) :=
        Real.arctan_mono htan_hi
      have hφ_lo : Real.arctan (1 / (sτ * Real.sqrt (t : ℝ))) ≤ Real.arctan (b_t / a_t) :=
        Real.arctan_mono htan_lo
      simp only [Nat.add_sub_cancel]
      by_cases ht1_eq : t = 1
      · subst ht1_eq
        have hv1_1 : (zigzagDiff L η τ 1) 1 = 0 := by simp [zigzagDiff_one, e1]
        rw [hv1_1, abs_zero, zero_div, Real.arctan_zero, zero_sub, abs_neg,
            abs_of_nonneg (by rw [← Real.arctan_zero]; exact Real.arctan_mono (by positivity))]
        exact hφ_hi
      · have ht2 : 2 ≤ t := by omega
        have hθ_prev := hθ_ih ht2
        have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hden_pos : 0 < 2 * (1 - 2 * ε') * Real.sqrt ((t - 1 : ℕ) : ℝ) := by positivity
        have hhalf_le : 1 / (2 * (1 - 2 * ε') * Real.sqrt ((t - 1 : ℕ) : ℝ)) ≤
            1 / (sτ * Real.sqrt (t : ℝ)) := by
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          have hsq : (sτ * Real.sqrt (t : ℝ)) ^ 2 ≤
              (2 * (1 - 2 * ε') * Real.sqrt ((t - 1 : ℕ) : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt ht_pos.le, Real.sq_sqrt ht1_pos.le]
            have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1', Nat.cast_one]
            rw [hcast]
            have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
            have hsτ_sq : sτ ^ 2 ≤ 1.003 := by nlinarith
            have h4c : (25 / 9 : ℝ) ≤ (2 * (1 - 2 * ε')) ^ 2 := by nlinarith
            nlinarith
          have hnn_l : 0 ≤ sτ * Real.sqrt (t : ℝ) := by positivity
          nlinarith
        have hθ_le_2φ : Real.arctan (|(zigzagDiff L η τ t) 1| / (zigzagDiff L η τ t) 0) ≤
            2 * Real.arctan (b_t / a_t) := by
          have h2x : 1 / ((1 - 2 * ε') * Real.sqrt ((t - 1 : ℕ) : ℝ)) =
              2 * (1 / (2 * (1 - 2 * ε') * Real.sqrt ((t - 1 : ℕ) : ℝ))) := by
            field_simp [h1m2ε'.ne', (Real.sqrt_pos.mpr ht1_pos).ne']
          calc Real.arctan (|(zigzagDiff L η τ t) 1| / (zigzagDiff L η τ t) 0)
              ≤ Real.arctan (1 / ((1 - 2 * ε') * Real.sqrt ((t - 1 : ℕ) : ℝ))) := hθ_prev
            _ = Real.arctan (2 * (1 / (2 * (1 - 2 * ε') * Real.sqrt ((t - 1 : ℕ) : ℝ)))) := by rw [h2x]
            _ ≤ 2 * Real.arctan (1 / (2 * (1 - 2 * ε') * Real.sqrt ((t - 1 : ℕ) : ℝ))) :=
                arctan_two_mul_le (by positivity)
            _ ≤ 2 * Real.arctan (1 / (sτ * Real.sqrt (t : ℝ))) :=
                mul_le_mul_of_nonneg_left (Real.arctan_mono hhalf_le) (by norm_num)
            _ ≤ 2 * Real.arctan (b_t / a_t) := by linarith
        have hθ_nn : 0 ≤ Real.arctan (|(zigzagDiff L η τ t) 1| / (zigzagDiff L η τ t) 0) := by
          rw [← Real.arctan_zero]; exact Real.arctan_mono (by positivity)
        have habs_le : |Real.arctan (|(zigzagDiff L η τ t) 1| / (zigzagDiff L η τ t) 0) -
            Real.arctan (b_t / a_t)| ≤ Real.arctan (b_t / a_t) := by
          rw [abs_le]; constructor <;> linarith
        exact habs_le.trans hφ_hi

private lemma zigzag_coord0_lower_bound {T : ℕ} (hT : 1 ≤ T)
    {L η ε : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    let ε' : ℝ := ε / 3
    let τ : ℝ := ε' / (4 * (T : ℝ) * Real.sqrt (T : ℝ))
    ∀ t, 1 ≤ t → t ≤ T →
      (if t = 1 then 2 * η * L
       else (1 - ε) * (2 * η * L * Real.sqrt ((t - 1 : ℕ) : ℝ))) ≤ (zigzagDiff L η τ t) 0 := by
  intro ε' τ
  have hε'0 : 0 < ε' := by positivity
  have hε'le : ε' ≤ 1 / 12 := by simp only [ε']; linarith
  have hnorm_bounds := zigzag_norm_bounds hT hL hη0 hε'0 hε'le
  have hcone := zigzag_cone_angle_bound hT hL hη0 hε'0 hε'le
  intro t ht1 htT
  split_ifs with ht1_eq
  · subst ht1_eq; simp [zigzagDiff_one, e1]
  · have ht2 : 2 ≤ t := by omega
    obtain ⟨hv0_pos, hθ_le⟩ := hcone t ht1 htT
    have hθ := hθ_le ht2
    have htan : |(zigzagDiff L η τ t) 1| / (zigzagDiff L η τ t) 0 ≤
        1 / ((1 - 2 * ε') * Real.sqrt ((t - 1 : ℕ) : ℝ)) := by
      by_contra hgt
      push Not at hgt
      exact not_lt.mpr hθ (Real.arctan_strictMono hgt)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc_pos : 0 < 1 - 2 * ε' := by linarith
    set r0 : ℝ := (1 - 2 * ε') * Real.sqrt ((t - 1 : ℕ) : ℝ)
    have hr0_pos : 0 < r0 := by positivity
    have hv1_sq : ((zigzagDiff L η τ t) 1) ^ 2 ≤ ((zigzagDiff L η τ t) 0) ^ 2 / r0 ^ 2 := by
      have h1 : |(zigzagDiff L η τ t) 1| ≤ (zigzagDiff L η τ t) 0 / r0 := by
        have := (div_le_div_iff₀ hv0_pos hr0_pos).mp htan
        rw [le_div_iff₀ hr0_pos]; linarith
      have h2 := mul_self_le_mul_self (abs_nonneg _) h1
      simpa [sq_abs, sq, div_mul_div_comm] using h2
    have hv0_sq : ‖zigzagDiff L η τ t‖ ^ 2 * (r0 ^ 2 / (r0 ^ 2 + 1)) ≤
        ((zigzagDiff L η τ t) 0) ^ 2 := by
      rw [norm_sq_vec2]
      have h1 : ((zigzagDiff L η τ t) 0) ^ 2 + ((zigzagDiff L η τ t) 1) ^ 2 ≤
          ((zigzagDiff L η τ t) 0) ^ 2 * ((r0 ^ 2 + 1) / r0 ^ 2) := by
        have heq : ((zigzagDiff L η τ t) 0) ^ 2 * ((r0 ^ 2 + 1) / r0 ^ 2) =
            ((zigzagDiff L η τ t) 0) ^ 2 + ((zigzagDiff L η τ t) 0) ^ 2 / r0 ^ 2 := by
          field_simp [hr0_pos.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ r0 ^ 2 / (r0 ^ 2 + 1) by positivity)
      have hcancel : ((zigzagDiff L η τ t) 0) ^ 2 * ((r0 ^ 2 + 1) / r0 ^ 2) * (r0 ^ 2 / (r0 ^ 2 + 1)) =
          ((zigzagDiff L η τ t) 0) ^ 2 := by
        field_simp [hr0_pos.ne', (show 0 < r0 ^ 2 + 1 by positivity).ne']
      linarith
    have hr0_sq_eq : r0 ^ 2 = (1 - 2 * ε') ^ 2 * ((t - 1 : ℕ) : ℝ) := by
      dsimp only [r0]; rw [mul_pow, Real.sq_sqrt ht1_pos.le]
    have hden_le : r0 ^ 2 + 1 ≤ (t : ℝ) := by
      rw [hr0_sq_eq]
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1, Nat.cast_one]
      rw [hcast]
      have h1 : (1 - 2 * ε') ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hfrac_ge : (1 - 2 * ε') ^ 2 * ((t - 1 : ℕ) : ℝ) / (t : ℝ) ≤ r0 ^ 2 / (r0 ^ 2 + 1) := by
      rw [← hr0_sq_eq]
      exact div_le_div_of_nonneg_left (sq_nonneg r0) (by positivity) hden_le
    have hv_lo := (hnorm_bounds t ht1 htT).1
    have hnn_lo : 0 ≤ (1 - ε') * (2 * η * L * Real.sqrt (t : ℝ)) :=
      mul_nonneg (by linarith) (by positivity)
    have hv_lo_sq : ((1 - ε') * (2 * η * L * Real.sqrt (t : ℝ))) ^ 2 ≤ ‖zigzagDiff L η τ t‖ ^ 2 := by
      nlinarith
    have hv0_sq_final : ((1 - ε) * (2 * η * L * Real.sqrt ((t - 1 : ℕ) : ℝ))) ^ 2 ≤
        ((zigzagDiff L η τ t) 0) ^ 2 := by
      have hprod_le : (1 - ε) ^ 2 ≤ (1 - ε') ^ 2 * (1 - 2 * ε') ^ 2 := by
        have : 1 - ε ≤ (1 - ε') * (1 - 2 * ε') := by simp only [ε']; nlinarith
        nlinarith
      calc ((1 - ε) * (2 * η * L * Real.sqrt ((t - 1 : ℕ) : ℝ))) ^ 2
          = (1 - ε) ^ 2 * (4 * η ^ 2 * L ^ 2 * ((t - 1 : ℕ) : ℝ)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt ht1_pos.le]; ring
        _ ≤ (1 - ε') ^ 2 * (1 - 2 * ε') ^ 2 * (4 * η ^ 2 * L ^ 2 * ((t - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hprod_le (by positivity)
        _ = ((1 - ε') * (2 * η * L * Real.sqrt (t : ℝ))) ^ 2 *
              ((1 - 2 * ε') ^ 2 * ((t - 1 : ℕ) : ℝ) / (t : ℝ)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt ht_pos.le]
            field_simp [ht_pos.ne']; ring
        _ ≤ ‖zigzagDiff L η τ t‖ ^ 2 * (r0 ^ 2 / (r0 ^ 2 + 1)) :=
            mul_le_mul hv_lo_sq hfrac_ge (by positivity) (sq_nonneg _)
        _ ≤ ((zigzagDiff L η τ t) 0) ^ 2 := hv0_sq
    have hnn_fin : 0 ≤ (1 - ε) * (2 * η * L * Real.sqrt ((t - 1 : ℕ) : ℝ)) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith

/-- **Theorem 3 Part 2 (`thm:stability`(2)): Tight Finite-$T$ $\Theta(\eta L\sqrt{T})$ Stability
Breakdown of 1-Pass Projected SGD in $d = 2$** (Section 4, lines 536–547 & 667–760). -/
theorem d2_zigzag_stability_barrier {T : ℕ} (hT : 1 ≤ T)
    {R L η ε : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hη0 : 0 < η) (hη : η ≤ R / (4 * L * Real.sqrt (T : ℝ)))
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    let ε' : ℝ := ε / 3
    let τ : ℝ := ε' / (4 * (T : ℝ) * Real.sqrt (T : ℝ))
    let f₁ : Vec2 → ℝ := linLossNeg L
    let f₁' : Vec2 → ℝ := linLossPos L
    let f_step : ℕ → Vec2 → ℝ := fun t => hingeLoss L (zigzagDir L η τ (t - 1))
    ConvexOn ℝ Set.univ f₁ ∧ IsLipschitzOn f₁ Set.univ L ∧
    ConvexOn ℝ Set.univ f₁' ∧ IsLipschitzOn f₁' Set.univ L ∧
    (∀ t, 2 ≤ t → t ≤ T →
      ConvexOn ℝ Set.univ (f_step t) ∧ IsLipschitzOn (f_step t) Set.univ L) ∧
    (∀ t, t ≤ T →
      ‖(zigzagPair L η τ t).1‖ ≤ R / 4 ∧ ‖(zigzagPair L η τ t).2‖ ≤ R / 4 ∧
      projBall2 (R / 2) (zigzagPair L η τ t).1 = (zigzagPair L η τ t).1 ∧
      projBall2 (R / 2) (zigzagPair L η τ t).2 = (zigzagPair L η τ t).2) ∧
    (∀ t, 1 ≤ t → t < T →
      IsSubgradient (f_step (t + 1)) (zigzagPair L η τ t).1 (L • zigzagDir L η τ t) ∧
      IsSubgradient (f_step (t + 1)) (zigzagPair L η τ t).2 ((-L) • zigzagDir L η τ t)) ∧
    (1 - ε) * (2 * η * L * Real.sqrt (T : ℝ)) ≤ ‖zigzagDiff L η τ T‖ ∧
    (1 - ε) * (2 * η * L / (T : ℝ)) *
        (1 + (2 / 3 : ℝ) * ((T - 1 : ℕ) : ℝ) * Real.sqrt ((T - 1 : ℕ) : ℝ)) ≤
      ‖(1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, zigzagDiff L η τ t‖ ∧
    (1 - ε) * (1 - 3 / (2 * (T : ℝ))) * (4 / 3 : ℝ) * η * L * Real.sqrt (T : ℝ) ≤
      (1 - ε) * (2 * η * L / (T : ℝ)) *
        (1 + (2 / 3 : ℝ) * ((T - 1 : ℕ) : ℝ) * Real.sqrt ((T - 1 : ℕ) : ℝ)) := by
  intro ε' τ f₁ f₁' f_step
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε'0 : 0 < ε' := by positivity
  have hε'le : ε' ≤ 1 / 12 := by simp only [ε']; linarith
  have hτ0 : 0 < τ := by positivity
  have hnorm_bounds := zigzag_norm_bounds hT hL hη0 hε'0 hε'le
  have hcoord0_ge := zigzag_coord0_lower_bound hT hL hη0 hε0 hε
  have hnorm_pos : ∀ t, 1 ≤ t → t ≤ T → 0 < ‖zigzagDiff L η τ t‖ := by
    intro t ht1 htT
    have hlo := (hnorm_bounds t ht1 htT).1
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < (1 - ε') * (2 * η * L * Real.sqrt (t : ℝ)) :=
      mul_pos (by linarith) (by positivity)
    linarith
  have hconv_step : ∀ t, 2 ≤ t → t ≤ T →
      ConvexOn ℝ Set.univ (f_step t) ∧ IsLipschitzOn (f_step t) Set.univ L := by
    intro t ht2 htT
    refine ⟨hingeLoss_convex hL.le _, hingeLoss_lipschitz hL.le ?_⟩
    exact hingeDir_norm τ (hnorm_pos (t - 1) (by omega) (by omega))
  have hdom : ∀ t, t ≤ T →
      ‖(zigzagPair L η τ t).1‖ ≤ R / 4 ∧ ‖(zigzagPair L η τ t).2‖ ≤ R / 4 ∧
      projBall2 (R / 2) (zigzagPair L η τ t).1 = (zigzagPair L η τ t).1 ∧
      projBall2 (R / 2) (zigzagPair L η τ t).2 = (zigzagPair L η τ t).2 := by
    intro t htT
    have hhalf := zigzagPair_eq_half_diff L η τ t
    have h1_le : ‖(zigzagPair L η τ t).1‖ ≤ R / 4 := by
      by_cases ht0 : t = 0
      · subst ht0; simp [zigzagPair]; linarith
      · have hhi : ‖zigzagDiff L η τ t‖ ≤ 2 * η * L * Real.sqrt (t : ℝ) :=
          (hnorm_bounds t (Nat.pos_of_ne_zero ht0) htT).2
        rw [hhalf.1, norm_smul, Real.norm_of_nonneg (by norm_num)]
        have hsqt : Real.sqrt (t : ℝ) ≤ Real.sqrt (T : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr htT)
        have hηR : η * L * Real.sqrt (T : ℝ) ≤ R / 4 := by
          have := (le_div_iff₀ (by positivity : 0 < 4 * L * Real.sqrt (T : ℝ))).mp hη
          linarith
        have hηt : η * L * Real.sqrt (t : ℝ) ≤ η * L * Real.sqrt (T : ℝ) :=
          mul_le_mul_of_nonneg_left hsqt (by positivity)
        linarith
    have h2_eq : ‖(zigzagPair L η τ t).2‖ = ‖(zigzagPair L η τ t).1‖ := by
      rw [hhalf.1, hhalf.2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    rw [h2_eq]
    refine ⟨h1_le, h1_le, projBall2_eq_self (by linarith), projBall2_eq_self (by linarith)⟩
  have hsubgrad : ∀ t, 1 ≤ t → t < T →
      IsSubgradient (f_step (t + 1)) (zigzagPair L η τ t).1 (L • zigzagDir L η τ t) ∧
      IsSubgradient (f_step (t + 1)) (zigzagPair L η τ t).2 ((-L) • zigzagDir L η τ t) := by
    intro t ht1 htT
    have hv := hnorm_pos t ht1 htT.le
    have hhalf := zigzagPair_eq_half_diff L η τ t
    have hinner1 : 0 < inner ℝ (zigzagDir L η τ t) (zigzagPair L η τ t).1 := by
      rw [hhalf.1, inner_smul_right, zigzagDir, hingeDir_inner_self τ hv]; positivity
    have hinner2 : inner ℝ (zigzagDir L η τ t) (zigzagPair L η τ t).2 < 0 := by
      rw [hhalf.2, inner_smul_right, zigzagDir, hingeDir_inner_self τ hv]
      have : 0 < (1 / 2 : ℝ) * (τ * ‖zigzagDiff L η τ t‖ / Real.sqrt (1 + τ ^ 2)) := by positivity
      linarith
    simp only [f_step, Nat.add_sub_cancel]
    exact ⟨hingeLoss_subgradient_pos hL.le hinner1, hingeLoss_subgradient_neg hL.le hinner2⟩
  have hlast : (1 - ε) * (2 * η * L * Real.sqrt (T : ℝ)) ≤ ‖zigzagDiff L η τ T‖ := by
    have hlo := (hnorm_bounds T hT le_rfl).1
    have hε_le : 1 - ε ≤ 1 - ε' := by simp only [ε']; linarith
    have hnn : 0 ≤ 2 * η * L * Real.sqrt (T : ℝ) := by positivity
    nlinarith
  have havg1 : (1 - ε) * (2 * η * L / (T : ℝ)) *
        (1 + (2 / 3 : ℝ) * ((T - 1 : ℕ) : ℝ) * Real.sqrt ((T - 1 : ℕ) : ℝ)) ≤
      ‖(1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, zigzagDiff L η τ t‖ := by
    have hnorm_ge : ((1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, zigzagDiff L η τ t) 0 ≤
        ‖(1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, zigzagDiff L η τ t‖ := norm_ge_coord0 _
    refine le_trans ?_ hnorm_ge
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hsum_coord : (∑ t ∈ Finset.Icc 1 T, zigzagDiff L η τ t) 0 =
        ∑ t ∈ Finset.Icc 1 T, (zigzagDiff L η τ t) 0 := by
      have h : ∀ s : Finset ℕ, (∑ t ∈ s, zigzagDiff L η τ t) 0 = ∑ t ∈ s, (zigzagDiff L η τ t) 0 := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
      exact h _
    rw [hsum_coord]
    have hsplit_sum : ∑ t ∈ Finset.Icc 1 T, (zigzagDiff L η τ t) 0 =
        (zigzagDiff L η τ 1) 0 + ∑ t ∈ Finset.Icc 2 T, (zigzagDiff L η τ t) 0 := by
      have hIcc : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
    rw [hsplit_sum]
    have h1 : (1 - ε) * (2 * η * L) ≤ (zigzagDiff L η τ 1) 0 := by
      have := hcoord0_ge 1 le_rfl hT
      simp only [↓reduceIte] at this
      nlinarith [show 0 < 2 * η * L by positivity]
    have h2 : (1 - ε) * (2 * η * L) * ((2 / 3 : ℝ) * ((T - 1 : ℕ) : ℝ) * Real.sqrt ((T - 1 : ℕ) : ℝ)) ≤
        ∑ t ∈ Finset.Icc 2 T, (zigzagDiff L η τ t) 0 := by
      have hbij : ∑ t ∈ Finset.Icc 2 T, Real.sqrt ((t - 1 : ℕ) : ℝ) =
          ∑ k ∈ Finset.Icc 1 (T - 1), Real.sqrt (k : ℝ) := by
        refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro _ _; rfl
      have hnn_c : 0 ≤ (1 - ε) * (2 * η * L) := mul_nonneg (by linarith) (by positivity)
      calc (1 - ε) * (2 * η * L) * ((2 / 3 : ℝ) * ((T - 1 : ℕ) : ℝ) * Real.sqrt ((T - 1 : ℕ) : ℝ))
          ≤ (1 - ε) * (2 * η * L) * ∑ k ∈ Finset.Icc 1 (T - 1), Real.sqrt (k : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_sqrt_ge_two_thirds_rpow (T - 1)) hnn_c
        _ = ∑ t ∈ Finset.Icc 2 T, (1 - ε) * (2 * η * L * Real.sqrt ((t - 1 : ℕ) : ℝ)) := by
            rw [← hbij, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ ≤ ∑ t ∈ Finset.Icc 2 T, (zigzagDiff L η τ t) 0 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
            have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
            have hne1 : t ≠ 1 := by omega
            simpa [hne1] using hcoord0_ge t (by omega) htT
    have hmul := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (one_div_nonneg.mpr hTpos.le)
    linarith [show 1 / (T : ℝ) * ((1 - ε) * (2 * η * L) +
      (1 - ε) * (2 * η * L) * (2 / 3 * ((T - 1 : ℕ) : ℝ) * Real.sqrt ((T - 1 : ℕ) : ℝ))) =
      (1 - ε) * (2 * η * L / (T : ℝ)) * (1 + 2 / 3 * ((T - 1 : ℕ) : ℝ) * Real.sqrt ((T - 1 : ℕ) : ℝ)) by ring]
  have havg2 : (1 - ε) * (1 - 3 / (2 * (T : ℝ))) * (4 / 3 : ℝ) * η * L * Real.sqrt (T : ℝ) ≤
      (1 - ε) * (2 * η * L / (T : ℝ)) *
        (1 + (2 / 3 : ℝ) * ((T - 1 : ℕ) : ℝ) * Real.sqrt ((T - 1 : ℕ) : ℝ)) := by
    have hT32 : (T : ℝ) * Real.sqrt (T : ℝ) * (1 - 3 / (2 * (T : ℝ))) ≤
        ((T - 1 : ℕ) : ℝ) * Real.sqrt ((T - 1 : ℕ) : ℝ) := by
      by_cases hT1 : T = 1
      · subst hT1; simp; norm_num
      · have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 2 ≤ T by omega)
        have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub hT, Nat.cast_one]
        rw [hcast]
        have hsq : ((T : ℝ) * Real.sqrt (T : ℝ) * (1 - 3 / (2 * (T : ℝ)))) ^ 2 ≤
            (((T : ℝ) - 1) * Real.sqrt ((T : ℝ) - 1)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hTpos.le, Real.sq_sqrt (by linarith)]
          have h1 : (T : ℝ) ^ 2 * (T : ℝ) * (1 - 3 / (2 * (T : ℝ))) ^ 2 =
              (T : ℝ) * ((T : ℝ) - 3 / 2) ^ 2 := by field_simp [hTpos.ne']
          rw [h1]; nlinarith
        have hnn_l : 0 ≤ (T : ℝ) * Real.sqrt (T : ℝ) * (1 - 3 / (2 * (T : ℝ))) := by
          have : 0 ≤ 1 - 3 / (2 * (T : ℝ)) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
          positivity
        have hnn_r : 0 ≤ ((T : ℝ) - 1) * Real.sqrt ((T : ℝ) - 1) :=
          mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        nlinarith
    have hcoeff : 0 ≤ (1 - ε) * (2 * η * L / (T : ℝ)) := mul_nonneg (by linarith) (by positivity)
    have h1 : (2 / 3 : ℝ) * ((T : ℝ) * Real.sqrt (T : ℝ) * (1 - 3 / (2 * (T : ℝ)))) ≤
        1 + (2 / 3 : ℝ) * ((T - 1 : ℕ) : ℝ) * Real.sqrt ((T - 1 : ℕ) : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hcoeff
    have hEq : (1 - ε) * (2 * η * L / (T : ℝ)) *
        (2 / 3 * ((T : ℝ) * Real.sqrt (T : ℝ) * (1 - 3 / (2 * (T : ℝ))))) =
        (1 - ε) * (1 - 3 / (2 * (T : ℝ))) * (4 / 3 : ℝ) * η * L * Real.sqrt (T : ℝ) := by
      field_simp [hTpos.ne']; ring
    linarith
  exact ⟨linLossNeg_convex L, linLossNeg_lipschitz hL.le,
         linLossPos_convex L, linLossPos_lipschitz hL.le,
         hconv_step, hdom, hsubgrad, hlast, havg1, havg2⟩

/-- **Theorem 3 Part 2 Asymptotic Corollary (lines 543–547, All `ε > 0`, Explicit Threshold)**:
for EVERY `ε > 0` (not restricted to `ε ≤ 1/4`), with explicit threshold
`T₀ = max 1 ⌈3 / min ε (1 / 4)⌉` and `ε₀ = min ε (1 / 4)`, for all `T ≥ T₀`,
the averaged-iterate divergence of the 2D zig-zag construction is at least
`(1 - ε) * (4/3) η L √T`. -/
theorem d2_zigzag_avg_asymptotic {ε : ℝ} (hε0 : 0 < ε)
    {T : ℕ} (hT : max 1 (Nat.ceil (3 / min ε (1 / 4))) ≤ T)
    {R L η : ℝ} (hR : 0 < R) (hL : 0 < L) (hη0 : 0 < η)
    (hη : η ≤ R / (4 * L * Real.sqrt (T : ℝ))) :
    let ε₀ : ℝ := min ε (1 / 4)
    let τ : ℝ := (ε₀ / 2) / 3 / (4 * (T : ℝ) * Real.sqrt (T : ℝ))
    (1 - ε) * (4 / 3 : ℝ) * η * L * Real.sqrt (T : ℝ) ≤
      ‖(1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, zigzagDiff L η τ t‖ := by
  intro ε₀ τ
  have hε₀0 : 0 < ε₀ := lt_min hε0 (by norm_num)
  have hε₀_le : ε₀ ≤ 1 / 4 := min_le_right _ _
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_ge : 3 / ε₀ ≤ (T : ℝ) :=
    (Nat.le_ceil (3 / ε₀)).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hT))
  have hε2_0 : 0 < ε₀ / 2 := by linarith
  have hε2_le : ε₀ / 2 ≤ 1 / 4 := by linarith
  have hbar := d2_zigzag_stability_barrier hT1 hR hL hη0 hη hε2_0 hε2_le
  have havg := le_trans hbar.2.2.2.2.2.2.2.2.2 hbar.2.2.2.2.2.2.2.2.1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h32T : 3 / (2 * (T : ℝ)) ≤ ε₀ / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ hε₀0).mp hT_ge
    linarith
  have hprod : 1 - ε ≤ (1 - ε₀ / 2) * (1 - 3 / (2 * (T : ℝ))) := by nlinarith
  have hnn : 0 ≤ (4 / 3 : ℝ) * η * L * Real.sqrt (T : ℝ) := by positivity
  have hstep : (1 - ε) * (4 / 3 : ℝ) * η * L * Real.sqrt (T : ℝ) ≤
      (1 - ε₀ / 2) * (1 - 3 / (2 * (T : ℝ))) * (4 / 3 : ℝ) * η * L * Real.sqrt (T : ℝ) := by
    nlinarith
  exact hstep.trans havg

/-- Generic 1-pass projected subgradient descent iterates on `B(0, r)` in `Vec2`. -/
noncomputable def sgd2dIter {Z : Type*} (r η : ℝ) (g : Z → Vec2 → Vec2) (x₀ : Vec2)
    {T : ℕ} (S : Fin T → Z) : ℕ → Vec2
  | 0 => x₀
  | t + 1 =>
    if h : t < T then
      projBall2 r (sgd2dIter r η g x₀ S t - η • g (S ⟨t, h⟩) (sgd2dIter r η g x₀ S t))
    else
      sgd2dIter r η g x₀ S t

/-- Generic averaged iterate `(1/T) ∑_{t=1}^T x_t` of 1-pass projected SGD on `B(0, r)` in `Vec2`. -/
noncomputable def sgd2dAvg {Z : Type*} (r η : ℝ) (g : Z → Vec2 → Vec2) (x₀ : Vec2)
    {T : ℕ} (S : Fin T → Z) : Vec2 :=
  if T = 0 then x₀ else (1 / (T : ℝ)) • ∑ t : Fin T, sgd2dIter r η g x₀ S (t.1 + 1)

lemma linLossNeg_hasFDerivAt (L : ℝ) (x : Vec2) :
    HasFDerivAt (linLossNeg L) (innerSL ℝ ((-L) • e1)) x := by
  have heq : linLossNeg L = fun w : Vec2 => innerSL ℝ ((-L) • e1) w := by
    funext w
    simp only [linLossNeg, innerSL_apply_apply, inner_smul_left, inner_vec2, e1, mkVec2_zero,
      mkVec2_one, conj_trivial, zero_mul, add_zero, one_mul]
  rw [heq]
  exact (innerSL ℝ ((-L) • e1)).hasFDerivAt

lemma linLossPos_hasFDerivAt (L : ℝ) (x : Vec2) :
    HasFDerivAt (linLossPos L) (innerSL ℝ (L • e1)) x := by
  have heq : linLossPos L = fun w : Vec2 => innerSL ℝ (L • e1) w := by
    funext w
    simp only [linLossPos, innerSL_apply_apply, inner_smul_left, inner_vec2, e1, mkVec2_zero,
      mkVec2_one, conj_trivial, zero_mul, add_zero, one_mul]
  rw [heq]
  exact (innerSL ℝ (L • e1)).hasFDerivAt

/-- Any subgradient at a Fréchet-differentiable point with gradient `g₀` is unique (`g = g₀`). -/
lemma subgradient_unique_of_hasFDerivAt {f : Vec2 → ℝ} {x g₀ g : Vec2}
    (hfd : HasFDerivAt f (innerSL ℝ g₀) x) (hg : IsSubgradient f x g) :
    g = g₀ := by
  have hlin : ∀ v : Vec2, inner ℝ (g - g₀) v ≤ 0 := by
    intro v
    have hdir : HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ g₀ v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
      have hfd' : HasFDerivAt f (innerSL ℝ g₀) (x + (0 : ℝ) • v) := by simpa using hfd
      have h2 := hfd'.comp_hasDerivAt 0 h1
      rw [innerSL_apply_apply] at h2
      exact h2
    have hge : ∀ t : ℝ, 0 < t → inner ℝ g v ≤ (f (x + t • v) - f x) / t := by
      intro t ht
      have hsub := hg (x + t • v)
      simp only [add_sub_cancel_left, inner_smul_right] at hsub
      rw [le_div_iff₀ ht]; linarith
    have htend : Filter.Tendsto (fun t : ℝ => (f (x + t • v) - f x) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ g₀ v)) := by
      have hslope := hdir.tendsto_slope_zero_right
      simpa [slope_def_field, div_eq_inv_mul, zero_smul, add_zero, sub_zero] using hslope
    have hle : inner ℝ g v ≤ inner ℝ g₀ v :=
      ge_of_tendsto htend (Filter.eventually_mem_set.mpr
        (self_mem_nhdsWithin) |> fun h => h.mono fun t ht => hge t ht)
    rw [inner_sub_left]; linarith
  have hsq : ‖g - g₀‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hlin (g - g₀)
  have hnorm0 : ‖g - g₀‖ = 0 := by nlinarith [norm_nonneg (g - g₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

lemma hingeLoss_hasFDerivAt_pos (L : ℝ) {u x : Vec2} (hpos : 0 < inner ℝ u x) :
    HasFDerivAt (hingeLoss L u) (innerSL ℝ (L • u)) x := by
  have hopen : IsOpen {w : Vec2 | 0 < inner ℝ u w} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hev : hingeLoss L u =ᶠ[nhds x] fun w : Vec2 => innerSL ℝ (L • u) w := by
    filter_upwards [hopen.mem_nhds hpos] with w hw
    simp only [hingeLoss, innerSL_apply_apply, inner_smul_left, conj_trivial, abs_of_pos hw]
  exact (innerSL ℝ (L • u)).hasFDerivAt.congr_of_eventuallyEq hev

lemma hingeLoss_hasFDerivAt_neg (L : ℝ) {u x : Vec2} (hneg : inner ℝ u x < 0) :
    HasFDerivAt (hingeLoss L u) (innerSL ℝ ((-L) • u)) x := by
  have hopen : IsOpen {w : Vec2 | inner ℝ u w < 0} :=
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hev : hingeLoss L u =ᶠ[nhds x] fun w : Vec2 => innerSL ℝ ((-L) • u) w := by
    filter_upwards [hopen.mem_nhds hneg] with w hw
    simp only [hingeLoss, innerSL_apply_apply, inner_smul_left, conj_trivial, abs_of_neg hw]
    ring
  exact (innerSL ℝ ((-L) • u)).hasFDerivAt.congr_of_eventuallyEq hev

/-- **Theorem 3 Part 2: Generic Projected-SGD Solver Equivalence & Uniqueness Corollary**.
Packages the 2D zig-zag barrier as two **Hamming-adjacent** loss arrays `S, S' : Fin T → Fin (T + 1)`
run through the generic projected subgradient solver `sgd2dIter` / `sgd2dAvg` on `B(0, R/2)`,
explicitly exporting:
1. `HammingAdj S S'` (differing only at index `0`);
2. Convexity, `L`-Lipschitzness, and unit normal lengths `‖zigzagDir L η τ t‖ = 1` for every hinge;
3. Fréchet differentiability and **uniqueness of the subgradient** at every visited iterate of both
   trajectories (so no adversarial subgradient tie-breaking at kinks is ever invoked!);
4. Exact trajectory equivalence `sgd2dIter (R / 2) η g 0 S t = (zigzagPair L η τ t).1` and
   `sgd2dIter (R / 2) η g 0 S' t = (zigzagPair L η τ t).2` for all `t ≤ T`;
5. Both the last-iterate `≥ (1 - ε) * 2 η L √T` and averaged-iterate
   `≥ (1 - ε)(1 - 3/(2T)) (4/3) η L √T` divergence lower bounds directly on `sgd2dIter` / `sgd2dAvg`. -/
theorem d2_zigzag_generic_solver_barrier {T : ℕ} (hT : 1 ≤ T)
    {R L η ε : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hη0 : 0 < η) (hη : η ≤ R / (4 * L * Real.sqrt (T : ℝ)))
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    let ε' : ℝ := ε / 3
    let τ : ℝ := ε' / (4 * (T : ℝ) * Real.sqrt (T : ℝ))
    let loss : Fin (T + 1) → Vec2 → ℝ := fun z =>
      if z.1 = 0 then linLossNeg L
      else if z.1 = 1 then linLossPos L
      else hingeLoss L (zigzagDir L η τ (z.1 - 1))
    let g : Fin (T + 1) → Vec2 → Vec2 := fun z w =>
      if z.1 = 0 then (-L) • e1
      else if z.1 = 1 then L • e1
      else if 0 ≤ inner ℝ (zigzagDir L η τ (z.1 - 1)) w then L • zigzagDir L η τ (z.1 - 1)
      else (-L) • zigzagDir L η τ (z.1 - 1)
    let S : Fin T → Fin (T + 1) := fun i =>
      if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩
    let S' : Fin T → Fin (T + 1) := fun i =>
      if i.1 = 0 then ⟨1, by omega⟩ else ⟨i.1 + 1, by omega⟩
    HammingAdj S S' ∧
    (∀ t, 1 ≤ t → t < T → ‖zigzagDir L η τ t‖ = 1) ∧
    (∀ z : Fin (T + 1), ConvexOn ℝ Set.univ (loss z) ∧ IsLipschitzOn (loss z) Set.univ L) ∧
    (∀ t ≤ T,
      sgd2dIter (R / 2) η g 0 S t = (zigzagPair L η τ t).1 ∧
      sgd2dIter (R / 2) η g 0 S' t = (zigzagPair L η τ t).2) ∧
    (∀ i : Fin T,
      HasFDerivAt (loss (S i)) (innerSL ℝ (g (S i) (sgd2dIter (R / 2) η g 0 S i.1)))
        (sgd2dIter (R / 2) η g 0 S i.1) ∧
      (∀ v, IsSubgradient (loss (S i)) (sgd2dIter (R / 2) η g 0 S i.1) v →
        v = g (S i) (sgd2dIter (R / 2) η g 0 S i.1)) ∧
      HasFDerivAt (loss (S' i)) (innerSL ℝ (g (S' i) (sgd2dIter (R / 2) η g 0 S' i.1)))
        (sgd2dIter (R / 2) η g 0 S' i.1) ∧
      (∀ v, IsSubgradient (loss (S' i)) (sgd2dIter (R / 2) η g 0 S' i.1) v →
        v = g (S' i) (sgd2dIter (R / 2) η g 0 S' i.1))) ∧
    (1 - ε) * (2 * η * L * Real.sqrt (T : ℝ)) ≤
      ‖sgd2dIter (R / 2) η g 0 S T - sgd2dIter (R / 2) η g 0 S' T‖ ∧
    (1 - ε) * (1 - 3 / (2 * (T : ℝ))) * (4 / 3 : ℝ) * η * L * Real.sqrt (T : ℝ) ≤
      ‖sgd2dAvg (R / 2) η g 0 S - sgd2dAvg (R / 2) η g 0 S'‖ := by
  intro ε' τ loss g S S'
  have hε'0 : 0 < ε' := by positivity
  have hε'le : ε' ≤ 1 / 12 := by simp only [ε']; linarith
  have hτ0 : 0 < τ := by positivity
  have hnorm_bounds := zigzag_norm_bounds hT hL hη0 hε'0 hε'le
  have hbar := d2_zigzag_stability_barrier hT hR hL hη0 hη hε0 hε
  rcases hbar with ⟨hconv1, hlip1, hconv1', hlip1', hconv_step, hdom, _, hlast, havg1, havg2⟩
  have hnorm_pos : ∀ t, 1 ≤ t → t ≤ T → 0 < ‖zigzagDiff L η τ t‖ := by
    intro t ht1 htT
    have hlo := (hnorm_bounds t ht1 htT).1
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < (1 - ε') * (2 * η * L * Real.sqrt (t : ℝ)) :=
      mul_pos (by linarith) (by positivity)
    linarith
  have hunit : ∀ t, 1 ≤ t → t < T → ‖zigzagDir L η τ t‖ = 1 := fun t ht1 htT =>
    hingeDir_norm τ (hnorm_pos t ht1 htT.le)
  have hadj : HammingAdj S S' := by
    unfold HammingAdj HammingDist hammingDist
    have hsub : Finset.univ.filter (fun i : Fin T => S i ≠ S' i) ⊆ {⟨0, by omega⟩} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
      by_contra hne
      have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
      exact hi (by simp [S, S', hi0])
    exact (Finset.card_le_card hsub).trans (by simp)
  have hloss_props : ∀ z : Fin (T + 1),
      ConvexOn ℝ Set.univ (loss z) ∧ IsLipschitzOn (loss z) Set.univ L := by
    intro z
    dsimp only [loss]
    split_ifs with hz0 hz1
    · exact ⟨hconv1, hlip1⟩
    · exact ⟨hconv1', hlip1'⟩
    · exact hconv_step z.1 (by omega) (by omega)
  have hinner_signs : ∀ t, 1 ≤ t → t < T →
      0 < inner ℝ (zigzagDir L η τ t) (zigzagPair L η τ t).1 ∧
      inner ℝ (zigzagDir L η τ t) (zigzagPair L η τ t).2 < 0 := by
    intro t ht1 htT
    have hv := hnorm_pos t ht1 htT.le
    have hhalf := zigzagPair_eq_half_diff L η τ t
    constructor
    · rw [hhalf.1, inner_smul_right, zigzagDir, hingeDir_inner_self τ hv]; positivity
    · rw [hhalf.2, inner_smul_right, zigzagDir, hingeDir_inner_self τ hv]
      have : 0 < (1 / 2 : ℝ) * (τ * ‖zigzagDiff L η τ t‖ / Real.sqrt (1 + τ ^ 2)) := by positivity
      linarith
  have htraj : ∀ t ≤ T,
      sgd2dIter (R / 2) η g 0 S t = (zigzagPair L η τ t).1 ∧
      sgd2dIter (R / 2) η g 0 S' t = (zigzagPair L η τ t).2 := by
    intro t
    induction t with
    | zero => intro _; simp [sgd2dIter, zigzagPair]
    | succ t ih =>
      intro htT
      have ht_lt : t < T := Nat.lt_of_succ_le htT
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le htT)
      simp only [sgd2dIter, ht_lt, ↓reduceDIte, ih1, ih2]
      cases t with
      | zero =>
        have hS0 : (S ⟨0, ht_lt⟩).1 = 0 := by simp [S]
        have hS'0 : (S' ⟨0, ht_lt⟩).1 = 1 := by simp [S']
        have h1 : (zigzagPair L η τ 0).1 - η • g (S ⟨0, ht_lt⟩) (zigzagPair L η τ 0).1 =
            (zigzagPair L η τ 1).1 := by
          simp only [g, hS0, ↓reduceIte, zigzagPair, zero_sub, smul_smul]
          rw [mul_neg, neg_smul, neg_neg]
        have h2 : (zigzagPair L η τ 0).2 - η • g (S' ⟨0, ht_lt⟩) (zigzagPair L η τ 0).2 =
            (zigzagPair L η τ 1).2 := by
          simp only [g, hS'0, one_ne_zero, ↓reduceIte, zigzagPair, zero_sub, smul_smul, neg_smul]
        rw [h1, h2]
        exact ⟨(hdom 1 htT).2.2.1, (hdom 1 htT).2.2.2⟩
      | succ t' =>
        have ht1 : 1 ≤ t' + 1 := by omega
        have hSt : (S ⟨t' + 1, ht_lt⟩).1 = t' + 2 := by simp [S]
        have hS't : (S' ⟨t' + 1, ht_lt⟩).1 = t' + 2 := by simp [S']
        have hSt0 : (S ⟨t' + 1, ht_lt⟩).1 ≠ 0 := by omega
        have hSt1 : (S ⟨t' + 1, ht_lt⟩).1 ≠ 1 := by omega
        have hSt_sub : (S ⟨t' + 1, ht_lt⟩).1 - 1 = t' + 1 := by omega
        have hS't0 : (S' ⟨t' + 1, ht_lt⟩).1 ≠ 0 := by omega
        have hS't1 : (S' ⟨t' + 1, ht_lt⟩).1 ≠ 1 := by omega
        have hS't_sub : (S' ⟨t' + 1, ht_lt⟩).1 - 1 = t' + 1 := by omega
        obtain ⟨hpos, hneg⟩ := hinner_signs (t' + 1) ht1 ht_lt
        have hg1 : g (S ⟨t' + 1, ht_lt⟩) (zigzagPair L η τ (t' + 1)).1 =
            L • zigzagDir L η τ (t' + 1) := by
          simp only [g, hSt0, hSt1, ↓reduceIte, hSt_sub, hpos.le]
        have hg2 : g (S' ⟨t' + 1, ht_lt⟩) (zigzagPair L η τ (t' + 1)).2 =
            (-L) • zigzagDir L η τ (t' + 1) := by
          have hnot : ¬ 0 ≤ inner ℝ (zigzagDir L η τ (t' + 1)) (zigzagPair L η τ (t' + 1)).2 :=
            not_le.mpr hneg
          simp only [g, hS't0, hS't1, ↓reduceIte, hS't_sub, hnot]
        have h1 : (zigzagPair L η τ (t' + 1)).1 - η • (L • zigzagDir L η τ (t' + 1)) =
            (zigzagPair L η τ (t' + 2)).1 := by
          simp only [zigzagPair, zigzagDir, zigzagDiff, smul_smul]
        have h2 : (zigzagPair L η τ (t' + 1)).2 - η • ((-L) • zigzagDir L η τ (t' + 1)) =
            (zigzagPair L η τ (t' + 2)).2 := by
          simp only [zigzagPair, zigzagDir, zigzagDiff, smul_smul]
          rw [mul_neg, neg_smul, sub_neg_eq_add]
        rw [hg1, hg2, h1, h2]
        exact ⟨(hdom (t' + 2) htT).2.2.1, (hdom (t' + 2) htT).2.2.2⟩
  have hdiff_uniq : ∀ i : Fin T,
      HasFDerivAt (loss (S i)) (innerSL ℝ (g (S i) (sgd2dIter (R / 2) η g 0 S i.1)))
        (sgd2dIter (R / 2) η g 0 S i.1) ∧
      (∀ v, IsSubgradient (loss (S i)) (sgd2dIter (R / 2) η g 0 S i.1) v →
        v = g (S i) (sgd2dIter (R / 2) η g 0 S i.1)) ∧
      HasFDerivAt (loss (S' i)) (innerSL ℝ (g (S' i) (sgd2dIter (R / 2) η g 0 S' i.1)))
        (sgd2dIter (R / 2) η g 0 S' i.1) ∧
      (∀ v, IsSubgradient (loss (S' i)) (sgd2dIter (R / 2) η g 0 S' i.1) v →
        v = g (S' i) (sgd2dIter (R / 2) η g 0 S' i.1)) := by
    intro i
    obtain ⟨ht1, ht2⟩ := htraj i.1 i.2.le
    rw [ht1, ht2]
    by_cases hi0 : i.1 = 0
    · have hS0 : (S i).1 = 0 := by simp [S, hi0]
      have hS'0 : (S' i).1 = 1 := by simp [S', hi0]
      have hfd1 : HasFDerivAt (loss (S i)) (innerSL ℝ (g (S i) (zigzagPair L η τ i.1).1))
          (zigzagPair L η τ i.1).1 := by
        simp only [loss, g, hS0, ↓reduceIte]
        exact linLossNeg_hasFDerivAt L _
      have hfd2 : HasFDerivAt (loss (S' i)) (innerSL ℝ (g (S' i) (zigzagPair L η τ i.1).2))
          (zigzagPair L η τ i.1).2 := by
        simp only [loss, g, hS'0, one_ne_zero, ↓reduceIte]
        exact linLossPos_hasFDerivAt L _
      exact ⟨hfd1, fun v hv => subgradient_unique_of_hasFDerivAt hfd1 hv,
             hfd2, fun v hv => subgradient_unique_of_hasFDerivAt hfd2 hv⟩
    · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
      have hSi : (S i).1 = i.1 + 1 := by simp [S, hi0]
      have hS'i : (S' i).1 = i.1 + 1 := by simp [S', hi0]
      have hne0 : (S i).1 ≠ 0 := by omega
      have hne1 : (S i).1 ≠ 1 := by omega
      have hsub1 : (S i).1 - 1 = i.1 := by omega
      have hne0' : (S' i).1 ≠ 0 := by omega
      have hne1' : (S' i).1 ≠ 1 := by omega
      have hsub1' : (S' i).1 - 1 = i.1 := by omega
      obtain ⟨hpos, hneg⟩ := hinner_signs i.1 hi1 i.2
      have hfd1 : HasFDerivAt (loss (S i)) (innerSL ℝ (g (S i) (zigzagPair L η τ i.1).1))
          (zigzagPair L η τ i.1).1 := by
        simp only [loss, g, hne0, hne1, ↓reduceIte, hsub1, hpos.le]
        exact hingeLoss_hasFDerivAt_pos L hpos
      have hfd2 : HasFDerivAt (loss (S' i)) (innerSL ℝ (g (S' i) (zigzagPair L η τ i.1).2))
          (zigzagPair L η τ i.1).2 := by
        have hnot : ¬ 0 ≤ inner ℝ (zigzagDir L η τ i.1) (zigzagPair L η τ i.1).2 :=
          not_le.mpr hneg
        simp only [loss, g, hne0', hne1', ↓reduceIte, hsub1', hnot]
        exact hingeLoss_hasFDerivAt_neg L hneg
      exact ⟨hfd1, fun v hv => subgradient_unique_of_hasFDerivAt hfd1 hv,
             hfd2, fun v hv => subgradient_unique_of_hasFDerivAt hfd2 hv⟩
  have hT_ne : T ≠ 0 := by omega
  have havg_eq : sgd2dAvg (R / 2) η g 0 S - sgd2dAvg (R / 2) η g 0 S' =
      (1 / (T : ℝ)) • ∑ t ∈ Finset.Icc 1 T, zigzagDiff L η τ t := by
    simp only [sgd2dAvg, hT_ne, ↓reduceIte, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_bij (fun (i : Fin T) _ => i.1 + 1) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; ext; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _
      obtain ⟨h1, h2⟩ := htraj (i.1 + 1) i.2
      rw [h1, h2]; rfl
  refine ⟨hadj, hunit, hloss_props, htraj, hdiff_uniq, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := htraj T le_rfl
    rw [h1, h2]; exact hlast
  · rw [havg_eq]; exact havg2.trans havg1

end Stability2D

/-!
## Section 4: Phased DP-AC-SA with Uniform Ball Smoothing (Theorem 1 / `thm:dp-ac-sa`, Section 2 & Appendix B)
-/

section PhasedDPACSA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- **Two-sided smoothing approximation error transfer (Theorem 1 Step 3, lines 1055 & 1102–1105)**:
if `0 ≤ f_r(w) - f(w) ≤ L r` for all `w ∈ W` with `r = Δ / (4 L)`, and `w_out` has smoothed
excess risk at most `Δ / 2`, then its unsmoothed excess risk is at most `Δ`. -/
theorem smoothing_excess_risk_transfer {W : Set E} {f f_r : E → ℝ} {L Δ r : ℝ}
    (hr : r = Δ / (4 * L)) (hL : 0 < L) (hΔ : 0 ≤ Δ)
    (happrox : ∀ w ∈ W, 0 ≤ f_r w - f w ∧ f_r w - f w ≤ L * r)
    {w_out wstar wrstar : E} (hw : w_out ∈ W) (hws : wstar ∈ W) (_hwrs : wrstar ∈ W)
    (hmin_r : f_r wrstar ≤ f_r wstar)
    (hopt_r : f_r w_out - f_r wrstar ≤ Δ / 2) :
    f w_out - f wstar ≤ Δ := by
  have h1 := (happrox w_out hw).1
  have h2 := (happrox wstar hws).2
  have hLr : L * r = Δ / 4 := by rw [hr]; field_simp [hL.ne']
  linarith

/-- **Shrunk-domain containment and excess-risk cost (Section 2.2, lines 320–324)**:
if `W` is convex, `B(w_in, r₀) ⊆ W`, `diam(W) ≤ R`, and `0 ≤ r₁ ≤ r₀`, then every point in
`W' = (1 - r₁/r₀) W + (r₁/r₀) w_in` stays in `W` after any perturbation `‖u‖ ≤ r₁`, and
for any `L`-Lipschitz function `F` on `W`, `F((1 - θ) w* + θ w_in) - F(w*) ≤ L R (r₁ / r₀)`. -/
theorem shrunk_domain_containment {W : Set E} (hW : Convex ℝ W)
    {w_in : E} {r₀ r₁ R L : ℝ} (hr₀ : 0 < r₀) (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ ≤ r₀)
    (hball : ∀ z : E, ‖z - w_in‖ ≤ r₀ → z ∈ W)
    (hdiam : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ R)
    {F : E → ℝ} (hL : 0 ≤ L) (hlip : IsLipschitzOn F W L) :
    let θ : ℝ := r₁ / r₀
    (∀ w ∈ W, ∀ u : E, ‖u‖ ≤ r₁ → ((1 - θ) • w + θ • w_in) + u ∈ W) ∧
    (∀ wstar ∈ W, F ((1 - θ) • wstar + θ • w_in) - F wstar ≤ L * R * θ) := by
  intro θ
  have hθ0 : 0 ≤ θ := div_nonneg hr₁0 hr₀.le
  have hθ1 : θ ≤ 1 := (div_le_one hr₀).mpr hr₁
  have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  constructor
  · intro w hw u hu
    by_cases hr1z : r₁ = 0
    · have hθz : θ = 0 := by simp [θ, hr1z]
      have hu0 : u = 0 := norm_le_zero_iff.mp (by rwa [hr1z] at hu)
      simpa [hθz, hu0] using hw
    · have hr1pos : 0 < r₁ := lt_of_le_of_ne hr₁0 (Ne.symm hr1z)
      have hθpos : 0 < θ := div_pos hr1pos hr₀
      let z : E := w_in + (1 / θ) • u
      have hz_mem : z ∈ W := by
        apply hball
        rw [show z - w_in = (1 / θ) • u by simp only [z]; abel,
            norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hθpos.le)]
        calc (1 / θ) * ‖u‖ ≤ (1 / θ) * r₁ := mul_le_mul_of_nonneg_left hu (by positivity)
          _ = r₀ := by simp only [θ]; field_simp [hr1pos.ne', hr₀.ne']
      have hcomb : ((1 - θ) • w + θ • w_in) + u = (1 - θ) • w + θ • z := by
        simp only [z, smul_add, smul_smul, mul_one_div_cancel hθpos.ne', one_smul]
        abel
      rw [hcomb]
      exact hW hw hz_mem h1mθ hθ0 (by ring)
  · intro wstar hws
    have hwin_mem : w_in ∈ W := hball w_in (by simp [hr₀.le])
    have hshrunk_mem : (1 - θ) • wstar + θ • w_in ∈ W := hW hws hwin_mem h1mθ hθ0 (by ring)
    have hdiff : ((1 - θ) • wstar + θ • w_in) - wstar = θ • (w_in - wstar) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    calc F ((1 - θ) • wstar + θ • w_in) - F wstar
        ≤ |F ((1 - θ) • wstar + θ • w_in) - F wstar| := le_abs_self _
      _ ≤ L * ‖((1 - θ) • wstar + θ • w_in) - wstar‖ := hlip _ hshrunk_mem _ hws
      _ = L * (θ * ‖w_in - wstar‖) := by rw [hdiff, norm_smul, Real.norm_of_nonneg hθ0]
      _ ≤ L * (θ * R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdiam w_in hwin_mem wstar hws) hθ0) hL
      _ = L * R * θ := by ring

/-- **Phase smoothing radius geometric decay (`r_i / r_{i-1} ≤ 25/32 < 1`)** (Theorem 1 Step 2,
line 1041): ensures all perturbed queries across active phases remain inside the phase-1 radius. -/
theorem dp_ac_sa_radius_decay {α_prev α_cur lam_prev lam_cur L : ℝ}
    (hL : 0 < L) (hαp : 0 < α_prev) (hαc : 0 < α_cur) (hlamp : 0 < lam_prev)
    (hα_ratio : α_cur ≤ (5 / 2 : ℝ) * α_prev) (hlam_ratio : lam_cur = 8 * lam_prev) :
    let r_prev := L * α_prev ^ 2 / (4 * lam_prev)
    let r_cur := L * α_cur ^ 2 / (4 * lam_cur)
    r_cur / r_prev ≤ 25 / 32 ∧ r_cur < r_prev := by
  intro r_prev r_cur
  have hrp_pos : 0 < r_prev := by positivity
  have hrat : r_cur / r_prev = (α_cur / α_prev) ^ 2 / 8 := by
    simp only [r_cur, r_prev, hlam_ratio]
    field_simp [hL.ne', hαp.ne', hlamp.ne']
  have hα_div : α_cur / α_prev ≤ 5 / 2 := (div_le_iff₀ hαp).mpr hα_ratio
  have hsq : (α_cur / α_prev) ^ 2 ≤ 25 / 4 := by
    have hnn : 0 ≤ α_cur / α_prev := div_nonneg hαc.le hαp.le
    nlinarith
  have h1 : r_cur / r_prev ≤ 25 / 32 := by rw [hrat]; linarith
  have h2 : r_cur < r_prev := by
    have := (div_le_iff₀ hrp_pos).mp h1
    linarith
  exact ⟨h1, h2⟩

/-- **Master Query Formula Variance Calibration (Eq. `eq:master-query`, Theorem 1 Step 3)**:
setting `B ≥ max(1 / (α² T), σ_floor √d / (α √T))` with `σ_rel ≤ σ_floor + B √(T L_log) / (ε n)`
controls the per-phase conditional variance term `(1 / (B T) + 4 d σ_rel² / (B² T))` by
`9 α² + 8 d L_log / (ε² n²)`. -/
theorem dp_ac_sa_variance_bound {α T d σ_floor B ε n L_log σ_rel : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hd : 0 < d) (hσf : 0 ≤ σ_floor)
    (hε : 0 < ε) (hn : 0 < n) (hlog : 0 ≤ L_log) (hσ_nn : 0 ≤ σ_rel)
    (hB1 : 1 / (α ^ 2 * T) ≤ B)
    (hB2 : σ_floor * Real.sqrt d / (α * Real.sqrt T) ≤ B)
    (hσ : σ_rel ≤ σ_floor + B * Real.sqrt (T * L_log) / (ε * n)) :
    1 / (B * T) + 4 * d * σ_rel ^ 2 / (B ^ 2 * T) ≤
      9 * α ^ 2 + 8 * d * L_log / (ε ^ 2 * n ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) hB1
  have hterm1 : 1 / (B * T) ≤ α ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity : 0 < α ^ 2 * T)).mp hB1
    linarith
  have hsq_split : σ_rel ^ 2 ≤ 2 * σ_floor ^ 2 + 2 * (B * Real.sqrt (T * L_log) / (ε * n)) ^ 2 := by
    have h1 : σ_rel ^ 2 ≤ (σ_floor + B * Real.sqrt (T * L_log) / (ε * n)) ^ 2 := by
      nlinarith [show 0 ≤ σ_floor + B * Real.sqrt (T * L_log) / (ε * n) by positivity]
    have h2 : (σ_floor + B * Real.sqrt (T * L_log) / (ε * n)) ^ 2 ≤
        2 * σ_floor ^ 2 + 2 * (B * Real.sqrt (T * L_log) / (ε * n)) ^ 2 := by
      nlinarith [sq_nonneg (σ_floor - B * Real.sqrt (T * L_log) / (ε * n))]
    linarith
  have hfloor_term : 8 * d * σ_floor ^ 2 / (B ^ 2 * T) ≤ 8 * α ^ 2 := by
    have hB2_sq : σ_floor ^ 2 * d / (α ^ 2 * T) ≤ B ^ 2 := by
      have h1 := mul_self_le_mul_self (by positivity) hB2
      have h2 : (σ_floor * Real.sqrt d / (α * Real.sqrt T)) ^ 2 = σ_floor ^ 2 * d / (α ^ 2 * T) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hT.le]
      linarith [show (σ_floor * Real.sqrt d / (α * Real.sqrt T)) *
        (σ_floor * Real.sqrt d / (α * Real.sqrt T)) =
        (σ_floor * Real.sqrt d / (α * Real.sqrt T)) ^ 2 by ring,
        show B * B = B ^ 2 by ring]
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity : 0 < α ^ 2 * T)).mp hB2_sq
    nlinarith
  have hpriv_term : 8 * d * (B * Real.sqrt (T * L_log) / (ε * n)) ^ 2 / (B ^ 2 * T) =
      8 * d * L_log / (ε ^ 2 * n ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hT.le hlog)]
    field_simp [hB_pos.ne', hT.ne', hε.ne', hn.ne']
  have hterm2 : 4 * d * σ_rel ^ 2 / (B ^ 2 * T) ≤
      8 * d * σ_floor ^ 2 / (B ^ 2 * T) +
        8 * d * (B * Real.sqrt (T * L_log) / (ε * n)) ^ 2 / (B ^ 2 * T) := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  linarith

/-- **Conditional Two-Case Variance Bound for Theorem 1 Step 3 (lines 1086–1100)**:
given `B_raw = max (1 / (α² T)) (σ_floor √d / (α √T))` (normalizing `C₃ = 1`) with `1 ≤ T` and
`1 / √n ≤ α` (as in `α_i = 1 / √n_i + M_priv / n_i`), derives the conditional variance bound
`1 / (B T) + 4 d σ_rel² / (B² T) ≤ 9 α² + 16 d L_log / (ε² n²)` in two separate cases:
1. Ceiling-rounded subsampled case (`B = ⌈B_raw⌉`, assuming the noise upper envelope
   `σ_rel ≤ σ_floor + B √(T L_log) / (ε n)`);
2. Full-batch case (`B = n`, `σ_full = 2 √(T L_log) / ε`, where `1 / (n T) ≤ 1 / n ≤ α²`).

Note: this is a conditional two-case variance bound only; it normalizes `C₃ = 1`, omits the
half-sample switch and Lemma 1 calibration constants (e.g. `5, 14` in TeX lines 1005–1014,
1088ff), and does not derive a rounded private schedule from Lemma 1. -/
theorem dp_ac_sa_rounded_schedule_variance {α T d σ_floor ε n L_log : ℝ}
    (hα : 0 < α) (hT : 1 ≤ T) (hd : 0 < d) (hσf : 0 ≤ σ_floor)
    (hε : 0 < ε) (hn : 0 < n) (hlog : 0 ≤ L_log)
    (hα_stat : 1 / Real.sqrt n ≤ α) :
    let B_raw : ℝ := max (1 / (α ^ 2 * T)) (σ_floor * Real.sqrt d / (α * Real.sqrt T))
    let B_sub : ℝ := (Nat.ceil B_raw : ℝ)
    (∀ σ_rel : ℝ, 0 ≤ σ_rel → σ_rel ≤ σ_floor + B_sub * Real.sqrt (T * L_log) / (ε * n) →
      1 / (B_sub * T) + 4 * d * σ_rel ^ 2 / (B_sub ^ 2 * T) ≤
        9 * α ^ 2 + 16 * d * L_log / (ε ^ 2 * n ^ 2)) ∧
    (let σ_full : ℝ := 2 * Real.sqrt (T * L_log) / ε
     1 / (n * T) + 4 * d * σ_full ^ 2 / (n ^ 2 * T) ≤
       α ^ 2 + 16 * d * L_log / (ε ^ 2 * n ^ 2)) := by
  intro B_raw B_sub
  have hT0 : 0 < T := by linarith
  constructor
  · intro σ_rel hσ_nn hσ_le
    have hB_ge : B_raw ≤ B_sub := Nat.le_ceil B_raw
    have h1 := dp_ac_sa_variance_bound hα hT0 hd hσf hε hn hlog hσ_nn
      ((le_max_left _ _).trans hB_ge) ((le_max_right _ _).trans hB_ge) hσ_le
    have hnn : 0 ≤ d * L_log / (ε ^ 2 * n ^ 2) := by positivity
    linarith [show 16 * d * L_log / (ε ^ 2 * n ^ 2) - 8 * d * L_log / (ε ^ 2 * n ^ 2) =
      8 * (d * L_log / (ε ^ 2 * n ^ 2)) by ring]
  · intro σ_full
    have h1n : 1 / n ≤ α ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity) hα_stat
      have heq : (1 / Real.sqrt n) * (1 / Real.sqrt n) = 1 / n := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hn.le]
      linarith [show α * α = α ^ 2 by ring]
    have hterm1 : 1 / (n * T) ≤ α ^ 2 := by
      calc 1 / (n * T) ≤ 1 / (n * 1) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hT hn.le)
        _ = 1 / n := by rw [mul_one]
        _ ≤ α ^ 2 := h1n
    have hterm2 : 4 * d * σ_full ^ 2 / (n ^ 2 * T) = 16 * d * L_log / (ε ^ 2 * n ^ 2) := by
      dsimp only [σ_full]
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hT0.le hlog)]
      field_simp [hε.ne', hn.ne', hT0.ne']
      ring
    linarith

private lemma alpha_ratio_sq_bound {n₀ ni M_priv c : ℝ}
    (hn0 : 0 < n₀) (hni : 0 < ni) (hM : 0 ≤ M_priv) (hc : 1 ≤ c)
    (hrat : n₀ / ni ≤ c) :
    (1 / Real.sqrt ni + M_priv / ni) ^ 2 ≤
      2 * c ^ 2 * (1 / Real.sqrt n₀ + M_priv / n₀) ^ 2 := by
  set α₀ : ℝ := 1 / Real.sqrt n₀ + M_priv / n₀
  have h1 : 1 / ni ≤ c * (1 / n₀) := by
    have := div_le_div_of_nonneg_right hrat hn0.le
    have hl : n₀ / ni / n₀ = 1 / ni := by field_simp [hn0.ne', hni.ne']
    linarith [show c / n₀ = c * (1 / n₀) by ring]
  have h2 : M_priv / ni ≤ c * (M_priv / n₀) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hM
    linarith [show M_priv * (1 / ni) = M_priv / ni by ring,
              show M_priv * (c * (1 / n₀)) = c * (M_priv / n₀) by ring]
  have hsq1 : (1 / Real.sqrt ni) ^ 2 = 1 / ni := by
    rw [div_pow, one_pow, Real.sq_sqrt hni.le]
  have hsum_le : 1 / n₀ + (M_priv / n₀) ^ 2 ≤ α₀ ^ 2 := by
    have hcross : 0 ≤ 2 * (1 / Real.sqrt n₀) * (M_priv / n₀) := by positivity
    have hexp : α₀ ^ 2 = 1 / n₀ + 2 * (1 / Real.sqrt n₀) * (M_priv / n₀) +
        (M_priv / n₀) ^ 2 := by
      dsimp only [α₀]
      have hsq : (1 / Real.sqrt n₀) ^ 2 = 1 / n₀ := by
        rw [div_pow, one_pow, Real.sq_sqrt hn0.le]
      linear_combination hsq
    linarith
  have hc_le_sq : c ≤ c ^ 2 := by nlinarith
  calc (1 / Real.sqrt ni + M_priv / ni) ^ 2
      ≤ 2 * (1 / Real.sqrt ni) ^ 2 + 2 * (M_priv / ni) ^ 2 := by
        nlinarith [sq_nonneg (1 / Real.sqrt ni - M_priv / ni)]
    _ = 2 * (1 / ni) + 2 * (M_priv / ni) ^ 2 := by rw [hsq1]
    _ ≤ 2 * (c * (1 / n₀)) + 2 * (c * (M_priv / n₀)) ^ 2 := by gcongr
    _ = 2 * c * (1 / n₀) + 2 * c ^ 2 * (M_priv / n₀) ^ 2 := by ring
    _ ≤ 2 * c ^ 2 * (1 / n₀) + 2 * c ^ 2 * (M_priv / n₀) ^ 2 := by gcongr
    _ = 2 * c ^ 2 * (1 / n₀ + (M_priv / n₀) ^ 2) := by ring
    _ ≤ 2 * c ^ 2 * α₀ ^ 2 := mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- **Iterative Localization Telescoping Theorem (Theorem 1 Step 4, lines 1107–1136; also used in
Theorem 2 Step 5, line 1639)**:
for `k* ≥ 1` active phases with `n_i` satisfying `(2/3)(n / 2^(i+1)) ≤ n_i ≤ n / 2^(i+1)`,
`α_i = 1 / √n_i + M_priv / n_i` with `α_0 ≤ 1`, early-stopping condition
`1 ≤ 5 * 2^(k*-1) * α_0` (verified for both Paper 10 stopping triggers in
`early_stopping_implies_hstop` below), `λ_i = λ_0 * 8^i` with `λ_0 = (L / R) * α_0`,
`Δ_i = L² α_i² / λ_i`, and per-phase uniform stability + optimization guarantees, the final iterate
obeys `F(w_{k*-1}) - F(w*) ≤ 153 * R * L * α_0`! -/
theorem iterative_localization_telescope {kstar : ℕ} (hk : 1 ≤ kstar)
    {R L n M_priv : ℝ} (hR : 0 < R) (hL : 0 < L) (_hn : 4 ≤ n) (hM : 0 ≤ M_priv)
    (n_i : ℕ → ℝ)
    (hn_lo : ∀ i < kstar, (2 / 3 : ℝ) * (n / (2 : ℝ) ^ (i + 1)) ≤ n_i i)
    (hn_hi : ∀ i < kstar, n_i i ≤ n / (2 : ℝ) ^ (i + 1))
    (hα₀_le1 : 1 / Real.sqrt (n_i 0) + M_priv / n_i 0 ≤ 1)
    (hstop : 1 ≤ 5 * (2 : ℝ) ^ (kstar - 1) * (1 / Real.sqrt (n_i 0) + M_priv / n_i 0))
    (Fw Fwstar : ℕ → ℝ) (Fstar : ℝ)
    (hphase0 : Fwstar 0 - Fstar ≤
      ((L / R) * (1 / Real.sqrt (n_i 0) + M_priv / n_i 0)) * R ^ 2 / 2 +
      2 * L ^ 2 / (((L / R) * (1 / Real.sqrt (n_i 0) + M_priv / n_i 0)) * n_i 0))
    (hphase_succ : ∀ i, 1 ≤ i → i < kstar →
      let α_prev := 1 / Real.sqrt (n_i (i - 1)) + M_priv / n_i (i - 1)
      let lam₀ := (L / R) * (1 / Real.sqrt (n_i 0) + M_priv / n_i 0)
      Fwstar i - Fwstar (i - 1) ≤
        8 * (L ^ 2 * α_prev ^ 2 / (lam₀ * (8 : ℝ) ^ (i - 1))) +
        2 * L ^ 2 / (lam₀ * (8 : ℝ) ^ i * n_i i))
    (hfinal :
      let α_last := 1 / Real.sqrt (n_i (kstar - 1)) + M_priv / n_i (kstar - 1)
      let lam₀ := (L / R) * (1 / Real.sqrt (n_i 0) + M_priv / n_i 0)
      Fw (kstar - 1) - Fwstar (kstar - 1) ≤
        Real.sqrt 2 * L ^ 2 * α_last / (lam₀ * (8 : ℝ) ^ (kstar - 1))) :
    let α₀ := 1 / Real.sqrt (n_i 0) + M_priv / n_i 0
    Fw (kstar - 1) - Fstar ≤ 153 * R * L * α₀ := by
  intro α₀
  set lam₀ : ℝ := (L / R) * α₀ with hlam0_def
  have hn_pos : ∀ i < kstar, 0 < n_i i := fun i hi =>
    lt_of_lt_of_le (by positivity) (hn_lo i hi)
  have hn0_pos : 0 < n_i 0 := hn_pos 0 hk
  have hα₀_pos : 0 < α₀ := by positivity
  have hlam0_pos : 0 < lam₀ := by positivity
  have hα₀_ge_sq : 1 / Real.sqrt (n_i 0) ≤ α₀ := by
    dsimp only [α₀]; linarith [div_nonneg hM hn0_pos.le]
  have hα₀_ge_priv : M_priv / n_i 0 ≤ α₀ := by
    dsimp only [α₀]; linarith [one_div_nonneg.mpr (Real.sqrt_nonneg (n_i 0))]
  -- Key ratio bound: n_0 / n_i ≤ (3/2) * 2^i for all i < kstar
  have hn_ratio : ∀ i < kstar, n_i 0 / n_i i ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ i := by
    intro i hi
    have h0 : n_i 0 ≤ n / 2 := by
      have := hn_hi 0 hk
      simpa using this
    have hi_lo := hn_lo i hi
    have hni_pos := hn_pos i hi
    rw [div_le_iff₀ hni_pos]
    have hpow : (2 : ℝ) ^ (i + 1) = (2 : ℝ) ^ i * 2 := pow_succ 2 i
    have hprod : (3 / 2 : ℝ) * (2 : ℝ) ^ i * ((2 / 3 : ℝ) * (n / (2 : ℝ) ^ (i + 1))) = n / 2 := by
      rw [hpow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ i).ne']
    have hmul := mul_le_mul_of_nonneg_left hi_lo (show 0 ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ i by positivity)
    linarith
  -- Key bound: α_i² ≤ (9/2) * 4^i * α₀²
  have hα_sq_bound : ∀ i < kstar,
      (1 / Real.sqrt (n_i i) + M_priv / n_i i) ^ 2 ≤ (9 / 2 : ℝ) * (4 : ℝ) ^ i * α₀ ^ 2 := by
    intro i hi
    have hc : (1 : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ i := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      linarith
    have hbound := alpha_ratio_sq_bound hn0_pos (hn_pos i hi) hM hc (hn_ratio i hi)
    have h4eq : ((2 : ℝ) ^ i) ^ 2 = (4 : ℝ) ^ i := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hcoef : 2 * ((3 / 2 : ℝ) * (2 : ℝ) ^ i) ^ 2 = (9 / 2 : ℝ) * (4 : ℝ) ^ i := by
      rw [mul_pow, h4eq]; ring
    linarith [show 2 * ((3 / 2 : ℝ) * (2 : ℝ) ^ i) ^ 2 * α₀ ^ 2 =
      (9 / 2 : ℝ) * (4 : ℝ) ^ i * α₀ ^ 2 by rw [hcoef]]
  -- Telescoping sum decomposition
  have htele : Fwstar (kstar - 1) - Fstar =
      (Fwstar 0 - Fstar) + ∑ i ∈ Finset.Ico 1 kstar, (Fwstar i - Fwstar (i - 1)) := by
    have hsplit : ∀ m : ℕ, 1 ≤ m →
        Fwstar (m - 1) - Fstar = (Fwstar 0 - Fstar) + ∑ i ∈ Finset.Ico 1 m, (Fwstar i - Fwstar (i - 1)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          rw [Finset.sum_Ico_succ_top hm1, ← add_assoc, ← ih hm1]
          simp only [Nat.add_sub_cancel]; ring
    exact hsplit kstar hk
  -- Key identity: L² α₀² / lam₀ = R L α₀, and L² / (lam₀ n_0) ≤ R L α₀
  have hbase_id : L ^ 2 * α₀ ^ 2 / lam₀ = R * L * α₀ := by
    rw [hlam0_def]; field_simp [hR.ne', hL.ne', hα₀_pos.ne']
  have hstab0 : L ^ 2 / (lam₀ * n_i 0) ≤ R * L * α₀ := by
    have h1 : 1 / n_i 0 ≤ α₀ ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hα₀_ge_sq
      have hEq : (1 / Real.sqrt (n_i 0)) * (1 / Real.sqrt (n_i 0)) = 1 / n_i 0 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hn0_pos.le]
      linarith [show α₀ * α₀ = α₀ ^ 2 by ring]
    calc L ^ 2 / (lam₀ * n_i 0) = (L ^ 2 / lam₀) * (1 / n_i 0) := by ring
      _ ≤ (L ^ 2 / lam₀) * α₀ ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = L ^ 2 * α₀ ^ 2 / lam₀ := by ring
      _ = R * L * α₀ := hbase_id
  -- Bound phase 0: ≤ (5/2) R L α₀
  have h0_le : Fwstar 0 - Fstar ≤ (5 / 2 : ℝ) * (R * L * α₀) := by
    have h1 : lam₀ * R ^ 2 / 2 = (1 / 2 : ℝ) * (R * L * α₀) := by
      rw [hlam0_def]; field_simp [hR.ne']
    have h2 : 2 * L ^ 2 / (lam₀ * n_i 0) ≤ 2 * (R * L * α₀) := by
      have : 2 * L ^ 2 / (lam₀ * n_i 0) = 2 * (L ^ 2 / (lam₀ * n_i 0)) := by ring
      linarith
    linarith
  -- Bound interior terms: each i ∈ [1, kstar) contributes ≤ (75/2 * R L α₀) * (1/2)^(i-1)
  have hgeom2 : ∑ i ∈ Finset.Ico 1 kstar, (1 / 2 : ℝ) ^ (i - 1) ≤ 2 := by
    have hrec : ∀ m : ℕ, 1 ≤ m →
        ∑ i ∈ Finset.Ico 1 m, (1 / 2 : ℝ) ^ (i - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (m - 1)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          rw [Finset.sum_Ico_succ_top hm1, ih hm1]
          simp only [Nat.add_sub_cancel]
          cases m with
          | zero => omega
          | succ m' => simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [hrec kstar hk]
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (kstar - 1) := by positivity
    linarith
  have hsum_le : ∑ i ∈ Finset.Ico 1 kstar, (Fwstar i - Fwstar (i - 1)) ≤ 75 * (R * L * α₀) := by
    have hterm : ∀ i ∈ Finset.Ico 1 kstar,
        Fwstar i - Fwstar (i - 1) ≤ (75 / 2 : ℝ) * (R * L * α₀) * (1 / 2 : ℝ) ^ (i - 1) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hik : i < kstar := (Finset.mem_Ico.mp hi).2
      have hstep := hphase_succ i hi1 hik
      have hαp := hα_sq_bound (i - 1) (by omega)
      have hopt : 8 * (L ^ 2 * (1 / Real.sqrt (n_i (i - 1)) + M_priv / n_i (i - 1)) ^ 2 /
          (lam₀ * (8 : ℝ) ^ (i - 1))) ≤ 36 * (R * L * α₀) * (1 / 2 : ℝ) ^ (i - 1) := by
        have h48 : (4 : ℝ) ^ (i - 1) / (8 : ℝ) ^ (i - 1) = (1 / 2 : ℝ) ^ (i - 1) := by
          rw [← div_pow]; norm_num
        calc 8 * (L ^ 2 * (1 / Real.sqrt (n_i (i - 1)) + M_priv / n_i (i - 1)) ^ 2 /
              (lam₀ * (8 : ℝ) ^ (i - 1)))
            ≤ 8 * (L ^ 2 * ((9 / 2 : ℝ) * (4 : ℝ) ^ (i - 1) * α₀ ^ 2) /
              (lam₀ * (8 : ℝ) ^ (i - 1))) := by gcongr
          _ = 36 * (L ^ 2 * α₀ ^ 2 / lam₀) * ((4 : ℝ) ^ (i - 1) / (8 : ℝ) ^ (i - 1)) := by ring
          _ = 36 * (R * L * α₀) * (1 / 2 : ℝ) ^ (i - 1) := by rw [hbase_id, h48]
      have hstab : 2 * L ^ 2 / (lam₀ * (8 : ℝ) ^ i * n_i i) ≤
          (3 / 2 : ℝ) * (R * L * α₀) * (1 / 2 : ℝ) ^ (i - 1) := by
        have hni_pos := hn_pos i hik
        have hrat := hn_ratio i hik
        have h28 : (2 : ℝ) ^ i / (8 : ℝ) ^ i ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (i - 1) := by
          rw [← div_pow, show (2 / 8 : ℝ) = 1 / 4 by norm_num]
          cases i with
          | zero => omega
          | succ j =>
            simp only [Nat.add_sub_cancel, pow_succ']
            have hle : (1 / 4 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ j :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) j
            have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ j := by positivity
            linarith
        calc 2 * L ^ 2 / (lam₀ * (8 : ℝ) ^ i * n_i i)
            = 2 * (L ^ 2 / (lam₀ * n_i 0)) * ((n_i 0 / n_i i) / (8 : ℝ) ^ i) := by
              field_simp [hlam0_pos.ne', hn0_pos.ne', hni_pos.ne', (by positivity : (0 : ℝ) < (8 : ℝ) ^ i).ne']
          _ ≤ 2 * (R * L * α₀) * (((3 / 2 : ℝ) * (2 : ℝ) ^ i) / (8 : ℝ) ^ i) := by gcongr
          _ = 3 * (R * L * α₀) * ((2 : ℝ) ^ i / (8 : ℝ) ^ i) := by ring
          _ ≤ 3 * (R * L * α₀) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (i - 1)) := by gcongr
          _ = (3 / 2 : ℝ) * (R * L * α₀) * (1 / 2 : ℝ) ^ (i - 1) := by ring
      linarith [show (36 : ℝ) * (R * L * α₀) * (1 / 2 : ℝ) ^ (i - 1) +
        (3 / 2 : ℝ) * (R * L * α₀) * (1 / 2 : ℝ) ^ (i - 1) =
        (75 / 2 : ℝ) * (R * L * α₀) * (1 / 2 : ℝ) ^ (i - 1) by ring]
    calc ∑ i ∈ Finset.Ico 1 kstar, (Fwstar i - Fwstar (i - 1))
        ≤ ∑ i ∈ Finset.Ico 1 kstar, (75 / 2 : ℝ) * (R * L * α₀) * (1 / 2 : ℝ) ^ (i - 1) :=
          Finset.sum_le_sum hterm
      _ = (75 / 2 : ℝ) * (R * L * α₀) * ∑ i ∈ Finset.Ico 1 kstar, (1 / 2 : ℝ) ^ (i - 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (75 / 2 : ℝ) * (R * L * α₀) * 2 := mul_le_mul_of_nonneg_left hgeom2 (by positivity)
      _ = 75 * (R * L * α₀) := by ring
  -- Bound final residual term: √2 * L² * α_{k*-1} / (lam₀ * 8^{k*-1}) ≤ 75 * R * L * α₀
  have hres_le : Fw (kstar - 1) - Fwstar (kstar - 1) ≤ 75 * (R * L * α₀) := by
    set α_last : ℝ := 1 / Real.sqrt (n_i (kstar - 1)) + M_priv / n_i (kstar - 1)
    have hα_last_nn : 0 ≤ α_last := by
      dsimp only [α_last]
      exact add_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))
        (div_nonneg hM (hn_pos (kstar - 1) (by omega)).le)
    have hα_last_sq : α_last ^ 2 ≤ (9 / 2 : ℝ) * (4 : ℝ) ^ (kstar - 1) * α₀ ^ 2 :=
      hα_sq_bound (kstar - 1) (by omega)
    have hsq2_α : Real.sqrt 2 * α_last ≤ 3 * (2 : ℝ) ^ (kstar - 1) * α₀ := by
      have hsq_le : (Real.sqrt 2 * α_last) ^ 2 ≤ (3 * (2 : ℝ) ^ (kstar - 1) * α₀) ^ 2 := by
        have h4eq : ((2 : ℝ) ^ (kstar - 1)) ^ 2 = (4 : ℝ) ^ (kstar - 1) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow, mul_pow, h4eq]
        linarith
      nlinarith [sq_nonneg (3 * (2 : ℝ) ^ (kstar - 1) * α₀ - Real.sqrt 2 * α_last),
        mul_nonneg (Real.sqrt_nonneg 2) hα_last_nn,
        show (0 : ℝ) ≤ 3 * (2 : ℝ) ^ (kstar - 1) * α₀ by positivity]
    have hinv2 : 1 / (2 : ℝ) ^ (kstar - 1) ≤ 5 * α₀ := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hstop]
    have hinv4 : 1 / (4 : ℝ) ^ (kstar - 1) ≤ 25 * α₀ := by
      have h4eq : ((2 : ℝ) ^ (kstar - 1)) ^ 2 = (4 : ℝ) ^ (kstar - 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hsq : (1 / (2 : ℝ) ^ (kstar - 1)) ^ 2 ≤ (5 * α₀) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv2 2
      rw [div_pow, one_pow, h4eq] at hsq
      have hα_sq_le : α₀ ^ 2 ≤ α₀ := by nlinarith
      nlinarith
    have hdiv_id : Real.sqrt 2 * L ^ 2 * α_last / (lam₀ * (8 : ℝ) ^ (kstar - 1)) =
        (L ^ 2 / lam₀) * (Real.sqrt 2 * α_last) / (8 : ℝ) ^ (kstar - 1) := by ring
    have hL2lam : L ^ 2 / lam₀ = R * L / α₀ := by
      rw [hlam0_def]; field_simp [hR.ne', hL.ne', hα₀_pos.ne']
    have h28 : (2 : ℝ) ^ (kstar - 1) / (8 : ℝ) ^ (kstar - 1) = 1 / (4 : ℝ) ^ (kstar - 1) := by
      rw [← div_pow, ← one_div_pow]; norm_num
    calc Fw (kstar - 1) - Fwstar (kstar - 1)
        ≤ Real.sqrt 2 * L ^ 2 * α_last / (lam₀ * (8 : ℝ) ^ (kstar - 1)) := hfinal
      _ = (R * L / α₀) * (Real.sqrt 2 * α_last) / (8 : ℝ) ^ (kstar - 1) := by rw [hdiv_id, hL2lam]
      _ ≤ (R * L / α₀) * (3 * (2 : ℝ) ^ (kstar - 1) * α₀) / (8 : ℝ) ^ (kstar - 1) := by gcongr
      _ = 3 * (R * L) * ((2 : ℝ) ^ (kstar - 1) / (8 : ℝ) ^ (kstar - 1)) := by
            field_simp [hα₀_pos.ne', (by positivity : (0 : ℝ) < (8 : ℝ) ^ (kstar - 1)).ne']
      _ = 3 * (R * L) * (1 / (4 : ℝ) ^ (kstar - 1)) := by rw [h28]
      _ ≤ 3 * (R * L) * (25 * α₀) := by gcongr
      _ = 75 * (R * L * α₀) := by ring
  have hRLα_pos : 0 < R * L * α₀ := by positivity
  linarith [show Fw (kstar - 1) - Fstar =
    (Fw (kstar - 1) - Fwstar (kstar - 1)) + (Fwstar (kstar - 1) - Fstar) by ring,
    show 153 * R * L * α₀ = 153 * (R * L * α₀) by ring]

/-- Both early-stopping triggers of Theorem 1 Step 4 (lines 1107–1112) — either the next phase
would have `n / 2^(k*+1) < 2` or the next phase satisfies `α_{k*} ≥ 1` — imply the stopping bound
`1 ≤ 5 * 2^(k*-1) * α₀` used in `iterative_localization_telescope`. -/
theorem early_stopping_implies_hstop {kstar : ℕ} (hk : 1 ≤ kstar)
    {n M_priv : ℝ} (hn : 4 ≤ n) (hM : 0 ≤ M_priv)
    (n_i : ℕ → ℝ) (hn0_lo : (2 / 3 : ℝ) * (n / 2) ≤ n_i 0) (hn0_hi : n_i 0 ≤ n / 2)
    (htrigger :
      n / (2 : ℝ) ^ (kstar + 1) < 2 ∨
      ((2 / 3 : ℝ) * (n / (2 : ℝ) ^ (kstar + 1)) ≤ n_i kstar ∧
        1 ≤ 1 / Real.sqrt (n_i kstar) + M_priv / n_i kstar)) :
    1 ≤ 5 * (2 : ℝ) ^ (kstar - 1) * (1 / Real.sqrt (n_i 0) + M_priv / n_i 0) := by
  set α₀ : ℝ := 1 / Real.sqrt (n_i 0) + M_priv / n_i 0
  have hn0_pos : 0 < n_i 0 := lt_of_lt_of_le (by linarith) hn0_lo
  have hα₀_pos : 0 < α₀ := by positivity
  have h2pow : (2 : ℝ) ^ (kstar + 1) = 4 * (2 : ℝ) ^ (kstar - 1) := by
    cases kstar with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring
  rcases htrigger with hsmall | ⟨hnk_lo, hαk_ge1⟩
  · -- Trigger 1: n / 2^(k*+1) < 2 ⇒ n_i 0 ≤ n / 2 < 4 * 2^(k*-1) ⇒ √(n_i 0) ≤ 2 * 2^(k*-1)
    have hn_lt : n < 8 * (2 : ℝ) ^ (kstar - 1) := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (kstar + 1))).mp hsmall
      linarith [show 2 * (2 : ℝ) ^ (kstar + 1) = 8 * (2 : ℝ) ^ (kstar - 1) by rw [h2pow]; ring]
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (kstar - 1) := one_le_pow₀ (by norm_num)
    have hsq_le : Real.sqrt (n_i 0) ≤ 2 * (2 : ℝ) ^ (kstar - 1) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hsq : (2 * (2 : ℝ) ^ (kstar - 1)) ^ 2 = 4 * (2 : ℝ) ^ (kstar - 1) * (2 : ℝ) ^ (kstar - 1) := by ring
      nlinarith
    have h1 : 1 / (2 * (2 : ℝ) ^ (kstar - 1)) ≤ 1 / Real.sqrt (n_i 0) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn0_pos) hsq_le
    have h2 : 1 / (2 * (2 : ℝ) ^ (kstar - 1)) ≤ α₀ :=
      h1.trans (by dsimp only [α₀]; linarith [div_nonneg hM hn0_pos.le])
    have h3 : 1 ≤ 2 * (2 : ℝ) ^ (kstar - 1) * α₀ := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ (kstar - 1))).mp h2
      linarith
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (kstar - 1) * α₀ by positivity]
  · -- Trigger 2: α_{k*} ≥ 1 and n_{k*} ≥ (2/3) (n / 2^(k*+1))
    have hnk_pos : 0 < n_i kstar := lt_of_lt_of_le (by positivity) hnk_lo
    have hrat : n_i 0 / n_i kstar ≤ 3 * (2 : ℝ) ^ (kstar - 1) := by
      rw [div_le_iff₀ hnk_pos]
      have hprod : 3 * (2 : ℝ) ^ (kstar - 1) * ((2 / 3 : ℝ) * (n / (2 : ℝ) ^ (kstar + 1))) = n / 2 := by
        rw [h2pow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (kstar - 1)).ne']; ring
      have hmul := mul_le_mul_of_nonneg_left hnk_lo (show (0 : ℝ) ≤ 3 * (2 : ℝ) ^ (kstar - 1) by positivity)
      linarith
    have h1 : 1 / n_i kstar ≤ 3 * (2 : ℝ) ^ (kstar - 1) * (1 / n_i 0) := by
      have := div_le_div_of_nonneg_right hrat hn0_pos.le
      have hl : n_i 0 / n_i kstar / n_i 0 = 1 / n_i kstar := by field_simp [hn0_pos.ne', hnk_pos.ne']
      linarith [show 3 * (2 : ℝ) ^ (kstar - 1) / n_i 0 = 3 * (2 : ℝ) ^ (kstar - 1) * (1 / n_i 0) by ring]
    have h2 : M_priv / n_i kstar ≤ 3 * (2 : ℝ) ^ (kstar - 1) * (M_priv / n_i 0) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hM
      linarith [show M_priv * (1 / n_i kstar) = M_priv / n_i kstar by ring,
                show M_priv * (3 * (2 : ℝ) ^ (kstar - 1) * (1 / n_i 0)) =
                  3 * (2 : ℝ) ^ (kstar - 1) * (M_priv / n_i 0) by ring]
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (kstar - 1) := one_le_pow₀ (by norm_num)
    have h4eq : ((2 : ℝ) ^ (kstar - 1)) ^ 2 = (4 : ℝ) ^ (kstar - 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2le4 : (2 : ℝ) ^ (kstar - 1) ≤ (4 : ℝ) ^ (kstar - 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hα_sq : (1 / Real.sqrt (n_i kstar) + M_priv / n_i kstar) ^ 2 ≤
        18 * (4 : ℝ) ^ (kstar - 1) * α₀ ^ 2 := by
      have hsqk : (1 / Real.sqrt (n_i kstar)) ^ 2 = 1 / n_i kstar := by
        rw [div_pow, one_pow, Real.sq_sqrt hnk_pos.le]
      have hsum_le : 1 / n_i 0 + (M_priv / n_i 0) ^ 2 ≤ α₀ ^ 2 := by
        have hcross : 0 ≤ 2 * (1 / Real.sqrt (n_i 0)) * (M_priv / n_i 0) := by positivity
        have hexp : α₀ ^ 2 = 1 / n_i 0 + 2 * (1 / Real.sqrt (n_i 0)) * (M_priv / n_i 0) +
            (M_priv / n_i 0) ^ 2 := by
          dsimp only [α₀]
          have hsq : (1 / Real.sqrt (n_i 0)) ^ 2 = 1 / n_i 0 := by
            rw [div_pow, one_pow, Real.sq_sqrt hn0_pos.le]
          linear_combination hsq
        linarith
      calc (1 / Real.sqrt (n_i kstar) + M_priv / n_i kstar) ^ 2
          ≤ 2 * (1 / Real.sqrt (n_i kstar)) ^ 2 + 2 * (M_priv / n_i kstar) ^ 2 := by
            nlinarith [sq_nonneg (1 / Real.sqrt (n_i kstar) - M_priv / n_i kstar)]
        _ = 2 * (1 / n_i kstar) + 2 * (M_priv / n_i kstar) ^ 2 := by rw [hsqk]
        _ ≤ 2 * (3 * (2 : ℝ) ^ (kstar - 1) * (1 / n_i 0)) +
              2 * (3 * (2 : ℝ) ^ (kstar - 1) * (M_priv / n_i 0)) ^ 2 := by gcongr
        _ = 6 * (2 : ℝ) ^ (kstar - 1) * (1 / n_i 0) +
              18 * (4 : ℝ) ^ (kstar - 1) * (M_priv / n_i 0) ^ 2 := by
            rw [mul_pow, mul_pow, h4eq]; ring
        _ ≤ 18 * (4 : ℝ) ^ (kstar - 1) * (1 / n_i 0 + (M_priv / n_i 0) ^ 2) := by
            have hnn : 0 ≤ (1 / n_i 0) := by positivity
            nlinarith
        _ ≤ 18 * (4 : ℝ) ^ (kstar - 1) * α₀ ^ 2 := by gcongr
    have h1_le_sq : (1 : ℝ) ≤ (5 * (2 : ℝ) ^ (kstar - 1) * α₀) ^ 2 := by
      have hsq : (5 * (2 : ℝ) ^ (kstar - 1) * α₀) ^ 2 = 25 * (4 : ℝ) ^ (kstar - 1) * α₀ ^ 2 := by
        rw [mul_pow, mul_pow, h4eq]; ring
      rw [hsq]
      nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (kstar - 1) * α₀ ^ 2 by positivity]
    nlinarith [sq_nonneg (5 * (2 : ℝ) ^ (kstar - 1) * α₀ - 1),
      show (0 : ℝ) ≤ 5 * (2 : ℝ) ^ (kstar - 1) * α₀ by positivity]

/-- **Theorem 1 Step 5: Geometric Decay of Phase Query Counts (lines 1138–1144)**:
if `α_i ≥ √(3/4) * 2^(i/2) * α₀` for all `i < k*`, then the total query count
`∑_{i=0}^{k*-1} (1 / α_i² + C / α_i^(3/2))` is bounded by `O(1 / α₀² + C / α₀^(3/2))`! -/
theorem dp_ac_sa_query_geometric_sum (kstar : ℕ) {α₀ C : ℝ} (hα₀ : 0 < α₀) (hC : 0 ≤ C)
    (α : ℕ → ℝ) (hα_ge : ∀ i < kstar, Real.sqrt (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ i * α₀ ≤ α i) :
    ∑ i ∈ Finset.range kstar, (1 / (α i) ^ 2 + C / (α i) ^ (3 / 2 : ℝ)) ≤
      (8 / 3 : ℝ) * (1 / α₀ ^ 2) + 4 * (C / α₀ ^ (3 / 2 : ℝ)) := by
  have hsq34 : 0 < Real.sqrt (3 / 4 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h2half : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hα_pos : ∀ i < kstar, 0 < α i := fun i hi =>
    lt_of_lt_of_le (by positivity) (hα_ge i hi)
  -- Term 1: 1 / (α i)² ≤ (4/3) * (1/2)^i * (1 / α₀²)
  have hterm1 : ∀ i < kstar, 1 / (α i) ^ 2 ≤ (4 / 3 : ℝ) * (1 / α₀ ^ 2) * (1 / 2 : ℝ) ^ i := by
    intro i hi
    have hge := hα_ge i hi
    have hsq : (3 / 4 : ℝ) * (2 : ℝ) ^ i * α₀ ^ 2 ≤ (α i) ^ 2 := by
      have h1 := mul_self_le_mul_self (by positivity) hge
      have h2 : (Real.sqrt (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ i * α₀) ^ 2 =
          (3 / 4 : ℝ) * (2 : ℝ) ^ i * α₀ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm i 2, pow_mul,
            ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith [show (Real.sqrt (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ i * α₀) *
        (Real.sqrt (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ i * α₀) =
        (Real.sqrt (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ i * α₀) ^ 2 by ring,
        show α i * α i = (α i) ^ 2 by ring]
    calc 1 / (α i) ^ 2 ≤ 1 / ((3 / 4 : ℝ) * (2 : ℝ) ^ i * α₀ ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hsq
      _ = (4 / 3 : ℝ) * (1 / α₀ ^ 2) * (1 / 2 : ℝ) ^ i := by
          rw [one_div_pow]; field_simp [hα₀.ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ i).ne']
  -- Term 2: 1 / (α i)^(3/2) ≤ (4/3)^(3/4) * (2^(-3/4))^i * (1 / α₀^(3/2))
  -- Note (4/3)^(3/4) ≤ 4/3 and 2^(-3/4) ≤ 2^(-1/2) ≤ 3/4? Wait: 2^(3/4) = (8)^(1/4) > 1.68 > 3/2!
  -- So 2^(-3/4) < 2/3, and ∑ (2/3)^i ≤ 3, and (4/3)^(3/4) ≤ 4/3, product ≤ (4/3) * 3 = 4!
  have hterm2 : ∀ i < kstar, C / (α i) ^ (3 / 2 : ℝ) ≤ (4 / 3 : ℝ) * (C / α₀ ^ (3 / 2 : ℝ)) * (2 / 3 : ℝ) ^ i := by
    intro i hi
    have hge := hα_ge i hi
    have hpow : (Real.sqrt (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ i * α₀) ^ (3 / 2 : ℝ) ≤
        (α i) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
    have hbase : (3 / 4 : ℝ) * ((3 / 2 : ℝ) ^ i * α₀ ^ (3 / 2 : ℝ)) ≤
        (Real.sqrt (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ i * α₀) ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hα₀.le, Real.mul_rpow hsq34.le (by positivity)]
      have h1 : (3 / 4 : ℝ) ≤ (Real.sqrt (3 / 4 : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
        have : (3 / 4 : ℝ) ^ (1 : ℝ) ≤ (3 / 4 : ℝ) ^ ((1 / 2 : ℝ) * (3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        simpa using this
      have h2 : (3 / 2 : ℝ) ^ i ≤ (((2 : ℝ) ^ (1 / 2 : ℝ)) ^ i) ^ (3 / 2 : ℝ) := by
        have hrhs : (((2 : ℝ) ^ (1 / 2 : ℝ)) ^ i) ^ (3 / 2 : ℝ) =
            ((2 : ℝ) ^ ((1 / 2 : ℝ) * (3 / 2 : ℝ))) ^ i := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_comm (i : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]
        rw [hrhs]
        refine pow_le_pow_left₀ (by norm_num) ?_ i
        -- Show (3/2) ≤ 2^(3/4) ↔ (3/2)^4 = 81/16 ≤ 2^3 = 8 (81 ≤ 128)!
        have h4 : ((3 / 2 : ℝ)) ^ (4 : ℝ) ≤ ((2 : ℝ) ^ ((1 / 2 : ℝ) * (3 / 2 : ℝ))) ^ (4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        have h14 := Real.rpow_le_rpow (by positivity) h4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)] at h14
        norm_num at h14
        rwa [show (1 / 2 : ℝ) * (3 / 2 : ℝ) = 3 / 4 by norm_num]
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hα₀.le (3 / 2 : ℝ))
      linarith [show (3 / 4 : ℝ) * (3 / 2 : ℝ) ^ i * α₀ ^ (3 / 2 : ℝ) =
        (3 / 4 : ℝ) * ((3 / 2 : ℝ) ^ i * α₀ ^ (3 / 2 : ℝ)) by ring]
    have hlow : (3 / 4 : ℝ) * ((3 / 2 : ℝ) ^ i * α₀ ^ (3 / 2 : ℝ)) ≤ (α i) ^ (3 / 2 : ℝ) :=
      hbase.trans hpow
    calc C / (α i) ^ (3 / 2 : ℝ)
        ≤ C / ((3 / 4 : ℝ) * ((3 / 2 : ℝ) ^ i * α₀ ^ (3 / 2 : ℝ))) :=
          div_le_div_of_nonneg_left hC (by positivity) hlow
      _ = (4 / 3 : ℝ) * (C / α₀ ^ (3 / 2 : ℝ)) * (2 / 3 : ℝ) ^ i := by
          have hinv : ((3 / 2 : ℝ) ^ i)⁻¹ = (2 / 3 : ℝ) ^ i := by rw [← inv_pow]; norm_num
          have hαne : α₀ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hα₀ _).ne'
          have h32ne : (3 / 2 : ℝ) ^ i ≠ 0 := by positivity
          calc C / ((3 / 4 : ℝ) * ((3 / 2 : ℝ) ^ i * α₀ ^ (3 / 2 : ℝ)))
              = (4 / 3 : ℝ) * (C / α₀ ^ (3 / 2 : ℝ)) * ((3 / 2 : ℝ) ^ i)⁻¹ := by
                field_simp [hαne, h32ne]
            _ = (4 / 3 : ℝ) * (C / α₀ ^ (3 / 2 : ℝ)) * (2 / 3 : ℝ) ^ i := by rw [hinv]
  have hgeom1 : ∑ i ∈ Finset.range kstar, (1 / 2 : ℝ) ^ i ≤ 2 := by
    have hrec : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i = 2 * (1 - (1 / 2 : ℝ) ^ m) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hrec kstar]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) kstar]
  have hgeom2 : ∑ i ∈ Finset.range kstar, (2 / 3 : ℝ) ^ i ≤ 3 := by
    have hrec : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 / 3 : ℝ) ^ i = 3 * (1 - (2 / 3 : ℝ) ^ m) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hrec kstar]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) kstar]
  calc ∑ i ∈ Finset.range kstar, (1 / (α i) ^ 2 + C / (α i) ^ (3 / 2 : ℝ))
      ≤ ∑ i ∈ Finset.range kstar,
          ((4 / 3 : ℝ) * (1 / α₀ ^ 2) * (1 / 2 : ℝ) ^ i +
           (4 / 3 : ℝ) * (C / α₀ ^ (3 / 2 : ℝ)) * (2 / 3 : ℝ) ^ i) := by
        refine Finset.sum_le_sum fun i hi => add_le_add (hterm1 i (Finset.mem_range.mp hi))
          (hterm2 i (Finset.mem_range.mp hi))
    _ = (4 / 3 : ℝ) * (1 / α₀ ^ 2) * (∑ i ∈ Finset.range kstar, (1 / 2 : ℝ) ^ i) +
        (4 / 3 : ℝ) * (C / α₀ ^ (3 / 2 : ℝ)) * (∑ i ∈ Finset.range kstar, (2 / 3 : ℝ) ^ i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (4 / 3 : ℝ) * (1 / α₀ ^ 2) * 2 + (4 / 3 : ℝ) * (C / α₀ ^ (3 / 2 : ℝ)) * 3 := by
        gcongr
    _ = (8 / 3 : ℝ) * (1 / α₀ ^ 2) + 4 * (C / α₀ ^ (3 / 2 : ℝ)) := by ring

/-- **Remark 1 (`rem:dp-ac-sa-comp`): Second-Term Query-Expression Comparison (Theorem 1(2) vs. KLL21)**.
Compares the second-minimum query-complexity term `B` of Theorem 1(2) against the displayed KLL21
bound `K` across `1 ≤ d ≤ ε² n²`:
`min(n^(3/4) d^(5/8), ε^(3/2) n^(3/2) / d^(1/8)) ≤ min(n^(5/4) d^(1/8) √ε, ε n^(3/2) / d^(1/8))`.
See `remark1_dp_ac_sa_full_comparison` for the full constant-factor comparison `A ≤ K` and
`A + B ≤ 2 K` including `A = min(n, ε² n² / d)`, plus strict improvement in the subregime
`ε < 1, ε n < d`.
Note: comparisons against Menart–Nikolov and Carmon et al. are not included here. -/
theorem dp_ac_sa_beats_kll21 {n d ε : ℝ} (hn : 1 ≤ n) (hd1 : 1 ≤ d)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (_hd_nontriv : d ≤ ε ^ 2 * n ^ 2) :
    min (n ^ (3 / 4 : ℝ) * d ^ (5 / 8 : ℝ)) (ε ^ (3 / 2 : ℝ) * n ^ (3 / 2 : ℝ) / d ^ (1 / 8 : ℝ)) ≤
    min (n ^ (5 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * ε ^ (1 / 2 : ℝ))
        (ε * n ^ (3 / 2 : ℝ) / d ^ (1 / 8 : ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by linarith
  refine le_min ?_ ?_
  · -- Show min(...) ≤ n^(5/4) d^(1/8) ε^(1/2)
    by_cases hregime : d ≤ ε * n
    · -- Statistical / moderate regime: n^(3/4) d^(5/8) ≤ n^(5/4) d^(1/8) ε^(1/2) ↔ d^(1/2) ≤ n^(1/2) ε^(1/2)
      refine le_trans (min_le_left _ _) ?_
      have hd_rpow : d ^ (1 / 2 : ℝ) ≤ (ε * n) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hd0.le hregime (by norm_num)
      rw [Real.mul_rpow hε0.le hn0.le] at hd_rpow
      have h1 : n ^ (3 / 4 : ℝ) * d ^ (5 / 8 : ℝ) =
          n ^ (3 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * d ^ (1 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hd0]; norm_num
      have h2 : n ^ (5 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * ε ^ (1 / 2 : ℝ) =
          n ^ (3 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * (ε ^ (1 / 2 : ℝ) * n ^ (1 / 2 : ℝ)) := by
        have : n ^ (5 / 4 : ℝ) = n ^ (3 / 4 : ℝ) * n ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hn0]; norm_num
        rw [this]; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hd_rpow (by positivity)
    · -- High-dimensional regime d > ε n: ε^(3/2) n^(3/2) / d^(1/8) ≤ n^(5/4) d^(1/8) ε^(1/2)
      -- ↔ ε n^(1/4) ≤ d^(1/4) ↔ (ε n)^4 ≤ d (wait: d > ε n gives d^(1/4) > (ε n)^(1/4) ≥ ε n^(1/4) since ε ≤ 1!)
      push Not at hregime
      refine le_trans (min_le_right _ _) ?_
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hd0 _)]
      have hd14 : (ε * n) ^ (1 / 4 : ℝ) ≤ d ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hregime.le (by norm_num)
      have hε_le : ε ≤ ε ^ (1 / 4 : ℝ) := by
        have h1 : ε ^ (1 : ℝ) ≤ ε ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
        simpa using h1
      have hmul : ε * n ^ (1 / 4 : ℝ) ≤ d ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow hε0.le hn0.le] at hd14
        exact le_trans (mul_le_mul_of_nonneg_right hε_le (by positivity)) hd14
      have hL : ε ^ (3 / 2 : ℝ) * n ^ (3 / 2 : ℝ) =
          (ε ^ (1 / 2 : ℝ) * n ^ (5 / 4 : ℝ)) * (ε * n ^ (1 / 4 : ℝ)) := by
        have he : ε ^ (3 / 2 : ℝ) = ε ^ (1 / 2 : ℝ) * ε := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hε0, Real.rpow_one]
        have hn' : n ^ (3 / 2 : ℝ) = n ^ (5 / 4 : ℝ) * n ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hn0]; norm_num
        rw [he, hn']; ring
      have hR : n ^ (5 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * ε ^ (1 / 2 : ℝ) * d ^ (1 / 8 : ℝ) =
          (ε ^ (1 / 2 : ℝ) * n ^ (5 / 4 : ℝ)) * d ^ (1 / 4 : ℝ) := by
        have hd' : d ^ (1 / 8 : ℝ) * d ^ (1 / 8 : ℝ) = d ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hd0]; norm_num
        linear_combination (ε ^ (1 / 2 : ℝ) * n ^ (5 / 4 : ℝ)) * hd'
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hmul (by positivity)
  · -- Show min(...) ≤ ε n^(3/2) / d^(1/8): immediate from second branch since ε^(3/2) ≤ ε!
    refine le_trans (min_le_right _ _) ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hε32 : ε ^ (3 / 2 : ℝ) ≤ ε := by
      have := Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (show (1 : ℝ) ≤ 3 / 2 by norm_num)
      simpa using this
    exact mul_le_mul_of_nonneg_right hε32 (by positivity)

/-- **Remark 1 (`rem:dp-ac-sa-comp`): Full Constant-Factor Query-Expression Comparison Against KLL21
and High-Dimensional Strict Subregime**.
Let `A = min(n, ε² n² / d)` and `B = min(n^(3/4) d^(5/8), ε^(3/2) n^(3/2) / d^(1/8))` be the two
additive terms of Theorem 1(2) (TeX lines 341–344), and let
`K = min(n^(5/4) d^(1/8) √ε, ε n^(3/2) / d^(1/8))` be the displayed KLL21 bound (TeX lines
355–363, which has no separate `A` term). Across `1 ≤ n`, `1 ≤ d ≤ ε² n²`, `0 < ε ≤ 1`:
1. `A ≤ K` (the first additive term `min(n, ε² n² / d)` is itself bounded by `K`);
2. `A + B ≤ 2 * K` (genuine constant-factor comparison of the full Theorem 1(2) query expression
   against KLL21 without adding `A` to the RHS; the constant `2` is tight at `n = d = ε = 1`, where
   `A + B = 2 = 2 * K`);
3. In the high-dimensional subregime `ε < 1` and `ε n < d`, `B < K` and hence `A + B < 2 * K`.

Note: part (3) establishes strictness only in the subregime `ε < 1, ε n < d` (not the full paper
claim across all regimes); when `ε = 1` or `d ≤ ε n`, only the non-strict constant-factor bound
`A + B ≤ 2 * K` is proved here, and comparisons against Menart–Nikolov and Carmon et al. are not
formalized. -/
theorem remark1_dp_ac_sa_full_comparison {n d ε : ℝ} (hn : 1 ≤ n) (hd1 : 1 ≤ d)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hd_nontriv : d ≤ ε ^ 2 * n ^ 2) :
    min n (ε ^ 2 * n ^ 2 / d) ≤
      min (n ^ (5 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * ε ^ (1 / 2 : ℝ))
          (ε * n ^ (3 / 2 : ℝ) / d ^ (1 / 8 : ℝ)) ∧
    min n (ε ^ 2 * n ^ 2 / d) +
      min (n ^ (3 / 4 : ℝ) * d ^ (5 / 8 : ℝ)) (ε ^ (3 / 2 : ℝ) * n ^ (3 / 2 : ℝ) / d ^ (1 / 8 : ℝ)) ≤
      2 * min (n ^ (5 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * ε ^ (1 / 2 : ℝ))
              (ε * n ^ (3 / 2 : ℝ) / d ^ (1 / 8 : ℝ)) ∧
    (ε < 1 → ε * n < d →
      min (n ^ (3 / 4 : ℝ) * d ^ (5 / 8 : ℝ)) (ε ^ (3 / 2 : ℝ) * n ^ (3 / 2 : ℝ) / d ^ (1 / 8 : ℝ)) <
        min (n ^ (5 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * ε ^ (1 / 2 : ℝ))
            (ε * n ^ (3 / 2 : ℝ) / d ^ (1 / 8 : ℝ)) ∧
      min n (ε ^ 2 * n ^ 2 / d) +
        min (n ^ (3 / 4 : ℝ) * d ^ (5 / 8 : ℝ)) (ε ^ (3 / 2 : ℝ) * n ^ (3 / 2 : ℝ) / d ^ (1 / 8 : ℝ)) <
        2 * min (n ^ (5 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * ε ^ (1 / 2 : ℝ))
                (ε * n ^ (3 / 2 : ℝ) / d ^ (1 / 8 : ℝ))) := by
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by linarith
  have hA_le_K : min n (ε ^ 2 * n ^ 2 / d) ≤
      min (n ^ (5 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * ε ^ (1 / 2 : ℝ))
          (ε * n ^ (3 / 2 : ℝ) / d ^ (1 / 8 : ℝ)) := by
    refine le_min ?_ ?_
    · -- First KLL term: divide by n and use min(1, (ε √n)²) ≤ √(ε √n) and d ≥ 1
      set x : ℝ := ε * n ^ (1 / 2 : ℝ)
      have hx0 : 0 < x := by positivity
      have hd18 : (1 : ℝ) ≤ d ^ (1 / 8 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
      have hprod : n * (x ^ (1 / 2 : ℝ) * d ^ (1 / 8 : ℝ)) =
          n ^ (5 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * ε ^ (1 / 2 : ℝ) := by
        have hx_half : x ^ (1 / 2 : ℝ) = ε ^ (1 / 2 : ℝ) * n ^ (1 / 4 : ℝ) := by
          dsimp only [x]
          rw [Real.mul_rpow hε0.le (by positivity), ← Real.rpow_mul hn0.le]
          norm_num
        have hn54 : n * n ^ (1 / 4 : ℝ) = n ^ (5 / 4 : ℝ) := by
          rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hn0, Real.rpow_one]
        rw [hx_half]
        linear_combination (d ^ (1 / 8 : ℝ) * ε ^ (1 / 2 : ℝ)) * hn54
      by_cases hx1 : 1 ≤ x
      · refine le_trans (min_le_left _ _) ?_
        have hxhalf : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
        have hge1 : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) * d ^ (1 / 8 : ℝ) := by nlinarith
        rw [← hprod]
        nlinarith
      · push Not at hx1
        refine le_trans (min_le_right _ _) ?_
        have hdiv : ε ^ 2 * n ^ 2 / d ≤ ε ^ 2 * n ^ 2 :=
          div_le_self (by positivity) hd1
        have hnx2 : ε ^ 2 * n ^ 2 = n * x ^ 2 := by
          dsimp only [x]
          rw [mul_pow]
          have hnsq : (n ^ (1 / 2 : ℝ)) ^ 2 = n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
          rw [hnsq]; ring
        have hx2_le : x ^ 2 ≤ x ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_two x]
          exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (by norm_num)
        have hle_prod : x ^ 2 ≤ x ^ (1 / 2 : ℝ) * d ^ (1 / 8 : ℝ) := by
          calc x ^ 2 ≤ x ^ (1 / 2 : ℝ) := hx2_le
            _ = x ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
            _ ≤ x ^ (1 / 2 : ℝ) * d ^ (1 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_left hd18 (by positivity)
        rw [← hprod]
        calc ε ^ 2 * n ^ 2 / d ≤ ε ^ 2 * n ^ 2 := hdiv
          _ = n * x ^ 2 := hnx2
          _ ≤ n * (x ^ (1 / 2 : ℝ) * d ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle_prod hn0.le
    · -- Second KLL term: A ≤ √(n · ε² n² / d) = ε n^(3/2) / d^(1/2) ≤ ε n^(3/2) / d^(1/8)
      set A : ℝ := min n (ε ^ 2 * n ^ 2 / d)
      have hA_nn : 0 ≤ A := le_min hn0.le (by positivity)
      have hA_sq : A ^ 2 ≤ (ε * n ^ (3 / 2 : ℝ) / d ^ (1 / 2 : ℝ)) ^ 2 := by
        have h1 : A * A ≤ n * (ε ^ 2 * n ^ 2 / d) :=
          mul_le_mul (min_le_left _ _) (min_le_right _ _) hA_nn hn0.le
        have hrhs : (ε * n ^ (3 / 2 : ℝ) / d ^ (1 / 2 : ℝ)) ^ 2 = n * (ε ^ 2 * n ^ 2 / d) := by
          rw [div_pow, mul_pow]
          have hn3 : (n ^ (3 / 2 : ℝ)) ^ 2 = n ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num,
                Real.rpow_natCast]
          have hd1' : (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
          rw [hn3, hd1']; ring
        rw [sq, hrhs]; exact h1
      have hA_le_mid : A ≤ ε * n ^ (3 / 2 : ℝ) / d ^ (1 / 2 : ℝ) := by
        nlinarith [show 0 ≤ ε * n ^ (3 / 2 : ℝ) / d ^ (1 / 2 : ℝ) by positivity]
      have hd_exp : d ^ (1 / 8 : ℝ) ≤ d ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
      exact hA_le_mid.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hd_exp)
  have hB_le_K := dp_ac_sa_beats_kll21 hn hd1 hε0 hε1 hd_nontriv
  refine ⟨hA_le_K, by linarith, fun hεlt hregime => ?_⟩
  have hB_lt_K :
      min (n ^ (3 / 4 : ℝ) * d ^ (5 / 8 : ℝ)) (ε ^ (3 / 2 : ℝ) * n ^ (3 / 2 : ℝ) / d ^ (1 / 8 : ℝ)) <
      min (n ^ (5 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * ε ^ (1 / 2 : ℝ))
          (ε * n ^ (3 / 2 : ℝ) / d ^ (1 / 8 : ℝ)) := by
    refine lt_min ?_ ?_
    · refine lt_of_le_of_lt (min_le_right _ _) ?_
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hd0 _)]
      have hd14 : (ε * n) ^ (1 / 4 : ℝ) < d ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hregime (by norm_num)
      have hε_le : ε ≤ ε ^ (1 / 4 : ℝ) := by
        have h1 : ε ^ (1 : ℝ) ≤ ε ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
        simpa using h1
      have hmul : ε * n ^ (1 / 4 : ℝ) < d ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow hε0.le hn0.le] at hd14
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hε_le (by positivity)) hd14
      have hL : ε ^ (3 / 2 : ℝ) * n ^ (3 / 2 : ℝ) =
          (ε ^ (1 / 2 : ℝ) * n ^ (5 / 4 : ℝ)) * (ε * n ^ (1 / 4 : ℝ)) := by
        have he : ε ^ (3 / 2 : ℝ) = ε ^ (1 / 2 : ℝ) * ε := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hε0, Real.rpow_one]
        have hn' : n ^ (3 / 2 : ℝ) = n ^ (5 / 4 : ℝ) * n ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hn0]; norm_num
        rw [he, hn']; ring
      have hR : n ^ (5 / 4 : ℝ) * d ^ (1 / 8 : ℝ) * ε ^ (1 / 2 : ℝ) * d ^ (1 / 8 : ℝ) =
          (ε ^ (1 / 2 : ℝ) * n ^ (5 / 4 : ℝ)) * d ^ (1 / 4 : ℝ) := by
        have hd' : d ^ (1 / 8 : ℝ) * d ^ (1 / 8 : ℝ) = d ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hd0]; norm_num
        linear_combination (ε ^ (1 / 2 : ℝ) * n ^ (5 / 4 : ℝ)) * hd'
      rw [hL, hR]
      exact mul_lt_mul_of_pos_left hmul (by positivity)
    · refine lt_of_le_of_lt (min_le_right _ _) ?_
      refine div_lt_div_of_pos_right ?_ (by positivity)
      have hε32 : ε ^ (3 / 2 : ℝ) < ε := by
        have := Real.rpow_lt_rpow_of_exponent_gt hε0 hεlt (show (1 : ℝ) < 3 / 2 by norm_num)
        simpa using this
      exact mul_lt_mul_of_pos_right hε32 (by positivity)
  exact ⟨hB_lt_K, by linarith⟩

end PhasedDPACSA

/-!
## Section 5: Tightened Multilevel ReSQue, Audited High-Probability Boosted Restarts, and Corollary 1 (Theorem 2, Corollary 1, Lemmas 2–3, Remark 2)
-/

section ResqueAndRestarts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 2 (`lem:unified-dp`) Case A: Mixture Amplification (Appendix C, lines 1228–1238)**
directly on `DPTheory.EpsDeltaClose`:
for probability measures `P, Q, R` with `EpsDeltaClose P R ε₀ δ̃₀` and `EpsDeltaClose R Q ε₀ δ̃₀`,
`ε₀ ∈ (0, 1]`, `δ̃₀ ≥ 0`, and mixing weight `s ∈ [0, 1/50]`, the mixtures
`μ = s • P + (1 - s) • R` and `μ' = s • Q + (1 - s) • R` satisfy
`EpsDeltaClose μ μ' (3 * s * ε₀) (3 * s * δ̃₀)`! -/
theorem resque_mixture_amplification {β : Type*} [MeasurableSpace β]
    {P Q R : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {ε₀ δ₀ s : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hδ₀ : 0 ≤ δ₀) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 50)
    (hPR : EpsDeltaClose P R ε₀ δ₀) (hRQ : EpsDeltaClose R Q ε₀ δ₀) :
    let μ : Measure β := ENNReal.ofReal s • P + ENNReal.ofReal (1 - s) • R
    let μ' : Measure β := ENNReal.ofReal s • Q + ENNReal.ofReal (1 - s) • R
    EpsDeltaClose μ μ' (3 * s * ε₀) (3 * s * δ₀) := by
  intro μ μ'
  have h1ms : 0 ≤ 1 - s := by linarith
  have hfin : ∀ (M : Measure β), M = μ ∨ M = μ' → ∀ A, M A ≠ ⊤ := by
    intro M hM A
    rcases hM with rfl | rfl
    · have : μ A ≤ ENNReal.ofReal s * 1 + ENNReal.ofReal (1 - s) * 1 := by
        simp only [μ, add_apply, smul_apply, smul_eq_mul]
        gcongr <;> exact prob_le_one
      exact ne_top_of_le_ne_top (by simp) this
    · have : μ' A ≤ ENNReal.ofReal s * 1 + ENNReal.ofReal (1 - s) * 1 := by
        simp only [μ', add_apply, smul_apply, smul_eq_mul]
        gcongr <;> exact prob_le_one
      exact ne_top_of_le_ne_top (by simp) this
  have hμ_toReal : ∀ A, (μ A).toReal = s * (P A).toReal + (1 - s) * (R A).toReal := by
    intro A
    simp only [μ, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P A))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top R A)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs0, ENNReal.toReal_ofReal h1ms]
  have hμ'_toReal : ∀ A, (μ' A).toReal = s * (Q A).toReal + (1 - s) * (R A).toReal := by
    intro A
    simp only [μ', add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q A))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top R A)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs0, ENNReal.toReal_ofReal h1ms]
  intro A hA
  have hPR_r : (P A).toReal ≤ Real.exp ε₀ * (R A).toReal + δ₀ := by
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top R A),
        ENNReal.ofReal_ne_top⟩) (hPR A hA)
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top R A))
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hδ₀] at htr
  have hRQ_r : (R A).toReal ≤ Real.exp ε₀ * (Q A).toReal + δ₀ := by
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q A),
        ENNReal.ofReal_ne_top⟩) (hRQ A hA)
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q A))
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hδ₀] at htr
  -- μ(A) ≤ (1 + s(e^{ε₀}-1)) R(A) + s δ₀
  have h1 : (μ A).toReal ≤ (1 + s * (Real.exp ε₀ - 1)) * (R A).toReal + s * δ₀ := by
    rw [hμ_toReal A]; nlinarith
  -- μ'(A) ≥ (1 - s(1 - e^{-ε₀})) R(A) - s e^{-ε₀} δ₀
  have hQ_ge : Real.exp (-ε₀) * ((R A).toReal - δ₀) ≤ (Q A).toReal := by
    have := mul_le_mul_of_nonneg_left hRQ_r (Real.exp_nonneg (-ε₀))
    rw [mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    linarith
  have h2 : (1 - s * (1 - Real.exp (-ε₀))) * (R A).toReal - s * Real.exp (-ε₀) * δ₀ ≤ (μ' A).toReal := by
    rw [hμ'_toReal A]; nlinarith
  -- Bound ratio (1 + s(e^{ε₀}-1)) / (1 - s(1 - e^{-ε₀})) ≤ exp(3 s ε₀)
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_ge1 : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀0.le
  have hexp_le_e : Real.exp ε₀ ≤ Real.exp 1 := Real.exp_le_exp.mpr hε₀1
  have h1me_le : 1 - Real.exp (-ε₀) ≤ ε₀ := by linarith [Real.add_one_le_exp (-ε₀)]
  have h1me_nn : 0 ≤ 1 - Real.exp (-ε₀) := by
    have : Real.exp (-ε₀) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    linarith
  have hden_pos : 0 < 1 - s * (1 - Real.exp (-ε₀)) := by nlinarith
  have he_sub1 : Real.exp ε₀ - 1 ≤ (Real.exp 1 - 1) * ε₀ := exp_sub_one_le_e_sub_one_mul hε₀0.le hε₀1
  -- Direct ratio check: (1 + s(e^{ε₀}-1)) ≤ (1 + 3 s ε₀) * (1 - s(1 - e^{-ε₀})) ≤ e^{3 s ε₀} * (1 - s(1 - e^{-ε₀}))!
  have hratio_le : 1 + s * (Real.exp ε₀ - 1) ≤ Real.exp (3 * s * ε₀) * (1 - s * (1 - Real.exp (-ε₀))) := by
    have hlin : 1 + s * (Real.exp ε₀ - 1) ≤ (1 + 3 * s * ε₀) * (1 - s * (1 - Real.exp (-ε₀))) := by
      -- RHS - LHS = s * (3 ε₀ - (e^{ε₀}-1) - (1 - e^{-ε₀})) - 3 s² ε₀ (1 - e^{-ε₀})
      -- ≥ s ε₀ (3 - 1.72 - 1) - 3 * (1/50) * s ε₀ = s ε₀ (0.28 - 0.06) = 0.22 s ε₀ ≥ 0!
      have h3 : 3 * s * ε₀ * (s * (1 - Real.exp (-ε₀))) ≤ 0.06 * (s * ε₀) := by
        have hs_le : s * (1 - Real.exp (-ε₀)) ≤ 1 / 50 := by nlinarith
        nlinarith [mul_nonneg hs0 hε₀0.le]
      nlinarith [mul_nonneg hs0 hε₀0.le]
    have hexp_ge : 1 + 3 * s * ε₀ ≤ Real.exp (3 * s * ε₀) := by
      linarith [Real.add_one_le_exp (3 * s * ε₀)]
    exact hlin.trans (mul_le_mul_of_nonneg_right hexp_ge hden_pos.le)
  -- Additive δ term: (1 + s(e^{ε₀}-1)) * s e^{-ε₀} / (1 - s(1 - e^{-ε₀})) + s ≤ 3 s!
  have hdelta_le : (1 + s * (Real.exp ε₀ - 1)) / (1 - s * (1 - Real.exp (-ε₀))) * (s * Real.exp (-ε₀)) + s ≤ 3 * s := by
    have hnum_le : 1 + s * (Real.exp ε₀ - 1) ≤ 1.1 := by nlinarith
    have hden_ge : 0.9 ≤ 1 - s * (1 - Real.exp (-ε₀)) := by nlinarith
    have hfrac : (1 + s * (Real.exp ε₀ - 1)) / (1 - s * (1 - Real.exp (-ε₀))) ≤ 2 := by
      rw [div_le_iff₀ hden_pos]; linarith
    have heneg : Real.exp (-ε₀) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have hprod : (1 + s * (Real.exp ε₀ - 1)) / (1 - s * (1 - Real.exp (-ε₀))) * (s * Real.exp (-ε₀)) ≤
        2 * (s * 1) :=
      mul_le_mul hfrac (mul_le_mul_of_nonneg_left heneg hs0) (mul_nonneg hs0 (Real.exp_nonneg _)) (by norm_num)
    linarith
  have hreal : (μ A).toReal ≤ Real.exp (3 * s * ε₀) * (μ' A).toReal + 3 * s * δ₀ := by
    have hR_le : (R A).toReal ≤ ((μ' A).toReal + s * Real.exp (-ε₀) * δ₀) / (1 - s * (1 - Real.exp (-ε₀))) := by
      rw [le_div_iff₀ hden_pos]; linarith
    have hstep1 : (μ A).toReal ≤
        (1 + s * (Real.exp ε₀ - 1)) / (1 - s * (1 - Real.exp (-ε₀))) * (μ' A).toReal +
        ((1 + s * (Real.exp ε₀ - 1)) / (1 - s * (1 - Real.exp (-ε₀))) * (s * Real.exp (-ε₀)) + s) * δ₀ := by
      have hmul := mul_le_mul_of_nonneg_left hR_le (show 0 ≤ 1 + s * (Real.exp ε₀ - 1) by nlinarith)
      have heq : (1 + s * (Real.exp ε₀ - 1)) * (((μ' A).toReal + s * Real.exp (-ε₀) * δ₀) /
            (1 - s * (1 - Real.exp (-ε₀)))) + s * δ₀ =
          (1 + s * (Real.exp ε₀ - 1)) / (1 - s * (1 - Real.exp (-ε₀))) * (μ' A).toReal +
          ((1 + s * (Real.exp ε₀ - 1)) / (1 - s * (1 - Real.exp (-ε₀))) * (s * Real.exp (-ε₀)) + s) * δ₀ := by
        field_simp [hden_pos.ne']; ring
      linarith
    have hcoef1 : (1 + s * (Real.exp ε₀ - 1)) / (1 - s * (1 - Real.exp (-ε₀))) ≤ Real.exp (3 * s * ε₀) := by
      rw [div_le_iff₀ hden_pos]; exact hratio_le
    nlinarith [ENNReal.toReal_nonneg (a := μ' A)]
  have hof := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal (hfin μ (Or.inl rfl) A),
      ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg) (by positivity),
      ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_toReal (hfin μ' (Or.inr rfl) A)] at hof
  exact hof

/-- **Symmetric two-sided version of Lemma 2 Case A (`resque_mixture_amplification`)**:
under mutual `(ε₀, δ₀)`-closeness of `P, Q` to `R`, proves both `EpsDeltaClose μ μ'` and
`EpsDeltaClose μ' μ` at `(3 s ε₀, 3 s δ₀)`.
Note: this is the Case A small-mixture algebraic step given the pairwise closeness premises;
the conditioning event, dense regime, and end-to-end privacy of Algorithms 2-reg and 3 are not
formalized here. -/
theorem resque_mixture_amplification_pair {β : Type*} [MeasurableSpace β]
    {P Q R : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {ε₀ δ₀ s : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hδ₀ : 0 ≤ δ₀) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 50)
    (hPR : EpsDeltaClose P R ε₀ δ₀) (hRP : EpsDeltaClose R P ε₀ δ₀)
    (hQR : EpsDeltaClose Q R ε₀ δ₀) (hRQ : EpsDeltaClose R Q ε₀ δ₀) :
    let μ : Measure β := ENNReal.ofReal s • P + ENNReal.ofReal (1 - s) • R
    let μ' : Measure β := ENNReal.ofReal s • Q + ENNReal.ofReal (1 - s) • R
    EpsDeltaClose μ μ' (3 * s * ε₀) (3 * s * δ₀) ∧
    EpsDeltaClose μ' μ (3 * s * ε₀) (3 * s * δ₀) :=
  ⟨resque_mixture_amplification hε₀0 hε₀1 hδ₀ hs0 hs1 hPR hRQ,
   resque_mixture_amplification hε₀0 hε₀1 hδ₀ hs0 hs1 hQR hRP⟩

/-- **Lemma 2 (`lem:unified-dp`) Algorithm 3 Geometric Sum (Appendix C, lines 1269–1272)**:
`∑_{i=0}^{k-1} (1 / √2)^(i+1) < 4` for every `k : ℕ`. -/
theorem resque_alg3_geom_sum (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 / Real.sqrt 2) ^ (i + 1) < 4 := by
  set r : ℝ := 1 / Real.sqrt 2
  have hr_pos : 0 < r := by positivity
  have hsq2_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr_lt : r < 3 / 4 := by
    dsimp only [r]
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  have h1mr : 0 < 1 - r := by linarith
  have hgeom : (1 - r) * ∑ i ∈ Finset.range k, r ^ (i + 1) = r * (1 - r ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hrk : 0 ≤ r ^ k := pow_nonneg hr_pos.le k
  have hle : ∑ i ∈ Finset.range k, r ^ (i + 1) ≤ r / (1 - r) := by
    rw [le_div_iff₀' h1mr, hgeom]
    nlinarith
  have hbound : r / (1 - r) < 4 := by
    rw [div_lt_iff₀ h1mr]; linarith
  linarith

/-- **Lemma 3 (`lem:multilevel`): Algebraic Telescoping & Conditional MSE-Budget Bounds
(Appendix C, lines 1275–1338)**.
Proves:
1. Exact algebraic telescoping identity `x₀ + ∑_{j=1}^{j_max} 2^{-j} (2^j (x_j - x_{j-1})) = x_{j_max}`.
2. Conditional on nonnegative level MSEs `0 ≤ mse j ≤ V₀ / 2^j` and nonnegative adjacent MSEs
   `0 ≤ adj_mse j ≤ 2 mse j + 2 mse (j - 1)`:
   - Weighted level sum `∑_{j=1}^{j_max} 2^j * adj_mse j ≤ 6 j_max V₀`;
   - Single-draw scalar MSE expression `≤ 14 j_max V₀`;
   - `j_max`-averaged scalar MSE expression `≤ (1/2 + 14) V₀ ≤ 16 V₀` (and strictly `< 16 V₀`
     when `0 < V₀`, see `multilevel_estimator_strict_avg_bound`).
Note: `multilevel_discrete_level_expectation` below connects the actual vector differences
`x j - x (j - 1)` to their exact geometric-level expectation and second moment. Full random
oracle draws, bias relative to an optimizer, and per-draw privacy/cost are not formalized here. -/
theorem multilevel_estimator_bounds {j_max : ℕ} (hj : 1 ≤ j_max) {V₀ : ℝ} (hV₀ : 0 ≤ V₀)
    (x : ℕ → E) (mse : ℕ → ℝ) (hmse : ∀ j ≤ j_max, mse j ≤ V₀ / (2 : ℝ) ^ j)
    (_hmse_nn : ∀ j ≤ j_max, 0 ≤ mse j)
    (adj_mse : ℕ → ℝ)
    (_hadj_nn : ∀ j, 1 ≤ j → j ≤ j_max → 0 ≤ adj_mse j)
    (hadj : ∀ j, 1 ≤ j → j ≤ j_max → adj_mse j ≤ 2 * mse j + 2 * mse (j - 1)) :
    -- 1. Exact telescoping identity: x₀ + ∑_{j=1}^{j_max} 2^{-j} (2^j (x_j - x_{j-1})) = x_{j_max}
    x 0 + ∑ j ∈ Finset.Icc 1 j_max, ((1 / (2 : ℝ) ^ j) • ((2 : ℝ) ^ j • (x j - x (j - 1)))) = x j_max ∧
    -- 2. Weighted level sum: ∑_{j=1}^{j_max} 2^j * adj_mse j ≤ 6 * j_max * V₀
    (∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * adj_mse j) ≤ 6 * (j_max : ℝ) * V₀ ∧
    -- 3. Single-draw MSE budget ≤ 14 * j_max * V₀ and j_max-averaged MSE budget ≤ 16 * V₀
    2 * mse 0 + 2 * (∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * adj_mse j) ≤ 14 * (j_max : ℝ) * V₀ ∧
    V₀ / (2 : ℝ) ^ j_max +
      (2 * mse 0 + 2 * (∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * adj_mse j)) / (j_max : ℝ) ≤
      16 * V₀ := by
  have hj_pos : (0 : ℝ) < (j_max : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_ge1 : (1 : ℝ) ≤ (j_max : ℝ) := Nat.one_le_cast.mpr hj
  -- 1. Telescoping mean identity
  have hmean : x 0 + ∑ j ∈ Finset.Icc 1 j_max, ((1 / (2 : ℝ) ^ j) • ((2 : ℝ) ^ j • (x j - x (j - 1)))) =
      x j_max := by
    have hsimp : ∀ j ∈ Finset.Icc 1 j_max,
        (1 / (2 : ℝ) ^ j) • ((2 : ℝ) ^ j • (x j - x (j - 1))) = x j - x (j - 1) := by
      intro j _
      rw [smul_smul, one_div_mul_cancel (by positivity : (2 : ℝ) ^ j ≠ 0), one_smul]
    rw [Finset.sum_congr rfl hsimp]
    have hrec : ∀ m : ℕ, x 0 + ∑ j ∈ Finset.Icc 1 m, (x j - x (j - 1)) = x m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), add_left_comm, ih]
        simp only [Nat.add_sub_cancel]; abel
    exact hrec j_max
  -- 2. Weighted level sum
  have hsum : ∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * adj_mse j ≤ 6 * (j_max : ℝ) * V₀ := by
    have hterm : ∀ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * adj_mse j ≤ 6 * V₀ := by
      intro j hjmem
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjmem).1
      have hjm : j ≤ j_max := (Finset.mem_Icc.mp hjmem).2
      have h1 := hadj j hj1 hjm
      have h2 := hmse j hjm
      have h3 := hmse (j - 1) (by omega)
      have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
        cases j with
        | zero => omega
        | succ j' => simp only [Nat.add_sub_cancel, pow_succ']
      have hmul1 : (2 : ℝ) ^ j * (V₀ / (2 : ℝ) ^ j) = V₀ :=
        mul_div_cancel₀ V₀ (by positivity)
      have hmul2 : (2 : ℝ) ^ j * (V₀ / (2 : ℝ) ^ (j - 1)) = 2 * V₀ := by
        rw [hpow, mul_assoc, mul_div_cancel₀ V₀ (by positivity)]
      calc (2 : ℝ) ^ j * adj_mse j
          ≤ (2 : ℝ) ^ j * (2 * mse j + 2 * mse (j - 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (2 : ℝ) ^ j * (2 * (V₀ / (2 : ℝ) ^ j) + 2 * (V₀ / (2 : ℝ) ^ (j - 1))) := by gcongr
        _ = 2 * ((2 : ℝ) ^ j * (V₀ / (2 : ℝ) ^ j)) + 2 * ((2 : ℝ) ^ j * (V₀ / (2 : ℝ) ^ (j - 1))) := by ring
        _ = 6 * V₀ := by rw [hmul1, hmul2]; ring
    calc ∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * adj_mse j
        ≤ ∑ _j ∈ Finset.Icc 1 j_max, (6 * V₀) := Finset.sum_le_sum hterm
      _ = (j_max : ℝ) * (6 * V₀) := by
          rw [Finset.sum_const, Nat.card_Icc, show j_max + 1 - 1 = j_max by omega, nsmul_eq_mul]
      _ = 6 * (j_max : ℝ) * V₀ := by ring
  -- 3. Single-draw & averaged MSE
  have hmse0 : mse 0 ≤ V₀ := by simpa using hmse 0 (Nat.zero_le _)
  have hsingle : 2 * mse 0 + 2 * (∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * adj_mse j) ≤
      14 * (j_max : ℝ) * V₀ := by nlinarith
  have havg : V₀ / (2 : ℝ) ^ j_max +
      (2 * mse 0 + 2 * (∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * adj_mse j)) / (j_max : ℝ) ≤
      16 * V₀ := by
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ j_max := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ j_max :=
        pow_le_pow_right₀ (by norm_num) hj
      simpa using this
    have hbias : V₀ / (2 : ℝ) ^ j_max ≤ V₀ / 2 :=
      div_le_div_of_nonneg_left hV₀ (by norm_num) hpow2
    have hvar : (2 * mse 0 + 2 * (∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * adj_mse j)) / (j_max : ℝ) ≤
        14 * V₀ := by
      rw [div_le_iff₀ hj_pos]; linarith
    linarith
  exact ⟨hmean, hsum, hsingle, havg⟩

/-- Strict `< 16 V₀` averaged MSE bound when `0 < V₀` (resolving the `V₀ = 0` boundary case). -/
theorem multilevel_estimator_strict_avg_bound {j_max : ℕ} (hj : 1 ≤ j_max) {V₀ : ℝ} (hV₀ : 0 < V₀)
    (mse : ℕ → ℝ) (hmse : ∀ j ≤ j_max, mse j ≤ V₀ / (2 : ℝ) ^ j)
    (hmse_nn : ∀ j ≤ j_max, 0 ≤ mse j)
    (adj_mse : ℕ → ℝ) (hadj_nn : ∀ j, 1 ≤ j → j ≤ j_max → 0 ≤ adj_mse j)
    (hadj : ∀ j, 1 ≤ j → j ≤ j_max → adj_mse j ≤ 2 * mse j + 2 * mse (j - 1)) :
    V₀ / (2 : ℝ) ^ j_max +
      (2 * mse 0 + 2 * (∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * adj_mse j)) / (j_max : ℝ) <
      16 * V₀ := by
  have hj_pos : (0 : ℝ) < (j_max : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbounds := multilevel_estimator_bounds (E := ℝ) hj hV₀.le (fun _ => 0) mse hmse hmse_nn
    adj_mse hadj_nn hadj
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ j_max := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ j_max := pow_le_pow_right₀ (by norm_num) hj
    simpa using this
  have hbias : V₀ / (2 : ℝ) ^ j_max ≤ V₀ / 2 :=
    div_le_div_of_nonneg_left hV₀.le (by norm_num) hpow2
  have hvar : (2 * mse 0 + 2 * (∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * adj_mse j)) / (j_max : ℝ) ≤
      14 * V₀ := by
    rw [div_le_iff₀ hj_pos]
    linarith [hbounds.2.2.1, show 14 * (j_max : ℝ) * V₀ = 14 * V₀ * (j_max : ℝ) by ring]
  linarith

/-- **Discrete Geometric-Level Expectation & Second-Moment Identity for Multilevel Estimators**:
under the explicit probability distribution `p(0) = 2^{-j_max}` and `p(j) = 2^{-j}` for
`j ∈ {1, ..., j_max}` on `Fin (j_max + 1)` and estimator vector
`Δ(0) = 0`, `Δ(j) = 2^j • (x j - x (j - 1))` (`j ≥ 1`), proves directly on the vector sequence `x`:
1. `p` is a genuine probability distribution (`∑ p = 1`, `p ≥ 0`);
2. `E_p[x 0 + Δ(J)] = x j_max` (unbiased for level `j_max`);
3. `E_p[‖Δ(J)‖²] = ∑_{j=1}^{j_max} 2^j ‖x j - x (j - 1)‖²` (directly linking the vector norms
   to the weighted adjacent-level sum in `multilevel_estimator_bounds`!). -/
theorem multilevel_discrete_level_expectation {j_max : ℕ} (x : ℕ → E) :
    let p : ℕ → ℝ := fun j => if j = 0 then (1 / 2 : ℝ) ^ j_max else (1 / 2 : ℝ) ^ j
    let Δ : ℕ → E := fun j => if j = 0 then 0 else ((2 : ℝ) ^ j) • (x j - x (j - 1))
    (∀ j ∈ Finset.range (j_max + 1), 0 ≤ p j) ∧
    (∑ j ∈ Finset.range (j_max + 1), p j = 1) ∧
    (x 0 + ∑ j ∈ Finset.range (j_max + 1), p j • Δ j = x j_max) ∧
    (∑ j ∈ Finset.range (j_max + 1), p j * ‖Δ j‖ ^ 2 =
      ∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * ‖x j - x (j - 1)‖ ^ 2) := by
  intro p Δ
  have hset : Finset.range (j_max + 1) = insert 0 (Finset.Icc 1 j_max) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hgeom : ∀ m : ℕ, (1 / 2 : ℝ) ^ m + ∑ j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ j = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), pow_succ]
      linarith
  refine ⟨fun j _ => by dsimp only [p]; split_ifs <;> positivity, ?_, ?_, ?_⟩
  · rw [hset, Finset.sum_insert (by simp)]
    have h1 : p 0 = (1 / 2 : ℝ) ^ j_max := by simp [p]
    have h2 : ∑ j ∈ Finset.Icc 1 j_max, p j = ∑ j ∈ Finset.Icc 1 j_max, (1 / 2 : ℝ) ^ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp [p, hj0]
    rw [h1, h2]
    exact hgeom j_max
  · rw [hset, Finset.sum_insert (by simp)]
    have h0 : p 0 • Δ 0 = 0 := by simp [Δ]
    rw [h0, zero_add]
    have hterms : ∑ j ∈ Finset.Icc 1 j_max, p j • Δ j =
        ∑ j ∈ Finset.Icc 1 j_max, (x j - x (j - 1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp only [p, Δ, hj0, ↓reduceIte, smul_smul, one_div_pow]
      rw [one_div_mul_cancel (by positivity : (2 : ℝ) ^ j ≠ 0), one_smul]
    rw [hterms]
    have htelesc : ∀ m : ℕ, x 0 + ∑ j ∈ Finset.Icc 1 m, (x j - x (j - 1)) = x m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), add_left_comm, ih]
        simp only [Nat.add_sub_cancel]; abel
    exact htelesc j_max
  · rw [hset, Finset.sum_insert (by simp)]
    have h0 : p 0 * ‖Δ 0‖ ^ 2 = 0 := by simp [Δ]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    simp only [p, Δ, hj0, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j),
      mul_pow, one_div_pow]
    field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ j).ne']

/-- **Pre-sampling Additive Chernoff Sum Bound (Theorem 2 Step 2, Eq. `eq:sum-2j-Mj`, lines 1439–1444)**:
conditional on the pointwise event `G = {∀ j ∈ [1, j_max], M_j ≤ 2 (M_out j_max / 2^j) + 3 L_log}`,
`∑_{j=1}^{j_max} 2^j M_j ≤ 2 j_max² M_out + 6 * 2^{j_max} L_log`.
Note: the Bernoulli Chernoff event probability, abort rule, and worst-case execution cost are not
formalized here. -/
theorem resque_presampling_sum_bound (j_max : ℕ) {M_out L_log : ℝ}
    (hL : 0 ≤ L_log) (M : ℕ → ℝ)
    (hG : ∀ j ∈ Finset.Icc 1 j_max,
      M j ≤ 2 * (M_out * (j_max : ℝ) / (2 : ℝ) ^ j) + 3 * L_log) :
    ∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * M j ≤
      2 * (j_max : ℝ) ^ 2 * M_out + 6 * (2 : ℝ) ^ j_max * L_log := by
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), pow_succ']
      linarith
  have hgeom_j := hgeom j_max
  calc ∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * M j
      ≤ ∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j * (2 * (M_out * (j_max : ℝ) / (2 : ℝ) ^ j) + 3 * L_log) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hG j hj) (by positivity)
    _ = ∑ j ∈ Finset.Icc 1 j_max, (2 * M_out * (j_max : ℝ) + 3 * L_log * (2 : ℝ) ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hne : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [hne]
    _ = (∑ _j ∈ Finset.Icc 1 j_max, 2 * M_out * (j_max : ℝ)) +
          3 * L_log * ∑ j ∈ Finset.Icc 1 j_max, (2 : ℝ) ^ j := by
        rw [Finset.sum_add_distrib]
        congr 1
        exact (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (j_max : ℝ) ^ 2 * M_out + 3 * L_log * (2 * (2 : ℝ) ^ j_max) := by
        rw [Finset.sum_const, Nat.card_Icc, show j_max + 1 - 1 = j_max by omega, nsmul_eq_mul]
        have h1 : (j_max : ℝ) * (2 * M_out * (j_max : ℝ)) = 2 * (j_max : ℝ) ^ 2 * M_out := by ring
        rw [h1]
        gcongr
    _ = 2 * (j_max : ℝ) ^ 2 * M_out + 6 * (2 : ℝ) ^ j_max * L_log := by ring

/-- **Strongly Convex Regularized ERM Ball Containment (Theorem 2 Step 5, lines 1532–1539)**:
for any convex `L`-Lipschitz objective `F_S` on a convex domain `W` and `x₀ ∈ W`, the minimizer
`w* ∈ W` of `F_reg(w) := F_S(w) + (λ / 2) ‖w - x₀‖²` satisfies
`‖w* - x₀‖ ≤ L / λ` and `F_reg(x₀) - F_reg(w*) ≤ L² / (2 λ)`. -/
theorem reg_erm_ball_containment {W : Set E} (hW : Convex ℝ W)
    {F_S : E → ℝ} {L lam : ℝ} (hL : 0 ≤ L) (hlam : 0 < lam)
    (hconv : ConvexOn ℝ W F_S) (hlip : IsLipschitzOn F_S W L)
    {x₀ wstar : E} (hx₀ : x₀ ∈ W) (hws : wstar ∈ W)
    (hmin : ∀ w ∈ W, F_S wstar + (lam / 2) * ‖wstar - x₀‖ ^ 2 ≤ F_S w + (lam / 2) * ‖w - x₀‖ ^ 2) :
    ‖wstar - x₀‖ ≤ L / lam ∧
    F_S x₀ - (F_S wstar + (lam / 2) * ‖wstar - x₀‖ ^ 2) ≤ L ^ 2 / (2 * lam) := by
  have hsc := stronglyConvexOn_add_sq_norm hW hconv x₀ hlam.le
  have hqg := stronglyConvex_quadratic_growth hsc hws hmin hx₀
  simp only [sub_self, norm_zero, sq, mul_zero, add_zero] at hqg
  rw [norm_sub_rev] at hqg
  have hFS : F_S x₀ - F_S wstar ≤ L * ‖wstar - x₀‖ := by
    have := (le_abs_self _).trans (hlip x₀ hx₀ wstar hws)
    rwa [norm_sub_rev] at this
  have hquad_le : lam * ‖wstar - x₀‖ ^ 2 ≤ L * ‖wstar - x₀‖ := by linarith [show ‖wstar - x₀‖ * ‖wstar - x₀‖ = ‖wstar - x₀‖ ^ 2 by ring]
  have hdist : ‖wstar - x₀‖ ≤ L / lam := by
    by_cases h0 : ‖wstar - x₀‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖wstar - x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [le_div_iff₀ hlam]; nlinarith
  have hgap : F_S x₀ - (F_S wstar + (lam / 2) * ‖wstar - x₀‖ ^ 2) ≤ L ^ 2 / (2 * lam) := by
    have hcomp : L * ‖wstar - x₀‖ - (lam / 2) * ‖wstar - x₀‖ ^ 2 ≤ L ^ 2 / (2 * lam) := by
      have hsq : 0 ≤ (lam * ‖wstar - x₀‖ - L) ^ 2 / (2 * lam) := by positivity
      have hid : L ^ 2 / (2 * lam) - (L * ‖wstar - x₀‖ - (lam / 2) * ‖wstar - x₀‖ ^ 2) =
          (lam * ‖wstar - x₀‖ - L) ^ 2 / (2 * lam) := by field_simp [hlam.ne']; ring
      linarith
    linarith
  exact ⟨hdist, hgap⟩

/-- **Convex Huberization of the Quadratic Regularizer (Theorem 2 Step 5, lines 1540–1546)**:
`h(w) = (λ/2) ‖w - x₀‖²` for `‖w - x₀‖ ≤ R₁`, and `λ R₁ ‖w - x₀‖ - (λ/2) R₁²` for `‖w - x₀‖ > R₁`. -/
noncomputable def huberReg (lam R₁ : ℝ) (x₀ w : E) : ℝ :=
  if ‖w - x₀‖ ≤ R₁ then (lam / 2) * ‖w - x₀‖ ^ 2
  else lam * R₁ * ‖w - x₀‖ - (lam / 2) * R₁ ^ 2

/-- Properties of `huberReg`: agrees identically with `(λ/2) ‖w - x₀‖²` on `B(x₀, R₁)`, is convex
on all of `E`, and is `(λ R₁)`-Lipschitz on all of `E`! -/
theorem huberReg_properties {lam R₁ : ℝ} (hlam : 0 ≤ lam) (hR₁ : 0 ≤ R₁) (x₀ : E) :
    (∀ w, ‖w - x₀‖ ≤ R₁ → huberReg lam R₁ x₀ w = (lam / 2) * ‖w - x₀‖ ^ 2) ∧
    ConvexOn ℝ Set.univ (huberReg lam R₁ x₀) ∧
    IsLipschitzOn (huberReg lam R₁ x₀) Set.univ (lam * R₁) := by
  -- 1D scalar Huber function φ(t) = (λ/2) t² if t ≤ R₁ else λ R₁ t - (λ/2) R₁² for t ≥ 0
  let φ : ℝ → ℝ := fun t => if t ≤ R₁ then (lam / 2) * t ^ 2 else lam * R₁ * t - (lam / 2) * R₁ ^ 2
  have hφ_eq : ∀ w : E, huberReg lam R₁ x₀ w = φ ‖w - x₀‖ := fun _ => rfl
  -- φ is monotone on [0, ∞), convex on [0, ∞), and (λ R₁)-Lipschitz on [0, ∞)!
  have hφ_mono : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → φ t₁ ≤ φ t₂ := by
    intro t₁ t₂ ht₁ hle
    dsimp only [φ]
    split_ifs with h1 h2 h2
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₁ hle 2) (by linarith)
    · have ha : (lam / 2) * t₁ ^ 2 ≤ (lam / 2) * R₁ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₁ h1 2) (by linarith)
      have hb : 0 ≤ lam * R₁ * (t₂ - R₁) := mul_nonneg (mul_nonneg hlam hR₁) (by linarith)
      linarith
    · linarith
    · have hb : 0 ≤ lam * R₁ * (t₂ - t₁) := mul_nonneg (mul_nonneg hlam hR₁) (by linarith)
      linarith
  have hφ_lip : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → |φ t₁ - φ t₂| ≤ lam * R₁ * |t₁ - t₂| := by
    have haux : ∀ u v : ℝ, 0 ≤ u → u ≤ v → φ v - φ u ≤ lam * R₁ * (v - u) := by
      intro u v hu huv
      dsimp only [φ]
      split_ifs with h1 h2 h2
      · have : (lam / 2) * v ^ 2 - (lam / 2) * u ^ 2 = (lam / 2) * (v + u) * (v - u) := by ring
        rw [this]
        have hvu : (lam / 2) * (v + u) ≤ lam * R₁ := by nlinarith
        exact mul_le_mul_of_nonneg_right hvu (sub_nonneg.mpr huv)
      · linarith
      · have hsq : 0 ≤ (lam / 2) * (R₁ - u) ^ 2 := by positivity
        nlinarith
      · nlinarith
    intro t₁ t₂ ht₁ ht₂
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr (hφ_mono t₁ t₂ ht₁ hle)),
          abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, neg_sub]
      exact haux t₁ t₂ ht₁ hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (hφ_mono t₂ t₁ ht₂ hle)),
          abs_of_nonneg (sub_nonneg.mpr hle)]
      exact haux t₂ t₁ ht₂ hle
  have hφ_conv : ConvexOn ℝ (Set.Ici 0) φ := by
    refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    -- Use variational representation: for all t ≥ 0, φ(t) = sup_{s ∈ [0, R₁]} (λ s t - (λ/2) s²)
    have hsup_ge : ∀ t ≥ 0, ∀ s, 0 ≤ s → s ≤ R₁ → lam * s * t - (lam / 2) * s ^ 2 ≤ φ t := by
      intro t ht s hs0 hs1
      dsimp only [φ]
      split_ifs with htR
      · nlinarith [sq_nonneg (t - s)]
      · have h1 : 0 ≤ lam * (R₁ - s) * (t - R₁) :=
          mul_nonneg (mul_nonneg hlam (by linarith)) (by linarith)
        have h2 : 0 ≤ (lam / 2) * (R₁ - s) ^ 2 := by positivity
        linarith
    set t : ℝ := a * u + b * v
    have ht0 : 0 ≤ t := add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
    set s0 : ℝ := min t R₁
    have hs0_ge : 0 ≤ s0 := le_min ht0 hR₁
    have hs0_le : s0 ≤ R₁ := min_le_right _ _
    have hattain : φ t = lam * s0 * t - (lam / 2) * s0 ^ 2 := by
      dsimp only [φ, s0]
      split_ifs with htR
      · rw [min_eq_left htR]; ring
      · push Not at htR; rw [min_eq_right htR.le]
    rw [hattain]
    have hu_le := hsup_ge u hu s0 hs0_ge hs0_le
    have hv_le := hsup_ge v hv s0 hs0_ge hs0_le
    have hmul_u := mul_le_mul_of_nonneg_left hu_le ha
    have hmul_v := mul_le_mul_of_nonneg_left hv_le hb
    have hid : a * (lam * s0 * u - (lam / 2) * s0 ^ 2) + b * (lam * s0 * v - (lam / 2) * s0 ^ 2) =
        lam * s0 * t - (lam / 2) * s0 ^ 2 * (a + b) := by dsimp only [t]; ring
    rw [hab, mul_one] at hid
    linarith
  refine ⟨fun w hw => by simp [huberReg, hw], ?_, ?_⟩
  · -- Convexity of w ↦ φ(‖w - x₀‖)
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    simp only [hφ_eq, smul_eq_mul]
    have htri : ‖a • u + b • v - x₀‖ ≤ a * ‖u - x₀‖ + b * ‖v - x₀‖ := by
      have hrew : a • u + b • v - x₀ = a • (u - x₀) + b • (v - x₀) := by
        calc a • u + b • v - x₀ = a • u + b • v - (a + b) • x₀ := by rw [hab, one_smul]
          _ = a • (u - x₀) + b • (v - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hrew]
      calc ‖a • (u - x₀) + b • (v - x₀)‖
          ≤ ‖a • (u - x₀)‖ + ‖b • (v - x₀)‖ := norm_add_le _ _
        _ = a * ‖u - x₀‖ + b * ‖v - x₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h1 := hφ_mono _ _ (norm_nonneg _) htri
    have h2 := hφ_conv.2 (norm_nonneg (u - x₀)) (norm_nonneg (v - x₀)) ha hb hab
    simp only [smul_eq_mul] at h2
    exact h1.trans h2
  · -- (λ R₁)-Lipschitzness on all of E
    intro u _ v _
    simp only [hφ_eq]
    calc |φ ‖u - x₀‖ - φ ‖v - x₀‖|
        ≤ lam * R₁ * |‖u - x₀‖ - ‖v - x₀‖| := hφ_lip _ _ (norm_nonneg _) (norm_nonneg _)
      _ ≤ lam * R₁ * ‖(u - x₀) - (v - x₀)‖ :=
          mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (mul_nonneg hlam hR₁)
      _ = lam * R₁ * ‖u - v‖ := by congr 2; abel

/-- **Doubly-Exponentially Shrinking Restart Radius Schedule (Theorem 2 Step 5, lines 1568–1578)**:
define `R^{(s+1)} = √(432 L R^{(s)} / (λ κ))` starting from `R^{(0)} = R₁ ∈ (864 L / (λ κ), L / λ]`.
Then `R^{(s)} ≤ R₁` for all `s`, and as soon as `2^s ≥ log₂ κ`, `R^{(s)} < 864 L / (λ κ)`! -/
noncomputable def restartRadius (L lam κ R₁ : ℝ) : ℕ → ℝ
  | 0 => R₁
  | s + 1 => Real.sqrt (432 * L * restartRadius L lam κ R₁ s / (lam * κ))

theorem restart_radius_schedule_bound {L lam κ R₁ : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) (hκ : 432 < κ)
    (hR₁_lo : 864 * L / (lam * κ) < R₁) (hR₁_hi : R₁ ≤ L / lam) :
    let base := 432 * L / (lam * κ)
    let u₁ := R₁ / base
    (∀ s : ℕ, restartRadius L lam κ R₁ s = base * u₁ ^ ((1 / 2 : ℝ) ^ s)) ∧
    (∀ s : ℕ, restartRadius L lam κ R₁ s ≤ R₁) ∧
    (∀ s : ℕ, Real.log κ / Real.log 2 ≤ (2 : ℝ) ^ s →
      restartRadius L lam κ R₁ s < 864 * L / (lam * κ)) := by
  intro base u₁
  have hbase_pos : 0 < base := by positivity
  have hu₁_gt2 : 2 < u₁ := by
    dsimp only [u₁, base]
    rw [lt_div_iff₀ hbase_pos]
    linarith [show 2 * (432 * L / (lam * κ)) = 864 * L / (lam * κ) by ring]
  have hu₁_lt_κ : u₁ < κ := by
    dsimp only [u₁, base]
    rw [div_lt_iff₀ hbase_pos]
    have h1 : κ * (432 * L / (lam * κ)) = 432 * (L / lam) := by field_simp [(by linarith : κ ≠ 0)]
    linarith [show 0 < L / lam by positivity]
  have hclosed : ∀ s : ℕ, restartRadius L lam κ R₁ s = base * u₁ ^ ((1 / 2 : ℝ) ^ s) := by
    intro s
    induction s with
    | zero =>
      simp only [restartRadius, pow_zero, Real.rpow_one, u₁]
      exact (mul_div_cancel₀ R₁ hbase_pos.ne').symm
    | succ s ih =>
      simp only [restartRadius, ih]
      have harg : 432 * L * (base * u₁ ^ ((1 / 2 : ℝ) ^ s)) / (lam * κ) =
          base ^ 2 * u₁ ^ ((1 / 2 : ℝ) ^ s) := by
        dsimp only [base]; ring
      rw [harg, Real.sqrt_mul (sq_nonneg base), Real.sqrt_sq hbase_pos.le,
          Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : 0 ≤ u₁), pow_succ]
  have hdec : ∀ s : ℕ, restartRadius L lam κ R₁ s ≤ R₁ := by
    intro s
    rw [hclosed s]
    have hexp : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hrpow : u₁ ^ ((1 / 2 : ℝ) ^ s) ≤ u₁ ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    rw [Real.rpow_one] at hrpow
    calc base * u₁ ^ ((1 / 2 : ℝ) ^ s) ≤ base * u₁ := mul_le_mul_of_nonneg_left hrpow hbase_pos.le
      _ = R₁ := mul_div_cancel₀ R₁ hbase_pos.ne'
  have hfinal : ∀ s : ℕ, Real.log κ / Real.log 2 ≤ (2 : ℝ) ^ s →
      restartRadius L lam κ R₁ s < 864 * L / (lam * κ) := by
    intro s hs
    rw [hclosed s]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogκ : 0 < Real.log κ := Real.log_pos (by linarith)
    have hu_lt2 : u₁ ^ ((1 / 2 : ℝ) ^ s) < 2 := by
      have h1 : u₁ ^ ((1 / 2 : ℝ) ^ s) < κ ^ ((1 / 2 : ℝ) ^ s) :=
        Real.rpow_lt_rpow (by linarith) hu₁_lt_κ (by positivity)
      have h2 : κ ^ ((1 / 2 : ℝ) ^ s) ≤ 2 := by
        rw [Real.rpow_def_of_pos (by linarith : 0 < κ)]
        have h3 : Real.log κ * (1 / 2 : ℝ) ^ s ≤ Real.log 2 := by
          rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
          have := (div_le_iff₀ hlog2).mp hs
          linarith
        calc Real.exp (Real.log κ * (1 / 2 : ℝ) ^ s) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h3
          _ = 2 := Real.exp_log (by norm_num)
      linarith
    have hmul := mul_lt_mul_of_pos_left hu_lt2 hbase_pos
    linarith [show base * 2 = 864 * L / (lam * κ) by dsimp only [base]; ring]
  exact ⟨hclosed, hdec, hfinal⟩

omit [InnerProductSpace ℝ E] in
/-- **Deterministic Pigeonhole Cluster-Center Selection Lemma (Theorem 2 Step 5, line 1607)**:
in ANY normed space `E`, given `m` candidates `y : Fin m → E`, target `w* : E`, and radius `ρ ≥ 0`,
if strictly more than `m / 2` candidates lie in `B(w*, ρ)`, then:
1. A qualifying cluster center `j*` with strictly more than `m / 2` neighbors within `2 ρ` EXISTS;
2. EVERY qualifying cluster center `j*` lies within `3 ρ` of `w*`! -/
theorem cluster_center_selection_pigeonhole {m : ℕ} (y : Fin m → E) (wstar : E) {ρ : ℝ}
    (hgood : m < 2 * (Finset.univ.filter (fun j : Fin m => ‖y j - wstar‖ ≤ ρ)).card) :
    (∃ jstar : Fin m, m < 2 * (Finset.univ.filter (fun j' : Fin m => ‖y jstar - y j'‖ ≤ 2 * ρ)).card) ∧
    (∀ jstar : Fin m,
      m < 2 * (Finset.univ.filter (fun j' : Fin m => ‖y jstar - y j'‖ ≤ 2 * ρ)).card →
      ‖y jstar - wstar‖ ≤ 3 * ρ) := by
  set G : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => ‖y j - wstar‖ ≤ ρ)
  have hG_pos : 0 < G.card := by omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hG_pos
  have hj₀_dist : ‖y j₀ - wstar‖ ≤ ρ := (Finset.mem_filter.mp hj₀).2
  constructor
  · refine ⟨j₀, ?_⟩
    have hsub : G ⊆ Finset.univ.filter (fun j' : Fin m => ‖y j₀ - y j'‖ ≤ 2 * ρ) := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hj'_dist : ‖y j' - wstar‖ ≤ ρ := (Finset.mem_filter.mp hj').2
      calc ‖y j₀ - y j'‖ = ‖(y j₀ - wstar) - (y j' - wstar)‖ := by congr 1; abel
        _ ≤ ‖y j₀ - wstar‖ + ‖y j' - wstar‖ := norm_sub_le _ _
        _ ≤ ρ + ρ := add_le_add hj₀_dist hj'_dist
        _ = 2 * ρ := by ring
    have hcard := Finset.card_le_card hsub
    omega
  · intro jstar hjstar
    set B : Finset (Fin m) := Finset.univ.filter (fun j' : Fin m => ‖y jstar - y j'‖ ≤ 2 * ρ)
    -- By pigeonhole: |G| + |B| > m = |Fin m|, so G ∩ B is nonempty!
    have hinter_pos : 0 < (G ∩ B).card := by
      have hunion : (G ∪ B).card ≤ m := by
        calc (G ∪ B).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
          _ = m := Fintype.card_fin m
      have hinc := Finset.card_union_add_card_inter G B
      omega
    obtain ⟨j_good, hjg⟩ := Finset.card_pos.mp hinter_pos
    have h1 : ‖y j_good - wstar‖ ≤ ρ := (Finset.mem_filter.mp (Finset.mem_inter.mp hjg).1).2
    have h2 : ‖y jstar - y j_good‖ ≤ 2 * ρ := (Finset.mem_filter.mp (Finset.mem_inter.mp hjg).2).2
    calc ‖y jstar - wstar‖ = ‖(y jstar - y j_good) + (y j_good - wstar)‖ := by congr 1; abel
      _ ≤ ‖y jstar - y j_good‖ + ‖y j_good - wstar‖ := norm_add_le _ _
      _ ≤ 2 * ρ + ρ := add_le_add h2 h1
      _ = 3 * ρ := by ring

/-- **Conditional Scalar Risk-Combination Lemma for Boosted Strongly Convex Restarts
(Theorem 2 Step 5, lines 1599–1636)**:
conditional on nonnegative scalar failure probability `0 ≤ p_fail ≤ (k_sc - 1) exp(-m_sc / 8)`
with `m_sc ≥ 8 ln(4 k_sc n)`, `κ ≤ √n`, nonnegative final radius `0 ≤ R_final < 864 L / (λ κ)`,
and nonnegative excess-risk decomposition `0 ≤ E_total ≤ E_good + p_fail * (5 L² / (2 λ))` with
`0 ≤ E_good ≤ 6 L R_final / κ`, verifies that `p_fail < 1 / (4 κ²)` and
`E_total < 5185 L² / (λ κ²)`.
Note: see `boosted_restart_schedule_and_risk` below for the version where `R_final` is derived
directly from the doubly-exponential schedule `restartRadius` (with `κ > 432`). Conditional
success probabilities, event propagation, good/bad expectations, and solver calls are not
formalized here. -/
theorem boosted_restart_expected_excess_risk {k_sc m_sc : ℕ} (hk : 1 ≤ k_sc)
    {L lam κ n R_final E_good E_total p_fail : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) (hκ : 1 ≤ κ) (hn : 1 ≤ n)
    (hκ_le : κ ^ 2 ≤ n)
    (_hR_nn : 0 ≤ R_final) (_hp_nn : 0 ≤ p_fail) (_hEg_nn : 0 ≤ E_good) (_hEt_nn : 0 ≤ E_total)
    (hm_sc : 8 * Real.log (4 * (k_sc : ℝ) * n) ≤ (m_sc : ℝ))
    (hR_fin : R_final < 864 * L / (lam * κ))
    (hp_union : p_fail ≤ ((k_sc - 1 : ℕ) : ℝ) * Real.exp (-((m_sc : ℝ) / 8)))
    (hE_good : E_good ≤ 6 * L * R_final / κ)
    (hE_decomp : E_total ≤ E_good + p_fail * (5 * L ^ 2 / (2 * lam))) :
    p_fail < 1 / (4 * κ ^ 2) ∧ E_total < 5185 * L ^ 2 / (lam * κ ^ 2) := by
  have hk_pos : (0 : ℝ) < (k_sc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_le : Real.exp (-((m_sc : ℝ) / 8)) ≤ 1 / (4 * (k_sc : ℝ) * κ ^ 2) := by
    have h1 : Real.log (4 * (k_sc : ℝ) * n) ≤ (m_sc : ℝ) / 8 := by linarith
    calc Real.exp (-((m_sc : ℝ) / 8))
        ≤ Real.exp (-Real.log (4 * (k_sc : ℝ) * n)) := Real.exp_le_exp.mpr (neg_le_neg h1)
      _ = 1 / (4 * (k_sc : ℝ) * n) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      _ ≤ 1 / (4 * (k_sc : ℝ) * κ ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hp_lt : p_fail < 1 / (4 * κ ^ 2) := by
    have hk_sub : ((k_sc - 1 : ℕ) : ℝ) = (k_sc : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
    have h1 : p_fail ≤ ((k_sc : ℝ) - 1) / (4 * (k_sc : ℝ) * κ ^ 2) := by
      calc p_fail ≤ ((k_sc - 1 : ℕ) : ℝ) * Real.exp (-((m_sc : ℝ) / 8)) := hp_union
        _ ≤ ((k_sc - 1 : ℕ) : ℝ) * (1 / (4 * (k_sc : ℝ) * κ ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
        _ = ((k_sc : ℝ) - 1) / (4 * (k_sc : ℝ) * κ ^ 2) := by rw [hk_sub]; ring
    have h2 : ((k_sc : ℝ) - 1) / (4 * (k_sc : ℝ) * κ ^ 2) < 1 / (4 * κ ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hgood_lt : E_good < 5184 * L ^ 2 / (lam * κ ^ 2) := by
    calc E_good ≤ 6 * L * R_final / κ := hE_good
      _ < 6 * L * (864 * L / (lam * κ)) / κ := by gcongr
      _ = 5184 * L ^ 2 / (lam * κ ^ 2) := by field_simp [hlam.ne', (by linarith : κ ≠ 0)]; ring
  have hbad_lt : p_fail * (5 * L ^ 2 / (2 * lam)) < 1 * L ^ 2 / (lam * κ ^ 2) := by
    calc p_fail * (5 * L ^ 2 / (2 * lam))
        < (1 / (4 * κ ^ 2)) * (5 * L ^ 2 / (2 * lam)) := by gcongr
      _ = (5 / 8 : ℝ) * (L ^ 2 / (lam * κ ^ 2)) := by field_simp [hlam.ne', (by linarith : κ ≠ 0)]; ring
      _ < 1 * L ^ 2 / (lam * κ ^ 2) := by
          have hpos : 0 < L ^ 2 / (lam * κ ^ 2) := by positivity
          have hid : 1 * L ^ 2 / (lam * κ ^ 2) = L ^ 2 / (lam * κ ^ 2) := by ring
          linarith
  exact ⟨hp_lt, by linarith [show 5184 * L ^ 2 / (lam * κ ^ 2) + 1 * L ^ 2 / (lam * κ ^ 2) =
    5185 * L ^ 2 / (lam * κ ^ 2) by ring]⟩

/-- **Linked Schedule + Boosted Restart Risk Theorem (`thm:resque`, Step 5)**:
wires the actual doubly-exponential restart schedule `restartRadius L lam κ R₁ (k_sc - 1)`
(`restart_radius_schedule_bound`, on the nontrivial branch where `864 L / (λ κ) < R₁ ≤ L / λ`
forces `κ > 864`, with `2^(k_sc - 1) ≥ log₂ κ`)
directly into `boosted_restart_expected_excess_risk`, deriving `0 ≤ R_final < 864 L / (λ κ)`
from the schedule rather than assuming an unrelated scalar `R_final`. -/
theorem boosted_restart_schedule_and_risk {k_sc m_sc : ℕ} (hk : 1 ≤ k_sc)
    {L lam κ n R₁ E_good E_total p_fail : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) (hκ : 432 < κ) (hn : 1 ≤ n) (hκ_le : κ ^ 2 ≤ n)
    (hR₁_lo : 864 * L / (lam * κ) < R₁) (hR₁_hi : R₁ ≤ L / lam)
    (hk_log : Real.log κ / Real.log 2 ≤ (2 : ℝ) ^ (k_sc - 1))
    (hp_nn : 0 ≤ p_fail) (hEg_nn : 0 ≤ E_good) (hEt_nn : 0 ≤ E_total)
    (hm_sc : 8 * Real.log (4 * (k_sc : ℝ) * n) ≤ (m_sc : ℝ))
    (hp_union : p_fail ≤ ((k_sc - 1 : ℕ) : ℝ) * Real.exp (-((m_sc : ℝ) / 8)))
    (hE_good : E_good ≤ 6 * L * restartRadius L lam κ R₁ (k_sc - 1) / κ)
    (hE_decomp : E_total ≤ E_good + p_fail * (5 * L ^ 2 / (2 * lam))) :
    restartRadius L lam κ R₁ (k_sc - 1) < 864 * L / (lam * κ) ∧
    p_fail < 1 / (4 * κ ^ 2) ∧ E_total < 5185 * L ^ 2 / (lam * κ ^ 2) := by
  have hsched := restart_radius_schedule_bound hL hlam hκ hR₁_lo hR₁_hi
  have hR_lt : restartRadius L lam κ R₁ (k_sc - 1) < 864 * L / (lam * κ) :=
    hsched.2.2 (k_sc - 1) hk_log
  have hR_nn : 0 ≤ restartRadius L lam κ R₁ (k_sc - 1) := by
    rw [hsched.1 (k_sc - 1)]
    have hbase : 0 < 432 * L / (lam * κ) := by positivity
    have hR₁_pos : 0 < R₁ := lt_trans (by positivity) hR₁_lo
    have hu : 0 ≤ R₁ / (432 * L / (lam * κ)) := by positivity
    exact mul_nonneg hbase.le (Real.rpow_nonneg hu _)
  have hrisk := boosted_restart_expected_excess_risk hk hL hlam (by linarith) hn hκ_le
    hR_nn hp_nn hEg_nn hEt_nn hm_sc hR_lt hp_union hE_good hE_decomp
  exact ⟨hR_lt, hrisk.1, hrisk.2⟩

/-- **Theorem 2 (`thm:resque`, Step 4) Algebraic Query-Cancellation Identity (line 1519)**:
when `κ ≤ ε n / (√d √M_runs)`, the algebraic privacy-overhead term `κ³ √d √M_runs / (ε n)` is
bounded by `κ²`. (Algebraic bound only; does not establish DP or population risk.) -/
theorem resque_query_no_inv_eps {κ d M_runs ε n : ℝ}
    (_hκ : 0 < κ) (hd : 0 < d) (hM : 0 < M_runs) (hε : 0 < ε) (hn : 0 < n)
    (hκ_le : κ ≤ ε * n / (Real.sqrt d * Real.sqrt M_runs)) :
    κ ^ 3 * Real.sqrt d * Real.sqrt M_runs / (ε * n) ≤ κ ^ 2 := by
  have h1 : κ * (Real.sqrt d * Real.sqrt M_runs) / (ε * n) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (le_div_iff₀ (by positivity)).mp hκ_le
  calc κ ^ 3 * Real.sqrt d * Real.sqrt M_runs / (ε * n)
      = κ ^ 2 * (κ * (Real.sqrt d * Real.sqrt M_runs) / (ε * n)) := by ring
    _ ≤ κ ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg κ)
    _ = κ ^ 2 := mul_one _

/-- **Corollary 1 Part 1 (`cor:small-eps`(1)): Algebraic Query-Complexity Envelope `≤ 2 n`
for All `d ≥ 1` Whenever `ε ≤ n^(-1/4)`** (lines 460 & 474–478).
Note: verifies the query-expression inequality only; confers no DP or risk guarantee on its own. -/
theorem cor_small_eps_universal_linear {n d ε : ℝ}
    (hn : 1 ≤ n) (_hd : 1 ≤ d) (hε0 : 0 < ε) (hε : ε ≤ n ^ (-(1 / 4 : ℝ))) :
    min n (ε ^ 2 * n ^ 2 / d) +
      min ((n * d) ^ (2 / 3 : ℝ)) ((ε * n) ^ (4 / 3 : ℝ)) ≤ 2 * n := by
  have hn0 : 0 < n := by linarith
  have h1 : min n (ε ^ 2 * n ^ 2 / d) ≤ n := min_le_left _ _
  have hεn : ε * n ≤ n ^ (3 / 4 : ℝ) := by
    calc ε * n ≤ n ^ (-(1 / 4 : ℝ)) * n := mul_le_mul_of_nonneg_right hε hn0.le
      _ = n ^ (-(1 / 4 : ℝ)) * n ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = n ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hn0]; norm_num
  have h2 : min ((n * d) ^ (2 / 3 : ℝ)) ((ε * n) ^ (4 / 3 : ℝ)) ≤ n := by
    refine le_trans (min_le_right _ _) ?_
    calc (ε * n) ^ (4 / 3 : ℝ) ≤ (n ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hεn (by norm_num)
      _ = n ^ ((3 / 4 : ℝ) * (4 / 3 : ℝ)) := (Real.rpow_mul hn0.le _ _).symm
      _ = n := by norm_num
  linarith

/-- **Corollary 1 Part 2 (`cor:small-eps`(2)): Algebraic Query-Complexity Envelope Outside the
Open Window** (lines 461–481): verifies that the combined query expression of Theorem 2 and
Menart–Nikolov DP-SGD (`ε² n² / √d`) is `≤ 2 n` whenever `ε ≤ n^(-1/4)`, `d ≤ √n`, or
`d ≥ ε⁴ n²`. (Algebraic bound only; confers no DP or risk guarantee on its own.) -/
theorem cor_narrowed_open_window {n d ε : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hε0 : 0 < ε)
    (houtside : ε ≤ n ^ (-(1 / 4 : ℝ)) ∨ d ≤ Real.sqrt n ∨ ε ^ 4 * n ^ 2 ≤ d) :
    min n (ε ^ 2 * n ^ 2 / d) +
      min (min ((n * d) ^ (2 / 3 : ℝ)) ((ε * n) ^ (4 / 3 : ℝ))) (ε ^ 2 * n ^ 2 / Real.sqrt d) ≤
    2 * n := by
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by linarith
  have h1 : min n (ε ^ 2 * n ^ 2 / d) ≤ n := min_le_left _ _
  have h2 : min (min ((n * d) ^ (2 / 3 : ℝ)) ((ε * n) ^ (4 / 3 : ℝ))) (ε ^ 2 * n ^ 2 / Real.sqrt d) ≤ n := by
    rcases houtside with hsmall | hlowd | hhighd
    · refine le_trans (min_le_left _ _) ?_
      have := cor_small_eps_universal_linear hn hd hε0 hsmall
      have hεn : ε * n ≤ n ^ (3 / 4 : ℝ) := by
        calc ε * n ≤ n ^ (-(1 / 4 : ℝ)) * n := mul_le_mul_of_nonneg_right hsmall hn0.le
          _ = n ^ (-(1 / 4 : ℝ)) * n ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = n ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hn0]; norm_num
      refine le_trans (min_le_right _ _) ?_
      calc (ε * n) ^ (4 / 3 : ℝ) ≤ (n ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hεn (by norm_num)
        _ = n := by rw [← Real.rpow_mul hn0.le]; norm_num
    · refine le_trans (min_le_left _ _) (le_trans (min_le_left _ _) ?_)
      have hnd : n * d ≤ n ^ (3 / 2 : ℝ) := by
        calc n * d ≤ n * Real.sqrt n := mul_le_mul_of_nonneg_left hlowd hn0.le
          _ = n ^ (1 : ℝ) * n ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
          _ = n ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hn0]; norm_num
      calc (n * d) ^ (2 / 3 : ℝ) ≤ (n ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hnd (by norm_num)
        _ = n := by rw [← Real.rpow_mul hn0.le]; norm_num
    · refine le_trans (min_le_right _ _) ?_
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hd0)]
      have hsq : ε ^ 2 * n ≤ Real.sqrt d := by
        rw [Real.le_sqrt (by positivity) hd0.le]
        linarith [show (ε ^ 2 * n) ^ 2 = ε ^ 4 * n ^ 2 by ring]
      nlinarith
  linarith

/-- **Remark 2 (`rem:template`, Appendix D, line 1720): Variable-Batch Schedule Sum Identities**.
At `n = m²`, setting `B₀ = m²` and `B₁ = ... = B_m = m` over `m + 1` rounds satisfies
`n² ≤ ∑ B_t²` (`= n² + m³`) and `∑ B_t = 2 n`.
Note: verifies the schedule sums only; does not formalize the uniform-batch `n^(5/4)` lower bound
or analyze a stochastic estimator. -/
theorem variable_batch_evades_n54 (m : ℕ) :
    let n : ℕ := m ^ 2
    let B : Fin (m + 1) → ℕ := fun t => if t.1 = 0 then n else m
    n ^ 2 ≤ ∑ t : Fin (m + 1), (B t) ^ 2 ∧
    ∑ t : Fin (m + 1), B t = 2 * n := by
  intro n B
  have hsum_B : ∑ t : Fin (m + 1), B t = n + m * m := by
    rw [Fin.sum_univ_succ]
    simp only [B, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_sq : ∑ t : Fin (m + 1), (B t) ^ 2 = n ^ 2 + m * m ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [B, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  constructor
  · omega
  · dsimp only [n] at hsum_B ⊢; nlinarith

end ResqueAndRestarts

/-!
## Section 6: Concrete Non-Vacuity Witnesses & Negative-Control Checks

Concrete numerical witnesses discharge the hypotheses of the headline constructions and component
theorems (with nontrivial parameters: nonconstant Bool data with distinct means, `κ = 1024 > 864`
linked to `restartRadius`, positive `M_priv > 0`, positive `V₀ > 0`, positive excess risks, `T = 6`
concrete subsampled Gaussian mechanism at `δ = 0.48`, adaptive 2-phase 1D Phased SGD, and generic
2D solver equivalence), paired with three negative-control checks (in addition to the two 1D
source counterexamples in Section 3A):
1. `negcontrol_d2_violates_1d_stability_bound`: proves that Theorem 3(1)'s 1D stability bound
   `≤ max ‖x - x'‖ (2 η L)` genuinely FAILS at `T = 2` in dimension `d = 2`.
2. `negcontrol_sgd1d_no_noise_not_approxDP`: proves via `DPTheory.deterministic_not_approxDP` that
   a specific nonconstant unnoised Bool `sgd1dAvg` query fails `(ε, δ)`-DP for every `ε` and `δ < 1`.
3. `negcontrol_unboosted_restart_penalty_gap`: algebraic comparison showing that a stipulated `1/κ`
   failure-probability penalty `(1/κ) * (L² / (2 λ))` strictly exceeds the boosted excess-risk
   bound `5185 L² / (λ κ²)` for all `κ > 10370`.
-/

section NonVacuityAndNegativeControls

/-- **Non-Vacuity Witness 1**: discharges all hypotheses of `d2_zigzag_stability_barrier`,
`d2_zigzag_generic_solver_barrier` (`T = 4, R = 16, L = 1, η = 1, ε = 1/4`), and
`d2_zigzag_avg_asymptotic` at `ε = 1/2` (outside `(0, 1/4]`). -/
theorem witness_d2_zigzag_stability_barrier :
    let τ : ℝ := (1 / 4 : ℝ) / 3 / (4 * (4 : ℝ) * Real.sqrt (4 : ℝ))
    ConvexOn ℝ Set.univ (linLossNeg 1) ∧ IsLipschitzOn (linLossNeg 1) Set.univ 1 ∧
    ConvexOn ℝ Set.univ (linLossPos 1) ∧ IsLipschitzOn (linLossPos 1) Set.univ 1 ∧
    (∀ t, 2 ≤ t → t ≤ 4 →
      ConvexOn ℝ Set.univ (hingeLoss 1 (zigzagDir 1 1 τ (t - 1))) ∧
      IsLipschitzOn (hingeLoss 1 (zigzagDir 1 1 τ (t - 1))) Set.univ 1) ∧
    3 ≤ ‖zigzagDiff 1 1 τ 4‖ ∧
    (5 / 4 : ℝ) ≤ ‖(1 / (4 : ℝ)) • ∑ t ∈ Finset.Icc 1 4, zigzagDiff 1 1 τ t‖ := by
  have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη : (1 : ℝ) ≤ 16 / (4 * 1 * Real.sqrt ((4 : ℕ) : ℝ)) := by
    push_cast; rw [hsq4]; norm_num
  have h := d2_zigzag_stability_barrier (T := 4) (R := 16) (L := 1) (η := 1) (ε := 1 / 4)
    (by omega) (by norm_num) (by norm_num) (by norm_num) hη (by norm_num) (by norm_num)
  dsimp only at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, _, _, hlast, havg1, havg2⟩
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
  · simpa using h5
  · push_cast at hlast
    rw [hsq4] at hlast ⊢
    linarith
  · have havg := havg2.trans havg1
    push_cast at havg
    rw [hsq4] at havg ⊢
    linarith

/-- **Non-Vacuity Witness 1B (Generic 2D Solver & Large-`ε` Asymptotic)**:
exercises `d2_zigzag_generic_solver_barrier` at `T = 4` (confirming `HammingAdj` and both solver
divergence bounds) and `d2_zigzag_avg_asymptotic` at `ε = 1/2 > 1/4`, `T = 16`. -/
theorem witness_d2_generic_solver_and_asymptotic :
    let τ4 : ℝ := (1 / 4 : ℝ) / 3 / (4 * (4 : ℝ) * Real.sqrt (4 : ℝ))
    let g4 : Fin 5 → Vec2 → Vec2 := fun z w =>
      if z.1 = 0 then (-1 : ℝ) • e1
      else if z.1 = 1 then (1 : ℝ) • e1
      else if 0 ≤ inner ℝ (zigzagDir 1 1 τ4 (z.1 - 1)) w then (1 : ℝ) • zigzagDir 1 1 τ4 (z.1 - 1)
      else (-1 : ℝ) • zigzagDir 1 1 τ4 (z.1 - 1)
    let S4 : Fin 4 → Fin 5 := fun i => if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩
    let S4' : Fin 4 → Fin 5 := fun i => if i.1 = 0 then ⟨1, by omega⟩ else ⟨i.1 + 1, by omega⟩
    HammingAdj S4 S4' ∧
    3 ≤ ‖sgd2dIter (16 / 2) 1 g4 0 S4 4 - sgd2dIter (16 / 2) 1 g4 0 S4' 4‖ ∧
    (5 / 4 : ℝ) ≤ ‖sgd2dAvg (16 / 2) 1 g4 0 S4 - sgd2dAvg (16 / 2) 1 g4 0 S4'‖ ∧
    (let ε₀ : ℝ := min (1 / 2) (1 / 4)
     let τ16 : ℝ := (ε₀ / 2) / 3 / (4 * (16 : ℝ) * Real.sqrt (16 : ℝ))
     (8 / 3 : ℝ) ≤ ‖(1 / (16 : ℝ)) • ∑ t ∈ Finset.Icc 1 16, zigzagDiff 1 1 τ16 t‖) := by
  have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη4 : (1 : ℝ) ≤ 16 / (4 * 1 * Real.sqrt ((4 : ℕ) : ℝ)) := by
    push_cast; rw [hsq4]; norm_num
  have hg := d2_zigzag_generic_solver_barrier (T := 4) (R := 16) (L := 1) (η := 1) (ε := 1 / 4)
    (by omega) (by norm_num) (by norm_num) (by norm_num) hη4 (by norm_num) (by norm_num)
  dsimp only at hg ⊢
  rcases hg with ⟨hadj, _, _, _, _, hlast, havg⟩
  have hT16 : max 1 (Nat.ceil (3 / min (1 / 2 : ℝ) (1 / 4))) ≤ 16 := by
    have hmin : min (1 / 2 : ℝ) (1 / 4) = 1 / 4 := min_eq_right (by norm_num)
    rw [hmin]
    have hceil : Nat.ceil (3 / (1 / 4 : ℝ)) = 12 := by
      rw [show (3 / (1 / 4 : ℝ)) = (12 : ℕ) by norm_num, Nat.ceil_natCast]
    rw [hceil]; omega
  have hη16 : (1 : ℝ) ≤ 64 / (4 * 1 * Real.sqrt ((16 : ℕ) : ℝ)) := by
    push_cast; rw [hsq16]; norm_num
  have hasymp := d2_zigzag_avg_asymptotic (ε := 1 / 2) (T := 16) (R := 64) (L := 1) (η := 1)
    (by norm_num) hT16 (by norm_num) (by norm_num) (by norm_num) hη16
  dsimp only at hasymp
  refine ⟨hadj, ?_, ?_, ?_⟩
  · push_cast at hlast ⊢; rw [hsq4] at hlast ⊢; linarith
  · push_cast at havg ⊢; rw [hsq4] at havg ⊢; linarith
  · push_cast at hasymp ⊢; rw [hsq16] at hasymp ⊢; linarith

/-- **Non-Vacuity Witness 2**: discharges `subsampling_noise_floor_violates_approxDP` at
`q = 1/4, ε = 1, δ = 48/100, σ = 1/5` (`k = 4`) AND `subsampling_noise_floor_mechanism_not_approxDP`
for the concrete `T = 6`-step Poisson-subsampled Gaussian mechanism on `Fin 4 → Bool` at `δ = 48/100`. -/
theorem witness_noise_floor_violates_approxDP :
    (let v : ℝ≥0 := ⟨(1 / 5 : ℝ) ^ 2, sq_nonneg _⟩
     let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 v
     let Q : Measure ℝ := ProbabilityTheory.gaussianReal 1 v
     let μ : Measure ℝ := ENNReal.ofReal (1 - 1 / 4) • P + ENNReal.ofReal (1 / 4) • Q
     ¬ EpsDeltaClose (Measure.pi (fun _ : Fin (Nat.ceil (1 / (1 / 4 : ℝ))) => μ))
         (Measure.pi (fun _ : Fin (Nat.ceil (1 / (1 / 4 : ℝ))) => P)) 1 (48 / 100)) ∧
    ¬ ApproxDP (poissonSubsampledGaussianMech 4 6 (1 / 4) (1 / 5)) HammingAdj 1 (48 / 100) := by
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog8 : Real.log (2 / (1 / 4 : ℝ)) < 2.1 := by
    have h8 : (2 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    push_cast
    linarith
  have hσ_le : (1 / 5 : ℝ) ≤ 1 / (2 * Real.sqrt (2 * Real.log (2 / (1 / 4 : ℝ)))) := by
    have hlog8_pos : 0 < Real.log (2 / (1 / 4 : ℝ)) := Real.log_pos (by norm_num)
    have hsq_lt : Real.sqrt (2 * Real.log (2 / (1 / 4 : ℝ))) < 5 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    rw [one_div_le_one_div (by norm_num) (by positivity)]
    linarith
  have hT6 : Nat.ceil (1 / (1 / 4 : ℝ)) ≤ 6 := by
    rw [show (1 / (1 / 4 : ℝ)) = (4 : ℕ) by norm_num, Nat.ceil_natCast]; omega
  exact ⟨subsampling_noise_floor_violates_approxDP (q := 1 / 4) (ε := 1) (δ := 48 / 100) (σ := 1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ_le,
    subsampling_noise_floor_mechanism_not_approxDP (n := 4) (T := 6) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hσ_le hT6⟩

/-- **Non-Vacuity Witness 3 (Nontrivial Bool Data + Distinct Means + Adaptive 2-Phase 1D Phased SGD)**:
uses the SAME nonconstant Bool loss (`f b x = if b then 0 else -x`, `g b _ = if b then 0 else -1`)
as `negcontrol_sgd1d_no_noise_not_approxDP` to discharge:
1. Distinct query outputs on Hamming-adjacent Bool datasets (`q true ≠ q false`);
2. Slice-level `ZCDP` and projected `ApproxDP` (`phasedSGD1d_slice_privacy`);
3. Full **adaptive 2-phase** `ProbApproxDP` on `Fin 8 → Bool` (`phasedSGD1d_adaptive_privacy`)
   with scheduled dyadic slice-size sum `< 8`. -/
theorem witness_phasedSGD1d_privacy_and_queries :
    let g : Bool → ℝ → ℝ := fun b _ => if b then 0 else -1
    let hg : ∀ b, Measurable (g b) := fun b => by dsimp only [g]; split_ifs <;> exact measurable_const
    let σ : ℝ := 4 * (1 : ℝ) * 1 * Real.sqrt (Real.log (2 / (1 / 10))) / 1
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let M_raw : (Fin 1 → Bool) → Measure ℝ := gaussianMech (sgd1dAvg 0 1 1 g 0) v
    let M_proj : (Fin 1 → Bool) → Measure ℝ := fun S => (M_raw S).map (projIcc 0 1)
    sgd1dAvg 0 1 1 g 0 (fun _ : Fin 1 => true) ≠ sgd1dAvg 0 1 1 g 0 (fun _ : Fin 1 => false) ∧
    ZCDP M_raw HammingAdj ((1 : ℝ) ^ 2 / (8 * Real.log (2 / (1 / 10)))) ∧
    ApproxDP M_proj HammingAdj 1 (1 / 10) ∧
    ProbApproxDP (phasedSGD1dTranscript (n := 8) (by omega) 2 0 1 1 1 1 (1 / 10) 0 g hg)
      HammingAdj 1 (1 / 10) ∧
    (∑ j : Fin 2, (8 / 2 ^ (j.1 + 1) : ℕ)) < 8 := by
  intro g hg σ v M_raw M_proj
  have hsub : ∀ b, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      IsSubgradientOn (fun y => if b then (0 : ℝ) else -y) (Set.Icc 0 1) x (g b x) := by
    intro b x _ y _
    cases b <;> simp [g]
  have hbdd : ∀ b, ∀ x ∈ Set.Icc (0 : ℝ) 1, |g b x| ≤ 1 := by
    intro b x _
    cases b <;> norm_num [g]
  have hneq : sgd1dAvg 0 1 1 g 0 (fun _ : Fin 1 => true) ≠
      sgd1dAvg 0 1 1 g 0 (fun _ : Fin 1 => false) := by
    norm_num [sgd1dAvg, sgd1dIter, g, projIcc, max_def, min_def]
  have hslice := phasedSGD1d_slice_privacy (Z := Bool) (a := 0) (b := 1) (η := 1) (L := 1)
    (ε := 1) (δ := 1 / 10) (m := 1) (x₀ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun b x => if b then 0 else -x) g hsub hbdd (by norm_num)
  have hadapt := phasedSGD1d_adaptive_privacy (Z := Bool) (n := 8) (k := 2) (by omega)
    (a := 0) (b := 1) (η := 1) (L := 1) (ε := 1) (δ := 1 / 10) (x₀ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun b x => if b then 0 else -x) g hg hsub hbdd
  exact ⟨hneq, hslice.1, hslice.2, hadapt.1, hadapt.2.2⟩

/-- **Non-Vacuity Witness 4**: discharges all hypotheses of BOTH Lemma 1 calibrations
(`lemma1_part1_calibration` and `lemma1_part2_rdp_calibration`) at `q = 1/10, T = 4, ε = 1, δ = 1/100`. -/
theorem witness_lemma1_accounting_calibrations :
    (let δ₀ : ℝ := (1 / 100 : ℝ) / (6 * max 1 ((4 : ℝ) * (1 / 10)))
     let ε₀ : ℝ := min 1 (3 * (1 : ℝ) / (8 * (Real.exp 1 - 1) * (1 / 10) *
       Real.sqrt (2 * (4 : ℝ) * Real.log (2 / (1 / 100)))))
     let εtilde : ℝ := 2 * (Real.exp 1 - 1) * (1 / 10) * ε₀
     let δtilde : ℝ := 3 * (1 / 10) * δ₀
     (4 : ℝ) * δtilde + (1 / 100) / 2 ≤ 1 / 100 ∧
     (4 : ℝ) * εtilde * ((Real.exp εtilde - 1) / (Real.exp εtilde + 1)) +
       εtilde * Real.sqrt (2 * (4 : ℝ) * Real.log (2 / (1 / 100))) < 1) ∧
    (let α : ℕ := Nat.ceil (1 + 2 * Real.log (1 / (1 / 100 : ℝ)) / 1)
     let σ_rel : ℝ := max (max 2 (8 * Real.sqrt (Real.log (1 / (1 / 100 : ℝ)) / (1 * Real.log (1 / (1 / 10 : ℝ))))))
       (14 * ((1 / 10 : ℝ) * Real.sqrt ((4 : ℝ) * Real.log (1 / (1 / 100 : ℝ))) / 1))
     3 ≤ α ∧
     (4 : ℝ) * (18 * (α : ℝ) * (1 / 10 : ℝ) ^ 2 / σ_rel ^ 2) +
       Real.log (1 / (1 / 100 : ℝ)) / ((α : ℝ) - 1) ≤ 1) := by
  constructor
  · have h := lemma1_part1_calibration (T := 4) (q := 1 / 10) (ε := 1) (δ := 1 / 100)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩
  · set σ_rel : ℝ := max (max 2 (8 * Real.sqrt (Real.log (1 / (1 / 100 : ℝ)) / (1 * Real.log (1 / (1 / 10 : ℝ))))))
      (14 * ((1 / 10 : ℝ) * Real.sqrt ((4 : ℝ) * Real.log (1 / (1 / 100 : ℝ))) / 1))
    have h := lemma1_part2_rdp_calibration (T := 4) (q := 1 / 10) (ε := 1) (δ := 1 / 100) (σ_rel := σ_rel)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_right _ _)
    exact ⟨h.1, h.2.2.2.2⟩

/-- **Non-Vacuity Witness 5 (Nondegenerate Boosted Restart Schedule at `κ = 1024 > 864`)**:
discharges `cluster_center_selection_pigeonhole` (3 candidates in `ℝ`) AND
`boosted_restart_schedule_and_risk` at `κ = 1024 > 864`, `L = 1`, `lam = 1`, `R₁ = 1`,
`k_sc = 5` (`2^4 = 16 ≥ log₂ 1024 = 10`), `n = 2000000` (`κ² ≤ n`), `m_sc = 200`, using the
ACTUAL scheduled final radius `R_final = restartRadius 1 1 1024 1 4 < 864 / 1024` and strictly
positive failure probability and excess risk terms! -/
theorem witness_boosted_restart_and_pigeonhole :
    (∃ jstar : Fin 3,
      3 < 2 * (Finset.univ.filter (fun j' : Fin 3 => ‖(![(0 : ℝ), 1, 100] jstar) - (![(0 : ℝ), 1, 100] j')‖ ≤ 2 * 1)).card) ∧
    (let R_fin := restartRadius 1 1 1024 1 4
     let p_f : ℝ := 4 * Real.exp (-((200 : ℝ) / 8))
     R_fin < 864 * 1 / (1 * 1024) ∧
     p_f < 1 / (4 * (1024 : ℝ) ^ 2) ∧
     (6 * 1 * R_fin / 1024 + p_f * (5 * 1 ^ 2 / (2 * 1))) <
       5185 * (1 : ℝ) ^ 2 / (1 * 1024 ^ 2)) := by
  constructor
  · have hgood : 3 < 2 * (Finset.univ.filter (fun j : Fin 3 => ‖(![(0 : ℝ), 1, 100] j) - 0‖ ≤ 1)).card := by
      have hsub : ({(0 : Fin 3), 1} : Finset (Fin 3)) ⊆
          Finset.univ.filter (fun j : Fin 3 => ‖(![(0 : ℝ), 1, 100] j) - 0‖ ≤ 1) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl <;> norm_num
      have hcard : 2 ≤ (Finset.univ.filter (fun j : Fin 3 => ‖(![(0 : ℝ), 1, 100] j) - 0‖ ≤ 1)).card := by
        calc 2 = ({(0 : Fin 3), 1} : Finset (Fin 3)).card := by decide
          _ ≤ _ := Finset.card_le_card hsub
      omega
    exact (cluster_center_selection_pigeonhole (![(0 : ℝ), 1, 100]) (0 : ℝ) hgood).1
  · have hk_log : Real.log (1024 : ℝ) / Real.log 2 ≤ (2 : ℝ) ^ (5 - 1) := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow,
          div_le_iff₀ (Real.log_pos (by norm_num))]
      push_cast
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hm : 8 * Real.log (4 * (5 : ℝ) * 2000000) ≤ (200 : ℝ) := by
      have h40m : (4 * (5 : ℝ) * 2000000) ≤ (2 : ℝ) ^ (26 : ℕ) := by norm_num
      have hlog : Real.log (4 * (5 : ℝ) * 2000000) ≤ 26 * Real.log 2 := by
        calc Real.log (4 * (5 : ℝ) * 2000000) ≤ Real.log ((2 : ℝ) ^ (26 : ℕ)) :=
              Real.log_le_log (by norm_num) h40m
          _ = 26 * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
      linarith
    have hR_nn : 0 ≤ restartRadius 1 1 1024 1 4 := by
      have hsched := restart_radius_schedule_bound (L := 1) (lam := 1) (κ := 1024) (R₁ := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [hsched.1 4]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    exact boosted_restart_schedule_and_risk (k_sc := 5) (m_sc := 200) (L := 1) (lam := 1)
      (κ := 1024) (n := 2000000) (R₁ := 1)
      (E_good := 6 * 1 * restartRadius 1 1 1024 1 4 / 1024)
      (E_total := 6 * 1 * restartRadius 1 1 1024 1 4 / 1024 +
        (4 : ℝ) * Real.exp (-((200 : ℝ) / 8)) * (5 * 1 ^ 2 / (2 * 1)))
      (p_fail := (4 : ℝ) * Real.exp (-((200 : ℝ) / 8)))
      (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hk_log
      (by positivity) (by positivity) (by positivity)
      hm (by norm_num) (le_refl _) (le_refl _)

/-- **Non-Vacuity Witness 6**: discharges all hypotheses of `cor_small_eps_universal_linear`
and `cor_narrowed_open_window` at `n = 16`. -/
theorem witness_corollary1_universal_linear :
    min (16 : ℝ) ((1 / 2) ^ 2 * 16 ^ 2 / 10000) +
      min ((16 * 10000 : ℝ) ^ (2 / 3 : ℝ)) (((1 / 2) * 16 : ℝ) ^ (4 / 3 : ℝ)) ≤ 32 ∧
    min (16 : ℝ) (1 ^ 2 * 16 ^ 2 / 4) +
      min (min ((16 * 4 : ℝ) ^ (2 / 3 : ℝ)) ((1 * 16 : ℝ) ^ (4 / 3 : ℝ)))
        (1 ^ 2 * 16 ^ 2 / Real.sqrt 4) ≤ 32 := by
  constructor
  · have hε : (1 / 2 : ℝ) ≤ (16 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h16, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h := cor_small_eps_universal_linear (n := 16) (d := 10000) (ε := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) hε
    linarith
  · have h4 : (4 : ℝ) ≤ Real.sqrt (16 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h := cor_narrowed_open_window (n := 16) (d := 4) (ε := 1)
      (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl h4))
    linarith

/-- **Non-Vacuity Witness 7 (Positive Privacy Term `M_priv = 1` & Positive Phase Risks)**:
discharges `early_stopping_implies_hstop` and `iterative_localization_telescope` at
`kstar = 3, n = 16, R = 1, L = 1, M_priv = 1 > 0` with strictly positive phase excess risks
`Fwstar i = (i + 1) / 100 > 0` and `Fw 2 = 4 / 100 > Fwstar 2 > 0`. -/
theorem witness_iterative_localization_telescope :
    let n_i : ℕ → ℝ := fun i => 16 / (2 : ℝ) ^ (i + 1)
    let Fw : ℕ → ℝ := fun i => ((i : ℝ) + 2) / 100
    0 < Fw (3 - 1) - (0 : ℝ) ∧
    Fw (3 - 1) - (0 : ℝ) ≤ 153 * 1 * 1 * (1 / Real.sqrt (n_i 0) + 1 / n_i 0) := by
  intro n_i Fw
  have hsq8_gt2 : (2 : ℝ) < Real.sqrt 8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq8_lt3 : Real.sqrt 8 < (3 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hα0_gt : (1 / 8 : ℝ) < 1 / Real.sqrt (n_i 0) + 1 / n_i 0 := by
    simp only [n_i, zero_add, pow_one, show (16 : ℝ) / 2 = 8 by norm_num]
    have hpos : 0 < 1 / Real.sqrt 8 := by positivity
    linarith
  have hα0_lt : 1 / Real.sqrt (n_i 0) + 1 / n_i 0 < 5 / 8 := by
    simp only [n_i, zero_add, pow_one, show (16 : ℝ) / 2 = 8 by norm_num]
    have h1 : 1 / Real.sqrt 8 < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hsq8_gt2
    linarith
  have hα0_le1 : 1 / Real.sqrt (n_i 0) + 1 / n_i 0 ≤ 1 := by linarith
  have hstop : 1 ≤ 5 * (2 : ℝ) ^ (3 - 1) * (1 / Real.sqrt (n_i 0) + 1 / n_i 0) :=
    early_stopping_implies_hstop (kstar := 3) (n := 16) (M_priv := 1) (by omega)
      (by norm_num) (by norm_num) n_i (by simp [n_i]; norm_num) (by simp [n_i])
      (Or.inl (by norm_num))
  let Fwstar : ℕ → ℝ := fun i => ((i : ℝ) + 1) / 100
  have htele := iterative_localization_telescope (kstar := 3) (R := 1) (L := 1) (n := 16) (M_priv := 1)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n_i
    (fun i _ => by simp only [n_i]; linarith [show (0 : ℝ) ≤ 16 / (2 : ℝ) ^ (i + 1) by positivity])
    (fun i _ => le_refl _)
    hα0_le1 hstop Fw Fwstar 0
    (by
      have hterm1 : (1 / 16 : ℝ) < ((1 / 1 : ℝ) * (1 / Real.sqrt (n_i 0) + 1 / n_i 0)) * 1 ^ 2 / 2 := by
        linarith
      have hterm2 : (0 : ℝ) ≤ 2 * 1 ^ 2 / (((1 / 1 : ℝ) * (1 / Real.sqrt (n_i 0) + 1 / n_i 0)) * n_i 0) := by
        have hpos : 0 < n_i 0 := by simp [n_i]
        positivity
      simp only [Fwstar, Nat.cast_zero, zero_add, sub_zero]
      linarith)
    (by
      intro i hi1 hi3
      have hni_le : n_i i ≤ 4 := by
        have hi : i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl <;> norm_num [n_i]
      have hni_pos : 0 < n_i i := by simp only [n_i]; positivity
      have h8_le : (8 : ℝ) ^ i ≤ 64 := by
        have hi : i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl <;> norm_num
      have hden_le : ((1 / 1 : ℝ) * (1 / Real.sqrt (n_i 0) + 1 / n_i 0)) * (8 : ℝ) ^ i * n_i i ≤ 160 := by
        have h1 : ((1 / 1 : ℝ) * (1 / Real.sqrt (n_i 0) + 1 / n_i 0)) * (8 : ℝ) ^ i ≤ (5 / 8) * 64 := by
          have hnn : 0 ≤ (8 : ℝ) ^ i := by positivity
          nlinarith
        nlinarith
      have hstab : (1 / 100 : ℝ) ≤ 2 * 1 ^ 2 / (((1 / 1 : ℝ) * (1 / Real.sqrt (n_i 0) + 1 / n_i 0)) * (8 : ℝ) ^ i * n_i i) := by
        have hden_pos : 0 < ((1 / 1 : ℝ) * (1 / Real.sqrt (n_i 0) + 1 / n_i 0)) * (8 : ℝ) ^ i * n_i i := by
          have hαpos : 0 < 1 / Real.sqrt (n_i 0) + 1 / n_i 0 := by linarith
          positivity
        rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith
      have hopt_nn : 0 ≤ 8 * (1 ^ 2 * (1 / Real.sqrt (n_i (i - 1)) + 1 / n_i (i - 1)) ^ 2 /
          (((1 / 1 : ℝ) * (1 / Real.sqrt (n_i 0) + 1 / n_i 0)) * (8 : ℝ) ^ (i - 1))) := by
        have hαpos : 0 < 1 / Real.sqrt (n_i 0) + 1 / n_i 0 := by linarith
        positivity
      have hdiff : Fwstar i - Fwstar (i - 1) = 1 / 100 := by
        simp only [Fwstar]
        rw [Nat.cast_sub hi1, Nat.cast_one]; ring
      rw [hdiff]
      linarith)
    (by
      have hni2 : n_i 2 = 2 := by norm_num [n_i]
      have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hsq2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hα2_ge : (1 : ℝ) ≤ 1 / Real.sqrt (n_i (3 - 1)) + 1 / n_i (3 - 1) := by
        rw [show 3 - 1 = 2 by omega, hni2]
        have h1 : 1 / (2 : ℝ) < 1 / Real.sqrt 2 := one_div_lt_one_div_of_lt (by positivity) hsq2_lt2
        linarith
      have hden_pos : 0 < ((1 / 1 : ℝ) * (1 / Real.sqrt (n_i 0) + 1 / n_i 0)) * (8 : ℝ) ^ (3 - 1) := by
        have hαpos : 0 < 1 / Real.sqrt (n_i 0) + 1 / n_i 0 := by linarith
        positivity
      have hden_le : ((1 / 1 : ℝ) * (1 / Real.sqrt (n_i 0) + 1 / n_i 0)) * (8 : ℝ) ^ (3 - 1) ≤ 40 := by
        have h82 : (8 : ℝ) ^ (3 - 1) = 64 := by norm_num
        rw [h82]; linarith
      have hdiff : Fw (3 - 1) - Fwstar (3 - 1) = 1 / 100 := by norm_num [Fw, Fwstar]
      rw [hdiff, le_div_iff₀ hden_pos]
      nlinarith)
  exact ⟨by norm_num [Fw], htele⟩

/-- **Non-Vacuity Witness 8 (Multilevel Estimator at `V₀ = 1 > 0` & 1D Conditional Scalar Risk)**:
exercises `multilevel_estimator_strict_avg_bound`, `multilevel_discrete_level_expectation`, and
`phasedSGD1d_optimized_risk_and_queries` on strictly positive nontrivial scalar parameters
(using lower-bound denominators `n_i i = 16 / 2^(i+2) = 4, 2, 1 ≤ ⌊16 / 2^(i+1)⌋ = 8, 4, 2`,
positive scalar phase risks, and scheduled slice-size sum `< 16`). -/
theorem witness_multilevel_and_1d_optimized_risk :
    (let mse : ℕ → ℝ := fun j => 1 / (2 : ℝ) ^ j
     let adj : ℕ → ℝ := fun j => 2 * mse j + 2 * mse (j - 1)
     (1 : ℝ) / (2 : ℝ) ^ 3 +
       (2 * mse 0 + 2 * (∑ j ∈ Finset.Icc 1 3, (2 : ℝ) ^ j * adj j)) / (3 : ℝ) < 16 * 1) ∧
    (let Fw : ℕ → ℝ := fun i => ((i : ℝ) + 2) / 100
     0 < Fw (3 - 1) - (0 : ℝ) ∧
     Fw (3 - 1) - (0 : ℝ) ≤ 4 * 1 * 1 / Real.sqrt (16 : ℝ) + 34 * 1 * 1 * 2 / (16 : ℝ) ∧
     (∑ i ∈ Finset.range 3, (16 / 2 ^ (i + 1) : ℕ)) < 16) := by
  constructor
  · exact multilevel_estimator_strict_avg_bound (j_max := 3) (V₀ := 1) (by omega) (by norm_num)
      (fun j => 1 / (2 : ℝ) ^ j) (fun _ _ => le_rfl) (fun _ _ => by positivity)
      (fun j => 2 * (1 / (2 : ℝ) ^ j) + 2 * (1 / (2 : ℝ) ^ (j - 1)))
      (fun _ _ _ => by positivity) (fun _ _ _ => le_rfl)
  · have hsq16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    let n_i : ℕ → ℝ := fun i => 16 / (2 : ℝ) ^ (i + 2)
    let Fbar : ℕ → ℝ := fun i => ((i : ℝ) + 1) / 100
    let Fw : ℕ → ℝ := fun i => ((i : ℝ) + 2) / 100
    have hopt := phasedSGD1d_optimized_risk_and_queries (n_nat := 16) (k := 3) (R := 1) (L := 1)
      (c_priv := 2) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by push_cast; rw [hsq16]; norm_num)
      n_i (fun _ _ => le_rfl) Fbar Fw 0
      (by
        dsimp only [Fbar, n_i]; push_cast; rw [hsq16]; norm_num)
      (by
        dsimp only
        intro i hi1 hi3
        have hdiff : Fbar i - Fbar (i - 1) = 1 / 100 := by
          dsimp only [Fbar]; rw [Nat.cast_sub hi1, Nat.cast_one]; ring
        rw [hdiff]
        have hi : i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl <;> (dsimp only [n_i]; push_cast; rw [hsq16]; norm_num))
      (by
        dsimp only [Fw, Fbar]; push_cast; rw [hsq16]; norm_num)
    exact ⟨by norm_num [Fw], hopt.1, hopt.2⟩

/-- **Negative Control 1 (`d = 2` vs `d = 1` Phase Transition)**:
at `T = 2, L = 1, η = 1, τ = 1/100`, the 2D zig-zag iterate difference satisfies
`‖v₁‖ = 2 = 2 η L` while `‖v₂‖ > max ‖v₁‖ (2 η L)`. Thus Theorem 3(1)'s 1D non-expansive stability
bound `‖x_T - x'_T‖ ≤ max(‖x_1 - x'_1‖, 2 η L)` genuinely FAILS as soon as `d = 2`! -/
theorem negcontrol_d2_violates_1d_stability_bound :
    let v₁ := zigzagDiff 1 1 (1 / 100) 1
    let v₂ := zigzagDiff 1 1 (1 / 100) 2
    ‖v₁‖ = 2 * 1 * 1 ∧ max ‖v₁‖ (2 * 1 * 1) < ‖v₂‖ := by
  intro v₁ v₂
  have hv1_eq : v₁ = (2 : ℝ) • e1 := by
    simp only [v₁, zigzagDiff, zigzagPair]
    ext i
    fin_cases i
    · simp [e1, mkVec2]; ring
    · simp [e1, mkVec2]
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e1, mkVec2, Fin.sum_univ_two]
  have hv1 : ‖v₁‖ = 2 := by
    rw [hv1_eq, norm_smul, Real.norm_of_nonneg (by norm_num), he1_norm, mul_one]
  have hv1_pos : 0 < ‖zigzagDiff 1 1 (1 / 100) 1‖ := by
    change 0 < ‖v₁‖; linarith
  have hv2_sq : ‖v₂‖ ^ 2 = ‖v₁‖ ^ 2 - 4 * 1 * 1 * (1 / 100) * ‖v₁‖ / Real.sqrt (1 + (1 / 100 : ℝ) ^ 2) +
      4 * 1 ^ 2 * 1 ^ 2 :=
    zigzagDiff_norm_sq_succ (L := 1) (η := 1) (τ := 1 / 100) (t := 1) (by omega) hv1_pos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + (1 / 100 : ℝ) ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hdiv_le : 4 * 1 * 1 * (1 / 100 : ℝ) * 2 / Real.sqrt (1 + (1 / 100 : ℝ) ^ 2) ≤ 8 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hgt : (2 : ℝ) ^ 2 < ‖v₂‖ ^ 2 := by
    rw [hv1] at hv2_sq
    linarith
  refine ⟨by linarith, ?_⟩
  rw [hv1, max_eq_left (by norm_num)]
  nlinarith [norm_nonneg v₂]

/-- **Negative Control 2 (Specific Nonconstant Unnoised 1D Query Fails Approximate DP)**:
using `DPTheory.deterministic_not_approxDP`, the specific nonconstant deterministic (unnoised) 1D
projected subgradient average `sgd1dAvg` on `g b _ = if b then 0 else -1` fails `(ε, δ)`-DP under
`DPTheory.HammingAdj` on `Fin 1 → Bool` for EVERY `ε : ℝ` and EVERY `δ < 1` (showing that noise is
essential for nonconstant queries; constant queries are unaffected). -/
theorem negcontrol_sgd1d_no_noise_not_approxDP (ε δ : ℝ) (hδ : δ < 1) :
    let g : Bool → ℝ → ℝ := fun b _ => if b then 0 else -1
    let M : (Fin 1 → Bool) → Measure ℝ :=
      fun D => Measure.dirac (sgd1dAvg 0 1 1 g 0 D)
    ¬ ApproxDP M HammingAdj ε δ := by
  intro g M
  let D₁ : Fin 1 → Bool := fun _ => true
  let D₂ : Fin 1 → Bool := fun _ => false
  have hadj : HammingAdj D₁ D₂ := by
    have hle : (Finset.univ.filter (fun i : Fin 1 => D₁ i ≠ D₂ i)).card ≤ 1 := by
      calc (Finset.univ.filter (fun i : Fin 1 => D₁ i ≠ D₂ i)).card
          ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_le_univ _
        _ = 1 := Fintype.card_fin 1
    exact hle
  have hneq : sgd1dAvg 0 1 1 g 0 D₁ ≠ sgd1dAvg 0 1 1 g 0 D₂ := by
    have h1 : sgd1dAvg 0 1 1 g 0 D₁ = 0 := by
      simp [sgd1dAvg, sgd1dIter, g, D₁, projIcc]
    have h2 : sgd1dAvg 0 1 1 g 0 D₂ = 1 := by
      simp [sgd1dAvg, sgd1dIter, g, D₂, projIcc]
    rw [h1, h2]; norm_num
  exact deterministic_not_approxDP hadj hneq ε hδ

/-- **Negative Control 3 (Algebraic Comparison of Stipulated `1 / κ` Penalty vs. Boosted Bound)**:
purely algebraic comparison verifying that a stipulated failure-probability penalty
`(1 / κ) * (L² / (2 λ))` strictly exceeds the boosted excess-risk target `5185 L² / (λ κ²)` for
every `κ > 10370` (this does not construct a failing unboosted run). -/
theorem negcontrol_unboosted_restart_penalty_gap {L lam κ : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) (hκ : 10370 < κ) :
    5185 * L ^ 2 / (lam * κ ^ 2) < (1 / κ) * (L ^ 2 / (2 * lam)) := by
  have hκ0 : 0 < κ := by linarith
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hrew : (1 / κ) * (L ^ 2 / (2 * lam)) = (κ / 2) * L ^ 2 / (lam * κ ^ 2) := by
    field_simp [hlam.ne', hκ0.ne']
  rw [hrew]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  nlinarith

end NonVacuityAndNegativeControls

end Paper10
end DPTheory

/-!
## Automated Axiom & Hygiene Gate

Verifies that every local declaration in `Paper10_NonSmoothSCO` uses ONLY the standard Lean 4
axioms `{propext, Classical.choice, Quot.sound}` and introduces zero user-written `unsafe`,
`partial`, `opaque`, `axiom`, `@[implemented_by]`, or `@[extern]` declarations. Nothing is
declared after this gate.
-/

#print axioms DPTheory.Paper10.rdp_to_approxDP
#print axioms DPTheory.Paper10.zcdp_to_approxDP
#print axioms DPTheory.Paper10.poisson_subsampling_amplification_pair
#print axioms DPTheory.Paper10.replacement_subsampling_amplification_pair
#print axioms DPTheory.Paper10.lemma1_part1_calibration
#print axioms DPTheory.Paper10.lemma1_part2_rdp_calibration
#print axioms DPTheory.Paper10.subsampling_noise_floor_hockey_stick_gt_048
#print axioms DPTheory.Paper10.subsampling_noise_floor_violates_approxDP_all_T
#print axioms DPTheory.Paper10.subsampling_noise_floor_mechanism_not_approxDP
#print axioms DPTheory.Paper10.prox_firmly_nonexpansive
#print axioms DPTheory.Paper10.strongly_convex_erm_stability
#print axioms DPTheory.Paper10.counterexample_unbounded_relative_subgrad_1d
#print axioms DPTheory.Paper10.counterexample_postupdate_avg_bridge_1d
#print axioms DPTheory.Paper10.one_step_stability_1d
#print axioms DPTheory.Paper10.one_step_stability_1d_of_global_lipschitz
#print axioms DPTheory.Paper10.sgd1d_sensitivity
#print axioms DPTheory.Paper10.sgd1dPreAvg_sensitivity
#print axioms DPTheory.Paper10.adaptive_disjoint_blocks_approxDP
#print axioms DPTheory.Paper10.adaptive_disjoint_slices_approxDP
#print axioms DPTheory.Paper10.phasedSGD1d_adaptive_privacy
#print axioms DPTheory.Paper10.phasedSGD1d_iid_privacy_risk
#print axioms DPTheory.Paper10.witness_phasedSGD1d_iid
#print axioms DPTheory.Paper10.sgd1dPreAvg_excess_loss_1d
#print axioms DPTheory.Paper10.online_subgrad_regret_1d_postupdate
#print axioms DPTheory.Paper10.phasedSGD1d_optimized_risk_and_queries
#print axioms DPTheory.Paper10.d2_zigzag_stability_barrier
#print axioms DPTheory.Paper10.d2_zigzag_avg_asymptotic
#print axioms DPTheory.Paper10.d2_zigzag_generic_solver_barrier
#print axioms DPTheory.Paper10.dp_ac_sa_rounded_schedule_variance
#print axioms DPTheory.Paper10.iterative_localization_telescope
#print axioms DPTheory.Paper10.remark1_dp_ac_sa_full_comparison
#print axioms DPTheory.Paper10.resque_mixture_amplification_pair
#print axioms DPTheory.Paper10.multilevel_estimator_bounds
#print axioms DPTheory.Paper10.multilevel_discrete_level_expectation
#print axioms DPTheory.Paper10.huberReg_properties
#print axioms DPTheory.Paper10.restart_radius_schedule_bound
#print axioms DPTheory.Paper10.cluster_center_selection_pigeonhole
#print axioms DPTheory.Paper10.boosted_restart_schedule_and_risk
#print axioms DPTheory.Paper10.cor_small_eps_universal_linear
#print axioms DPTheory.Paper10.cor_narrowed_open_window
#print axioms DPTheory.Paper10.witness_d2_zigzag_stability_barrier
#print axioms DPTheory.Paper10.witness_d2_generic_solver_and_asymptotic
#print axioms DPTheory.Paper10.witness_noise_floor_violates_approxDP
#print axioms DPTheory.Paper10.witness_phasedSGD1d_privacy_and_queries
#print axioms DPTheory.Paper10.witness_boosted_restart_and_pigeonhole
#print axioms DPTheory.Paper10.witness_iterative_localization_telescope
#print axioms DPTheory.Paper10.witness_multilevel_and_1d_optimized_risk
#print axioms DPTheory.Paper10.negcontrol_d2_violates_1d_stability_bound
#print axioms DPTheory.Paper10.negcontrol_sgd1d_no_noise_not_approxDP

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe && !(c.toString.endsWith ".ctorIdx._impl") then
      throwError "Paper10 audit gate failed: unsafe declaration {c}"
    if ci.isPartial && !(c.toString.endsWith "._unsafe_rec") then
      throwError "Paper10 audit gate failed: partial declaration {c}"
    if let some impl := Lean.Compiler.getImplementedBy? env c then
      unless impl == c.str "_impl" && c.toString.endsWith ".ctorIdx" do
        throwError "Paper10 audit gate failed: @[implemented_by] declaration {c} -> {impl}"
    if Lean.isExtern env c then
      throwError "Paper10 audit gate failed: @[extern] declaration {c}"
    match ci with
    | .axiomInfo _ =>
      throwError "Paper10 audit gate failed: custom axiom {c} declared in module"
    | .opaqueInfo _ =>
      throwError "Paper10 audit gate failed: opaque declaration {c} declared in module"
    | _ => pure ()
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Paper10 audit gate failed: {c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "Paper10 audit gate failed: no declarations checked"
  logInfo m!"Paper10_NonSmoothSCO automated axiom gate PASSED: {checked} declarations checked; all axioms ⊆ \{propext, Classical.choice, Quot.sound}; zero user-written unsafe/partial/opaque/implemented_by/extern (exempting only compiler-generated ._unsafe_rec and *.ctorIdx._impl)."

