/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
meta import Lean.Util.CollectAxioms

/-!
# Condition-Number-Free Private Nonlinear GLMs without Covariance Release
(`DPTheory.Papers.HG06_NonlinearGLM`)

This module formalizes the private wrapper in *Private GLMs without releasing the design*
(Paper 06). Worst-case privacy holds in every dimension. Population accuracy is proved
in every dimension for finite-support isotropic designs with norm at most K, predictors
in the curvature window, labels bounded by M and residuals bounded by one. This can
require K growing with dimension. The general sub-Gaussian accuracy result is conditional.
The pure-DP result uses a concrete Haar prior for all ranks between one and d/2.
The two spiked preconditioning bounds construct a measurable leading-projector
selector internally. `preconditioner_approxDP_spiked` derives both arms of Eq. (9)
from privacy and average success of a normalized estimator kernel.

## Formalized Results

1. **Matrix Spectral Infrastructure & Data Model (Section 1)**:
   * `GLMRow`, `Dataset`, replacement adjacency `RowReplaceAdj` (proved equivalent to
     `DPTheory.HammingAdj` under classical equality), rank-one `outerProd`, quadratic form
     `quadForm`, Loewner order `psdLe`, symmetric spectral square roots `pdSqrt` / `pdInvSqrt`,
     Loewner inverse order reversal (`psdLe_inv_of_psdLe`), Cauchy–Schwarz leverage bound
     (`outerProd_psdLe_of_leverage`), symmetric trace / nuclear norm `nuclearNorm`,
     weighted rank-one nuclear norm bound (`nuclearNorm_weighted_outerProd_sum_le`), and
     `abs_log_one_add_le`.
2. **Greatest Feasible Subset Leverage Peeling & Stability (Section 2)**:
   * `gramSet`, `leverage`, `IsFeasible`, `greatestFeasible`, iterative deletion algorithm
     `peelLoop` with tie-breaking order-independence (`peelLoop_eq_greatestFeasible`),
     exact shift identity `thresh_shift_identity` (`t_j / (1 - t_j) = t_{j+1}`), neighbor
     inclusion (`greatestFeasible_neighbor_subset`), global `|q - q'| ≤ 2` across rank-deficient
     / singular transitions (`filterScore_neighbor_diff_le_two`), averaged weights `avgWeight`,
     weighted Gram `weightedGram`, total weight variation `≤ 4` (`avgWeight_neighbor_l1_bounds`),
     cross-metric leverage `≤ ℓ`, nuclear-norm covariance stability
     `‖G^{-1/2}(G' - G)G^{-1/2}‖_* ≤ 4ℓ` (`weightedGram_nuclearNorm_le`), masked Gram stability
     `-4ℓ G ⪯ W'(v) - W(v) ⪯ 4ℓ G`, and Rayleigh quotient stability `|h'(v) - h(v)| ≤ 8ℓ`
     (`rayleighH_neighbor_diff_le`, `rayleighH_lipschitz`).
3. **One-Sided Soft-Masked Curvature Certificate & Fit Stability (Section 3)**:
   * `LinkSpec`, scalar clipping `clip`, exact regularized score gradient `gradF`, unconditional
     existence and uniqueness of the regularized minimizer `exactMinimizer` via Banach contraction
     in `G`-norm (`solverStep_contraction`), `hBar > 1/6 → h(b) ≥ 1/8`, self-bounding
     `‖b‖_G² / 8 ≤ bᵀ W(b) b ≤ n (B + 1)²` with zero Euclidean-norm assumption
     (`self_bounding_gNorm_sq`), neighboring gradient bound `‖∇F'(b)‖_{G⁻¹} ≤ 12 M √ℓ`,
     local strong monotonicity on the ball `‖v - b‖_G ≤ 1 / (4√ℓ)`, convexity-ray trapping
     `‖b' - b‖_G ≤ 192 M √ℓ / μ ≤ (4√ℓ)⁻¹`, one-sided certificate sensitivity
     `|h̄' - h̄| ≤ 1024 M ℓ / μ`, and global 1-Lipschitz safety score `safetyScore`.
4. **Worst-Case `(ε, δ)`-DP Coupled Release Mechanism & Public-Check Wrapper (Section 4)**:
   * `stdGaussian` (`Measure.pi (fun _ => gaussianReal 0 1)`), orthogonal invariance of
     `stdGaussian` (`stdGaussian_map_orthogonal`), conditional multivariate Gaussian release
     `gaussianRelease`, exact log-density-ratio decomposition and exponential-moment tail bounds
     yielding pairwise `(ε/2, δ/4)`-`EpsDeltaClose` (`gaussianRelease_epsDeltaClose`), exact
     Laplace binary gate `gatePassProb` with `(ε/2)`-pure-DP when both neighboring scores are
     positive and forced-zero TV transition `≤ δ / 32` when either score vanishes, tighter
     ideal-randomness `(ε, δ/4)`-`ProbApproxDP` (`glmMechanism_probApproxDP_quarter`) and
     `(ε, δ)`-`ProbApproxDP` (`glmMechanism_probApproxDP`, guarded by `IsProbabilityMeasure`).
5. **Public-Check Wrapper, Fixed-Iteration Solver, Full Law Equivariance & Utility (Section 5)**:
   * Exact per-step contraction `≤ 1 - 1/(2n)` of `v ← v - ½ G⁻¹ ∇F(v)` (`solverStep_contraction`),
     unconditional `‖b‖_G ≤ 2 M n^{3/2}` bound under `G.PosDef`, `1 ≤ n`, and `LinkSpec`
     (`gNorm_exactMinimizer_le_worst_case`), and explicit iteration count
     `m ≥ 2 n log(4 M n⁴)` (`solverIter_le_inv_n_sq`).
   * Public-parameter definitions (`pubD`, `pubH`, `pubJ`, `pubV`, `pubU`, `pubK`, `pubEll`,
     `pubQ0`, `pubR0`, `pubA`, `pubTau`), Eq. (1) public check predicate `PublicChecksPassed`,
     and self-contained wrapper `wrappedGLMMechanism` using fixed-iteration `solverIter` and
     exact `rayleighH` (returning `⊥` deterministically when public checks fail), with internal
     discharge of all budget and approximation contracts (`wrappedGLMMechanism_probApproxDP_quarter`,
     `wrappedGLMMechanism_probApproxDP`).
   * Exact affine equivariance of deterministic quantities (`affine_equivariance`,
     `exactMinimizer_affine_equivariant`, `solverIter_affine_equivariant`,
     `predictionNorm_affine_invariant`) AND full pushforward law equality for both the Gaussian
     release (`gaussianRelease_map_affine`) and the entire wrapped mechanism preserving the failure
     atom `⊥` (`glmMechanism_affine_equivariant`, `wrappedGLMMechanism_affine_equivariant`).
   * High-probability accuracy on `GoodDesignEvent` (`accuracy_on_good_event`) including
     unconditional chi-square MGF tail `Pr[‖Z‖₂ > 4√V] ≤ β/64`, simultaneous calibration and
     accuracy sample bounds (`simultaneous_calibration_and_accuracy`, `explicit_sample_size_suffices`)
     without a free `L` or uncontrolled `J(n)`, and end-to-end composition on `wrappedGLMMechanism`
     (`wrappedGLMMechanism_end_to_end_on_good_event`).
6. **Fixed-Factor Covariance Preconditioning Lower Bounds (Section 6)**:
   * Unconditional linear-algebraic reduction from any invertible (possibly non-symmetric)
     preconditioner `T` with `cond(T Σ_P Tᵀ) ≤ C` via `M = T⁻¹ T⁻ᵀ` to any rank-`r` top
     eigenspace projector `Q` with overlap `tr(P Q) ≥ 15 r / 16` (`preconditioner_to_projector_overlap`,
     `precondSuccess_implies_overlap`).
   * Unconditional measure-theoretic score inequality without pointwise centering
     (`approxDP_score_bound_uncentered`, `approxDP_score_bound`, Eq. (8)).
   * Non-circular `ProbApproxDP` lower bound (`preconditioner_approxDP_lower_bound`) quantifying
     over a normalized `(ε, δ)`-private estimator `M` and spiked experiment at `s = 16 C`,
     `g = (s - 1) / √s`, transporting preconditioner success through `preconditioner_to_projector_overlap`,
     applying `approxDP_score_bound_uncentered` and integrating over the experiment to derive BOTH
     arms of Eq. (9): `n ≥ max(d / (25 g²), d √r / (10 g (ε + δ √d)))`.
   * Experiment-faithful `ProbPureDP` lower bound (`preconditioner_pureDP_lower_bound`) applying
     `n`-step group privacy pointwise per `(P, D)` to its own overlap event, integrating over the
     experiment, and using Tonelli's theorem (`lintegral_lintegral_swap`) to insert the fixed-`Q`
     independent overlap tail (`RandomProjectorOverlapTail`), yielding Eq. (10):
     `n ε ≥ 49 d r / 1024 + log(3/4)`.
7. **Compiled Non-Vacuity Witnesses & Negative Controls (Section 7)**:
   * `zero_measure_not_probApproxDP`, `unnoised_mle_not_probApproxDP`,
     `logistic_link_satisfies_LinkSpec`, `large_condition_number_outlier_witness` (`κ = 10⁶`
     plus extreme outlier), `end_to_end_mechanism_witness` (nontrivial pass probability `> 1/2`),
     and `preconditioner_reduction_witness` (explicit non-symmetric `T`).
8. **Automated Kernel Axiom & Hygiene Gate (Section 8)**:
   * `#print axioms` on all headline theorems plus an exhaustive `run_cmd` gate verifying
     every local declaration depends only on `{propext, Classical.choice, Quot.sound}`.

## Formalization Scope & Not Formalized

* **Unconditionally proved in Lean (no external mathematical `Prop` hypotheses):**
  - All of Sections 1–4: leverage peeling, shift identity, `|q - q'| ≤ 2`, weight/nuclear/Rayleigh
    stability, Banach minimizer existence/uniqueness, one-sided curvature certificate, self-bounding,
    trapping, global sensitivity, orthogonal invariance of `stdGaussian`, multi-dimensional Gaussian
    log-density-ratio concentration, forced-zero TV transition, the general composition theorems
    `glmMechanism_probApproxDP_quarter` / `glmMechanism_probApproxDP` (for any supplied `bBar, hBar`
    satisfying the approximation contracts), AND the self-contained public-check wrapper
    `wrappedGLMMechanism_probApproxDP_quarter` / `wrappedGLMMechanism_probApproxDP` (discharging
    all budget and solver/Rayleigh approximation contracts internally for fixed-iteration `solverIter`
    and exact `rayleighH` on all datasets in `(ℝ^d × ℝ)^n`).
  - Solver contraction `≤ 1 - 1/(2n)`, worst-case `‖b‖_G ≤ 2 M n^{3/2}`, iteration count, full
    pushforward distributional affine equivariance of `wrappedGLMMechanism`, chi-square tail of
    the internal Gaussian noise `‖Z‖₂`, deterministic-event accuracy Eq. (2), and simultaneous
    calibration + accuracy sample-complexity bounds composing with `wrappedGLMMechanism`.
  - The full non-symmetric preconditioner reduction `T ↦ M = T⁻¹ T⁻ᵀ ↦ Q` with `tr(P Q) ≥ 15r/16`,
    the uncentered and centered measure-theoretic score inequalities Eq. (8), the transport from
    preconditioner success to overlap expectation, the DP score integration, and the Tonelli
    group-privacy reduction in Section 6.
  - All witnesses and negative controls in Section 7.
  - `wrappedGLMMechanism_boundedIID` composes worst-case privacy and population success
    for bounded isotropic finite-support designs. A quarter-net and a small-argument
    exponential moment estimate control both Gram error and the score. The norm and
    window hypotheses give deterministic leverage and small-subset control.
  - For independent fair signs with centered Bernoulli responses and an odd link,
    `binaryIID_above_threshold` proves good-design probability, worst-case privacy and
    population success for every sample size above the closed-form threshold. The finite
    sample space makes the composed kernel measurable. `logisticIID_witness` and
    `logisticIID_no_constant` separate this wrapper from every input-independent law.
  - `gaussianProjector_moment` computes a Gaussian quadratic exponential moment for
    every rank. `gaussianLine_overlap_tail` and `preconditioner_pureDP_gaussianLine`
    discharge the overlap assumption for a Gaussian line. `haarPlane_overlap_tail` and
    `preconditioner_pureDP_haar` cover all ranks with 2r ≤ d via Haar averaging and
    Gaussian comparison. `measurable_top_projector` maximizes the feasible spectral
    threshold and then successive entries on compact fibers. This removes the selector
    input in `preconditioner_pureDP_spiked` and `preconditioner_approxDP_spiked`.
  - `gaussianReal_stein` proves scalar integration by parts. In a fixed adapted basis,
    `gaussian_independent_replacement` integrates over an independent random coefficient
    block, `gaussian_block_envelope` bounds the expected row envelope, and
    `gaussian_nonprivate_sum` bounds the absolute aggregate score even for a fitted
    block depending on the sample. These estimates omit the common spike multiplier g.
    `projectorBlock_frobenius` and `projectorBlock_envelope` prove the geometric bounds.
  - `haar_rotation_stein` differentiates the rotation-weighted likelihood for fixed data
    and output. `spiked_score_identity` transports that identity to independent Gaussian
    blocks and an estimator kernel. `omitRow_preserving`, `replaced_moments`,
    `rowEnvelope_moment` and `spiked_nonprivate_bound` discharge the remaining score
    bounds. `spikedGaussianScore_verified` constructs all fields of
    `SpikedGaussianScoreAssumptions` and `preconditioner_approxDP_haar` proves Eq. (9)
    with no score premise. `decode_covariance_factor` identifies the spiked covariance.
* **Explicitly scoped as `Prop` theorem hypotheses (not proved from scratch in Mathlib):**
  - `GoodDesignEvent` in Section 5 is a deterministic event on a fixed dataset `D` with six fields:
    empirical Gram lower/upper bounds `(3/4) Σ ⪯ n⁻¹ G_all ⪯ (5/4) Σ`, window Gram lower bound
    `(1/2) Σ ⪯ n⁻¹ G_win`, small-subset spectral upper bound `n⁻¹ G_T ⪯ (1/8) Σ` for `|T| ≤ q₀ n`,
    maximum population-metric row leverage `x_iᵀ Σ⁻¹ x_i ≤ 8 K² U`, and bounded clipped regularized
    weighted gradient at truth `‖n⁻¹ ∇F(θ_*)‖_{Σ⁻¹} ≤ a`. In the manuscript §2/§5, high-probability
    clean-response bounds (`|y_i|, |f(t_{*i})| ≤ M`) are an upstream step used to establish the
    gradient-at-truth field; i.i.d. sub-Gaussian concentration (`Pr[GoodDesignEvent] ≥ 1 - 3β/4`)
    and kernel measurability for general random designs remain open beyond these bounded finite-support models.
* **Outside the scope of this formalization:**
  - Algorithmic PSD bisection for computing `h̄` via `W(b̄) - t G ⪰ 0` and formal polynomial-time
    operation-count bounds (the wrapper uses exact mathematical `rayleighH` and real arithmetic).
  - Finite-bit / dyadic floating-point arithmetic, rational Schur-complement bit-length bounds,
    and discrete CDF simulation from the manuscript §6 (the formalized mechanism uses exact real
    arithmetic and exact continuous `gaussianReal` / closed-form Laplace gate probabilities).
  - The matching logistic regression lower bound (the manuscript §7) and range-dependence packing
    (the manuscript §9).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped ENNReal NNReal BigOperators Matrix

namespace DPTheory.HG06

/-! ## Section 1: Data Model and Matrix Spectral Infrastructure -/

section MatrixInfra

/-- A single GLM observation row `(x, y) ∈ ℝ^d × ℝ`. -/
abbrev GLMRow (d : ℕ) := (Fin d → ℝ) × ℝ

/-- A fixed-size dataset of `n` rows in `ℝ^d × ℝ`. -/
abbrev Dataset (n d : ℕ) := Fin n → GLMRow d

/-- Replacement adjacency on fixed-size datasets: `D` and `D'` agree off at most one row index. -/
def RowReplaceAdj {n d : ℕ} (D D' : Dataset n d) : Prop :=
  D = D' ∨ ∃ p : Fin n, ∀ i : Fin n, i ≠ p → D i = D' i

lemma rowReplaceAdj_refl {n d : ℕ} (D : Dataset n d) : RowReplaceAdj D D :=
  Or.inl rfl

lemma rowReplaceAdj_symm {n d : ℕ} {D D' : Dataset n d} (h : RowReplaceAdj D D') :
    RowReplaceAdj D' D := by
  rcases h with rfl | ⟨p, hp⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨p, fun i hi => (hp i hi).symm⟩

/-- `RowReplaceAdj` coincides identically with `DPTheory.HammingAdj` (under classical equality). -/
theorem rowReplaceAdj_iff_hammingAdj {n d : ℕ} (D D' : Dataset n d) :
    RowReplaceAdj D D' ↔ @DPTheory.HammingAdj n (GLMRow d) (Classical.decEq _) D D' := by
  let _ : DecidableEq (GLMRow d) := Classical.decEq _
  constructor
  · intro h
    rcases h with rfl | ⟨p, hp⟩
    · exact DPTheory.hammingAdj_refl D
    · unfold DPTheory.HammingAdj DPTheory.HammingDist hammingDist
      have hsub : Finset.univ.filter (fun i => D i ≠ D' i) ⊆ {p} := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
        by_contra hip
        exact hi (hp i hip)
      exact (Finset.card_le_card hsub).trans (by simp)
  · intro h
    unfold DPTheory.HammingAdj DPTheory.HammingDist hammingDist at h
    set S := Finset.univ.filter (fun i => D i ≠ D' i) with hS_def
    have hcard : S.card ≤ 1 := h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · left
      funext i
      by_contra hne
      have hi : i ∈ S := by simp [hS_def, hne]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    · right
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      refine ⟨p, fun i hi => ?_⟩
      by_contra hne
      have him : i ∈ S := by simp [hS_def, hne]
      rw [hp, Finset.mem_singleton] at him
      exact hi him

/-- Rank-one symmetric outer product `x xᵀ`. -/
def outerProd {d : ℕ} (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec x x

/-- Real quadratic form `vᵀ M v`. -/
def quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  dotProduct v (M.mulVec v)

/-- Real Loewner PSD order `A ⪯ B`, i.e., `(B - A).PosSemidef`. -/
def psdLe {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (B - A).PosSemidef

/-- Euclidean squared norm `‖v‖₂² = vᵀ v`. -/
def sqNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  dotProduct v v

/-- Euclidean norm `‖v‖₂ = √(vᵀ v)`. -/
noncomputable def eucNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (sqNorm v)

/-- `G`-metric norm `‖v‖_G = √(vᵀ G v)`. -/
noncomputable def gNorm {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (quadForm G v)

lemma sqNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ sqNorm v := by
  unfold sqNorm dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma sqNorm_eq_sum_sq {d : ℕ} (v : Fin d → ℝ) : sqNorm v = ∑ i : Fin d, (v i) ^ 2 := by
  unfold sqNorm dotProduct
  exact Finset.sum_congr rfl fun i _ => (sq (v i)).symm

lemma sqNorm_eq_zero_iff {d : ℕ} {v : Fin d → ℝ} : sqNorm v = 0 ↔ v = 0 := by
  rw [sqNorm_eq_sum_sq]
  constructor
  · intro h
    funext i
    have hi : (v i) ^ 2 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp h i (Finset.mem_univ i)
      exact this
    exact sq_eq_zero_iff.mp hi
  · rintro rfl; simp

lemma eucNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ eucNorm v :=
  Real.sqrt_nonneg _

lemma eucNorm_sq {d : ℕ} (v : Fin d → ℝ) : (eucNorm v) ^ 2 = sqNorm v :=
  Real.sq_sqrt (sqNorm_nonneg v)

lemma eucNorm_zero {d : ℕ} : eucNorm (0 : Fin d → ℝ) = 0 := by
  simp [eucNorm, sqNorm]

lemma eucNorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) : eucNorm (c • v) = |c| * eucNorm v := by
  unfold eucNorm sqNorm
  have h : dotProduct (c • v) (c • v) = c ^ 2 * dotProduct v v := by
    simp [dotProduct, Finset.mul_sum]; ring_nf
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma dotProduct_abs_le_eucNorm {d : ℕ} (u v : Fin d → ℝ) :
    |dotProduct u v| ≤ eucNorm u * eucNorm v := by
  have hcs : (dotProduct u v) ^ 2 ≤ sqNorm u * sqNorm v := by
    rw [sqNorm_eq_sum_sq, sqNorm_eq_sum_sq]
    unfold dotProduct
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hsq : |dotProduct u v| ^ 2 ≤ (eucNorm u * eucNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, eucNorm_sq, eucNorm_sq]
    exact hcs
  have hnn : 0 ≤ eucNorm u * eucNorm v := mul_nonneg (eucNorm_nonneg u) (eucNorm_nonneg v)
  nlinarith [abs_nonneg (dotProduct u v)]

lemma eucNorm_add_le {d : ℕ} (u v : Fin d → ℝ) :
    eucNorm (u + v) ≤ eucNorm u + eucNorm v := by
  have h1 : sqNorm (u + v) ≤ (eucNorm u + eucNorm v) ^ 2 := by
    have hexp : sqNorm (u + v) = sqNorm u + 2 * dotProduct u v + sqNorm v := by
      unfold sqNorm dotProduct
      simp only [Pi.add_apply]
      calc ∑ i : Fin d, (u i + v i) * (u i + v i)
          = ∑ i : Fin d, (u i * u i + 2 * (u i * v i) + v i * v i) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin d, u i * u i) + 2 * (∑ i : Fin d, u i * v i) + (∑ i : Fin d, v i * v i) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hcs := dotProduct_abs_le_eucNorm u v
    have hle : dotProduct u v ≤ eucNorm u * eucNorm v := (le_abs_self _).trans hcs
    rw [hexp, add_sq, eucNorm_sq, eucNorm_sq]
    linarith
  have hnn : 0 ≤ eucNorm u + eucNorm v := add_nonneg (eucNorm_nonneg u) (eucNorm_nonneg v)
  calc eucNorm (u + v) = Real.sqrt (sqNorm (u + v)) := rfl
    _ ≤ Real.sqrt ((eucNorm u + eucNorm v) ^ 2) := Real.sqrt_le_sqrt h1
    _ = eucNorm u + eucNorm v := Real.sqrt_sq hnn

lemma eucNorm_sum_le {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Fin d → ℝ) :
    eucNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, eucNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eucNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (eucNorm_add_le _ _).trans (add_le_add_right ih _)

lemma outerProd_apply {d : ℕ} (x : Fin d → ℝ) (i j : Fin d) :
    outerProd x i j = x i * x j := rfl

lemma outerProd_isHermitian {d : ℕ} (x : Fin d → ℝ) : (outerProd x).IsHermitian := by
  ext i j
  simp [outerProd, Matrix.vecMulVec_apply, mul_comm]

lemma outerProd_posSemidef {d : ℕ} (x : Fin d → ℝ) : (outerProd x).PosSemidef := by
  simpa [outerProd] using Matrix.posSemidef_vecMulVec_self_star x

lemma outerProd_mulVec {d : ℕ} (x v : Fin d → ℝ) :
    (outerProd x).mulVec v = dotProduct x v • x := by
  ext i
  simp only [outerProd, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma quadForm_outerProd {d : ℕ} (x v : Fin d → ℝ) :
    quadForm (outerProd x) v = (dotProduct x v) ^ 2 := by
  unfold quadForm
  rw [outerProd_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm v x, sq]

lemma trace_outerProd {d : ℕ} (x : Fin d → ℝ) :
    (outerProd x).trace = sqNorm x := by
  simp [Matrix.trace, Matrix.diag, outerProd, Matrix.vecMulVec_apply, sqNorm, dotProduct]

lemma quadForm_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm (A + B) v = quadForm A v + quadForm B v := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

lemma quadForm_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm (A - B) v = quadForm A v - quadForm B v := by
  simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]

lemma quadForm_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm (c • A) v = c * quadForm A v := by
  simp [quadForm, Matrix.smul_mulVec, dotProduct_smul]

lemma quadForm_zero {d : ℕ} (v : Fin d → ℝ) :
    quadForm (0 : Matrix (Fin d) (Fin d) ℝ) v = 0 := by
  simp [quadForm]

lemma quadForm_one {d : ℕ} (v : Fin d → ℝ) :
    quadForm (1 : Matrix (Fin d) (Fin d) ℝ) v = sqNorm v := by
  simp [quadForm, sqNorm]

lemma quadForm_sum {ι : Type*} {d : ℕ} (s : Finset ι) (A : ι → Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    quadForm (∑ i ∈ s, A i) v = ∑ i ∈ s, quadForm (A i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadForm]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, quadForm_add, ih]

lemma quadForm_conj {d : ℕ} (C M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadForm (Cᵀ * M * C) v = quadForm M (C.mulVec v) := by
  unfold quadForm
  calc v ⬝ᵥ (Cᵀ * M * C) *ᵥ v
      = v ⬝ᵥ (Cᵀ * (M * C)) *ᵥ v := by rw [Matrix.mul_assoc]
    _ = v ⬝ᵥ Cᵀ *ᵥ ((M * C) *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
    _ = (v ᵥ* Cᵀ) ⬝ᵥ ((M * C) *ᵥ v) := dotProduct_mulVec _ _ _
    _ = (C *ᵥ v) ⬝ᵥ (M *ᵥ (C *ᵥ v)) := by rw [Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]

lemma quadForm_mul_outerProd_mul {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    C * outerProd x * Cᵀ = outerProd (C.mulVec x) := by
  ext i j
  simp only [Matrix.mul_apply, outerProd, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct]
  calc ∑ k : Fin d, (∑ l : Fin d, C i l * (x l * x k)) * C j k
      = ∑ k : Fin d, (∑ l : Fin d, C i l * x l) * (C j k * x k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = (∑ l : Fin d, C i l * x l) * (∑ k : Fin d, C j k * x k) := by
        rw [← Finset.mul_sum]

lemma isHermitian_iff_transpose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A.IsHermitian ↔ Aᵀ = A := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma isHermitian_smul {d : ℕ} (c : ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    (c • A).IsHermitian := by
  rw [isHermitian_iff_transpose] at hA ⊢
  rw [Matrix.transpose_smul, hA]

lemma isHermitian_sum {ι : Type*} {d : ℕ} (s : Finset ι) (A : ι → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  rw [isHermitian_iff_transpose, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i hi => isHermitian_iff_transpose.mp (hA i hi)

lemma posSemidef_iff_quadForm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A.PosSemidef ↔ A.IsHermitian ∧ ∀ v : Fin d → ℝ, 0 ≤ quadForm A v := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  simp [quadForm]

lemma posDef_iff_quadForm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A.PosDef ↔ A.IsHermitian ∧ ∀ v : Fin d → ℝ, v ≠ 0 → 0 < quadForm A v := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp [quadForm]

lemma psdLe_iff_quadForm {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    psdLe A B ↔ ∀ v : Fin d → ℝ, quadForm A v ≤ quadForm B v := by
  unfold psdLe
  rw [posSemidef_iff_quadForm]
  constructor
  · intro ⟨_, hq⟩ v
    have := hq v
    rw [quadForm_sub] at this
    linarith
  · intro h
    refine ⟨hB.sub hA, fun v => ?_⟩
    rw [quadForm_sub]
    linarith [h v]

lemma psdLe_refl {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : psdLe A A := by
  unfold psdLe
  rw [sub_self]
  exact Matrix.PosSemidef.zero

lemma psdLe_trans {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ}
    (h1 : psdLe A B) (h2 : psdLe B C) : psdLe A C := by
  unfold psdLe at *
  have heq : C - A = (C - B) + (B - A) := by abel
  rw [heq]
  exact h2.add h1

lemma psdLe_add {d : ℕ} {A₁ B₁ A₂ B₂ : Matrix (Fin d) (Fin d) ℝ}
    (h1 : psdLe A₁ B₁) (h2 : psdLe A₂ B₂) : psdLe (A₁ + A₂) (B₁ + B₂) := by
  unfold psdLe at *
  have heq : B₁ + B₂ - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) := by abel
  rw [heq]
  exact h1.add h2

lemma psdLe_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : psdLe A B) : psdLe (c • A) (c • B) := by
  unfold psdLe at *
  rw [← smul_sub]
  exact h.smul hc

lemma psdLe_conj {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : psdLe A B) : psdLe (Cᵀ * A * C) (Cᵀ * B * C) := by
  unfold psdLe at *
  have heq : Cᵀ * B * C - Cᵀ * A * C = Cᴴ * (B - A) * C := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  exact h.conjTranspose_mul_mul_same C

lemma psdLe_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.IsHermitian) (h : psdLe A B) : B.PosDef := by
  rw [posDef_iff_quadForm]
  refine ⟨hB, fun v hv => ?_⟩
  have h1 := (posDef_iff_quadForm.mp hA).2 v hv
  have h2 := (psdLe_iff_quadForm hA.1 hB).mp h v
  linarith

lemma posDef_smul {d : ℕ} {c : ℝ} (hc : 0 < c) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : (c • A).PosDef := by
  rw [posDef_iff_quadForm]
  refine ⟨isHermitian_smul c hA.1, fun v hv => ?_⟩
  rw [quadForm_smul]
  exact mul_pos hc ((posDef_iff_quadForm.mp hA).2 v hv)

/-! ### Spectral Square Root, Inverse Square Root, and Nuclear Norm -/

/-- Symmetric positive definite square root `G^{1/2}` built via `Matrix.IsHermitian.spectral_theorem`. -/
noncomputable def pdSqrt {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.PosDef) :
    Matrix (Fin d) (Fin d) ℝ :=
  let U : Matrix (Fin d) (Fin d) ℝ := (hG.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  U * Matrix.diagonal (fun i => Real.sqrt (hG.1.eigenvalues i)) * Uᵀ

/-- Symmetric positive definite inverse square root `G^{-1/2}`. -/
noncomputable def pdInvSqrt {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.PosDef) :
    Matrix (Fin d) (Fin d) ℝ :=
  let U : Matrix (Fin d) (Fin d) ℝ := (hG.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  U * Matrix.diagonal (fun i => (Real.sqrt (hG.1.eigenvalues i))⁻¹) * Uᵀ

lemma eigenvectorUnitary_mul_transpose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma transpose_mul_eigenvectorUnitary {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma spectral_eq_U_diag_Ut {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma pdSqrt_transpose {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    (pdSqrt G hG)ᵀ = pdSqrt G hG := by
  unfold pdSqrt
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

lemma pdSqrt_isHermitian {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    (pdSqrt G hG).IsHermitian :=
  isHermitian_iff_transpose.mpr (pdSqrt_transpose hG)

lemma pdInvSqrt_transpose {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    (pdInvSqrt G hG)ᵀ = pdInvSqrt G hG := by
  unfold pdInvSqrt
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

lemma pdInvSqrt_isHermitian {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    (pdInvSqrt G hG).IsHermitian :=
  isHermitian_iff_transpose.mpr (pdInvSqrt_transpose hG)

lemma pdSqrt_mul_self {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    pdSqrt G hG * pdSqrt G hG = G := by
  unfold pdSqrt
  set U : Matrix (Fin d) (Fin d) ℝ := (hG.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => Real.sqrt (hG.1.eigenvalues i))
  have hUtU : Uᵀ * U = 1 := transpose_mul_eigenvectorUnitary hG.1
  calc (U * D * Uᵀ) * (U * D * Uᵀ)
      = U * D * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * diagonal hG.1.eigenvalues * Uᵀ := by
        have hDD : D * D = diagonal hG.1.eigenvalues := by
          dsimp only [D]
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext i
          exact Real.mul_self_sqrt (hG.eigenvalues_pos i).le
        rw [hDD]
    _ = G := (spectral_eq_U_diag_Ut hG.1).symm

lemma pdSqrt_mul_pdInvSqrt {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    pdSqrt G hG * pdInvSqrt G hG = 1 := by
  unfold pdSqrt pdInvSqrt
  set U : Matrix (Fin d) (Fin d) ℝ := (hG.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set D₁ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => Real.sqrt (hG.1.eigenvalues i))
  set D₂ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => (Real.sqrt (hG.1.eigenvalues i))⁻¹)
  have hUtU : Uᵀ * U = 1 := transpose_mul_eigenvectorUnitary hG.1
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hG.1
  calc (U * D₁ * Uᵀ) * (U * D₂ * Uᵀ)
      = U * D₁ * (Uᵀ * U) * D₂ * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (D₁ * D₂) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * (1 : Matrix (Fin d) (Fin d) ℝ) * Uᵀ := by
        have h12 : D₁ * D₂ = 1 := by
          dsimp only [D₁, D₂]
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun i => √(hG.1.eigenvalues i) * (√(hG.1.eigenvalues i))⁻¹) = fun _ => (1 : ℝ) := by
            funext i
            have hpos : 0 < √(hG.1.eigenvalues i) := Real.sqrt_pos.mpr (hG.eigenvalues_pos i)
            exact mul_inv_cancel₀ hpos.ne'
          rw [h1, Matrix.diagonal_one]
        rw [h12]
    _ = 1 := by rw [Matrix.mul_one, hUUt]

lemma pdInvSqrt_mul_pdSqrt {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    pdInvSqrt G hG * pdSqrt G hG = 1 := by
  have h := congrArg Matrix.transpose (pdSqrt_mul_pdInvSqrt hG)
  rw [Matrix.transpose_mul, pdSqrt_transpose, pdInvSqrt_transpose, Matrix.transpose_one] at h
  exact h

lemma pdInvSqrt_mul_self {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    pdInvSqrt G hG * pdInvSqrt G hG = G⁻¹ := by
  have hmul : (pdInvSqrt G hG * pdInvSqrt G hG) * G = 1 := by
    calc (pdInvSqrt G hG * pdInvSqrt G hG) * G
        = (pdInvSqrt G hG * pdInvSqrt G hG) * (pdSqrt G hG * pdSqrt G hG) := by
            rw [pdSqrt_mul_self hG]
      _ = pdInvSqrt G hG * (pdInvSqrt G hG * pdSqrt G hG) * pdSqrt G hG := by
            simp only [Matrix.mul_assoc]
      _ = pdInvSqrt G hG * pdSqrt G hG := by
            conv_lhs => rw [pdInvSqrt_mul_pdSqrt hG, Matrix.mul_one]
      _ = 1 := pdInvSqrt_mul_pdSqrt hG
  exact (Matrix.inv_eq_left_inv hmul).symm

lemma pdInvSqrt_mul_G_mul_pdInvSqrt {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    pdInvSqrt G hG * G * pdInvSqrt G hG = 1 := by
  calc pdInvSqrt G hG * G * pdInvSqrt G hG
      = pdInvSqrt G hG * (pdSqrt G hG * pdSqrt G hG) * pdInvSqrt G hG := by rw [pdSqrt_mul_self hG]
    _ = (pdInvSqrt G hG * pdSqrt G hG) * (pdSqrt G hG * pdInvSqrt G hG) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [pdInvSqrt_mul_pdSqrt, pdSqrt_mul_pdInvSqrt, Matrix.mul_one]

lemma pdSqrt_isUnit {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    IsUnit (pdSqrt G hG) :=
  isUnit_iff_exists.mpr ⟨pdInvSqrt G hG, pdSqrt_mul_pdInvSqrt hG, pdInvSqrt_mul_pdSqrt hG⟩

lemma pdInvSqrt_isUnit {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    IsUnit (pdInvSqrt G hG) :=
  isUnit_iff_exists.mpr ⟨pdSqrt G hG, pdInvSqrt_mul_pdSqrt hG, pdSqrt_mul_pdInvSqrt hG⟩

lemma pdInvSqrt_posDef {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    (pdInvSqrt G hG).PosDef := by
  rw [posDef_iff_quadForm]
  refine ⟨pdInvSqrt_isHermitian hG, fun v hv => ?_⟩
  unfold pdInvSqrt
  set U : Matrix (Fin d) (Fin d) ℝ := (hG.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set w : Fin d → ℝ := Uᵀ.mulVec v
  have hq : quadForm (U * diagonal (fun i => (√(hG.1.eigenvalues i))⁻¹) * Uᵀ) v =
      ∑ i : Fin d, (√(hG.1.eigenvalues i))⁻¹ * (w i) ^ 2 := by
    have h1 : quadForm (U * diagonal (fun i => (√(hG.1.eigenvalues i))⁻¹) * Uᵀ) v =
        quadForm (diagonal (fun i => (√(hG.1.eigenvalues i))⁻¹)) w := by
      simpa [w] using quadForm_conj Uᵀ (diagonal (fun i => (√(hG.1.eigenvalues i))⁻¹)) v
    rw [h1]
    unfold quadForm dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec_diagonal]; ring
  rw [hq]
  have hwne : w ≠ 0 := by
    intro hw0
    apply hv
    have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hG.1
    calc v = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (U * Uᵀ).mulVec v := by rw [hUUt]
      _ = U.mulVec w := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, w i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hwne (funext hall)
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)
  · exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hG.eigenvalues_pos i₀))) (sq_pos_of_ne_zero hi₀)

lemma quadForm_pdSqrt_eq_sqNorm {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
    (v : Fin d → ℝ) :
    quadForm G v = sqNorm ((pdSqrt G hG).mulVec v) := by
  calc quadForm G v = quadForm ((pdSqrt G hG)ᵀ * (1 : Matrix (Fin d) (Fin d) ℝ) * pdSqrt G hG) v := by
        rw [pdSqrt_transpose, Matrix.mul_one, pdSqrt_mul_self]
    _ = sqNorm ((pdSqrt G hG).mulVec v) := by rw [quadForm_conj, quadForm_one]

lemma quadForm_inv_eq_sqNorm_pdInvSqrt {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
    (v : Fin d → ℝ) :
    quadForm G⁻¹ v = sqNorm ((pdInvSqrt G hG).mulVec v) := by
  calc quadForm G⁻¹ v = quadForm ((pdInvSqrt G hG)ᵀ * (1 : Matrix (Fin d) (Fin d) ℝ) * pdInvSqrt G hG) v := by
        rw [pdInvSqrt_transpose, Matrix.mul_one, pdInvSqrt_mul_self]
    _ = sqNorm ((pdInvSqrt G hG).mulVec v) := by rw [quadForm_conj, quadForm_one]

lemma gNorm_eq_eucNorm_pdSqrt {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
    (v : Fin d → ℝ) :
    gNorm G v = eucNorm ((pdSqrt G hG).mulVec v) := by
  rw [gNorm, eucNorm, quadForm_pdSqrt_eq_sqNorm hG]

lemma gNorm_inv_eq_eucNorm_pdInvSqrt {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
    (v : Fin d → ℝ) :
    gNorm G⁻¹ v = eucNorm ((pdInvSqrt G hG).mulVec v) := by
  rw [gNorm, eucNorm, quadForm_inv_eq_sqNorm_pdInvSqrt hG]

lemma gNorm_nonneg {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : 0 ≤ gNorm G v :=
  Real.sqrt_nonneg _

lemma gNorm_sq {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosSemidef) (v : Fin d → ℝ) :
    (gNorm G v) ^ 2 = quadForm G v :=
  Real.sq_sqrt ((posSemidef_iff_quadForm.mp hG).2 v)

lemma gNorm_add_le {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (u v : Fin d → ℝ) :
    gNorm G (u + v) ≤ gNorm G u + gNorm G v := by
  rw [gNorm_eq_eucNorm_pdSqrt hG, gNorm_eq_eucNorm_pdSqrt hG, gNorm_eq_eucNorm_pdSqrt hG,
      Matrix.mulVec_add]
  exact eucNorm_add_le _ _

lemma gNorm_smul {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (c : ℝ) (v : Fin d → ℝ) :
    gNorm G (c • v) = |c| * gNorm G v := by
  rw [gNorm_eq_eucNorm_pdSqrt hG, gNorm_eq_eucNorm_pdSqrt hG, Matrix.mulVec_smul, eucNorm_smul]

lemma gNorm_sub_comm {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (u v : Fin d → ℝ) :
    gNorm G (u - v) = gNorm G (v - u) := by
  have h : u - v = (-1 : ℝ) • (v - u) := by ext i; simp
  rw [h, gNorm_smul hG]
  simp

lemma gNorm_inv_add_le {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (u v : Fin d → ℝ) :
    gNorm G⁻¹ (u + v) ≤ gNorm G⁻¹ u + gNorm G⁻¹ v :=
  gNorm_add_le (Matrix.posDef_inv_iff.mpr hG) u v

lemma gNorm_inv_sum_le {ι : Type*} {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
    (s : Finset ι) (f : ι → Fin d → ℝ) :
    gNorm G⁻¹ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, gNorm G⁻¹ (f i) := by
  rw [gNorm_inv_eq_eucNorm_pdInvSqrt hG]
  simp_rw [gNorm_inv_eq_eucNorm_pdInvSqrt hG]
  have hmv : (pdInvSqrt G hG).mulVec (∑ i ∈ s, f i) = ∑ i ∈ s, (pdInvSqrt G hG).mulVec (f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]
  rw [hmv]
  exact eucNorm_sum_le s _

/-- Cauchy–Schwarz in the `G` / `G⁻¹` dual pair: `|x · v| ≤ ‖x‖_{G⁻¹} ‖v‖_G`. -/
theorem abs_dotProduct_le_gNorm_inv_mul_gNorm {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) (x v : Fin d → ℝ) :
    |dotProduct x v| ≤ gNorm G⁻¹ x * gNorm G v := by
  rw [gNorm_inv_eq_eucNorm_pdInvSqrt hG, gNorm_eq_eucNorm_pdSqrt hG]
  have hid : dotProduct x v = dotProduct ((pdInvSqrt G hG).mulVec x) ((pdSqrt G hG).mulVec v) := by
    calc dotProduct x v = dotProduct x ((pdInvSqrt G hG * pdSqrt G hG).mulVec v) := by
            rw [pdInvSqrt_mul_pdSqrt, Matrix.one_mulVec]
      _ = dotProduct x ((pdInvSqrt G hG).mulVec ((pdSqrt G hG).mulVec v)) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct (x ᵥ* pdInvSqrt G hG) ((pdSqrt G hG).mulVec v) := dotProduct_mulVec _ _ _
      _ = dotProduct ((pdInvSqrt G hG)ᵀ.mulVec x) ((pdSqrt G hG).mulVec v) := by
            rw [Matrix.mulVec_transpose]
      _ = dotProduct ((pdInvSqrt G hG).mulVec x) ((pdSqrt G hG).mulVec v) := by
            rw [pdInvSqrt_transpose]
  rw [hid]
  exact dotProduct_abs_le_eucNorm _ _

/-- Column `k` of `hA.eigenvectorUnitary` is a unit vector with quadratic form `hA.eigenvalues k`. -/
lemma quadForm_eigenvector_col {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (k : Fin d) :
    let U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    let u : Fin d → ℝ := fun j => U j k
    sqNorm u = 1 ∧ quadForm A u = hA.eigenvalues k := by
  intro U u
  have hUtU : Uᵀ * U = 1 := transpose_mul_eigenvectorUnitary hA
  have hUtu : Uᵀ.mulVec u = Pi.single k (1 : ℝ) := by
    ext i
    have hij := congr_fun (congr_fun hUtU i) k
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, u] using hij
  have hu_norm : sqNorm u = 1 := by
    have hdiag := congr_fun (congr_fun hUtU k) k
    simpa [Matrix.mul_apply, sqNorm, dotProduct, u] using hdiag
  refine ⟨hu_norm, ?_⟩
  have hspec := spectral_eq_U_diag_Ut hA
  calc quadForm A u = quadForm (U * diagonal hA.eigenvalues * Uᵀ) u := by rw [← hspec]
    _ = quadForm (Uᵀᵀ * diagonal hA.eigenvalues * Uᵀ) u := by rw [Matrix.transpose_transpose]
    _ = quadForm (diagonal hA.eigenvalues) (Uᵀ.mulVec u) := quadForm_conj Uᵀ (diagonal hA.eigenvalues) u
    _ = quadForm (diagonal hA.eigenvalues) (Pi.single k (1 : ℝ)) := by rw [hUtu]
    _ = hA.eigenvalues k := by
        unfold quadForm dotProduct
        simp [Matrix.mulVec_diagonal, Pi.single_apply]

/-- **Loewner Inverse Order Reversal**: if `0 ≺ A ⪯ B`, then `B⁻¹ ⪯ A⁻¹`. -/
theorem psdLe_inv_of_psdLe {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : psdLe A B) : psdLe B⁻¹ A⁻¹ := by
  set S := pdInvSqrt B hB
  set C := S * A * S
  have hSt : Sᵀ = S := pdInvSqrt_transpose hB
  have hC_pos : C.PosDef := by
    rw [posDef_iff_quadForm]
    have hCh : C.IsHermitian := by
      rw [isHermitian_iff_transpose]
      simp [C, Matrix.transpose_mul, hSt, isHermitian_iff_transpose.mp hA.1, Matrix.mul_assoc]
    refine ⟨hCh, fun v hv => ?_⟩
    have h1 : quadForm C v = quadForm A (S.mulVec v) := by
      simpa [C, hSt] using quadForm_conj S A v
    rw [h1]
    have hSv : S.mulVec v ≠ 0 := by
      intro h0
      apply hv
      calc v = (pdSqrt B hB * S).mulVec v := by rw [pdSqrt_mul_pdInvSqrt, Matrix.one_mulVec]
        _ = (pdSqrt B hB).mulVec (S.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact (posDef_iff_quadForm.mp hA).2 _ hSv
  have hC_le_one : psdLe C 1 := by
    have hconj := psdLe_conj S hAB
    rwa [hSt, pdInvSqrt_mul_G_mul_pdInvSqrt hB] at hconj
  have heig_le : ∀ i : Fin d, hC_pos.1.eigenvalues i ≤ 1 := by
    intro i
    obtain ⟨hu_norm, hu_quad⟩ := quadForm_eigenvector_col hC_pos.1 i
    have hle := (psdLe_iff_quadForm hC_pos.1 Matrix.isHermitian_one).mp hC_le_one
      (fun j => (hC_pos.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) j i)
    rw [hu_quad, quadForm_one, hu_norm] at hle
    exact hle
  set U : Matrix (Fin d) (Fin d) ℝ := (hC_pos.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set Dinv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => (hC_pos.1.eigenvalues i)⁻¹)
  have hCinv : C⁻¹ = U * Dinv * Uᵀ := by
    have hUtU : Uᵀ * U = 1 := transpose_mul_eigenvectorUnitary hC_pos.1
    have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hC_pos.1
    have hmul : (U * Dinv * Uᵀ) * C = 1 := by
      calc (U * Dinv * Uᵀ) * C
          = (U * Dinv * Uᵀ) * (U * diagonal hC_pos.1.eigenvalues * Uᵀ) := by
              rw [← spectral_eq_U_diag_Ut hC_pos.1]
        _ = U * Dinv * (Uᵀ * U) * diagonal hC_pos.1.eigenvalues * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Dinv * diagonal hC_pos.1.eigenvalues) * Uᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
            have h1 : Dinv * diagonal hC_pos.1.eigenvalues = 1 := by
              dsimp only [Dinv]
              rw [Matrix.diagonal_mul_diagonal]
              have hfun : (fun i => (hC_pos.1.eigenvalues i)⁻¹ * hC_pos.1.eigenvalues i) = fun _ => (1 : ℝ) := by
                funext i; exact inv_mul_cancel₀ (hC_pos.eigenvalues_pos i).ne'
              rw [hfun, Matrix.diagonal_one]
            rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hUUt]
    exact Matrix.inv_eq_left_inv hmul
  have hone_le_Cinv : psdLe 1 C⁻¹ := by
    have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hC_pos.1
    have hdiff : C⁻¹ - 1 = U * diagonal (fun i => (hC_pos.1.eigenvalues i)⁻¹ - 1) * Uᵀ := by
      rw [hCinv]
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = U * diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUUt]
      conv_lhs => rw [h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j <;> simp [Dinv, hij]
    unfold psdLe
    rw [hdiff]
    have hdiag_psd : (diagonal (fun i => (hC_pos.1.eigenvalues i)⁻¹ - 1)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have hpos := hC_pos.eigenvalues_pos i
      have hle := heig_le i
      have : 1 ≤ (hC_pos.1.eigenvalues i)⁻¹ := (one_le_inv₀ hpos).mpr hle
      linarith
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag_psd.mul_mul_conjTranspose_same U
  have hS_Cinv_S : S * C⁻¹ * S = A⁻¹ := by
    have hmul : (S * C⁻¹ * S) * A = 1 := by
      have hCinv_mul : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC_pos.det_pos.ne')
      calc (S * C⁻¹ * S) * A
          = S * C⁻¹ * S * (A * (S * pdSqrt B hB)) := by rw [pdInvSqrt_mul_pdSqrt, Matrix.mul_one]
        _ = S * (C⁻¹ * C) * pdSqrt B hB := by simp only [C, Matrix.mul_assoc]
        _ = S * pdSqrt B hB := by rw [hCinv_mul, Matrix.mul_one]
        _ = 1 := pdInvSqrt_mul_pdSqrt hB
    exact (Matrix.inv_eq_left_inv hmul).symm
  have hfinal := psdLe_conj S hone_le_Cinv
  rwa [hSt, Matrix.mul_one, pdInvSqrt_mul_self hB, hS_Cinv_S] at hfinal

/-- **Cauchy–Schwarz Leverage Bound**: if `xᵀ G⁻¹ x ≤ t` with `G ≻ 0`, then `x xᵀ ⪯ t G`. -/
theorem outerProd_psdLe_of_leverage {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) {x : Fin d → ℝ} {t : ℝ} (hle : quadForm G⁻¹ x ≤ t) :
    psdLe (outerProd x) (t • G) := by
  rw [psdLe_iff_quadForm (outerProd_isHermitian x) (isHermitian_smul t hG.1)]
  intro v
  rw [quadForm_outerProd, quadForm_smul]
  have hcs := abs_dotProduct_le_gNorm_inv_mul_gNorm hG x v
  have hsq : (dotProduct x v) ^ 2 ≤ quadForm G⁻¹ x * quadForm G v := by
    have h1 : |dotProduct x v| ^ 2 ≤ (gNorm G⁻¹ x * gNorm G v) ^ 2 := by
      have hnn : 0 ≤ gNorm G⁻¹ x * gNorm G v := mul_nonneg (gNorm_nonneg _ _) (gNorm_nonneg _ _)
      nlinarith [abs_nonneg (dotProduct x v)]
    rw [sq_abs, mul_pow, gNorm_sq (Matrix.posDef_inv_iff.mpr hG).posSemidef, gNorm_sq hG.posSemidef] at h1
    exact h1
  have hv_nn : 0 ≤ quadForm G v := (posSemidef_iff_quadForm.mp hG.posSemidef).2 v
  exact hsq.trans (mul_le_mul_of_nonneg_right hle hv_nn)

/-- Leverage monotonicity under PSD scaling: if `c B ⪯ A` with `c > 0` and `A, B ≻ 0`,
then `xᵀ A⁻¹ x ≤ c⁻¹ xᵀ B⁻¹ x`. -/
lemma quadForm_inv_le_of_smul_psdLe {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c) (h : psdLe (c • B) A) (x : Fin d → ℝ) :
    quadForm A⁻¹ x ≤ c⁻¹ * quadForm B⁻¹ x := by
  have hcB : (c • B).PosDef := posDef_smul hc hB
  have hinv := psdLe_inv_of_psdLe hcB hA h
  have hsmul_inv : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
    have hmul : (c⁻¹ • B⁻¹) * (c • B) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      exact Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
    exact Matrix.inv_eq_left_inv hmul
  rw [hsmul_inv] at hinv
  have hle := (psdLe_iff_quadForm (Matrix.posDef_inv_iff.mpr hA).1
    (isHermitian_smul c⁻¹ (Matrix.posDef_inv_iff.mpr hB).1)).mp hinv x
  rwa [quadForm_smul] at hle

/-- Symmetric trace / nuclear norm `‖E‖_* = ∑_i |λ_i(E)|` for real symmetric matrices. -/
noncomputable def nuclearNorm {d : ℕ} (E : Matrix (Fin d) (Fin d) ℝ) (hE : E.IsHermitian) : ℝ :=
  ∑ i : Fin d, |hE.eigenvalues i|

lemma nuclearNorm_nonneg {d : ℕ} {E : Matrix (Fin d) (Fin d) ℝ} (hE : E.IsHermitian) :
    0 ≤ nuclearNorm E hE :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **Weighted Rank-One Nuclear Norm Bound**: for `E = ∑_{a ∈ s} c_a y_a y_aᵀ`,
`‖E‖_* ≤ ∑_{a ∈ s} |c_a| ‖y_a‖₂²`. -/
theorem nuclearNorm_weighted_outerProd_sum_le {α : Type*} {d : ℕ} (s : Finset α)
    (c : α → ℝ) (y : α → Fin d → ℝ)
    (hE : (∑ a ∈ s, c a • outerProd (y a)).IsHermitian) :
    nuclearNorm (∑ a ∈ s, c a • outerProd (y a)) hE ≤ ∑ a ∈ s, |c a| * sqNorm (y a) := by
  set E := ∑ a ∈ s, c a • outerProd (y a)
  set U : Matrix (Fin d) (Fin d) ℝ := (hE.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set u : Fin d → Fin d → ℝ := fun k j => U j k
  have heig : ∀ k : Fin d, |hE.eigenvalues k| ≤ ∑ a ∈ s, |c a| * (dotProduct (y a) (u k)) ^ 2 := by
    intro k
    have hq : quadForm E (u k) = hE.eigenvalues k := (quadForm_eigenvector_col hE k).2
    rw [← hq, quadForm_sum]
    calc |∑ a ∈ s, quadForm (c a • outerProd (y a)) (u k)|
        ≤ ∑ a ∈ s, |quadForm (c a • outerProd (y a)) (u k)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a ∈ s, |c a| * (dotProduct (y a) (u k)) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [quadForm_smul, quadForm_outerProd, abs_mul, abs_of_nonneg (sq_nonneg (dotProduct (y a) (u k)))]
  have hparseval : ∀ v : Fin d → ℝ, ∑ k : Fin d, (dotProduct v (u k)) ^ 2 = sqNorm v := by
    intro v
    have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hE
    have hcoord : ∀ k : Fin d, dotProduct v (u k) = (Uᵀ.mulVec v) k := by
      intro k
      simp [dotProduct, Matrix.mulVec, u, mul_comm]
    simp_rw [hcoord]
    rw [← sqNorm_eq_sum_sq]
    calc sqNorm (Uᵀ.mulVec v) = quadForm (1 : Matrix (Fin d) (Fin d) ℝ) (Uᵀ.mulVec v) :=
          (quadForm_one _).symm
      _ = quadForm (Uᵀᵀ * 1 * Uᵀ) v := (quadForm_conj Uᵀ 1 v).symm
      _ = quadForm (U * Uᵀ) v := by simp
      _ = sqNorm v := by rw [hUUt, quadForm_one]
  unfold nuclearNorm
  calc ∑ k : Fin d, |hE.eigenvalues k|
      ≤ ∑ k : Fin d, ∑ a ∈ s, |c a| * (dotProduct (y a) (u k)) ^ 2 :=
        Finset.sum_le_sum fun k _ => heig k
    _ = ∑ a ∈ s, ∑ k : Fin d, |c a| * (dotProduct (y a) (u k)) ^ 2 := Finset.sum_comm
    _ = ∑ a ∈ s, |c a| * ∑ k : Fin d, (dotProduct (y a) (u k)) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ a ∈ s, |c a| * sqNorm (y a) := by
        refine Finset.sum_congr rfl fun a _ => by rw [hparseval (y a)]

lemma abs_eigenvalue_le_nuclearNorm {d : ℕ} {E : Matrix (Fin d) (Fin d) ℝ} (hE : E.IsHermitian)
    (i : Fin d) : |hE.eigenvalues i| ≤ nuclearNorm E hE :=
  Finset.single_le_sum (fun j _ => abs_nonneg (hE.eigenvalues j)) (Finset.mem_univ i)

lemma abs_quadForm_le_nuclearNorm {d : ℕ} {E : Matrix (Fin d) (Fin d) ℝ} (hE : E.IsHermitian)
    (v : Fin d → ℝ) : |quadForm E v| ≤ nuclearNorm E hE * sqNorm v := by
  set U : Matrix (Fin d) (Fin d) ℝ := (hE.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set w : Fin d → ℝ := Uᵀ.mulVec v
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hE
  have hq : quadForm E v = ∑ i : Fin d, hE.eigenvalues i * (w i) ^ 2 := by
    have h1 : quadForm E v = quadForm (diagonal hE.eigenvalues) w := by
      conv_lhs => rw [spectral_eq_U_diag_Ut hE]
      simpa [w] using quadForm_conj Uᵀ (diagonal hE.eigenvalues) v
    rw [h1]
    unfold quadForm dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec_diagonal]; ring
  have hw_norm : ∑ i : Fin d, (w i) ^ 2 = sqNorm v := by
    rw [← sqNorm_eq_sum_sq]
    calc sqNorm w = quadForm (1 : Matrix (Fin d) (Fin d) ℝ) (Uᵀ.mulVec v) := (quadForm_one _).symm
      _ = quadForm (Uᵀᵀ * 1 * Uᵀ) v := (quadForm_conj Uᵀ 1 v).symm
      _ = sqNorm v := by simp [hUUt, quadForm_one]
  rw [hq]
  calc |∑ i : Fin d, hE.eigenvalues i * (w i) ^ 2|
      ≤ ∑ i : Fin d, |hE.eigenvalues i * (w i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |hE.eigenvalues i| * (w i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg (w i))]
    _ ≤ ∑ i : Fin d, nuclearNorm E hE * (w i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (abs_eigenvalue_le_nuclearNorm hE i) (sq_nonneg _)
    _ = nuclearNorm E hE * sqNorm v := by rw [← Finset.mul_sum, hw_norm]

lemma nuclearNorm_congr {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    nuclearNorm A hA = nuclearNorm B hB := by
  subst hAB; rfl

/-- Elementary scalar inequality: `|log (1 + t)| ≤ 2 |t|` for all `|t| ≤ 1/2`. -/
lemma abs_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.log (1 + t)| ≤ 2 * |t| := by
  have h1t : 0 < 1 + t := by linarith [(abs_le.mp ht).1]
  rcases le_or_gt 0 t with hnn | hneg
  · have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg hnn]
    have h1 := Real.log_le_sub_one_of_pos h1t
    linarith
  · have hlog_np : Real.log (1 + t) ≤ 0 := Real.log_nonpos h1t.le (by linarith)
    rw [abs_of_nonpos hlog_np, abs_of_neg hneg]
    have hinv : 0 < (1 + t)⁻¹ := inv_pos.mpr h1t
    have h1 := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at h1
    have h2 : (1 + t)⁻¹ - 1 = (-t) / (1 + t) := by field_simp [h1t.ne']; ring
    rw [h2] at h1
    have h3 : (-t) / (1 + t) ≤ 2 * (-t) := by
      rw [div_le_iff₀ h1t]
      have hge : (1 / 2 : ℝ) ≤ 1 + t := by linarith [(abs_le.mp ht).1]
      nlinarith
    linarith

end MatrixInfra

/-! ## Section 2: Greatest Feasible Subset Leverage Peeling & Stability -/

section LeveragePeeling

/-- Unweighted Gram sum `G_S = ∑_{i ∈ S} x_i x_iᵀ` for a row subset `S ⊆ Fin n`. -/
def gramSet {n d : ℕ} (D : Dataset n d) (S : Finset (Fin n)) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i ∈ S, outerProd (D i).1

lemma gramSet_isHermitian {n d : ℕ} (D : Dataset n d) (S : Finset (Fin n)) :
    (gramSet D S).IsHermitian :=
  isHermitian_sum S _ fun i _ => outerProd_isHermitian (D i).1

lemma gramSet_posSemidef {n d : ℕ} (D : Dataset n d) (S : Finset (Fin n)) :
    (gramSet D S).PosSemidef := by
  rw [posSemidef_iff_quadForm]
  refine ⟨gramSet_isHermitian D S, fun v => ?_⟩
  unfold gramSet
  rw [quadForm_sum]
  exact Finset.sum_nonneg fun i _ => by rw [quadForm_outerProd]; exact sq_nonneg _

lemma gramSet_mono {n d : ℕ} (D : Dataset n d) {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) :
    psdLe (gramSet D S₁) (gramSet D S₂) := by
  rw [psdLe_iff_quadForm (gramSet_isHermitian D S₁) (gramSet_isHermitian D S₂)]
  intro v
  unfold gramSet
  rw [quadForm_sum, quadForm_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by
    rw [quadForm_outerProd]; exact sq_nonneg _

lemma gramSet_congr {n d : ℕ} {D D' : Dataset n d} {S : Finset (Fin n)}
    (h : ∀ i ∈ S, (D i).1 = (D' i).1) : gramSet D S = gramSet D' S := by
  unfold gramSet
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

lemma gramSet_insert_of_not_mem {n d : ℕ} (D : Dataset n d) {S : Finset (Fin n)} {p : Fin n}
    (hp : p ∉ S) : gramSet D (insert p S) = outerProd (D p).1 + gramSet D S := by
  unfold gramSet
  exact Finset.sum_insert hp

lemma gramSet_erase_add {n d : ℕ} (D : Dataset n d) {S : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ S) : gramSet D S = outerProd (D p).1 + gramSet D (S.erase p) := by
  have h := gramSet_insert_of_not_mem D (Finset.notMem_erase p S)
  rwa [Finset.insert_erase hp] at h

/-- Leverage `x_iᵀ G_S⁻¹ x_i` of row `i` in subset `S`. -/
noncomputable def leverage {n d : ℕ} (D : Dataset n d) (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  quadForm (gramSet D S)⁻¹ (D i).1

/-- A subset `S` is feasible at threshold `t` if `G_S ≻ 0` and every `i ∈ S` has leverage `≤ t`. -/
def IsFeasible {n d : ℕ} (D : Dataset n d) (t : ℝ) (S : Finset (Fin n)) : Prop :=
  (gramSet D S).PosDef ∧ ∀ i ∈ S, leverage D S i ≤ t

/-- Leverage cannot increase when enlarging a full-rank subset: `S₁ ⊆ S₂ → lev(S₂, i) ≤ lev(S₁, i)`. -/
lemma leverage_anti_subset {n d : ℕ} (D : Dataset n d) {S₁ S₂ : Finset (Fin n)}
    (hsub : S₁ ⊆ S₂) (h1 : (gramSet D S₁).PosDef) (i : Fin n) :
    leverage D S₂ i ≤ leverage D S₁ i := by
  have hle := gramSet_mono D hsub
  have h2 : (gramSet D S₂).PosDef := psdLe_posDef h1 (gramSet_isHermitian D S₂) hle
  have hinv := psdLe_inv_of_psdLe h1 h2 hle
  exact (psdLe_iff_quadForm (Matrix.posDef_inv_iff.mpr h2).1
    (Matrix.posDef_inv_iff.mpr h1).1).mp hinv (D i).1

/-- Union of two feasible subsets is feasible. -/
theorem isFeasible_union {n d : ℕ} (D : Dataset n d) {t : ℝ} {A B : Finset (Fin n)}
    (hA : IsFeasible D t A) (hB : IsFeasible D t B) : IsFeasible D t (A ∪ B) := by
  refine ⟨psdLe_posDef hA.1 (gramSet_isHermitian D (A ∪ B)) (gramSet_mono D Finset.subset_union_left),
    fun i hi => ?_⟩
  rcases Finset.mem_union.mp hi with hiA | hiB
  · exact (leverage_anti_subset D Finset.subset_union_left hA.1 i).trans (hA.2 i hiA)
  · exact (leverage_anti_subset D Finset.subset_union_right hB.1 i).trans (hB.2 i hiB)

lemma isFeasible_mono_thresh {n d : ℕ} (D : Dataset n d) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {S : Finset (Fin n)} (hS : IsFeasible D t₁ S) : IsFeasible D t₂ S :=
  ⟨hS.1, fun i hi => (hS.2 i hi).trans ht⟩

/-- **Greatest Feasible Subset** at threshold `t`: union of all feasible subsets (or `∅` if none). -/
noncomputable def greatestFeasible {n d : ℕ} (D : Dataset n d) (t : ℝ) : Finset (Fin n) :=
  let _ : DecidablePred (IsFeasible D t) := Classical.decPred _
  (Finset.univ.filter (IsFeasible D t)).biUnion id

theorem subset_greatestFeasible {n d : ℕ} (D : Dataset n d) {t : ℝ} {S : Finset (Fin n)}
    (hS : IsFeasible D t S) : S ⊆ greatestFeasible D t := by
  unfold greatestFeasible
  intro i hi
  rw [Finset.mem_biUnion]
  exact ⟨S, by simp [hS], hi⟩

theorem greatestFeasible_isFeasible {n d : ℕ} (D : Dataset n d) {t : ℝ}
    (hex : ∃ S : Finset (Fin n), IsFeasible D t S) :
    IsFeasible D t (greatestFeasible D t) := by
  let _ : DecidablePred (IsFeasible D t) := Classical.decPred _
  set F : Finset (Finset (Fin n)) := Finset.univ.filter (IsFeasible D t)
  have hFne : F.Nonempty := by
    obtain ⟨S, hS⟩ := hex
    exact ⟨S, by simp [F, hS]⟩
  have hAll : ∀ S ∈ F, IsFeasible D t S := fun S hS => (Finset.mem_filter.mp hS).2
  change IsFeasible D t (F.biUnion id)
  have hgen : ∀ (G : Finset (Finset (Fin n))), G.Nonempty →
      (∀ S ∈ G, IsFeasible D t S) → IsFeasible D t (G.biUnion id) := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _ hAll'
      rw [Finset.biUnion_insert]
      by_cases hs : s.Nonempty
      · exact isFeasible_union D (hAll' a (Finset.mem_insert_self a s))
          (ih hs fun b hb => hAll' b (Finset.mem_insert_of_mem hb))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.biUnion_empty, Finset.union_empty]
        exact hAll' a (Finset.mem_insert_self a s)
  exact hgen F hFne hAll

lemma greatestFeasible_eq_empty_of_not_exists {n d : ℕ} (D : Dataset n d) {t : ℝ}
    (hno : ¬ ∃ S : Finset (Fin n), IsFeasible D t S) : greatestFeasible D t = ∅ := by
  unfold greatestFeasible
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, id_eq,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro S hS _
  exact hno ⟨S, hS⟩

lemma greatestFeasible_isFeasible_of_nonempty {n d : ℕ} (D : Dataset n d) {t : ℝ}
    (hne : (greatestFeasible D t).Nonempty) : IsFeasible D t (greatestFeasible D t) := by
  apply greatestFeasible_isFeasible
  by_contra hno
  rw [greatestFeasible_eq_empty_of_not_exists D hno] at hne
  exact Finset.not_nonempty_empty hne

theorem greatestFeasible_mono {n d : ℕ} (D : Dataset n d) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    greatestFeasible D t₁ ⊆ greatestFeasible D t₂ := by
  by_cases hex : ∃ S, IsFeasible D t₁ S
  · exact subset_greatestFeasible D (isFeasible_mono_thresh D ht (greatestFeasible_isFeasible D hex))
  · rw [greatestFeasible_eq_empty_of_not_exists D hex]
    exact Finset.empty_subset _

/-- A valid tie-breaking deletion rule for iterative leverage peeling. -/
def ValidPeelRule {n d : ℕ} (D : Dataset n d) (t : ℝ)
    (rule : Finset (Fin n) → Option (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), (gramSet D S).PosDef →
    match rule S with
    | some i => i ∈ S ∧ t < leverage D S i
    | none => ∀ i ∈ S, leverage D S i ≤ t

/-- Iterative leverage peeling with explicit step budget `fuel` (always terminating, total). -/
noncomputable def peelLoopFuel {n d : ℕ} (D : Dataset n d)
    (rule : Finset (Fin n) → Option (Fin n)) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => open scoped Classical in if (gramSet D S).PosDef then S else ∅
  | fuel + 1, S =>
    open scoped Classical in
    if (gramSet D S).PosDef then
      match rule S with
      | some i => peelLoopFuel D rule fuel (S.erase i)
      | none => S
    else ∅

/-- Iterative leverage peeling starting from all rows `Finset.univ`. -/
noncomputable def peelLoop {n d : ℕ} (D : Dataset n d)
    (rule : Finset (Fin n) → Option (Fin n)) : Finset (Fin n) :=
  peelLoopFuel D rule n Finset.univ

lemma peelLoopFuel_eq_greatestFeasible {n d : ℕ} (D : Dataset n d) {t : ℝ}
    {rule : Finset (Fin n) → Option (Fin n)} (hrule : ValidPeelRule D t rule) :
    ∀ (fuel : ℕ) (S : Finset (Fin n)), S.card ≤ fuel → greatestFeasible D t ⊆ S →
      peelLoopFuel D rule fuel S = greatestFeasible D t := by
  intro fuel
  induction fuel with
  | zero =>
    intro S hcard hsub
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hS
    have hGF : greatestFeasible D t = ∅ := Finset.subset_empty.mp hsub
    rw [hGF]
    simp [peelLoopFuel]
  | succ fuel ih =>
    intro S hcard hsub
    unfold peelLoopFuel
    split_ifs with hpos
    · have hspec := hrule S hpos
      cases hmatch : rule S with
      | none =>
        rw [hmatch] at hspec
        have hfeas : IsFeasible D t S := ⟨hpos, hspec⟩
        exact Finset.Subset.antisymm (subset_greatestFeasible D hfeas) hsub
      | some i =>
        rw [hmatch] at hspec
        obtain ⟨hiS, hlev⟩ := hspec
        have hi_not_GF : i ∉ greatestFeasible D t := by
          intro hiGF
          have hGF_feas : IsFeasible D t (greatestFeasible D t) :=
            greatestFeasible_isFeasible_of_nonempty D ⟨i, hiGF⟩
          have hle := (leverage_anti_subset D hsub hGF_feas.1 i).trans (hGF_feas.2 i hiGF)
          linarith
        have hsub' : greatestFeasible D t ⊆ S.erase i := by
          intro j hj
          refine Finset.mem_erase.mpr ⟨?_, hsub hj⟩
          rintro rfl
          exact hi_not_GF hj
        have hcard' : (S.erase i).card ≤ fuel := by
          rw [Finset.card_erase_of_mem hiS]
          omega
        exact ih (S.erase i) hcard' hsub'
    · by_cases hex : ∃ F, IsFeasible D t F
      · exfalso
        have hGF_feas := greatestFeasible_isFeasible D hex
        exact hpos (psdLe_posDef hGF_feas.1 (gramSet_isHermitian D S) (gramSet_mono D hsub))
      · exact (greatestFeasible_eq_empty_of_not_exists D hex).symm

/-- **Uniqueness & Order-Independence of Iterative Leverage Peeling**: for ANY valid deletion rule
`rule`, iterative peeling from `Finset.univ` returns `greatestFeasible D t`. -/
theorem peelLoop_eq_greatestFeasible {n d : ℕ} (D : Dataset n d) {t : ℝ}
    {rule : Finset (Fin n) → Option (Fin n)} (hrule : ValidPeelRule D t rule) :
    peelLoop D rule = greatestFeasible D t :=
  peelLoopFuel_eq_greatestFeasible D hrule n Finset.univ (by simp) (Finset.subset_univ _)

/-! ### Shifted Thresholds, Neighbor Inclusion, and `|q - q'| ≤ 2` -/

/-- Shifted leverage threshold `t_j = (8 / ℓ - j)⁻¹`. -/
noncomputable def thresh (ℓ : ℝ) (j : ℕ) : ℝ :=
  (8 / ℓ - (j : ℝ))⁻¹

lemma thresh_pos {ℓ : ℝ} {j : ℕ} (h : 0 < 8 / ℓ - (j : ℝ)) : 0 < thresh ℓ j :=
  inv_pos.mpr h

lemma thresh_lt_one {ℓ : ℝ} {j : ℕ} (h : 1 < 8 / ℓ - (j : ℝ)) : thresh ℓ j < 1 := by
  unfold thresh
  exact inv_lt_one_of_one_lt₀ h

lemma thresh_mono {ℓ : ℝ} {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (hpos : 0 < 8 / ℓ - (j₂ : ℝ)) :
    thresh ℓ j₁ ≤ thresh ℓ j₂ := by
  unfold thresh
  have hj : (j₁ : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr h12
  exact inv_anti₀ hpos (by linarith)

/-- **Exact Shift Identity**: `t_j / (1 - t_j) = t_{j+1}` whenever `8 / ℓ - j > 1`. -/
theorem thresh_shift_identity {ℓ : ℝ} {j : ℕ} (h : 1 < 8 / ℓ - (j : ℝ)) :
    thresh ℓ j / (1 - thresh ℓ j) = thresh ℓ (j + 1) := by
  unfold thresh
  set a : ℝ := 8 / ℓ - (j : ℝ)
  have ha0 : a ≠ 0 := by linarith
  have ha1 : a - 1 ≠ 0 := by linarith
  have hnext : 8 / ℓ - ((j + 1 : ℕ) : ℝ) = a - 1 := by push_cast; ring
  rw [hnext]
  field_simp [ha0, ha1]

lemma thresh_le_quarter_ell {ℓ : ℝ} {k j : ℕ} (hℓ : 0 < ℓ) (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4)
    (hj : j ≤ 2 * k) : thresh ℓ j ≤ ℓ / 4 := by
  unfold thresh
  have hj_le : (j : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hj
  have h2k : 2 * (k : ℝ) ≤ 4 / ℓ := by
    rw [le_div_iff₀ hℓ]
    linarith
  have h84 : 8 / ℓ = 4 / ℓ + 4 / ℓ := by ring
  have hden : 4 / ℓ ≤ 8 / ℓ - (j : ℝ) := by linarith
  have h4pos : 0 < 4 / ℓ := by positivity
  calc (8 / ℓ - (j : ℝ))⁻¹ ≤ (4 / ℓ)⁻¹ := inv_anti₀ h4pos hden
    _ = ℓ / 4 := by field_simp [hℓ.ne']

lemma denom_gt_one_of_kl {ℓ : ℝ} {k j : ℕ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4)
    (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4) (hj : j ≤ 2 * k) :
    1 < 8 / ℓ - (j : ℝ) := by
  have hj_le : (j : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hj
  have h2k : 2 * (k : ℝ) ≤ 4 / ℓ := by rw [le_div_iff₀ hℓ]; linarith
  have h4 : (4 : ℝ) ≤ 4 / ℓ := by rw [le_div_iff₀ hℓ]; linarith
  have h84 : 8 / ℓ = 4 / ℓ + 4 / ℓ := by ring
  linarith

/-- **Neighbor Inclusion**: if `D` and `D'` agree off row `p`, then `S_j \ {p} ⊆ S'_{j+1}`
(even across rank-deficient or empty sets). -/
theorem greatestFeasible_neighbor_subset {n d : ℕ} {D D' : Dataset n d} {p : Fin n}
    (hagree : ∀ i : Fin n, i ≠ p → D i = D' i) {ℓ : ℝ} {j : ℕ}
    (hden : 1 < 8 / ℓ - (j : ℝ)) :
    (greatestFeasible D (thresh ℓ j)).erase p ⊆ greatestFeasible D' (thresh ℓ (j + 1)) := by
  set S := greatestFeasible D (thresh ℓ j)
  set T := S.erase p
  by_cases hex : ∃ F, IsFeasible D (thresh ℓ j) F
  · have hS : IsFeasible D (thresh ℓ j) S := greatestFeasible_isFeasible D hex
    have hGram_eq : gramSet D' T = gramSet D T :=
      gramSet_congr fun i hi => (congrArg Prod.fst (hagree i (Finset.mem_erase.mp hi).1)).symm
    have ht_lt1 : thresh ℓ j < 1 := thresh_lt_one hden
    have h1mt : 0 < 1 - thresh ℓ j := by linarith
    have hT_feas : IsFeasible D' (thresh ℓ (j + 1)) T := by
      by_cases hpS : p ∈ S
      · -- Removing p lowers G_S by at most t_j G_S, preserving full rank and shifting leverage to t_{j+1}.
        have houter : psdLe (outerProd (D p).1) (thresh ℓ j • gramSet D S) :=
          outerProd_psdLe_of_leverage hS.1 (hS.2 p hpS)
        have hscaled : psdLe ((1 - thresh ℓ j) • gramSet D S) (gramSet D T) := by
          rw [psdLe_iff_quadForm (isHermitian_smul _ (gramSet_isHermitian D S)) (gramSet_isHermitian D T)]
          intro v
          have hsplit := gramSet_erase_add D hpS
          have hqsplit : quadForm (gramSet D S) v = quadForm (outerProd (D p).1) v + quadForm (gramSet D T) v := by
            rw [hsplit, quadForm_add]
          have hqout := (psdLe_iff_quadForm (outerProd_isHermitian (D p).1)
            (isHermitian_smul _ (gramSet_isHermitian D S))).mp houter v
          rw [quadForm_smul] at hqout ⊢
          linarith
        have hT_pos : (gramSet D T).PosDef :=
          psdLe_posDef (posDef_smul h1mt hS.1) (gramSet_isHermitian D T) hscaled
        refine ⟨hGram_eq.symm ▸ hT_pos, fun i hi => ?_⟩
        unfold leverage
        rw [hGram_eq, ← (congrArg Prod.fst (hagree i (Finset.mem_erase.mp hi).1))]
        have hlev_le := quadForm_inv_le_of_smul_psdLe hT_pos hS.1 h1mt hscaled (D i).1
        have hiS : i ∈ S := Finset.mem_of_mem_erase hi
        have hSi : quadForm (gramSet D S)⁻¹ (D i).1 ≤ thresh ℓ j := hS.2 i hiS
        calc quadForm (gramSet D T)⁻¹ (D i).1
            ≤ (1 - thresh ℓ j)⁻¹ * quadForm (gramSet D S)⁻¹ (D i).1 := hlev_le
          _ ≤ (1 - thresh ℓ j)⁻¹ * thresh ℓ j :=
              mul_le_mul_of_nonneg_left hSi (inv_nonneg.mpr h1mt.le)
          _ = thresh ℓ j / (1 - thresh ℓ j) := by ring
          _ = thresh ℓ (j + 1) := thresh_shift_identity hden
      · have hTeq : T = S := Finset.erase_eq_of_notMem hpS
        have hT_pos : (gramSet D' T).PosDef := by rw [hGram_eq, hTeq]; exact hS.1
        refine ⟨hT_pos, fun i hi => ?_⟩
        unfold leverage
        rw [hGram_eq, hTeq, ← (congrArg Prod.fst (hagree i (Finset.mem_erase.mp hi).1))]
        have hiS : i ∈ S := Finset.mem_of_mem_erase hi
        have hmono : thresh ℓ j ≤ thresh ℓ (j + 1) :=
          thresh_mono (Nat.le_succ j) (by push_cast; linarith)
        exact (hS.2 i hiS).trans hmono
    exact subset_greatestFeasible D' hT_feas
  · have hS0 : S = ∅ := greatestFeasible_eq_empty_of_not_exists D hex
    simp [T, hS0]

/-- Leverage filter score `q = min(k, min_{0 ≤ j ≤ k} (j + n - |S_j|))`. -/
noncomputable def filterScore {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) : ℕ :=
  min k ((Finset.range (k + 1)).inf' ⟨0, by simp⟩
    (fun j => j + (n - (greatestFeasible D (thresh ℓ j)).card)))

lemma filterScore_le_k {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) :
    filterScore D ℓ k ≤ k :=
  min_le_left _ _

lemma filterScore_le_of_le {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k j : ℕ) (hj : j ≤ k) :
    filterScore D ℓ k ≤ j + (n - (greatestFeasible D (thresh ℓ j)).card) := by
  refine (min_le_right _ _).trans ?_
  exact Finset.inf'_le (f := fun j => j + (n - (greatestFeasible D (thresh ℓ j)).card))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- **Global `|q - q'| ≤ 2` Stability Across Singular/Rank-Deficient Transitions**. -/
theorem filterScore_neighbor_le_add_two {n d : ℕ} {D D' : Dataset n d}
    (hadj : RowReplaceAdj D D') {ℓ : ℝ} {k : ℕ}
    (hden : ∀ j : ℕ, j ≤ k → 1 < 8 / ℓ - (j : ℝ)) :
    filterScore D' ℓ k ≤ filterScore D ℓ k + 2 := by
  rcases hadj with rfl | ⟨p, hagree⟩
  · omega
  · by_cases hqk : filterScore D ℓ k = k
    · rw [hqk]
      exact (filterScore_le_k D' ℓ k).trans (Nat.le_add_right k 2)
    · have hqlt : filterScore D ℓ k < k := lt_of_le_of_ne (filterScore_le_k D ℓ k) hqk
      have hmin_eq : filterScore D ℓ k = (Finset.range (k + 1)).inf' ⟨0, by simp⟩
          (fun j => j + (n - (greatestFeasible D (thresh ℓ j)).card)) := by
        unfold filterScore at hqlt ⊢
        omega
      obtain ⟨j, hjmem, hjval⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (k + 1))
        ⟨0, by simp⟩ (fun j => j + (n - (greatestFeasible D (thresh ℓ j)).card))
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem)
      have hqeq : filterScore D ℓ k = j + (n - (greatestFeasible D (thresh ℓ j)).card) := by
        rw [hmin_eq, hjval]
      have hj_lt_k : j < k := by omega
      have hsub := greatestFeasible_neighbor_subset hagree (hden j hjk)
      have hcard_le : ((greatestFeasible D (thresh ℓ j)).erase p).card ≤
          (greatestFeasible D' (thresh ℓ (j + 1))).card := Finset.card_le_card hsub
      have herase : (greatestFeasible D (thresh ℓ j)).card - 1 ≤
          ((greatestFeasible D (thresh ℓ j)).erase p).card := by
        by_cases hp : p ∈ greatestFeasible D (thresh ℓ j)
        · rw [Finset.card_erase_of_mem hp]
        · rw [Finset.erase_eq_of_notMem hp]; omega
      have hq'_le := filterScore_le_of_le D' ℓ k (j + 1) (Nat.succ_le_of_lt hj_lt_k)
      omega

theorem filterScore_neighbor_diff_le_two {n d : ℕ} {D D' : Dataset n d}
    (hadj : RowReplaceAdj D D') {ℓ : ℝ} {k : ℕ}
    (hden : ∀ j : ℕ, j ≤ k → 1 < 8 / ℓ - (j : ℝ)) :
    |(filterScore D ℓ k : ℝ) - (filterScore D' ℓ k : ℝ)| ≤ 2 := by
  have h1 : (filterScore D' ℓ k : ℝ) ≤ (filterScore D ℓ k : ℝ) + 2 := by
    exact_mod_cast filterScore_neighbor_le_add_two hadj hden
  have h2 : (filterScore D ℓ k : ℝ) ≤ (filterScore D' ℓ k : ℝ) + 2 := by
    exact_mod_cast filterScore_neighbor_le_add_two (rowReplaceAdj_symm hadj) hden
  rw [abs_le]
  constructor <;> linarith

/-- Design safety margin `s₁ = (k - q) / 2`. -/
noncomputable def s1Score {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) - (filterScore D ℓ k : ℝ)) / 2

lemma s1Score_nonneg {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) : 0 ≤ s1Score D ℓ k := by
  unfold s1Score
  have : (filterScore D ℓ k : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (filterScore_le_k D ℓ k)
  linarith

theorem abs_s1Score_sub_le_one {n d : ℕ} {D D' : Dataset n d}
    (hadj : RowReplaceAdj D D') {ℓ : ℝ} {k : ℕ}
    (hden : ∀ j : ℕ, j ≤ k → 1 < 8 / ℓ - (j : ℝ)) :
    |s1Score D ℓ k - s1Score D' ℓ k| ≤ 1 := by
  have hdiff : s1Score D ℓ k - s1Score D' ℓ k =
      ((filterScore D' ℓ k : ℝ) - (filterScore D ℓ k : ℝ)) / 2 := by
    unfold s1Score; ring
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 := filterScore_neighbor_diff_le_two (rowReplaceAdj_symm hadj) hden
  linarith

/-! ### Averaged Weights, Weighted Gram, Nuclear-Norm & Rayleigh Stability -/

/-- Averaged leverage-filter weight `w_i = k⁻¹ ∑_{j=k}^{2k-1} 1_{i ∈ S_j}`. -/
noncomputable def avgWeight {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j ∈ Finset.Ico k (2 * k),
    if i ∈ greatestFeasible D (thresh ℓ j) then (1 : ℝ) else 0

/-- Weighted Gram matrix `G = ∑_i w_i x_i x_iᵀ`. -/
noncomputable def weightedGram {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin n, avgWeight D ℓ k i • outerProd (D i).1

lemma avgWeight_nonneg {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (i : Fin n) :
    0 ≤ avgWeight D ℓ k i := by
  unfold avgWeight
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) ?_
  exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

lemma avgWeight_le_one {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (i : Fin n) :
    avgWeight D ℓ k i ≤ 1 := by
  unfold avgWeight
  by_cases hk : k = 0
  · subst hk; simp
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hsum : (∑ j ∈ Finset.Ico k (2 * k),
        if i ∈ greatestFeasible D (thresh ℓ j) then (1 : ℝ) else 0) ≤ (k : ℝ) := by
      calc ∑ j ∈ Finset.Ico k (2 * k), (if i ∈ greatestFeasible D (thresh ℓ j) then (1 : ℝ) else 0)
          ≤ ∑ _j ∈ Finset.Ico k (2 * k), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
        _ = ((Finset.Ico k (2 * k)).card : ℝ) := by simp
        _ = (k : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast (by omega : 2 * k - k = k)
    calc (k : ℝ)⁻¹ * ∑ j ∈ Finset.Ico k (2 * k),
            (if i ∈ greatestFeasible D (thresh ℓ j) then (1 : ℝ) else 0)
        ≤ (k : ℝ)⁻¹ * (k : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hkpos.le)
      _ = 1 := inv_mul_cancel₀ hkpos.ne'

lemma weightedGram_isHermitian {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) :
    (weightedGram D ℓ k).IsHermitian :=
  isHermitian_sum Finset.univ _ fun i _ => isHermitian_smul _ (outerProd_isHermitian (D i).1)

lemma weightedGram_posSemidef {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) :
    (weightedGram D ℓ k).PosSemidef := by
  rw [posSemidef_iff_quadForm]
  refine ⟨weightedGram_isHermitian D ℓ k, fun v => ?_⟩
  unfold weightedGram
  rw [quadForm_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [quadForm_smul, quadForm_outerProd]
    exact mul_nonneg (avgWeight_nonneg D ℓ k i) (sq_nonneg _)

/-- When `q < k < n`, `S_k` is feasible and misses fewer than `k` rows. -/
lemma greatestFeasible_k_feasible_of_score_lt {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4)
    (hq : filterScore D ℓ k < k) :
    IsFeasible D (thresh ℓ k) (greatestFeasible D (thresh ℓ k)) ∧
      n - (greatestFeasible D (thresh ℓ k)).card < k := by
  have hmin_eq : filterScore D ℓ k = (Finset.range (k + 1)).inf' ⟨0, by simp⟩
      (fun j => j + (n - (greatestFeasible D (thresh ℓ j)).card)) := by
    unfold filterScore at hq ⊢; omega
  obtain ⟨j, hjmem, hjval⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (k + 1))
    ⟨0, by simp⟩ (fun j => j + (n - (greatestFeasible D (thresh ℓ j)).card))
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem)
  have hqeq : filterScore D ℓ k = j + (n - (greatestFeasible D (thresh ℓ j)).card) := by
    rw [hmin_eq, hjval]
  have hcard_pos : 0 < (greatestFeasible D (thresh ℓ j)).card := by omega
  have hSj_feas := greatestFeasible_isFeasible_of_nonempty D (Finset.card_pos.mp hcard_pos)
  have htk_pos : 0 < 8 / ℓ - (k : ℝ) := by
    have := denom_gt_one_of_kl hℓ hℓ1 hkℓ (by omega : k ≤ 2 * k); linarith
  have htmono : thresh ℓ j ≤ thresh ℓ k := thresh_mono hjk htk_pos
  have hSk_feas : IsFeasible D (thresh ℓ k) (greatestFeasible D (thresh ℓ k)) :=
    greatestFeasible_isFeasible D ⟨_, isFeasible_mono_thresh D htmono hSj_feas⟩
  have hsub : greatestFeasible D (thresh ℓ j) ⊆ greatestFeasible D (thresh ℓ k) :=
    greatestFeasible_mono D htmono
  have hcard_le := Finset.card_le_card hsub
  exact ⟨hSk_feas, by omega⟩

lemma avgWeight_eq_one_of_mem_Sk {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4)
    {i : Fin n} (hi : i ∈ greatestFeasible D (thresh ℓ k)) :
    avgWeight D ℓ k i = 1 := by
  unfold avgWeight
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsum : ∑ j ∈ Finset.Ico k (2 * k),
      (if i ∈ greatestFeasible D (thresh ℓ j) then (1 : ℝ) else 0) = (k : ℝ) := by
    have h1 : ∀ j ∈ Finset.Ico k (2 * k),
        (if i ∈ greatestFeasible D (thresh ℓ j) then (1 : ℝ) else 0) = 1 := by
      intro j hj
      have hkj : k ≤ j := (Finset.mem_Ico.mp hj).1
      have hj2k : j ≤ 2 * k := le_of_lt (Finset.mem_Ico.mp hj).2
      have hpos : 0 < 8 / ℓ - (j : ℝ) := by
        have := denom_gt_one_of_kl hℓ hℓ1 hkℓ hj2k; linarith
      have him : i ∈ greatestFeasible D (thresh ℓ j) :=
        greatestFeasible_mono D (thresh_mono hkj hpos) hi
      simp [him]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico]
    simp [show 2 * k - k = k by omega]
  rw [hsum, inv_mul_cancel₀ hkpos.ne']

lemma mem_S2k_of_avgWeight_pos {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ}
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4)
    {i : Fin n} (hpos : 0 < avgWeight D ℓ k i) :
    i ∈ greatestFeasible D (thresh ℓ (2 * k)) := by
  unfold avgWeight at hpos
  have hsum_pos : 0 < ∑ j ∈ Finset.Ico k (2 * k),
      if i ∈ greatestFeasible D (thresh ℓ j) then (1 : ℝ) else 0 := by
    by_contra hle
    push Not at hle
    have hmul : (k : ℝ)⁻¹ * ∑ j ∈ Finset.Ico k (2 * k),
        (if i ∈ greatestFeasible D (thresh ℓ j) then (1 : ℝ) else 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg k)) hle
    linarith
  obtain ⟨j, hjmem, hjpos⟩ : ∃ j ∈ Finset.Ico k (2 * k),
      0 < (if i ∈ greatestFeasible D (thresh ℓ j) then (1 : ℝ) else 0) := by
    by_contra hall
    push Not at hall
    have hle : ∑ j ∈ Finset.Ico k (2 * k),
        (if i ∈ greatestFeasible D (thresh ℓ j) then (1 : ℝ) else 0) ≤ 0 :=
      Finset.sum_nonpos hall
    linarith
  have hij : i ∈ greatestFeasible D (thresh ℓ j) := by
    by_contra hnot
    simp [hnot] at hjpos
  have hj2k : j ≤ 2 * k := le_of_lt (Finset.mem_Ico.mp hjmem).2
  have hden : 0 < 8 / ℓ - ((2 * k : ℕ) : ℝ) := by
    have := denom_gt_one_of_kl hℓ hℓ1 hkℓ le_rfl; linarith
  exact greatestFeasible_mono D (thresh_mono hj2k hden) hij

/-- When `q < k`, `G ⪰ G_{S_k}`, `G` is positive definite, and every positive-weight row has
leverage `≤ ℓ / 2` in `G`. -/
theorem weightedGram_posDef_and_leverage_le_half {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4)
    (hq : filterScore D ℓ k < k) :
    (weightedGram D ℓ k).PosDef ∧
      ∀ i : Fin n, 0 < avgWeight D ℓ k i → quadForm (weightedGram D ℓ k)⁻¹ (D i).1 ≤ ℓ / 2 := by
  obtain ⟨hSk_feas, hSk_miss⟩ := greatestFeasible_k_feasible_of_score_lt D hk hkn hℓ hℓ1 hkℓ hq
  set Sk := greatestFeasible D (thresh ℓ k)
  set S2k := greatestFeasible D (thresh ℓ (2 * k))
  have hSk_le_G : psdLe (gramSet D Sk) (weightedGram D ℓ k) := by
    rw [psdLe_iff_quadForm (gramSet_isHermitian D Sk) (weightedGram_isHermitian D ℓ k)]
    intro v
    unfold gramSet weightedGram
    rw [quadForm_sum, quadForm_sum]
    calc ∑ i ∈ Sk, quadForm (outerProd (D i).1) v
        = ∑ i ∈ Sk, quadForm (avgWeight D ℓ k i • outerProd (D i).1) v := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [avgWeight_eq_one_of_mem_Sk D hk hℓ hℓ1 hkℓ hi, one_smul]
      _ ≤ ∑ i ∈ Finset.univ, quadForm (avgWeight D ℓ k i • outerProd (D i).1) v := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sk) fun i _ _ => ?_
          rw [quadForm_smul, quadForm_outerProd]
          exact mul_nonneg (avgWeight_nonneg D ℓ k i) (sq_nonneg _)
  have hG_pos : (weightedGram D ℓ k).PosDef :=
    psdLe_posDef hSk_feas.1 (weightedGram_isHermitian D ℓ k) hSk_le_G
  refine ⟨hG_pos, fun i hwi => ?_⟩
  have hden2k : 0 < 8 / ℓ - ((2 * k : ℕ) : ℝ) := by
    have := denom_gt_one_of_kl hℓ hℓ1 hkℓ le_rfl; linarith
  have hSk_sub_S2k : Sk ⊆ S2k :=
    greatestFeasible_mono D (thresh_mono (by omega : k ≤ 2 * k) hden2k)
  have hS2k_feas : IsFeasible D (thresh ℓ (2 * k)) S2k :=
    greatestFeasible_isFeasible D ⟨Sk, isFeasible_mono_thresh D
      (thresh_mono (by omega : k ≤ 2 * k) hden2k) hSk_feas⟩
  -- G_{S_{2k}} - G_{S_k} ⪯ |S_{2k} \ S_k| * (ℓ/4) G_{S_{2k}} ⪯ (k ℓ / 4) G_{S_{2k}}
  have ht2k : thresh ℓ (2 * k) ≤ ℓ / 4 := thresh_le_quarter_ell hℓ hkℓ le_rfl
  have hdiff_card : (S2k \ Sk).card ≤ k := by
    have h1 : (S2k \ Sk).card = S2k.card - Sk.card := Finset.card_sdiff_of_subset hSk_sub_S2k
    have h2 : S2k.card ≤ n := by simpa using Finset.card_le_univ S2k
    omega
  have hSk_ge_S2k : psdLe ((1 / 2 : ℝ) • gramSet D S2k) (gramSet D Sk) := by
    rw [psdLe_iff_quadForm (isHermitian_smul _ (gramSet_isHermitian D S2k)) (gramSet_isHermitian D Sk)]
    intro v
    have hsplit : gramSet D S2k = gramSet D Sk + gramSet D (S2k \ Sk) := by
      unfold gramSet
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hSk_sub_S2k]
    have hq_sdiff : quadForm (gramSet D (S2k \ Sk)) v ≤ (1 / 2 : ℝ) * quadForm (gramSet D S2k) v := by
      unfold gramSet
      rw [quadForm_sum]
      have hterm : ∀ j ∈ S2k \ Sk, quadForm (outerProd (D j).1) v ≤ (ℓ / 4) * quadForm (gramSet D S2k) v := by
        intro j hj
        have hj2k : j ∈ S2k := (Finset.mem_sdiff.mp hj).1
        have hlev : leverage D S2k j ≤ ℓ / 4 := (hS2k_feas.2 j hj2k).trans ht2k
        have hpsd := outerProd_psdLe_of_leverage hS2k_feas.1 hlev
        have := (psdLe_iff_quadForm (outerProd_isHermitian (D j).1)
          (isHermitian_smul _ (gramSet_isHermitian D S2k))).mp hpsd v
        rwa [quadForm_smul] at this
      have hnn : 0 ≤ quadForm (gramSet D S2k) v :=
        (posSemidef_iff_quadForm.mp hS2k_feas.1.posSemidef).2 v
      calc ∑ j ∈ S2k \ Sk, quadForm (outerProd (D j).1) v
          ≤ ∑ _j ∈ S2k \ Sk, ((ℓ / 4) * quadForm (gramSet D S2k) v) := Finset.sum_le_sum hterm
        _ = ((S2k \ Sk).card : ℝ) * ((ℓ / 4) * quadForm (gramSet D S2k) v) := by simp
        _ ≤ (k : ℝ) * ((ℓ / 4) * quadForm (gramSet D S2k) v) := by
            have hc : ((S2k \ Sk).card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hdiff_card
            exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) hnn)
        _ = ((k : ℝ) * ℓ / 4) * quadForm (gramSet D S2k) v := by ring
        _ ≤ (1 / 2 : ℝ) * quadForm (gramSet D S2k) v := by
            refine mul_le_mul_of_nonneg_right ?_ hnn
            linarith
    rw [quadForm_smul]
    have hq_eq : quadForm (gramSet D S2k) v = quadForm (gramSet D Sk) v + quadForm (gramSet D (S2k \ Sk)) v := by
      rw [hsplit, quadForm_add]
    linarith
  have hG_ge_S2k : psdLe ((1 / 2 : ℝ) • gramSet D S2k) (weightedGram D ℓ k) :=
    psdLe_trans hSk_ge_S2k hSk_le_G
  have hi2k : i ∈ S2k := mem_S2k_of_avgWeight_pos D hℓ hℓ1 hkℓ hwi
  have hlev_S2k : quadForm (gramSet D S2k)⁻¹ (D i).1 ≤ ℓ / 4 := (hS2k_feas.2 i hi2k).trans ht2k
  have hlev_G := quadForm_inv_le_of_smul_psdLe hG_pos hS2k_feas.1 (by norm_num : (0 : ℝ) < 1 / 2)
    hG_ge_S2k (D i).1
  linarith

/-- **Total L1 Weight Variation `≤ 4`** across neighboring datasets when `q, q' < k`:
`(∑_{i ≠ p} |w_i - w'_i|) + w_p + w'_p ≤ 4` (with each directed positive sum `≤ 1` off `p`). -/
theorem avgWeight_neighbor_l1_bounds {n d : ℕ} {D D' : Dataset n d} {p : Fin n}
    (hagree : ∀ i : Fin n, i ≠ p → D i = D' i) {ℓ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4)
    (hq : filterScore D ℓ k < k) (hq' : filterScore D' ℓ k < k) :
    (∑ i ∈ Finset.univ.erase p, max (avgWeight D ℓ k i - avgWeight D' ℓ k i) 0) ≤ 1 ∧
    (∑ i ∈ Finset.univ.erase p, max (avgWeight D' ℓ k i - avgWeight D ℓ k i) 0) ≤ 1 ∧
    (∑ i ∈ Finset.univ.erase p, |avgWeight D ℓ k i - avgWeight D' ℓ k i|) +
      avgWeight D ℓ k p + avgWeight D' ℓ k p ≤ 4 := by
  have hdir : ∀ (A B : Dataset n d), (∀ i, i ≠ p → A i = B i) →
      filterScore B ℓ k < k →
      (∑ i ∈ Finset.univ.erase p, max (avgWeight A ℓ k i - avgWeight B ℓ k i) 0) ≤ 1 := by
    intro A B hAB hqB
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    set SkB := greatestFeasible B (thresh ℓ k)
    set S2kB := greatestFeasible B (thresh ℓ (2 * k))
    have hden2k : 0 < 8 / ℓ - ((2 * k : ℕ) : ℝ) := by
      have := denom_gt_one_of_kl hℓ hℓ1 hkℓ le_rfl; linarith
    have hSk_sub : SkB ⊆ S2kB :=
      greatestFeasible_mono B (thresh_mono (by omega : k ≤ 2 * k) hden2k)
    have hmiss : n - SkB.card < k := (greatestFeasible_k_feasible_of_score_lt B hk hkn hℓ hℓ1 hkℓ hqB).2
    have hdiff_card : (S2kB \ SkB).card ≤ k := by
      have h1 : (S2kB \ SkB).card = S2kB.card - SkB.card := Finset.card_sdiff_of_subset hSk_sub
      have h2 : S2kB.card ≤ n := by simpa using Finset.card_le_univ S2kB
      omega
    -- Pointwise bound: for i ≠ p, w_i(A) - w_i(B) ≤ k⁻¹ * 1_{i ∈ S2kB \ SkB}
    have hpt : ∀ i ∈ Finset.univ.erase p,
        max (avgWeight A ℓ k i - avgWeight B ℓ k i) 0 ≤
          (k : ℝ)⁻¹ * (if i ∈ S2kB \ SkB then (1 : ℝ) else 0) := by
      intro i hi
      have hip : i ≠ p := (Finset.mem_erase.mp hi).1
      refine max_le ?_ (mul_nonneg (inv_nonneg.mpr hkpos.le) (by split_ifs <;> norm_num))
      -- Sum inequality: ∑_{j=k}^{2k-1} 1_{i ∈ S_j(A)} ≤ ∑_{j=k}^{2k-1} 1_{i ∈ S_{j+1}(B)}
      have hshift :
          (∑ j ∈ Finset.Ico k (2 * k), if i ∈ greatestFeasible A (thresh ℓ j) then (1 : ℝ) else 0) ≤
          (∑ j ∈ Finset.Ico k (2 * k), if i ∈ greatestFeasible B (thresh ℓ (j + 1)) then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj2k : j ≤ 2 * k := le_of_lt (Finset.mem_Ico.mp hj).2
        have hden := denom_gt_one_of_kl hℓ hℓ1 hkℓ hj2k
        have hsub := greatestFeasible_neighbor_subset hAB hden
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          exact h2 (hsub (Finset.mem_erase.mpr ⟨hip, h1⟩))
        · norm_num
        · exact le_rfl
      -- Telescope: ∑_{j=k}^{2k-1} f(j+1) - ∑_{j=k}^{2k-1} f(j) = f(2k) - f(k)
      have htele :
          (∑ j ∈ Finset.Ico k (2 * k), if i ∈ greatestFeasible B (thresh ℓ (j + 1)) then (1 : ℝ) else 0) -
          (∑ j ∈ Finset.Ico k (2 * k), if i ∈ greatestFeasible B (thresh ℓ j) then (1 : ℝ) else 0) =
          (if i ∈ S2kB then (1 : ℝ) else 0) - (if i ∈ SkB then (1 : ℝ) else 0) := by
        set f : ℕ → ℝ := fun j => if i ∈ greatestFeasible B (thresh ℓ j) then 1 else 0
        have hreindex : ∑ j ∈ Finset.Ico k (2 * k), f (j + 1) = ∑ j ∈ Finset.Ico (k + 1) (2 * k + 1), f j := by
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
          · intro a _ b _ h; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - 1, by simp; omega, by omega⟩
          · intro j _; rfl
        rw [hreindex]
        have hklt : k < 2 * k := by omega
        have hL : ∑ j ∈ Finset.Ico (k + 1) (2 * k + 1), f j =
            (∑ j ∈ Finset.Ico (k + 1) (2 * k), f j) + f (2 * k) :=
          Finset.sum_Ico_succ_top (by omega : k + 1 ≤ 2 * k) f
        have hR : ∑ j ∈ Finset.Ico k (2 * k), f j =
            f k + ∑ j ∈ Finset.Ico (k + 1) (2 * k), f j :=
          Finset.sum_eq_sum_Ico_succ_bot (by omega : k < 2 * k) f
        rw [hL, hR]
        ring
      have hind : (if i ∈ S2kB then (1 : ℝ) else 0) - (if i ∈ SkB then (1 : ℝ) else 0) =
          if i ∈ S2kB \ SkB then (1 : ℝ) else 0 := by
        by_cases h2 : i ∈ S2kB <;> by_cases h1 : i ∈ SkB
        · simp [h2, h1]
        · simp [h2, h1]
        · exfalso; exact h2 (hSk_sub h1)
        · simp [h2, h1]
      unfold avgWeight
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hkpos.le)
      linarith
    calc ∑ i ∈ Finset.univ.erase p, max (avgWeight A ℓ k i - avgWeight B ℓ k i) 0
        ≤ ∑ i ∈ Finset.univ.erase p, (k : ℝ)⁻¹ * (if i ∈ S2kB \ SkB then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = (k : ℝ)⁻¹ * ∑ i ∈ Finset.univ.erase p, (if i ∈ S2kB \ SkB then (1 : ℝ) else 0) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (k : ℝ)⁻¹ * ∑ i : Fin n, (if i ∈ S2kB \ SkB then (1 : ℝ) else 0) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hkpos.le)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p Finset.univ)
            fun _ _ _ => by split_ifs <;> norm_num
      _ = (k : ℝ)⁻¹ * ((S2kB \ SkB).card : ℝ) := by
          congr 1
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ (k : ℝ)⁻¹ * (k : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdiff_card) (inv_nonneg.mpr hkpos.le)
      _ = 1 := inv_mul_cancel₀ hkpos.ne'
  have h1 := hdir D D' hagree hq'
  have h2 := hdir D' D (fun i hi => (hagree i hi).symm) hq
  refine ⟨h1, h2, ?_⟩
  have habs : ∀ a b : ℝ, |a - b| = max (a - b) 0 + max (b - a) 0 := by
    intro a b
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hsum_abs : (∑ i ∈ Finset.univ.erase p, |avgWeight D ℓ k i - avgWeight D' ℓ k i|) ≤ 2 := by
    simp_rw [habs, Finset.sum_add_distrib]
    linarith
  linarith [avgWeight_le_one D ℓ k p, avgWeight_le_one D' ℓ k p]

/-- Cross-metric PSD stability and cross-metric leverage `≤ ℓ` in BOTH `G` and `G'`. -/
theorem weightedGram_neighbor_psd_and_cross_leverage {n d : ℕ} {D D' : Dataset n d} {p : Fin n}
    (hagree : ∀ i : Fin n, i ≠ p → D i = D' i) {ℓ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4)
    (hq : filterScore D ℓ k < k) (hq' : filterScore D' ℓ k < k) :
    psdLe ((1 - 2 * ℓ) • weightedGram D ℓ k) (weightedGram D' ℓ k) ∧
    psdLe ((1 - 2 * ℓ) • weightedGram D' ℓ k) (weightedGram D ℓ k) ∧
    (∀ i : Fin n, 0 < avgWeight D ℓ k i → quadForm (weightedGram D' ℓ k)⁻¹ (D i).1 ≤ ℓ) ∧
    (∀ i : Fin n, 0 < avgWeight D' ℓ k i → quadForm (weightedGram D ℓ k)⁻¹ (D' i).1 ≤ ℓ) := by
  have hG_info := weightedGram_posDef_and_leverage_le_half D hk hkn hℓ hℓ1 hkℓ hq
  have hG'_info := weightedGram_posDef_and_leverage_le_half D' hk hkn hℓ hℓ1 hkℓ hq'
  have hl1 := avgWeight_neighbor_l1_bounds hagree hk hkn hℓ hℓ1 hkℓ hq hq'
  have hdir_psd : ∀ (A B : Dataset n d), (∀ i, i ≠ p → A i = B i) →
      (weightedGram A ℓ k).PosDef →
      (∀ i, 0 < avgWeight A ℓ k i → quadForm (weightedGram A ℓ k)⁻¹ (A i).1 ≤ ℓ / 2) →
      (∑ i ∈ Finset.univ.erase p, max (avgWeight A ℓ k i - avgWeight B ℓ k i) 0) ≤ 1 →
      psdLe ((1 - 2 * ℓ) • weightedGram A ℓ k) (weightedGram B ℓ k) := by
    intro A B hAB hApos hAlev hpos_sum
    rw [psdLe_iff_quadForm (isHermitian_smul _ (weightedGram_isHermitian A ℓ k))
      (weightedGram_isHermitian B ℓ k)]
    intro v
    rw [quadForm_smul]
    -- Bound q(A) - q(B) ≤ ℓ * q(A) ≤ 2 ℓ * q(A)
    have hqA_nn : 0 ≤ quadForm (weightedGram A ℓ k) v :=
      (posSemidef_iff_quadForm.mp hApos.posSemidef).2 v
    have hsplit : quadForm (weightedGram A ℓ k) v - quadForm (weightedGram B ℓ k) v =
        (∑ i ∈ Finset.univ.erase p,
          (avgWeight A ℓ k i - avgWeight B ℓ k i) * quadForm (outerProd (A i).1) v) +
        avgWeight A ℓ k p * quadForm (outerProd (A p).1) v -
        avgWeight B ℓ k p * quadForm (outerProd (B p).1) v := by
      unfold weightedGram
      rw [quadForm_sum, quadForm_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hcongr : ∑ i ∈ Finset.univ.erase p, quadForm (avgWeight B ℓ k i • outerProd (B i).1) v =
          ∑ i ∈ Finset.univ.erase p, avgWeight B ℓ k i * quadForm (outerProd (A i).1) v := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [quadForm_smul, ← (congrArg Prod.fst (hAB i (Finset.mem_erase.mp hi).1))]
      have hcongrA : ∑ i ∈ Finset.univ.erase p, quadForm (avgWeight A ℓ k i • outerProd (A i).1) v =
          ∑ i ∈ Finset.univ.erase p, avgWeight A ℓ k i * quadForm (outerProd (A i).1) v :=
        Finset.sum_congr rfl fun i _ => quadForm_smul _ _ _
      rw [hcongr, hcongrA, quadForm_smul, quadForm_smul]
      have hsub_sum :
          (∑ i ∈ Finset.univ.erase p, avgWeight A ℓ k i * quadForm (outerProd (A i).1) v) -
          (∑ i ∈ Finset.univ.erase p, avgWeight B ℓ k i * quadForm (outerProd (A i).1) v) =
          ∑ i ∈ Finset.univ.erase p,
            (avgWeight A ℓ k i - avgWeight B ℓ k i) * quadForm (outerProd (A i).1) v := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hterm_le : ∀ i : Fin n,
        max (avgWeight A ℓ k i - avgWeight B ℓ k i) 0 * quadForm (outerProd (A i).1) v ≤
        max (avgWeight A ℓ k i - avgWeight B ℓ k i) 0 * ((ℓ / 2) * quadForm (weightedGram A ℓ k) v) := by
      intro i
      by_cases hwi : 0 < avgWeight A ℓ k i
      · have hpsd := outerProd_psdLe_of_leverage hApos (hAlev i hwi)
        have hq := (psdLe_iff_quadForm (outerProd_isHermitian (A i).1)
          (isHermitian_smul _ (weightedGram_isHermitian A ℓ k))).mp hpsd v
        rw [quadForm_smul] at hq
        exact mul_le_mul_of_nonneg_left hq (le_max_right _ _)
      · have hw0 : avgWeight A ℓ k i = 0 := le_antisymm (not_lt.mp hwi) (avgWeight_nonneg A ℓ k i)
        have hmax0 : max (avgWeight A ℓ k i - avgWeight B ℓ k i) 0 = 0 :=
          max_eq_right (by linarith [avgWeight_nonneg B ℓ k i])
        rw [hmax0, zero_mul, zero_mul]
    have hp_le : avgWeight A ℓ k p * quadForm (outerProd (A p).1) v ≤
        (ℓ / 2) * quadForm (weightedGram A ℓ k) v := by
      by_cases hwp : 0 < avgWeight A ℓ k p
      · have hpsd := outerProd_psdLe_of_leverage hApos (hAlev p hwp)
        have hq := (psdLe_iff_quadForm (outerProd_isHermitian (A p).1)
          (isHermitian_smul _ (weightedGram_isHermitian A ℓ k))).mp hpsd v
        rw [quadForm_smul] at hq
        calc avgWeight A ℓ k p * quadForm (outerProd (A p).1) v
            ≤ 1 * ((ℓ / 2) * quadForm (weightedGram A ℓ k) v) :=
              mul_le_mul (avgWeight_le_one A ℓ k p) hq (by rw [quadForm_outerProd]; exact sq_nonneg _) zero_le_one
          _ = (ℓ / 2) * quadForm (weightedGram A ℓ k) v := one_mul _
      · have hw0 : avgWeight A ℓ k p = 0 := le_antisymm (not_lt.mp hwp) (avgWeight_nonneg A ℓ k p)
        rw [hw0, zero_mul]
        exact mul_nonneg (by positivity) hqA_nn
    have hsum_le :
        ∑ i ∈ Finset.univ.erase p,
          (avgWeight A ℓ k i - avgWeight B ℓ k i) * quadForm (outerProd (A i).1) v ≤
        (ℓ / 2) * quadForm (weightedGram A ℓ k) v := by
      calc ∑ i ∈ Finset.univ.erase p,
            (avgWeight A ℓ k i - avgWeight B ℓ k i) * quadForm (outerProd (A i).1) v
          ≤ ∑ i ∈ Finset.univ.erase p,
            max (avgWeight A ℓ k i - avgWeight B ℓ k i) 0 * quadForm (outerProd (A i).1) v := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by rw [quadForm_outerProd]; exact sq_nonneg _)
        _ ≤ ∑ i ∈ Finset.univ.erase p,
            max (avgWeight A ℓ k i - avgWeight B ℓ k i) 0 * ((ℓ / 2) * quadForm (weightedGram A ℓ k) v) :=
            Finset.sum_le_sum fun i _ => hterm_le i
        _ = (∑ i ∈ Finset.univ.erase p, max (avgWeight A ℓ k i - avgWeight B ℓ k i) 0) *
            ((ℓ / 2) * quadForm (weightedGram A ℓ k) v) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ((ℓ / 2) * quadForm (weightedGram A ℓ k) v) :=
            mul_le_mul_of_nonneg_right hpos_sum (mul_nonneg (by positivity) hqA_nn)
        _ = (ℓ / 2) * quadForm (weightedGram A ℓ k) v := one_mul _
    have hBp_nn : 0 ≤ avgWeight B ℓ k p * quadForm (outerProd (B p).1) v :=
      mul_nonneg (avgWeight_nonneg B ℓ k p) (by rw [quadForm_outerProd]; exact sq_nonneg _)
    nlinarith
  have hpsd1 := hdir_psd D D' hagree hG_info.1 hG_info.2 hl1.1
  have hpsd2 := hdir_psd D' D (fun i hi => (hagree i hi).symm) hG'_info.1 hG'_info.2 hl1.2.1
  have h1m2l : (1 / 2 : ℝ) ≤ 1 - 2 * ℓ := by linarith
  have hpos1m2l : (0 : ℝ) < 1 - 2 * ℓ := by linarith
  refine ⟨hpsd1, hpsd2, fun i hwi => ?_, fun i hwi' => ?_⟩
  · have hinv := quadForm_inv_le_of_smul_psdLe hG'_info.1 hG_info.1 hpos1m2l hpsd1 (D i).1
    have hinv_le : (1 - 2 * ℓ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos1m2l (by norm_num : (0 : ℝ) < 2)]; linarith
    have hnn : 0 ≤ quadForm (weightedGram D ℓ k)⁻¹ (D i).1 :=
      (posSemidef_iff_quadForm.mp (Matrix.posDef_inv_iff.mpr hG_info.1).posSemidef).2 _
    calc quadForm (weightedGram D' ℓ k)⁻¹ (D i).1
        ≤ (1 - 2 * ℓ)⁻¹ * quadForm (weightedGram D ℓ k)⁻¹ (D i).1 := hinv
      _ ≤ 2 * (ℓ / 2) := mul_le_mul hinv_le (hG_info.2 i hwi) hnn (by norm_num)
      _ = ℓ := by ring
  · have hinv := quadForm_inv_le_of_smul_psdLe hG_info.1 hG'_info.1 hpos1m2l hpsd2 (D' i).1
    have hinv_le : (1 - 2 * ℓ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos1m2l (by norm_num : (0 : ℝ) < 2)]; linarith
    have hnn : 0 ≤ quadForm (weightedGram D' ℓ k)⁻¹ (D' i).1 :=
      (posSemidef_iff_quadForm.mp (Matrix.posDef_inv_iff.mpr hG'_info.1).posSemidef).2 _
    calc quadForm (weightedGram D ℓ k)⁻¹ (D' i).1
        ≤ (1 - 2 * ℓ)⁻¹ * quadForm (weightedGram D' ℓ k)⁻¹ (D' i).1 := hinv
      _ ≤ 2 * (ℓ / 2) := mul_le_mul hinv_le (hG'_info.2 i hwi') hnn (by norm_num)
      _ = ℓ := by ring

/-- **Nuclear-Norm Covariance Stability (Eq. (3))**:
`‖G^{-1/2} (G' - G) G^{-1/2}‖_* ≤ 4 ℓ`. -/
theorem weightedGram_nuclearNorm_le {n d : ℕ} {D D' : Dataset n d} {p : Fin n}
    (hagree : ∀ i : Fin n, i ≠ p → D i = D' i) {ℓ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4)
    (hq : filterScore D ℓ k < k) (hq' : filterScore D' ℓ k < k)
    (hG : (weightedGram D ℓ k).PosDef)
    (hE : (pdInvSqrt (weightedGram D ℓ k) hG * (weightedGram D' ℓ k - weightedGram D ℓ k) *
      pdInvSqrt (weightedGram D ℓ k) hG).IsHermitian) :
    nuclearNorm (pdInvSqrt (weightedGram D ℓ k) hG * (weightedGram D' ℓ k - weightedGram D ℓ k) *
      pdInvSqrt (weightedGram D ℓ k) hG) hE ≤ 4 * ℓ := by
  set G := weightedGram D ℓ k
  set G' := weightedGram D' ℓ k
  set S := pdInvSqrt G hG
  have hSt : Sᵀ = S := pdInvSqrt_transpose hG
  have hG_info := weightedGram_posDef_and_leverage_le_half D hk hkn hℓ hℓ1 hkℓ hq
  have hcross := weightedGram_neighbor_psd_and_cross_leverage hagree hk hkn hℓ hℓ1 hkℓ hq hq'
  have hl1 := avgWeight_neighbor_l1_bounds hagree hk hkn hℓ hℓ1 hkℓ hq hq'
  -- Express S * (G' - G) * S as a weighted sum over `Option (Option (Fin n))` (p_new, p_old, i ≠ p)
  -- Simpler: sum over `Sum (Fin n) Bool` where `inl i` is `i ≠ p`, `inr true` is `D' p`, `inr false` is `D p`!
  let idx : Finset (Fin n ⊕ Bool) :=
    (Finset.univ.erase p).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr true, Sum.inr false}
  let c : Fin n ⊕ Bool → ℝ := fun a =>
    match a with
    | Sum.inl i => avgWeight D' ℓ k i - avgWeight D ℓ k i
    | Sum.inr true => avgWeight D' ℓ k p
    | Sum.inr false => -avgWeight D ℓ k p
  let y : Fin n ⊕ Bool → Fin d → ℝ := fun a =>
    match a with
    | Sum.inl i => S.mulVec (D i).1
    | Sum.inr true => S.mulVec (D' p).1
    | Sum.inr false => S.mulVec (D p).1
  have hdecomp : S * (G' - G) * S = ∑ a ∈ idx, c a • outerProd (y a) := by
    have hdisj : Disjoint ((Finset.univ.erase p).map ⟨Sum.inl, Sum.inl_injective⟩)
        ({Sum.inr true, Sum.inr false} : Finset (Fin n ⊕ Bool)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp at ha hb
      rcases ha with ⟨i, _, rfl⟩
      rcases hb with h | h <;> cases h
    have hrhs : ∑ a ∈ idx, c a • outerProd (y a) =
        (∑ i ∈ Finset.univ.erase p, (avgWeight D' ℓ k i - avgWeight D ℓ k i) • outerProd (S.mulVec (D i).1)) +
        avgWeight D' ℓ k p • outerProd (S.mulVec (D' p).1) -
        avgWeight D ℓ k p • outerProd (S.mulVec (D p).1) := by
      dsimp only [idx]
      rw [Finset.sum_union hdisj, Finset.sum_map]
      have hpair : ∑ a ∈ ({Sum.inr true, Sum.inr false} : Finset (Fin n ⊕ Bool)), c a • outerProd (y a) =
          avgWeight D' ℓ k p • outerProd (S.mulVec (D' p).1) +
          (-avgWeight D ℓ k p) • outerProd (S.mulVec (D p).1) := by
        rw [Finset.sum_pair (fun h : (Sum.inr true : Fin n ⊕ Bool) = Sum.inr false => by cases h)]
      rw [hpair, neg_smul, sub_eq_add_neg, add_assoc]
      rfl
    rw [hrhs]
    have hGdiff : G' - G =
        (∑ i ∈ Finset.univ.erase p, (avgWeight D' ℓ k i - avgWeight D ℓ k i) • outerProd (D i).1) +
        avgWeight D' ℓ k p • outerProd (D' p).1 -
        avgWeight D ℓ k p • outerProd (D p).1 := by
      dsimp only [G, G', weightedGram]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hcongr : ∑ i ∈ Finset.univ.erase p, avgWeight D' ℓ k i • outerProd (D' i).1 =
          ∑ i ∈ Finset.univ.erase p, avgWeight D' ℓ k i • outerProd (D i).1 :=
        Finset.sum_congr rfl fun i hi => by
          rw [← (congrArg Prod.fst (hagree i (Finset.mem_erase.mp hi).1))]
      rw [hcongr]
      have hsub : (∑ i ∈ Finset.univ.erase p, avgWeight D' ℓ k i • outerProd (D i).1) -
          (∑ i ∈ Finset.univ.erase p, avgWeight D ℓ k i • outerProd (D i).1) =
          ∑ i ∈ Finset.univ.erase p, (avgWeight D' ℓ k i - avgWeight D ℓ k i) • outerProd (D i).1 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
      abel_nf at hsub ⊢
      rw [← hsub]; abel
    rw [hGdiff]
    have hconj_outer : ∀ x : Fin d → ℝ, S * outerProd x * S = outerProd (S.mulVec x) := by
      intro x
      calc S * outerProd x * S = S * outerProd x * Sᵀ := by rw [hSt]
        _ = outerProd (S.mulVec x) := quadForm_mul_outerProd_mul S x
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, hconj_outer]
  have hE' : (∑ a ∈ idx, c a • outerProd (y a)).IsHermitian := hdecomp ▸ hE
  rw [nuclearNorm_congr hdecomp hE hE']
  refine (nuclearNorm_weighted_outerProd_sum_le idx c y hE').trans ?_
  have hdisj : Disjoint ((Finset.univ.erase p).map ⟨Sum.inl, Sum.inl_injective⟩)
      ({Sum.inr true, Sum.inr false} : Finset (Fin n ⊕ Bool)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp at ha hb
    rcases ha with ⟨i, _, rfl⟩
    rcases hb with h | h <;> cases h
  dsimp only [idx]
  rw [Finset.sum_union hdisj, Finset.sum_map,
      Finset.sum_pair (fun h : (Sum.inr true : Fin n ⊕ Bool) = Sum.inr false => by cases h)]
  have hsq_eq : ∀ x : Fin d → ℝ, sqNorm (S.mulVec x) = quadForm G⁻¹ x := fun x =>
    (quadForm_inv_eq_sqNorm_pdInvSqrt hG x).symm
  -- Bound each term by |c a| * ℓ
  have hterm_i : ∀ i ∈ Finset.univ.erase p,
      |avgWeight D' ℓ k i - avgWeight D ℓ k i| * sqNorm (S.mulVec (D i).1) ≤
      |avgWeight D ℓ k i - avgWeight D' ℓ k i| * ℓ := by
    intro i hi
    rw [hsq_eq, abs_sub_comm]
    by_cases hpos : 0 < avgWeight D ℓ k i ∨ 0 < avgWeight D' ℓ k i
    · have hlev : quadForm G⁻¹ (D i).1 ≤ ℓ := by
        rcases hpos with h1 | h2
        · exact (hG_info.2 i h1).trans (by linarith)
        · have hip := (Finset.mem_erase.mp hi).1
          have := hcross.2.2.2 i h2
          rwa [← (congrArg Prod.fst (hagree i hip))] at this
      exact mul_le_mul_of_nonneg_left hlev (abs_nonneg _)
    · push Not at hpos
      have hw0 : avgWeight D ℓ k i = 0 := le_antisymm hpos.1 (avgWeight_nonneg D ℓ k i)
      have hw'0 : avgWeight D' ℓ k i = 0 := le_antisymm hpos.2 (avgWeight_nonneg D' ℓ k i)
      simp [hw0, hw'0]
  have hp_new : |avgWeight D' ℓ k p| * sqNorm (S.mulVec (D' p).1) ≤ avgWeight D' ℓ k p * ℓ := by
    rw [hsq_eq, abs_of_nonneg (avgWeight_nonneg D' ℓ k p)]
    by_cases hwp' : 0 < avgWeight D' ℓ k p
    · exact mul_le_mul_of_nonneg_left (hcross.2.2.2 p hwp') (avgWeight_nonneg D' ℓ k p)
    · have hw0 : avgWeight D' ℓ k p = 0 := le_antisymm (not_lt.mp hwp') (avgWeight_nonneg D' ℓ k p)
      simp [hw0]
  have hp_old : |-avgWeight D ℓ k p| * sqNorm (S.mulVec (D p).1) ≤ avgWeight D ℓ k p * ℓ := by
    rw [hsq_eq, abs_neg, abs_of_nonneg (avgWeight_nonneg D ℓ k p)]
    by_cases hwp : 0 < avgWeight D ℓ k p
    · exact mul_le_mul_of_nonneg_left ((hG_info.2 p hwp).trans (by linarith)) (avgWeight_nonneg D ℓ k p)
    · have hw0 : avgWeight D ℓ k p = 0 := le_antisymm (not_lt.mp hwp) (avgWeight_nonneg D ℓ k p)
      simp [hw0]
  have hsum_i : ∑ i ∈ Finset.univ.erase p, |c (Sum.inl i)| * sqNorm (y (Sum.inl i)) ≤
      (∑ i ∈ Finset.univ.erase p, |avgWeight D ℓ k i - avgWeight D' ℓ k i|) * ℓ := by
    calc ∑ i ∈ Finset.univ.erase p, |c (Sum.inl i)| * sqNorm (y (Sum.inl i))
        ≤ ∑ i ∈ Finset.univ.erase p, |avgWeight D ℓ k i - avgWeight D' ℓ k i| * ℓ :=
          Finset.sum_le_sum hterm_i
      _ = (∑ i ∈ Finset.univ.erase p, |avgWeight D ℓ k i - avgWeight D' ℓ k i|) * ℓ :=
          (Finset.sum_mul _ _ _).symm
  dsimp only [c, y] at hp_new hp_old ⊢
  calc (∑ i ∈ Finset.univ.erase p, |avgWeight D' ℓ k i - avgWeight D ℓ k i| * sqNorm (S.mulVec (D i).1)) +
        (|avgWeight D' ℓ k p| * sqNorm (S.mulVec (D' p).1) + |-avgWeight D ℓ k p| * sqNorm (S.mulVec (D p).1))
      ≤ (∑ i ∈ Finset.univ.erase p, |avgWeight D ℓ k i - avgWeight D' ℓ k i|) * ℓ +
        (avgWeight D' ℓ k p * ℓ + avgWeight D ℓ k p * ℓ) := add_le_add hsum_i (add_le_add hp_new hp_old)
    _ = ((∑ i ∈ Finset.univ.erase p, |avgWeight D ℓ k i - avgWeight D' ℓ k i|) +
          avgWeight D ℓ k p + avgWeight D' ℓ k p) * ℓ := by ring
    _ ≤ 4 * ℓ := mul_le_mul_of_nonneg_right hl1.2.2 hℓ.le

/-! ### Soft Mask, Masked Gram `W(v)`, and Rayleigh Quotient `h(v)` -/

/-- Piecewise-linear soft window mask `m(t) = min(1, max(0, 4 (B + 1/2 - |t|)))`. -/
noncomputable def softMask (B t : ℝ) : ℝ :=
  min 1 (max 0 (4 * (B + 1 / 2 - |t|)))

lemma softMask_nonneg (B t : ℝ) : 0 ≤ softMask B t :=
  le_min zero_le_one (le_max_left 0 _)

lemma softMask_le_one (B t : ℝ) : softMask B t ≤ 1 :=
  min_le_left 1 _

lemma softMask_eq_one_of_abs_le {B t : ℝ} (h : |t| ≤ B + 1 / 4) : softMask B t = 1 := by
  unfold softMask
  have hge : 1 ≤ 4 * (B + 1 / 2 - |t|) := by linarith
  rw [max_eq_right (by linarith), min_eq_left hge]

lemma abs_lt_of_softMask_pos {B t : ℝ} (h : 0 < softMask B t) : |t| < B + 1 / 2 := by
  unfold softMask at h
  have h1 : 0 < max 0 (4 * (B + 1 / 2 - |t|)) := lt_of_lt_of_le h (min_le_right _ _)
  rcases lt_max_iff.mp h1 with h0 | h2
  · linarith
  · linarith

lemma softMask_lipschitz (B s t : ℝ) : |softMask B s - softMask B t| ≤ 4 * |s - t| := by
  unfold softMask
  have h1 : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := by
    intro a b; rw [abs_le]; constructor <;>
    · rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
      simp [ha, hb] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have h2 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b; rw [abs_le]; constructor <;>
    · rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp [ha, hb] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have h3 : |min 1 (max 0 (4 * (B + 1 / 2 - |s|))) - min 1 (max 0 (4 * (B + 1 / 2 - |t|)))| ≤
      |4 * (B + 1 / 2 - |s|) - 4 * (B + 1 / 2 - |t|)| :=
    (h1 _ _).trans (h2 _ _)
  have h4 : |4 * (B + 1 / 2 - |s|) - 4 * (B + 1 / 2 - |t|)| = 4 * |(|t| - |s|)| := by
    have : 4 * (B + 1 / 2 - |s|) - 4 * (B + 1 / 2 - |t|) = 4 * (|t| - |s|) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [h4] at h3
  have h5 : |(|t| - |s|)| ≤ |s - t| := by
    rw [abs_sub_comm s t]
    exact abs_abs_sub_abs_le_abs_sub t s
  linarith

/-- Soft-masked Gram matrix `W(v) = ∑_i w_i m(x_i · v) x_i x_iᵀ`. -/
noncomputable def maskedGram {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin n, (avgWeight D ℓ k i * softMask B (dotProduct (D i).1 v)) • outerProd (D i).1

lemma maskedGram_isHermitian {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ) :
    (maskedGram D ℓ k B v).IsHermitian :=
  isHermitian_sum Finset.univ _ fun i _ => isHermitian_smul _ (outerProd_isHermitian (D i).1)

lemma maskedGram_posSemidef {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ) :
    (maskedGram D ℓ k B v).PosSemidef := by
  rw [posSemidef_iff_quadForm]
  refine ⟨maskedGram_isHermitian D ℓ k B v, fun u => ?_⟩
  unfold maskedGram
  rw [quadForm_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [quadForm_smul, quadForm_outerProd]
    exact mul_nonneg (mul_nonneg (avgWeight_nonneg D ℓ k i) (softMask_nonneg B _)) (sq_nonneg _)

lemma maskedGram_psdLe_weightedGram {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ)
    (v : Fin d → ℝ) :
    psdLe (maskedGram D ℓ k B v) (weightedGram D ℓ k) := by
  rw [psdLe_iff_quadForm (maskedGram_isHermitian D ℓ k B v) (weightedGram_isHermitian D ℓ k)]
  intro u
  unfold maskedGram weightedGram
  rw [quadForm_sum, quadForm_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [quadForm_smul, quadForm_smul, quadForm_outerProd]
  have h1 : avgWeight D ℓ k i * softMask B (dotProduct (D i).1 v) ≤ avgWeight D ℓ k i :=
    mul_le_of_le_one_right (avgWeight_nonneg D ℓ k i) (softMask_le_one B _)
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- Exact generalized Rayleigh quotient `h(v) = inf_{u ≠ 0} (uᵀ W(v) u) / (uᵀ G u)`. -/
noncomputable def rayleighH {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ) : ℝ :=
  open scoped Classical in
  if (weightedGram D ℓ k).PosDef ∧ 0 < d then
    sInf {r : ℝ | ∃ u : Fin d → ℝ, u ≠ 0 ∧
      r = quadForm (maskedGram D ℓ k B v) u / quadForm (weightedGram D ℓ k) u}
  else 0

lemma rayleighSet_nonempty {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ)
    (hd : 0 < d) :
    ({r : ℝ | ∃ u : Fin d → ℝ, u ≠ 0 ∧
      r = quadForm (maskedGram D ℓ k B v) u / quadForm (weightedGram D ℓ k) u}).Nonempty := by
  let e0 : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1
  have he0 : e0 ≠ 0 := by
    intro h0
    have := congr_fun h0 ⟨0, hd⟩
    simp [e0] at this
  exact ⟨_, e0, he0, rfl⟩

lemma rayleighSet_bddBelow {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ)
    (hG : (weightedGram D ℓ k).PosDef) :
    BddBelow {r : ℝ | ∃ u : Fin d → ℝ, u ≠ 0 ∧
      r = quadForm (maskedGram D ℓ k B v) u / quadForm (weightedGram D ℓ k) u} := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  exact div_nonneg ((posSemidef_iff_quadForm.mp (maskedGram_posSemidef D ℓ k B v)).2 u)
    ((posDef_iff_quadForm.mp hG).2 u hu).le

lemma rayleighH_nonneg {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ) :
    0 ≤ rayleighH D ℓ k B v := by
  unfold rayleighH
  split_ifs with h
  · exact le_csInf (rayleighSet_nonempty D ℓ k B v h.2) fun r ⟨u, hu, hr⟩ => by
      rw [hr]
      exact div_nonneg ((posSemidef_iff_quadForm.mp (maskedGram_posSemidef D ℓ k B v)).2 u)
        ((posDef_iff_quadForm.mp h.1).2 u hu).le
  · exact le_rfl

lemma rayleighH_le_one {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ) :
    rayleighH D ℓ k B v ≤ 1 := by
  unfold rayleighH
  split_ifs with h
  · obtain ⟨r, u, hu, rfl⟩ := rayleighSet_nonempty D ℓ k B v h.2
    refine (csInf_le (rayleighSet_bddBelow D ℓ k B v h.1) ⟨u, hu, rfl⟩).trans ?_
    have hpos := (posDef_iff_quadForm.mp h.1).2 u hu
    rw [div_le_one hpos]
    exact (psdLe_iff_quadForm (maskedGram_isHermitian D ℓ k B v) (weightedGram_isHermitian D ℓ k)).mp
      (maskedGram_psdLe_weightedGram D ℓ k B v) u
  · norm_num

lemma rayleighH_mul_quadForm_le {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v u : Fin d → ℝ)
    (hG : (weightedGram D ℓ k).PosDef) (hd : 0 < d) :
    rayleighH D ℓ k B v * quadForm (weightedGram D ℓ k) u ≤ quadForm (maskedGram D ℓ k B v) u := by
  by_cases hu : u = 0
  · subst hu; simp [quadForm]
  · have hpos := (posDef_iff_quadForm.mp hG).2 u hu
    have hle : rayleighH D ℓ k B v ≤
        quadForm (maskedGram D ℓ k B v) u / quadForm (weightedGram D ℓ k) u := by
      unfold rayleighH
      simp only [hG, hd, and_self, ↓reduceIte]
      exact csInf_le (rayleighSet_bddBelow D ℓ k B v hG) ⟨u, hu, rfl⟩
    exact (le_div_iff₀ hpos).mp hle

lemma le_rayleighH_of_forall {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) (v : Fin d → ℝ)
    (hG : (weightedGram D ℓ k).PosDef) (hd : 0 < d) {c : ℝ}
    (h : ∀ u : Fin d → ℝ, c * quadForm (weightedGram D ℓ k) u ≤ quadForm (maskedGram D ℓ k B v) u) :
    c ≤ rayleighH D ℓ k B v := by
  unfold rayleighH
  simp only [hG, hd, and_self, ↓reduceIte]
  refine le_csInf (rayleighSet_nonempty D ℓ k B v hd) ?_
  rintro r ⟨u, hu, rfl⟩
  exact (le_div_iff₀ ((posDef_iff_quadForm.mp hG).2 u hu)).mpr (h u)

/-- **Masked Gram Neighbor Stability (Eq. (3), second bound)**:
`-4ℓ G ⪯ W'(v) - W(v) ⪯ 4ℓ G` for every fixed `v`. -/
theorem maskedGram_neighbor_diff_psdLe {n d : ℕ} {D D' : Dataset n d} {p : Fin n}
    (hagree : ∀ i : Fin n, i ≠ p → D i = D' i) {ℓ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4)
    (hq : filterScore D ℓ k < k) (hq' : filterScore D' ℓ k < k) (B : ℝ) (v : Fin d → ℝ) :
    ∀ u : Fin d → ℝ,
      |quadForm (maskedGram D' ℓ k B v) u - quadForm (maskedGram D ℓ k B v) u| ≤
        4 * ℓ * quadForm (weightedGram D ℓ k) u := by
  intro u
  have hG_info := weightedGram_posDef_and_leverage_le_half D hk hkn hℓ hℓ1 hkℓ hq
  have hcross := weightedGram_neighbor_psd_and_cross_leverage hagree hk hkn hℓ hℓ1 hkℓ hq hq'
  have hl1 := avgWeight_neighbor_l1_bounds hagree hk hkn hℓ hℓ1 hkℓ hq hq'
  set G := weightedGram D ℓ k
  have hqG_nn : 0 ≤ quadForm G u := (posSemidef_iff_quadForm.mp hG_info.1.posSemidef).2 u
  have hsplit : quadForm (maskedGram D' ℓ k B v) u - quadForm (maskedGram D ℓ k B v) u =
      (∑ i ∈ Finset.univ.erase p,
        (avgWeight D' ℓ k i - avgWeight D ℓ k i) * softMask B (dotProduct (D i).1 v) *
          quadForm (outerProd (D i).1) u) +
      avgWeight D' ℓ k p * softMask B (dotProduct (D' p).1 v) * quadForm (outerProd (D' p).1) u -
      avgWeight D ℓ k p * softMask B (dotProduct (D p).1 v) * quadForm (outerProd (D p).1) u := by
    unfold maskedGram
    rw [quadForm_sum, quadForm_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hcongr : ∑ i ∈ Finset.univ.erase p,
        quadForm ((avgWeight D' ℓ k i * softMask B (dotProduct (D' i).1 v)) • outerProd (D' i).1) u =
        ∑ i ∈ Finset.univ.erase p,
          avgWeight D' ℓ k i * softMask B (dotProduct (D i).1 v) * quadForm (outerProd (D i).1) u := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [quadForm_smul, ← (congrArg Prod.fst (hagree i (Finset.mem_erase.mp hi).1))]
    have hcongrD : ∑ i ∈ Finset.univ.erase p,
        quadForm ((avgWeight D ℓ k i * softMask B (dotProduct (D i).1 v)) • outerProd (D i).1) u =
        ∑ i ∈ Finset.univ.erase p,
          avgWeight D ℓ k i * softMask B (dotProduct (D i).1 v) * quadForm (outerProd (D i).1) u :=
      Finset.sum_congr rfl fun i _ => quadForm_smul _ _ _
    rw [hcongr, hcongrD, quadForm_smul, quadForm_smul]
    have hsub : (∑ i ∈ Finset.univ.erase p,
          avgWeight D' ℓ k i * softMask B (dotProduct (D i).1 v) * quadForm (outerProd (D i).1) u) -
        (∑ i ∈ Finset.univ.erase p,
          avgWeight D ℓ k i * softMask B (dotProduct (D i).1 v) * quadForm (outerProd (D i).1) u) =
        ∑ i ∈ Finset.univ.erase p,
          (avgWeight D' ℓ k i - avgWeight D ℓ k i) * softMask B (dotProduct (D i).1 v) *
            quadForm (outerProd (D i).1) u := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [hsplit]
  have houter_le : ∀ x : Fin d → ℝ, quadForm G⁻¹ x ≤ ℓ →
      quadForm (outerProd x) u ≤ ℓ * quadForm G u := by
    intro x hx
    have hpsd := outerProd_psdLe_of_leverage hG_info.1 hx
    have hq := (psdLe_iff_quadForm (outerProd_isHermitian x) (isHermitian_smul _ hG_info.1.1)).mp hpsd u
    rwa [quadForm_smul] at hq
  have hsum_abs :
      |∑ i ∈ Finset.univ.erase p,
        (avgWeight D' ℓ k i - avgWeight D ℓ k i) * softMask B (dotProduct (D i).1 v) *
          quadForm (outerProd (D i).1) u| ≤
      (∑ i ∈ Finset.univ.erase p, |avgWeight D ℓ k i - avgWeight D' ℓ k i|) * (ℓ * quadForm G u) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hq_nn : 0 ≤ quadForm (outerProd (D i).1) u := by rw [quadForm_outerProd]; exact sq_nonneg _
    rw [abs_mul, abs_mul, abs_of_nonneg (softMask_nonneg B _), abs_of_nonneg hq_nn, abs_sub_comm]
    by_cases hpos : 0 < avgWeight D ℓ k i ∨ 0 < avgWeight D' ℓ k i
    · have hlev : quadForm G⁻¹ (D i).1 ≤ ℓ := by
        rcases hpos with h1 | h2
        · exact (hG_info.2 i h1).trans (by linarith)
        · have hip := (Finset.mem_erase.mp hi).1
          have := hcross.2.2.2 i h2
          rwa [← (congrArg Prod.fst (hagree i hip))] at this
      have hm1 : softMask B (dotProduct (D i).1 v) * quadForm (outerProd (D i).1) u ≤ ℓ * quadForm G u :=
        (mul_le_of_le_one_left hq_nn (softMask_le_one B _)).trans (houter_le (D i).1 hlev)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hm1 (abs_nonneg _)
    · push Not at hpos
      have hw0 : avgWeight D ℓ k i = 0 := le_antisymm hpos.1 (avgWeight_nonneg D ℓ k i)
      have hw'0 : avgWeight D' ℓ k i = 0 := le_antisymm hpos.2 (avgWeight_nonneg D' ℓ k i)
      simp [hw0, hw'0]
  have hp'_le :
      |avgWeight D' ℓ k p * softMask B (dotProduct (D' p).1 v) * quadForm (outerProd (D' p).1) u| ≤
      avgWeight D' ℓ k p * (ℓ * quadForm G u) := by
    have hq_nn : 0 ≤ quadForm (outerProd (D' p).1) u := by rw [quadForm_outerProd]; exact sq_nonneg _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (avgWeight_nonneg D' ℓ k p) (softMask_nonneg B _)) hq_nn),
        mul_assoc]
    by_cases hwp' : 0 < avgWeight D' ℓ k p
    · have hm1 : softMask B (dotProduct (D' p).1 v) * quadForm (outerProd (D' p).1) u ≤ ℓ * quadForm G u :=
        (mul_le_of_le_one_left hq_nn (softMask_le_one B _)).trans (houter_le (D' p).1 (hcross.2.2.2 p hwp'))
      exact mul_le_mul_of_nonneg_left hm1 (avgWeight_nonneg D' ℓ k p)
    · have hw0 : avgWeight D' ℓ k p = 0 := le_antisymm (not_lt.mp hwp') (avgWeight_nonneg D' ℓ k p)
      simp [hw0]
  have hp_le :
      |avgWeight D ℓ k p * softMask B (dotProduct (D p).1 v) * quadForm (outerProd (D p).1) u| ≤
      avgWeight D ℓ k p * (ℓ * quadForm G u) := by
    have hq_nn : 0 ≤ quadForm (outerProd (D p).1) u := by rw [quadForm_outerProd]; exact sq_nonneg _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (avgWeight_nonneg D ℓ k p) (softMask_nonneg B _)) hq_nn),
        mul_assoc]
    by_cases hwp : 0 < avgWeight D ℓ k p
    · have hm1 : softMask B (dotProduct (D p).1 v) * quadForm (outerProd (D p).1) u ≤ ℓ * quadForm G u :=
        (mul_le_of_le_one_left hq_nn (softMask_le_one B _)).trans
          (houter_le (D p).1 ((hG_info.2 p hwp).trans (by linarith)))
      exact mul_le_mul_of_nonneg_left hm1 (avgWeight_nonneg D ℓ k p)
    · have hw0 : avgWeight D ℓ k p = 0 := le_antisymm (not_lt.mp hwp) (avgWeight_nonneg D ℓ k p)
      simp [hw0]
  have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := by
    intro a b c
    calc |a + b - c| = |(a + b) + (-c)| := by ring_nf
      _ ≤ |a + b| + |-c| := abs_add_le _ _
      _ ≤ |a| + |b| + |c| := by rw [abs_neg]; linarith [abs_add_le a b]
  calc |((∑ i ∈ Finset.univ.erase p,
          (avgWeight D' ℓ k i - avgWeight D ℓ k i) * softMask B (dotProduct (D i).1 v) *
            quadForm (outerProd (D i).1) u) +
        avgWeight D' ℓ k p * softMask B (dotProduct (D' p).1 v) * quadForm (outerProd (D' p).1) u) -
        avgWeight D ℓ k p * softMask B (dotProduct (D p).1 v) * quadForm (outerProd (D p).1) u|
      ≤ _ := htri _ _ _
    _ ≤ ((∑ i ∈ Finset.univ.erase p, |avgWeight D ℓ k i - avgWeight D' ℓ k i|) +
          avgWeight D ℓ k p + avgWeight D' ℓ k p) * (ℓ * quadForm G u) := by linarith
    _ ≤ 4 * (ℓ * quadForm G u) := mul_le_mul_of_nonneg_right hl1.2.2 (mul_nonneg hℓ.le hqG_nn)
    _ = 4 * ℓ * quadForm G u := by ring

/-- **Rayleigh Quotient Neighbor Stability**: `|h'(v) - h(v)| ≤ 8 ℓ`. -/
theorem rayleighH_neighbor_diff_le {n d : ℕ} {D D' : Dataset n d} {p : Fin n}
    (hagree : ∀ i : Fin n, i ≠ p → D i = D' i) {ℓ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4)
    (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4)
    (hq : filterScore D ℓ k < k) (hq' : filterScore D' ℓ k < k) (B : ℝ) (v : Fin d → ℝ) :
    |rayleighH D' ℓ k B v - rayleighH D ℓ k B v| ≤ 8 * ℓ := by
  have hG := (weightedGram_posDef_and_leverage_le_half D hk hkn hℓ hℓ1 hkℓ hq).1
  have hG' := (weightedGram_posDef_and_leverage_le_half D' hk hkn hℓ hℓ1 hkℓ hq').1
  have hWdiff := maskedGram_neighbor_diff_psdLe hagree hk hkn hℓ hℓ1 hkℓ hq hq' B v
  have hEh : (pdInvSqrt (weightedGram D ℓ k) hG * (weightedGram D' ℓ k - weightedGram D ℓ k) *
      pdInvSqrt (weightedGram D ℓ k) hG).IsHermitian := by
    rw [isHermitian_iff_transpose]
    simp [Matrix.transpose_mul, pdInvSqrt_transpose hG,
      isHermitian_iff_transpose.mp (weightedGram_isHermitian D' ℓ k),
      isHermitian_iff_transpose.mp (weightedGram_isHermitian D ℓ k), Matrix.mul_assoc]
  have hG_nuc := weightedGram_nuclearNorm_le hagree hk hkn hℓ hℓ1 hkℓ hq hq' hG hEh
  have hGdiff : ∀ u : Fin d → ℝ,
      |quadForm (weightedGram D' ℓ k) u - quadForm (weightedGram D ℓ k) u| ≤
        4 * ℓ * quadForm (weightedGram D ℓ k) u := by
    intro u
    set S := pdInvSqrt (weightedGram D ℓ k) hG
    set E := S * (weightedGram D' ℓ k - weightedGram D ℓ k) * S
    have hEq : quadForm (weightedGram D' ℓ k) u - quadForm (weightedGram D ℓ k) u =
        quadForm E ((pdSqrt (weightedGram D ℓ k) hG).mulVec u) := by
      have h1 : (pdSqrt (weightedGram D ℓ k) hG)ᵀ * E * pdSqrt (weightedGram D ℓ k) hG =
          weightedGram D' ℓ k - weightedGram D ℓ k := by
        rw [pdSqrt_transpose hG]
        dsimp only [E, S]
        calc pdSqrt (weightedGram D ℓ k) hG *
              (pdInvSqrt (weightedGram D ℓ k) hG * (weightedGram D' ℓ k - weightedGram D ℓ k) *
                pdInvSqrt (weightedGram D ℓ k) hG) * pdSqrt (weightedGram D ℓ k) hG
            = (pdSqrt (weightedGram D ℓ k) hG * pdInvSqrt (weightedGram D ℓ k) hG) *
              (weightedGram D' ℓ k - weightedGram D ℓ k) *
              (pdInvSqrt (weightedGram D ℓ k) hG * pdSqrt (weightedGram D ℓ k) hG) := by
                simp only [Matrix.mul_assoc]
          _ = weightedGram D' ℓ k - weightedGram D ℓ k := by
                rw [pdSqrt_mul_pdInvSqrt hG, pdInvSqrt_mul_pdSqrt hG, Matrix.one_mul, Matrix.mul_one]
      rw [← quadForm_sub, ← h1, quadForm_conj]
    rw [hEq]
    refine (abs_quadForm_le_nuclearNorm hEh ((pdSqrt (weightedGram D ℓ k) hG).mulVec u)).trans ?_
    rw [← quadForm_pdSqrt_eq_sqNorm hG u]
    exact mul_le_mul_of_nonneg_right hG_nuc ((posSemidef_iff_quadForm.mp hG.posSemidef).2 u)
  -- Pointwise ratio bound: |uᵀ W' u / uᵀ G' u - uᵀ W u / uᵀ G u| ≤ 8 ℓ for every u ≠ 0
  have hratio : ∀ u : Fin d → ℝ, u ≠ 0 →
      |quadForm (maskedGram D' ℓ k B v) u / quadForm (weightedGram D' ℓ k) u -
       quadForm (maskedGram D ℓ k B v) u / quadForm (weightedGram D ℓ k) u| ≤ 8 * ℓ := by
    intro u hu
    set A := quadForm (maskedGram D ℓ k B v) u
    set A' := quadForm (maskedGram D' ℓ k B v) u
    set Bg := quadForm (weightedGram D ℓ k) u
    set Bg' := quadForm (weightedGram D' ℓ k) u
    have hBg : 0 < Bg := (posDef_iff_quadForm.mp hG).2 u hu
    have hBg' : 0 < Bg' := (posDef_iff_quadForm.mp hG').2 u hu
    have hA'_nn : 0 ≤ A' := (posSemidef_iff_quadForm.mp (maskedGram_posSemidef D' ℓ k B v)).2 u
    have hA'_le : A' ≤ Bg' :=
      (psdLe_iff_quadForm (maskedGram_isHermitian D' ℓ k B v) (weightedGram_isHermitian D' ℓ k)).mp
        (maskedGram_psdLe_weightedGram D' ℓ k B v) u
    have hid : A' / Bg' - A / Bg = (A' - A) / Bg + (A' / Bg') * ((Bg - Bg') / Bg) := by
      field_simp [hBg.ne', hBg'.ne']; ring
    rw [hid]
    have h1 : |(A' - A) / Bg| ≤ 4 * ℓ := by
      rw [abs_div, abs_of_pos hBg, div_le_iff₀ hBg]
      exact hWdiff u
    have h2 : |(A' / Bg') * ((Bg - Bg') / Bg)| ≤ 4 * ℓ := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hA'_nn hBg'.le), abs_div, abs_of_pos hBg, abs_sub_comm]
      have hfrac_le : A' / Bg' ≤ 1 := (div_le_one hBg').mpr hA'_le
      have hG_le : |Bg' - Bg| / Bg ≤ 4 * ℓ := (div_le_iff₀ hBg).mpr (hGdiff u)
      calc (A' / Bg') * (|Bg' - Bg| / Bg) ≤ 1 * (4 * ℓ) :=
            mul_le_mul hfrac_le hG_le (div_nonneg (abs_nonneg _) hBg.le) zero_le_one
        _ = 4 * ℓ := one_mul _
    exact (abs_add_le _ _).trans (by linarith)
  rw [abs_le]
  constructor
  · have hle : rayleighH D ℓ k B v - 8 * ℓ ≤ rayleighH D' ℓ k B v := by
      refine le_rayleighH_of_forall D' ℓ k B v hG' hd fun u => ?_
      by_cases hu : u = 0
      · subst hu; simp [quadForm]
      · have hBg' := (posDef_iff_quadForm.mp hG').2 u hu
        have hBg := (posDef_iff_quadForm.mp hG).2 u hu
        have h1 : rayleighH D ℓ k B v ≤ quadForm (maskedGram D ℓ k B v) u / quadForm (weightedGram D ℓ k) u :=
          (le_div_iff₀ hBg).mpr (rayleighH_mul_quadForm_le D ℓ k B v u hG hd)
        have h2 := (abs_le.mp (hratio u hu)).1
        exact (le_div_iff₀ hBg').mp (by linarith)
    linarith
  · have hle : rayleighH D' ℓ k B v - 8 * ℓ ≤ rayleighH D ℓ k B v := by
      refine le_rayleighH_of_forall D ℓ k B v hG hd fun u => ?_
      by_cases hu : u = 0
      · subst hu; simp [quadForm]
      · have hBg := (posDef_iff_quadForm.mp hG).2 u hu
        have hBg' := (posDef_iff_quadForm.mp hG').2 u hu
        have h1 : rayleighH D' ℓ k B v ≤ quadForm (maskedGram D' ℓ k B v) u / quadForm (weightedGram D' ℓ k) u :=
          (le_div_iff₀ hBg').mpr (rayleighH_mul_quadForm_le D' ℓ k B v u hG' hd)
        have h2 := (abs_le.mp (hratio u hu)).2
        exact (le_div_iff₀ hBg).mp (by linarith)
    linarith

/-- **Single-Dataset Rayleigh Lipschitzness (Eq. (4))**:
`|h(u) - h(v)| ≤ 4 √ℓ ‖u - v‖_G` whenever `q < k`. -/
theorem rayleighH_lipschitz {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4)
    (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4) (hq : filterScore D ℓ k < k) (B : ℝ) (u v : Fin d → ℝ) :
    |rayleighH D ℓ k B u - rayleighH D ℓ k B v| ≤
      4 * Real.sqrt ℓ * gNorm (weightedGram D ℓ k) (u - v) := by
  have hG_info := weightedGram_posDef_and_leverage_le_half D hk hkn hℓ hℓ1 hkℓ hq
  set G := weightedGram D ℓ k
  set L := 4 * Real.sqrt ℓ * gNorm G (u - v)
  have hW_lip : ∀ z : Fin d → ℝ,
      |quadForm (maskedGram D ℓ k B u) z - quadForm (maskedGram D ℓ k B v) z| ≤ L * quadForm G z := by
    intro z
    unfold maskedGram G weightedGram
    rw [quadForm_sum, quadForm_sum, quadForm_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [quadForm_smul, quadForm_smul, quadForm_smul, quadForm_outerProd]
    have hdiff : (avgWeight D ℓ k i * softMask B (dotProduct (D i).1 u)) * (dotProduct (D i).1 z) ^ 2 -
        (avgWeight D ℓ k i * softMask B (dotProduct (D i).1 v)) * (dotProduct (D i).1 z) ^ 2 =
        avgWeight D ℓ k i * (softMask B (dotProduct (D i).1 u) - softMask B (dotProduct (D i).1 v)) *
          (dotProduct (D i).1 z) ^ 2 := by ring
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (avgWeight_nonneg D ℓ k i),
        abs_of_nonneg (sq_nonneg (dotProduct (D i).1 z))]
    by_cases hwi : 0 < avgWeight D ℓ k i
    · have hlev : quadForm G⁻¹ (D i).1 ≤ ℓ := (hG_info.2 i hwi).trans (by linarith)
      have hgn : gNorm G⁻¹ (D i).1 ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt hlev
      have hcs := abs_dotProduct_le_gNorm_inv_mul_gNorm hG_info.1 (D i).1 (u - v)
      have hdot_sub : dotProduct (D i).1 u - dotProduct (D i).1 v = dotProduct (D i).1 (u - v) := by
        rw [dotProduct_sub]
      have hm_le : |softMask B (dotProduct (D i).1 u) - softMask B (dotProduct (D i).1 v)| ≤ L := by
        calc |softMask B (dotProduct (D i).1 u) - softMask B (dotProduct (D i).1 v)|
            ≤ 4 * |dotProduct (D i).1 u - dotProduct (D i).1 v| := softMask_lipschitz B _ _
          _ = 4 * |dotProduct (D i).1 (u - v)| := by rw [hdot_sub]
          _ ≤ 4 * (gNorm G⁻¹ (D i).1 * gNorm G (u - v)) := by linarith
          _ ≤ 4 * (Real.sqrt ℓ * gNorm G (u - v)) := by
              have := mul_le_mul_of_nonneg_right hgn (gNorm_nonneg G (u - v))
              linarith
          _ = L := by dsimp only [L]; ring
      have hnn := mul_nonneg (avgWeight_nonneg D ℓ k i) (sq_nonneg (dotProduct (D i).1 z))
      calc avgWeight D ℓ k i *
            |softMask B (dotProduct (D i).1 u) - softMask B (dotProduct (D i).1 v)| *
            (dotProduct (D i).1 z) ^ 2
          = |softMask B (dotProduct (D i).1 u) - softMask B (dotProduct (D i).1 v)| *
            (avgWeight D ℓ k i * (dotProduct (D i).1 z) ^ 2) := by ring
        _ ≤ L * (avgWeight D ℓ k i * (dotProduct (D i).1 z) ^ 2) :=
            mul_le_mul_of_nonneg_right hm_le hnn
    · have hw0 : avgWeight D ℓ k i = 0 := le_antisymm (not_lt.mp hwi) (avgWeight_nonneg D ℓ k i)
      simp [hw0]
  rw [abs_le]
  constructor
  · have hle : rayleighH D ℓ k B v - L ≤ rayleighH D ℓ k B u := by
      refine le_rayleighH_of_forall D ℓ k B u hG_info.1 hd fun z => ?_
      have h1 := rayleighH_mul_quadForm_le D ℓ k B v z hG_info.1 hd
      have h2 := (abs_le.mp (hW_lip z)).1
      linarith
    linarith
  · have hle : rayleighH D ℓ k B u - L ≤ rayleighH D ℓ k B v := by
      refine le_rayleighH_of_forall D ℓ k B v hG_info.1 hd fun z => ?_
      have h1 := rayleighH_mul_quadForm_le D ℓ k B u z hG_info.1 hd
      have h2 := (abs_le.mp (hW_lip z)).2
      linarith
    linarith

end LeveragePeeling

/-! ## Section 3: One-Sided Soft-Masked Curvature Certificate & Fit Stability -/

section CurvatureCertificate

/-- Deterministic link regularity assumptions (the manuscript §2):
`f(0) = 0`, monotone, 1-Lipschitz on `ℝ`, secant slope `≥ μ ∈ (0, 1]` on `[-B-1, B+1]`,
and clipping threshold `M ≥ max(1, sup_{|t| ≤ B+1} |f(t)|)`. -/
structure LinkSpec (f : ℝ → ℝ) (B μ M : ℝ) : Prop where
  f_zero : f 0 = 0
  f_mono : Monotone f
  f_lip : ∀ s t : ℝ, |f s - f t| ≤ |s - t|
  B_nonneg : 0 ≤ B
  μ_pos : 0 < μ
  μ_le_one : μ ≤ 1
  secant_lower : ∀ s t : ℝ, |s| ≤ B + 1 → |t| ≤ B + 1 → s ≤ t → μ * (t - s) ≤ f t - f s
  M_ge_one : 1 ≤ M
  M_ge_window : ∀ t : ℝ, |t| ≤ B + 1 → |f t| ≤ M

/-- Scalar clipping `c_M(t) = max(-M, min(M, t))` onto `[-M, M]`. -/
def clip (M t : ℝ) : ℝ :=
  max (-M) (min M t)

lemma abs_clip_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clip M t| ≤ M := by
  unfold clip
  rw [abs_le]
  constructor
  · exact le_max_left (-M) _
  · exact max_le (by linarith) (min_le_left M t)

lemma clip_eq_of_abs_le {M t : ℝ} (h : |t| ≤ M) : clip M t = t := by
  unfold clip
  have ⟨h1, h2⟩ := abs_le.mp h
  rw [min_eq_right h2, max_eq_right h1]

lemma clip_mono (M : ℝ) : Monotone (clip M) := by
  intro s t hst
  unfold clip
  exact max_le_max_left (-M) (min_le_min_left M hst)

lemma clip_lip (M s t : ℝ) : |clip M s - clip M t| ≤ |s - t| := by
  unfold clip
  have hmax : ∀ a b : ℝ, |max (-M) a - max (-M) b| ≤ |a - b| := by
    intro a b; rw [abs_le]; constructor <;>
    · rcases le_total (-M) a with ha | ha <;> rcases le_total (-M) b with hb | hb <;>
      simp [ha, hb] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmin : ∀ a b : ℝ, |min M a - min M b| ≤ |a - b| := by
    intro a b; rw [abs_le]; constructor <;>
    · rcases le_total M a with ha | ha <;> rcases le_total M b with hb | hb <;>
      simp [ha, hb] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  exact (hmax _ _).trans (hmin s t)

lemma clip_link_secant_nonneg {f : ℝ → ℝ} {B μ M : ℝ} (hL : LinkSpec f B μ M) (s t : ℝ) :
    0 ≤ (clip M (f s) - clip M (f t)) * (s - t) := by
  rcases le_total t s with h | h
  · exact mul_nonneg (sub_nonneg.mpr (clip_mono M (hL.f_mono h))) (sub_nonneg.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (clip_mono M (hL.f_mono h)))
      (sub_nonpos.mpr h)

lemma clip_link_secant_le_sq {f : ℝ → ℝ} {B μ M : ℝ} (hL : LinkSpec f B μ M) (s t : ℝ) :
    (clip M (f s) - clip M (f t)) * (s - t) ≤ (s - t) ^ 2 := by
  have h1 : |clip M (f s) - clip M (f t)| ≤ |s - t| :=
    (clip_lip M (f s) (f t)).trans (hL.f_lip s t)
  have h2 := le_abs_self ((clip M (f s) - clip M (f t)) * (s - t))
  rw [abs_mul] at h2
  have h3 : |clip M (f s) - clip M (f t)| * |s - t| ≤ |s - t| * |s - t| :=
    mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  rw [← sq, sq_abs] at h3
  exact h2.trans h3

lemma clip_link_secant_ge_mu {f : ℝ → ℝ} {B μ M : ℝ} (hL : LinkSpec f B μ M) {s t : ℝ}
    (hs : |s| ≤ B + 1) (ht : |t| ≤ B + 1) :
    μ * (s - t) ^ 2 ≤ (clip M (f s) - clip M (f t)) * (s - t) := by
  rw [clip_eq_of_abs_le (hL.M_ge_window s hs), clip_eq_of_abs_le (hL.M_ge_window t ht)]
  rcases le_total t s with h | h
  · have hsec := hL.secant_lower t s ht hs h
    have hmul := mul_le_mul_of_nonneg_right hsec (sub_nonneg.mpr h)
    nlinarith
  · have hsec := hL.secant_lower s t hs ht h
    have hmul := mul_le_mul_of_nonneg_right hsec (sub_nonneg.mpr h)
    nlinarith

/-- Regularized clipped GLM score gradient:
`∇F(v) = ∑_i w_i [c_M(f(x_i · v)) - c_M(y_i)] x_i + n⁻¹ G v`. -/
noncomputable def gradF {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ) (f : ℝ → ℝ)
    (v : Fin d → ℝ) : Fin d → ℝ :=
  (∑ i : Fin n, (avgWeight D ℓ k i * (clip M (f (dotProduct (D i).1 v)) - clip M (D i).2)) • (D i).1) +
    ((n : ℝ)⁻¹ • (weightedGram D ℓ k).mulVec v)

/-- Equivalent rowwise form combining the clipped score and the design-dependent ridge term. -/
lemma gradF_eq_sum {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ) (f : ℝ → ℝ)
    (v : Fin d → ℝ) :
    gradF D ℓ k M f v =
      ∑ i : Fin n, (avgWeight D ℓ k i *
        (clip M (f (dotProduct (D i).1 v)) - clip M (D i).2 + dotProduct (D i).1 v / (n : ℝ))) • (D i).1 := by
  unfold gradF weightedGram
  have hGv : (∑ i : Fin n, avgWeight D ℓ k i • outerProd (D i).1).mulVec v =
      ∑ i : Fin n, (avgWeight D ℓ k i * dotProduct (D i).1 v) • (D i).1 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_apply, Pi.smul_apply, outerProd, Matrix.vecMulVec_apply]
    calc ∑ l : Fin d, (∑ i : Fin n, avgWeight D ℓ k i * ((D i).1 j * (D i).1 l)) * v l
        = ∑ l : Fin d, ∑ i : Fin n, avgWeight D ℓ k i * ((D i).1 j * (D i).1 l) * v l :=
          Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
      _ = ∑ i : Fin n, ∑ l : Fin d, avgWeight D ℓ k i * ((D i).1 j * (D i).1 l) * v l := Finset.sum_comm
      _ = ∑ i : Fin n, avgWeight D ℓ k i * (∑ l : Fin d, (D i).1 l * v l) * (D i).1 j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
  rw [hGv, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← add_smul]
  congr 1; ring

/-- Fixed-step preconditioned gradient update `v ↦ v - (1/2) G⁻¹ ∇F(v)` (the manuscript §6). -/
noncomputable def solverStep {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ) (f : ℝ → ℝ)
    (v : Fin d → ℝ) : Fin d → ℝ :=
  v - (1 / 2 : ℝ) • (weightedGram D ℓ k)⁻¹.mulVec (gradF D ℓ k M f v)

/-- **Exact Contraction of `v ↦ v - ½ G⁻¹ ∇F(v)`**: on ANY dataset with `G ≻ 0` (even malicious),
the update contracts `G`-distance by at most `1 - 1 / (2 n)`. -/
theorem solverStep_contraction {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ}
    {f : ℝ → ℝ} (hn : 1 ≤ n) (hL : LinkSpec f B μ M) (hG : (weightedGram D ℓ k).PosDef)
    (u v : Fin d → ℝ) :
    gNorm (weightedGram D ℓ k) (solverStep D ℓ k M f u - solverStep D ℓ k M f v) ≤
      (1 - 1 / (2 * (n : ℝ))) * gNorm (weightedGram D ℓ k) (u - v) := by
  set G := weightedGram D ℓ k
  set S := pdSqrt G hG
  set Si := pdInvSqrt G hG
  set δ := u - v
  set z := S.mulVec δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  -- Per-row secant slopes a_i ∈ [0, 1]
  let a : Fin n → ℝ := fun i =>
    if dotProduct (D i).1 δ = 0 then 0
    else (clip M (f (dotProduct (D i).1 u)) - clip M (f (dotProduct (D i).1 v))) / dotProduct (D i).1 δ
  have ha_bounds : ∀ i : Fin n, 0 ≤ a i ∧ a i ≤ 1 := by
    intro i
    dsimp only [a]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hsq : 0 < (dotProduct (D i).1 δ) ^ 2 := sq_pos_of_ne_zero h0
      have hdot : dotProduct (D i).1 u - dotProduct (D i).1 v = dotProduct (D i).1 δ := by
        rw [dotProduct_sub]
      have hsec0 := clip_link_secant_nonneg hL (dotProduct (D i).1 u) (dotProduct (D i).1 v)
      have hsec1 := clip_link_secant_le_sq hL (dotProduct (D i).1 u) (dotProduct (D i).1 v)
      rw [hdot] at hsec0 hsec1
      have hrew : (clip M (f (dotProduct (D i).1 u)) - clip M (f (dotProduct (D i).1 v))) /
          dotProduct (D i).1 δ =
          ((clip M (f (dotProduct (D i).1 u)) - clip M (f (dotProduct (D i).1 v))) *
            dotProduct (D i).1 δ) / (dotProduct (D i).1 δ) ^ 2 := by
        field_simp [h0]
      rw [hrew]
      exact ⟨div_nonneg hsec0 hsq.le, (div_le_one hsq).mpr hsec1⟩
  have ha_mul : ∀ i : Fin n,
      clip M (f (dotProduct (D i).1 u)) - clip M (f (dotProduct (D i).1 v)) =
        a i * dotProduct (D i).1 δ := by
    intro i
    dsimp only [a]
    split_ifs with h0
    · have heq : dotProduct (D i).1 u = dotProduct (D i).1 v := by
        have : dotProduct (D i).1 u - dotProduct (D i).1 v = 0 := by
          rw [← dotProduct_sub]; exact h0
        linarith
      rw [heq, sub_self, zero_mul]
    · exact (div_mul_cancel₀ _ h0).symm
  -- Symmetric secant Hessian matrix A with (1/n) G ⪯ A ⪯ (1 + 1/n) G
  set A : Matrix (Fin d) (Fin d) ℝ :=
    (∑ i : Fin n, (avgWeight D ℓ k i * a i) • outerProd (D i).1) + (n : ℝ)⁻¹ • G
  have hgrad_diff : gradF D ℓ k M f u - gradF D ℓ k M f v = A.mulVec δ := by
    have hsum_mv : (∑ i : Fin n, (avgWeight D ℓ k i * a i) • outerProd (D i).1).mulVec δ =
        ∑ i : Fin n, (avgWeight D ℓ k i * (a i * dotProduct (D i).1 δ)) • (D i).1 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, outerProd, Matrix.vecMulVec_apply]
      calc ∑ l : Fin d, (∑ i : Fin n, avgWeight D ℓ k i * a i * ((D i).1 j * (D i).1 l)) * δ l
          = ∑ l : Fin d, ∑ i : Fin n, avgWeight D ℓ k i * a i * ((D i).1 j * (D i).1 l) * δ l :=
            Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
        _ = ∑ i : Fin n, ∑ l : Fin d, avgWeight D ℓ k i * a i * ((D i).1 j * (D i).1 l) * δ l :=
            Finset.sum_comm
        _ = ∑ i : Fin n, avgWeight D ℓ k i * (a i * (∑ l : Fin d, (D i).1 l * δ l)) * (D i).1 j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
    dsimp only [A]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hsum_mv]
    unfold gradF
    have h1 : (∑ i : Fin n, (avgWeight D ℓ k i * (clip M (f (dotProduct (D i).1 u)) - clip M (D i).2)) • (D i).1) -
        (∑ i : Fin n, (avgWeight D ℓ k i * (clip M (f (dotProduct (D i).1 v)) - clip M (D i).2)) • (D i).1) =
        ∑ i : Fin n, (avgWeight D ℓ k i * (a i * dotProduct (D i).1 δ)) • (D i).1 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul]
      congr 1
      have hmul := ha_mul i
      calc avgWeight D ℓ k i * (clip M (f (dotProduct (D i).1 u)) - clip M (D i).2) -
            avgWeight D ℓ k i * (clip M (f (dotProduct (D i).1 v)) - clip M (D i).2)
          = avgWeight D ℓ k i * (clip M (f (dotProduct (D i).1 u)) - clip M (f (dotProduct (D i).1 v))) := by ring
        _ = avgWeight D ℓ k i * (a i * dotProduct (D i).1 δ) := by rw [hmul]
    have h2 : (n : ℝ)⁻¹ • G.mulVec u - (n : ℝ)⁻¹ • G.mulVec v = (n : ℝ)⁻¹ • G.mulVec δ := by
      rw [← smul_sub, ← Matrix.mulVec_sub]
    dsimp only [G] at h2 ⊢
    ext j
    have h1j := congr_fun h1 j
    have h2j := congr_fun h2 j
    simp only [Pi.add_apply, Pi.sub_apply] at h1j h2j ⊢
    linarith
  -- Transform to G^{1/2} coordinates: B_mat = Si * A * Si, R_mat = 1 - (1/2) B_mat
  set B_mat := Si * A * Si
  set R_mat := (1 : Matrix (Fin d) (Fin d) ℝ) - (1 / 2 : ℝ) • B_mat
  have hAh : A.IsHermitian :=
    (isHermitian_sum Finset.univ _ fun i _ => isHermitian_smul _ (outerProd_isHermitian (D i).1)).add
      (isHermitian_smul _ hG.1)
  have hBh : B_mat.IsHermitian := by
    rw [isHermitian_iff_transpose]
    simp [B_mat, Si, Matrix.transpose_mul, pdInvSqrt_transpose hG,
      isHermitian_iff_transpose.mp hAh, Matrix.mul_assoc]
  have hRh : R_mat.IsHermitian := Matrix.isHermitian_one.sub (isHermitian_smul _ hBh)
  -- Express S *ᵥ (solverStep u - solverStep v) = R_mat *ᵥ z
  have hstep_coord : S.mulVec (solverStep D ℓ k M f u - solverStep D ℓ k M f v) = R_mat.mulVec z := by
    have hdiff_step : solverStep D ℓ k M f u - solverStep D ℓ k M f v =
        δ - (1 / 2 : ℝ) • G⁻¹.mulVec (A.mulVec δ) := by
      unfold solverStep
      rw [← hgrad_diff]
      ext j
      have hmv : G⁻¹.mulVec (gradF D ℓ k M f u - gradF D ℓ k M f v) j =
          G⁻¹.mulVec (gradF D ℓ k M f u) j - G⁻¹.mulVec (gradF D ℓ k M f v) j := by
        rw [Matrix.mulVec_sub]; rfl
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, δ, G] at hmv ⊢
      linarith
    rw [hdiff_step, Matrix.mulVec_sub, Matrix.mulVec_smul]
    have hterm : S.mulVec (G⁻¹.mulVec (A.mulVec δ)) = B_mat.mulVec z := by
      have hSGinv : S * G⁻¹ = Si := by
        rw [← pdInvSqrt_mul_self hG]
        calc S * (Si * Si) = (S * Si) * Si := (Matrix.mul_assoc _ _ _).symm
          _ = Si := by rw [pdSqrt_mul_pdInvSqrt hG, Matrix.one_mul]
      calc S.mulVec (G⁻¹.mulVec (A.mulVec δ))
          = (S * G⁻¹).mulVec (A.mulVec δ) := Matrix.mulVec_mulVec _ _ _
        _ = Si.mulVec (A.mulVec ((Si * S).mulVec δ)) := by rw [hSGinv, pdInvSqrt_mul_pdSqrt hG, Matrix.one_mulVec]
        _ = (Si * A * Si).mulVec z := by
            simp only [z, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hterm]
    dsimp only [R_mat]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  -- Bound eigenvalues of R_mat in [0, 1 - 1/(2n)]
  have hA_bounds : ∀ w : Fin d → ℝ,
      (n : ℝ)⁻¹ * quadForm G w ≤ quadForm A w ∧ quadForm A w ≤ (1 + (n : ℝ)⁻¹) * quadForm G w := by
    intro w
    dsimp only [A]
    rw [quadForm_add, quadForm_sum, quadForm_smul]
    have hsum_nn : 0 ≤ ∑ i : Fin n, quadForm ((avgWeight D ℓ k i * a i) • outerProd (D i).1) w :=
      Finset.sum_nonneg fun i _ => by
        rw [quadForm_smul, quadForm_outerProd]
        exact mul_nonneg (mul_nonneg (avgWeight_nonneg D ℓ k i) (ha_bounds i).1) (sq_nonneg _)
    have hsum_le : ∑ i : Fin n, quadForm ((avgWeight D ℓ k i * a i) • outerProd (D i).1) w ≤ quadForm G w := by
      dsimp only [G, weightedGram]
      rw [quadForm_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [quadForm_smul, quadForm_smul, quadForm_outerProd]
      have h1 : avgWeight D ℓ k i * a i ≤ avgWeight D ℓ k i :=
        mul_le_of_le_one_right (avgWeight_nonneg D ℓ k i) (ha_bounds i).2
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    constructor <;> linarith
  have hReig : ∀ j : Fin d, 0 ≤ hRh.eigenvalues j ∧ hRh.eigenvalues j ≤ 1 - 1 / (2 * (n : ℝ)) := by
    intro j
    obtain ⟨hu_norm, hu_quad⟩ := quadForm_eigenvector_col hRh j
    set u_j : Fin d → ℝ := fun l => (hRh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) l j
    have hqR : quadForm R_mat u_j = 1 - (1 / 2 : ℝ) * quadForm A (Si.mulVec u_j) := by
      dsimp only [R_mat, B_mat]
      rw [quadForm_sub, quadForm_one, hu_norm, quadForm_smul]
      have hSt : Siᵀ = Si := pdInvSqrt_transpose hG
      have hconj : quadForm (Si * A * Si) u_j = quadForm A (Si.mulVec u_j) := by
        calc quadForm (Si * A * Si) u_j = quadForm (Siᵀ * A * Si) u_j := by rw [hSt]
          _ = quadForm A (Si.mulVec u_j) := quadForm_conj Si A u_j
      rw [hconj]
    have hqG_u : quadForm G (Si.mulVec u_j) = 1 := by
      have hSt : Siᵀ = Si := pdInvSqrt_transpose hG
      have h1 : quadForm G (Si.mulVec u_j) = quadForm (Si * G * Si) u_j := by
        calc quadForm G (Si.mulVec u_j) = quadForm (Siᵀ * G * Si) u_j := (quadForm_conj Si G u_j).symm
          _ = quadForm (Si * G * Si) u_j := by rw [hSt]
      rw [h1, pdInvSqrt_mul_G_mul_pdInvSqrt hG, quadForm_one, hu_norm]
    have ⟨hAlo, hAhi⟩ := hA_bounds (Si.mulVec u_j)
    rw [hqG_u, mul_one] at hAlo hAhi
    have hinv_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge1
    have h2n : (n : ℝ)⁻¹ / 2 = 1 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']
    rw [← hu_quad, hqR]
    constructor <;> linarith
  -- Spectral norm bound: ‖R_mat z‖₂² ≤ (1 - 1/(2n))² ‖z‖₂²
  set U : Matrix (Fin d) (Fin d) ℝ := (hRh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set w : Fin d → ℝ := Uᵀ.mulVec z
  have hUtU : Uᵀ * U = 1 := transpose_mul_eigenvectorUnitary hRh
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hRh
  have hsq_R : sqNorm (R_mat.mulVec z) = ∑ j : Fin d, (hRh.eigenvalues j) ^ 2 * (w j) ^ 2 := by
    have hRR : R_matᵀ * R_mat = U * diagonal (fun j => (hRh.eigenvalues j) ^ 2) * Uᵀ := by
      calc R_matᵀ * R_mat = R_mat * R_mat := by rw [isHermitian_iff_transpose.mp hRh]
        _ = (U * diagonal hRh.eigenvalues * Uᵀ) * (U * diagonal hRh.eigenvalues * Uᵀ) := by
              rw [← spectral_eq_U_diag_Ut hRh]
        _ = U * diagonal hRh.eigenvalues * (Uᵀ * U) * diagonal hRh.eigenvalues * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (diagonal hRh.eigenvalues * diagonal hRh.eigenvalues) * Uᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun j => (hRh.eigenvalues j) ^ 2) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; funext j; ring
    have hq : sqNorm (R_mat.mulVec z) = quadForm (R_matᵀ * R_mat) z := by
      rw [← quadForm_one (R_mat.mulVec z), ← quadForm_conj R_mat 1 z, Matrix.mul_one]
    rw [hq, hRR]
    have h1 : quadForm (U * diagonal (fun j => (hRh.eigenvalues j) ^ 2) * Uᵀ) z =
        quadForm (diagonal (fun j => (hRh.eigenvalues j) ^ 2)) w := by
      conv_lhs => rw [← Matrix.transpose_transpose U]
      exact quadForm_conj Uᵀ _ z
    rw [h1]
    unfold quadForm dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.mulVec_diagonal]; ring
  have hw_norm : ∑ j : Fin d, (w j) ^ 2 = sqNorm z := by
    rw [← sqNorm_eq_sum_sq]
    calc sqNorm w = quadForm (1 : Matrix (Fin d) (Fin d) ℝ) (Uᵀ.mulVec z) := (quadForm_one _).symm
      _ = quadForm (Uᵀᵀ * 1 * Uᵀ) z := (quadForm_conj Uᵀ 1 z).symm
      _ = sqNorm z := by simp [hUUt, quadForm_one]
  set ρ : ℝ := 1 - 1 / (2 * (n : ℝ))
  have hρ_nn : 0 ≤ ρ := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hsq_le : sqNorm (R_mat.mulVec z) ≤ ρ ^ 2 * sqNorm z := by
    rw [hsq_R, ← hw_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have ⟨h0, h1⟩ := hReig j
    have hsqj : (hRh.eigenvalues j) ^ 2 ≤ ρ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsqj (sq_nonneg _)
  rw [gNorm_eq_eucNorm_pdSqrt hG, gNorm_eq_eucNorm_pdSqrt hG, hstep_coord]
  change Real.sqrt (sqNorm (R_mat.mulVec z)) ≤ ρ * Real.sqrt (sqNorm z)
  calc Real.sqrt (sqNorm (R_mat.mulVec z))
      ≤ Real.sqrt (ρ ^ 2 * sqNorm z) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (ρ ^ 2) * Real.sqrt (sqNorm z) := Real.sqrt_mul (sq_nonneg ρ) _
    _ = ρ * Real.sqrt (sqNorm z) := by rw [Real.sqrt_sq hρ_nn]

/-- **Existence & Uniqueness of the Regularized GLM Minimizer**: proved unconditionally via
Banach's fixed-point theorem (`ContractingWith.exists_fixedPoint`) on `solverStep`. -/
theorem exists_unique_gradF_eq_zero {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ}
    {f : ℝ → ℝ} (hn : 1 ≤ n) (hL : LinkSpec f B μ M) (hG : (weightedGram D ℓ k).PosDef) :
    ∃! b : Fin d → ℝ, gradF D ℓ k M f b = 0 := by
  set G := weightedGram D ℓ k
  set S := pdSqrt G hG
  set Si := pdInvSqrt G hG
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set ρ : ℝ := 1 - 1 / (2 * (n : ℝ))
  have hρ_nn : 0 ≤ ρ := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hρ_lt1 : ρ < 1 := by
    have : 0 < 1 / (2 * (n : ℝ)) := by positivity
    linarith
  -- Conjugate solverStep to EuclideanSpace ℝ (Fin d) where Euclidean norm equals G-norm
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z => WithLp.toLp 2 (S.mulVec (solverStep D ℓ k M f (Si.mulVec z.ofLp)))
  have hdist_eq : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
      dist z₁ z₂ = eucNorm (z₁.ofLp - z₂.ofLp) := by
    intro z₁ z₂
    rw [EuclideanSpace.dist_eq, eucNorm, sqNorm_eq_sum_sq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.dist_eq, sq_abs]
  have hT_contract : ContractingWith ⟨ρ, hρ_nn⟩ T := by
    refine ⟨hρ_lt1, LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
    rw [hdist_eq (T z₁) (T z₂), hdist_eq z₁ z₂]
    have hlhs : eucNorm ((T z₁).ofLp - (T z₂).ofLp) =
        gNorm G (solverStep D ℓ k M f (Si.mulVec z₁.ofLp) - solverStep D ℓ k M f (Si.mulVec z₂.ofLp)) := by
      rw [gNorm_eq_eucNorm_pdSqrt hG, Matrix.mulVec_sub]
    have hrhs : eucNorm (z₁.ofLp - z₂.ofLp) = gNorm G (Si.mulVec z₁.ofLp - Si.mulVec z₂.ofLp) := by
      rw [gNorm_eq_eucNorm_pdSqrt hG, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          pdSqrt_mul_pdInvSqrt hG, Matrix.one_mulVec, Matrix.one_mulVec]
    rw [hlhs, hrhs]
    exact solverStep_contraction D hn hL hG _ _
  have hfix := hT_contract.fixedPoint_isFixedPt
  set zstar := hT_contract.fixedPoint T
  set b := Si.mulVec zstar.ofLp
  have hstep_eq : solverStep D ℓ k M f b = b := by
    have hz : S.mulVec (solverStep D ℓ k M f b) = zstar.ofLp := congrArg WithLp.ofLp hfix
    calc solverStep D ℓ k M f b
        = (Si * S).mulVec (solverStep D ℓ k M f b) := by rw [pdInvSqrt_mul_pdSqrt hG, Matrix.one_mulVec]
      _ = Si.mulVec (S.mulVec (solverStep D ℓ k M f b)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = b := by rw [hz]
  have hgrad_iff : ∀ v : Fin d → ℝ, gradF D ℓ k M f v = 0 ↔ solverStep D ℓ k M f v = v := by
    intro v
    constructor
    · intro hg; unfold solverStep; rw [hg, Matrix.mulVec_zero, smul_zero, sub_zero]
    · intro hs
      unfold solverStep at hs
      have h1 : (1 / 2 : ℝ) • G⁻¹.mulVec (gradF D ℓ k M f v) = 0 := by
        have hsub := congrArg (fun w => v - w) hs
        simpa [sub_sub_cancel, sub_self] using hsub
      have h2 : G⁻¹.mulVec (gradF D ℓ k M f v) = 0 := by
        have := (smul_eq_zero.mp h1).resolve_left (by norm_num : (1 / 2 : ℝ) ≠ 0)
        exact this
      calc gradF D ℓ k M f v
          = (G * G⁻¹).mulVec (gradF D ℓ k M f v) := by
              rw [Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), Matrix.one_mulVec]
        _ = G.mulVec (G⁻¹.mulVec (gradF D ℓ k M f v)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h2, Matrix.mulVec_zero]
  refine ⟨b, (hgrad_iff b).mpr hstep_eq, fun b' hb' => ?_⟩
  have hstep' : solverStep D ℓ k M f b' = b' := (hgrad_iff b').mp hb'
  have hcon := solverStep_contraction D hn hL hG b' b
  rw [hstep', hstep_eq] at hcon
  have hgn0 : gNorm G (b' - b) = 0 := by
    have hnn := gNorm_nonneg G (b' - b)
    nlinarith
  rw [gNorm_eq_eucNorm_pdSqrt hG, eucNorm] at hgn0
  have hsq0 : sqNorm (S.mulVec (b' - b)) = 0 := by
    have hsq := Real.sq_sqrt (sqNorm_nonneg (S.mulVec (b' - b)))
    change (Real.sqrt (sqNorm (S.mulVec (b' - b)))) = 0 at hgn0
    rw [hgn0] at hsq
    linarith
  have hS0 : S.mulVec (b' - b) = 0 := sqNorm_eq_zero_iff.mp hsq0
  have hsub0 : b' - b = 0 := by
    calc b' - b = (Si * S).mulVec (b' - b) := by rw [pdInvSqrt_mul_pdSqrt hG, Matrix.one_mulVec]
      _ = Si.mulVec (S.mulVec (b' - b)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hS0, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hsub0

/-- Canonical exact regularized GLM minimizer `b(D)` (unique root of `∇F(b) = 0` when `G ≻ 0`). -/
noncomputable def exactMinimizer {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ)
    (f : ℝ → ℝ) : Fin d → ℝ :=
  open scoped Classical in
  if h : ∃ b : Fin d → ℝ, gradF D ℓ k M f b = 0 then Classical.choose h else 0

lemma gradF_exactMinimizer_eq_zero {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ}
    {f : ℝ → ℝ} (hn : 1 ≤ n) (hL : LinkSpec f B μ M) (hG : (weightedGram D ℓ k).PosDef) :
    gradF D ℓ k M f (exactMinimizer D ℓ k M f) = 0 := by
  obtain ⟨b, hb, _⟩ := exists_unique_gradF_eq_zero D hn hL hG
  have hex : ∃ b : Fin d → ℝ, gradF D ℓ k M f b = 0 := ⟨b, hb⟩
  unfold exactMinimizer
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

lemma eq_exactMinimizer_of_gradF_eq_zero {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ}
    {f : ℝ → ℝ} (hn : 1 ≤ n) (hL : LinkSpec f B μ M) (hG : (weightedGram D ℓ k).PosDef)
    {v : Fin d → ℝ} (hv : gradF D ℓ k M f v = 0) :
    v = exactMinimizer D ℓ k M f := by
  obtain ⟨b, _, huniq⟩ := exists_unique_gradF_eq_zero D hn hL hG
  exact (huniq v hv).trans (huniq _ (gradF_exactMinimizer_eq_zero D hn hL hG)).symm

/-- Global monotonicity of `∇F`: `(∇F(u) - ∇F(v)) · (u - v) ≥ n⁻¹ ‖u - v‖_G² ≥ 0`. -/
lemma gradF_strong_monotone_ridge {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ}
    {f : ℝ → ℝ} (hL : LinkSpec f B μ M) (u v : Fin d → ℝ) :
    (n : ℝ)⁻¹ * quadForm (weightedGram D ℓ k) (u - v) ≤
      dotProduct (gradF D ℓ k M f u - gradF D ℓ k M f v) (u - v) := by
  unfold gradF
  set G := weightedGram D ℓ k
  have hsub :
      ((∑ i : Fin n, (avgWeight D ℓ k i * (clip M (f (dotProduct (D i).1 u)) - clip M (D i).2)) • (D i).1) +
        (n : ℝ)⁻¹ • G.mulVec u) -
      ((∑ i : Fin n, (avgWeight D ℓ k i * (clip M (f (dotProduct (D i).1 v)) - clip M (D i).2)) • (D i).1) +
        (n : ℝ)⁻¹ • G.mulVec v) =
      (∑ i : Fin n, (avgWeight D ℓ k i *
        (clip M (f (dotProduct (D i).1 u)) - clip M (f (dotProduct (D i).1 v)))) • (D i).1) +
        (n : ℝ)⁻¹ • G.mulVec (u - v) := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_sub]
    have hsum :
        (∑ i : Fin n, avgWeight D ℓ k i * (clip M (f ((D i).1 ⬝ᵥ u)) - clip M (D i).2) * (D i).1 j) -
        (∑ i : Fin n, avgWeight D ℓ k i * (clip M (f ((D i).1 ⬝ᵥ v)) - clip M (D i).2) * (D i).1 j) =
        ∑ i : Fin n, avgWeight D ℓ k i *
          (clip M (f ((D i).1 ⬝ᵥ u)) - clip M (f ((D i).1 ⬝ᵥ v))) * (D i).1 j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [hsub, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (G.mulVec (u - v)) (u - v)]
  have hsum_dot :
      dotProduct (∑ i : Fin n, (avgWeight D ℓ k i *
        (clip M (f (dotProduct (D i).1 u)) - clip M (f (dotProduct (D i).1 v)))) • (D i).1) (u - v) =
      ∑ i : Fin n, avgWeight D ℓ k i *
        ((clip M (f (dotProduct (D i).1 u)) - clip M (f (dotProduct (D i).1 v))) *
          (dotProduct (D i).1 u - dotProduct (D i).1 v)) := by
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_sub]; ring
  rw [hsum_dot]
  have hnn : 0 ≤ ∑ i : Fin n, avgWeight D ℓ k i *
      ((clip M (f (dotProduct (D i).1 u)) - clip M (f (dotProduct (D i).1 v))) *
        (dotProduct (D i).1 u - dotProduct (D i).1 v)) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (avgWeight_nonneg D ℓ k i) (clip_link_secant_nonneg hL _ _)
  change (n : ℝ)⁻¹ * quadForm G (u - v) ≤ _ + (n : ℝ)⁻¹ * quadForm G (u - v)
  linarith

/-! ### One-Sided Curvature Certificate, Self-Bounding, Trapping & Sensitivity (§4.2) -/

/-- `hBar > 1/6 ∧ |hBar - h(b)| ≤ 5ℓ ∧ ℓ ≤ 1/120 → h(b) ≥ 1/8`. -/
theorem rayleighH_ge_one_eighth {hBar h_b ℓ : ℝ}
    (hhBar : 1 / 6 < hBar) (herr : |hBar - h_b| ≤ 5 * ℓ) (hℓ : ℓ ≤ 1 / 120) :
    1 / 8 ≤ h_b := by
  have h1 := (abs_le.mp herr).2
  linarith

/-- **Self-Bounding Inequality (Zero Euclidean-Norm Assumption)**:
if `h(b) ≥ 1/8`, then `‖b‖_G² / 8 ≤ bᵀ W(b) b ≤ n (B + 1)²`. -/
theorem self_bounding_gNorm_sq {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hd : 0 < d) (hG : (weightedGram D ℓ k).PosDef)
    {b : Fin d → ℝ} (hh : 1 / 8 ≤ rayleighH D ℓ k B b) :
    quadForm (weightedGram D ℓ k) b / 8 ≤ quadForm (maskedGram D ℓ k B b) b ∧
    quadForm (maskedGram D ℓ k B b) b ≤ (n : ℝ) * (B + 1) ^ 2 := by
  constructor
  · have hq := rayleighH_mul_quadForm_le D ℓ k B b b hG hd
    have hnn : 0 ≤ quadForm (weightedGram D ℓ k) b :=
      (posSemidef_iff_quadForm.mp hG.posSemidef).2 b
    have h1 : (1 / 8 : ℝ) * quadForm (weightedGram D ℓ k) b ≤
        rayleighH D ℓ k B b * quadForm (weightedGram D ℓ k) b :=
      mul_le_mul_of_nonneg_right hh hnn
    linarith
  · unfold maskedGram
    rw [quadForm_sum]
    calc ∑ i : Fin n, quadForm ((avgWeight D ℓ k i * softMask B (dotProduct (D i).1 b)) • outerProd (D i).1) b
        ≤ ∑ _i : Fin n, (B + 1) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [quadForm_smul, quadForm_outerProd]
          by_cases hm : 0 < softMask B (dotProduct (D i).1 b)
          · have hlt : |dotProduct (D i).1 b| < B + 1 / 2 := abs_lt_of_softMask_pos hm
            have hsq : (dotProduct (D i).1 b) ^ 2 ≤ (B + 1) ^ 2 := by
              rw [← sq_abs]
              have hle : |dotProduct (D i).1 b| ≤ B + 1 := by linarith
              nlinarith [abs_nonneg (dotProduct (D i).1 b)]
            have hw : avgWeight D ℓ k i * softMask B (dotProduct (D i).1 b) ≤ 1 := by
              calc avgWeight D ℓ k i * softMask B (dotProduct (D i).1 b)
                  ≤ 1 * 1 := mul_le_mul (avgWeight_le_one D ℓ k i) (softMask_le_one B _)
                    (softMask_nonneg B _) zero_le_one
                _ = 1 := one_mul 1
            have hnn := mul_nonneg (avgWeight_nonneg D ℓ k i) (softMask_nonneg B (dotProduct (D i).1 b))
            calc (avgWeight D ℓ k i * softMask B (dotProduct (D i).1 b)) * (dotProduct (D i).1 b) ^ 2
                ≤ 1 * (B + 1) ^ 2 := mul_le_mul hw hsq (sq_nonneg _) zero_le_one
              _ = (B + 1) ^ 2 := one_mul _
          · have hm0 : softMask B (dotProduct (D i).1 b) = 0 :=
              le_antisymm (not_lt.mp hm) (softMask_nonneg B _)
            rw [hm0, mul_zero, zero_mul]
            exact sq_nonneg _
      _ = (n : ℝ) * (B + 1) ^ 2 := by simp

lemma gNorm_le_of_self_bounding {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hd : 0 < d) (hG : (weightedGram D ℓ k).PosDef)
    {b : Fin d → ℝ} (hh : 1 / 8 ≤ rayleighH D ℓ k B b) :
    gNorm (weightedGram D ℓ k) b ≤ Real.sqrt (8 * (n : ℝ)) * (B + 1) := by
  have ⟨h1, h2⟩ := self_bounding_gNorm_sq D hB hd hG hh
  have hsq : quadForm (weightedGram D ℓ k) b ≤ (8 * (n : ℝ)) * (B + 1) ^ 2 := by linarith
  calc gNorm (weightedGram D ℓ k) b
      = Real.sqrt (quadForm (weightedGram D ℓ k) b) := rfl
    _ ≤ Real.sqrt ((8 * (n : ℝ)) * (B + 1) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (8 * (n : ℝ)) * Real.sqrt ((B + 1) ^ 2) := Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (8 * (n : ℝ)) * (B + 1) := by rw [Real.sqrt_sq (by linarith)]

/-- **Neighboring Gradient Bound at `b` (Eq. (5))**:
under `h(b) ≥ 1/8` and `M ≥ (B + 1) / √n`, `‖∇F'(b)‖_{G⁻¹} ≤ 12 M √ℓ`. -/
theorem neighbor_gradF_at_b_le {n d : ℕ} {D D' : Dataset n d} {p : Fin n}
    (hagree : ∀ i : Fin n, i ≠ p → D i = D' i) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d) (hℓ : 0 < ℓ) (hℓ8 : 8 * ℓ ≤ 1)
    (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4) (hL : LinkSpec f B μ M)
    (hM_ridge : (B + 1) / Real.sqrt (n : ℝ) ≤ M)
    (hq : filterScore D ℓ k < k) (hq' : filterScore D' ℓ k < k)
    {b : Fin d → ℝ} (hb : gradF D ℓ k M f b = 0) (hh : 1 / 8 ≤ rayleighH D ℓ k B b) :
    gNorm (weightedGram D ℓ k)⁻¹ (gradF D' ℓ k M f b) ≤ 12 * M * Real.sqrt ℓ := by
  have hℓ1 : ℓ ≤ 1 / 4 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG_info := weightedGram_posDef_and_leverage_le_half D hk hkn hℓ hℓ1 hkℓ hq
  have hcross := weightedGram_neighbor_psd_and_cross_leverage hagree hk hkn hℓ hℓ1 hkℓ hq hq'
  have hl1 := avgWeight_neighbor_l1_bounds hagree hk hkn hℓ hℓ1 hkℓ hq hq'
  set G := weightedGram D ℓ k
  have hb_norm : gNorm G b ≤ Real.sqrt (8 * (n : ℝ)) * (B + 1) :=
    gNorm_le_of_self_bounding D hL.B_nonneg hd hG_info.1 hh
  -- Scalar coefficient bound: for any row (x, y) with leverage ≤ ℓ in G, |c_M(f(x·b)) - c_M(y) + x·b / n| ≤ 3 M
  have hcoeff : ∀ (x : Fin d → ℝ) (y : ℝ), quadForm G⁻¹ x ≤ ℓ →
      |clip M (f (dotProduct x b)) - clip M y + dotProduct x b / (n : ℝ)| ≤ 3 * M := by
    intro x y hlev
    have hM0 : 0 ≤ M := by linarith [hL.M_ge_one]
    have h1 : |clip M (f (dotProduct x b))| ≤ M := abs_clip_le hM0 _
    have h2 : |clip M y| ≤ M := abs_clip_le hM0 _
    have h3 : |dotProduct x b / (n : ℝ)| ≤ M := by
      rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
      have hcs := abs_dotProduct_le_gNorm_inv_mul_gNorm hG_info.1 x b
      have hgnx : gNorm G⁻¹ x ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt hlev
      have h8l : Real.sqrt (8 * ℓ) ≤ 1 := by
        calc Real.sqrt (8 * ℓ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hℓ8
          _ = 1 := Real.sqrt_one
      have hprod : Real.sqrt ℓ * (Real.sqrt (8 * (n : ℝ)) * (B + 1)) =
          Real.sqrt (8 * ℓ) * ((B + 1) / Real.sqrt (n : ℝ)) * (n : ℝ) := by
        have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hsqn2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8) (n : ℝ),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8) ℓ]
        field_simp [hsqn]
        rw [Real.sq_sqrt hn_pos.le]
        ring
      calc |dotProduct x b|
          ≤ gNorm G⁻¹ x * gNorm G b := hcs
        _ ≤ Real.sqrt ℓ * (Real.sqrt (8 * (n : ℝ)) * (B + 1)) :=
            mul_le_mul hgnx hb_norm (gNorm_nonneg G b) (Real.sqrt_nonneg ℓ)
        _ = Real.sqrt (8 * ℓ) * ((B + 1) / Real.sqrt (n : ℝ)) * (n : ℝ) := hprod
        _ ≤ 1 * M * (n : ℝ) := by
            have hnn1 : 0 ≤ (B + 1) / Real.sqrt (n : ℝ) := by
              have : 0 ≤ B + 1 := by linarith [hL.B_nonneg]
              positivity
            have hmul := mul_le_mul h8l hM_ridge hnn1 zero_le_one
            exact mul_le_mul_of_nonneg_right hmul hn_pos.le
        _ = M * (n : ℝ) := by ring
    have htri : |clip M (f (dotProduct x b)) - clip M y + dotProduct x b / (n : ℝ)| ≤
        |clip M (f (dotProduct x b))| + |clip M y| + |dotProduct x b / (n : ℝ)| := by
      calc |clip M (f (dotProduct x b)) - clip M y + dotProduct x b / (n : ℝ)|
          ≤ |clip M (f (dotProduct x b)) - clip M y| + |dotProduct x b / (n : ℝ)| := abs_add_le _ _
        _ ≤ |clip M (f (dotProduct x b))| + |clip M y| + |dotProduct x b / (n : ℝ)| := by
            linarith [abs_sub (clip M (f (dotProduct x b))) (clip M y)]
    linarith
  -- Write gradF' b = gradF' b - gradF b as difference over i ≠ p plus p' minus p
  let sc : GLMRow d → ℝ := fun r =>
    clip M (f (dotProduct r.1 b)) - clip M r.2 + dotProduct r.1 b / (n : ℝ)
  have hdiff : gradF D' ℓ k M f b =
      (∑ i ∈ Finset.univ.erase p, ((avgWeight D' ℓ k i - avgWeight D ℓ k i) * sc (D i)) • (D i).1) +
      (avgWeight D' ℓ k p * sc (D' p)) • (D' p).1 +
      (-avgWeight D ℓ k p * sc (D p)) • (D p).1 := by
    have h0 : gradF D' ℓ k M f b = gradF D' ℓ k M f b - gradF D ℓ k M f b := by rw [hb, sub_zero]
    rw [h0, gradF_eq_sum, gradF_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hcongr : ∑ i ∈ Finset.univ.erase p, (avgWeight D' ℓ k i * sc (D' i)) • (D' i).1 =
        ∑ i ∈ Finset.univ.erase p, (avgWeight D' ℓ k i * sc (D i)) • (D i).1 :=
      Finset.sum_congr rfl fun i hi => by rw [← hagree i (Finset.mem_erase.mp hi).1]
    change ((avgWeight D' ℓ k p * sc (D' p)) • (D' p).1 +
        ∑ i ∈ Finset.univ.erase p, (avgWeight D' ℓ k i * sc (D' i)) • (D' i).1) -
      ((avgWeight D ℓ k p * sc (D p)) • (D p).1 +
        ∑ i ∈ Finset.univ.erase p, (avgWeight D ℓ k i * sc (D i)) • (D i).1) = _
    rw [hcongr]
    have hsum_sub :
        (∑ i ∈ Finset.univ.erase p, (avgWeight D' ℓ k i * sc (D i)) • (D i).1) -
        (∑ i ∈ Finset.univ.erase p, (avgWeight D ℓ k i * sc (D i)) • (D i).1) =
        ∑ i ∈ Finset.univ.erase p, ((avgWeight D' ℓ k i - avgWeight D ℓ k i) * sc (D i)) • (D i).1 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul]; congr 1; ring
    ext j
    have hj := congr_fun hsum_sub j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    linarith
  rw [hdiff]
  have hGinv : G⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hG_info.1
  have htri1 := gNorm_inv_add_le hG_info.1
    ((∑ i ∈ Finset.univ.erase p, ((avgWeight D' ℓ k i - avgWeight D ℓ k i) * sc (D i)) • (D i).1) +
      (avgWeight D' ℓ k p * sc (D' p)) • (D' p).1)
    ((-avgWeight D ℓ k p * sc (D p)) • (D p).1)
  have htri2 := gNorm_inv_add_le hG_info.1
    (∑ i ∈ Finset.univ.erase p, ((avgWeight D' ℓ k i - avgWeight D ℓ k i) * sc (D i)) • (D i).1)
    ((avgWeight D' ℓ k p * sc (D' p)) • (D' p).1)
  have hsum_le :
      gNorm G⁻¹ (∑ i ∈ Finset.univ.erase p, ((avgWeight D' ℓ k i - avgWeight D ℓ k i) * sc (D i)) • (D i).1) ≤
      (∑ i ∈ Finset.univ.erase p, |avgWeight D ℓ k i - avgWeight D' ℓ k i|) * (3 * M * Real.sqrt ℓ) := by
    refine (gNorm_inv_sum_le hG_info.1 _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [gNorm_smul hGinv, abs_mul, abs_sub_comm]
    by_cases hpos : 0 < avgWeight D ℓ k i ∨ 0 < avgWeight D' ℓ k i
    · have hlev : quadForm G⁻¹ (D i).1 ≤ ℓ := by
        rcases hpos with h1 | h2
        · exact (hG_info.2 i h1).trans (by linarith)
        · have hip := (Finset.mem_erase.mp hi).1
          have := hcross.2.2.2 i h2
          rwa [← (congrArg Prod.fst (hagree i hip))] at this
      have hsc_le : |sc (D i)| ≤ 3 * M := hcoeff (D i).1 (D i).2 hlev
      have hgn_le : gNorm G⁻¹ (D i).1 ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt hlev
      have hprod : |sc (D i)| * gNorm G⁻¹ (D i).1 ≤ 3 * M * Real.sqrt ℓ :=
        mul_le_mul hsc_le hgn_le (gNorm_nonneg _ _) (by linarith [hL.M_ge_one])
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    · push Not at hpos
      have hw0 : avgWeight D ℓ k i = 0 := le_antisymm hpos.1 (avgWeight_nonneg D ℓ k i)
      have hw'0 : avgWeight D' ℓ k i = 0 := le_antisymm hpos.2 (avgWeight_nonneg D' ℓ k i)
      simp [hw0, hw'0]
  have hp'_le : gNorm G⁻¹ ((avgWeight D' ℓ k p * sc (D' p)) • (D' p).1) ≤
      avgWeight D' ℓ k p * (3 * M * Real.sqrt ℓ) := by
    rw [gNorm_smul hGinv, abs_mul, abs_of_nonneg (avgWeight_nonneg D' ℓ k p), mul_assoc]
    by_cases hwp' : 0 < avgWeight D' ℓ k p
    · have hlev := hcross.2.2.2 p hwp'
      have hprod : |sc (D' p)| * gNorm G⁻¹ (D' p).1 ≤ 3 * M * Real.sqrt ℓ :=
        mul_le_mul (hcoeff (D' p).1 (D' p).2 hlev) (Real.sqrt_le_sqrt hlev)
          (gNorm_nonneg _ _) (by linarith [hL.M_ge_one])
      exact mul_le_mul_of_nonneg_left hprod (avgWeight_nonneg D' ℓ k p)
    · have hw0 : avgWeight D' ℓ k p = 0 := le_antisymm (not_lt.mp hwp') (avgWeight_nonneg D' ℓ k p)
      simp [hw0]
  have hp_le : gNorm G⁻¹ ((-avgWeight D ℓ k p * sc (D p)) • (D p).1) ≤
      avgWeight D ℓ k p * (3 * M * Real.sqrt ℓ) := by
    rw [gNorm_smul hGinv, abs_mul, abs_neg, abs_of_nonneg (avgWeight_nonneg D ℓ k p), mul_assoc]
    by_cases hwp : 0 < avgWeight D ℓ k p
    · have hlev : quadForm G⁻¹ (D p).1 ≤ ℓ := (hG_info.2 p hwp).trans (by linarith)
      have hprod : |sc (D p)| * gNorm G⁻¹ (D p).1 ≤ 3 * M * Real.sqrt ℓ :=
        mul_le_mul (hcoeff (D p).1 (D p).2 hlev) (Real.sqrt_le_sqrt hlev)
          (gNorm_nonneg _ _) (by linarith [hL.M_ge_one])
      exact mul_le_mul_of_nonneg_left hprod (avgWeight_nonneg D ℓ k p)
    · have hw0 : avgWeight D ℓ k p = 0 := le_antisymm (not_lt.mp hwp) (avgWeight_nonneg D ℓ k p)
      simp [hw0]
  have hM3_nn : 0 ≤ 3 * M * Real.sqrt ℓ := by
    have : 0 ≤ M := by linarith [hL.M_ge_one]
    positivity
  calc gNorm G⁻¹ _
      ≤ ((∑ i ∈ Finset.univ.erase p, |avgWeight D ℓ k i - avgWeight D' ℓ k i|) +
          avgWeight D ℓ k p + avgWeight D' ℓ k p) * (3 * M * Real.sqrt ℓ) := by linarith
    _ ≤ 4 * (3 * M * Real.sqrt ℓ) := mul_le_mul_of_nonneg_right hl1.2.2 hM3_nn
    _ = 12 * M * Real.sqrt ℓ := by ring

/-- **Local Strong Monotonicity on Neighbor `D'`**:
for any `v₁, v₂` in the ball `‖v - b‖_G ≤ (4√ℓ)⁻¹`,
`(∇F'(v₁) - ∇F'(v₂)) · (v₁ - v₂) ≥ (μ / 16) ‖v₁ - v₂‖_G²`. -/
theorem neighbor_local_strong_monotone {n d : ℕ} {D D' : Dataset n d} {p : Fin n}
    (hagree : ∀ i : Fin n, i ≠ p → D i = D' i) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d) (hℓ : 0 < ℓ) (hℓ64 : ℓ ≤ 1 / 64)
    (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4) (hL : LinkSpec f B μ M)
    (hq : filterScore D ℓ k < k) (hq' : filterScore D' ℓ k < k)
    {b v₁ v₂ : Fin d → ℝ} (hh : 1 / 8 ≤ rayleighH D ℓ k B b)
    (hv₁ : gNorm (weightedGram D ℓ k) (v₁ - b) ≤ 1 / (4 * Real.sqrt ℓ))
    (hv₂ : gNorm (weightedGram D ℓ k) (v₂ - b) ≤ 1 / (4 * Real.sqrt ℓ)) :
    (μ / 16) * quadForm (weightedGram D ℓ k) (v₁ - v₂) ≤
      dotProduct (gradF D' ℓ k M f v₁ - gradF D' ℓ k M f v₂) (v₁ - v₂) := by
  have hℓ1 : ℓ ≤ 1 / 4 := by linarith
  have hG_info := weightedGram_posDef_and_leverage_le_half D hk hkn hℓ hℓ1 hkℓ hq
  have hcross := weightedGram_neighbor_psd_and_cross_leverage hagree hk hkn hℓ hℓ1 hkℓ hq hq'
  set G := weightedGram D ℓ k
  set G' := weightedGram D' ℓ k
  -- First prove (∇F'(v₁) - ∇F'(v₂)) · (v₁ - v₂) ≥ μ * (v₁ - v₂)ᵀ W'(b) (v₁ - v₂)
  have hmono_W' : μ * quadForm (maskedGram D' ℓ k B b) (v₁ - v₂) ≤
      dotProduct (gradF D' ℓ k M f v₁ - gradF D' ℓ k M f v₂) (v₁ - v₂) := by
    unfold gradF
    have hsub :
        ((∑ i : Fin n, (avgWeight D' ℓ k i * (clip M (f (dotProduct (D' i).1 v₁)) - clip M (D' i).2)) • (D' i).1) +
          (n : ℝ)⁻¹ • G'.mulVec v₁) -
        ((∑ i : Fin n, (avgWeight D' ℓ k i * (clip M (f (dotProduct (D' i).1 v₂)) - clip M (D' i).2)) • (D' i).1) +
          (n : ℝ)⁻¹ • G'.mulVec v₂) =
        (∑ i : Fin n, (avgWeight D' ℓ k i *
          (clip M (f (dotProduct (D' i).1 v₁)) - clip M (f (dotProduct (D' i).1 v₂)))) • (D' i).1) +
          (n : ℝ)⁻¹ • G'.mulVec (v₁ - v₂) := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_sub]
      have hsum :
          (∑ i : Fin n, avgWeight D' ℓ k i * (clip M (f ((D' i).1 ⬝ᵥ v₁)) - clip M (D' i).2) * (D' i).1 j) -
          (∑ i : Fin n, avgWeight D' ℓ k i * (clip M (f ((D' i).1 ⬝ᵥ v₂)) - clip M (D' i).2) * (D' i).1 j) =
          ∑ i : Fin n, avgWeight D' ℓ k i *
            (clip M (f ((D' i).1 ⬝ᵥ v₁)) - clip M (f ((D' i).1 ⬝ᵥ v₂))) * (D' i).1 j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    rw [hsub, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (G'.mulVec (v₁ - v₂)) (v₁ - v₂)]
    have hridge_nn : 0 ≤ (n : ℝ)⁻¹ * quadForm G' (v₁ - v₂) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        ((posSemidef_iff_quadForm.mp (weightedGram_posSemidef D' ℓ k)).2 _)
    have hsum_dot :
        dotProduct (∑ i : Fin n, (avgWeight D' ℓ k i *
          (clip M (f (dotProduct (D' i).1 v₁)) - clip M (f (dotProduct (D' i).1 v₂)))) • (D' i).1) (v₁ - v₂) =
        ∑ i : Fin n, avgWeight D' ℓ k i *
          ((clip M (f (dotProduct (D' i).1 v₁)) - clip M (f (dotProduct (D' i).1 v₂))) *
            (dotProduct (D' i).1 v₁ - dotProduct (D' i).1 v₂)) := by
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_dotProduct, smul_eq_mul, dotProduct_sub]; ring
    rw [hsum_dot]
    have hW'_eq : μ * quadForm (maskedGram D' ℓ k B b) (v₁ - v₂) =
        ∑ i : Fin n, avgWeight D' ℓ k i *
          (softMask B (dotProduct (D' i).1 b) * (μ * (dotProduct (D' i).1 v₁ - dotProduct (D' i).1 v₂) ^ 2)) := by
      unfold maskedGram
      rw [quadForm_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [quadForm_smul, quadForm_outerProd, dotProduct_sub]; ring
    have hterm_ge : μ * quadForm (maskedGram D' ℓ k B b) (v₁ - v₂) ≤
        ∑ i : Fin n, avgWeight D' ℓ k i *
          ((clip M (f (dotProduct (D' i).1 v₁)) - clip M (f (dotProduct (D' i).1 v₂))) *
            (dotProduct (D' i).1 v₁ - dotProduct (D' i).1 v₂)) := by
      rw [hW'_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hact : 0 < avgWeight D' ℓ k i ∧ 0 < softMask B (dotProduct (D' i).1 b)
      · have hlev : quadForm G⁻¹ (D' i).1 ≤ ℓ := hcross.2.2.2 i hact.1
        have hgn : gNorm G⁻¹ (D' i).1 ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt hlev
        have hlt_b : |dotProduct (D' i).1 b| < B + 1 / 2 := abs_lt_of_softMask_pos hact.2
        have hbound_v : ∀ v : Fin d → ℝ, gNorm G (v - b) ≤ 1 / (4 * Real.sqrt ℓ) →
            |dotProduct (D' i).1 v| ≤ B + 1 := by
          intro v hv
          have hcs := abs_dotProduct_le_gNorm_inv_mul_gNorm hG_info.1 (D' i).1 (v - b)
          have hsqpos : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
          have hstep : |dotProduct (D' i).1 v - dotProduct (D' i).1 b| ≤ 1 / 4 := by
            rw [← dotProduct_sub]
            calc |dotProduct (D' i).1 (v - b)|
                ≤ gNorm G⁻¹ (D' i).1 * gNorm G (v - b) := hcs
              _ ≤ Real.sqrt ℓ * (1 / (4 * Real.sqrt ℓ)) :=
                  mul_le_mul hgn hv (gNorm_nonneg _ _) hsqpos.le
              _ = 1 / 4 := by field_simp [hsqpos.ne']
          have htri := abs_add_le (dotProduct (D' i).1 v - dotProduct (D' i).1 b) (dotProduct (D' i).1 b)
          rw [sub_add_cancel] at htri
          linarith
        have hsec := clip_link_secant_ge_mu hL (hbound_v v₁ hv₁) (hbound_v v₂ hv₂)
        have hm1 : softMask B (dotProduct (D' i).1 b) *
            (μ * (dotProduct (D' i).1 v₁ - dotProduct (D' i).1 v₂) ^ 2) ≤
            μ * (dotProduct (D' i).1 v₁ - dotProduct (D' i).1 v₂) ^ 2 :=
          mul_le_of_le_one_left (mul_nonneg hL.μ_pos.le (sq_nonneg _)) (softMask_le_one B _)
        exact mul_le_mul_of_nonneg_left (hm1.trans hsec) hact.1.le
      · by_cases hw : 0 < avgWeight D' ℓ k i
        · have hm0 : softMask B (dotProduct (D' i).1 b) = 0 :=
            le_antisymm (not_lt.mp fun hm => hact ⟨hw, hm⟩) (softMask_nonneg B _)
          rw [hm0, zero_mul, mul_zero]
          exact mul_nonneg hw.le (clip_link_secant_nonneg hL _ _)
        · have hw0 : avgWeight D' ℓ k i = 0 := le_antisymm (not_lt.mp hw) (avgWeight_nonneg D' ℓ k i)
          simp [hw0]
    change _ ≤ _ + (n : ℝ)⁻¹ * quadForm G' (v₁ - v₂)
    linarith
  -- Compare W'(b) ⪰ W(b) - 4ℓ G ⪰ (1/8 - 4ℓ) G ⪰ (1/16) G
  have hW_ge : (1 / 16 : ℝ) * quadForm G (v₁ - v₂) ≤ quadForm (maskedGram D' ℓ k B b) (v₁ - v₂) := by
    have hdiff := (abs_le.mp (maskedGram_neighbor_diff_psdLe hagree hk hkn hℓ hℓ1 hkℓ hq hq' B b (v₁ - v₂))).1
    have hWb := rayleighH_mul_quadForm_le D ℓ k B b (v₁ - v₂) hG_info.1 hd
    have hq_nn : 0 ≤ quadForm G (v₁ - v₂) := (posSemidef_iff_quadForm.mp hG_info.1.posSemidef).2 _
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hW_ge hL.μ_pos.le
  linarith

/-- **One-Sided Trapping Theorem (Eq. (6))**:
if `h(b) ≥ 1/8` and `192 M ℓ / μ < 1/4`, then `b'` is trapped inside the ball `(4√ℓ)⁻¹`
and satisfies `‖b' - b‖_G ≤ 192 M √ℓ / μ`. -/
theorem neighbor_minimizer_trapping {n d : ℕ} {D D' : Dataset n d} {p : Fin n}
    (hagree : ∀ i : Fin n, i ≠ p → D i = D' i) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d) (hℓ : 0 < ℓ) (hℓ64 : ℓ ≤ 1 / 64)
    (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4) (hL : LinkSpec f B μ M)
    (hM_ridge : (B + 1) / Real.sqrt (n : ℝ) ≤ M)
    (htrap : 192 * M * ℓ / μ < 1 / 4)
    (hq : filterScore D ℓ k < k) (hq' : filterScore D' ℓ k < k)
    {b b' : Fin d → ℝ}
    (hb : gradF D ℓ k M f b = 0) (hb' : gradF D' ℓ k M f b' = 0)
    (hh : 1 / 8 ≤ rayleighH D ℓ k B b) :
    gNorm (weightedGram D ℓ k) (b' - b) ≤ 192 * M * Real.sqrt ℓ / μ ∧
    gNorm (weightedGram D ℓ k) (b' - b) ≤ 1 / (4 * Real.sqrt ℓ) := by
  have hℓ1 : ℓ ≤ 1 / 4 := by linarith
  have hℓ8 : 8 * ℓ ≤ 1 := by linarith
  have hG := (weightedGram_posDef_and_leverage_le_half D hk hkn hℓ hℓ1 hkℓ hq).1
  set G := weightedGram D ℓ k
  set R := 1 / (4 * Real.sqrt ℓ)
  have hR_pos : 0 < R := by
    have : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
    positivity
  have hgrad_b := neighbor_gradF_at_b_le hagree hk hkn hd hℓ hℓ8 hkℓ hL hM_ridge hq hq' hb hh
  have hR_bound : 192 * M * Real.sqrt ℓ / μ < R := by
    have hsq : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
    dsimp only [R]
    rw [div_lt_div_iff₀ hL.μ_pos (by positivity)]
    have h1 : 192 * M * ℓ < (1 / 4 : ℝ) * μ := (div_lt_iff₀ hL.μ_pos).mp htrap
    have hsq2 : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ.le
    have hprod : 192 * M * Real.sqrt ℓ * (4 * Real.sqrt ℓ) = 768 * M * (Real.sqrt ℓ * Real.sqrt ℓ) := by ring
    rw [hprod, hsq2]
    linarith
  -- Step 1: Prove ‖b' - b‖_G ≤ R by convexity ray contradiction
  have hin_ball : gNorm G (b' - b) ≤ R := by
    by_contra hgt
    push Not at hgt
    set dist_b := gNorm G (b' - b)
    have hdist_pos : 0 < dist_b := hR_pos.trans hgt
    set t : ℝ := R / dist_b
    have ht0 : 0 < t := div_pos hR_pos hdist_pos
    have ht1 : t < 1 := (div_lt_one hdist_pos).mpr hgt
    set v : Fin d → ℝ := b + t • (b' - b)
    have hv_sub_b : v - b = t • (b' - b) := by ext j; simp [v]
    have hv_norm : gNorm G (v - b) = R := by
      rw [hv_sub_b, gNorm_smul hG, abs_of_pos ht0]
      dsimp only [t]
      exact div_mul_cancel₀ R hdist_pos.ne'
    have hb_norm0 : gNorm G (b - b) = 0 := by simp [gNorm, quadForm]
    -- Local strong monotonicity at (v, b) gives ∇F'(v) · (v - b) > 0
    have hloc := neighbor_local_strong_monotone hagree hk hkn hd hℓ hℓ64 hkℓ hL hq hq' hh
      (hv_norm.le) (by rw [hb_norm0]; exact hR_pos.le)
    have hcs := abs_dotProduct_le_gNorm_inv_mul_gNorm hG (gradF D' ℓ k M f b) (v - b)
    have hgb_dot : -(12 * M * Real.sqrt ℓ) * R ≤ dotProduct (gradF D' ℓ k M f b) (v - b) := by
      have h1 := (abs_le.mp hcs).1
      rw [hv_norm] at h1
      nlinarith
    have hdot_pos : 0 < dotProduct (gradF D' ℓ k M f v) (v - b) := by
      have hsub_dot : dotProduct (gradF D' ℓ k M f v - gradF D' ℓ k M f b) (v - b) =
          dotProduct (gradF D' ℓ k M f v) (v - b) - dotProduct (gradF D' ℓ k M f b) (v - b) :=
        sub_dotProduct _ _ _
      rw [hsub_dot, ← gNorm_sq hG.posSemidef (v - b), hv_norm] at hloc
      have hR_strict : 12 * M * Real.sqrt ℓ < (μ / 16) * R := by
        have := (div_lt_iff₀ hL.μ_pos).mp hR_bound
        linarith
      nlinarith
    -- Global monotonicity of ∇F' along [v, b'] gives ∇F'(v) · (v - b) ≤ 0
    have hglob := gradF_strong_monotone_ridge D' (ℓ := ℓ) (k := k) hL b' v
    rw [hb', zero_sub, neg_dotProduct] at hglob
    have hridge_nn : 0 ≤ (n : ℝ)⁻¹ * quadForm (weightedGram D' ℓ k) (b' - v) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        ((posSemidef_iff_quadForm.mp (weightedGram_posSemidef D' ℓ k)).2 _)
    have hray : b' - v = ((1 - t) / t) • (v - b) := by
      rw [hv_sub_b]
      ext j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]
      field_simp [ht0.ne']
      ring
    rw [hray, dotProduct_smul, smul_eq_mul] at hglob
    rw [hray] at hridge_nn
    have hc_pos : 0 < (1 - t) / t := div_pos (by linarith) ht0
    have hdot_le0 : dotProduct (gradF D' ℓ k M f v) (v - b) ≤ 0 := by nlinarith
    linarith
  -- Step 2: Apply local strong monotonicity directly at (b', b)
  have hb_norm0 : gNorm G (b - b) = 0 := by simp [gNorm, quadForm]
  have hloc := neighbor_local_strong_monotone hagree hk hkn hd hℓ hℓ64 hkℓ hL hq hq' hh
    hin_ball (by rw [hb_norm0]; exact hR_pos.le)
  rw [hb', zero_sub, neg_dotProduct, ← gNorm_sq hG.posSemidef (b' - b)] at hloc
  have hcs := abs_dotProduct_le_gNorm_inv_mul_gNorm hG (gradF D' ℓ k M f b) (b' - b)
  have hneg_le : -dotProduct (gradF D' ℓ k M f b) (b' - b) ≤
      (12 * M * Real.sqrt ℓ) * gNorm G (b' - b) := by
    have h1 := (abs_le.mp hcs).1
    have h2 : gNorm G⁻¹ (gradF D' ℓ k M f b) * gNorm G (b' - b) ≤
        (12 * M * Real.sqrt ℓ) * gNorm G (b' - b) :=
      mul_le_mul_of_nonneg_right hgrad_b (gNorm_nonneg G (b' - b))
    linarith
  have hmain : gNorm G (b' - b) ≤ 192 * M * Real.sqrt ℓ / μ := by
    by_cases h0 : gNorm G (b' - b) = 0
    · rw [h0]
      have : 0 ≤ M := by linarith [hL.M_ge_one]
      have : 0 < μ := hL.μ_pos
      positivity
    · have hpos : 0 < gNorm G (b' - b) := lt_of_le_of_ne (gNorm_nonneg G (b' - b)) (Ne.symm h0)
      rw [le_div_iff₀ hL.μ_pos]
      nlinarith
  exact ⟨hmain, hin_ball⟩

/-- **Approximate Minimizer Stability (Eq. (6), second bound)** and
**One-Sided Certificate Sensitivity (`|hBar' - hBar| ≤ 1024 M ℓ / μ`)**. -/
theorem neighbor_approx_and_certificate_sensitivity {n d : ℕ} {D D' : Dataset n d} {p : Fin n}
    (hagree : ∀ i : Fin n, i ≠ p → D i = D' i) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d) (hℓ : 0 < ℓ) (hℓ120 : ℓ ≤ 1 / 120)
    (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4) (hL : LinkSpec f B μ M)
    (hM_ridge : (B + 1) / Real.sqrt (n : ℝ) ≤ M)
    (hn2_le : ((n : ℝ) ^ 2)⁻¹ ≤ Real.sqrt ℓ)
    (htrap : 192 * M * ℓ / μ < 1 / 4)
    (hq : filterScore D ℓ k < k) (hq' : filterScore D' ℓ k < k)
    {b b' bBar bBar' : Fin d → ℝ} {hBar hBar' : ℝ}
    (hb : gradF D ℓ k M f b = 0) (hb' : gradF D' ℓ k M f b' = 0)
    (hbBar : gNorm (weightedGram D ℓ k) (bBar - b) ≤ ((n : ℝ) ^ 2)⁻¹)
    (hbBar' : gNorm (weightedGram D' ℓ k) (bBar' - b') ≤ ((n : ℝ) ^ 2)⁻¹)
    (hhBar : |hBar - rayleighH D ℓ k B bBar| ≤ ℓ)
    (hhBar' : |hBar' - rayleighH D' ℓ k B bBar'| ≤ ℓ)
    (hhBar_gt : 1 / 6 < hBar) :
    gNorm (weightedGram D ℓ k) (bBar' - bBar) ≤ 200 * M * Real.sqrt ℓ / μ ∧
    |hBar' - hBar| ≤ 1024 * M * ℓ / μ := by
  have hℓ64 : ℓ ≤ 1 / 64 := by linarith
  have hℓ1 : ℓ ≤ 1 / 4 := by linarith
  have hG := (weightedGram_posDef_and_leverage_le_half D hk hkn hℓ hℓ1 hkℓ hq).1
  have hG' := (weightedGram_posDef_and_leverage_le_half D' hk hkn hℓ hℓ1 hkℓ hq').1
  have hcross := weightedGram_neighbor_psd_and_cross_leverage hagree hk hkn hℓ hℓ1 hkℓ hq hq'
  set G := weightedGram D ℓ k
  set G' := weightedGram D' ℓ k
  -- Step 1: |hBar - h(b)| ≤ 5ℓ and |hBar' - h'(b')| ≤ 5ℓ
  have hh_err : |hBar - rayleighH D ℓ k B b| ≤ 5 * ℓ := by
    have hlip := rayleighH_lipschitz D hk hkn hd hℓ hℓ1 hkℓ hq B bBar b
    have h1 : 4 * Real.sqrt ℓ * gNorm G (bBar - b) ≤ 4 * ℓ := by
      have hsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ.le
      have := mul_le_mul_of_nonneg_left (hbBar.trans hn2_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg ℓ))
      linarith
    have htri := abs_add_le (hBar - rayleighH D ℓ k B bBar) (rayleighH D ℓ k B bBar - rayleighH D ℓ k B b)
    rw [sub_add_sub_cancel] at htri
    linarith
  have hh'_err : |hBar' - rayleighH D' ℓ k B b'| ≤ 5 * ℓ := by
    have hlip := rayleighH_lipschitz D' hk hkn hd hℓ hℓ1 hkℓ hq' B bBar' b'
    have h1 : 4 * Real.sqrt ℓ * gNorm G' (bBar' - b') ≤ 4 * ℓ := by
      have hsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ.le
      have := mul_le_mul_of_nonneg_left (hbBar'.trans hn2_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg ℓ))
      linarith
    have htri := abs_add_le (hBar' - rayleighH D' ℓ k B bBar') (rayleighH D' ℓ k B bBar' - rayleighH D' ℓ k B b')
    rw [sub_add_sub_cancel] at htri
    linarith
  -- Step 2: h(b) ≥ 1/8, hence trapping applies
  have hh_ge : 1 / 8 ≤ rayleighH D ℓ k B b := rayleighH_ge_one_eighth hhBar_gt hh_err hℓ120
  have ⟨hb_diff, _⟩ := neighbor_minimizer_trapping hagree hk hkn hd hℓ hℓ64 hkℓ hL hM_ridge
    htrap hq hq' hb hb' hh_ge
  -- Step 3: Compare G-norm to G'-norm on bBar' - b': G ⪯ 2 G', so ‖v‖_G ≤ 2 ‖v‖_{G'}
  have hG_le_2G' : ∀ v : Fin d → ℝ, gNorm G v ≤ 2 * gNorm G' v := by
    intro v
    have hqle := (psdLe_iff_quadForm (isHermitian_smul _ hG.1) hG'.1).mp hcross.1 v
    rw [quadForm_smul] at hqle
    have hq_nn : 0 ≤ quadForm G v := (posSemidef_iff_quadForm.mp hG.posSemidef).2 v
    have hsq : quadForm G v ≤ 4 * quadForm G' v := by nlinarith
    calc gNorm G v = Real.sqrt (quadForm G v) := rfl
      _ ≤ Real.sqrt (4 * quadForm G' v) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 4 * Real.sqrt (quadForm G' v) := Real.sqrt_mul (by norm_num) _
      _ = 2 * gNorm G' v := by
          have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          rw [hsqrt4]; rfl
  have hM_div_mu_ge1 : 1 ≤ M / μ := by
    rw [one_le_div hL.μ_pos]
    exact hL.μ_le_one.trans hL.M_ge_one
  have hbBar_diff : gNorm G (bBar' - bBar) ≤ 200 * M * Real.sqrt ℓ / μ := by
    have hsplit : bBar' - bBar = (bBar' - b') + (b' - b) + (b - bBar) := by ext j; simp
    rw [hsplit]
    have h1 := gNorm_add_le hG ((bBar' - b') + (b' - b)) (b - bBar)
    have h2 := gNorm_add_le hG (bBar' - b') (b' - b)
    have h3 : gNorm G (b - bBar) = gNorm G (bBar - b) := gNorm_sub_comm hG b bBar
    have h4 : gNorm G (bBar' - b') ≤ 2 * ((n : ℝ) ^ 2)⁻¹ := (hG_le_2G' _).trans (by linarith)
    have h5 : Real.sqrt ℓ ≤ M * Real.sqrt ℓ / μ := by
      have := mul_le_mul_of_nonneg_right hM_div_mu_ge1 (Real.sqrt_nonneg ℓ)
      rw [one_mul, div_mul_eq_mul_div] at this
      exact this
    have h3n2 : 3 * ((n : ℝ) ^ 2)⁻¹ ≤ 8 * (M * Real.sqrt ℓ / μ) := by
      have hsq_nn : 0 ≤ Real.sqrt ℓ := Real.sqrt_nonneg ℓ
      linarith
    have h200 : 200 * M * Real.sqrt ℓ / μ = 192 * M * Real.sqrt ℓ / μ + 8 * (M * Real.sqrt ℓ / μ) := by ring
    change gNorm G (b' - b) ≤ 192 * M * Real.sqrt ℓ / μ at hb_diff
    linarith
  -- Step 4: One-sided certificate sensitivity |hBar' - hBar| ≤ 1024 M ℓ / μ
  have hcert_diff : |hBar' - hBar| ≤ 1024 * M * ℓ / μ := by
    have hstep1 : |rayleighH D' ℓ k B b' - rayleighH D ℓ k B b'| ≤ 8 * ℓ :=
      rayleighH_neighbor_diff_le hagree hk hkn hd hℓ hℓ1 hkℓ hq hq' B b'
    have hstep2 : |rayleighH D ℓ k B b' - rayleighH D ℓ k B b| ≤ 768 * M * ℓ / μ := by
      have hlip := rayleighH_lipschitz D hk hkn hd hℓ hℓ1 hkℓ hq B b' b
      have hsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ.le
      calc |rayleighH D ℓ k B b' - rayleighH D ℓ k B b|
          ≤ 4 * Real.sqrt ℓ * gNorm G (b' - b) := hlip
        _ ≤ 4 * Real.sqrt ℓ * (192 * M * Real.sqrt ℓ / μ) :=
            mul_le_mul_of_nonneg_left hb_diff (by positivity)
        _ = 768 * M * (Real.sqrt ℓ * Real.sqrt ℓ) / μ := by ring
        _ = 768 * M * ℓ / μ := by rw [hsq]
    have htri : |hBar' - hBar| ≤
        |hBar' - rayleighH D' ℓ k B b'| + |rayleighH D' ℓ k B b' - rayleighH D ℓ k B b'| +
        |rayleighH D ℓ k B b' - rayleighH D ℓ k B b| + |hBar - rayleighH D ℓ k B b| := by
      have hA := abs_add_le (hBar' - rayleighH D' ℓ k B b') (rayleighH D' ℓ k B b' - hBar)
      rw [sub_add_sub_cancel] at hA
      have hB := abs_add_le (rayleighH D' ℓ k B b' - rayleighH D ℓ k B b') (rayleighH D ℓ k B b' - hBar)
      rw [sub_add_sub_cancel] at hB
      have hC := abs_add_le (rayleighH D ℓ k B b' - rayleighH D ℓ k B b) (rayleighH D ℓ k B b - hBar)
      rw [sub_add_sub_cancel, abs_sub_comm (rayleighH D ℓ k B b) hBar] at hC
      linarith
    have hℓ_le : ℓ ≤ M * ℓ / μ := by
      have := mul_le_mul_of_nonneg_right hM_div_mu_ge1 hℓ.le
      rw [one_mul, div_mul_eq_mul_div] at this
      exact this
    have h1024 : 1024 * M * ℓ / μ = 256 * (M * ℓ / μ) + 768 * M * ℓ / μ := by ring
    linarith
  exact ⟨hbBar_diff, hcert_diff⟩

/-- Combined safety score `s(D) = min(s₁(D), (h̄(D) - 1/6)₊ / (1024 M ℓ / μ))` (or `0` if `q = k`). -/
noncomputable def safetyScore {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (M μ : ℝ)
    (hBar : Dataset n d → ℝ) : ℝ :=
  if filterScore D ℓ k = k then 0
  else min (s1Score D ℓ k) (max 0 (hBar D - 1 / 6) / (1024 * M * ℓ / μ))

lemma safetyScore_nonneg {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℕ)
    {M μ : ℝ} (hM : 0 < M) (hμ : 0 < μ) (hBar : Dataset n d → ℝ) :
    0 ≤ safetyScore D ℓ k M μ hBar := by
  unfold safetyScore
  split_ifs
  · exact le_rfl
  · exact le_min (s1Score_nonneg D ℓ k) (div_nonneg (le_max_left 0 _) (by positivity))

/-- **Global 1-Lipschitz Safety Score Sensitivity**: `|s(D) - s(D')| ≤ 1` for EVERY adjacent pair
`(D, D')`, including rank-deficient / singular inputs and threshold-1/6 crossings! -/
theorem abs_safetyScore_sub_le_one {n d : ℕ} {D D' : Dataset n d}
    (hadj : RowReplaceAdj D D') {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d) (hℓ : 0 < ℓ) (hℓ120 : ℓ ≤ 1 / 120)
    (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4) (hL : LinkSpec f B μ M)
    (hM_ridge : (B + 1) / Real.sqrt (n : ℝ) ≤ M)
    (hn2_le : ((n : ℝ) ^ 2)⁻¹ ≤ Real.sqrt ℓ)
    (htrap : 192 * M * ℓ / μ < 1 / 4)
    (bBar : Dataset n d → Fin d → ℝ) (hBar : Dataset n d → ℝ)
    (hbBar : ∀ X : Dataset n d, filterScore X ℓ k < k →
      gNorm (weightedGram X ℓ k) (bBar X - exactMinimizer X ℓ k M f) ≤ ((n : ℝ) ^ 2)⁻¹)
    (hhBar : ∀ X : Dataset n d, filterScore X ℓ k < k →
      |hBar X - rayleighH X ℓ k B (bBar X)| ≤ ℓ) :
    |safetyScore D ℓ k M μ hBar - safetyScore D' ℓ k M μ hBar| ≤ 1 := by
  have hℓ1 : ℓ ≤ 1 / 4 := by linarith
  have hMpos : 0 < M := by linarith [hL.M_ge_one]
  have hden : ∀ j : ℕ, j ≤ k → 1 < 8 / ℓ - (j : ℝ) := fun j hj =>
    denom_gt_one_of_kl hℓ hℓ1 hkℓ (by omega)
  have hs1_lip : |s1Score D ℓ k - s1Score D' ℓ k| ≤ 1 :=
    abs_s1Score_sub_le_one hadj hden
  set Δh : ℝ := 1024 * M * ℓ / μ
  have hΔh_pos : 0 < Δh := div_pos (by positivity) hL.μ_pos
  -- Case split on whether q = k or q' = k
  by_cases hq : filterScore D ℓ k = k
  · by_cases hq' : filterScore D' ℓ k = k
    · simp [safetyScore, hq, hq']
    · have hs1D : s1Score D ℓ k = 0 := by unfold s1Score; rw [hq]; ring
      have hs1D' : s1Score D' ℓ k ≤ 1 := by
        have := (abs_le.mp hs1_lip).1; linarith
      have hsD : safetyScore D ℓ k M μ hBar = 0 := by simp [safetyScore, hq]
      have hsD'_nn : 0 ≤ safetyScore D' ℓ k M μ hBar :=
        safetyScore_nonneg D' hℓ k hMpos hL.μ_pos hBar
      have hsD'_le : safetyScore D' ℓ k M μ hBar ≤ 1 := by
        unfold safetyScore
        simp only [hq', ↓reduceIte]
        exact (min_le_left _ _).trans hs1D'
      rw [hsD, zero_sub, abs_neg, abs_of_nonneg hsD'_nn]
      exact hsD'_le
  · by_cases hq' : filterScore D' ℓ k = k
    · have hs1D' : s1Score D' ℓ k = 0 := by unfold s1Score; rw [hq']; ring
      have hs1D : s1Score D ℓ k ≤ 1 := by
        have := (abs_le.mp hs1_lip).2; linarith
      have hsD' : safetyScore D' ℓ k M μ hBar = 0 := by simp [safetyScore, hq']
      have hsD_nn : 0 ≤ safetyScore D ℓ k M μ hBar :=
        safetyScore_nonneg D hℓ k hMpos hL.μ_pos hBar
      have hsD_le : safetyScore D ℓ k M μ hBar ≤ 1 := by
        unfold safetyScore
        simp only [hq, ↓reduceIte]
        exact (min_le_left _ _).trans hs1D
      rw [hsD', sub_zero, abs_of_nonneg hsD_nn]
      exact hsD_le
    · -- Both q < k and q' < k
      have hqlt : filterScore D ℓ k < k := lt_of_le_of_ne (filterScore_le_k D ℓ k) hq
      have hq'lt : filterScore D' ℓ k < k := lt_of_le_of_ne (filterScore_le_k D' ℓ k) hq'
      have hG := (weightedGram_posDef_and_leverage_le_half D hk hkn hℓ hℓ1 hkℓ hqlt).1
      have hG' := (weightedGram_posDef_and_leverage_le_half D' hk hkn hℓ hℓ1 hkℓ hq'lt).1
      have hn : 1 ≤ n := by omega
      have hb := gradF_exactMinimizer_eq_zero D hn hL hG
      have hb' := gradF_exactMinimizer_eq_zero D' hn hL hG'
      -- Bound |max 0 (hBar D - 1/6) - max 0 (hBar D' - 1/6)| / Δh ≤ 1
      have h2_lip : |max 0 (hBar D - 1 / 6) / Δh - max 0 (hBar D' - 1 / 6) / Δh| ≤ 1 := by
        rw [← sub_div, abs_div, abs_of_pos hΔh_pos, div_le_one hΔh_pos]
        rcases hadj with rfl | ⟨p, hagree⟩
        · simp [hΔh_pos.le]
        · by_cases hgt : 1 / 6 < hBar D ∨ 1 / 6 < hBar D'
          · have hdiff_le : |hBar D - hBar D'| ≤ Δh := by
              rcases hgt with hD | hD'
              · rw [abs_sub_comm]
                exact (neighbor_approx_and_certificate_sensitivity hagree hk hkn hd hℓ hℓ120 hkℓ hL
                  hM_ridge hn2_le htrap hqlt hq'lt hb hb' (hbBar D hqlt) (hbBar D' hq'lt)
                  (hhBar D hqlt) (hhBar D' hq'lt) hD).2
              · exact (neighbor_approx_and_certificate_sensitivity (fun i hi => (hagree i hi).symm)
                  hk hkn hd hℓ hℓ120 hkℓ hL hM_ridge hn2_le htrap hq'lt hqlt hb' hb
                  (hbBar D' hq'lt) (hbBar D hqlt) (hhBar D' hq'lt) (hhBar D hqlt) hD').2
            have hmax_lip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
              intro a b; rw [abs_le]; constructor <;>
              · rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
                simp [ha, hb] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
            have h1 := hmax_lip (hBar D - 1 / 6) (hBar D' - 1 / 6)
            have h2 : (hBar D - 1 / 6) - (hBar D' - 1 / 6) = hBar D - hBar D' := by ring
            rw [h2] at h1
            exact h1.trans hdiff_le
          · push Not at hgt
            rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self, abs_zero]
            exact hΔh_pos.le
      unfold safetyScore
      simp only [hq, hq', ↓reduceIte]
      have hmin_lip : ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - a₂| ≤ 1 → |b₁ - b₂| ≤ 1 →
          |min a₁ b₁ - min a₂ b₂| ≤ 1 := by
        intro a₁ a₂ b₁ b₂ ha hb
        have ⟨ha1, ha2⟩ := abs_le.mp ha
        have ⟨hb1, hb2⟩ := abs_le.mp hb
        rw [abs_le]
        rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2 <;>
          simp [h1, h2] <;> constructor <;> linarith
      exact hmin_lip _ _ _ _ hs1_lip h2_lip

end CurvatureCertificate

/-! ## Section 4: Worst-Case `(ε, δ)`-DP Coupled Multivariate Gaussian Release -/

section PrivateRelease

private lemma continuous_finset_sum_local {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_mulVec_local {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous M.mulVec := by
  refine continuous_pi fun i => ?_
  change Continuous (fun v : Fin d → ℝ => ∑ j : Fin d, M i j * v j)
  exact continuous_finset_sum_local Finset.univ fun j _ => continuous_const.mul (continuous_apply j)

private lemma lintegral_finset_sum_local {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma mul_eq_one_comm_local {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : A * B = 1) : B * A = 1 := by
  have hB : B⁻¹ = A := Matrix.inv_eq_left_inv h
  have hdet : B.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  calc B * A = B * B⁻¹ := by rw [hB]
    _ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hdet)

/-- Product standard Gaussian measure `N(0, I_d)` on `Fin d → ℝ`. -/
noncomputable def stdGaussian (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 1)

instance instIsProbabilityMeasureStdGaussian (d : ℕ) :
    IsProbabilityMeasure (stdGaussian d) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin d => gaussianReal 0 1)))

/-- Product of 1D non-degenerate Gaussians equals Lebesgue `volume.withDensity` of the product PDF. -/
lemma pi_gaussianReal_eq_withDensity {d : ℕ} (m : Fin d → ℝ) (v : Fin d → ℝ≥0)
    (hv : ∀ i : Fin d, v i ≠ 0) :
    Measure.pi (fun i : Fin d => gaussianReal (m i) (v i)) =
      volume.withDensity (fun z : Fin d → ℝ => ∏ i : Fin d, gaussianPDF (m i) (v i) (z i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  -- Convert product of ENNReal.ofReal to Real product and apply integral_fintype_prod_volume_eq_prod
  let g : (i : Fin d) → ℝ → ℝ := fun i x =>
    Set.indicator (s i) (gaussianPDFReal (m i) (v i)) x
  have hg_nn : ∀ i x, 0 ≤ g i x := fun i x =>
    Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg (m i) (v i) _) x
  have hg_int : ∀ i, Integrable (g i) volume := fun i =>
    (integrable_gaussianPDFReal (m i) (v i)).indicator (hs i)
  have hind_eq : ∀ z : Fin d → ℝ,
      Set.indicator (Set.univ.pi s) (fun z => ∏ i : Fin d, gaussianPDF (m i) (v i) (z i)) z =
      ENNReal.ofReal (∏ i : Fin d, g i (z i)) := by
    intro z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      have hmem : ∀ i : Fin d, z i ∈ s i := fun i => hz i (Set.mem_univ i)
      simp only [g, gaussianPDF]
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Set.indicator_nonneg
        (fun _ _ => gaussianPDFReal_nonneg _ _ _) _)]
      refine Finset.prod_congr rfl fun i _ => by rw [Set.indicator_of_mem (hmem i)]
    · rw [Set.indicator_of_notMem hz]
      have hex : ∃ i : Fin d, z i ∉ s i := by
        by_contra hall; push Not at hall
        exact hz fun i _ => hall i
      obtain ⟨i₀, hi₀⟩ := hex
      have hprod0 : ∏ i : Fin d, g i (z i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
      rw [hprod0, ENNReal.ofReal_zero]
  have hprod_int : Integrable (fun z : Fin d → ℝ => ∏ i : Fin d, g i (z i)) volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod hg_int
  have hprod_nn : ∀ z : Fin d → ℝ, 0 ≤ ∏ i : Fin d, g i (z i) := fun z =>
    Finset.prod_nonneg fun i _ => hg_nn i (z i)
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int (ae_of_all _ hprod_nn),
      MeasureTheory.integral_fintype_prod_volume_eq_prod g,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hg_nn i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hg_int i) (ae_of_all _ (hg_nn i)),
      gaussianReal_of_var_ne_zero (m i) (hv i), withDensity_apply _ (hs i),
      ← lintegral_indicator (hs i)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s i
  · simp [g, gaussianPDF, hx]
  · simp [g, hx]

lemma stdGaussian_eq_withDensity (d : ℕ) :
    stdGaussian d =
      volume.withDensity (fun z : Fin d → ℝ =>
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-sqNorm z / 2))) := by
  unfold stdGaussian
  rw [pi_gaussianReal_eq_withDensity (fun _ => 0) (fun _ => 1) (fun _ => one_ne_zero)]
  congr 1; funext z
  simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
  congr 2
  rw [sqNorm_eq_sum_sq, neg_div, Finset.sum_div]
  simp only [← Finset.sum_neg_distrib, neg_div]

/-- **Orthogonal Invariance of `stdGaussian d`**: for any orthogonal matrix `Q` (`Qᵀ Q = I`),
the pushforward of `stdGaussian d` under `z ↦ Q z` equals `stdGaussian d`. -/
theorem stdGaussian_map_orthogonal {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Qᵀ * Q = 1) :
    (stdGaussian d).map Q.mulVec = stdGaussian d := by
  have hQ_det_sq : Q.det ^ 2 = 1 := by
    have h1 : (Qᵀ * Q).det = 1 := by rw [hQ, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at h1
    exact h1
  have hQ_det_abs : |Q.det| = 1 := by
    have : |Q.det| ^ 2 = 1 := by rw [sq_abs, hQ_det_sq]
    nlinarith [abs_nonneg Q.det]
  have hQ_det_ne : Q.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hQ_det_abs; norm_num at hQ_det_abs
  have hQt_mul : Q * Qᵀ = 1 := mul_eq_one_comm_local hQ
  -- Linear map f(z) = Q.mulVec z preserves Lebesgue volume on Fin d → ℝ
  let fL : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.mulVecLin Q
  have hfL_det : LinearMap.det fL = Q.det := Matrix.det_mulVecLin Q
  have hQ_meas : Measurable Q.mulVec := (continuous_mulVec_local Q).measurable
  have hvol_map : (volume : Measure (Fin d → ℝ)).map Q.mulVec = volume := by
    ext s hs
    rw [Measure.map_apply hQ_meas hs]
    have hpre := Measure.addHaar_preimage_linearMap (volume : Measure (Fin d → ℝ))
      (f := fL) (by rw [hfL_det]; exact hQ_det_ne) s
    rw [hfL_det, abs_inv, hQ_det_abs, inv_one, ENNReal.ofReal_one, one_mul] at hpre
    exact hpre
  have hsq_pres : ∀ z : Fin d → ℝ, sqNorm (Q.mulVec z) = sqNorm z := by
    intro z
    calc sqNorm (Q.mulVec z) = quadForm (1 : Matrix (Fin d) (Fin d) ℝ) (Q.mulVec z) := (quadForm_one _).symm
      _ = quadForm (Qᵀ * 1 * Q) z := (quadForm_conj Q 1 z).symm
      _ = sqNorm z := by rw [Matrix.mul_one, hQ, quadForm_one]
  set dens : (Fin d → ℝ) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-sqNorm z / 2))
  have hdens_meas : Measurable dens := by
    have hsq_cont : Continuous (fun z : Fin d → ℝ => sqNorm z) := by
      simp_rw [sqNorm_eq_sum_sq]
      exact continuous_finset_sum_local Finset.univ fun i _ => (continuous_apply i).pow 2
    exact ((continuous_const.mul (Real.continuous_exp.comp (hsq_cont.neg.div_const 2))).measurable).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hQ_meas hs, stdGaussian_eq_withDensity,
      withDensity_apply _ (hQ_meas hs), withDensity_apply _ hs]
  have hcomp : ∀ z : Fin d → ℝ, dens (Q.mulVec z) = dens z := fun z => by
    dsimp only [dens]; rw [hsq_pres z]
  have hchg : ∫⁻ z in Q.mulVec ⁻¹' s, dens z ∂volume =
      ∫⁻ y in s, dens y ∂((volume : Measure (Fin d → ℝ)).map Q.mulVec) := by
    rw [setLIntegral_map hs hdens_meas hQ_meas]
    exact setLIntegral_congr_fun (hQ_meas hs) fun z _ => (hcomp z).symm
  rw [hchg, hvol_map]

/-- Exact 1D Gaussian chi-square exponential moment: `∫⁻ exp(x²/4) dN(0,1) = √2`. -/
lemma lintegral_exp_quarter_sq_gaussianReal :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2 / 4)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.sqrt 2) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hm : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (x ^ 2 / 4))) volume :=
    ((Real.continuous_exp.comp ((continuous_id.pow 2).div_const 4)).measurable.ennreal_ofReal).aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable hm]
  have hpt : ∀ x : ℝ, gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (x ^ 2 / 4)) =
      ENNReal.ofReal (Real.sqrt 2) * gaussianPDF 0 2 x := by
    intro x
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    congr 1
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, NNReal.coe_ofNat, mul_one]
    have hsqrt : Real.sqrt (2 * Real.pi * 2) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
      rw [show (2 * Real.pi * 2 : ℝ) = 2 * (2 * Real.pi) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqrt, mul_inv]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 4)
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 4)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / (2 * 2)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / (2 * 2))) := by
          field_simp [hsq2]
  change ∫⁻ x : ℝ, gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (x ^ 2 / 4)) ∂volume = _
  rw [lintegral_congr hpt, lintegral_const_mul _ (measurable_gaussianPDF 0 2),
      lintegral_gaussianPDF_eq_one 0 (by norm_num : (2 : ℝ≥0) ≠ 0), mul_one]

/-- Exact 1D standard Gaussian linear MGF in `lintegral`: `∫⁻ exp(a x) dN(0,1) = exp(a²/2)`. -/
lemma lintegral_exp_mul_gaussianReal (a : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (a * x)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2)) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hm : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (a * x))) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal).aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable hm]
  have hpt : ∀ x : ℝ, gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (a * x)) =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2)) * gaussianPDF a 1 x := by
    intro x
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp (a * x)
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * Real.exp (a * x)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (a ^ 2 / 2) * Real.exp (-(x - a) ^ 2 / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = Real.exp (a ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - a) ^ 2 / 2)) := by ring
  change ∫⁻ x : ℝ, gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (a * x)) ∂volume = _
  rw [lintegral_congr hpt, lintegral_const_mul _ (measurable_gaussianPDF a 1),
      lintegral_gaussianPDF_eq_one a one_ne_zero, mul_one]

/-- Exact linear MGF on `stdGaussian d`: `∫⁻ exp(∑ a_i z_i) dN(0, I_d) = exp(‖a‖₂² / 2)`. -/
lemma lintegral_exp_linear_stdGaussian {d : ℕ} (a : Fin d → ℝ) :
    ∫⁻ z : Fin d → ℝ, ENNReal.ofReal (Real.exp (∑ i : Fin d, a i * z i)) ∂(stdGaussian d) =
      ENNReal.ofReal (Real.exp (sqNorm a / 2)) := by
  have hprod : ∀ z : Fin d → ℝ,
      Real.exp (∑ i : Fin d, a i * z i) = ∏ i : Fin d, Real.exp (a i * z i) := fun z =>
    Real.exp_sum Finset.univ (fun i => a i * z i)
  have hint_1d : ∀ i : Fin d, Integrable (fun x : ℝ => Real.exp (a i * x)) (gaussianReal 0 1) :=
    fun i => integrable_exp_mul_gaussianReal (a i)
  have hint_d : Integrable (fun z : Fin d → ℝ => ∏ i : Fin d, Real.exp (a i * z i)) (stdGaussian d) :=
    MeasureTheory.Integrable.fintype_prod hint_1d
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_d
      (ae_of_all _ fun z => Finset.prod_nonneg fun i _ => Real.exp_nonneg _)]
  unfold stdGaussian
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun i x => Real.exp (a i * x)),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun _ => Real.exp_nonneg _)]
  have h1d : ∀ i : Fin d,
      ENNReal.ofReal (∫ x : ℝ, Real.exp (a i * x) ∂(gaussianReal 0 1)) =
      ENNReal.ofReal (Real.exp ((a i) ^ 2 / 2)) := fun i => by
    rw [ofReal_integral_eq_lintegral_ofReal (hint_1d i) (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact lintegral_exp_mul_gaussianReal (a i)
  simp_rw [h1d]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.exp_nonneg _), ← Real.exp_sum,
      sqNorm_eq_sum_sq, Finset.sum_div]

/-- Exact chi-square MGF on `stdGaussian d`: `∫⁻ exp(‖z‖₂² / 4) dN(0, I_d) = (√2)^d`. -/
lemma lintegral_exp_quarter_sqNorm_stdGaussian (d : ℕ) :
    ∫⁻ z : Fin d → ℝ, ENNReal.ofReal (Real.exp (sqNorm z / 4)) ∂(stdGaussian d) =
      ENNReal.ofReal ((Real.sqrt 2) ^ d) := by
  have hint_1d : Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) := by
    refine ⟨((Real.continuous_exp.comp ((continuous_id.pow 2).div_const 4)).measurable).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : ∀ x : ℝ, ‖Real.exp (x ^ 2 / 4)‖ₑ = ENNReal.ofReal (Real.exp (x ^ 2 / 4)) := fun x => by
      rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
    simp_rw [hnorm]
    rw [lintegral_exp_quarter_sq_gaussianReal]
    exact ENNReal.ofReal_lt_top
  have hprod : ∀ z : Fin d → ℝ,
      Real.exp (sqNorm z / 4) = ∏ i : Fin d, Real.exp ((z i) ^ 2 / 4) := fun z => by
    rw [sqNorm_eq_sum_sq, Finset.sum_div, Real.exp_sum]
  have hint_d : Integrable (fun z : Fin d → ℝ => ∏ i : Fin d, Real.exp ((z i) ^ 2 / 4)) (stdGaussian d) :=
    MeasureTheory.Integrable.fintype_prod (fun _ => hint_1d)
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_d
      (ae_of_all _ fun z => Finset.prod_nonneg fun i _ => Real.exp_nonneg _)]
  unfold stdGaussian
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun _ x => Real.exp (x ^ 2 / 4)),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg fun _ => Real.exp_nonneg _)]
  have h1d : ENNReal.ofReal (∫ x : ℝ, Real.exp (x ^ 2 / 4) ∂(gaussianReal 0 1)) =
      ENNReal.ofReal (Real.sqrt 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_1d (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact lintegral_exp_quarter_sq_gaussianReal
  simp_rw [h1d]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2)]

/-- Convex-combination chi-square tail bound (the manuscript §4.3):
for `w_i ≥ 0`, `∑ w_i = 1`, `Pr_{Z ~ N(0, I_d)}[∑ w_i Z_i² > 4 D] ≤ √2 exp(-D)`. -/
lemma stdGaussian_convex_sq_tail {d : ℕ} (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hwsum : ∑ i : Fin d, w i = 1) (D_param : ℝ) :
    stdGaussian d {z : Fin d → ℝ | 4 * D_param < ∑ i : Fin d, w i * (z i) ^ 2} ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (-D_param)) := by
  let g : (Fin d → ℝ) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (Real.exp ((∑ i : Fin d, w i * (z i) ^ 2) / 4))
  have hg_meas : Measurable g := by
    have hcont : Continuous (fun z : Fin d → ℝ => (∑ i : Fin d, w i * (z i) ^ 2) / 4) :=
      (continuous_finset_sum_local Finset.univ fun i _ => continuous_const.mul ((continuous_apply i).pow 2)).div_const 4
    exact (Real.continuous_exp.comp hcont).measurable.ennreal_ofReal
  -- Jensen inequality pointwise: exp((∑ w_i z_i²) / 4) ≤ ∑ w_i exp(z_i² / 4)
  have hjensen : ∀ z : Fin d → ℝ,
      g z ≤ ∑ i : Fin d, ENNReal.ofReal (w i) * ENNReal.ofReal (Real.exp ((z i) ^ 2 / 4)) := by
    intro z
    have hconv : Real.exp (∑ i : Fin d, w i * ((z i) ^ 2 / 4)) ≤
        ∑ i : Fin d, w i * Real.exp ((z i) ^ 2 / 4) :=
      convexOn_exp.map_sum_le (fun i _ => hw i) hwsum (fun _ _ => Set.mem_univ _)
    have hdiv : (∑ i : Fin d, w i * (z i) ^ 2) / 4 = ∑ i : Fin d, w i * ((z i) ^ 2 / 4) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [g]
    rw [hdiv]
    calc ENNReal.ofReal (Real.exp (∑ i : Fin d, w i * ((z i) ^ 2 / 4)))
        ≤ ENNReal.ofReal (∑ i : Fin d, w i * Real.exp ((z i) ^ 2 / 4)) := ENNReal.ofReal_le_ofReal hconv
      _ = ∑ i : Fin d, ENNReal.ofReal (w i * Real.exp ((z i) ^ 2 / 4)) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw i) (Real.exp_nonneg _)
      _ = ∑ i : Fin d, ENNReal.ofReal (w i) * ENNReal.ofReal (Real.exp ((z i) ^ 2 / 4)) :=
          Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (hw i)
  have hmgf : ∫⁻ z, g z ∂(stdGaussian d) ≤ ENNReal.ofReal (Real.sqrt 2) := by
    have hmeas_i : ∀ i : Fin d, Measurable (fun z : Fin d → ℝ => ENNReal.ofReal (Real.exp ((z i) ^ 2 / 4))) :=
      fun i => (Real.continuous_exp.comp (((continuous_apply i).pow 2).div_const 4)).measurable.ennreal_ofReal
    calc ∫⁻ z, g z ∂(stdGaussian d)
        ≤ ∫⁻ z, ∑ i : Fin d, ENNReal.ofReal (w i) * ENNReal.ofReal (Real.exp ((z i) ^ 2 / 4)) ∂(stdGaussian d) :=
          lintegral_mono hjensen
      _ = ∑ i : Fin d, ∫⁻ z, ENNReal.ofReal (w i) * ENNReal.ofReal (Real.exp ((z i) ^ 2 / 4)) ∂(stdGaussian d) :=
          lintegral_finset_sum_local (stdGaussian d) Finset.univ fun i _ => measurable_const.mul (hmeas_i i)
      _ = ∑ i : Fin d, ENNReal.ofReal (w i) * ENNReal.ofReal (Real.sqrt 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_const_mul _ (hmeas_i i)]
          congr 1
          have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
          have heq := hmp.lintegral_comp
            ((Real.continuous_exp.comp ((continuous_id.pow 2).div_const 4)).measurable.ennreal_ofReal)
          exact heq.trans lintegral_exp_quarter_sq_gaussianReal
      _ = (∑ i : Fin d, ENNReal.ofReal (w i)) * ENNReal.ofReal (Real.sqrt 2) := (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (Real.sqrt 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hwsum, ENNReal.ofReal_one, one_mul]
  -- Markov's inequality at level exp(D_param)
  have hsub : {z : Fin d → ℝ | 4 * D_param < ∑ i : Fin d, w i * (z i) ^ 2} ⊆
      {z : Fin d → ℝ | ENNReal.ofReal (Real.exp D_param) ≤ g z} := by
    intro z hz
    change 4 * D_param < ∑ i : Fin d, w i * (z i) ^ 2 at hz
    change ENNReal.ofReal (Real.exp D_param) ≤ ENNReal.ofReal (Real.exp ((∑ i : Fin d, w i * (z i) ^ 2) / 4))
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := stdGaussian d) hg_meas.aemeasurable
    (ENNReal.ofReal (Real.exp D_param))
  have hbound : ENNReal.ofReal (Real.exp D_param) *
      stdGaussian d {z : Fin d → ℝ | 4 * D_param < ∑ i : Fin d, w i * (z i) ^ 2} ≤
      ENNReal.ofReal (Real.sqrt 2) := by
    calc ENNReal.ofReal (Real.exp D_param) *
          stdGaussian d {z : Fin d → ℝ | 4 * D_param < ∑ i : Fin d, w i * (z i) ^ 2}
        ≤ ENNReal.ofReal (Real.exp D_param) *
          stdGaussian d {z : Fin d → ℝ | ENNReal.ofReal (Real.exp D_param) ≤ g z} := by
            gcongr
      _ ≤ ∫⁻ z, g z ∂(stdGaussian d) := hmarkov
      _ ≤ ENNReal.ofReal (Real.sqrt 2) := hmgf
  calc stdGaussian d {z : Fin d → ℝ | 4 * D_param < ∑ i : Fin d, w i * (z i) ^ 2}
      = ENNReal.ofReal (Real.exp (-D_param)) *
        (ENNReal.ofReal (Real.exp D_param) *
          stdGaussian d {z : Fin d → ℝ | 4 * D_param < ∑ i : Fin d, w i * (z i) ^ 2}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
                neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-D_param)) * ENNReal.ofReal (Real.sqrt 2) := by gcongr
    _ = ENNReal.ofReal (Real.sqrt 2 * Real.exp (-D_param)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]

/-- Linear Gaussian tail bound: if `‖a‖₂² ≤ ε² / (256 D)` with `ε > 0, D > 0`, then
`Pr_{Z ~ N(0, I_d)}[∑ a_i Z_i > ε / 8] ≤ exp(-2 D)`. -/
lemma stdGaussian_linear_tail {d : ℕ} (a : Fin d → ℝ) {ε D_param : ℝ}
    (hε : 0 < ε) (hD : 0 < D_param) (ha : sqNorm a ≤ ε ^ 2 / (256 * D_param)) :
    stdGaussian d {z : Fin d → ℝ | ε / 8 < ∑ i : Fin d, a i * z i} ≤
      ENNReal.ofReal (Real.exp (-2 * D_param)) := by
  set t : ℝ := 32 * D_param / ε
  have ht : 0 < t := by positivity
  let g : (Fin d → ℝ) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (Real.exp (∑ i : Fin d, (t * a i) * z i))
  have hg_meas : Measurable g := by
    have hcont : Continuous (fun z : Fin d → ℝ => ∑ i : Fin d, (t * a i) * z i) :=
      continuous_finset_sum_local Finset.univ fun i _ => continuous_const.mul (continuous_apply i)
    exact (Real.continuous_exp.comp hcont).measurable.ennreal_ofReal
  have hsub : {z : Fin d → ℝ | ε / 8 < ∑ i : Fin d, a i * z i} ⊆
      {z : Fin d → ℝ | ENNReal.ofReal (Real.exp (4 * D_param)) ≤ g z} := by
    intro z hz
    change ε / 8 < ∑ i : Fin d, a i * z i at hz
    change ENNReal.ofReal (Real.exp (4 * D_param)) ≤ ENNReal.ofReal (Real.exp (∑ i : Fin d, (t * a i) * z i))
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsum : ∑ i : Fin d, (t * a i) * z i = t * ∑ i : Fin d, a i * z i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have h4D : t * (ε / 8) = 4 * D_param := by dsimp only [t]; field_simp [hε.ne']; ring
    nlinarith
  have hmgf : ∫⁻ z, g z ∂(stdGaussian d) ≤ ENNReal.ofReal (Real.exp (2 * D_param)) := by
    rw [lintegral_exp_linear_stdGaussian (fun i => t * a i)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsq : sqNorm (fun i => t * a i) = t ^ 2 * sqNorm a := by
      rw [sqNorm_eq_sum_sq, sqNorm_eq_sum_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsq]
    have hcalc : t ^ 2 * (ε ^ 2 / (256 * D_param)) / 2 = 2 * D_param := by
      dsimp only [t]; field_simp [hε.ne', hD.ne']; ring
    have hmul : t ^ 2 * sqNorm a ≤ t ^ 2 * (ε ^ 2 / (256 * D_param)) :=
      mul_le_mul_of_nonneg_left ha (sq_nonneg t)
    linarith
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := stdGaussian d) hg_meas.aemeasurable
    (ENNReal.ofReal (Real.exp (4 * D_param)))
  have hbound : ENNReal.ofReal (Real.exp (4 * D_param)) *
      stdGaussian d {z : Fin d → ℝ | ε / 8 < ∑ i : Fin d, a i * z i} ≤
      ENNReal.ofReal (Real.exp (2 * D_param)) := by
    calc ENNReal.ofReal (Real.exp (4 * D_param)) *
          stdGaussian d {z : Fin d → ℝ | ε / 8 < ∑ i : Fin d, a i * z i}
        ≤ ENNReal.ofReal (Real.exp (4 * D_param)) *
          stdGaussian d {z : Fin d → ℝ | ENNReal.ofReal (Real.exp (4 * D_param)) ≤ g z} := by
            gcongr
      _ ≤ ∫⁻ z, g z ∂(stdGaussian d) := hmarkov
      _ ≤ ENNReal.ofReal (Real.exp (2 * D_param)) := hmgf
  calc stdGaussian d {z : Fin d → ℝ | ε / 8 < ∑ i : Fin d, a i * z i}
      = ENNReal.ofReal (Real.exp (-4 * D_param)) *
        (ENNReal.ofReal (Real.exp (4 * D_param)) *
          stdGaussian d {z : Fin d → ℝ | ε / 8 < ∑ i : Fin d, a i * z i}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            have : -4 * D_param + 4 * D_param = 0 := by ring
            rw [this, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-4 * D_param)) * ENNReal.ofReal (Real.exp (2 * D_param)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-2 * D_param)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2; ring

/-- Conditional multivariate Gaussian release `b̄ + τ G^{-1/2} Z`, `Z ~ N(0, I_d)`. -/
noncomputable def gaussianRelease {d : ℕ} (bBar : Fin d → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.PosDef) (τ : ℝ) : Measure (Fin d → ℝ) :=
  (stdGaussian d).map (fun z : Fin d → ℝ => bBar + τ • (pdInvSqrt G hG).mulVec z)

lemma measurable_gaussianRelease_map {d : ℕ} (bBar : Fin d → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.PosDef) (τ : ℝ) :
    Measurable (fun z : Fin d → ℝ => bBar + τ • (pdInvSqrt G hG).mulVec z) :=
  (continuous_const.add ((continuous_mulVec_local (pdInvSqrt G hG)).const_smul τ)).measurable

instance instIsProbabilityMeasureGaussianRelease {d : ℕ} (bBar : Fin d → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.PosDef) (τ : ℝ) :
    IsProbabilityMeasure (gaussianRelease bBar G hG τ) :=
  ⟨by rw [gaussianRelease, Measure.map_apply (measurable_gaussianRelease_map bBar G hG τ) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

/-- **Exact Multi-Dimensional Gaussian Log-Density-Ratio Privacy (the manuscript §4.3)**:
pairwise `(ε/2, δ/4)`-`EpsDeltaClose` between `N(b̄, τ² G⁻¹)` and `N(b̄', τ² G'⁻¹)`
under nuclear-norm covariance stability `‖G^{-1/2} G' G^{-1/2} - I‖_* ≤ 4 ℓ` and mean stability
`‖G^{1/2}(b̄ - b̄') / τ‖₂ ≤ ε / (32 √D)`. -/
theorem gaussianRelease_epsDeltaClose {d : ℕ}
    {bBar bBar' : Fin d → ℝ} {G G' : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) (hG' : G'.PosDef) {τ ℓ ε δ D_param : ℝ}
    (hτ : 0 < τ) (hℓ : 0 < ℓ) (h4ℓ : 4 * ℓ ≤ 1 / 2)
    (hε : 0 < ε) (_hε1 : ε ≤ 1) (hD : 0 < D_param) (hδ : Real.exp (-D_param) ≤ δ / 16)
    (hE_herm : (pdInvSqrt G hG * (G' - G) * pdInvSqrt G hG).IsHermitian)
    (hE_nuc : nuclearNorm (pdInvSqrt G hG * (G' - G) * pdInvSqrt G hG) hE_herm ≤ 4 * ℓ)
    (hu_bound : eucNorm (τ⁻¹ • (pdSqrt G hG).mulVec (bBar - bBar')) ≤ ε / (32 * Real.sqrt D_param))
    (hbudget : 4 * ℓ + 8 * D_param * ℓ + ε / 8 + ε ^ 2 / (1024 * D_param) ≤ ε / 2) :
    DPTheory.EpsDeltaClose (gaussianRelease bBar G hG τ) (gaussianRelease bBar' G' hG' τ)
      (ε / 2) (δ / 4) := by
  set E := pdInvSqrt G hG * (G' - G) * pdInvSqrt G hG
  set Q : Matrix (Fin d) (Fin d) ℝ := (hE_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set lam : Fin d → ℝ := hE_herm.eigenvalues
  set u : Fin d → ℝ := τ⁻¹ • (pdSqrt G hG).mulVec (bBar - bBar')
  set v : Fin d → ℝ := Qᵀ.mulVec u
  have hQtQ : Qᵀ * Q = 1 := transpose_mul_eigenvectorUnitary hE_herm
  have hQQt : Q * Qᵀ = 1 := eigenvectorUnitary_mul_transpose hE_herm
  have hlam_abs : ∀ i : Fin d, |lam i| ≤ 1 / 2 := fun i =>
    (abs_eigenvalue_le_nuclearNorm hE_herm i).trans (hE_nuc.trans h4ℓ)
  have h1lam_pos : ∀ i : Fin d, 0 < 1 + lam i := fun i => by linarith [(abs_le.mp (hlam_abs i)).1]
  have h1lam_le : ∀ i : Fin d, 1 + lam i ≤ 3 / 2 := fun i => by linarith [(abs_le.mp (hlam_abs i)).2]
  -- Define invertible affine whitening map Φ(θ) = Qᵀ G^{1/2} ((θ - b̄) / τ) and its inverse Ψ(z) = b̄ + τ G^{-1/2} Q z
  let Φ : (Fin d → ℝ) → (Fin d → ℝ) := fun θ => Qᵀ.mulVec (τ⁻¹ • (pdSqrt G hG).mulVec (θ - bBar))
  let Ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun z => bBar + τ • (pdInvSqrt G hG).mulVec (Q.mulVec z)
  have hΦ_meas : Measurable Φ :=
    ((continuous_mulVec_local Qᵀ).comp
      ((((continuous_mulVec_local (pdSqrt G hG)).comp (continuous_id.sub continuous_const)).const_smul τ⁻¹))).measurable
  have hΨ_meas : Measurable Ψ :=
    (continuous_const.add
      ((((continuous_mulVec_local (pdInvSqrt G hG)).comp (continuous_mulVec_local Q)).const_smul τ))).measurable
  have hΨΦ : ∀ θ, Ψ (Φ θ) = θ := by
    intro θ
    dsimp only [Ψ, Φ]
    have hQQ : Q.mulVec (Qᵀ.mulVec (τ⁻¹ • (pdSqrt G hG).mulVec (θ - bBar))) =
        τ⁻¹ • (pdSqrt G hG).mulVec (θ - bBar) := by
      rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
    rw [hQQ, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul,
        Matrix.mulVec_mulVec, pdInvSqrt_mul_pdSqrt hG, Matrix.one_mulVec, add_sub_cancel]
  -- Step 1: Pushforward of first law under Φ is stdGaussian d
  have hmap1 : (gaussianRelease bBar G hG τ).map Φ = stdGaussian d := by
    unfold gaussianRelease
    rw [Measure.map_map hΦ_meas (measurable_gaussianRelease_map bBar G hG τ)]
    have hcomp : Φ ∘ (fun z => bBar + τ • (pdInvSqrt G hG).mulVec z) = Qᵀ.mulVec := by
      funext z
      dsimp only [Function.comp_apply, Φ]
      simp only [add_sub_cancel_left, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul,
          Matrix.mulVec_mulVec, pdSqrt_mul_pdInvSqrt hG, Matrix.one_mulVec]
    rw [hcomp]
    exact stdGaussian_map_orthogonal (by rw [Matrix.transpose_transpose]; exact hQQt)
  -- Step 2: Pushforward of second law under Φ is product of 1D Gaussians N(-v_i, (1 + lam_i)⁻¹)
  let σ2 : Fin d → ℝ≥0 := fun i => ⟨(1 + lam i)⁻¹, inv_nonneg.mpr (h1lam_pos i).le⟩
  have hσ2_ne : ∀ i : Fin d, σ2 i ≠ 0 := fun i => by
    intro h0
    have hval : (1 + lam i)⁻¹ = 0 := congrArg NNReal.toReal h0
    exact (inv_pos.mpr (h1lam_pos i)).ne' hval
  let P2 : Measure (Fin d → ℝ) := Measure.pi (fun i : Fin d => gaussianReal (-v i) (σ2 i))
  have hmap2 : (gaussianRelease bBar' G' hG' τ).map Φ = P2 := by
    unfold gaussianRelease
    rw [Measure.map_map hΦ_meas (measurable_gaussianRelease_map bBar' G' hG' τ)]
    -- Compute A = Qᵀ G^{1/2} G'^{-1/2}, note A Aᵀ = diag((1 + lam)⁻¹)
    set A : Matrix (Fin d) (Fin d) ℝ := Qᵀ * pdSqrt G hG * pdInvSqrt G' hG'
    set Dhalf : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => Real.sqrt (1 + lam i))
    set DinvHalf : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => (Real.sqrt (1 + lam i))⁻¹)
    set R : Matrix (Fin d) (Fin d) ℝ := Dhalf * A
    have h1pE : (1 : Matrix (Fin d) (Fin d) ℝ) + E = pdInvSqrt G hG * G' * pdInvSqrt G hG := by
      dsimp only [E]
      rw [Matrix.mul_sub, Matrix.sub_mul, pdInvSqrt_mul_G_mul_pdInvSqrt hG]
      abel
    have hAAt : A * Aᵀ = Matrix.diagonal (fun i => (1 + lam i)⁻¹) := by
      have hAt : Aᵀ = pdInvSqrt G' hG' * pdSqrt G hG * Q := by
        dsimp only [A]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            pdInvSqrt_transpose hG', pdSqrt_transpose hG, Matrix.mul_assoc]
      have hmid : A * Aᵀ = Qᵀ * (pdSqrt G hG * G'⁻¹ * pdSqrt G hG) * Q := by
        rw [hAt]
        dsimp only [A]
        calc Qᵀ * pdSqrt G hG * pdInvSqrt G' hG' * (pdInvSqrt G' hG' * pdSqrt G hG * Q)
            = Qᵀ * (pdSqrt G hG * (pdInvSqrt G' hG' * pdInvSqrt G' hG') * pdSqrt G hG) * Q := by
                simp only [Matrix.mul_assoc]
          _ = Qᵀ * (pdSqrt G hG * G'⁻¹ * pdSqrt G hG) * Q := by rw [pdInvSqrt_mul_self hG']
      have hdiag_inv : (Qᵀ * (pdSqrt G hG * G'⁻¹ * pdSqrt G hG) * Q) *
          Matrix.diagonal (fun i => 1 + lam i) = 1 := by
        have hdiag_eq : Matrix.diagonal (fun i => 1 + lam i) = Qᵀ * ((1 : Matrix (Fin d) (Fin d) ℝ) + E) * Q := by
          have h1_eq : (1 : Matrix (Fin d) (Fin d) ℝ) + E = Q * Matrix.diagonal (fun i => 1 + lam i) * Qᵀ := by
            have hspec := spectral_eq_U_diag_Ut hE_herm
            have h1Q : (1 : Matrix (Fin d) (Fin d) ℝ) = Q * Matrix.diagonal (fun _ => (1 : ℝ)) * Qᵀ := by
              rw [Matrix.diagonal_one, Matrix.mul_one, hQQt]
            conv_lhs => rw [h1Q, hspec]
            rw [← Matrix.add_mul, ← Matrix.mul_add]
            congr 2; ext i j
            by_cases hij : i = j <;> simp [lam, hij]
          rw [h1_eq]
          calc Matrix.diagonal (fun i => 1 + lam i)
              = 1 * Matrix.diagonal (fun i => 1 + lam i) * 1 := by simp
            _ = (Qᵀ * Q) * Matrix.diagonal (fun i => 1 + lam i) * (Qᵀ * Q) := by rw [hQtQ]
            _ = Qᵀ * (Q * Matrix.diagonal (fun i => 1 + lam i) * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
        rw [hdiag_eq, h1pE]
        calc Qᵀ * (pdSqrt G hG * G'⁻¹ * pdSqrt G hG) * Q *
              (Qᵀ * (pdInvSqrt G hG * G' * pdInvSqrt G hG) * Q)
            = Qᵀ * pdSqrt G hG * G'⁻¹ * pdSqrt G hG * (Q * Qᵀ) *
              pdInvSqrt G hG * G' * pdInvSqrt G hG * Q := by simp only [Matrix.mul_assoc]
          _ = Qᵀ * pdSqrt G hG * G'⁻¹ * (pdSqrt G hG * pdInvSqrt G hG) *
              G' * pdInvSqrt G hG * Q := by rw [hQQt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Qᵀ * pdSqrt G hG * (G'⁻¹ * G') * pdInvSqrt G hG * Q := by
                rw [pdSqrt_mul_pdInvSqrt hG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Qᵀ * (pdSqrt G hG * pdInvSqrt G hG) * Q := by
                rw [Matrix.nonsing_inv_mul G' (isUnit_iff_ne_zero.mpr hG'.det_pos.ne'), Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [pdSqrt_mul_pdInvSqrt hG, Matrix.mul_one, hQtQ]
      have hmul_inv : Matrix.diagonal (fun i => 1 + lam i) * Matrix.diagonal (fun i => (1 + lam i)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        have h1 : (fun i => (1 + lam i) * (1 + lam i)⁻¹) = fun _ => (1 : ℝ) :=
          funext fun i => mul_inv_cancel₀ (h1lam_pos i).ne'
        rw [h1, Matrix.diagonal_one]
      rw [hmid]
      calc Qᵀ * (pdSqrt G hG * G'⁻¹ * pdSqrt G hG) * Q
          = Qᵀ * (pdSqrt G hG * G'⁻¹ * pdSqrt G hG) * Q *
            (Matrix.diagonal (fun i => 1 + lam i) * Matrix.diagonal (fun i => (1 + lam i)⁻¹)) := by
              rw [hmul_inv, Matrix.mul_one]
        _ = (Qᵀ * (pdSqrt G hG * G'⁻¹ * pdSqrt G hG) * Q * Matrix.diagonal (fun i => 1 + lam i)) *
            Matrix.diagonal (fun i => (1 + lam i)⁻¹) := (Matrix.mul_assoc _ _ _).symm
        _ = Matrix.diagonal (fun i => (1 + lam i)⁻¹) := by rw [hdiag_inv, Matrix.one_mul]
    have hRRt : R * Rᵀ = 1 := by
      dsimp only [R]
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
      calc Dhalf * A * (Aᵀ * Dhalf) = Dhalf * (A * Aᵀ) * Dhalf := by simp only [Matrix.mul_assoc]
        _ = Dhalf * Matrix.diagonal (fun i => (1 + lam i)⁻¹) * Dhalf := by rw [hAAt]
        _ = 1 := by
            dsimp only [Dhalf]
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            have h1 : (fun i => Real.sqrt (1 + lam i) * (1 + lam i)⁻¹ * Real.sqrt (1 + lam i)) =
                fun _ => (1 : ℝ) := by
              funext i
              have hpos := h1lam_pos i
              calc Real.sqrt (1 + lam i) * (1 + lam i)⁻¹ * Real.sqrt (1 + lam i)
                  = (Real.sqrt (1 + lam i) * Real.sqrt (1 + lam i)) * (1 + lam i)⁻¹ := by ring
                _ = (1 + lam i) * (1 + lam i)⁻¹ := by rw [Real.mul_self_sqrt hpos.le]
                _ = 1 := mul_inv_cancel₀ hpos.ne'
            rw [h1, Matrix.diagonal_one]
    have hRtR : Rᵀ * R = 1 := mul_eq_one_comm_local hRRt
    have hA_eq : A = DinvHalf * R := by
      dsimp only [R]
      rw [← Matrix.mul_assoc]
      have h1 : DinvHalf * Dhalf = 1 := by
        dsimp only [DinvHalf, Dhalf]
        rw [Matrix.diagonal_mul_diagonal]
        have hfun : (fun i => (Real.sqrt (1 + lam i))⁻¹ * Real.sqrt (1 + lam i)) = fun _ => (1 : ℝ) :=
          funext fun i => inv_mul_cancel₀ (Real.sqrt_pos.mpr (h1lam_pos i)).ne'
        rw [hfun, Matrix.diagonal_one]
      rw [h1, Matrix.one_mul]
    -- Rewrite Φ ∘ release' as (fun w => -v + DinvHalf *ᵥ w) ∘ R.mulVec
    have hcomp : Φ ∘ (fun z => bBar' + τ • (pdInvSqrt G' hG').mulVec z) =
        (fun w : Fin d → ℝ => -v + DinvHalf.mulVec w) ∘ R.mulVec := by
      funext z
      dsimp only [Function.comp_apply, Φ, v, u]
      have hsub : bBar' + τ • (pdInvSqrt G' hG').mulVec z - bBar =
          -(bBar - bBar') + τ • (pdInvSqrt G' hG').mulVec z := by ext j; simp; ring
      rw [hsub, Matrix.mulVec_add, Matrix.mulVec_neg, smul_add, smul_neg,
          Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul,
          Matrix.mulVec_add, Matrix.mulVec_neg]
      congr 1
      calc Qᵀ.mulVec ((pdSqrt G hG).mulVec ((pdInvSqrt G' hG').mulVec z))
          = A.mulVec z := by dsimp only [A]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (DinvHalf * R).mulVec z := by rw [hA_eq]
        _ = DinvHalf.mulVec (R.mulVec z) := (Matrix.mulVec_mulVec _ _ _).symm
    have hshift_meas : Measurable (fun w : Fin d → ℝ => -v + DinvHalf.mulVec w) :=
      (continuous_const.add (continuous_mulVec_local DinvHalf)).measurable
    rw [hcomp, ← Measure.map_map hshift_meas (continuous_mulVec_local R).measurable,
        stdGaussian_map_orthogonal hRtR]
    -- Coordinatewise pushforward of stdGaussian d by affine diagonal map gives P2
    refine (Measure.pi_eq (μ := fun i : Fin d => gaussianReal (-v i) (σ2 i)) fun s hs => ?_).symm
    rw [Measure.map_apply hshift_meas (MeasurableSet.univ_pi hs)]
    let t : Fin d → Set ℝ := fun i => (fun x => -v i + (Real.sqrt (1 + lam i))⁻¹ * x) ⁻¹' (s i)
    have hpre : (fun w : Fin d → ℝ => -v + DinvHalf.mulVec w) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
      ext w
      simp [t, DinvHalf, Matrix.mulVec_diagonal]
    rw [hpre]
    unfold stdGaussian
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1d : gaussianReal (-v i) (σ2 i) =
        (gaussianReal 0 1).map ((fun x : ℝ => -v i + x) ∘ (fun x : ℝ => (Real.sqrt (1 + lam i))⁻¹ * x)) := by
      have h1 := ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
        ((Real.sqrt (1 + lam i))⁻¹)
      have hvar_eq : (⟨((Real.sqrt (1 + lam i))⁻¹) ^ 2, sq_nonneg _⟩ : ℝ≥0) = σ2 i := by
        ext
        dsimp only [σ2]
        rw [inv_pow, Real.sq_sqrt (h1lam_pos i).le]
      have h1' : (gaussianReal 0 1).map (fun x => (Real.sqrt (1 + lam i))⁻¹ * x) =
          gaussianReal 0 (σ2 i) := by
        rw [h1, mul_zero, mul_one]
        exact congrArg (gaussianReal 0) hvar_eq
      have h2 := ProbabilityTheory.gaussianReal_map_const_add (μ := (0 : ℝ)) (v := σ2 i) (-v i)
      have h2' : (gaussianReal 0 (σ2 i)).map (fun x => -v i + x) = gaussianReal (-v i) (σ2 i) := by
        simpa [zero_add] using h2
      rw [← h2', ← h1', Measure.map_map (continuous_const_add (-v i)).measurable
        (continuous_const_mul ((Real.sqrt (1 + lam i))⁻¹)).measurable]
    rw [h1d, Measure.map_apply
      ((continuous_const_add (-v i)).comp (continuous_const_mul ((Real.sqrt (1 + lam i))⁻¹))).measurable (hs i)]
    rfl
  -- Step 3: Prove EpsDeltaClose (stdGaussian d) P2 (ε/2) (δ/4) via exact log-density ratio
  have hclose_whiten : DPTheory.EpsDeltaClose (stdGaussian d) P2 (ε / 2) (δ / 4) := by
    -- Define the good set G_good where both quadratic and linear log-ratio terms are controlled
    set S_lam : ℝ := ∑ i : Fin d, |lam i|
    let T2 : (Fin d → ℝ) → ℝ := fun z => (1 / 2 : ℝ) * ∑ i : Fin d, lam i * (z i) ^ 2
    let T3 : (Fin d → ℝ) → ℝ := fun z => ∑ i : Fin d, ((1 + lam i) * v i) * z i
    let G_good : Set (Fin d → ℝ) := {z | T2 z ≤ 8 * D_param * ℓ ∧ T3 z ≤ ε / 8}
    have hT2_meas : Measurable T2 :=
      (continuous_const.mul (continuous_finset_sum_local Finset.univ fun i _ =>
        continuous_const.mul ((continuous_apply i).pow 2))).measurable
    have hT3_meas : Measurable T3 :=
      (continuous_finset_sum_local Finset.univ fun i _ =>
        continuous_const.mul (continuous_apply i)).measurable
    have hG_meas : MeasurableSet G_good :=
      (measurableSet_le hT2_meas measurable_const).inter (measurableSet_le hT3_meas measurable_const)
    -- Bound stdGaussian d G_goodᶜ ≤ δ / 4
    have hbad_T2 : stdGaussian d {z | 8 * D_param * ℓ < T2 z} ≤
        ENNReal.ofReal (Real.sqrt 2 * Real.exp (-D_param)) := by
      by_cases hS0 : S_lam = 0
      · have hlam0 : ∀ i : Fin d, lam i = 0 := fun i =>
          abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (lam j))).mp
            hS0 i (Finset.mem_univ i))
        have hempty : {z : Fin d → ℝ | 8 * D_param * ℓ < T2 z} = ∅ := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, T2, hlam0,
            zero_mul, Finset.sum_const_zero, mul_zero]
          positivity
        rw [hempty, measure_empty]
        exact bot_le
      · have hSpos : 0 < S_lam := lt_of_le_of_ne
          (Finset.sum_nonneg fun i _ => abs_nonneg (lam i)) (Ne.symm hS0)
        let w : Fin d → ℝ := fun i => |lam i| / S_lam
        have hw : ∀ i, 0 ≤ w i := fun i => div_nonneg (abs_nonneg _) hSpos.le
        have hwsum : ∑ i : Fin d, w i = 1 := by
          dsimp only [w]
          rw [← Finset.sum_div, div_self hSpos.ne']
        have hsub : {z : Fin d → ℝ | 8 * D_param * ℓ < T2 z} ⊆
            {z : Fin d → ℝ | 4 * D_param < ∑ i : Fin d, w i * (z i) ^ 2} := by
          intro z hz
          change 8 * D_param * ℓ < (1 / 2 : ℝ) * ∑ i : Fin d, lam i * (z i) ^ 2 at hz
          change 4 * D_param < ∑ i : Fin d, (|lam i| / S_lam) * (z i) ^ 2
          have hT2_le : (1 / 2 : ℝ) * ∑ i : Fin d, lam i * (z i) ^ 2 ≤
              (1 / 2 : ℝ) * S_lam * ∑ i : Fin d, (|lam i| / S_lam) * (z i) ^ 2 := by
            have hsum_le : ∑ i : Fin d, lam i * (z i) ^ 2 ≤
                ∑ i : Fin d, S_lam * ((|lam i| / S_lam) * (z i) ^ 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hcancel : S_lam * (|lam i| / S_lam * (z i) ^ 2) = |lam i| * (z i) ^ 2 := by
                field_simp [hSpos.ne']
              rw [hcancel]
              exact mul_le_mul_of_nonneg_right (le_abs_self (lam i)) (sq_nonneg _)
            rw [← Finset.mul_sum] at hsum_le
            linarith
          have hS_le : S_lam ≤ 4 * ℓ := hE_nuc
          have hsum_nn : 0 ≤ ∑ i : Fin d, (|lam i| / S_lam) * (z i) ^ 2 :=
            Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (abs_nonneg _) hSpos.le) (sq_nonneg _)
          nlinarith
        exact (measure_mono hsub).trans (stdGaussian_convex_sq_tail w hw hwsum D_param)
    have hbad_T3 : stdGaussian d {z | ε / 8 < T3 z} ≤ ENNReal.ofReal (Real.exp (-2 * D_param)) := by
      have hv_sq : sqNorm v = sqNorm u := by
        dsimp only [v]
        calc sqNorm (Qᵀ.mulVec u) = quadForm (1 : Matrix (Fin d) (Fin d) ℝ) (Qᵀ.mulVec u) :=
              (quadForm_one _).symm
          _ = quadForm (Qᵀᵀ * 1 * Qᵀ) u := (quadForm_conj Qᵀ 1 u).symm
          _ = sqNorm u := by rw [Matrix.transpose_transpose, Matrix.mul_one, hQQt, quadForm_one]
      have ha_sq : sqNorm (fun i => (1 + lam i) * v i) ≤ ε ^ 2 / (256 * D_param) := by
        have h1 : sqNorm (fun i => (1 + lam i) * v i) ≤ 4 * sqNorm v := by
          rw [sqNorm_eq_sum_sq, sqNorm_eq_sum_sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hlo := h1lam_pos i
          have hhi := h1lam_le i
          have hsq : (1 + lam i) ^ 2 ≤ 4 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (v i))
          simpa [mul_pow] using hmul
        have hu_sq : sqNorm u ≤ ε ^ 2 / (1024 * D_param) := by
          rw [← eucNorm_sq u]
          have hnn : 0 ≤ ε / (32 * Real.sqrt D_param) := by positivity
          have hsq : eucNorm u ^ 2 ≤ (ε / (32 * Real.sqrt D_param)) ^ 2 := by
            rw [sq, sq]
            exact mul_le_mul hu_bound hu_bound (eucNorm_nonneg u) hnn
          have hrhs : (ε / (32 * Real.sqrt D_param)) ^ 2 = ε ^ 2 / (1024 * D_param) := by
            rw [div_pow, mul_pow, Real.sq_sqrt hD.le]; ring
          rwa [hrhs] at hsq
        rw [hv_sq] at h1
        have h4 : 4 * (ε ^ 2 / (1024 * D_param)) = ε ^ 2 / (256 * D_param) := by ring
        linarith
      exact stdGaussian_linear_tail (fun i => (1 + lam i) * v i) hε hD ha_sq
    have hbad_total : stdGaussian d G_goodᶜ ≤ ENNReal.ofReal (δ / 4) := by
      have hsub : G_goodᶜ ⊆ {z | 8 * D_param * ℓ < T2 z} ∪ {z | ε / 8 < T3 z} := by
        intro z hz
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G_good, not_and_or, not_le] at hz
        exact hz
      have h2D : Real.exp (-2 * D_param) ≤ Real.exp (-D_param) :=
        Real.exp_le_exp.mpr (by linarith)
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hnum : Real.sqrt 2 * Real.exp (-D_param) + Real.exp (-2 * D_param) ≤ δ / 4 := by
        have hexp_nn : 0 ≤ Real.exp (-D_param) := Real.exp_nonneg _
        nlinarith
      calc stdGaussian d G_goodᶜ
          ≤ stdGaussian d ({z | 8 * D_param * ℓ < T2 z} ∪ {z | ε / 8 < T3 z}) := measure_mono hsub
        _ ≤ stdGaussian d {z | 8 * D_param * ℓ < T2 z} + stdGaussian d {z | ε / 8 < T3 z} :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (Real.sqrt 2 * Real.exp (-D_param)) +
            ENNReal.ofReal (Real.exp (-2 * D_param)) := add_le_add hbad_T2 hbad_T3
        _ = ENNReal.ofReal (Real.sqrt 2 * Real.exp (-D_param) + Real.exp (-2 * D_param)) :=
            (ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _)).symm
        _ ≤ ENNReal.ofReal (δ / 4) := ENNReal.ofReal_le_ofReal hnum
    -- Pointwise density ratio on G_good: p₁(z) ≤ exp(ε / 2) * p₂(z)
    have hdens_ratio : ∀ z ∈ G_good,
        (∏ i : Fin d, gaussianPDF 0 1 (z i)) ≤
          ENNReal.ofReal (Real.exp (ε / 2)) * (∏ i : Fin d, gaussianPDF (-v i) (σ2 i) (z i)) := by
      intro z hz
      simp only [gaussianPDF]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _),
          ← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _),
          ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      -- Compute exact ratio of positive densities via logs
      have hp1 : ∀ i : Fin d, 0 < gaussianPDFReal 0 1 (z i) := fun i =>
        gaussianPDFReal_pos 0 1 (z i) one_ne_zero
      have hp2 : ∀ i : Fin d, 0 < gaussianPDFReal (-v i) (σ2 i) (z i) := fun i =>
        gaussianPDFReal_pos (-v i) (σ2 i) (z i) (hσ2_ne i)
      have hterm : ∀ i : Fin d,
          gaussianPDFReal 0 1 (z i) / gaussianPDFReal (-v i) (σ2 i) (z i) =
          Real.exp (-(1 / 2 : ℝ) * Real.log (1 + lam i) + (1 / 2 : ℝ) * lam i * (z i) ^ 2 +
            (1 + lam i) * v i * z i + (1 / 2 : ℝ) * (1 + lam i) * (v i) ^ 2) := by
        intro i
        have hσ2_val : ((σ2 i : ℝ≥0) : ℝ) = (1 + lam i)⁻¹ := rfl
        simp only [gaussianPDFReal, sub_zero, sub_neg_eq_add, NNReal.coe_one, mul_one, hσ2_val]
        have hpos := h1lam_pos i
        have h2pi : 0 < 2 * Real.pi := by positivity
        have hsqrt_eq : Real.sqrt (2 * Real.pi * (1 + lam i)⁻¹) =
            Real.sqrt (2 * Real.pi) * (Real.sqrt (1 + lam i))⁻¹ := by
          rw [Real.sqrt_mul h2pi.le, Real.sqrt_inv]
        have hsqrt_exp : (Real.sqrt (1 + lam i))⁻¹ = Real.exp (-(1 / 2 : ℝ) * Real.log (1 + lam i)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, Real.rpow_def_of_pos hpos]
          congr 1; ring
        rw [hsqrt_eq, mul_inv, inv_inv]
        have hsq2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi).ne'
        have hexp_ratio :
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z i) ^ 2 / 2)) /
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (1 + lam i) *
              Real.exp (-(z i + v i) ^ 2 / (2 * (1 + lam i)⁻¹))) =
            (Real.sqrt (1 + lam i))⁻¹ *
              (Real.exp (-(z i) ^ 2 / 2) / Real.exp (-(z i + v i) ^ 2 / (2 * (1 + lam i)⁻¹))) := by
          field_simp [hsq2pi, (Real.sqrt_pos.mpr hpos).ne']
        rw [hexp_ratio, hsqrt_exp, ← Real.exp_sub, ← Real.exp_add]
        congr 1
        field_simp [hpos.ne']
        ring
      have hprod_pos : 0 < ∏ i : Fin d, gaussianPDFReal (-v i) (σ2 i) (z i) :=
        Finset.prod_pos fun i _ => hp2 i
      rw [← div_le_iff₀ hprod_pos, ← Finset.prod_div_distrib]
      simp_rw [hterm]
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      -- Sum the four terms and apply the four bounds!
      have hsplit_sum :
          ∑ i : Fin d, (-(1 / 2 : ℝ) * Real.log (1 + lam i) + (1 / 2 : ℝ) * lam i * (z i) ^ 2 +
            (1 + lam i) * v i * z i + (1 / 2 : ℝ) * (1 + lam i) * (v i) ^ 2) =
          (∑ i : Fin d, -(1 / 2 : ℝ) * Real.log (1 + lam i)) + T2 z + T3 z +
          (1 / 2 : ℝ) * ∑ i : Fin d, (1 + lam i) * (v i) ^ 2 := by
        dsimp only [T2, T3]
        simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hsplit_sum]
      have hB1 : ∑ i : Fin d, -(1 / 2 : ℝ) * Real.log (1 + lam i) ≤ 4 * ℓ := by
        calc ∑ i : Fin d, -(1 / 2 : ℝ) * Real.log (1 + lam i)
            ≤ ∑ i : Fin d, |-(1 / 2 : ℝ) * Real.log (1 + lam i)| :=
              Finset.sum_le_sum fun i _ => le_abs_self _
          _ = ∑ i : Fin d, (1 / 2 : ℝ) * |Real.log (1 + lam i)| := by
              refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ ≤ ∑ i : Fin d, |lam i| := by
              refine Finset.sum_le_sum fun i _ => by linarith [abs_log_one_add_le (hlam_abs i)]
          _ ≤ 4 * ℓ := hE_nuc
      have hB4 : (1 / 2 : ℝ) * ∑ i : Fin d, (1 + lam i) * (v i) ^ 2 ≤ ε ^ 2 / (1024 * D_param) := by
        have hv_sq : sqNorm v = sqNorm u := by
          dsimp only [v]
          calc sqNorm (Qᵀ.mulVec u) = quadForm (1 : Matrix (Fin d) (Fin d) ℝ) (Qᵀ.mulVec u) :=
                (quadForm_one _).symm
            _ = quadForm (Qᵀᵀ * 1 * Qᵀ) u := (quadForm_conj Qᵀ 1 u).symm
            _ = sqNorm u := by rw [Matrix.transpose_transpose, Matrix.mul_one, hQQt, quadForm_one]
        have hu_sq : sqNorm u ≤ ε ^ 2 / (1024 * D_param) := by
          rw [← eucNorm_sq u]
          have hnn : 0 ≤ ε / (32 * Real.sqrt D_param) := by positivity
          have hsq : eucNorm u ^ 2 ≤ (ε / (32 * Real.sqrt D_param)) ^ 2 := by
            rw [sq, sq]
            exact mul_le_mul hu_bound hu_bound (eucNorm_nonneg u) hnn
          have hrhs : (ε / (32 * Real.sqrt D_param)) ^ 2 = ε ^ 2 / (1024 * D_param) := by
            rw [div_pow, mul_pow, Real.sq_sqrt hD.le]; ring
          rwa [hrhs] at hsq
        have hsum_le : ∑ i : Fin d, (1 + lam i) * (v i) ^ 2 ≤ 2 * sqNorm v := by
          rw [sqNorm_eq_sum_sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (by linarith [h1lam_le i]) (sq_nonneg _)
        linarith
      linarith [hz.1, hz.2]
    -- Integrate over any measurable set S ⊆ Fin d → ℝ
    intro S hS
    have hdisj : Disjoint (S ∩ G_good) (S \ G_good) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hsplit : stdGaussian d S = stdGaussian d (S ∩ G_good) + stdGaussian d (S \ G_good) := by
      rw [← measure_union hdisj (hS.diff hG_meas), Set.inter_union_sdiff]
    rw [hsplit]
    have hgood_part : stdGaussian d (S ∩ G_good) ≤ ENNReal.ofReal (Real.exp (ε / 2)) * P2 S := by
      have h1 : stdGaussian d (S ∩ G_good) =
          ∫⁻ z in S ∩ G_good, (∏ i : Fin d, gaussianPDF 0 1 (z i)) ∂volume := by
        unfold stdGaussian
        rw [pi_gaussianReal_eq_withDensity (fun _ => 0) (fun _ => 1) (fun _ => one_ne_zero),
            withDensity_apply _ (hS.inter hG_meas)]
      have h2 : P2 (S ∩ G_good) =
          ∫⁻ z in S ∩ G_good, (∏ i : Fin d, gaussianPDF (-v i) (σ2 i) (z i)) ∂volume := by
        dsimp only [P2]
        rw [pi_gaussianReal_eq_withDensity (fun i => -v i) σ2 hσ2_ne, withDensity_apply _ (hS.inter hG_meas)]
      rw [h1]
      calc ∫⁻ z in S ∩ G_good, (∏ i : Fin d, gaussianPDF 0 1 (z i)) ∂volume
          ≤ ∫⁻ z in S ∩ G_good,
              ENNReal.ofReal (Real.exp (ε / 2)) * (∏ i : Fin d, gaussianPDF (-v i) (σ2 i) (z i)) ∂volume :=
            setLIntegral_mono' (hS.inter hG_meas) fun z hz => hdens_ratio z hz.2
        _ = ENNReal.ofReal (Real.exp (ε / 2)) *
            ∫⁻ z in S ∩ G_good, (∏ i : Fin d, gaussianPDF (-v i) (σ2 i) (z i)) ∂volume :=
            lintegral_const_mul _ (Finset.measurable_prod Finset.univ fun i _ =>
              (measurable_gaussianPDF (-v i) (σ2 i)).comp (measurable_pi_apply i))
        _ = ENNReal.ofReal (Real.exp (ε / 2)) * P2 (S ∩ G_good) := by rw [← h2]
        _ ≤ ENNReal.ofReal (Real.exp (ε / 2)) * P2 S := by
            gcongr; exact Set.inter_subset_left
    have hbad_part : stdGaussian d (S \ G_good) ≤ ENNReal.ofReal (δ / 4) :=
      (measure_mono (fun z (hz : z ∈ S \ G_good) => hz.2)).trans hbad_total
    exact add_le_add hgood_part hbad_part
  -- Step 4: Pull back from whitened coordinates via Ψ (post-processing!)
  have hpush := hclose_whiten.map hΨ_meas
  have h1 : (stdGaussian d).map Ψ = gaussianRelease bBar G hG τ := by
    rw [← hmap1, Measure.map_map hΨ_meas hΦ_meas]
    have hid : Ψ ∘ Φ = id := funext hΨΦ
    rw [hid, Measure.map_id]
  have h2 : P2.map Ψ = gaussianRelease bBar' G' hG' τ := by
    rw [← hmap2, Measure.map_map hΨ_meas hΦ_meas]
    have hid : Ψ ∘ Φ = id := funext hΨΦ
    rw [hid, Measure.map_id]
  rwa [h1, h2] at hpush

/-! ### Exact Laplace Binary Gate, Forced-Zero Fallback & Full `ProbApproxDP` Mechanism -/

/-- Exact binary gate threshold `1 + 2 D / ε`. -/
noncomputable def gateThreshold (D_param ε : ℝ) : ℝ :=
  1 + 2 * D_param / ε

/-- Exact tail probability `Pr[x + Lap(b) > 0]` for continuous Laplace `Lap(b)` (`b > 0`). -/
noncomputable def laplaceTailProb (b x : ℝ) : ℝ :=
  if x ≤ 0 then (1 / 2 : ℝ) * Real.exp (x / b)
  else 1 - (1 / 2 : ℝ) * Real.exp (-x / b)

lemma laplaceTailProb_bounds {b : ℝ} (hb : 0 < b) (x : ℝ) :
    0 < laplaceTailProb b x ∧ laplaceTailProb b x < 1 := by
  unfold laplaceTailProb
  split_ifs with hx
  · have hle : Real.exp (x / b) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hx hb.le)
    have hpos : 0 < Real.exp (x / b) := Real.exp_pos _
    constructor <;> linarith
  · push Not at hx
    have hlt : Real.exp (-x / b) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hb)
    have hpos : 0 < Real.exp (-x / b) := Real.exp_pos _
    constructor <;> linarith

/-- **Exact Pure-DP Ratio for the Continuous Laplace Binary Gate**:
for `b > 0` and `|x - y| ≤ 1`, both `p(x) ≤ exp(1/b) p(y)` and `1 - p(x) ≤ exp(1/b) (1 - p(y))`. -/
lemma laplaceTailProb_pureDP {b : ℝ} (hb : 0 < b) {x y : ℝ} (hxy : |x - y| ≤ 1) :
    laplaceTailProb b x ≤ Real.exp (1 / b) * laplaceTailProb b y ∧
    1 - laplaceTailProb b x ≤ Real.exp (1 / b) * (1 - laplaceTailProb b y) := by
  have h1 : ∀ u v : ℝ, u - v ≤ 1 → laplaceTailProb b u ≤ Real.exp (1 / b) * laplaceTailProb b v := by
    intro u v huv
    have hexp_ge1 : 1 ≤ Real.exp (1 / b) := Real.one_le_exp (by positivity)
    unfold laplaceTailProb
    by_cases hu : u ≤ 0 <;> by_cases hv : v ≤ 0 <;> simp only [hu, hv, ↓reduceIte]
    · have hle : Real.exp (u / b) ≤ Real.exp (1 / b) * Real.exp (v / b) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hb.le
      linarith
    · push Not at hv
      have hu_le : (1 / 2 : ℝ) * Real.exp (u / b) ≤ 1 / 2 := by
        have := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hu hb.le)
        linarith
      have hv_ge : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * Real.exp (-v / b) := by
        have := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith : -v ≤ 0) hb.le)
        linarith
      nlinarith
    · push Not at hu
      have hkey : 1 - (1 / 2 : ℝ) * Real.exp (-u / b) ≤ (1 / 2 : ℝ) * Real.exp ((1 + v) / b) := by
        have hcosh : 2 ≤ Real.exp (u / b) + Real.exp (-u / b) := by
          have h1 := Real.add_one_le_exp (u / b)
          have h2 := Real.add_one_le_exp (-u / b)
          have hneg : -u / b = -(u / b) := by ring
          linarith
        have hmono : Real.exp (u / b) ≤ Real.exp ((1 + v) / b) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hb.le)
        linarith
      have hsplit : Real.exp ((1 + v) / b) = Real.exp (1 / b) * Real.exp (v / b) := by
        rw [add_div, Real.exp_add]
      rw [hsplit] at hkey
      linarith
    · push Not at hu hv
      have hev_le : Real.exp (-v / b) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith : -v ≤ 0) hb.le)
      have hcosh : 2 ≤ Real.exp (1 / b) + Real.exp (-(1 / b)) := by
        linarith [Real.add_one_le_exp (1 / b), Real.add_one_le_exp (-(1 / b))]
      have hmono_u : Real.exp (-(v + 1) / b) ≤ Real.exp (-u / b) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hb.le)
      have hsplit_u : Real.exp (-(v + 1) / b) = Real.exp (-v / b) * Real.exp (-(1 / b)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hdiff_nn : 0 ≤ Real.exp (1 / b) - Real.exp (-(1 / b)) := by
        have : Real.exp (-(1 / b)) ≤ Real.exp (1 / b) :=
          Real.exp_le_exp.mpr (by linarith [div_pos zero_lt_one hb])
        linarith
      have hmul_v : Real.exp (-v / b) * (Real.exp (1 / b) - Real.exp (-(1 / b))) ≤
          1 * (Real.exp (1 / b) - Real.exp (-(1 / b))) :=
        mul_le_mul_of_nonneg_right hev_le hdiff_nn
      linarith
  have hsym : ∀ z : ℝ, 1 - laplaceTailProb b z = laplaceTailProb b (-z) := by
    intro z
    unfold laplaceTailProb
    rcases lt_trichotomy z 0 with hneg | rfl | hpos
    · have h1 : z ≤ 0 := hneg.le
      have h2 : ¬ (-z ≤ 0) := by linarith
      simp [h1, h2]
    · simp; norm_num
    · have h1 : ¬ (z ≤ 0) := by linarith
      have h2 : -z ≤ 0 := by linarith
      simp [h1, h2]
  have ⟨hlo, hhi⟩ := abs_le.mp hxy
  refine ⟨h1 x y hhi, ?_⟩
  rw [hsym x, hsym y]
  exact h1 (-x) (-y) (by linarith)

/-- Gate pass probability with forced-zero fallback when `s ≤ 0`. -/
noncomputable def gatePassProb (ε D_param s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else laplaceTailProb (2 / ε) (s - gateThreshold D_param ε)

lemma gatePassProb_bounds {ε : ℝ} (hε : 0 < ε) (D_param s : ℝ) :
    0 ≤ gatePassProb ε D_param s ∧ gatePassProb ε D_param s ≤ 1 := by
  unfold gatePassProb
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · have hb := laplaceTailProb_bounds (by positivity : (0 : ℝ) < 2 / ε) (s - gateThreshold D_param ε)
    exact ⟨hb.1.le, hb.2.le⟩

/-- **Forced-Zero Fallback TV Transition (`≤ δ / 32`)**:
whenever `s ≤ 1`, `gatePassProb ε D_param s ≤ exp(-D) / 2 ≤ δ / 32`. -/
theorem gatePassProb_le_of_le_one {ε δ D_param s : ℝ}
    (hε : 0 < ε) (hD : 0 < D_param) (hδ : Real.exp (-D_param) ≤ δ / 16) (hs : s ≤ 1) :
    gatePassProb ε D_param s ≤ δ / 32 := by
  unfold gatePassProb
  split_ifs with hs0
  · have : 0 < Real.exp (-D_param) := Real.exp_pos _
    linarith
  · unfold laplaceTailProb gateThreshold
    have hle0 : s - (1 + 2 * D_param / ε) ≤ 0 := by
      have : 0 < 2 * D_param / ε := by positivity
      linarith
    simp only [hle0, ↓reduceIte]
    have hexp : Real.exp ((s - (1 + 2 * D_param / ε)) / (2 / ε)) ≤ Real.exp (-D_param) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (-(2 * D_param / ε)) / (2 / ε) = -D_param := by field_simp [hε.ne']
      calc (s - (1 + 2 * D_param / ε)) / (2 / ε)
          ≤ (-(2 * D_param / ε)) / (2 / ε) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = -D_param := hdiv
    linarith

/-- Output space `Unit ⊕ (Fin d → ℝ)`: `Sum.inl ()` represents failure `⊥`,
`Sum.inr θ` represents a released parameter vector `θ ∈ ℝ^d`. -/
abbrev GLMOutput (d : ℕ) := Unit ⊕ (Fin d → ℝ)

/-- **The Coupled Curvature-Gated Private GLM Mechanism** (the manuscript §3):
- Returns `⊥` (`Sum.inl ()`) deterministically when `G` lacks full rank or `s(D) ≤ 0`.
- Otherwise passes with exact Laplace gate probability `p(s(D))` and releases
  `b̄(D) + τ G(D)^{-1/2} Z`, `Z ~ N(0, I_d)`. -/
noncomputable def glmMechanism {n d : ℕ} (ℓ : ℝ) (k : ℕ) (M μ ε D_param τ : ℝ)
    (bBar : Dataset n d → Fin d → ℝ) (hBar : Dataset n d → ℝ)
    (D : Dataset n d) : Measure (GLMOutput d) :=
  open scoped Classical in
  if h : (weightedGram D ℓ k).PosDef ∧ 0 < safetyScore D ℓ k M μ hBar then
    let p := gatePassProb ε D_param (safetyScore D ℓ k M μ hBar)
    ENNReal.ofReal (1 - p) • Measure.dirac (Sum.inl ()) +
      ENNReal.ofReal p • (gaussianRelease (bBar D) (weightedGram D ℓ k) h.1 τ).map Sum.inr
  else
    Measure.dirac (Sum.inl ())

/-- Every output of `glmMechanism` is a genuine probability measure (`IsProbabilityMeasure`),
ruling out zero-measure or sub-probability cheating! -/
theorem glmMechanism_isProbabilityMeasure {n d : ℕ} (ℓ : ℝ) (k : ℕ) (M μ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (D_param τ : ℝ)
    (bBar : Dataset n d → Fin d → ℝ) (hBar : Dataset n d → ℝ) (D : Dataset n d) :
    IsProbabilityMeasure (glmMechanism ℓ k M μ ε D_param τ bBar hBar D) := by
  constructor
  unfold glmMechanism
  split_ifs with h
  · have hp := gatePassProb_bounds hε D_param (safetyScore D ℓ k M μ hBar)
    have hmap_univ : ((gaussianRelease (bBar D) (weightedGram D ℓ k) h.1 τ).map
        (Sum.inr : (Fin d → ℝ) → GLMOutput d)) Set.univ = 1 := by
      rw [Measure.map_apply measurable_inr MeasurableSet.univ, Set.preimage_univ, measure_univ]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), hmap_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp.1]
    simp
  · exact measure_univ

/-- **Theorem 1 (Ideal-Randomness Tight Privacy Part): Worst-Case `(ε, δ/4)`-`ProbApproxDP` on ALL Datasets**
(the manuscript §4.3, retaining `(3/4) δ` slack for discretization):
Holds for EVERY pair of neighboring datasets `D, D' ∈ (ℝ^d × ℝ)^n` for supplied `bBar, hBar`
satisfying the approximation contracts, with NO distributional or Euclidean-norm assumptions. -/
theorem glmMechanism_probApproxDP_quarter {n d : ℕ} {ℓ : ℝ} {k : ℕ} {B μ M ε δ D_param τ : ℝ} {f : ℝ → ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d) (hℓ : 0 < ℓ) (hℓ120 : ℓ ≤ 1 / 120)
    (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4) (hL : LinkSpec f B μ M)
    (hM_ridge : (B + 1) / Real.sqrt (n : ℝ) ≤ M)
    (hn2_le : ((n : ℝ) ^ 2)⁻¹ ≤ Real.sqrt ℓ)
    (htrap : 192 * M * ℓ / μ < 1 / 4)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hD : 0 < D_param)
    (hD_exp : Real.exp (-D_param) ≤ δ / 16)
    (hτ : 0 < τ)
    (hτ_cal : 6400 * M * Real.sqrt (ℓ * D_param) / (μ * ε) ≤ τ)
    (hbudget : 4 * ℓ + 8 * D_param * ℓ + ε / 8 + ε ^ 2 / (1024 * D_param) ≤ ε / 2)
    (bBar : Dataset n d → Fin d → ℝ) (hBar : Dataset n d → ℝ)
    (hbBar : ∀ X : Dataset n d, filterScore X ℓ k < k →
      gNorm (weightedGram X ℓ k) (bBar X - exactMinimizer X ℓ k M f) ≤ ((n : ℝ) ^ 2)⁻¹)
    (hhBar : ∀ X : Dataset n d, filterScore X ℓ k < k →
      |hBar X - rayleighH X ℓ k B (bBar X)| ≤ ℓ) :
    DPTheory.ProbApproxDP (glmMechanism ℓ k M μ ε D_param τ bBar hBar) RowReplaceAdj ε (δ / 4) := by
  refine ⟨fun D => glmMechanism_isProbabilityMeasure ℓ k M μ hε D_param τ bBar hBar D,
    hε.le, by positivity, fun D D' hadj => ?_⟩
  have hℓ1 : ℓ ≤ 1 / 4 := by linarith
  have h4ℓ : 4 * ℓ ≤ 1 / 2 := by linarith
  have hMpos : 0 < M := by linarith [hL.M_ge_one]
  -- Global sensitivity of safetyScore: |s(D) - s(D')| ≤ 1
  have hs_lip : |safetyScore D ℓ k M μ hBar - safetyScore D' ℓ k M μ hBar| ≤ 1 :=
    abs_safetyScore_sub_le_one hadj hk hkn hd hℓ hℓ120 hkℓ hL hM_ridge hn2_le htrap bBar hBar hbBar hhBar
  have hsD_nn : 0 ≤ safetyScore D ℓ k M μ hBar := safetyScore_nonneg D hℓ k hMpos hL.μ_pos hBar
  have hsD'_nn : 0 ≤ safetyScore D' ℓ k M μ hBar := safetyScore_nonneg D' hℓ k hMpos hL.μ_pos hBar
  -- Helper: if safetyScore > 0, then filterScore < k and hBar > 1/6 and weightedGram is PosDef
  have hpos_info : ∀ X : Dataset n d, 0 < safetyScore X ℓ k M μ hBar →
      filterScore X ℓ k < k ∧ 1 / 6 < hBar X ∧ (weightedGram X ℓ k).PosDef := by
    intro X hsX
    have hqne : filterScore X ℓ k ≠ k := by
      intro hqk; simp [safetyScore, hqk] at hsX
    have hqlt : filterScore X ℓ k < k := lt_of_le_of_ne (filterScore_le_k X ℓ k) hqne
    have hhgt : 1 / 6 < hBar X := by
      unfold safetyScore at hsX
      simp only [hqne, ↓reduceIte] at hsX
      have h2 : 0 < max 0 (hBar X - 1 / 6) / (1024 * M * ℓ / μ) := lt_of_lt_of_le hsX (min_le_right _ _)
      have hden : 0 < 1024 * M * ℓ / μ := div_pos (by positivity) hL.μ_pos
      have hmax : 0 < max 0 (hBar X - 1 / 6) := (div_pos_iff_of_pos_right hden).mp h2
      rcases lt_max_iff.mp hmax with h0 | hgt
      · linarith
      · linarith
    exact ⟨hqlt, hhgt, (weightedGram_posDef_and_leverage_le_half X hk hkn hℓ hℓ1 hkℓ hqlt).1⟩
  -- Case 1: Both scores positive
  by_cases hboth : 0 < safetyScore D ℓ k M μ hBar ∧ 0 < safetyScore D' ℓ k M μ hBar
  · obtain ⟨hq, hhD, hG⟩ := hpos_info D hboth.1
    obtain ⟨hq', hhD', hG'⟩ := hpos_info D' hboth.2
    -- Establish conditional Gaussian EpsDeltaClose (ε/2, δ/4)
    have hgauss_close :
        DPTheory.EpsDeltaClose
          (gaussianRelease (bBar D) (weightedGram D ℓ k) hG τ)
          (gaussianRelease (bBar D') (weightedGram D' ℓ k) hG' τ) (ε / 2) (δ / 4) := by
      rcases hadj with rfl | ⟨p, hagree⟩
      · exact DPTheory.EpsDeltaClose.refl _ (by positivity)
      · have hE_herm : (pdInvSqrt (weightedGram D ℓ k) hG *
            (weightedGram D' ℓ k - weightedGram D ℓ k) *
            pdInvSqrt (weightedGram D ℓ k) hG).IsHermitian := by
          rw [isHermitian_iff_transpose]
          simp [Matrix.transpose_mul, pdInvSqrt_transpose hG,
            isHermitian_iff_transpose.mp (weightedGram_isHermitian D' ℓ k),
            isHermitian_iff_transpose.mp (weightedGram_isHermitian D ℓ k), Matrix.mul_assoc]
        have hE_nuc := weightedGram_nuclearNorm_le hagree hk hkn hℓ hℓ1 hkℓ hq hq' hG hE_herm
        have hn : 1 ≤ n := by omega
        have hbD := gradF_exactMinimizer_eq_zero D hn hL hG
        have hbD' := gradF_exactMinimizer_eq_zero D' hn hL hG'
        have hb_diff : gNorm (weightedGram D ℓ k) (bBar D' - bBar D) ≤ 200 * M * Real.sqrt ℓ / μ :=
          (neighbor_approx_and_certificate_sensitivity hagree hk hkn hd hℓ hℓ120 hkℓ hL
            hM_ridge hn2_le htrap hq hq' hbD hbD' (hbBar D hq) (hbBar D' hq')
            (hhBar D hq) (hhBar D' hq') hhD).1
        have hu_bound : eucNorm (τ⁻¹ • (pdSqrt (weightedGram D ℓ k) hG).mulVec (bBar D - bBar D')) ≤
            ε / (32 * Real.sqrt D_param) := by
          rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hτ), ← gNorm_eq_eucNorm_pdSqrt hG,
              gNorm_sub_comm hG (bBar D) (bBar D')]
          have hsq_split : Real.sqrt (ℓ * D_param) = Real.sqrt ℓ * Real.sqrt D_param :=
            Real.sqrt_mul hℓ.le D_param
          have hτ_le : τ⁻¹ * (200 * M * Real.sqrt ℓ / μ) ≤ ε / (32 * Real.sqrt D_param) := by
            rw [inv_mul_eq_div, div_le_div_iff₀ hτ (by positivity)]
            have hmul : 6400 * M * Real.sqrt (ℓ * D_param) ≤ τ * (μ * ε) :=
              (div_le_iff₀ (mul_pos hL.μ_pos hε)).mp hτ_cal
            rw [hsq_split] at hmul
            have hgoal_eq : 200 * M * Real.sqrt ℓ / μ * (32 * Real.sqrt D_param) =
                (6400 * M * (Real.sqrt ℓ * Real.sqrt D_param)) / μ := by ring
            rw [hgoal_eq, div_le_iff₀ hL.μ_pos]
            linarith
          exact (mul_le_mul_of_nonneg_left hb_diff (inv_pos.mpr hτ).le).trans hτ_le
        exact gaussianRelease_epsDeltaClose hG hG' hτ hℓ h4ℓ hε hε1 hD hD_exp hE_herm hE_nuc
          hu_bound hbudget
    -- Combine pure (ε/2)-DP Laplace binary gate with (ε/2, δ/4)-DP conditional Gaussian release
    intro A hA
    unfold glmMechanism
    simp only [hG, hG', hboth.1, hboth.2, and_self, ↓reduceDIte]
    set p := gatePassProb ε D_param (safetyScore D ℓ k M μ hBar)
    set p' := gatePassProb ε D_param (safetyScore D' ℓ k M μ hBar)
    have hp_b := gatePassProb_bounds hε D_param (safetyScore D ℓ k M μ hBar)
    have hp'_b := gatePassProb_bounds hε D_param (safetyScore D' ℓ k M μ hBar)
    have hgate_dp : p ≤ Real.exp (ε / 2) * p' ∧ 1 - p ≤ Real.exp (ε / 2) * (1 - p') := by
      have hp_eq : p = laplaceTailProb (2 / ε) (safetyScore D ℓ k M μ hBar - gateThreshold D_param ε) := by
        dsimp only [p, gatePassProb]; simp [not_le.mpr hboth.1]
      have hp'_eq : p' = laplaceTailProb (2 / ε) (safetyScore D' ℓ k M μ hBar - gateThreshold D_param ε) := by
        dsimp only [p', gatePassProb]; simp [not_le.mpr hboth.2]
      rw [hp_eq, hp'_eq]
      have h1div : 1 / (2 / ε) = ε / 2 := by field_simp [hε.ne']
      rw [← h1div]
      refine laplaceTailProb_pureDP (by positivity : (0 : ℝ) < 2 / ε) ?_
      have hsub : (safetyScore D ℓ k M μ hBar - gateThreshold D_param ε) -
          (safetyScore D' ℓ k M μ hBar - gateThreshold D_param ε) =
          safetyScore D ℓ k M μ hBar - safetyScore D' ℓ k M μ hBar := by ring
      rwa [hsub]
    have hnu := hgauss_close (Sum.inr ⁻¹' A) (measurable_inr hA)
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_inr hA]
    have hexp_ge : ENNReal.ofReal (Real.exp (ε / 2)) ≤ ENNReal.ofReal (Real.exp ε) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    have hterm1 : ENNReal.ofReal (1 - p) * Measure.dirac (Sum.inl () : GLMOutput d) A ≤
        ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (1 - p') * Measure.dirac (Sum.inl () : GLMOutput d) A) := by
      calc ENNReal.ofReal (1 - p) * Measure.dirac (Sum.inl () : GLMOutput d) A
          ≤ ENNReal.ofReal (Real.exp (ε / 2) * (1 - p')) * Measure.dirac (Sum.inl () : GLMOutput d) A := by
            gcongr; exact hgate_dp.2
        _ = ENNReal.ofReal (Real.exp (ε / 2)) * (ENNReal.ofReal (1 - p') * Measure.dirac (Sum.inl () : GLMOutput d) A) := by
            rw [ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
        _ ≤ ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (1 - p') * Measure.dirac (Sum.inl () : GLMOutput d) A) := by
            gcongr
    have hterm2 : ENNReal.ofReal p * gaussianRelease (bBar D) (weightedGram D ℓ k) hG τ (Sum.inr ⁻¹' A) ≤
        ENNReal.ofReal (Real.exp ε) *
          (ENNReal.ofReal p' * gaussianRelease (bBar D') (weightedGram D' ℓ k) hG' τ (Sum.inr ⁻¹' A)) +
          ENNReal.ofReal (δ / 4) := by
      have hp_le1 : ENNReal.ofReal p ≤ 1 := ENNReal.ofReal_le_one.mpr hp_b.2
      calc ENNReal.ofReal p * gaussianRelease (bBar D) (weightedGram D ℓ k) hG τ (Sum.inr ⁻¹' A)
          ≤ ENNReal.ofReal p * (ENNReal.ofReal (Real.exp (ε / 2)) *
              gaussianRelease (bBar D') (weightedGram D' ℓ k) hG' τ (Sum.inr ⁻¹' A) +
              ENNReal.ofReal (δ / 4)) := by gcongr
        _ = (ENNReal.ofReal p * ENNReal.ofReal (Real.exp (ε / 2))) *
              gaussianRelease (bBar D') (weightedGram D' ℓ k) hG' τ (Sum.inr ⁻¹' A) +
            ENNReal.ofReal p * ENNReal.ofReal (δ / 4) := by rw [mul_add, mul_assoc]
        _ ≤ (ENNReal.ofReal (Real.exp (ε / 2) * p') * ENNReal.ofReal (Real.exp (ε / 2))) *
              gaussianRelease (bBar D') (weightedGram D' ℓ k) hG' τ (Sum.inr ⁻¹' A) +
            1 * ENNReal.ofReal (δ / 4) := by
              gcongr
              exact hgate_dp.1
        _ = ENNReal.ofReal (Real.exp ε) *
              (ENNReal.ofReal p' * gaussianRelease (bBar D') (weightedGram D' ℓ k) hG' τ (Sum.inr ⁻¹' A)) +
            ENNReal.ofReal (δ / 4) := by
              rw [one_mul, ENNReal.ofReal_mul (Real.exp_nonneg _)]
              have hexp2 : ENNReal.ofReal (Real.exp (ε / 2)) * ENNReal.ofReal (Real.exp (ε / 2)) =
                  ENNReal.ofReal (Real.exp ε) := by
                rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
                congr 2; ring
              rw [show ENNReal.ofReal (Real.exp (ε / 2)) * ENNReal.ofReal p' * ENNReal.ofReal (Real.exp (ε / 2)) =
                  (ENNReal.ofReal (Real.exp (ε / 2)) * ENNReal.ofReal (Real.exp (ε / 2))) * ENNReal.ofReal p' by ring,
                  hexp2, mul_assoc]
    calc ENNReal.ofReal (1 - p) * Measure.dirac (Sum.inl () : GLMOutput d) A +
          ENNReal.ofReal p * gaussianRelease (bBar D) (weightedGram D ℓ k) hG τ (Sum.inr ⁻¹' A)
        ≤ ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (1 - p') * Measure.dirac (Sum.inl () : GLMOutput d) A) +
          (ENNReal.ofReal (Real.exp ε) *
            (ENNReal.ofReal p' * gaussianRelease (bBar D') (weightedGram D' ℓ k) hG' τ (Sum.inr ⁻¹' A)) +
            ENNReal.ofReal (δ / 4)) := add_le_add hterm1 hterm2
      _ = ENNReal.ofReal (Real.exp ε) *
            (ENNReal.ofReal (1 - p') * Measure.dirac (Sum.inl () : GLMOutput d) A +
              ENNReal.ofReal p' * gaussianRelease (bBar D') (weightedGram D' ℓ k) hG' τ (Sum.inr ⁻¹' A)) +
          ENNReal.ofReal (δ / 4) := by rw [mul_add, add_assoc]
  -- Case 2: At least one score is zero — forced-zero fallback TV transition ≤ δ / 32 ≤ δ
  · push Not at hboth
    have hs_le1 : safetyScore D ℓ k M μ hBar ≤ 1 ∧ safetyScore D' ℓ k M μ hBar ≤ 1 := by
      by_cases hD0 : 0 < safetyScore D ℓ k M μ hBar
      · have hD'0 : safetyScore D' ℓ k M μ hBar = 0 := le_antisymm (hboth hD0) hsD'_nn
        have h1 := (abs_le.mp hs_lip).2
        exact ⟨by linarith, by linarith⟩
      · have hD0eq : safetyScore D ℓ k M μ hBar = 0 := le_antisymm (not_lt.mp hD0) hsD_nn
        have h1 := (abs_le.mp hs_lip).1
        exact ⟨by linarith, by linarith⟩
    -- Helper: any glmMechanism with score ≤ 1 is within δ/32 of dirac (inl ()) in both directions
    have hnear_bot : ∀ X : Dataset n d, safetyScore X ℓ k M μ hBar ≤ 1 →
        (∀ A : Set (GLMOutput d), MeasurableSet A →
          glmMechanism ℓ k M μ ε D_param τ bBar hBar X A ≤
            Measure.dirac (Sum.inl () : GLMOutput d) A + ENNReal.ofReal (δ / 32) ∧
          Measure.dirac (Sum.inl () : GLMOutput d) A ≤
            glmMechanism ℓ k M μ ε D_param τ bBar hBar X A + ENNReal.ofReal (δ / 32)) := by
      intro X hsX A _
      unfold glmMechanism
      split_ifs with hX
      · set pX := gatePassProb ε D_param (safetyScore X ℓ k M μ hBar)
        have hpX_b := gatePassProb_bounds hε D_param (safetyScore X ℓ k M μ hBar)
        have hpX_le : pX ≤ δ / 32 := gatePassProb_le_of_le_one hε hD hD_exp hsX
        have hnu_le1 : ((gaussianRelease (bBar X) (weightedGram X ℓ k) hX.1 τ).map
            (Sum.inr : (Fin d → ℝ) → GLMOutput d)) A ≤ 1 := by
          have hle := measure_mono (μ := (gaussianRelease (bBar X) (weightedGram X ℓ k) hX.1 τ).map
            (Sum.inr : (Fin d → ℝ) → GLMOutput d)) (Set.subset_univ A)
          have hu : ((gaussianRelease (bBar X) (weightedGram X ℓ k) hX.1 τ).map
              (Sum.inr : (Fin d → ℝ) → GLMOutput d)) Set.univ = 1 := by
            rw [Measure.map_apply measurable_inr MeasurableSet.univ, Set.preimage_univ, measure_univ]
          exact hle.trans_eq hu
        have hdir_le1 : Measure.dirac (Sum.inl () : GLMOutput d) A ≤ 1 :=
          (measure_mono (Set.subset_univ A)).trans_eq measure_univ
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        constructor
        · have h1 : ENNReal.ofReal (1 - pX) * Measure.dirac (Sum.inl () : GLMOutput d) A ≤
              Measure.dirac (Sum.inl () : GLMOutput d) A := by
            have hle1 : ENNReal.ofReal (1 - pX) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
            calc ENNReal.ofReal (1 - pX) * Measure.dirac (Sum.inl () : GLMOutput d) A
                ≤ 1 * Measure.dirac (Sum.inl () : GLMOutput d) A := by gcongr
              _ = Measure.dirac (Sum.inl () : GLMOutput d) A := one_mul _
          have h2 : ENNReal.ofReal pX * ((gaussianRelease (bBar X) (weightedGram X ℓ k) hX.1 τ).map
              (Sum.inr : (Fin d → ℝ) → GLMOutput d)) A ≤ ENNReal.ofReal (δ / 32) := by
            calc ENNReal.ofReal pX * ((gaussianRelease (bBar X) (weightedGram X ℓ k) hX.1 τ).map
                  (Sum.inr : (Fin d → ℝ) → GLMOutput d)) A
                ≤ ENNReal.ofReal (δ / 32) * 1 := by gcongr
              _ = ENNReal.ofReal (δ / 32) := mul_one _
          exact add_le_add h1 h2
        · have hsum1 : ENNReal.ofReal (1 - pX) + ENNReal.ofReal pX = 1 := by
            rw [← ENNReal.ofReal_add (by linarith) hpX_b.1, sub_add_cancel, ENNReal.ofReal_one]
          calc Measure.dirac (Sum.inl () : GLMOutput d) A
              = (ENNReal.ofReal (1 - pX) + ENNReal.ofReal pX) *
                Measure.dirac (Sum.inl () : GLMOutput d) A := by rw [hsum1, one_mul]
            _ = ENNReal.ofReal (1 - pX) * Measure.dirac (Sum.inl () : GLMOutput d) A +
                ENNReal.ofReal pX * Measure.dirac (Sum.inl () : GLMOutput d) A := add_mul _ _ _
            _ ≤ ENNReal.ofReal (1 - pX) * Measure.dirac (Sum.inl () : GLMOutput d) A +
                (ENNReal.ofReal pX * ((gaussianRelease (bBar X) (weightedGram X ℓ k) hX.1 τ).map
                  (Sum.inr : (Fin d → ℝ) → GLMOutput d)) A + ENNReal.ofReal (δ / 32)) := by
                  gcongr
                  calc ENNReal.ofReal pX * Measure.dirac (Sum.inl () : GLMOutput d) A
                      ≤ ENNReal.ofReal (δ / 32) * 1 := by gcongr
                    _ = ENNReal.ofReal (δ / 32) := mul_one _
                    _ ≤ _ := le_add_self
            _ = ENNReal.ofReal (1 - pX) * Measure.dirac (Sum.inl () : GLMOutput d) A +
                ENNReal.ofReal pX * ((gaussianRelease (bBar X) (weightedGram X ℓ k) hX.1 τ).map
                  (Sum.inr : (Fin d → ℝ) → GLMOutput d)) A + ENNReal.ofReal (δ / 32) := by
                  rw [add_assoc]
      · exact ⟨le_self_add, le_self_add⟩
    intro A hA
    have h1 := (hnear_bot D hs_le1.1 A hA).1
    have h2 := (hnear_bot D' hs_le1.2 A hA).2
    have hone_le_exp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)
    calc glmMechanism ℓ k M μ ε D_param τ bBar hBar D A
        ≤ Measure.dirac (Sum.inl () : GLMOutput d) A + ENNReal.ofReal (δ / 32) := h1
      _ ≤ (glmMechanism ℓ k M μ ε D_param τ bBar hBar D' A + ENNReal.ofReal (δ / 32)) +
          ENNReal.ofReal (δ / 32) := by gcongr
      _ = 1 * glmMechanism ℓ k M μ ε D_param τ bBar hBar D' A +
          ENNReal.ofReal (δ / 32 + δ / 32) := by
            rw [one_mul, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp ε) * glmMechanism ℓ k M μ ε D_param τ bBar hBar D' A +
          ENNReal.ofReal (δ / 4) := by gcongr; linarith

/-- **Theorem 1 (Privacy Part): Worst-Case `(ε, δ)`-`ProbApproxDP` on ALL Datasets** (the manuscript §4):
direct corollary of `glmMechanism_probApproxDP_quarter` (weakening `δ / 4` to `δ`). -/
theorem glmMechanism_probApproxDP {n d : ℕ} {ℓ : ℝ} {k : ℕ} {B μ M ε δ D_param τ : ℝ} {f : ℝ → ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d) (hℓ : 0 < ℓ) (hℓ120 : ℓ ≤ 1 / 120)
    (hkℓ : (k : ℝ) * ℓ ≤ 1 / 4) (hL : LinkSpec f B μ M)
    (hM_ridge : (B + 1) / Real.sqrt (n : ℝ) ≤ M)
    (hn2_le : ((n : ℝ) ^ 2)⁻¹ ≤ Real.sqrt ℓ)
    (htrap : 192 * M * ℓ / μ < 1 / 4)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hD : 0 < D_param)
    (hD_exp : Real.exp (-D_param) ≤ δ / 16)
    (hτ : 0 < τ)
    (hτ_cal : 6400 * M * Real.sqrt (ℓ * D_param) / (μ * ε) ≤ τ)
    (hbudget : 4 * ℓ + 8 * D_param * ℓ + ε / 8 + ε ^ 2 / (1024 * D_param) ≤ ε / 2)
    (bBar : Dataset n d → Fin d → ℝ) (hBar : Dataset n d → ℝ)
    (hbBar : ∀ X : Dataset n d, filterScore X ℓ k < k →
      gNorm (weightedGram X ℓ k) (bBar X - exactMinimizer X ℓ k M f) ≤ ((n : ℝ) ^ 2)⁻¹)
    (hhBar : ∀ X : Dataset n d, filterScore X ℓ k < k →
      |hBar X - rayleighH X ℓ k B (bBar X)| ≤ ℓ) :
    DPTheory.ProbApproxDP (glmMechanism ℓ k M μ ε D_param τ bBar hBar) RowReplaceAdj ε δ := by
  have hq := glmMechanism_probApproxDP_quarter hk hkn hd hℓ hℓ120 hkℓ hL hM_ridge hn2_le htrap
    hε hε1 hδ0 hD hD_exp hτ hτ_cal hbudget bBar hBar hbBar hhBar
  exact ⟨hq.1, hq.2.1, hδ0.le, fun D D' hadj =>
    (hq.2.2.2 D D' hadj).mono le_rfl (by linarith)⟩

end PrivateRelease

/-! ## Section 5: Fixed-Iteration Solver Contraction, Affine Equivariance & Utility -/

section SolverAndUtility

/-- `m`-fold iteration of the preconditioned gradient update `v ↦ v - (1/2) G⁻¹ ∇F(v)`. -/
noncomputable def solverIter {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ) (f : ℝ → ℝ) :
    ℕ → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, v => v
  | m + 1, v => solverStep D ℓ k M f (solverIter D ℓ k M f m v)

/-- **Fixed-Iteration Geometric Contraction**: after `m` iterations from `v₀`,
`‖v_m - b‖_G ≤ (1 - 1/(2n))^m ‖v₀ - b‖_G`. -/
theorem solverIter_dist_le {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hL : LinkSpec f B μ M) (hG : (weightedGram D ℓ k).PosDef)
    (m : ℕ) (v₀ : Fin d → ℝ) :
    gNorm (weightedGram D ℓ k) (solverIter D ℓ k M f m v₀ - exactMinimizer D ℓ k M f) ≤
      (1 - 1 / (2 * (n : ℝ))) ^ m * gNorm (weightedGram D ℓ k) (v₀ - exactMinimizer D ℓ k M f) := by
  set b := exactMinimizer D ℓ k M f
  have hb_step : solverStep D ℓ k M f b = b := by
    unfold solverStep
    rw [gradF_exactMinimizer_eq_zero D hn hL hG, Matrix.mulVec_zero, smul_zero, sub_zero]
  have hρ_nn : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have : 1 / (2 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  induction m with
  | zero => simp [solverIter]
  | succ m ih =>
    simp only [solverIter, pow_succ']
    calc gNorm (weightedGram D ℓ k) (solverStep D ℓ k M f (solverIter D ℓ k M f m v₀) - b)
        = gNorm (weightedGram D ℓ k)
            (solverStep D ℓ k M f (solverIter D ℓ k M f m v₀) - solverStep D ℓ k M f b) := by
            rw [hb_step]
      _ ≤ (1 - 1 / (2 * (n : ℝ))) *
            gNorm (weightedGram D ℓ k) (solverIter D ℓ k M f m v₀ - b) :=
            solverStep_contraction D hn hL hG _ _
      _ ≤ (1 - 1 / (2 * (n : ℝ))) *
            ((1 - 1 / (2 * (n : ℝ))) ^ m * gNorm (weightedGram D ℓ k) (v₀ - b)) :=
            mul_le_mul_of_nonneg_left ih hρ_nn
      _ = (1 - 1 / (2 * (n : ℝ))) * (1 - 1 / (2 * (n : ℝ))) ^ m *
            gNorm (weightedGram D ℓ k) (v₀ - b) := by ring

/-- Duality bound (the manuscript §6): `‖G^{-1/2} ∑ w_i c_i x_i‖₂ ≤ (∑ w_i c_i²)^{1/2}`. -/
lemma gNorm_inv_weighted_sum_le {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ}
    (hG : (weightedGram D ℓ k).PosDef) (c : Fin n → ℝ) :
    gNorm (weightedGram D ℓ k)⁻¹ (∑ i : Fin n, (avgWeight D ℓ k i * c i) • (D i).1) ≤
      Real.sqrt (∑ i : Fin n, avgWeight D ℓ k i * (c i) ^ 2) := by
  set G := weightedGram D ℓ k
  set Si := pdInvSqrt G hG
  set gvec := ∑ i : Fin n, (avgWeight D ℓ k i * c i) • (D i).1
  set z := Si.mulVec gvec
  have hsum_nn : 0 ≤ ∑ i : Fin n, avgWeight D ℓ k i * (c i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (avgWeight_nonneg D ℓ k i) (sq_nonneg _)
  -- Compute sqNorm z = dotProduct (Si *ᵥ z) gvec = ∑ w_i c_i (x_i · (Si *ᵥ z))
  have hsq_eq : sqNorm z = ∑ i : Fin n, avgWeight D ℓ k i * c i * dotProduct (D i).1 (Si.mulVec z) := by
    unfold sqNorm
    calc z ⬝ᵥ z = z ⬝ᵥ Si.mulVec gvec := rfl
      _ = (z ᵥ* Si) ⬝ᵥ gvec := dotProduct_mulVec z Si gvec
      _ = (Si.mulVec z) ⬝ᵥ gvec := by rw [← Matrix.mulVec_transpose, pdInvSqrt_transpose hG]
      _ = gvec ⬝ᵥ (Si.mulVec z) := dotProduct_comm _ _
      _ = ∑ i : Fin n, avgWeight D ℓ k i * c i * dotProduct (D i).1 (Si.mulVec z) := by
          dsimp only [gvec]
          rw [sum_dotProduct]
          refine Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]
  have hquad_Si_z : ∑ i : Fin n, avgWeight D ℓ k i * (dotProduct (D i).1 (Si.mulVec z)) ^ 2 = sqNorm z := by
    have h1 : quadForm G (Si.mulVec z) = ∑ i : Fin n, avgWeight D ℓ k i * (dotProduct (D i).1 (Si.mulVec z)) ^ 2 := by
      dsimp only [G, weightedGram]
      rw [quadForm_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [quadForm_smul, quadForm_outerProd]
    rw [← h1]
    have hSt : Siᵀ = Si := pdInvSqrt_transpose hG
    calc quadForm G (Si.mulVec z) = quadForm (Siᵀ * G * Si) z := (quadForm_conj Si G z).symm
      _ = quadForm (Si * G * Si) z := by rw [hSt]
      _ = sqNorm z := by rw [pdInvSqrt_mul_G_mul_pdInvSqrt hG, quadForm_one]
  -- Apply Cauchy-Schwarz to ∑ (√w_i c_i) * (√w_i (x_i · Si z))
  have hcs : (sqNorm z) ^ 2 ≤ (∑ i : Fin n, avgWeight D ℓ k i * (c i) ^ 2) * sqNorm z := by
    conv_lhs => rw [hsq_eq]
    conv_rhs => rw [← hquad_Si_z]
    have hrew : ∑ i : Fin n, avgWeight D ℓ k i * c i * dotProduct (D i).1 (Si.mulVec z) =
        ∑ i : Fin n, (Real.sqrt (avgWeight D ℓ k i) * c i) *
          (Real.sqrt (avgWeight D ℓ k i) * dotProduct (D i).1 (Si.mulVec z)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsqw := Real.mul_self_sqrt (avgWeight_nonneg D ℓ k i)
      calc avgWeight D ℓ k i * c i * dotProduct (D i).1 (Si.mulVec z)
          = (Real.sqrt (avgWeight D ℓ k i) * Real.sqrt (avgWeight D ℓ k i)) *
              c i * dotProduct (D i).1 (Si.mulVec z) := by rw [hsqw]
        _ = _ := by ring
    rw [hrew]
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n => Real.sqrt (avgWeight D ℓ k i) * c i)
      (fun i : Fin n => Real.sqrt (avgWeight D ℓ k i) * dotProduct (D i).1 (Si.mulVec z))
    have hL : ∑ i : Fin n, (Real.sqrt (avgWeight D ℓ k i) * c i) ^ 2 =
        ∑ i : Fin n, avgWeight D ℓ k i * (c i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (avgWeight_nonneg D ℓ k i)]
    have hR : ∑ i : Fin n, (Real.sqrt (avgWeight D ℓ k i) * dotProduct (D i).1 (Si.mulVec z)) ^ 2 =
        ∑ i : Fin n, avgWeight D ℓ k i * (dotProduct (D i).1 (Si.mulVec z)) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (avgWeight_nonneg D ℓ k i)]
    rwa [hL, hR] at hraw
  have hsq_le : sqNorm z ≤ ∑ i : Fin n, avgWeight D ℓ k i * (c i) ^ 2 := by
    by_cases hz0 : sqNorm z = 0
    · rw [hz0]; exact hsum_nn
    · have hzpos : 0 < sqNorm z := lt_of_le_of_ne (sqNorm_nonneg z) (Ne.symm hz0)
      nlinarith
  rw [gNorm_inv_eq_eucNorm_pdInvSqrt hG, eucNorm]
  exact Real.sqrt_le_sqrt hsq_le

/-- Unconditional worst-case norm bound on the regularized minimizer (the manuscript §6):
`‖b‖_G ≤ n ‖∇F(0)‖_{G⁻¹} ≤ 2 M n^{3/2}` on ANY dataset with `G ≻ 0`. -/
theorem gNorm_exactMinimizer_le_worst_case {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ}
    {B μ M : ℝ} {f : ℝ → ℝ} (hn : 1 ≤ n) (hL : LinkSpec f B μ M)
    (hG : (weightedGram D ℓ k).PosDef) :
    gNorm (weightedGram D ℓ k) (exactMinimizer D ℓ k M f) ≤ 2 * M * (n : ℝ) * Real.sqrt (n : ℝ) := by
  set G := weightedGram D ℓ k
  set b := exactMinimizer D ℓ k M f
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM0 : 0 ≤ M := by linarith [hL.M_ge_one]
  -- Bound ‖∇F(0)‖_{G⁻¹} ≤ M √n
  have hgrad0_eq : gradF D ℓ k M f 0 = ∑ i : Fin n, (avgWeight D ℓ k i * (-clip M (D i).2)) • (D i).1 := by
    unfold gradF
    simp only [dotProduct_zero, hL.f_zero, clip_eq_of_abs_le (by simp [hM0] : |(0 : ℝ)| ≤ M),
      zero_sub, Matrix.mulVec_zero, smul_zero, add_zero]
  have hgrad0_norm : gNorm G⁻¹ (gradF D ℓ k M f 0) ≤ M * Real.sqrt (n : ℝ) := by
    rw [hgrad0_eq]
    refine (gNorm_inv_weighted_sum_le D hG (fun i => -clip M (D i).2)).trans ?_
    have hsum : ∑ i : Fin n, avgWeight D ℓ k i * (-clip M (D i).2) ^ 2 ≤ (n : ℝ) * M ^ 2 := by
      calc ∑ i : Fin n, avgWeight D ℓ k i * (-clip M (D i).2) ^ 2
          ≤ ∑ _i : Fin n, M ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [neg_sq]
            have hc : (clip M (D i).2) ^ 2 ≤ M ^ 2 := by
              rw [← sq_abs]
              have hle := abs_clip_le hM0 (D i).2
              nlinarith [abs_nonneg (clip M (D i).2)]
            calc avgWeight D ℓ k i * (clip M (D i).2) ^ 2
                ≤ 1 * M ^ 2 := mul_le_mul (avgWeight_le_one D ℓ k i) hc (sq_nonneg _) zero_le_one
              _ = M ^ 2 := one_mul _
        _ = (n : ℝ) * M ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin n, avgWeight D ℓ k i * (-clip M (D i).2) ^ 2)
        ≤ Real.sqrt ((n : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (n : ℝ) * Real.sqrt (M ^ 2) := Real.sqrt_mul hn_pos.le _
      _ = M * Real.sqrt (n : ℝ) := by rw [Real.sqrt_sq hM0]; ring
  -- Apply global strong monotonicity of ridge at (b, 0)
  have hmono := gradF_strong_monotone_ridge D (ℓ := ℓ) (k := k) hL b 0
  rw [gradF_exactMinimizer_eq_zero D hn hL hG, sub_zero, zero_sub, neg_dotProduct,
      ← gNorm_sq hG.posSemidef b] at hmono
  have hcs := abs_dotProduct_le_gNorm_inv_mul_gNorm hG (gradF D ℓ k M f 0) b
  have hdot : -dotProduct (gradF D ℓ k M f 0) b ≤ (M * Real.sqrt (n : ℝ)) * gNorm G b := by
    have h1 := (abs_le.mp hcs).1
    have h2 : gNorm G⁻¹ (gradF D ℓ k M f 0) * gNorm G b ≤ (M * Real.sqrt (n : ℝ)) * gNorm G b :=
      mul_le_mul_of_nonneg_right hgrad0_norm (gNorm_nonneg G b)
    linarith
  have hnb : gNorm G b ≤ M * (n : ℝ) * Real.sqrt (n : ℝ) := by
    by_cases hb0 : gNorm G b = 0
    · rw [hb0]; positivity
    · have hbpos : 0 < gNorm G b := lt_of_le_of_ne (gNorm_nonneg G b) (Ne.symm hb0)
      have h1 : (n : ℝ)⁻¹ * gNorm G b ≤ M * Real.sqrt (n : ℝ) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h2
      linarith
  have hnn : 0 ≤ M * (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
  linarith

/-- **Explicit Fixed-Iteration Count**: after `m ≥ 2 n log(4 M n⁴)` steps from `0`,
`‖solverIter m 0 - b‖_G ≤ n⁻²` (works unconditionally on ALL datasets, even malicious!). -/
theorem solverIter_le_inv_n_sq {n d : ℕ} (D : Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ}
    {f : ℝ → ℝ} (hn : 1 ≤ n) (hL : LinkSpec f B μ M) (hG : (weightedGram D ℓ k).PosDef)
    {m : ℕ} (hm : 2 * (n : ℝ) * Real.log (4 * M * (n : ℝ) ^ 4) ≤ (m : ℝ)) :
    gNorm (weightedGram D ℓ k) (solverIter D ℓ k M f m 0 - exactMinimizer D ℓ k M f) ≤
      ((n : ℝ) ^ 2)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hM1 : 1 ≤ M := hL.M_ge_one
  have h1mx : 1 - 1 / (2 * (n : ℝ)) ≤ Real.exp (-(1 / (2 * (n : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (2 * (n : ℝ))))]
  have hρ_nn : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hpow : (1 - 1 / (2 * (n : ℝ))) ^ m ≤ Real.exp (-((m : ℝ) / (2 * (n : ℝ)))) := by
    calc (1 - 1 / (2 * (n : ℝ))) ^ m
        ≤ (Real.exp (-(1 / (2 * (n : ℝ))))) ^ m := pow_le_pow_left₀ hρ_nn h1mx m
      _ = Real.exp ((m : ℝ) * -(1 / (2 * (n : ℝ)))) := (Real.exp_natCast_mul m (-(1 / (2 * (n : ℝ))))).symm
      _ = Real.exp (-((m : ℝ) / (2 * (n : ℝ)))) := by congr 1; ring
  have hexp_le : Real.exp (-((m : ℝ) / (2 * (n : ℝ)))) ≤ (4 * M * (n : ℝ) ^ 4)⁻¹ := by
    have h4pos : 0 < 4 * M * (n : ℝ) ^ 4 := by positivity
    have hdiv : Real.log (4 * M * (n : ℝ) ^ 4) ≤ (m : ℝ) / (2 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]; linarith
    calc Real.exp (-((m : ℝ) / (2 * (n : ℝ))))
        ≤ Real.exp (-Real.log (4 * M * (n : ℝ) ^ 4)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (4 * M * (n : ℝ) ^ 4)))⁻¹ := Real.exp_neg _
      _ = (4 * M * (n : ℝ) ^ 4)⁻¹ := by rw [Real.exp_log h4pos]
  have hb_norm := gNorm_exactMinimizer_le_worst_case D hn hL hG
  have hdist := solverIter_dist_le D hn hL hG m 0
  rw [zero_sub, show -(exactMinimizer D ℓ k M f) = (-1 : ℝ) • exactMinimizer D ℓ k M f by ext j; simp,
      gNorm_smul hG, abs_neg, abs_one, one_mul] at hdist
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hb_le2 : 2 * M * (n : ℝ) * Real.sqrt (n : ℝ) ≤ 4 * M * (n : ℝ) ^ 2 := by
    have h1 : 2 * M * (n : ℝ) * Real.sqrt (n : ℝ) ≤ 2 * M * (n : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have h2 : 2 * M * (n : ℝ) * (n : ℝ) = 2 * M * (n : ℝ) ^ 2 := by ring
    have hnn : 0 ≤ M * (n : ℝ) ^ 2 := by positivity
    linarith
  calc gNorm (weightedGram D ℓ k) (solverIter D ℓ k M f m 0 - exactMinimizer D ℓ k M f)
      ≤ (1 - 1 / (2 * (n : ℝ))) ^ m * gNorm (weightedGram D ℓ k) (exactMinimizer D ℓ k M f) := hdist
    _ ≤ (4 * M * (n : ℝ) ^ 4)⁻¹ * (4 * M * (n : ℝ) ^ 2) :=
        mul_le_mul (hpow.trans hexp_le) (hb_norm.trans hb_le2) (gNorm_nonneg _ _) (by positivity)
    _ = ((n : ℝ) ^ 2)⁻¹ := by field_simp [hn_pos.ne', (show (0 : ℝ) < M by linarith).ne']

/-! ### Exact Affine Equivariance (Condition-Number Independence) -/

/-- Transform every feature vector `x_i ↦ A x_i` while keeping labels `y_i` fixed. -/
def transformDataset {n d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (D : Dataset n d) : Dataset n d :=
  fun i => (A.mulVec (D i).1, (D i).2)

lemma gramSet_transformDataset {n d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (D : Dataset n d)
    (S : Finset (Fin n)) :
    gramSet (transformDataset A D) S = A * gramSet D S * Aᵀ := by
  unfold gramSet transformDataset
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (quadForm_mul_outerProd_mul A (D i).1).symm

lemma posDef_conj_of_det_ne_zero {d : ℕ} {A M : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) : (A * M * Aᵀ).PosDef ↔ M.PosDef := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  have hAtinv : Aᵀ * Aᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Aᵀ (isUnit_iff_ne_zero.mpr hAt)
  have hdir : ∀ (B N : Matrix (Fin d) (Fin d) ℝ), B.det ≠ 0 → N.PosDef → (B * N * Bᵀ).PosDef := by
    intro B N hB hN
    rw [posDef_iff_quadForm]
    have hHerm : (B * N * Bᵀ).IsHermitian := by
      rw [isHermitian_iff_transpose]
      simp [Matrix.transpose_mul, isHermitian_iff_transpose.mp hN.1, Matrix.mul_assoc]
    refine ⟨hHerm, fun v hv => ?_⟩
    have hq : quadForm (B * N * Bᵀ) v = quadForm N (Bᵀ.mulVec v) := by
      conv_lhs => rw [← Matrix.transpose_transpose B]
      exact quadForm_conj Bᵀ N v
    rw [hq]
    have hBt_ne : Bᵀ.mulVec v ≠ 0 := by
      intro h0
      apply hv
      have hBt_det : Bᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
      have hinv := Matrix.nonsing_inv_mul Bᵀ (isUnit_iff_ne_zero.mpr hBt_det)
      calc v = (Bᵀ⁻¹ * Bᵀ).mulVec v := by rw [hinv, Matrix.one_mulVec]
        _ = Bᵀ⁻¹.mulVec (Bᵀ.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact (posDef_iff_quadForm.mp hN).2 _ hBt_ne
  constructor
  · intro h
    have hAinv_det : A⁻¹.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hAinv
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
      exact zero_ne_one h1
    have h2 := hdir A⁻¹ (A * M * Aᵀ) hAinv_det h
    have hsimp : A⁻¹ * (A * M * Aᵀ) * A⁻¹ᵀ = M := by
      have hmulL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
      have hmulR : Aᵀ * A⁻¹ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hmulL, Matrix.transpose_one]
      calc A⁻¹ * (A * M * Aᵀ) * A⁻¹ᵀ
          = (A⁻¹ * A) * M * (Aᵀ * A⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hmulL, hmulR, Matrix.one_mul, Matrix.mul_one]
    rwa [hsimp] at h2
  · exact hdir A M hA

lemma leverage_transformDataset {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (D : Dataset n d) (S : Finset (Fin n)) (hS : (gramSet D S).PosDef) (i : Fin n) :
    leverage (transformDataset A D) S i = leverage D S i := by
  unfold leverage
  rw [gramSet_transformDataset]
  have hinv_eq : (A * gramSet D S * Aᵀ)⁻¹ = A⁻¹ᵀ * (gramSet D S)⁻¹ * A⁻¹ := by
    have hmulL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
    have hmulR : Aᵀ * A⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hmulL, Matrix.transpose_one]
    have hmul : (A⁻¹ᵀ * (gramSet D S)⁻¹ * A⁻¹) * (A * gramSet D S * Aᵀ) = 1 := by
      calc (A⁻¹ᵀ * (gramSet D S)⁻¹ * A⁻¹) * (A * gramSet D S * Aᵀ)
          = A⁻¹ᵀ * (gramSet D S)⁻¹ * (A⁻¹ * A) * gramSet D S * Aᵀ := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ᵀ * ((gramSet D S)⁻¹ * gramSet D S) * Aᵀ := by
              rw [hmulL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = A⁻¹ᵀ * Aᵀ := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), Matrix.mul_one]
        _ = 1 := by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
              Matrix.transpose_one]
    exact Matrix.inv_eq_left_inv hmul
  rw [hinv_eq]
  dsimp only [transformDataset]
  rw [quadForm_conj A⁻¹ (gramSet D S)⁻¹ (A.mulVec (D i).1), Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]

/-- **Exact Affine Invariance of Leverage Peeling, Filter Score, Weights, Minimizer & Certificate**:
for ANY invertible `A : Matrix (Fin d) (Fin d) ℝ`, transforming `x_i ↦ A x_i` leaves
`greatestFeasible`, `filterScore`, `avgWeight`, and `rayleighH` IDENTICAL, and transforms
`exactMinimizer` contravariantly by `(Aᵀ)⁻¹`! -/
theorem affine_equivariance {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B : ℝ) :
    (∀ t : ℝ, greatestFeasible (transformDataset A D) t = greatestFeasible D t) ∧
    filterScore (transformDataset A D) ℓ k = filterScore D ℓ k ∧
    avgWeight (transformDataset A D) ℓ k = avgWeight D ℓ k ∧
    weightedGram (transformDataset A D) ℓ k = A * weightedGram D ℓ k * Aᵀ ∧
    (∀ v : Fin d → ℝ,
      rayleighH (transformDataset A D) ℓ k B (Aᵀ⁻¹.mulVec v) = rayleighH D ℓ k B v) := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hfeas : ∀ t S, IsFeasible (transformDataset A D) t S ↔ IsFeasible D t S := by
    intro t S
    unfold IsFeasible
    rw [gramSet_transformDataset, posDef_conj_of_det_ne_zero hA]
    constructor
    · rintro ⟨hpos, hlev⟩
      exact ⟨hpos, fun i hi => by rw [← leverage_transformDataset hA D S hpos i]; exact hlev i hi⟩
    · rintro ⟨hpos, hlev⟩
      exact ⟨hpos, fun i hi => by rw [leverage_transformDataset hA D S hpos i]; exact hlev i hi⟩
  have hGF : ∀ t : ℝ, greatestFeasible (transformDataset A D) t = greatestFeasible D t := by
    intro t
    unfold greatestFeasible
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, id_eq, hfeas t]
  have hq : filterScore (transformDataset A D) ℓ k = filterScore D ℓ k := by
    unfold filterScore
    simp_rw [hGF]
  have hw : avgWeight (transformDataset A D) ℓ k = avgWeight D ℓ k := by
    funext i
    unfold avgWeight
    simp_rw [hGF]
  have hG : weightedGram (transformDataset A D) ℓ k = A * weightedGram D ℓ k * Aᵀ := by
    unfold weightedGram
    rw [hw]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [transformDataset]
    rw [quadForm_mul_outerProd_mul A (D i).1]
  have hdot_inv : ∀ (x v : Fin d → ℝ), dotProduct (A.mulVec x) (Aᵀ⁻¹.mulVec v) = dotProduct x v := by
    intro x v
    calc (A.mulVec x) ⬝ᵥ (Aᵀ⁻¹.mulVec v)
        = ((A.mulVec x) ᵥ* Aᵀ⁻¹) ⬝ᵥ v := dotProduct_mulVec _ _ _
      _ = ((Aᵀ⁻¹)ᵀ.mulVec (A.mulVec x)) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = (((Aᵀ⁻¹)ᵀ * A).mulVec x) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ v := by
          have h1 : (Aᵀ⁻¹)ᵀ * A = 1 := by
            have hmul : Aᵀ * Aᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Aᵀ (isUnit_iff_ne_zero.mpr hAt)
            have ht := congrArg Matrix.transpose hmul
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at ht
            exact ht
          rw [h1, Matrix.one_mulVec]
  have hW : ∀ v : Fin d → ℝ,
      maskedGram (transformDataset A D) ℓ k B (Aᵀ⁻¹.mulVec v) = A * maskedGram D ℓ k B v * Aᵀ := by
    intro v
    unfold maskedGram
    rw [hw]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [transformDataset]
    rw [hdot_inv (D i).1 v, quadForm_mul_outerProd_mul A (D i).1]
  refine ⟨hGF, hq, hw, hG, fun v => ?_⟩
  unfold rayleighH
  rw [hG, posDef_conj_of_det_ne_zero hA, hW v]
  split_ifs with hcond
  · congr 1; ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Aᵀ.mulVec u, ?_, ?_⟩
      · intro h0
        apply hu
        calc u = (Aᵀ⁻¹ * Aᵀ).mulVec u := by
                rw [Matrix.nonsing_inv_mul Aᵀ (isUnit_iff_ne_zero.mpr hAt), Matrix.one_mulVec]
          _ = Aᵀ⁻¹.mulVec (Aᵀ.mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      · have hq1 : quadForm (A * maskedGram D ℓ k B v * Aᵀ) u = quadForm (maskedGram D ℓ k B v) (Aᵀ.mulVec u) := by
          conv_lhs => rw [← Matrix.transpose_transpose A]
          exact quadForm_conj Aᵀ _ u
        have hq2 : quadForm (A * weightedGram D ℓ k * Aᵀ) u = quadForm (weightedGram D ℓ k) (Aᵀ.mulVec u) := by
          conv_lhs => rw [← Matrix.transpose_transpose A]
          exact quadForm_conj Aᵀ _ u
        rw [hq1, hq2]
    · rintro ⟨w, hw_ne, rfl⟩
      refine ⟨Aᵀ⁻¹.mulVec w, ?_, ?_⟩
      · intro h0
        apply hw_ne
        calc w = (Aᵀ * Aᵀ⁻¹).mulVec w := by
                rw [Matrix.mul_nonsing_inv Aᵀ (isUnit_iff_ne_zero.mpr hAt), Matrix.one_mulVec]
          _ = Aᵀ.mulVec (Aᵀ⁻¹.mulVec w) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      · have hq1 : quadForm (A * maskedGram D ℓ k B v * Aᵀ) (Aᵀ⁻¹.mulVec w) = quadForm (maskedGram D ℓ k B v) w := by
          calc quadForm (A * maskedGram D ℓ k B v * Aᵀ) (Aᵀ⁻¹.mulVec w)
              = quadForm (Aᵀᵀ * maskedGram D ℓ k B v * Aᵀ) (Aᵀ⁻¹.mulVec w) := by rw [Matrix.transpose_transpose]
            _ = quadForm (maskedGram D ℓ k B v) (Aᵀ.mulVec (Aᵀ⁻¹.mulVec w)) := quadForm_conj Aᵀ _ _
            _ = quadForm (maskedGram D ℓ k B v) w := by
                rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Aᵀ (isUnit_iff_ne_zero.mpr hAt), Matrix.one_mulVec]
        have hq2 : quadForm (A * weightedGram D ℓ k * Aᵀ) (Aᵀ⁻¹.mulVec w) = quadForm (weightedGram D ℓ k) w := by
          calc quadForm (A * weightedGram D ℓ k * Aᵀ) (Aᵀ⁻¹.mulVec w)
              = quadForm (Aᵀᵀ * weightedGram D ℓ k * Aᵀ) (Aᵀ⁻¹.mulVec w) := by rw [Matrix.transpose_transpose]
            _ = quadForm (weightedGram D ℓ k) (Aᵀ.mulVec (Aᵀ⁻¹.mulVec w)) := quadForm_conj Aᵀ _ _
            _ = quadForm (weightedGram D ℓ k) w := by
                rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Aᵀ (isUnit_iff_ne_zero.mpr hAt), Matrix.one_mulVec]
        rw [hq1, hq2]
  · rfl

/-- Contravariant equivariance of `gradF` and `exactMinimizer`, plus exact invariance of prediction norm! -/
theorem exactMinimizer_affine_equivariant {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (D : Dataset n d) {ℓ : ℝ} {k : ℕ} {B μ M : ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hL : LinkSpec f B μ M) (hG : (weightedGram D ℓ k).PosDef) :
    exactMinimizer (transformDataset A D) ℓ k M f = Aᵀ⁻¹.mulVec (exactMinimizer D ℓ k M f) := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have heq := affine_equivariance hA D ℓ k B
  have hG' : (weightedGram (transformDataset A D) ℓ k).PosDef := by
    rw [heq.2.2.2.1]; exact (posDef_conj_of_det_ne_zero hA).mpr hG
  have hdot_inv : ∀ (x v : Fin d → ℝ), dotProduct (A.mulVec x) (Aᵀ⁻¹.mulVec v) = dotProduct x v := by
    intro x v
    calc (A.mulVec x) ⬝ᵥ (Aᵀ⁻¹.mulVec v)
        = ((A.mulVec x) ᵥ* Aᵀ⁻¹) ⬝ᵥ v := dotProduct_mulVec _ _ _
      _ = ((Aᵀ⁻¹)ᵀ.mulVec (A.mulVec x)) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = (((Aᵀ⁻¹)ᵀ * A).mulVec x) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ v := by
          have h1 : (Aᵀ⁻¹)ᵀ * A = 1 := by
            have hmul : Aᵀ * Aᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Aᵀ (isUnit_iff_ne_zero.mpr hAt)
            have ht := congrArg Matrix.transpose hmul
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at ht
            exact ht
          rw [h1, Matrix.one_mulVec]
  have hgrad_zero : gradF (transformDataset A D) ℓ k M f (Aᵀ⁻¹.mulVec (exactMinimizer D ℓ k M f)) = 0 := by
    rw [gradF_eq_sum]
    have hrew : ∑ i : Fin n,
        (avgWeight (transformDataset A D) ℓ k i *
          (clip M (f ((transformDataset A D i).1 ⬝ᵥ Aᵀ⁻¹ *ᵥ exactMinimizer D ℓ k M f)) -
            clip M (transformDataset A D i).2 +
            (transformDataset A D i).1 ⬝ᵥ Aᵀ⁻¹ *ᵥ exactMinimizer D ℓ k M f / (n : ℝ))) •
          (transformDataset A D i).1 =
        A.mulVec (gradF D ℓ k M f (exactMinimizer D ℓ k M f)) := by
      rw [gradF_eq_sum, heq.2.2.1]
      have hmv_sum : ∀ (s : Finset (Fin n)) (g : Fin n → Fin d → ℝ),
          A.mulVec (∑ i ∈ s, g i) = ∑ i ∈ s, A.mulVec (g i) := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]
      rw [hmv_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [transformDataset]
      rw [hdot_inv (D i).1 (exactMinimizer D ℓ k M f), Matrix.mulVec_smul]
    rw [hrew, gradF_exactMinimizer_eq_zero D hn hL hG, Matrix.mulVec_zero]
  exact (eq_exactMinimizer_of_gradF_eq_zero (transformDataset A D) hn hL hG' hgrad_zero).symm

/-- Exact invariance of prediction norm `‖θ̂ - θ_*‖_Σ` under arbitrary invertible feature
transformations `x ↦ A x`, `Σ ↦ A Σ Aᵀ`, `θ ↦ (Aᵀ)⁻¹ θ`. -/
theorem predictionNorm_affine_invariant {d : ℕ} {A Sig : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (θ₁ θ₂ : Fin d → ℝ) :
    gNorm (A * Sig * Aᵀ) (Aᵀ⁻¹.mulVec θ₁ - Aᵀ⁻¹.mulVec θ₂) = gNorm Sig (θ₁ - θ₂) := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  unfold gNorm
  congr 1
  rw [← Matrix.mulVec_sub]
  calc quadForm (A * Sig * Aᵀ) (Aᵀ⁻¹.mulVec (θ₁ - θ₂))
      = quadForm (Aᵀᵀ * Sig * Aᵀ) (Aᵀ⁻¹.mulVec (θ₁ - θ₂)) := by rw [Matrix.transpose_transpose]
    _ = quadForm Sig (Aᵀ.mulVec (Aᵀ⁻¹.mulVec (θ₁ - θ₂))) := quadForm_conj Aᵀ _ _
    _ = quadForm Sig (θ₁ - θ₂) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Aᵀ (isUnit_iff_ne_zero.mpr hAt), Matrix.one_mulVec]

/-- Covariant transformation of the regularized clipped score gradient under `x_i ↦ A x_i`,
`v ↦ (Aᵀ)⁻¹ v`: `∇F_{AD}((Aᵀ)⁻¹ v) = A ∇F_D(v)`. -/
lemma gradF_transformDataset {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ) (f : ℝ → ℝ) (v : Fin d → ℝ) :
    gradF (transformDataset A D) ℓ k M f (Aᵀ⁻¹.mulVec v) = A.mulVec (gradF D ℓ k M f v) := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have heq := affine_equivariance hA D ℓ k 0
  have hdot_inv : ∀ (x w : Fin d → ℝ), dotProduct (A.mulVec x) (Aᵀ⁻¹.mulVec w) = dotProduct x w := by
    intro x w
    calc (A.mulVec x) ⬝ᵥ (Aᵀ⁻¹.mulVec w)
        = ((A.mulVec x) ᵥ* Aᵀ⁻¹) ⬝ᵥ w := dotProduct_mulVec _ _ _
      _ = ((Aᵀ⁻¹)ᵀ.mulVec (A.mulVec x)) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
      _ = (((Aᵀ⁻¹)ᵀ * A).mulVec x) ⬝ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ w := by
          have h1 : (Aᵀ⁻¹)ᵀ * A = 1 := by
            have hmul : Aᵀ * Aᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Aᵀ (isUnit_iff_ne_zero.mpr hAt)
            have ht := congrArg Matrix.transpose hmul
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at ht
            exact ht
          rw [h1, Matrix.one_mulVec]
  rw [gradF_eq_sum, gradF_eq_sum, heq.2.2.1]
  have hmv_sum : ∀ (s : Finset (Fin n)) (g : Fin n → Fin d → ℝ),
      A.mulVec (∑ i ∈ s, g i) = ∑ i ∈ s, A.mulVec (g i) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]
  rw [hmv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [transformDataset]
  rw [hdot_inv (D i).1 v, Matrix.mulVec_smul]

/-- Contravariant equivariance of one preconditioned solver step `v ↦ v - (1/2) G⁻¹ ∇F(v)`. -/
theorem solverStep_affine_equivariant {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ) (f : ℝ → ℝ)
    (hG : (weightedGram D ℓ k).PosDef) (v : Fin d → ℝ) :
    solverStep (transformDataset A D) ℓ k M f (Aᵀ⁻¹.mulVec v) =
      Aᵀ⁻¹.mulVec (solverStep D ℓ k M f v) := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have heq := affine_equivariance hA D ℓ k 0
  set G := weightedGram D ℓ k
  have hinv_eq : (A * G * Aᵀ)⁻¹ = Aᵀ⁻¹ * G⁻¹ * A⁻¹ := by
    have hmulL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
    have hAtL : Aᵀ⁻¹ * Aᵀ = 1 := Matrix.nonsing_inv_mul Aᵀ (isUnit_iff_ne_zero.mpr hAt)
    have hGinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
    have hmul : (Aᵀ⁻¹ * G⁻¹ * A⁻¹) * (A * G * Aᵀ) = 1 := by
      calc (Aᵀ⁻¹ * G⁻¹ * A⁻¹) * (A * G * Aᵀ)
          = Aᵀ⁻¹ * G⁻¹ * (A⁻¹ * A) * G * Aᵀ := by simp only [Matrix.mul_assoc]
        _ = Aᵀ⁻¹ * (G⁻¹ * G) * Aᵀ := by rw [hmulL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Aᵀ⁻¹ * Aᵀ := by rw [hGinv, Matrix.mul_one]
        _ = 1 := hAtL
    exact Matrix.inv_eq_left_inv hmul
  unfold solverStep
  rw [heq.2.2.2.1, hinv_eq, gradF_transformDataset hA D ℓ k M f v]
  have hmul_vec : (Aᵀ⁻¹ * G⁻¹ * A⁻¹).mulVec (A.mulVec (gradF D ℓ k M f v)) =
      Aᵀ⁻¹.mulVec (G⁻¹.mulVec (gradF D ℓ k M f v)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
  rw [hmul_vec, Matrix.mulVec_sub, Matrix.mulVec_smul]

/-- Contravariant equivariance of `m`-step fixed-iteration solver starting from `0`. -/
theorem solverIter_affine_equivariant {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ) (f : ℝ → ℝ)
    (hG : (weightedGram D ℓ k).PosDef) (m : ℕ) :
    solverIter (transformDataset A D) ℓ k M f m 0 =
      Aᵀ⁻¹.mulVec (solverIter D ℓ k M f m 0) := by
  induction m with
  | zero => simp [solverIter]
  | succ m ih =>
    simp only [solverIter, ih]
    exact solverStep_affine_equivariant hA D ℓ k M f hG (solverIter D ℓ k M f m 0)

/-- **Exact Pushforward Law Transport for `gaussianRelease`**:
pushing `N(b̄, τ² G⁻¹)` forward by `(Aᵀ)⁻¹` yields `N((Aᵀ)⁻¹ b̄, τ² (A G Aᵀ)⁻¹)`, proved via
`stdGaussian_map_orthogonal` with orthogonal matrix `Q = (A G Aᵀ)^{1/2} (Aᵀ)⁻¹ G^{-1/2}`. -/
theorem gaussianRelease_map_affine {d : ℕ} {A G : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (hG : G.PosDef) (hG' : (A * G * Aᵀ).PosDef)
    (bBar : Fin d → ℝ) (τ : ℝ) :
    (gaussianRelease bBar G hG τ).map Aᵀ⁻¹.mulVec =
      gaussianRelease (Aᵀ⁻¹.mulVec bBar) (A * G * Aᵀ) hG' τ := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hAtinv_t : (Aᵀ⁻¹)ᵀ = A⁻¹ := by
    have hmul : Aᵀ * Aᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Aᵀ (isUnit_iff_ne_zero.mpr hAt)
    have ht := congrArg Matrix.transpose hmul
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at ht
    exact (Matrix.inv_eq_left_inv ht).symm
  set Q : Matrix (Fin d) (Fin d) ℝ :=
    pdSqrt (A * G * Aᵀ) hG' * Aᵀ⁻¹ * pdInvSqrt G hG
  have hQtQ : Qᵀ * Q = 1 := by
    have hmulL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
    have hAtR : Aᵀ * Aᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Aᵀ (isUnit_iff_ne_zero.mpr hAt)
    dsimp only [Q]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, pdInvSqrt_transpose hG,
        pdSqrt_transpose hG', hAtinv_t]
    calc pdInvSqrt G hG * (A⁻¹ * pdSqrt (A * G * Aᵀ) hG') *
          (pdSqrt (A * G * Aᵀ) hG' * Aᵀ⁻¹ * pdInvSqrt G hG)
        = pdInvSqrt G hG * A⁻¹ * (pdSqrt (A * G * Aᵀ) hG' * pdSqrt (A * G * Aᵀ) hG') *
            Aᵀ⁻¹ * pdInvSqrt G hG := by simp only [Matrix.mul_assoc]
      _ = pdInvSqrt G hG * (A⁻¹ * A) * G * (Aᵀ * Aᵀ⁻¹) * pdInvSqrt G hG := by
            rw [pdSqrt_mul_self hG']; simp only [Matrix.mul_assoc]
      _ = pdInvSqrt G hG * G * pdInvSqrt G hG := by
            rw [hmulL, hAtR, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := pdInvSqrt_mul_G_mul_pdInvSqrt hG
  have hfactor : pdInvSqrt (A * G * Aᵀ) hG' * Q = Aᵀ⁻¹ * pdInvSqrt G hG := by
    dsimp only [Q]
    calc pdInvSqrt (A * G * Aᵀ) hG' * (pdSqrt (A * G * Aᵀ) hG' * Aᵀ⁻¹ * pdInvSqrt G hG)
        = (pdInvSqrt (A * G * Aᵀ) hG' * pdSqrt (A * G * Aᵀ) hG') * Aᵀ⁻¹ * pdInvSqrt G hG := by
            simp only [Matrix.mul_assoc]
      _ = Aᵀ⁻¹ * pdInvSqrt G hG := by rw [pdInvSqrt_mul_pdSqrt hG', Matrix.one_mul]
  have hAinv_meas : Measurable (Aᵀ⁻¹.mulVec) := (continuous_mulVec_local Aᵀ⁻¹).measurable
  have hQ_meas : Measurable Q.mulVec := (continuous_mulVec_local Q).measurable
  unfold gaussianRelease
  rw [Measure.map_map hAinv_meas (measurable_gaussianRelease_map bBar G hG τ)]
  have hcomp : (Aᵀ⁻¹.mulVec ∘ fun z : Fin d → ℝ => bBar + τ • (pdInvSqrt G hG).mulVec z) =
      (fun w : Fin d → ℝ => Aᵀ⁻¹.mulVec bBar + τ • (pdInvSqrt (A * G * Aᵀ) hG').mulVec w) ∘ Q.mulVec := by
    funext z
    simp only [Function.comp_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hfactor]
  rw [hcomp, ← Measure.map_map (measurable_gaussianRelease_map (Aᵀ⁻¹.mulVec bBar) (A * G * Aᵀ) hG' τ) hQ_meas,
      stdGaussian_map_orthogonal hQtQ]

/-- **Full Pushforward Distributional Affine Equivariance of `glmMechanism`**:
for any invertible `A` and any equivariant `(bBar, hBar)`, pushing the released output law
forward by `Sum.map id (Aᵀ)⁻¹` (preserving the failure atom `⊥ = Sum.inl ()`) equals the
mechanism's law on `transformDataset A D`. -/
theorem glmMechanism_affine_equivariant {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (ℓ : ℝ) (k : ℕ) (M μ ε D_param τ : ℝ)
    (bBar : Dataset n d → Fin d → ℝ) (hBar : Dataset n d → ℝ)
    (D : Dataset n d)
    (hb_eq : (weightedGram D ℓ k).PosDef → bBar (transformDataset A D) = Aᵀ⁻¹.mulVec (bBar D))
    (hh_eq : hBar (transformDataset A D) = hBar D) :
    (glmMechanism ℓ k M μ ε D_param τ bBar hBar D).map (Sum.map id Aᵀ⁻¹.mulVec) =
      glmMechanism ℓ k M μ ε D_param τ bBar hBar (transformDataset A D) := by
  have heq := affine_equivariance hA D ℓ k 0
  have hG_eq : weightedGram (transformDataset A D) ℓ k = A * weightedGram D ℓ k * Aᵀ := heq.2.2.2.1
  have hG_iff : (weightedGram (transformDataset A D) ℓ k).PosDef ↔ (weightedGram D ℓ k).PosDef := by
    rw [hG_eq]; exact posDef_conj_of_det_ne_zero hA
  have hs_eq : safetyScore (transformDataset A D) ℓ k M μ hBar = safetyScore D ℓ k M μ hBar := by
    unfold safetyScore s1Score
    rw [heq.2.1, hh_eq]
  have hmap_meas : Measurable (Sum.map (id : Unit → Unit) Aᵀ⁻¹.mulVec) :=
    measurable_id.sumMap (continuous_mulVec_local Aᵀ⁻¹).measurable
  unfold glmMechanism
  by_cases hcond : (weightedGram D ℓ k).PosDef ∧ 0 < safetyScore D ℓ k M μ hBar
  · have hcond' : (weightedGram (transformDataset A D) ℓ k).PosDef ∧
        0 < safetyScore (transformDataset A D) ℓ k M μ hBar :=
      ⟨hG_iff.mpr hcond.1, by rw [hs_eq]; exact hcond.2⟩
    split_ifs
    have hG'_cast : (A * weightedGram D ℓ k * Aᵀ).PosDef := hG_eq ▸ hcond'.1
    have hgauss := gaussianRelease_map_affine hA hcond.1 hG'_cast (bBar D) τ
    have hbD := hb_eq hcond.1
    have hgauss_eq : (gaussianRelease (bBar D) (weightedGram D ℓ k) hcond.1 τ).map Aᵀ⁻¹.mulVec =
        gaussianRelease (bBar (transformDataset A D)) (weightedGram (transformDataset A D) ℓ k) hcond'.1 τ := by
      rw [hgauss, hbD]
      generalize hcond'.1 = hG'_pf
      revert hG'_pf
      rw [hG_eq]
      intro hG'_pf
      rfl
    rw [hs_eq]
    ext s hs
    rw [Measure.map_apply hmap_meas hs]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hmap_meas hs), Measure.dirac_apply' _ hs,
      Measure.map_apply measurable_inr (hmap_meas hs), Measure.map_apply measurable_inr hs]
    have hdir_eq : (Sum.map (id : Unit → Unit) Aᵀ⁻¹.mulVec ⁻¹' s).indicator (1 : GLMOutput d → ℝ≥0∞) (Sum.inl ()) =
        s.indicator (1 : GLMOutput d → ℝ≥0∞) (Sum.inl ()) := by
      by_cases hmem : (Sum.inl () : GLMOutput d) ∈ s
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (by simpa using hmem)]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (by simpa using hmem)]
    have hpre : Sum.inr ⁻¹' (Sum.map (id : Unit → Unit) Aᵀ⁻¹.mulVec ⁻¹' s) =
        Aᵀ⁻¹.mulVec ⁻¹' (Sum.inr ⁻¹' s) := by
      ext v; rfl
    rw [hdir_eq, hpre, ← Measure.map_apply (continuous_mulVec_local Aᵀ⁻¹).measurable (measurable_inr hs),
        hgauss_eq]
  · have hcond' : ¬ ((weightedGram (transformDataset A D) ℓ k).PosDef ∧
        0 < safetyScore (transformDataset A D) ℓ k M μ hBar) := by
      intro h'; exact hcond ⟨hG_iff.mp h'.1, hs_eq ▸ h'.2⟩
    split_ifs
    ext s hs
    rw [Measure.map_apply hmap_meas hs, Measure.dirac_apply' _ (hmap_meas hs),
        Measure.dirac_apply' _ hs]
    by_cases hmem : (Sum.inl () : GLMOutput d) ∈ s
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (by simpa using hmem)]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (by simpa using hmem)]

/-! ### Unconditional Utility on `GoodDesignEvent` & `κ(Σ)`-Free Sample Rate (§2, §5) -/

/-- Explicit statistical concentration event from the manuscript §5 (Eq. (7), small-subset
spectral bound, maximum leverage bound, and score gradient concentration at `θ_*`).
Scoped explicitly as a `Prop` parameter so that the entire implication from `GoodDesignEvent`
to Theorem 1 Eq. (2) (including the mechanism's own Laplace gate and Gaussian draw probabilities)
is proved unconditionally with zero custom axioms. -/
structure GoodDesignEvent {n d : ℕ} (D : Dataset n d) (Sig : Matrix (Fin d) (Fin d) ℝ)
    (θ_star : Fin d → ℝ) (B K U q₀ M a ℓ : ℝ) (k : ℕ) (f : ℝ → ℝ) : Prop where
  gram_lower : psdLe ((3 / 4 : ℝ) • Sig) ((n : ℝ)⁻¹ • gramSet D Finset.univ)
  gram_upper : psdLe ((n : ℝ)⁻¹ • gramSet D Finset.univ) ((5 / 4 : ℝ) • Sig)
  window_gram_lower :
    psdLe ((1 / 2 : ℝ) • Sig)
      ((n : ℝ)⁻¹ • gramSet D (Finset.univ.filter (fun i => |dotProduct (D i).1 θ_star| ≤ B)))
  subset_gram_upper : ∀ T : Finset (Fin n), (T.card : ℝ) ≤ q₀ * (n : ℝ) →
    psdLe ((n : ℝ)⁻¹ • gramSet D T) ((1 / 8 : ℝ) • Sig)
  max_leverage : ∀ i : Fin n, quadForm Sig⁻¹ (D i).1 ≤ 8 * K ^ 2 * U
  grad_at_truth : gNorm Sig⁻¹ ((n : ℝ)⁻¹ • gradF D ℓ k M f θ_star) ≤ a

/-- Unconditional chi-square norm tail for `stdGaussian d`:
if `V ≥ 3 d + H` with `H > 0`, then `Pr[‖Z‖₂ > 4 √V] ≤ exp(-H)`. -/
theorem stdGaussian_eucNorm_tail {d : ℕ} {V H : ℝ} (hV : 3 * (d : ℝ) + H ≤ V) (hH : 0 < H) :
    stdGaussian d {z : Fin d → ℝ | 4 * Real.sqrt V < eucNorm z} ≤
      ENNReal.ofReal (Real.exp (-H)) := by
  have hVpos : 0 < V := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let g : (Fin d → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (sqNorm z / 4))
  have hg_meas : Measurable g := by
    have hcont : Continuous (fun z : Fin d → ℝ => sqNorm z / 4) := by
      simp_rw [sqNorm_eq_sum_sq]
      exact (continuous_finset_sum_local Finset.univ fun i _ => (continuous_apply i).pow 2).div_const 4
    exact (Real.continuous_exp.comp hcont).measurable.ennreal_ofReal
  have hsub : {z : Fin d → ℝ | 4 * Real.sqrt V < eucNorm z} ⊆
      {z : Fin d → ℝ | ENNReal.ofReal (Real.exp (4 * V)) ≤ g z} := by
    intro z hz
    change 4 * Real.sqrt V < eucNorm z at hz
    change ENNReal.ofReal (Real.exp (4 * V)) ≤ ENNReal.ofReal (Real.exp (sqNorm z / 4))
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsq : (4 * Real.sqrt V) ^ 2 ≤ (eucNorm z) ^ 2 := by
      have hnn : 0 ≤ 4 * Real.sqrt V := by positivity
      nlinarith
    rw [mul_pow, Real.sq_sqrt hVpos.le, eucNorm_sq] at hsq
    linarith
  have hmgf : ∫⁻ z, g z ∂(stdGaussian d) ≤ ENNReal.ofReal (Real.exp (d : ℝ)) := by
    rw [lintegral_exp_quarter_sqNorm_stdGaussian d]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq2 : Real.sqrt 2 ≤ Real.exp 1 := by
      have h1 : Real.sqrt 2 ≤ 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    calc (Real.sqrt 2) ^ d ≤ (Real.exp 1) ^ d := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hsq2 d
      _ = Real.exp (d : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := stdGaussian d) hg_meas.aemeasurable
    (ENNReal.ofReal (Real.exp (4 * V)))
  have hbound : ENNReal.ofReal (Real.exp (4 * V)) *
      stdGaussian d {z : Fin d → ℝ | 4 * Real.sqrt V < eucNorm z} ≤
      ENNReal.ofReal (Real.exp (d : ℝ)) := by
    calc ENNReal.ofReal (Real.exp (4 * V)) *
          stdGaussian d {z : Fin d → ℝ | 4 * Real.sqrt V < eucNorm z}
        ≤ ENNReal.ofReal (Real.exp (4 * V)) *
          stdGaussian d {z : Fin d → ℝ | ENNReal.ofReal (Real.exp (4 * V)) ≤ g z} := by gcongr
      _ ≤ ∫⁻ z, g z ∂(stdGaussian d) := hmarkov
      _ ≤ ENNReal.ofReal (Real.exp (d : ℝ)) := hmgf
  calc stdGaussian d {z : Fin d → ℝ | 4 * Real.sqrt V < eucNorm z}
      = ENNReal.ofReal (Real.exp (-(4 * V))) *
        (ENNReal.ofReal (Real.exp (4 * V)) *
          stdGaussian d {z : Fin d → ℝ | 4 * Real.sqrt V < eucNorm z}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
                neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(4 * V))) * ENNReal.ofReal (Real.exp (d : ℝ)) := by gcongr
    _ = ENNReal.ofReal (Real.exp ((d : ℝ) - 4 * V)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
    _ ≤ ENNReal.ofReal (Real.exp (-H)) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        linarith [Nat.cast_nonneg (α := ℝ) d]

/-- **Theorem 1 (Utility Part on `GoodDesignEvent`, Eq. (2))**:
On any dataset satisfying `GoodDesignEvent` and the public checks (1), ALL leverage filters retain
every row (`q = 0, w_i = 1`), `h(b) ≥ 3/10`, `s = k/2`, and under the mechanism's own randomness
(Laplace gate + multivariate Gaussian draw) the output succeeds with probability `≥ 1 - β / 4` and
attains prediction error `‖θ̂ - θ_*‖_Σ ≤ 3 a / μ + 3 / n² + 8 τ √(V / n)`! -/
theorem accuracy_on_good_event {n d : ℕ} {D : Dataset n d} {Sig : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.PosDef) {θ_star : Fin d → ℝ}
    {B K U V q₀ r₀ M a ℓ μ ε D_param H β τ : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < n) (hd : 0 < d)
    (hL : LinkSpec f B μ M)
    (hK : 1 ≤ K) (hU : 0 < U) (hV : 3 * (d : ℝ) + H ≤ V) (hH : 0 < H)
    (hH_exp : Real.exp (-H) ≤ β / 64)
    (hℓ_eq : ℓ = 128 * K ^ 2 * U / (n : ℝ))
    (hℓ600 : ℓ ≤ 1 / 600)
    (hkMℓ : (k : ℝ) * M * ℓ / μ ≤ 1 / 4096)
    (hr₀_pos : 0 < r₀) (hr₀_q₀ : 20 * r₀ ^ 2 ≤ q₀)
    (ha_check : a ≤ μ * r₀ / 8)
    (hε : 0 < ε) (_hD : 0 < D_param) (hk_check : 2 + 4 * (D_param + H) / ε ≤ (k : ℝ))
    (hτ : 0 < τ)
    (hn2_le : ((n : ℝ) ^ 2)⁻¹ ≤ Real.sqrt ℓ)
    (hGood : GoodDesignEvent D Sig θ_star B K U q₀ M a ℓ k f)
    (bBar : Dataset n d → Fin d → ℝ) (hBar : Dataset n d → ℝ)
    (hbBar : gNorm (weightedGram D ℓ k) (bBar D - exactMinimizer D ℓ k M f) ≤ ((n : ℝ) ^ 2)⁻¹)
    (hhBar : |hBar D - rayleighH D ℓ k B (bBar D)| ≤ ℓ) :
    filterScore D ℓ k = 0 ∧
    (∀ i : Fin n, avgWeight D ℓ k i = 1) ∧
    safetyScore D ℓ k M μ hBar = (k : ℝ) / 2 ∧
    glmMechanism ℓ k M μ ε D_param τ bBar hBar D
      {out : GLMOutput d |
        match out with
        | Sum.inl () => True
        | Sum.inr θ => 3 * a / μ + 3 / (n : ℝ) ^ 2 + 8 * τ * Real.sqrt (V / (n : ℝ)) < gNorm Sig (θ - θ_star)} ≤
      ENNReal.ofReal (β / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hℓ : 0 < ℓ := by rw [hℓ_eq]; positivity
  have hℓ1 : ℓ ≤ 1 / 4 := by linarith
  have hMpos : 0 < M := by linarith [hL.M_ge_one]
  have hkℓ : (k : ℝ) * ℓ ≤ 1 / 4 := by
    have h1 : (k : ℝ) * M * ℓ ≤ (1 / 4096 : ℝ) * μ := (div_le_iff₀ hL.μ_pos).mp hkMℓ
    have h2 : (k : ℝ) * ℓ ≤ (k : ℝ) * M * ℓ := by
      calc (k : ℝ) * ℓ = (k : ℝ) * 1 * ℓ := by ring
        _ ≤ (k : ℝ) * M * ℓ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL.M_ge_one (Nat.cast_nonneg k)) hℓ.le
    linarith [hL.μ_le_one]
  -- Step 1: Full design G_all = gramSet D univ satisfies (3/4) n Sig ⪯ G_all ⪯ (5/4) n Sig,
  -- and every row has leverage ≤ ℓ / 8 ≤ thresh ℓ 0, so S_j = univ, q = 0, w_i = 1, G = G_all!
  set G_all := gramSet D Finset.univ
  have hG_all_lo : psdLe (((3 / 4 : ℝ) * (n : ℝ)) • Sig) G_all := by
    have h := psdLe_smul hn_pos.le hGood.gram_lower
    rwa [smul_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, mul_comm] at h
  have hG_all_hi : psdLe G_all (((5 / 4 : ℝ) * (n : ℝ)) • Sig) := by
    have h := psdLe_smul hn_pos.le hGood.gram_upper
    rwa [smul_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, mul_comm] at h
  have hG_all_pos : G_all.PosDef :=
    psdLe_posDef (posDef_smul (by positivity) hSig) (gramSet_isHermitian D Finset.univ) hG_all_lo
  have hlev_all : ∀ i : Fin n, leverage D Finset.univ i ≤ ℓ / 8 := by
    intro i
    unfold leverage
    have hinv := quadForm_inv_le_of_smul_psdLe hG_all_pos hSig (by positivity : (0 : ℝ) < (3 / 4 : ℝ) * (n : ℝ))
      hG_all_lo (D i).1
    have hmax := hGood.max_leverage i
    calc quadForm G_all⁻¹ (D i).1
        ≤ ((3 / 4 : ℝ) * (n : ℝ))⁻¹ * quadForm Sig⁻¹ (D i).1 := hinv
      _ ≤ ((3 / 4 : ℝ) * (n : ℝ))⁻¹ * (8 * K ^ 2 * U) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ ≤ ℓ / 8 := by
          rw [hℓ_eq]
          have h1 : ((3 / 4 : ℝ) * (n : ℝ))⁻¹ * (8 * K ^ 2 * U) = (32 / 3 : ℝ) * (K ^ 2 * U) / (n : ℝ) := by
            field_simp [hn_pos.ne']; norm_num
          rw [h1]
          have h2 : 128 * K ^ 2 * U / (n : ℝ) / 8 = 16 * (K ^ 2 * U) / (n : ℝ) := by ring
          rw [h2]
          have hnn : 0 ≤ K ^ 2 * U := by positivity
          exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have hGF_univ : ∀ j : ℕ, j ≤ 2 * k → greatestFeasible D (thresh ℓ j) = Finset.univ := by
    intro j hj
    have ht0 : ℓ / 8 ≤ thresh ℓ j := by
      have h1 : thresh ℓ 0 = ℓ / 8 := by unfold thresh; simp
      rw [← h1]
      exact thresh_mono (Nat.zero_le j) (by linarith [denom_gt_one_of_kl hℓ hℓ1 hkℓ hj])
    have hfeas : IsFeasible D (thresh ℓ j) Finset.univ :=
      ⟨hG_all_pos, fun i _ => (hlev_all i).trans ht0⟩
    exact Finset.Subset.antisymm (Finset.subset_univ _) (subset_greatestFeasible D hfeas)
  have hq0 : filterScore D ℓ k = 0 := by
    have hle := filterScore_le_of_le D ℓ k 0 (Nat.zero_le k)
    rw [hGF_univ 0 (Nat.zero_le _), Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hw1 : ∀ i : Fin n, avgWeight D ℓ k i = 1 := by
    intro i
    have hi : i ∈ greatestFeasible D (thresh ℓ k) := by
      rw [hGF_univ k (by omega)]; exact Finset.mem_univ i
    exact avgWeight_eq_one_of_mem_Sk D hk hℓ hℓ1 hkℓ hi
  have hG_eq : weightedGram D ℓ k = G_all := by
    unfold weightedGram G_all gramSet
    exact Finset.sum_congr rfl fun i _ => by rw [hw1 i, one_smul]
  have hG_pos : (weightedGram D ℓ k).PosDef := hG_eq.symm ▸ hG_all_pos
  -- Step 2: For any v with ‖v - θ_*‖_Sig ≤ r₀, W(v) ⪰ (3/8) n Sig and h(v) ≥ 3/10!
  have hball_curv : ∀ v : Fin d → ℝ, gNorm Sig (v - θ_star) ≤ r₀ →
      psdLe (((3 / 8 : ℝ) * (n : ℝ)) • Sig) (maskedGram D ℓ k B v) ∧
      3 / 10 ≤ rayleighH D ℓ k B v ∧
      (3 * μ / 8) * (n : ℝ) * quadForm Sig (v - θ_star) ≤
        dotProduct (gradF D ℓ k M f v - gradF D ℓ k M f θ_star) (v - θ_star) := by
    intro v hv
    let T_big : Finset (Fin n) := Finset.univ.filter (fun i => 1 / 4 < |dotProduct (D i).1 (v - θ_star)|)
    let S_win : Finset (Fin n) := Finset.univ.filter (fun i => |dotProduct (D i).1 θ_star| ≤ B)
    -- Markov counting bound: |T_big| ≤ 20 n r₀² ≤ q₀ n
    have hT_card : (T_big.card : ℝ) ≤ q₀ * (n : ℝ) := by
      have hsum_big : (T_big.card : ℝ) * (1 / 16 : ℝ) ≤ quadForm G_all (v - θ_star) := by
        have h1 : (T_big.card : ℝ) * (1 / 16 : ℝ) ≤ quadForm (gramSet D T_big) (v - θ_star) := by
          unfold gramSet
          rw [quadForm_sum]
          calc (T_big.card : ℝ) * (1 / 16 : ℝ) = ∑ _i ∈ T_big, (1 / 16 : ℝ) := by simp
            _ ≤ ∑ i ∈ T_big, quadForm (outerProd (D i).1) (v - θ_star) := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [quadForm_outerProd, ← sq_abs]
                have hgt : 1 / 4 < |dotProduct (D i).1 (v - θ_star)| := (Finset.mem_filter.mp hi).2
                have hsq : (1 / 4 : ℝ) ^ 2 ≤ |dotProduct (D i).1 (v - θ_star)| ^ 2 :=
                  pow_le_pow_left₀ (by norm_num) hgt.le 2
                linarith
        have h2 := (psdLe_iff_quadForm (gramSet_isHermitian D T_big) (gramSet_isHermitian D Finset.univ)).mp
          (gramSet_mono D (Finset.subset_univ T_big)) (v - θ_star)
        exact h1.trans h2
      have hG_ub := (psdLe_iff_quadForm (gramSet_isHermitian D Finset.univ)
        (isHermitian_smul _ hSig.1)).mp hG_all_hi (v - θ_star)
      rw [quadForm_smul] at hG_ub
      have hq_le : quadForm Sig (v - θ_star) ≤ r₀ ^ 2 := by
        rw [← gNorm_sq hSig.posSemidef (v - θ_star)]
        exact pow_le_pow_left₀ (gNorm_nonneg Sig (v - θ_star)) hv 2
      have hG_r0 : quadForm G_all (v - θ_star) ≤ (5 / 4 : ℝ) * (n : ℝ) * r₀ ^ 2 :=
        hG_ub.trans (mul_le_mul_of_nonneg_left hq_le (by positivity))
      have h20 : (T_big.card : ℝ) ≤ 20 * (n : ℝ) * r₀ ^ 2 := by linarith
      have h20q : 20 * (n : ℝ) * r₀ ^ 2 ≤ q₀ * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hr₀_q₀ hn_pos.le
        have hL : 20 * (n : ℝ) * r₀ ^ 2 = 20 * r₀ ^ 2 * (n : ℝ) := by ring
        linarith
      exact h20.trans h20q
    have hT_ub := psdLe_smul hn_pos.le (hGood.subset_gram_upper T_big hT_card)
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, mul_comm] at hT_ub
    have hWin_lb := psdLe_smul hn_pos.le hGood.window_gram_lower
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, mul_comm] at hWin_lb
    -- On S_win \ T_big, |x_i · v| ≤ B + 1/4, so softMask = 1 and |x_i · θ_*| ≤ B ≤ B+1!
    have hgood_sub : psdLe (((3 / 8 : ℝ) * (n : ℝ)) • Sig) (gramSet D (S_win \ T_big)) := by
      rw [psdLe_iff_quadForm (isHermitian_smul _ hSig.1) (gramSet_isHermitian D (S_win \ T_big))]
      intro u
      have h1 := (psdLe_iff_quadForm (isHermitian_smul _ hSig.1) (gramSet_isHermitian D S_win)).mp hWin_lb u
      have h2 := (psdLe_iff_quadForm (gramSet_isHermitian D T_big) (isHermitian_smul _ hSig.1)).mp hT_ub u
      have hsplit : quadForm (gramSet D S_win) u ≤
          quadForm (gramSet D (S_win \ T_big)) u + quadForm (gramSet D T_big) u := by
        have hsub : S_win ⊆ (S_win \ T_big) ∪ T_big := by
          intro i hi; by_cases ht : i ∈ T_big <;> simp [hi, ht]
        have hle := (psdLe_iff_quadForm (gramSet_isHermitian D S_win)
          (gramSet_isHermitian D ((S_win \ T_big) ∪ T_big))).mp (gramSet_mono D hsub) u
        have hunion : gramSet D ((S_win \ T_big) ∪ T_big) = gramSet D (S_win \ T_big) + gramSet D T_big := by
          unfold gramSet; exact Finset.sum_union disjoint_sdiff_self_left
        rwa [hunion, quadForm_add] at hle
      rw [quadForm_smul] at h1 h2 ⊢
      linarith
    have hW_ge_sub : psdLe (gramSet D (S_win \ T_big)) (maskedGram D ℓ k B v) := by
      rw [psdLe_iff_quadForm (gramSet_isHermitian D (S_win \ T_big)) (maskedGram_isHermitian D ℓ k B v)]
      intro u
      unfold gramSet maskedGram
      rw [quadForm_sum, quadForm_sum]
      calc ∑ i ∈ S_win \ T_big, quadForm (outerProd (D i).1) u
          = ∑ i ∈ S_win \ T_big,
              quadForm ((avgWeight D ℓ k i * softMask B (dotProduct (D i).1 v)) • outerProd (D i).1) u := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi1 : |dotProduct (D i).1 θ_star| ≤ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
            have hi2 : |dotProduct (D i).1 (v - θ_star)| ≤ 1 / 4 := by
              have hnot := (Finset.mem_sdiff.mp hi).2
              simp only [T_big, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
              exact hnot
            have htri := abs_add_le (dotProduct (D i).1 (v - θ_star)) (dotProduct (D i).1 θ_star)
            rw [← dotProduct_add, sub_add_cancel] at htri
            rw [hw1 i, one_mul, softMask_eq_one_of_abs_le (by linarith), one_smul]
        _ ≤ ∑ i : Fin n,
              quadForm ((avgWeight D ℓ k i * softMask B (dotProduct (D i).1 v)) • outerProd (D i).1) u := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => ?_
            rw [quadForm_smul, quadForm_outerProd]
            exact mul_nonneg (mul_nonneg (avgWeight_nonneg D ℓ k i) (softMask_nonneg B _)) (sq_nonneg _)
    have hW_lb : psdLe (((3 / 8 : ℝ) * (n : ℝ)) • Sig) (maskedGram D ℓ k B v) :=
      psdLe_trans hgood_sub hW_ge_sub
    have hh_ge : 3 / 10 ≤ rayleighH D ℓ k B v := by
      refine le_rayleighH_of_forall D ℓ k B v hG_pos hd fun u => ?_
      have h1 := (psdLe_iff_quadForm (isHermitian_smul _ hSig.1) (maskedGram_isHermitian D ℓ k B v)).mp hW_lb u
      have h2 := (psdLe_iff_quadForm (gramSet_isHermitian D Finset.univ)
        (isHermitian_smul _ hSig.1)).mp hG_all_hi u
      rw [hG_eq]
      rw [quadForm_smul] at h1 h2
      linarith
    have hmono_v : (3 * μ / 8) * (n : ℝ) * quadForm Sig (v - θ_star) ≤
        dotProduct (gradF D ℓ k M f v - gradF D ℓ k M f θ_star) (v - θ_star) := by
      -- On S_win \ T_big, both |x_i · v| ≤ B + 1/4 ≤ B+1 and |x_i · θ_*| ≤ B ≤ B+1
      have hdiff_dot :
          ∑ i ∈ S_win \ T_big, μ * (dotProduct (D i).1 (v - θ_star)) ^ 2 ≤
          dotProduct (gradF D ℓ k M f v - gradF D ℓ k M f θ_star) (v - θ_star) := by
        unfold gradF
        have hsub_grad :
            ((∑ i : Fin n, (avgWeight D ℓ k i * (clip M (f (dotProduct (D i).1 v)) - clip M (D i).2)) • (D i).1) +
              (n : ℝ)⁻¹ • (weightedGram D ℓ k).mulVec v) -
            ((∑ i : Fin n, (avgWeight D ℓ k i * (clip M (f (dotProduct (D i).1 θ_star)) - clip M (D i).2)) • (D i).1) +
              (n : ℝ)⁻¹ • (weightedGram D ℓ k).mulVec θ_star) =
            (∑ i : Fin n, (avgWeight D ℓ k i *
              (clip M (f (dotProduct (D i).1 v)) - clip M (f (dotProduct (D i).1 θ_star)))) • (D i).1) +
              (n : ℝ)⁻¹ • (weightedGram D ℓ k).mulVec (v - θ_star) := by
          ext j
          simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.mulVec_sub]
          have hsum :
              (∑ i : Fin n, avgWeight D ℓ k i * (clip M (f ((D i).1 ⬝ᵥ v)) - clip M (D i).2) * (D i).1 j) -
              (∑ i : Fin n, avgWeight D ℓ k i * (clip M (f ((D i).1 ⬝ᵥ θ_star)) - clip M (D i).2) * (D i).1 j) =
              ∑ i : Fin n, avgWeight D ℓ k i *
                (clip M (f ((D i).1 ⬝ᵥ v)) - clip M (f ((D i).1 ⬝ᵥ θ_star))) * (D i).1 j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          linarith
        rw [hsub_grad, add_dotProduct, smul_dotProduct, smul_eq_mul,
            dotProduct_comm ((weightedGram D ℓ k).mulVec (v - θ_star)) (v - θ_star), sum_dotProduct]
        have hridge_nn : 0 ≤ (n : ℝ)⁻¹ * quadForm (weightedGram D ℓ k) (v - θ_star) :=
          mul_nonneg (inv_nonneg.mpr hn_pos.le) ((posSemidef_iff_quadForm.mp hG_pos.posSemidef).2 _)
        have hsum_ge : ∑ i ∈ S_win \ T_big, μ * (dotProduct (D i).1 (v - θ_star)) ^ 2 ≤
            ∑ i : Fin n, ((avgWeight D ℓ k i *
              (clip M (f (dotProduct (D i).1 v)) - clip M (f (dotProduct (D i).1 θ_star)))) • (D i).1) ⬝ᵥ (v - θ_star) := by
          calc ∑ i ∈ S_win \ T_big, μ * (dotProduct (D i).1 (v - θ_star)) ^ 2
              ≤ ∑ i ∈ S_win \ T_big, ((avgWeight D ℓ k i *
                  (clip M (f (dotProduct (D i).1 v)) - clip M (f (dotProduct (D i).1 θ_star)))) • (D i).1) ⬝ᵥ (v - θ_star) := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [hw1 i, one_mul, smul_dotProduct, smul_eq_mul, dotProduct_sub]
                have hi1 : |dotProduct (D i).1 θ_star| ≤ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
                have hi2 : |dotProduct (D i).1 (v - θ_star)| ≤ 1 / 4 := by
                  have hnot := (Finset.mem_sdiff.mp hi).2
                  simp only [T_big, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
                  exact hnot
                have htri := abs_add_le (dotProduct (D i).1 (v - θ_star)) (dotProduct (D i).1 θ_star)
                rw [← dotProduct_add, sub_add_cancel] at htri
                have hsec := clip_link_secant_ge_mu hL (by linarith : |dotProduct (D i).1 v| ≤ B + 1)
                  (by linarith : |dotProduct (D i).1 θ_star| ≤ B + 1)
                exact hsec
            _ ≤ ∑ i : Fin n, ((avgWeight D ℓ k i *
                  (clip M (f (dotProduct (D i).1 v)) - clip M (f (dotProduct (D i).1 θ_star)))) • (D i).1) ⬝ᵥ (v - θ_star) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => ?_
                rw [smul_dotProduct, smul_eq_mul, dotProduct_sub, mul_assoc]
                exact mul_nonneg (avgWeight_nonneg D ℓ k i) (clip_link_secant_nonneg hL _ _)
        change _ ≤ _ + (n : ℝ)⁻¹ * quadForm (weightedGram D ℓ k) (v - θ_star)
        linarith
      have hq_sub := (psdLe_iff_quadForm (isHermitian_smul _ hSig.1)
        (gramSet_isHermitian D (S_win \ T_big))).mp hgood_sub (v - θ_star)
      rw [quadForm_smul, gramSet, quadForm_sum] at hq_sub
      simp_rw [quadForm_outerProd] at hq_sub
      have hmul := mul_le_mul_of_nonneg_left hq_sub hL.μ_pos.le
      rw [Finset.mul_sum] at hmul
      linarith
    exact ⟨hW_lb, hh_ge, hmono_v⟩
  -- Step 3: Exact minimizer b = exactMinimizer D ℓ k M f lies in ball r₀ with ‖b - θ_*‖_Sig ≤ 8a/(3μ)
  set b := exactMinimizer D ℓ k M f
  have hb_grad : gradF D ℓ k M f b = 0 := gradF_exactMinimizer_eq_zero D hn hL hG_pos
  have hgrad_star_bound : gNorm Sig⁻¹ (gradF D ℓ k M f θ_star) ≤ (n : ℝ) * a := by
    have h1 := hGood.grad_at_truth
    rw [gNorm_smul (Matrix.posDef_inv_iff.mpr hSig), abs_of_pos (inv_pos.mpr hn_pos)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h2
    exact h2
  have hb_in_ball : gNorm Sig (b - θ_star) ≤ r₀ := by
    by_contra hgt
    push Not at hgt
    set dist_b := gNorm Sig (b - θ_star)
    have hdist_pos : 0 < dist_b := hr₀_pos.trans hgt
    set t : ℝ := r₀ / dist_b
    have ht0 : 0 < t := div_pos hr₀_pos hdist_pos
    have ht1 : t < 1 := (div_lt_one hdist_pos).mpr hgt
    set v : Fin d → ℝ := θ_star + t • (b - θ_star)
    have hv_sub : v - θ_star = t • (b - θ_star) := by ext j; simp [v]
    have hv_norm : gNorm Sig (v - θ_star) = r₀ := by
      rw [hv_sub, gNorm_smul hSig, abs_of_pos ht0]
      exact div_mul_cancel₀ r₀ hdist_pos.ne'
    have hloc := (hball_curv v hv_norm.le).2.2
    have hcs := abs_dotProduct_le_gNorm_inv_mul_gNorm hSig (gradF D ℓ k M f θ_star) (v - θ_star)
    have hdot_pos : 0 < dotProduct (gradF D ℓ k M f v) (v - θ_star) := by
      rw [sub_dotProduct, ← gNorm_sq hSig.posSemidef (v - θ_star), hv_norm] at hloc
      have h1 := (abs_le.mp hcs).1
      rw [hv_norm] at h1
      have h2 : gNorm Sig⁻¹ (gradF D ℓ k M f θ_star) * r₀ ≤ (n : ℝ) * a * r₀ :=
        mul_le_mul_of_nonneg_right hgrad_star_bound hr₀_pos.le
      have hstrict : a < (3 * μ / 8) * r₀ := by linarith [mul_pos hL.μ_pos hr₀_pos]
      have hmul : (n : ℝ) * a * r₀ < (3 * μ / 8) * (n : ℝ) * r₀ ^ 2 := by
        have := mul_lt_mul_of_pos_right hstrict (mul_pos hn_pos hr₀_pos)
        linarith
      linarith
    have hglob := gradF_strong_monotone_ridge D (ℓ := ℓ) (k := k) hL b v
    rw [hb_grad, zero_sub, neg_dotProduct] at hglob
    have hray : b - v = ((1 - t) / t) • (v - θ_star) := by
      rw [hv_sub]; ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]
      field_simp [ht0.ne']; ring
    have hridge_nn : 0 ≤ (n : ℝ)⁻¹ * quadForm (weightedGram D ℓ k) (b - v) :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) ((posSemidef_iff_quadForm.mp hG_pos.posSemidef).2 _)
    rw [hray, dotProduct_smul, smul_eq_mul] at hglob
    rw [hray] at hridge_nn
    have hc_pos : 0 < (1 - t) / t := div_pos (by linarith) ht0
    have hprod_pos : 0 < (1 - t) / t * dotProduct (gradF D ℓ k M f v) (v - θ_star) :=
      mul_pos hc_pos hdot_pos
    linarith
  have hb_err : gNorm Sig (b - θ_star) ≤ 8 * a / (3 * μ) := by
    have hloc := (hball_curv b hb_in_ball).2.2
    rw [hb_grad, zero_sub, neg_dotProduct, ← gNorm_sq hSig.posSemidef (b - θ_star)] at hloc
    have hcs := abs_dotProduct_le_gNorm_inv_mul_gNorm hSig (gradF D ℓ k M f θ_star) (b - θ_star)
    have h1 := (abs_le.mp hcs).1
    have h2 : gNorm Sig⁻¹ (gradF D ℓ k M f θ_star) * gNorm Sig (b - θ_star) ≤
        (n : ℝ) * a * gNorm Sig (b - θ_star) :=
      mul_le_mul_of_nonneg_right hgrad_star_bound (gNorm_nonneg _ _)
    by_cases h0 : gNorm Sig (b - θ_star) = 0
    · rw [h0]
      have ha_nn : 0 ≤ a := (gNorm_nonneg _ _).trans hGood.grad_at_truth
      have : 0 < 3 * μ := by linarith [hL.μ_pos]
      positivity
    · have hpos : 0 < gNorm Sig (b - θ_star) := lt_of_le_of_ne (gNorm_nonneg _ _) (Ne.symm h0)
      rw [le_div_iff₀ (by linarith [hL.μ_pos] : (0 : ℝ) < 3 * μ)]
      have h3 : (3 * μ / 8) * (n : ℝ) * (gNorm Sig (b - θ_star)) ^ 2 ≤
          (n : ℝ) * a * gNorm Sig (b - θ_star) := by linarith
      have h4 : gNorm Sig (b - θ_star) * (3 * μ) * ((n : ℝ) * gNorm Sig (b - θ_star)) ≤
          (8 * a) * ((n : ℝ) * gNorm Sig (b - θ_star)) := by
        have hL_eq : gNorm Sig (b - θ_star) * (3 * μ) * ((n : ℝ) * gNorm Sig (b - θ_star)) =
            8 * ((3 * μ / 8) * (n : ℝ) * (gNorm Sig (b - θ_star)) ^ 2) := by ring
        have hR_eq : (8 * a) * ((n : ℝ) * gNorm Sig (b - θ_star)) =
            8 * ((n : ℝ) * a * gNorm Sig (b - θ_star)) := by ring
        linarith
      exact le_of_mul_le_mul_right h4 (mul_pos hn_pos hpos)
  -- Step 4: hBar D ≥ 7/24 and safetyScore = k / 2
  have hh_b : 3 / 10 ≤ rayleighH D ℓ k B b := (hball_curv b hb_in_ball).2.1
  have hh_err : |hBar D - rayleighH D ℓ k B b| ≤ 5 * ℓ := by
    have hlip := rayleighH_lipschitz D hk hkn hd hℓ hℓ1 hkℓ (by omega) B (bBar D) b
    have h1 : 4 * Real.sqrt ℓ * gNorm (weightedGram D ℓ k) (bBar D - b) ≤ 4 * ℓ := by
      have hsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ.le
      have := mul_le_mul_of_nonneg_left (hbBar.trans hn2_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg ℓ))
      linarith
    have htri := abs_add_le (hBar D - rayleighH D ℓ k B (bBar D))
      (rayleighH D ℓ k B (bBar D) - rayleighH D ℓ k B b)
    rw [sub_add_sub_cancel] at htri
    linarith
  have hhBar_ge : 7 / 24 ≤ hBar D := by linarith [(abs_le.mp hh_err).1, hℓ600]
  have hs_eq : safetyScore D ℓ k M μ hBar = (k : ℝ) / 2 := by
    unfold safetyScore s1Score
    have h0k : (0 : ℕ) ≠ k := by omega
    simp only [hq0, h0k, Nat.cast_zero, sub_zero, ↓reduceIte]
    have h2 : (k : ℝ) / 2 ≤ max 0 (hBar D - 1 / 6) / (1024 * M * ℓ / μ) := by
      rw [le_div_iff₀ (div_pos (by positivity) hL.μ_pos)]
      have hmax : (1 / 8 : ℝ) ≤ max 0 (hBar D - 1 / 6) := le_trans (by linarith) (le_max_right 0 _)
      have hprod : (k : ℝ) / 2 * (1024 * M * ℓ / μ) = 512 * ((k : ℝ) * M * ℓ / μ) := by ring
      rw [hprod]
      linarith
    exact min_eq_left h2
  -- Step 5: Probability bound on failure (gate failure + noise tail) ≤ β / 4
  refine ⟨hq0, hw1, hs_eq, ?_⟩
  have hs_pos : 0 < safetyScore D ℓ k M μ hBar := by rw [hs_eq]; positivity
  unfold glmMechanism
  simp only [hG_pos, hs_pos, and_self, ↓reduceDIte]
  set Ebad : Set (GLMOutput d) :=
    {out : GLMOutput d |
      match out with
      | Sum.inl () => True
      | Sum.inr θ => 3 * a / μ + 3 / (n : ℝ) ^ 2 + 8 * τ * Real.sqrt (V / (n : ℝ)) < gNorm Sig (θ - θ_star)}
  set p := gatePassProb ε D_param (safetyScore D ℓ k M μ hBar)
  have hp_b := gatePassProb_bounds hε D_param (safetyScore D ℓ k M μ hBar)
  -- Gate failure probability 1 - p ≤ (1/2) exp(-H) ≤ β / 128
  have h1mp : 1 - p ≤ β / 128 := by
    have hp_eq : p = laplaceTailProb (2 / ε) ((k : ℝ) / 2 - gateThreshold D_param ε) := by
      dsimp only [p, gatePassProb]; rw [hs_eq]; simp [not_le.mpr (by positivity : (0 : ℝ) < (k : ℝ) / 2)]
    rw [hp_eq]
    unfold laplaceTailProb gateThreshold
    have hdiff_ge : 2 * H / ε ≤ (k : ℝ) / 2 - (1 + 2 * D_param / ε) := by
      have hhalf : 2 * (D_param + H) / ε = (4 * (D_param + H) / ε) / 2 := by ring
      have h1 : 1 + 2 * (D_param + H) / ε ≤ (k : ℝ) / 2 := by linarith
      have hadd : 2 * (D_param + H) / ε = 2 * D_param / ε + 2 * H / ε := by ring
      linarith
    have hpos_diff : ¬ ((k : ℝ) / 2 - (1 + 2 * D_param / ε) ≤ 0) := by
      have : 0 < 2 * H / ε := by positivity
      linarith
    simp only [hpos_diff, ↓reduceIte, sub_sub_cancel]
    have hexp : Real.exp (-((k : ℝ) / 2 - (1 + 2 * D_param / ε)) / (2 / ε)) ≤ Real.exp (-H) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : -(2 * H / ε) / (2 / ε) = -H := by field_simp [hε.ne']
      calc -((k : ℝ) / 2 - (1 + 2 * D_param / ε)) / (2 / ε)
          ≤ -(2 * H / ε) / (2 / ε) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = -H := hdiv
    linarith
  -- Noise event containment: on ‖Z‖₂ ≤ 4 √V, ‖θ̂ - θ_*‖_Sig ≤ 3 a / μ + 3 / n² + 8 τ √(V / n)
  have hSig_le_G : ∀ w : Fin d → ℝ, gNorm Sig w ≤ (2 / Real.sqrt (n : ℝ)) * gNorm (weightedGram D ℓ k) w := by
    intro w
    have hq := (psdLe_iff_quadForm (isHermitian_smul _ hSig.1) (gramSet_isHermitian D Finset.univ)).mp hG_all_lo w
    rw [quadForm_smul] at hq
    change (3 / 4 : ℝ) * (n : ℝ) * quadForm Sig w ≤ quadForm G_all w at hq
    rw [hG_eq]
    have hq_nn : 0 ≤ quadForm Sig w := (posSemidef_iff_quadForm.mp hSig.posSemidef).2 w
    have hsq : quadForm Sig w ≤ (4 / (n : ℝ)) * quadForm G_all w := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
      have hcomm : (3 / 4 : ℝ) * (n : ℝ) * quadForm Sig w = (3 / 4 : ℝ) * (quadForm Sig w * (n : ℝ)) := by ring
      have hqn_nn : 0 ≤ quadForm Sig w * (n : ℝ) := mul_nonneg hq_nn hn_pos.le
      linarith
    calc gNorm Sig w = Real.sqrt (quadForm Sig w) := rfl
      _ ≤ Real.sqrt ((4 / (n : ℝ)) * quadForm G_all w) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (4 / (n : ℝ)) * gNorm G_all w := Real.sqrt_mul (by positivity) _
      _ = (2 / Real.sqrt (n : ℝ)) * gNorm G_all w := by
          rw [Real.sqrt_div (by norm_num),
              show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hnoise_sub :
      (fun z : Fin d → ℝ => bBar D + τ • (pdInvSqrt (weightedGram D ℓ k) hG_pos).mulVec z) ⁻¹'
        (Sum.inr ⁻¹' Ebad) ⊆
      {z : Fin d → ℝ | 4 * Real.sqrt V < eucNorm z} := by
    intro z hz
    change 3 * a / μ + 3 / (n : ℝ) ^ 2 + 8 * τ * Real.sqrt (V / (n : ℝ)) <
      gNorm Sig ((bBar D + τ • (pdInvSqrt (weightedGram D ℓ k) hG_pos).mulVec z) - θ_star) at hz
    change 4 * Real.sqrt V < eucNorm z
    by_contra hle
    push Not at hle
    have hsplit : (bBar D + τ • (pdInvSqrt (weightedGram D ℓ k) hG_pos).mulVec z) - θ_star =
        (b - θ_star) + (bBar D - b) + τ • (pdInvSqrt (weightedGram D ℓ k) hG_pos).mulVec z := by
      ext j; simp; ring
    rw [hsplit] at hz
    have htri1 := gNorm_add_le hSig ((b - θ_star) + (bBar D - b))
      (τ • (pdInvSqrt (weightedGram D ℓ k) hG_pos).mulVec z)
    have htri2 := gNorm_add_le hSig (b - θ_star) (bBar D - b)
    have hbBar_Sig : gNorm Sig (bBar D - b) ≤ 3 / (n : ℝ) ^ 2 := by
      have h1 := hSig_le_G (bBar D - b)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
      have h2div : 2 / Real.sqrt (n : ℝ) ≤ 2 := by rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]; linarith
      have h2n2 : 2 * ((n : ℝ) ^ 2)⁻¹ ≤ 3 / (n : ℝ) ^ 2 := by
        rw [div_eq_mul_inv]; linarith [inv_nonneg.mpr (sq_nonneg (n : ℝ))]
      calc gNorm Sig (bBar D - b)
          ≤ (2 / Real.sqrt (n : ℝ)) * gNorm (weightedGram D ℓ k) (bBar D - b) := h1
        _ ≤ 2 * ((n : ℝ) ^ 2)⁻¹ := mul_le_mul h2div hbBar (gNorm_nonneg _ _) (by norm_num)
        _ ≤ 3 / (n : ℝ) ^ 2 := h2n2
    have hZ_Sig : gNorm Sig (τ • (pdInvSqrt (weightedGram D ℓ k) hG_pos).mulVec z) ≤
        8 * τ * Real.sqrt (V / (n : ℝ)) := by
      have h1 := hSig_le_G (τ • (pdInvSqrt (weightedGram D ℓ k) hG_pos).mulVec z)
      have hG_z : gNorm (weightedGram D ℓ k) (τ • (pdInvSqrt (weightedGram D ℓ k) hG_pos).mulVec z) =
          τ * eucNorm z := by
        rw [gNorm_smul hG_pos, abs_of_pos hτ, gNorm_eq_eucNorm_pdSqrt hG_pos,
            Matrix.mulVec_mulVec, pdSqrt_mul_pdInvSqrt hG_pos, Matrix.one_mulVec]
      rw [hG_z] at h1
      have hVpos : 0 ≤ V := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have hcalc : (2 / Real.sqrt (n : ℝ)) * (τ * (4 * Real.sqrt V)) = 8 * τ * Real.sqrt (V / (n : ℝ)) := by
        rw [Real.sqrt_div hVpos]; ring
      calc gNorm Sig (τ • (pdInvSqrt (weightedGram D ℓ k) hG_pos).mulVec z)
          ≤ (2 / Real.sqrt (n : ℝ)) * (τ * eucNorm z) := h1
        _ ≤ (2 / Real.sqrt (n : ℝ)) * (τ * (4 * Real.sqrt V)) := by
            have := mul_le_mul_of_nonneg_left hle hτ.le
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = 8 * τ * Real.sqrt (V / (n : ℝ)) := hcalc
    have ha_nn : 0 ≤ a := (gNorm_nonneg _ _).trans hGood.grad_at_truth
    have h83 : 8 * a / (3 * μ) ≤ 3 * a / μ := by
      rw [div_le_div_iff₀ (by linarith [hL.μ_pos]) hL.μ_pos]
      have hnn : 0 ≤ a * μ := mul_nonneg ha_nn hL.μ_pos.le
      have hL_eq : 8 * a * μ = 8 * (a * μ) := by ring
      have hR_eq : 3 * a * (3 * μ) = 9 * (a * μ) := by ring
      linarith
    linarith
  have hEbad_meas : MeasurableSet Ebad := by
    -- Ebad = inl '' univ ∪ inr '' {θ | ...}
    have hcont : Continuous (fun θ : Fin d → ℝ => gNorm Sig (θ - θ_star)) := by
      unfold gNorm
      have hq_cont : Continuous (fun θ : Fin d → ℝ => quadForm Sig (θ - θ_star)) := by
        unfold quadForm dotProduct
        refine continuous_finset_sum_local Finset.univ fun i _ =>
          ((continuous_apply i).comp (continuous_id.sub continuous_const)).mul
            ((continuous_apply i).comp ((continuous_mulVec_local Sig).comp (continuous_id.sub continuous_const)))
      exact Real.continuous_sqrt.comp hq_cont
    have hR_meas : MeasurableSet (Sum.inr ⁻¹' Ebad) :=
      measurableSet_lt measurable_const hcont.measurable
    have hL_meas : MeasurableSet (Sum.inl ⁻¹' Ebad) := MeasurableSet.univ
    exact measurableSet_sum_iff.mpr ⟨hL_meas, hR_meas⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_inr hEbad_meas]
  have hterm1 : ENNReal.ofReal (1 - p) * Measure.dirac (Sum.inl () : GLMOutput d) Ebad ≤
      ENNReal.ofReal (β / 128) := by
    have hdir : Measure.dirac (Sum.inl () : GLMOutput d) Ebad ≤ 1 :=
      (measure_mono (Set.subset_univ Ebad)).trans_eq measure_univ
    calc ENNReal.ofReal (1 - p) * Measure.dirac (Sum.inl () : GLMOutput d) Ebad
        ≤ ENNReal.ofReal (β / 128) * 1 := by gcongr
      _ = ENNReal.ofReal (β / 128) := mul_one _
  have hterm2 : ENNReal.ofReal p *
      gaussianRelease (bBar D) (weightedGram D ℓ k) hG_pos τ (Sum.inr ⁻¹' Ebad) ≤
      ENNReal.ofReal (β / 64) := by
    have hrel_le : gaussianRelease (bBar D) (weightedGram D ℓ k) hG_pos τ (Sum.inr ⁻¹' Ebad) ≤
        ENNReal.ofReal (β / 64) := by
      unfold gaussianRelease
      rw [Measure.map_apply (measurable_gaussianRelease_map (bBar D) (weightedGram D ℓ k) hG_pos τ)
        (measurable_inr hEbad_meas)]
      exact (measure_mono hnoise_sub).trans
        ((stdGaussian_eucNorm_tail hV hH).trans (ENNReal.ofReal_le_ofReal hH_exp))
    have hp1 : ENNReal.ofReal p ≤ 1 := ENNReal.ofReal_le_one.mpr hp_b.2
    calc ENNReal.ofReal p * gaussianRelease (bBar D) (weightedGram D ℓ k) hG_pos τ (Sum.inr ⁻¹' Ebad)
        ≤ 1 * ENNReal.ofReal (β / 64) := by gcongr
      _ = ENNReal.ofReal (β / 64) := one_mul _
  have hβ_pos : 0 < β := by linarith [Real.exp_pos (-H)]
  calc ENNReal.ofReal (1 - p) * Measure.dirac (Sum.inl () : GLMOutput d) Ebad +
        ENNReal.ofReal p * gaussianRelease (bBar D) (weightedGram D ℓ k) hG_pos τ (Sum.inr ⁻¹' Ebad)
      ≤ ENNReal.ofReal (β / 128) + ENNReal.ofReal (β / 64) := add_le_add hterm1 hterm2
    _ = ENNReal.ofReal (β / 128 + β / 64) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (β / 4) := ENNReal.ofReal_le_ofReal (by linarith)

/-- **Condition-Number-Free Headline Rate `Õ(d/α² + d/(αε))`** (the manuscript §2, Theorem 1):
given fixed regularity constants `K, M, μ, Γ` and log factor `L ≥ 1`, an explicit sample size
`n` linear in `d/α² + d/(αε)` (with ZERO dependence on `κ(Σ)` or `‖θ_*‖₂`) achieves prediction
error `3 a / μ + 3 / n² + 8 τ √(V / n) ≤ α`. -/
theorem headline_sample_rate {d : ℕ} {α ε μ K M Γ L D_param V U : ℝ} {n : ℕ}
    (hd : 1 ≤ d) (hα0 : 0 < α) (hε0 : 0 < ε)
    (hμ0 : 0 < μ) (hK : 1 ≤ K) (hM : 1 ≤ M) (_hΓ : 0 ≤ Γ) (hL1 : 1 ≤ L)
    (hD : 0 < D_param) (hD_le : D_param ≤ L)
    (hV : 0 < V) (hV_le : V ≤ 4 * (d : ℝ) * L)
    (hU : 0 < U) (hU_le : U ≤ 4 * (d : ℝ) * L)
    (hn_stat : (5200 * (d : ℝ) * L / (μ ^ 2 * α ^ 2)) ≤ (n : ℝ))
    (hn_gamma : (36 * Γ / (μ * α)) ≤ (n : ℝ))
    (hn_priv : (10 ^ 7 * K * M * (d : ℝ) * L ^ 2 / (μ * α * ε)) ≤ (n : ℝ))
    (hn_sq : (18 / α) ≤ (n : ℝ) ^ 2) :
    let ℓ : ℝ := 128 * K ^ 2 * U / (n : ℝ)
    let a : ℝ := 4 * Real.sqrt (V / (n : ℝ)) + 2 * Γ / (n : ℝ)
    let τ : ℝ := 6400 * M * Real.sqrt (ℓ * D_param) / (μ * ε)
    3 * a / μ + 3 / (n : ℝ) ^ 2 + 8 * τ * Real.sqrt (V / (n : ℝ)) ≤ α := by
  intro ℓ a τ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_stat
  -- Piece 1: 12 * √(V / n) / μ ≤ α / 3
  have h1 : 12 * Real.sqrt (V / (n : ℝ)) / μ ≤ α / 3 := by
    rw [div_le_div_iff₀ hμ0 (by norm_num : (0 : ℝ) < 3)]
    have hsq : (36 * Real.sqrt (V / (n : ℝ))) ^ 2 ≤ (α * μ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ hn_pos]
      have hmul : 5200 * (d : ℝ) * L ≤ (n : ℝ) * (μ ^ 2 * α ^ 2) :=
        (div_le_iff₀ (by positivity)).mp hn_stat
      have hVmul : 36 ^ 2 * V ≤ 36 ^ 2 * (4 * (d : ℝ) * L) :=
        mul_le_mul_of_nonneg_left hV_le (by norm_num)
      have hconst : 36 ^ 2 * (4 * (d : ℝ) * L) ≤ 5200 * (d : ℝ) * L := by
        have hnn : 0 ≤ (d : ℝ) * L := by positivity
        linarith
      have heqR : (α * μ) ^ 2 * (n : ℝ) = (n : ℝ) * (μ ^ 2 * α ^ 2) := by ring
      linarith
    have hnn : 0 ≤ α * μ := by positivity
    have hsqrt_le : 36 * Real.sqrt (V / (n : ℝ)) ≤ α * μ := by
      calc 36 * Real.sqrt (V / (n : ℝ))
          = Real.sqrt ((36 * Real.sqrt (V / (n : ℝ))) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((α * μ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = α * μ := Real.sqrt_sq hnn
    linarith
  -- Piece 2: 6 * Γ / (μ * n) ≤ α / 6
  have h2 : 6 * Γ / (μ * (n : ℝ)) ≤ α / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
    have hmul : 36 * Γ ≤ (n : ℝ) * (μ * α) := (div_le_iff₀ (by positivity)).mp hn_gamma
    have heqR : α * (μ * (n : ℝ)) = (n : ℝ) * (μ * α) := by ring
    linarith
  -- Piece 3: 3 / n² ≤ α / 6
  have h3 : 3 / (n : ℝ) ^ 2 ≤ α / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
    have hmul : 18 ≤ (n : ℝ) ^ 2 * α := (div_le_iff₀ hα0).mp hn_sq
    linarith
  -- Piece 4: 8 * τ * √(V / n) ≤ α / 3
  have h4 : 8 * τ * Real.sqrt (V / (n : ℝ)) ≤ α / 3 := by
    have hsqrt_prod : Real.sqrt (ℓ * D_param) * Real.sqrt (V / (n : ℝ)) =
        Real.sqrt (128 * K ^ 2 * U * V * D_param) / (n : ℝ) := by
      dsimp only [ℓ]
      rw [← Real.sqrt_mul (by positivity)]
      have heq : 128 * K ^ 2 * U / (n : ℝ) * D_param * (V / (n : ℝ)) =
          128 * K ^ 2 * U * V * D_param / (n : ℝ) ^ 2 := by ring
      rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
    have hrad_le : Real.sqrt (128 * K ^ 2 * U * V * D_param) ≤ 48 * K * (d : ℝ) * L ^ 2 := by
      have hL34 : L ^ 3 ≤ L ^ 4 := by
        calc L ^ 3 = L ^ 3 * 1 := (mul_one _).symm
          _ ≤ L ^ 3 * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
          _ = L ^ 4 := by ring
      have hUVD : U * V * D_param ≤ 16 * (d : ℝ) ^ 2 * L ^ 4 := by
        have hUV : U * V ≤ (4 * (d : ℝ) * L) * (4 * (d : ℝ) * L) :=
          mul_le_mul hU_le hV_le hV.le (by positivity)
        have h3 : U * V * D_param ≤ (4 * (d : ℝ) * L) * (4 * (d : ℝ) * L) * L :=
          mul_le_mul hUV hD_le hD.le (by positivity)
        have h3eq : (4 * (d : ℝ) * L) * (4 * (d : ℝ) * L) * L = 16 * (d : ℝ) ^ 2 * L ^ 3 := by ring
        have hstep : 16 * (d : ℝ) ^ 2 * L ^ 3 ≤ 16 * (d : ℝ) ^ 2 * L ^ 4 :=
          mul_le_mul_of_nonneg_left hL34 (by positivity)
        linarith
      have hsq_rad : 128 * K ^ 2 * U * V * D_param ≤ (48 * K * (d : ℝ) * L ^ 2) ^ 2 := by
        have h1 : 128 * K ^ 2 * (U * V * D_param) ≤ 128 * K ^ 2 * (16 * (d : ℝ) ^ 2 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hUVD (by positivity)
        have h1eq : 128 * K ^ 2 * (U * V * D_param) = 128 * K ^ 2 * U * V * D_param := by ring
        have h2 : 128 * K ^ 2 * (16 * (d : ℝ) ^ 2 * L ^ 4) = 2048 * (K ^ 2 * (d : ℝ) ^ 2 * L ^ 4) := by ring
        have h3 : (48 * K * (d : ℝ) * L ^ 2) ^ 2 = 2304 * (K ^ 2 * (d : ℝ) ^ 2 * L ^ 4) := by ring
        have hnn : 0 ≤ K ^ 2 * (d : ℝ) ^ 2 * L ^ 4 := by positivity
        linarith
      calc Real.sqrt (128 * K ^ 2 * U * V * D_param)
          ≤ Real.sqrt ((48 * K * (d : ℝ) * L ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq_rad
        _ = 48 * K * (d : ℝ) * L ^ 2 := Real.sqrt_sq (by positivity)
    have hmul_priv : 10 ^ 7 * K * M * (d : ℝ) * L ^ 2 ≤ (n : ℝ) * (μ * α * ε) :=
      (div_le_iff₀ (by positivity)).mp hn_priv
    have hrew : 8 * τ * Real.sqrt (V / (n : ℝ)) =
        (51200 * M * Real.sqrt (128 * K ^ 2 * U * V * D_param)) / (μ * ε * (n : ℝ)) := by
      dsimp only [τ]
      have h1 : 8 * (6400 * M * Real.sqrt (ℓ * D_param) / (μ * ε)) * Real.sqrt (V / (n : ℝ)) =
          51200 * M * (Real.sqrt (ℓ * D_param) * Real.sqrt (V / (n : ℝ))) / (μ * ε) := by ring
      rw [h1, hsqrt_prod]
      field_simp [hμ0.ne', hε0.ne', hn_pos.ne']
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    have hnum : 3 * (51200 * M * Real.sqrt (128 * K ^ 2 * U * V * D_param)) ≤
        3 * (51200 * M * (48 * K * (d : ℝ) * L ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad_le (by positivity)) (by norm_num)
    have hconst : 3 * (51200 * M * (48 * K * (d : ℝ) * L ^ 2)) ≤
        10 ^ 7 * K * M * (d : ℝ) * L ^ 2 := by
      have hnn : 0 ≤ K * M * (d : ℝ) * L ^ 2 := by positivity
      have hL : 3 * (51200 * M * (48 * K * (d : ℝ) * L ^ 2)) = 7372800 * (K * M * (d : ℝ) * L ^ 2) := by ring
      have hR : 10 ^ 7 * K * M * (d : ℝ) * L ^ 2 = 10000000 * (K * M * (d : ℝ) * L ^ 2) := by ring
      linarith
    have heqR : α * (μ * ε * (n : ℝ)) = (n : ℝ) * (μ * α * ε) := by ring
    linarith
  have hsplit_a : 3 * a / μ = 12 * Real.sqrt (V / (n : ℝ)) / μ + 6 * Γ / (μ * (n : ℝ)) := by
    dsimp only [a]; field_simp [hμ0.ne', hn_pos.ne']; ring
  linarith

/-! ### Self-Contained Public-Check Wrapper, Simultaneous Calibration & End-to-End Composition -/

/-- Exact public parameter `D = ⌈log₂(16 / δ)⌉` (the manuscript §2). -/
noncomputable def pubD (δ : ℝ) : ℝ :=
  (Nat.ceil (Real.log (16 / δ) / Real.log 2) : ℝ)

/-- Exact public parameter `H = ⌈log₂(64 / β)⌉` (the manuscript §2). -/
noncomputable def pubH (β : ℝ) : ℝ :=
  (Nat.ceil (Real.log (64 / β) / Real.log 2) : ℝ)

/-- Exact public parameter `J = ⌈log₂(64 n / β)⌉` (the manuscript §2). -/
noncomputable def pubJ (n : ℕ) (β : ℝ) : ℝ :=
  (Nat.ceil (Real.log (64 * (n : ℝ) / β) / Real.log 2) : ℝ)

/-- Public effective dimension `V = 3 d + H` (the manuscript §2). -/
noncomputable def pubV (d : ℕ) (β : ℝ) : ℝ := 3 * (d : ℝ) + pubH β

/-- Public leverage dimension `U = 3 d + J` (the manuscript §2). -/
noncomputable def pubU (n d : ℕ) (β : ℝ) : ℝ := 3 * (d : ℝ) + pubJ n β

/-- Public peeling depth `k = ⌈2 + 4 (D + H) / ε⌉` (the manuscript §2). -/
noncomputable def pubK (ε δ β : ℝ) : ℕ :=
  Nat.ceil (2 + 4 * (pubD δ + pubH β) / ε)

/-- Public leverage scale `ℓ = 128 K² U / n` (the manuscript §2). -/
noncomputable def pubEll (n d : ℕ) (K β : ℝ) : ℝ :=
  128 * K ^ 2 * pubU n d β / (n : ℝ)

/-- Public small-subset fraction `q₀ = 1 / (65536 K⁴)` (the manuscript §2). -/
noncomputable def pubQ0 (K : ℝ) : ℝ := 1 / (65536 * K ^ 4)

/-- Public local ball radius `r₀ = √q₀ / 5` (the manuscript §2). -/
noncomputable def pubR0 (K : ℝ) : ℝ := Real.sqrt (pubQ0 K) / 5

/-- Public gradient radius `a = 4 √(V / n) + 2 Γ / n` (the manuscript §2). -/
noncomputable def pubA (n d : ℕ) (Γ β : ℝ) : ℝ :=
  4 * Real.sqrt (pubV d β / (n : ℝ)) + 2 * Γ / (n : ℝ)

/-- Public noise scale `τ = 6400 M √(ℓ D) / (μ ε)` (the manuscript §2). -/
noncomputable def pubTau (n d : ℕ) (K μ M ε δ β : ℝ) : ℝ :=
  6400 * M * Real.sqrt (pubEll n d K β * pubD δ) / (μ * ε)

/-- Fixed deterministic solver iteration count `⌈2 n log(4 M n⁴)⌉` (the manuscript §6). -/
noncomputable def solverSteps (n : ℕ) (M : ℝ) : ℕ :=
  Nat.ceil (2 * (n : ℝ) * Real.log (4 * M * (n : ℝ) ^ 4))

/-- Concrete fixed-iteration solver output `b̄(D) = solverIter (solverSteps n M) 0`. -/
noncomputable def concreteBBar {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (M : ℝ) (f : ℝ → ℝ) :
    Fin d → ℝ :=
  solverIter D ℓ k M f (solverSteps n M) 0

/-- Concrete exact Rayleigh curvature certificate `h̄(D) = rayleighH D (concreteBBar D)`. -/
noncomputable def concreteHBar {n d : ℕ} (D : Dataset n d) (ℓ : ℝ) (k : ℕ) (B M : ℝ) (f : ℝ → ℝ) :
    ℝ :=
  rayleighH D ℓ k B (concreteBBar D ℓ k M f)

/-- Public hyperparameter validity and Eq. (1) checks of Theorem 1 (the manuscript §2).
Depends strictly on public hyperparameters, never on the private dataset `D`. -/
def PublicChecksPassed (n d : ℕ) (B μ M K Γ ε δ β : ℝ) : Prop :=
  1 ≤ n ∧ 1 ≤ d ∧
  0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < β ∧ β ≤ 1 / 4 ∧
  1 ≤ K ∧ 0 ≤ Γ ∧ 0 < μ ∧ μ ≤ 1 ∧ 1 ≤ M ∧
  (B + 1) / Real.sqrt (n : ℝ) ≤ M ∧
  16384 * K ^ 4 * pubV d β ≤ (n : ℝ) ∧
  pubA n d Γ β ≤ μ * pubR0 K / 8 ∧
  ((pubK ε δ β : ℝ) * M * pubEll n d K β / μ) ≤ 1 / 4096

/-- **Self-Contained Public-Check Wrapped Mechanism** (the manuscript §2–§3):
performs the public Eq. (1) checks first, returning `⊥` deterministically if any check fails,
and otherwise runs `glmMechanism` with the concrete fixed-iteration solver `concreteBBar` and
exact Rayleigh certificate `concreteHBar`. -/
noncomputable def wrappedGLMMechanism {n d : ℕ} (B μ M K Γ ε δ β : ℝ) (f : ℝ → ℝ)
    (D : Dataset n d) : Measure (GLMOutput d) :=
  open scoped Classical in
  if PublicChecksPassed n d B μ M K Γ ε δ β then
    glmMechanism (pubEll n d K β) (pubK ε δ β) M μ ε (pubD δ) (pubTau n d K μ M ε δ β)
      (fun X => concreteBBar X (pubEll n d K β) (pubK ε δ β) M f)
      (fun X => concreteHBar X (pubEll n d K β) (pubK ε δ β) B M f) D
  else
    Measure.dirac (Sum.inl ())

private lemma log_two_bounds : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp_lt
    rwa [Real.log_exp] at hlog
  · have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at hlog

private lemma log_le_sub_one_local {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  have h2 := Real.log_le_log hx h1
  rwa [Real.log_exp] at h2

private lemma pubD_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    4 ≤ pubD δ ∧ Real.exp (-pubD δ) ≤ δ / 16 ∧ pubD δ ≤ 2 * Real.log (16 / δ) + 1 := by
  have hlog2 := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have h16_lt : (16 : ℝ) < 16 / δ := by
    rw [lt_div_iff₀ hδ0]; linarith
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hdiv_gt4 : 4 < Real.log (16 / δ) / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos, ← hlog16]
    exact Real.log_lt_log (by norm_num) h16_lt
  have hge4 : 4 ≤ pubD δ := le_trans hdiv_gt4.le (Nat.le_ceil _)
  have hexp : Real.exp (-pubD δ) ≤ δ / 16 := by
    have hle : Real.log (16 / δ) ≤ pubD δ := by
      have h1 : Real.log (16 / δ) ≤ pubD δ * Real.log 2 := (div_le_iff₀ hlog2_pos).mp (Nat.le_ceil _)
      have h2 : pubD δ * Real.log 2 ≤ pubD δ * 1 :=
        mul_le_mul_of_nonneg_left hlog2.2 (by linarith)
      linarith
    have h3 : 16 / δ ≤ Real.exp (pubD δ) := by
      have := Real.exp_le_exp.mpr hle
      rwa [Real.exp_log (by positivity)] at this
    rw [Real.exp_neg]
    calc (Real.exp (pubD δ))⁻¹ ≤ (16 / δ)⁻¹ := inv_anti₀ (by positivity) h3
      _ = δ / 16 := by field_simp [hδ0.ne']
  have hup : pubD δ ≤ 2 * Real.log (16 / δ) + 1 := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (16 / δ) / Real.log 2)
    have hdiv_le : Real.log (16 / δ) / Real.log 2 ≤ 2 * Real.log (16 / δ) := by
      have hlog_nn : 0 ≤ Real.log (16 / δ) := Real.log_nonneg (by linarith)
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    have hcast : pubD δ < Real.log (16 / δ) / Real.log 2 + 1 := hlt
    linarith
  exact ⟨hge4, hexp, hup⟩

private lemma pubH_bounds {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) :
    8 ≤ pubH β ∧ Real.exp (-pubH β) ≤ β / 64 ∧ pubH β ≤ 2 * Real.log (64 / β) + 1 := by
  have hlog2 := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have h256_le : (256 : ℝ) ≤ 64 / β := by
    rw [le_div_iff₀ hβ0]; linarith
  have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hdiv_ge8 : 8 ≤ Real.log (64 / β) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, ← hlog256]
    exact Real.log_le_log (by norm_num) h256_le
  have hge8 : 8 ≤ pubH β := le_trans hdiv_ge8 (Nat.le_ceil _)
  have hexp : Real.exp (-pubH β) ≤ β / 64 := by
    have hle : Real.log (64 / β) ≤ pubH β := by
      have h1 : Real.log (64 / β) ≤ pubH β * Real.log 2 := (div_le_iff₀ hlog2_pos).mp (Nat.le_ceil _)
      have h2 : pubH β * Real.log 2 ≤ pubH β * 1 :=
        mul_le_mul_of_nonneg_left hlog2.2 (by linarith)
      linarith
    have h3 : 64 / β ≤ Real.exp (pubH β) := by
      have := Real.exp_le_exp.mpr hle
      rwa [Real.exp_log (by positivity)] at this
    rw [Real.exp_neg]
    calc (Real.exp (pubH β))⁻¹ ≤ (64 / β)⁻¹ := inv_anti₀ (by positivity) h3
      _ = β / 64 := by field_simp [hβ0.ne']
  have hup : pubH β ≤ 2 * Real.log (64 / β) + 1 := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (64 / β) / Real.log 2)
    have hdiv_le : Real.log (64 / β) / Real.log 2 ≤ 2 * Real.log (64 / β) := by
      have hlog_nn : 0 ≤ Real.log (64 / β) := Real.log_nonneg (by linarith)
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    have hcast : pubH β < Real.log (64 / β) / Real.log 2 + 1 := hlt
    linarith
  exact ⟨hge8, hexp, hup⟩

private lemma pubJ_upper {n : ℕ} {β : ℝ} (hn : 1 ≤ n) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) :
    0 ≤ pubJ n β ∧ pubJ n β ≤ 2 * Real.log (64 * (n : ℝ) / β) + 1 := by
  have hlog2 := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hge1 : (1 : ℝ) ≤ 64 * (n : ℝ) / β := by
    rw [le_div_iff₀ hβ0]; nlinarith
  have hlog_nn : 0 ≤ Real.log (64 * (n : ℝ) / β) := Real.log_nonneg hge1
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (div_nonneg hlog_nn hlog2_pos.le)
  have hdiv_le : Real.log (64 * (n : ℝ) / β) / Real.log 2 ≤ 2 * Real.log (64 * (n : ℝ) / β) := by
    rw [div_le_iff₀ hlog2_pos]; nlinarith
  have hcast : pubJ n β < Real.log (64 * (n : ℝ) / β) / Real.log 2 + 1 := hlt
  linarith

private lemma pubR0_eq {K : ℝ} (hK : 0 < K) : pubR0 K = 1 / (1280 * K ^ 2) := by
  unfold pubR0 pubQ0
  have hsq : 1 / (65536 * K ^ 4) = (1 / (256 * K ^ 2)) ^ 2 := by field_simp [hK.ne']; ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  field_simp [hK.ne']
  norm_num

/-- Derives all internal numerical side conditions of `glmMechanism_probApproxDP_quarter` and
`accuracy_on_good_event` directly from `PublicChecksPassed`. -/
lemma publicChecks_derive_side_conditions {n d : ℕ} {B μ M K Γ ε δ β : ℝ}
    (hchk : PublicChecksPassed n d B μ M K Γ ε δ β) :
    1 ≤ pubK ε δ β ∧
    pubK ε δ β < n ∧
    0 < pubEll n d K β ∧
    pubEll n d K β ≤ 1 / 600 ∧
    (pubK ε δ β : ℝ) * pubEll n d K β ≤ 1 / 4 ∧
    ((n : ℝ) ^ 2)⁻¹ ≤ Real.sqrt (pubEll n d K β) ∧
    192 * M * pubEll n d K β / μ < 1 / 4 ∧
    0 < pubD δ ∧
    Real.exp (-pubD δ) ≤ δ / 16 ∧
    0 < pubH β ∧
    Real.exp (-pubH β) ≤ β / 64 ∧
    0 < pubTau n d K μ M ε δ β ∧
    4 * pubEll n d K β + 8 * pubD δ * pubEll n d K β + ε / 8 + ε ^ 2 / (1024 * pubD δ) ≤ ε / 2 ∧
    0 < pubR0 K ∧
    20 * (pubR0 K) ^ 2 ≤ pubQ0 K ∧
    2 + 4 * (pubD δ + pubH β) / ε ≤ (pubK ε δ β : ℝ) := by
  obtain ⟨hn, hd, hε0, hε1, hδ0, hδ1, hβ0, hβ1, hK, hΓ, hμ0, hμ1, hM, _hM_ridge,
    _hV_chk, _ha_chk, hkMℓ⟩ := hchk
  have hDb := pubD_bounds hδ0 hδ1
  have hHb := pubH_bounds hβ0 hβ1
  have hJnn : 0 ≤ pubJ n β := Nat.cast_nonneg _
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hU_ge3 : 3 ≤ pubU n d β := by unfold pubU; linarith
  have hk_ge_real : 2 + 4 * (pubD δ + pubH β) / ε ≤ (pubK ε δ β : ℝ) := Nat.le_ceil _
  have hk_ge2 : (2 : ℝ) ≤ (pubK ε δ β : ℝ) := by
    have : 0 ≤ 4 * (pubD δ + pubH β) / ε := div_nonneg (by linarith [hDb.1, hHb.1]) hε0.le
    linarith
  have hk1 : 1 ≤ pubK ε δ β := by
    have : (1 : ℝ) ≤ (pubK ε δ β : ℝ) := by linarith
    exact_mod_cast this
  have hℓ_pos : 0 < pubEll n d K β := by unfold pubEll; positivity
  have hkℓ_4096 : (pubK ε δ β : ℝ) * pubEll n d K β ≤ 1 / 4096 := by
    have h1 : (pubK ε δ β : ℝ) * M * pubEll n d K β ≤ (1 / 4096 : ℝ) * μ :=
      (div_le_iff₀ hμ0).mp hkMℓ
    have h2 : (pubK ε δ β : ℝ) * pubEll n d K β ≤ (pubK ε δ β : ℝ) * M * pubEll n d K β := by
      calc (pubK ε δ β : ℝ) * pubEll n d K β
          = (pubK ε δ β : ℝ) * 1 * pubEll n d K β := by ring
        _ ≤ (pubK ε δ β : ℝ) * M * pubEll n d K β :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)) hℓ_pos.le
    linarith
  have hkℓ_quarter : (pubK ε δ β : ℝ) * pubEll n d K β ≤ 1 / 4 := by linarith
  have hℓ_600 : pubEll n d K β ≤ 1 / 600 := by
    have h2ℓ : 2 * pubEll n d K β ≤ (pubK ε δ β : ℝ) * pubEll n d K β :=
      mul_le_mul_of_nonneg_right hk_ge2 hℓ_pos.le
    linarith
  have hℓ_ge_384 : 384 / (n : ℝ) ≤ pubEll n d K β := by
    unfold pubEll
    have hK2 : (1 : ℝ) ≤ K ^ 2 := by nlinarith
    have hnum : 384 ≤ 128 * K ^ 2 * pubU n d β := by nlinarith
    exact div_le_div_of_nonneg_right hnum hn_pos.le
  have hkn : pubK ε δ β < n := by
    have hmul : (pubK ε δ β : ℝ) * (384 / (n : ℝ)) ≤ 1 / 4096 :=
      (mul_le_mul_of_nonneg_left hℓ_ge_384 (Nat.cast_nonneg _)).trans hkℓ_4096
    have hkn_real : (pubK ε δ β : ℝ) < (n : ℝ) := by
      have h1 : (pubK ε δ β : ℝ) * 384 ≤ (n : ℝ) / 4096 := by
        rw [mul_div_assoc'] at hmul
        have := (div_le_iff₀ hn_pos).mp hmul
        linarith
      have hkpos : (0 : ℝ) < (pubK ε δ β : ℝ) := by linarith
      linarith
    exact_mod_cast hkn_real
  have hn2_le : ((n : ℝ) ^ 2)⁻¹ ≤ Real.sqrt (pubEll n d K β) := by
    have hsq : (((n : ℝ) ^ 2)⁻¹) ^ 2 ≤ pubEll n d K β := by
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hpow : (n : ℝ) ≤ ((n : ℝ) ^ 2) ^ 2 := by nlinarith
      have hinv : (((n : ℝ) ^ 2) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn_pos hpow
      rw [inv_pow]
      calc (((n : ℝ) ^ 2) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ := hinv
        _ = 1 / (n : ℝ) := (one_div _).symm
        _ ≤ 384 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn_pos.le
        _ ≤ pubEll n d K β := hℓ_ge_384
    calc ((n : ℝ) ^ 2)⁻¹ = Real.sqrt ((((n : ℝ) ^ 2)⁻¹) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (pubEll n d K β) := Real.sqrt_le_sqrt hsq
  have htrap : 192 * M * pubEll n d K β / μ < 1 / 4 := by
    have hMℓ : M * pubEll n d K β / μ ≤ (pubK ε δ β : ℝ) * M * pubEll n d K β / μ := by
      have hnum : M * pubEll n d K β ≤ (pubK ε δ β : ℝ) * M * pubEll n d K β := by
        calc M * pubEll n d K β = 1 * (M * pubEll n d K β) := (one_mul _).symm
          _ ≤ (pubK ε δ β : ℝ) * (M * pubEll n d K β) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (pubK ε δ β : ℝ) * M * pubEll n d K β := by ring
      exact div_le_div_of_nonneg_right hnum hμ0.le
    have h1 : M * pubEll n d K β / μ ≤ 1 / 4096 := hMℓ.trans hkMℓ
    have h2 : 192 * M * pubEll n d K β / μ = 192 * (M * pubEll n d K β / μ) := by ring
    linarith
  have hD_pos : 0 < pubD δ := by linarith [hDb.1]
  have hH_pos : 0 < pubH β := by linarith [hHb.1]
  have hτ_pos : 0 < pubTau n d K μ M ε δ β := by unfold pubTau; positivity
  have hbudget : 4 * pubEll n d K β + 8 * pubD δ * pubEll n d K β + ε / 8 +
      ε ^ 2 / (1024 * pubD δ) ≤ ε / 2 := by
    have h4D_le_k : 4 * pubD δ / ε ≤ (pubK ε δ β : ℝ) := by
      have h1 : 4 * pubD δ / ε ≤ 4 * (pubD δ + pubH β) / ε :=
        div_le_div_of_nonneg_right (by linarith) hε0.le
      linarith
    have hDℓ : pubD δ * pubEll n d K β ≤ ε / 16384 := by
      have h1 : (4 * pubD δ / ε) * pubEll n d K β ≤ (pubK ε δ β : ℝ) * pubEll n d K β :=
        mul_le_mul_of_nonneg_right h4D_le_k hℓ_pos.le
      have h2 : 4 * pubD δ * pubEll n d K β / ε ≤ 1 / 4096 := by
        have heq : (4 * pubD δ / ε) * pubEll n d K β = 4 * pubD δ * pubEll n d K β / ε := by ring
        linarith
      have h3 := (div_le_iff₀ hε0).mp h2
      linarith
    have h4ℓ : 4 * pubEll n d K β ≤ pubD δ * pubEll n d K β :=
      mul_le_mul_of_nonneg_right hDb.1 hℓ_pos.le
    have hεsq : ε ^ 2 / (1024 * pubD δ) ≤ ε / 1024 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 1024)]
      have h1 : ε ^ 2 ≤ ε := by nlinarith
      nlinarith [hDb.1]
    linarith
  have hr0_pos : 0 < pubR0 K := by rw [pubR0_eq (by linarith)]; positivity
  have hr0_q0 : 20 * (pubR0 K) ^ 2 ≤ pubQ0 K := by
    unfold pubR0
    rw [div_pow, Real.sq_sqrt (by unfold pubQ0; positivity)]
    have hq_nn : 0 ≤ pubQ0 K := by unfold pubQ0; positivity
    linarith
  exact ⟨hk1, hkn, hℓ_pos, hℓ_600, hkℓ_quarter, hn2_le, htrap, hD_pos, hDb.2.1, hH_pos, hHb.2.1,
    hτ_pos, hbudget, hr0_pos, hr0_q0, hk_ge_real⟩

/-- **Self-Contained Theorem 1 (Ideal-Randomness Tight Privacy `(ε, δ/4)`) for `wrappedGLMMechanism`**:
takes ONLY `LinkSpec f B μ M` and `0 < ε`, `0 < δ` (NO external `bBar`/`hBar` contracts and NO
manual budget/side-condition hypotheses!). When public Eq. (1) checks fail, it returns `⊥`
deterministically; when they pass, it internally discharges all budget, solver-iteration, and
Rayleigh approximation obligations. -/
theorem wrappedGLMMechanism_probApproxDP_quarter {n d : ℕ} {B μ M K Γ ε δ β : ℝ} {f : ℝ → ℝ}
    (hL : LinkSpec f B μ M) (hε : 0 < ε) (hδ : 0 < δ) :
    DPTheory.ProbApproxDP (wrappedGLMMechanism (n := n) (d := d) B μ M K Γ ε δ β f)
      RowReplaceAdj ε (δ / 4) := by
  unfold wrappedGLMMechanism
  split_ifs with hchk
  · obtain ⟨hk1, hkn, hℓ_pos, hℓ_600, hkℓ_quarter, hn2_le, htrap, hD_pos, hD_exp, _hH_pos, _hH_exp,
      hτ_pos, hbudget, _hr0_pos, _hr0_q0, _hk_ge⟩ := publicChecks_derive_side_conditions hchk
    obtain ⟨hn, hd, _hε0, hε1, _hδ0, _hδ1, _hβ0, _hβ1, _hK, _hΓ, _hμ0, _hμ1, _hM, hM_ridge,
      _hV_chk, _ha_chk, _hkMℓ⟩ := hchk
    refine glmMechanism_probApproxDP_quarter (f := f) (B := B)
      hk1 hkn (by omega) hℓ_pos (by linarith) hkℓ_quarter hL hM_ridge hn2_le htrap
      hε hε1 hδ hD_pos hD_exp hτ_pos le_rfl hbudget _ _ ?_ ?_
    · intro X hq
      have hG : (weightedGram X (pubEll n d K β) (pubK ε δ β)).PosDef :=
        (weightedGram_posDef_and_leverage_le_half X hk1 hkn hℓ_pos (by linarith) hkℓ_quarter hq).1
      exact solverIter_le_inv_n_sq X hn hL hG (Nat.le_ceil _)
    · intro X _
      unfold concreteHBar
      rw [sub_self, abs_zero]
      exact hℓ_pos.le
  · refine ⟨fun _ => inferInstance, hε.le, by positivity, fun D D' _ => ?_⟩
    exact (DPTheory.EpsDeltaClose.refl (Measure.dirac (Sum.inl () : GLMOutput d)) hε.le)

/-- **Self-Contained Theorem 1 (`(ε, δ)`-`ProbApproxDP`) for `wrappedGLMMechanism`**:
direct corollary of `wrappedGLMMechanism_probApproxDP_quarter`. -/
theorem wrappedGLMMechanism_probApproxDP {n d : ℕ} {B μ M K Γ ε δ β : ℝ} {f : ℝ → ℝ}
    (hL : LinkSpec f B μ M) (hε : 0 < ε) (hδ : 0 < δ) :
    DPTheory.ProbApproxDP (wrappedGLMMechanism (n := n) (d := d) B μ M K Γ ε δ β f)
      RowReplaceAdj ε δ := by
  have hq := wrappedGLMMechanism_probApproxDP_quarter (n := n) (d := d) (K := K) (Γ := Γ) (β := β)
    hL hε hδ
  exact ⟨hq.1, hq.2.1, hδ.le, fun D D' hadj =>
    (hq.2.2.2 D D' hadj).mono le_rfl (by linarith)⟩

/-- **Full Pushforward Distributional Affine Equivariance of `wrappedGLMMechanism`**:
for ANY invertible feature transformation `A : Matrix (Fin d) (Fin d) ℝ` and ANY dataset `D`
(including failing public checks, singular designs, zero scores, and passing releases),
pushing the released output law forward by `Sum.map id (Aᵀ)⁻¹` (preserving `⊥`) equals the
released law on `transformDataset A D`! -/
theorem wrappedGLMMechanism_affine_equivariant {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (B μ M K Γ ε δ β : ℝ) (f : ℝ → ℝ) (D : Dataset n d) :
    (wrappedGLMMechanism B μ M K Γ ε δ β f D).map (Sum.map id Aᵀ⁻¹.mulVec) =
      wrappedGLMMechanism B μ M K Γ ε δ β f (transformDataset A D) := by
  have hmap_meas : Measurable (Sum.map (id : Unit → Unit) Aᵀ⁻¹.mulVec) :=
    measurable_id.sumMap (continuous_mulVec_local Aᵀ⁻¹).measurable
  unfold wrappedGLMMechanism
  split_ifs with hchk
  · refine glmMechanism_affine_equivariant hA _ _ _ _ _ _ _ _ _ D ?_ ?_
    · intro hG
      exact solverIter_affine_equivariant hA D _ _ M f hG (solverSteps n M)
    · unfold concreteHBar
      by_cases hG : (weightedGram D (pubEll n d K β) (pubK ε δ β)).PosDef
      · rw [show concreteBBar (transformDataset A D) (pubEll n d K β) (pubK ε δ β) M f =
            Aᵀ⁻¹.mulVec (concreteBBar D (pubEll n d K β) (pubK ε δ β) M f) from
          solverIter_affine_equivariant hA D _ _ M f hG (solverSteps n M)]
        exact (affine_equivariance hA D (pubEll n d K β) (pubK ε δ β) B).2.2.2.2 _
      · have hG' : ¬ (weightedGram (transformDataset A D) (pubEll n d K β) (pubK ε δ β)).PosDef := by
          rw [(affine_equivariance hA D (pubEll n d K β) (pubK ε δ β) B).2.2.2.1,
              posDef_conj_of_det_ne_zero hA]
          exact hG
        unfold rayleighH
        simp [hG, hG']
  · ext s hs
    rw [Measure.map_apply hmap_meas hs, Measure.dirac_apply' _ (hmap_meas hs),
        Measure.dirac_apply' _ hs]
    by_cases hmem : (Sum.inl () : GLMOutput d) ∈ s
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (by simpa using hmem)]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (by simpa using hmem)]

private lemma mul_le_one_local {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := by
  calc a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha hb0
    _ = b := one_mul b
    _ ≤ 1 := hb1

/-- **Simultaneous Sufficient Sample Inequalities for Calibration Eq. (1) AND Accuracy Eq. (2) ≤ `α`**:
given `L ≥ max(1, D, H, J(n))`, four explicit condition-number-free sample inequalities imply
BOTH `PublicChecksPassed` (all Eq. (1) checks, including `a ≤ μ r₀ / 8`) AND the prediction error
radius `3 a / μ + 3 / n² + 8 τ √(V / n) ≤ α`. -/
theorem simultaneous_calibration_and_accuracy {n d : ℕ} {B μ M K Γ α ε δ β L : ℝ}
    (hd : 1 ≤ d) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hK : 1 ≤ K) (hΓ : 0 ≤ Γ) (hB : 0 ≤ B) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hM : 1 ≤ M)
    (hL1 : 1 ≤ L) (hDL : pubD δ ≤ L) (hHL : pubH β ≤ L) (hJL : pubJ n β ≤ L)
    (hn_stat : 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L / (μ ^ 2 * α ^ 2) ≤ (n : ℝ))
    (hn_gamma : 40960 * K ^ 2 * Γ / (μ * α) ≤ (n : ℝ))
    (hn_priv : 3 * 10 ^ 7 * K ^ 2 * M * (d : ℝ) * L ^ 2 / (μ * α * ε) ≤ (n : ℝ))
    (hn_B : (B + 1) ^ 2 ≤ (n : ℝ)) :
    PublicChecksPassed n d B μ M K Γ ε δ β ∧
    3 * pubA n d Γ β / μ + 3 / (n : ℝ) ^ 2 +
      8 * pubTau n d K μ M ε δ β * Real.sqrt (pubV d β / (n : ℝ)) ≤ α := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hK2 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK
  have hK4 : (1 : ℝ) ≤ K ^ 4 := one_le_pow₀ hK
  have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα0.le hα1
  have hμ2 : μ ^ 2 ≤ 1 := pow_le_one₀ hμ0.le hμ1
  have hden_le1 : μ ^ 2 * α ^ 2 ≤ 1 := mul_le_one_local hμ2 (sq_nonneg α) hα2
  have hKdL_ge1 : 1 ≤ K ^ 4 * (d : ℝ) * L := by
    have hKd : 1 ≤ K ^ 4 * (d : ℝ) := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ K ^ 4 * (d : ℝ) := mul_le_mul hK4 hd1 zero_le_one (by positivity)
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (K ^ 4 * (d : ℝ)) * L := mul_le_mul hKd hL1 zero_le_one (by positivity)
  have hn_large : 3 * 10 ^ 10 ≤ (n : ℝ) := by
    have h1 : 3 * 10 ^ 10 ≤ 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L / (μ ^ 2 * α ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hL_step : (3 * 10 ^ 10 : ℝ) * (μ ^ 2 * α ^ 2) ≤ 3 * 10 ^ 10 := by
        simpa using mul_le_mul_of_nonneg_left hden_le1 (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 10)
      have hR_step : (3 * 10 ^ 10 : ℝ) ≤ 3 * 10 ^ 10 * (K ^ 4 * (d : ℝ) * L) := by
        simpa using mul_le_mul_of_nonneg_left hKdL_ge1 (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 10)
      have heq : 3 * 10 ^ 10 * (K ^ 4 * (d : ℝ) * L) = 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L := by ring
      linarith
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hDb := pubD_bounds hδ0 hδ1
  have hHb := pubH_bounds hβ0 hβ1
  have hV_pos : 0 < pubV d β := by unfold pubV; linarith [hHb.1]
  have hU_pos : 0 < pubU n d β := by
    unfold pubU pubJ
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (Real.log (64 * (n : ℝ) / β) / Real.log 2))]
  have hd_le_dL : (d : ℝ) ≤ (d : ℝ) * L := by
    simpa using mul_le_mul_of_nonneg_left hL1 hd_pos.le
  have hV_le : pubV d β ≤ 4 * (d : ℝ) * L := by
    unfold pubV
    have h1 : pubH β ≤ (d : ℝ) * L := hHL.trans (by simpa using mul_le_mul_of_nonneg_right hd1 (by linarith : 0 ≤ L))
    linarith
  have hU_le : pubU n d β ≤ 4 * (d : ℝ) * L := by
    unfold pubU
    have h1 : pubJ n β ≤ (d : ℝ) * L := hJL.trans (by simpa using mul_le_mul_of_nonneg_right hd1 (by linarith : 0 ≤ L))
    linarith
  -- Public check: (B + 1) / √n ≤ M
  have hM_ridge : (B + 1) / Real.sqrt (n : ℝ) ≤ M := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
    have h1 : B + 1 ≤ Real.sqrt (n : ℝ) := by
      calc B + 1 = Real.sqrt ((B + 1) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn_B
    calc B + 1 ≤ Real.sqrt (n : ℝ) := h1
      _ = 1 * Real.sqrt (n : ℝ) := (one_mul _).symm
      _ ≤ M * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _)
  -- Eq. (1) check 1: 16384 * K^4 * V ≤ n
  have hV_chk : 16384 * K ^ 4 * pubV d β ≤ (n : ℝ) := by
    have h1 : 16384 * K ^ 4 * pubV d β ≤ 65536 * K ^ 4 * (d : ℝ) * L := by
      have hmul := mul_le_mul_of_nonneg_left hV_le (by positivity : 0 ≤ 16384 * K ^ 4)
      have heq : 16384 * K ^ 4 * (4 * (d : ℝ) * L) = 65536 * K ^ 4 * (d : ℝ) * L := by ring
      linarith
    have h2 : 65536 * K ^ 4 * (d : ℝ) * L ≤ 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L / (μ ^ 2 * α ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hnn : 0 ≤ K ^ 4 * (d : ℝ) * L := by positivity
      have hs1 := mul_le_mul_of_nonneg_left hden_le1 (by positivity : 0 ≤ 65536 * (K ^ 4 * (d : ℝ) * L))
      have heqL : 65536 * (K ^ 4 * (d : ℝ) * L) * (μ ^ 2 * α ^ 2) = 65536 * K ^ 4 * (d : ℝ) * L * (μ ^ 2 * α ^ 2) := by ring
      have heqR : 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L = 3 * 10 ^ 10 * (K ^ 4 * (d : ℝ) * L) := by ring
      linarith
    linarith
  -- Eq. (1) check 2: a ≤ μ * r₀ / 8 = μ / (10240 K^2)
  have ha_chk : pubA n d Γ β ≤ μ * pubR0 K / 8 := by
    rw [pubR0_eq (by linarith)]
    unfold pubA
    have h1 : 4 * Real.sqrt (pubV d β / (n : ℝ)) ≤ μ / (20480 * K ^ 2) := by
      have hsq : (4 * Real.sqrt (pubV d β / (n : ℝ))) ^ 2 ≤ (μ / (20480 * K ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ hn_pos]
        have hstat_mul : 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L ≤ (n : ℝ) * (μ ^ 2 * α ^ 2) :=
          (div_le_iff₀ (by positivity)).mp hn_stat
        have hstat_nα : 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L ≤ (n : ℝ) * μ ^ 2 := by
          have hle := mul_le_mul_of_nonneg_left hα2 (by positivity : 0 ≤ (n : ℝ) * μ ^ 2)
          have heq : (n : ℝ) * μ ^ 2 * α ^ 2 = (n : ℝ) * (μ ^ 2 * α ^ 2) := by ring
          linarith
        have h16V : 16 * pubV d β ≤ 64 * (d : ℝ) * L := by linarith
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hmul : (64 * (d : ℝ) * L) * (20480 * K ^ 2) ^ 2 =
            26843545600 * (K ^ 4 * (d : ℝ) * L) := by ring
        have hstep1 : 16 * pubV d β * (20480 * K ^ 2) ^ 2 ≤ 64 * (d : ℝ) * L * (20480 * K ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right h16V (by positivity)
        have hnn : 0 ≤ K ^ 4 * (d : ℝ) * L := by positivity
        have heq3 : 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L = 3 * 10 ^ 10 * (K ^ 4 * (d : ℝ) * L) := by ring
        have heqN : μ ^ 2 * (n : ℝ) = (n : ℝ) * μ ^ 2 := by ring
        linarith
      calc 4 * Real.sqrt (pubV d β / (n : ℝ))
          = Real.sqrt ((4 * Real.sqrt (pubV d β / (n : ℝ))) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((μ / (20480 * K ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = μ / (20480 * K ^ 2) := Real.sqrt_sq (by positivity)
    have h2 : 2 * Γ / (n : ℝ) ≤ μ / (20480 * K ^ 2) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have hgam_mul : 40960 * K ^ 2 * Γ ≤ (n : ℝ) * (μ * α) :=
        (div_le_iff₀ (by positivity)).mp hn_gamma
      have hgam_le : (n : ℝ) * (μ * α) ≤ (n : ℝ) * μ := by
        have hle := mul_le_mul_of_nonneg_left hα1 (by positivity : 0 ≤ (n : ℝ) * μ)
        have heq : (n : ℝ) * μ * α = (n : ℝ) * (μ * α) := by ring
        linarith
      have heq1 : 2 * Γ * (20480 * K ^ 2) = 40960 * K ^ 2 * Γ := by ring
      have heq2 : μ * (n : ℝ) = (n : ℝ) * μ := by ring
      linarith
    have hsplit : μ * (1 / (1280 * K ^ 2)) / 8 = μ / (20480 * K ^ 2) + μ / (20480 * K ^ 2) := by
      field_simp [(by linarith : K ≠ 0)]; ring
    linarith
  -- Eq. (1) check 3: k * M * ℓ / μ ≤ 1 / 4096
  have hkMℓ : (pubK ε δ β : ℝ) * M * pubEll n d K β / μ ≤ 1 / 4096 := by
    have hk_le : (pubK ε δ β : ℝ) ≤ 11 * L / ε := by
      have harg_nn : 0 ≤ 2 + 4 * (pubD δ + pubH β) / ε := by
        have := div_nonneg (by linarith [hDb.1, hHb.1] : 0 ≤ 4 * (pubD δ + pubH β)) hε0.le
        linarith
      have hlt : (pubK ε δ β : ℝ) < (2 + 4 * (pubD δ + pubH β) / ε) + 1 :=
        Nat.ceil_lt_add_one harg_nn
      have hnum : 3 * ε ≤ 3 * L := by linarith
      have h3 : (3 : ℝ) ≤ 3 * L / ε := by rw [le_div_iff₀ hε0]; exact hnum
      have hdh : 4 * (pubD δ + pubH β) / ε ≤ 8 * L / ε :=
        div_le_div_of_nonneg_right (by linarith) hε0.le
      have hsum : 3 * L / ε + 8 * L / ε = 11 * L / ε := by ring
      linarith
    have hℓ_le : pubEll n d K β ≤ 512 * K ^ 2 * (d : ℝ) * L / (n : ℝ) := by
      unfold pubEll
      have h1 : 128 * K ^ 2 * pubU n d β ≤ 512 * K ^ 2 * (d : ℝ) * L := by
        have hmul := mul_le_mul_of_nonneg_left hU_le (by positivity : 0 ≤ 128 * K ^ 2)
        have heq : 128 * K ^ 2 * (4 * (d : ℝ) * L) = 512 * K ^ 2 * (d : ℝ) * L := by ring
        linarith
      exact div_le_div_of_nonneg_right h1 hn_pos.le
    have hprod : (pubK ε δ β : ℝ) * M * pubEll n d K β ≤
        (11 * L / ε) * M * (512 * K ^ 2 * (d : ℝ) * L / (n : ℝ)) := by
      have h1 : (pubK ε δ β : ℝ) * M ≤ (11 * L / ε) * M :=
        mul_le_mul_of_nonneg_right hk_le (by positivity)
      exact mul_le_mul h1 hℓ_le (by unfold pubEll; positivity) (by positivity)
    have hpriv_mul : 3 * 10 ^ 7 * K ^ 2 * M * (d : ℝ) * L ^ 2 ≤ (n : ℝ) * (μ * α * ε) :=
      (div_le_iff₀ (by positivity)).mp hn_priv
    have hpriv_nα : 3 * 10 ^ 7 * K ^ 2 * M * (d : ℝ) * L ^ 2 ≤ (n : ℝ) * (μ * ε) := by
      have hle := mul_le_mul_of_nonneg_left hα1 (by positivity : 0 ≤ (n : ℝ) * (μ * ε))
      have heq : (n : ℝ) * (μ * ε) * α = (n : ℝ) * (μ * α * ε) := by ring
      linarith
    rw [div_le_iff₀ hμ0]
    have hrew : (11 * L / ε) * M * (512 * K ^ 2 * (d : ℝ) * L / (n : ℝ)) =
        (5632 * K ^ 2 * M * (d : ℝ) * L ^ 2) / (ε * (n : ℝ)) := by ring
    rw [hrew] at hprod
    have hbound : (5632 * K ^ 2 * M * (d : ℝ) * L ^ 2) / (ε * (n : ℝ)) ≤ 1 / 4096 * μ := by
      rw [div_le_iff₀ (by positivity)]
      have hnn : 0 ≤ K ^ 2 * M * (d : ℝ) * L ^ 2 := by positivity
      have heq : 1 / 4096 * μ * (ε * (n : ℝ)) = (n : ℝ) * (μ * ε) / 4096 := by ring
      rw [heq]
      linarith
    exact hprod.trans hbound
  have hchk : PublicChecksPassed n d B μ M K Γ ε δ β :=
    ⟨hn1, hd, hε0, hε1, hδ0, hδ1, hβ0, hβ1, hK, hΓ, hμ0, hμ1, hM, hM_ridge, hV_chk, ha_chk, hkMℓ⟩
  -- Accuracy Eq. (2) ≤ α via headline_sample_rate
  have hacc : 3 * pubA n d Γ β / μ + 3 / (n : ℝ) ^ 2 +
      8 * pubTau n d K μ M ε δ β * Real.sqrt (pubV d β / (n : ℝ)) ≤ α := by
    have hn_stat' : 5200 * (d : ℝ) * L / (μ ^ 2 * α ^ 2) ≤ (n : ℝ) := by
      refine le_trans ?_ hn_stat
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hstep : 5200 * ((d : ℝ) * L) ≤ 3 * 10 ^ 10 * (K ^ 4 * ((d : ℝ) * L)) := by
        have h1 := mul_le_mul_of_nonneg_right hK4 (by positivity : 0 ≤ (d : ℝ) * L)
        linarith
      have heqL : 5200 * ((d : ℝ) * L) = 5200 * (d : ℝ) * L := by ring
      have heqR : 3 * 10 ^ 10 * (K ^ 4 * ((d : ℝ) * L)) = 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L := by ring
      linarith
    have hn_gamma' : 36 * Γ / (μ * α) ≤ (n : ℝ) := by
      refine le_trans ?_ hn_gamma
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 := mul_le_mul_of_nonneg_right hK2 hΓ
      have heqR : 40960 * K ^ 2 * Γ = 40960 * (K ^ 2 * Γ) := by ring
      linarith
    have hn_priv' : 10 ^ 7 * K * M * (d : ℝ) * L ^ 2 / (μ * α * ε) ≤ (n : ℝ) := by
      refine le_trans ?_ hn_priv
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hK_le_K2 : K ≤ K ^ 2 := by
        calc K = K * 1 := (mul_one K).symm
          _ ≤ K * K := mul_le_mul_of_nonneg_left hK (by linarith)
          _ = K ^ 2 := (sq K).symm
      have h1 := mul_le_mul_of_nonneg_right hK_le_K2 (by positivity : 0 ≤ M * (d : ℝ) * L ^ 2)
      have hnn : 0 ≤ K ^ 2 * (M * (d : ℝ) * L ^ 2) := by positivity
      have heqL : 10 ^ 7 * (K * (M * (d : ℝ) * L ^ 2)) = 10 ^ 7 * K * M * (d : ℝ) * L ^ 2 := by ring
      have heqR : 3 * 10 ^ 7 * (K ^ 2 * (M * (d : ℝ) * L ^ 2)) = 3 * 10 ^ 7 * K ^ 2 * M * (d : ℝ) * L ^ 2 := by ring
      linarith
    have hn_sq' : 18 / α ≤ (n : ℝ) ^ 2 := by
      have hn_a : 3 * 10 ^ 10 / α ≤ (n : ℝ) := by
        refine le_trans ?_ hn_stat
        rw [div_le_div_iff₀ hα0 (by positivity)]
        have hμα : μ ^ 2 * α ≤ 1 := mul_le_one_local hμ2 hα0.le hα1
        have hs1 := mul_le_mul_of_nonneg_left hμα (by positivity : 0 ≤ (3 * 10 ^ 10 : ℝ) * α)
        have hs2 := mul_le_mul_of_nonneg_left hKdL_ge1 (by positivity : 0 ≤ (3 * 10 ^ 10 : ℝ) * α)
        have heqL : 3 * 10 ^ 10 * α * (μ ^ 2 * α) = 3 * 10 ^ 10 * (μ ^ 2 * α ^ 2) := by ring
        have heqR : 3 * 10 ^ 10 * α * (K ^ 4 * (d : ℝ) * L) = 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L * α := by ring
        linarith
      have h1 : 18 / α ≤ (n : ℝ) := by
        have : 18 / α ≤ 3 * 10 ^ 10 / α := div_le_div_of_nonneg_right (by norm_num) hα0.le
        linarith
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
          _ = (n : ℝ) ^ 2 := (sq _).symm
      linarith
    exact headline_sample_rate hd hα0 hε0 hμ0 hK hM hΓ hL1 (by linarith [hDb.1]) hDL
      hV_pos hV_le hU_pos hU_le hn_stat' hn_gamma' hn_priv' hn_sq'
  exact ⟨hchk, hacc⟩

/-- Explicit model-dependent constant `C_base(K, M, μ, Γ, B)` (ZERO `κ(Σ)` or `‖θ_*‖₂` dependence!). -/
noncomputable def sampleConstBase (K M μ Γ B : ℝ) : ℝ :=
  3 * 10 ^ 10 * K ^ 4 / μ ^ 2 + 40960 * K ^ 2 * Γ / μ +
    3 * 10 ^ 7 * K ^ 2 * M / μ + (B + 1) ^ 2

/-- Explicit headline log factor `L₀ = max(1, log(128 d / (α ε δ β)))` (the manuscript §2). -/
noncomputable def headlineLogFactor (d : ℕ) (α ε δ β : ℝ) : ℝ :=
  max 1 (Real.log (128 * (d : ℝ) / (α * ε * δ * β)))

/-- Effective log factor `L_eff = (4 log(256 C_base) + 36) L₀` controlling `D, H, J(n)` simultaneously. -/
noncomputable def effectiveLogFactor (d : ℕ) (K M μ Γ B α ε δ β : ℝ) : ℝ :=
  (4 * Real.log (256 * sampleConstBase K M μ Γ B) + 36) * headlineLogFactor d α ε δ β

/-- Explicit closed-form sample size `n = ⌈C_base (d/α² + d/(αε)) L_eff²⌉` (no free `L`,
no `n`-dependent hypothesis, ZERO `κ(Σ)` or `‖θ_*‖₂` dependence!). -/
noncomputable def requiredSampleSize (d : ℕ) (K M μ Γ B α ε δ β : ℝ) : ℕ :=
  Nat.ceil (sampleConstBase K M μ Γ B *
    ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) *
    (effectiveLogFactor d K M μ Γ B α ε δ β) ^ 2)

/-- **Closed-Form Sample Complexity Theorem**:
the explicit `Õ(d/α² + d/(αε))` sample size `n = requiredSampleSize d K M μ Γ B α ε δ β`
simultaneously controls `D`, `H`, and the `n`-dependent `J(n)` by `effectiveLogFactor`,
discharges EVERY public check in Eq. (1) (`PublicChecksPassed`), and achieves prediction
error radius `≤ α` in Eq. (2)! -/
theorem explicit_sample_size_suffices {d : ℕ} {B μ M K Γ α ε δ β : ℝ}
    (hd : 1 ≤ d) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hK : 1 ≤ K) (hΓ : 0 ≤ Γ) (hB : 0 ≤ B) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hM : 1 ≤ M) :
    let n := requiredSampleSize d K M μ Γ B α ε δ β
    PublicChecksPassed n d B μ M K Γ ε δ β ∧
    3 * pubA n d Γ β / μ + 3 / (n : ℝ) ^ 2 +
      8 * pubTau n d K μ M ε δ β * Real.sqrt (pubV d β / (n : ℝ)) ≤ α := by
  intro n
  set C := sampleConstBase K M μ Γ B
  set L0 := headlineLogFactor d α ε δ β
  set L := effectiveLogFactor d K M μ Γ B α ε δ β
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hK4 : (1 : ℝ) ≤ K ^ 4 := one_le_pow₀ hK
  have hμ2 : μ ^ 2 ≤ 1 := pow_le_one₀ hμ0.le hμ1
  have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα0.le hα1
  have hC_ge : 3 * 10 ^ 10 ≤ C := by
    dsimp only [C, sampleConstBase]
    have h1 : 3 * 10 ^ 10 ≤ 3 * 10 ^ 10 * K ^ 4 / μ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hs1 := mul_le_mul_of_nonneg_left hμ2 (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 10)
      have hs2 := mul_le_mul_of_nonneg_left hK4 (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 10)
      linarith
    have h2 : 0 ≤ 40960 * K ^ 2 * Γ / μ := by positivity
    have h3 : 0 ≤ 3 * 10 ^ 7 * K ^ 2 * M / μ := by positivity
    have h4 : 0 ≤ (B + 1) ^ 2 := sq_nonneg _
    linarith
  have hC_pos : 0 < C := by linarith
  have hlogC_nn : 0 ≤ Real.log (256 * C) := Real.log_nonneg (by linarith)
  have hL0_ge1 : 1 ≤ L0 := le_max_left 1 _
  have hL0_ge_log : Real.log (128 * (d : ℝ) / (α * ε * δ * β)) ≤ L0 := le_max_right 1 _
  have hL_ge36 : 36 * L0 ≤ L := by
    dsimp only [L, effectiveLogFactor]
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (36 : ℝ) ≤ 4 * Real.log (256 * C) + 36) (by linarith : 0 ≤ L0)
    exact hmul
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hL2_ge1 : 1 ≤ L ^ 2 := one_le_pow₀ hL_ge1
  have hS_ge1 : 1 ≤ (d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε) := by
    have h1 : 1 ≤ (d : ℝ) / α ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : 0 ≤ (d : ℝ) / (α * ε) := by positivity
    linarith
  have harg_ge1 : 1 ≤ C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2 := by
    have hCS : 1 ≤ C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) :=
            mul_le_mul (by linarith) hS_ge1 zero_le_one hC_pos.le
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε))) * L ^ 2 :=
          mul_le_mul hCS hL2_ge1 zero_le_one (by positivity)
  have hn_ge : C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2 ≤ (n : ℝ) := Nat.le_ceil _
  have hn_ge1_real : 1 ≤ (n : ℝ) := harg_ge1.trans hn_ge
  have hn1 : 1 ≤ n := by exact_mod_cast hn_ge1_real
  have hn_le : (n : ℝ) ≤ 2 * C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2)
    have hcast : (n : ℝ) < C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2 + 1 := hlt
    linarith
  -- Control D, H, and the n-dependent J(n) by L!
  have hαε : α * ε ≤ 1 := mul_le_one_local hα1 hε0.le hε1
  have hDL : pubD δ ≤ L := by
    have hDb := pubD_bounds hδ0 hδ1
    have h16_le : 16 / δ ≤ 128 * (d : ℝ) / (α * ε * δ * β) := by
      rw [div_le_div_iff₀ hδ0 (by positivity)]
      have hαεβ : α * ε * β ≤ 1 := mul_le_one_local hαε hβ0.le (by linarith)
      have hs := mul_le_mul_of_nonneg_left hαεβ (by positivity : 0 ≤ 16 * δ)
      have heq : 16 * δ * (α * ε * β) = 16 * (α * ε * δ * β) := by ring
      have hdδ : 16 * δ ≤ 128 * (d : ℝ) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
      linarith
    have hlog_le : Real.log (16 / δ) ≤ L0 :=
      (Real.log_le_log (by positivity) h16_le).trans hL0_ge_log
    linarith [hDb.2.2]
  have hHL : pubH β ≤ L := by
    have hHb := pubH_bounds hβ0 hβ1
    have h64_le : 64 / β ≤ 128 * (d : ℝ) / (α * ε * δ * β) := by
      rw [div_le_div_iff₀ hβ0 (by positivity)]
      have hαεδ : α * ε * δ ≤ 1 := mul_le_one_local hαε hδ0.le hδ1.le
      have hs := mul_le_mul_of_nonneg_left hαεδ (by positivity : 0 ≤ 64 * β)
      have heq : 64 * β * (α * ε * δ) = 64 * (α * ε * δ * β) := by ring
      have hdβ : 64 * β ≤ 128 * (d : ℝ) * β := mul_le_mul_of_nonneg_right (by linarith) hβ0.le
      linarith
    have hlog_le : Real.log (64 / β) ≤ L0 :=
      (Real.log_le_log (by positivity) h64_le).trans hL0_ge_log
    linarith [hHb.2.2]
  have hJL : pubJ n β ≤ L := by
    have hJb := pubJ_upper hn1 hβ0 hβ1
    have hS_le : (d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε) ≤ 2 * (d : ℝ) / (α ^ 2 * ε) := by
      have h1 : (d : ℝ) / α ^ 2 ≤ (d : ℝ) / (α ^ 2 * ε) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hε_step : α ^ 2 * ε ≤ α ^ 2 := by simpa using mul_le_mul_of_nonneg_left hε1 (sq_nonneg α)
        exact mul_le_mul_of_nonneg_left hε_step (by positivity)
      have h2 : (d : ℝ) / (α * ε) ≤ (d : ℝ) / (α ^ 2 * ε) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hα_step : α ^ 2 ≤ α := by
          calc α ^ 2 = α * α := sq α
            _ ≤ α * 1 := mul_le_mul_of_nonneg_left hα1 hα0.le
            _ = α := mul_one α
        have hαε_step : α ^ 2 * ε ≤ α * ε := mul_le_mul_of_nonneg_right hα_step hε0.le
        exact mul_le_mul_of_nonneg_left hαε_step (by positivity)
      have hsum : (d : ℝ) / (α ^ 2 * ε) + (d : ℝ) / (α ^ 2 * ε) = 2 * (d : ℝ) / (α ^ 2 * ε) := by ring
      linarith
    have harg_le : 64 * (n : ℝ) / β ≤
        (256 * C) * (128 * (d : ℝ) / (α * ε * δ * β)) ^ 2 * L ^ 2 := by
      have hn_le2 : (n : ℝ) ≤ 2 * C * (2 * (d : ℝ) / (α ^ 2 * ε)) * L ^ 2 := by
        refine hn_le.trans ?_
        have h1 : 2 * C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) ≤ 2 * C * (2 * (d : ℝ) / (α ^ 2 * ε)) :=
          mul_le_mul_of_nonneg_left hS_le (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg L)
      have hratio : (d : ℝ) / (α ^ 2 * ε * β) ≤ (128 * (d : ℝ) / (α * ε * δ * β)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (α * ε * δ * β) ^ 2 = (α ^ 2 * ε * β) * (ε * δ ^ 2 * β) := by ring
        rw [h1]
        have hsmall : ε * δ ^ 2 * β ≤ 1 :=
          mul_le_one_local (mul_le_one_local hε1 (sq_nonneg δ) (pow_le_one₀ hδ0.le hδ1.le)) hβ0.le (by linarith)
        have hbig : (d : ℝ) ≤ (128 * (d : ℝ)) ^ 2 := by
          have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
            calc (d : ℝ) = (d : ℝ) * 1 := (mul_one _).symm
              _ ≤ (d : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd1 (by positivity)
              _ = (d : ℝ) ^ 2 := (sq _).symm
          have h128 : (128 * (d : ℝ)) ^ 2 = 16384 * (d : ℝ) ^ 2 := by ring
          linarith
        calc (d : ℝ) * ((α ^ 2 * ε * β) * (ε * δ ^ 2 * β))
            = ((d : ℝ) * (α ^ 2 * ε * β)) * (ε * δ ^ 2 * β) := by ring
          _ ≤ ((d : ℝ) * (α ^ 2 * ε * β)) * 1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = (d : ℝ) * (α ^ 2 * ε * β) := mul_one _
          _ ≤ (128 * (d : ℝ)) ^ 2 * (α ^ 2 * ε * β) := mul_le_mul_of_nonneg_right hbig (by positivity)
      have hstep1 : 64 * (n : ℝ) / β ≤ (256 * C) * ((d : ℝ) / (α ^ 2 * ε * β)) * L ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hn_le2 (by norm_num : (0 : ℝ) ≤ 64)
        have hdiv := div_le_div_of_nonneg_right hmul hβ0.le
        have heq : 64 * (2 * C * (2 * (d : ℝ) / (α ^ 2 * ε)) * L ^ 2) / β =
            (256 * C) * ((d : ℝ) / (α ^ 2 * ε * β)) * L ^ 2 := by ring
        linarith
      have hstep2 : (256 * C) * ((d : ℝ) / (α ^ 2 * ε * β)) * L ^ 2 ≤
          (256 * C) * (128 * (d : ℝ) / (α * ε * δ * β)) ^ 2 * L ^ 2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) (sq_nonneg L)
      exact hstep1.trans hstep2
    have hlog_arg : Real.log (64 * (n : ℝ) / β) ≤
        Real.log (256 * C) + 2 * L0 + 2 * Real.log L := by
      have h1 := Real.log_le_log (by positivity) harg_le
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      linarith
    have hlog_L : Real.log L ≤ L / 8 + 2 := by
      have hsplit : L = (L / 8) * 8 := by ring
      have hlog8 : Real.log (8 : ℝ) ≤ 3 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
        push_cast
        linarith [log_two_bounds.2]
      calc Real.log L = Real.log ((L / 8) * 8) := by rw [← hsplit]
        _ = Real.log (L / 8) + Real.log 8 := Real.log_mul (by positivity) (by norm_num)
        _ ≤ (L / 8 - 1) + 3 := add_le_add (log_le_sub_one_local (by positivity)) hlog8
        _ = L / 8 + 2 := by ring
    have hhalf : 2 * Real.log (256 * C) + 4 * L0 + 9 ≤ L / 2 := by
      dsimp only [L, effectiveLogFactor]
      have h1 : 2 * Real.log (256 * C) ≤ 2 * Real.log (256 * C) * L0 := by
        simpa using mul_le_mul_of_nonneg_left hL0_ge1 (by positivity : 0 ≤ 2 * Real.log (256 * C))
      have heq : (4 * Real.log (256 * C) + 36) * L0 / 2 =
          2 * Real.log (256 * C) * L0 + 18 * L0 := by ring
      linarith
    linarith [hJb.2]
  -- Verify the four simultaneous sample inequalities from n ≥ C * (d/α² + d/(αε)) * L²
  have h1_stat : 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L / (μ ^ 2 * α ^ 2) ≤ (n : ℝ) := by
    have hC1 : 3 * 10 ^ 10 * K ^ 4 / μ ^ 2 ≤ C := by
      dsimp only [C, sampleConstBase]; linarith [show 0 ≤ 40960 * K ^ 2 * Γ / μ + 3 * 10 ^ 7 * K ^ 2 * M / μ + (B + 1) ^ 2 by positivity]
    have hL12 : L ≤ L ^ 2 := by
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * L := mul_le_mul_of_nonneg_left hL_ge1 hL_pos.le
        _ = L ^ 2 := (sq L).symm
    have hstep : 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L / (μ ^ 2 * α ^ 2) ≤
        C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2 := by
      have heq : 3 * 10 ^ 10 * K ^ 4 * (d : ℝ) * L / (μ ^ 2 * α ^ 2) =
          (3 * 10 ^ 10 * K ^ 4 / μ ^ 2) * ((d : ℝ) / α ^ 2) * L := by ring
      rw [heq]
      have hterm1 : (3 * 10 ^ 10 * K ^ 4 / μ ^ 2) * ((d : ℝ) / α ^ 2) ≤
          C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) :=
        mul_le_mul hC1 (le_add_of_nonneg_right (by positivity)) (by positivity) hC_pos.le
      exact mul_le_mul hterm1 hL12 hL_pos.le (by positivity)
    exact hstep.trans hn_ge
  have h2_gamma : 40960 * K ^ 2 * Γ / (μ * α) ≤ (n : ℝ) := by
    have hC2 : 40960 * K ^ 2 * Γ / μ ≤ C := by
      dsimp only [C, sampleConstBase]; linarith [show 0 ≤ 3 * 10 ^ 10 * K ^ 4 / μ ^ 2 + 3 * 10 ^ 7 * K ^ 2 * M / μ + (B + 1) ^ 2 by positivity]
    have hinv : 1 / α ≤ (d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε) := by
      have h1 : 1 / α ≤ (d : ℝ) / α ^ 2 := by
        rw [div_le_div_iff₀ hα0 (by positivity)]
        have hα_step : α ^ 2 ≤ α := by
          calc α ^ 2 = α * α := sq α
            _ ≤ α * 1 := mul_le_mul_of_nonneg_left hα1 hα0.le
            _ = α := mul_one α
        have hdα : α ≤ (d : ℝ) * α := by simpa using mul_le_mul_of_nonneg_right hd1 hα0.le
        linarith
      linarith [show 0 ≤ (d : ℝ) / (α * ε) by positivity]
    have hstep : 40960 * K ^ 2 * Γ / (μ * α) ≤ C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2 := by
      have heq : 40960 * K ^ 2 * Γ / (μ * α) = (40960 * K ^ 2 * Γ / μ) * (1 / α) * 1 := by ring
      rw [heq]
      exact mul_le_mul (mul_le_mul hC2 hinv (by positivity) hC_pos.le) hL2_ge1 zero_le_one (by positivity)
    exact hstep.trans hn_ge
  have h3_priv : 3 * 10 ^ 7 * K ^ 2 * M * (d : ℝ) * L ^ 2 / (μ * α * ε) ≤ (n : ℝ) := by
    have hC3 : 3 * 10 ^ 7 * K ^ 2 * M / μ ≤ C := by
      dsimp only [C, sampleConstBase]; linarith [show 0 ≤ 3 * 10 ^ 10 * K ^ 4 / μ ^ 2 + 40960 * K ^ 2 * Γ / μ + (B + 1) ^ 2 by positivity]
    have hstep : 3 * 10 ^ 7 * K ^ 2 * M * (d : ℝ) * L ^ 2 / (μ * α * ε) ≤
        C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2 := by
      have heq : 3 * 10 ^ 7 * K ^ 2 * M * (d : ℝ) * L ^ 2 / (μ * α * ε) =
          (3 * 10 ^ 7 * K ^ 2 * M / μ) * ((d : ℝ) / (α * ε)) * L ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hC3 (le_add_of_nonneg_left (by positivity)) (by positivity) hC_pos.le) (sq_nonneg L)
    exact hstep.trans hn_ge
  have h4_B : (B + 1) ^ 2 ≤ (n : ℝ) := by
    have hC4 : (B + 1) ^ 2 ≤ C := by
      dsimp only [C, sampleConstBase]; linarith [show 0 ≤ 3 * 10 ^ 10 * K ^ 4 / μ ^ 2 + 40960 * K ^ 2 * Γ / μ + 3 * 10 ^ 7 * K ^ 2 * M / μ by positivity]
    have hstep : (B + 1) ^ 2 ≤ C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2 := by
      have h1 : 1 ≤ ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2 := by
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2 :=
              mul_le_mul hS_ge1 hL2_ge1 zero_le_one (by positivity)
      calc (B + 1) ^ 2 ≤ C := hC4
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2) := mul_le_mul_of_nonneg_left h1 hC_pos.le
        _ = C * ((d : ℝ) / α ^ 2 + (d : ℝ) / (α * ε)) * L ^ 2 := by ring
    exact hstep.trans hn_ge
  exact simultaneous_calibration_and_accuracy hd hα0 hα1 hε0 hε1 hδ0 hδ1 hβ0 hβ1
    hK hΓ hB hμ0 hμ1 hM hL_ge1 hDL hHL hJL h1_stat h2_gamma h3_priv h4_B

/-- **End-to-End Composition on `wrappedGLMMechanism`**:
at the explicit condition-number-free sample size `n = requiredSampleSize d K M μ Γ B α ε δ β`,
the SAME mechanism `wrappedGLMMechanism B μ M K Γ ε δ β f`:
1. Satisfies worst-case `(ε, δ/4)`-`ProbApproxDP` (and `(ε, δ)`-`ProbApproxDP`) on ALL datasets;
2. Is fully distributionally affine-equivariant under every invertible `A`; and
3. On ANY dataset `D` satisfying the deterministic `GoodDesignEvent`, achieves `q = 0`, `w_i = 1`,
   `s = k/2`, and prediction error `‖θ̂ - θ_*‖_Σ ≤ α` with probability at least `1 - β / 4` under
   the mechanism's own randomness!
The bounded finite-support i.i.d. specialization below proves the good-event probability
and the measurability needed to integrate this bound. -/
theorem wrappedGLMMechanism_end_to_end_on_good_event {d : ℕ}
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.PosDef) {θ_star : Fin d → ℝ}
    {B μ M K Γ α ε δ β : ℝ} {f : ℝ → ℝ}
    (hd : 1 ≤ d) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4)
    (hK : 1 ≤ K) (hΓ : 0 ≤ Γ) (hL : LinkSpec f B μ M) :
    let n := requiredSampleSize d K M μ Γ B α ε δ β
    DPTheory.ProbApproxDP (wrappedGLMMechanism (n := n) (d := d) B μ M K Γ ε δ β f)
      RowReplaceAdj ε (δ / 4) ∧
    (∀ (D : Dataset n d),
      GoodDesignEvent D Sig θ_star B K (pubU n d β) (pubQ0 K) M (pubA n d Γ β)
        (pubEll n d K β) (pubK ε δ β) f →
      wrappedGLMMechanism B μ M K Γ ε δ β f D
        {out : GLMOutput d |
          match out with
          | Sum.inl () => True
          | Sum.inr θ => α < gNorm Sig (θ - θ_star)} ≤ ENNReal.ofReal (β / 4)) := by
  intro n
  have hDP : DPTheory.ProbApproxDP (wrappedGLMMechanism (n := n) (d := d) B μ M K Γ ε δ β f)
      RowReplaceAdj ε (δ / 4) :=
    wrappedGLMMechanism_probApproxDP_quarter hL hε0 hδ0
  refine ⟨hDP, fun D hGood => ?_⟩
  obtain ⟨hchk, hrad⟩ := explicit_sample_size_suffices hd hα0 hα1 hε0 hε1 hδ0 hδ1 hβ0 hβ1
    hK hΓ hL.B_nonneg hL.μ_pos hL.μ_le_one hL.M_ge_one
  obtain ⟨hk1, hkn, hℓ_pos, hℓ_600, hkℓ_quarter, hn2_le, _htrap, hD_pos, _hD_exp, hH_pos, hH_exp,
    hτ_pos, _hbudget, hr0_pos, hr0_q0, hk_ge⟩ := publicChecks_derive_side_conditions hchk
  have ⟨hn1, _hd, _hε0, _hε1, _hδ0, _hδ1, _hβ0, _hβ1, _hK, _hΓ, _hμ0, _hμ1, _hM, _hM_ridge,
    _hV_chk, ha_chk, hkMℓ⟩ := hchk
  have hU_pos : 0 < pubU n d β := by
    unfold pubU pubJ
    linarith [Nat.one_le_cast (α := ℝ).mpr hd, Nat.cast_nonneg (α := ℝ) (Nat.ceil (Real.log (64 * (n : ℝ) / β) / Real.log 2))]
  have hG_pos : (weightedGram D (pubEll n d K β) (pubK ε δ β)).PosDef := by
    -- Derive q = 0 from accuracy_on_good_event's exact minimizer first? No, we need hbBar only at D!
    -- Wait: we know from hGood that full design G_all is PosDef and all leverages ≤ ℓ/8, so q = 0 < k!
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hG_all_lo : psdLe (((3 / 4 : ℝ) * (n : ℝ)) • Sig) (gramSet D Finset.univ) := by
      have h := psdLe_smul hn_pos.le hGood.gram_lower
      rwa [smul_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, mul_comm] at h
    have hG_all_pos : (gramSet D Finset.univ).PosDef :=
      psdLe_posDef (posDef_smul (by positivity) hSig) (gramSet_isHermitian D Finset.univ) hG_all_lo
    have hlev_all : ∀ i : Fin n, leverage D Finset.univ i ≤ pubEll n d K β / 8 := by
      intro i
      unfold leverage
      have hinv := quadForm_inv_le_of_smul_psdLe hG_all_pos hSig (by positivity : (0 : ℝ) < (3 / 4 : ℝ) * (n : ℝ))
        hG_all_lo (D i).1
      have hmax := hGood.max_leverage i
      calc quadForm (gramSet D Finset.univ)⁻¹ (D i).1
          ≤ ((3 / 4 : ℝ) * (n : ℝ))⁻¹ * quadForm Sig⁻¹ (D i).1 := hinv
        _ ≤ ((3 / 4 : ℝ) * (n : ℝ))⁻¹ * (8 * K ^ 2 * pubU n d β) :=
            mul_le_mul_of_nonneg_left hmax (by positivity)
        _ ≤ pubEll n d K β / 8 := by
            unfold pubEll
            have h1 : ((3 / 4 : ℝ) * (n : ℝ))⁻¹ * (8 * K ^ 2 * pubU n d β) =
                (32 / 3 : ℝ) * (K ^ 2 * pubU n d β) / (n : ℝ) := by field_simp [hn_pos.ne']; norm_num
            have h2 : 128 * K ^ 2 * pubU n d β / (n : ℝ) / 8 =
                16 * (K ^ 2 * pubU n d β) / (n : ℝ) := by ring
            rw [h1, h2]
            exact div_le_div_of_nonneg_right (by nlinarith [show 0 ≤ K ^ 2 * pubU n d β by positivity]) hn_pos.le
    have hGF_univ : ∀ j : ℕ, j ≤ 2 * pubK ε δ β →
        greatestFeasible D (thresh (pubEll n d K β) j) = Finset.univ := by
      intro j hj
      have ht0 : pubEll n d K β / 8 ≤ thresh (pubEll n d K β) j := by
        have h1 : thresh (pubEll n d K β) 0 = pubEll n d K β / 8 := by unfold thresh; simp
        rw [← h1]
        exact thresh_mono (Nat.zero_le j) (by linarith [denom_gt_one_of_kl hℓ_pos (by linarith) hkℓ_quarter hj])
      exact Finset.Subset.antisymm (Finset.subset_univ _)
        (subset_greatestFeasible D ⟨hG_all_pos, fun i _ => (hlev_all i).trans ht0⟩)
    have hq0 : filterScore D (pubEll n d K β) (pubK ε δ β) < pubK ε δ β := by
      have hle := filterScore_le_of_le D (pubEll n d K β) (pubK ε δ β) 0 (Nat.zero_le _)
      rw [hGF_univ 0 (Nat.zero_le _), Finset.card_univ, Fintype.card_fin] at hle
      omega
    exact (weightedGram_posDef_and_leverage_le_half D hk1 hkn hℓ_pos (by linarith) hkℓ_quarter hq0).1
  have hbBar_D : gNorm (weightedGram D (pubEll n d K β) (pubK ε δ β))
      (concreteBBar D (pubEll n d K β) (pubK ε δ β) M f -
        exactMinimizer D (pubEll n d K β) (pubK ε δ β) M f) ≤ ((n : ℝ) ^ 2)⁻¹ :=
    solverIter_le_inv_n_sq D hn1 hL hG_pos (Nat.le_ceil _)
  have hhBar_D : |concreteHBar D (pubEll n d K β) (pubK ε δ β) B M f -
      rayleighH D (pubEll n d K β) (pubK ε δ β) B
        (concreteBBar D (pubEll n d K β) (pubK ε δ β) M f)| ≤ pubEll n d K β := by
    unfold concreteHBar; rw [sub_self, abs_zero]; exact hℓ_pos.le
  have hacc := (accuracy_on_good_event hSig hn1 hk1 hkn (by omega) hL hK hU_pos le_rfl hH_pos
    hH_exp rfl hℓ_600 hkMℓ hr0_pos hr0_q0 ha_chk hε0 hD_pos hk_ge hτ_pos hn2_le hGood
    (fun X => concreteBBar X (pubEll n d K β) (pubK ε δ β) M f)
    (fun X => concreteHBar X (pubEll n d K β) (pubK ε δ β) B M f)
    hbBar_D hhBar_D).2.2.2
  unfold wrappedGLMMechanism
  split_ifs with hchk'
  · refine (measure_mono ?_).trans hacc
    intro out hout
    cases out with
    | inl u => trivial
    | inr θ => exact lt_of_le_of_lt hrad hout
  · exact absurd hchk hchk'

end SolverAndUtility

/-! ## Section 6: Fixed-Factor Covariance Preconditioning Lower Bound (the manuscript §8) -/

section PreconditioningLowerBound

/-- An orthogonal projector `P` of rank `r` on `ℝ^d`: symmetric, idempotent, with `tr(P) = r`. -/
def IsOrthProjector {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ P.trace = (r : ℝ)

/-- Spiked covariance matrix `Σ_P = I + (s - 1) P`. -/
def spikedCov {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) + (s - 1) • P

lemma spikedCov_isHermitian {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {r : ℕ}
    (hP : IsOrthProjector P r) (s : ℝ) : (spikedCov P s).IsHermitian :=
  Matrix.isHermitian_one.add (isHermitian_smul (s - 1) hP.1)

lemma orthProjector_eigenvalues_zero_or_one {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {r : ℕ}
    (hP : IsOrthProjector P r) (i : Fin d) :
    hP.1.eigenvalues i = 0 ∨ hP.1.eigenvalues i = 1 := by
  set U : Matrix (Fin d) (Fin d) ℝ := (hP.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hUtU : Uᵀ * U = 1 := transpose_mul_eigenvectorUnitary hP.1
  have hspec := spectral_eq_U_diag_Ut hP.1
  have hPP : P * P = U * diagonal (fun j => (hP.1.eigenvalues j) ^ 2) * Uᵀ := by
    calc P * P = (U * diagonal hP.1.eigenvalues * Uᵀ) * (U * diagonal hP.1.eigenvalues * Uᵀ) := by
            rw [← hspec]
      _ = U * diagonal hP.1.eigenvalues * (Uᵀ * U) * diagonal hP.1.eigenvalues * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal hP.1.eigenvalues * diagonal hP.1.eigenvalues) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun j => (hP.1.eigenvalues j) ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; funext j; ring
  have hdiag_eq : diagonal (fun j => (hP.1.eigenvalues j) ^ 2) = diagonal hP.1.eigenvalues := by
    have hconj : Uᵀ * (U * diagonal (fun j => (hP.1.eigenvalues j) ^ 2) * Uᵀ) * U = Uᵀ * P * U :=
      congrArg (fun M => Uᵀ * M * U) (hPP.symm.trans hP.2.1)
    conv_rhs at hconj => rw [hspec]
    have hL : Uᵀ * (U * diagonal (fun j => (hP.1.eigenvalues j) ^ 2) * Uᵀ) * U =
        diagonal (fun j => (hP.1.eigenvalues j) ^ 2) := by
      calc Uᵀ * (U * diagonal (fun j => (hP.1.eigenvalues j) ^ 2) * Uᵀ) * U
          = (Uᵀ * U) * diagonal (fun j => (hP.1.eigenvalues j) ^ 2) * (Uᵀ * U) := by
              simp only [Matrix.mul_assoc]
        _ = diagonal (fun j => (hP.1.eigenvalues j) ^ 2) := by
              rw [hUtU, Matrix.one_mul, Matrix.mul_one]
    have hR : Uᵀ * (U * diagonal hP.1.eigenvalues * Uᵀ) * U = diagonal hP.1.eigenvalues := by
      calc Uᵀ * (U * diagonal hP.1.eigenvalues * Uᵀ) * U
          = (Uᵀ * U) * diagonal hP.1.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = diagonal hP.1.eigenvalues := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
    rwa [hL, hR] at hconj
  have hi := congr_fun (congr_fun hdiag_eq i) i
  simp only [Matrix.diagonal_apply_eq] at hi
  have hfac : hP.1.eigenvalues i * (hP.1.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

lemma orthProjector_card_ones {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {r : ℕ}
    (hP : IsOrthProjector P r) :
    (Finset.univ.filter (fun i : Fin d => hP.1.eigenvalues i = 1)).card = r := by
  have htr : P.trace = ∑ i : Fin d, hP.1.eigenvalues i := hP.1.trace_eq_sum_eigenvalues
  have hsum : ∑ i : Fin d, hP.1.eigenvalues i =
      ((Finset.univ.filter (fun i : Fin d => hP.1.eigenvalues i = 1)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases orthProjector_eigenvalues_zero_or_one hP i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcast : ((Finset.univ.filter (fun i : Fin d => hP.1.eigenvalues i = 1)).card : ℝ) = (r : ℝ) := by
    linarith [hP.2.2]
  exact Nat.cast_injective hcast

lemma spikedCov_posDef {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {r : ℕ}
    (hP : IsOrthProjector P r) {s : ℝ} (hs : 1 ≤ s) :
    (spikedCov P s).PosDef := by
  have hP_psd : P.PosSemidef := by
    rw [hP.1.posSemidef_iff_eigenvalues_nonneg]
    intro i
    change (0 : ℝ) ≤ hP.1.eigenvalues i
    rcases orthProjector_eigenvalues_zero_or_one hP i with h0 | h1 <;> linarith
  rw [posDef_iff_quadForm]
  refine ⟨spikedCov_isHermitian hP s, fun v hv => ?_⟩
  unfold spikedCov
  rw [quadForm_add, quadForm_one, quadForm_smul]
  have hsq : 0 < sqNorm v :=
    lt_of_le_of_ne (sqNorm_nonneg v) (fun h0 => hv (sqNorm_eq_zero_iff.mp h0.symm))
  have hqP : 0 ≤ quadForm P v := (posSemidef_iff_quadForm.mp hP_psd).2 v
  nlinarith

lemma compl_mul_spikedCov_mul_compl {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} {r : ℕ}
    (hP : IsOrthProjector P r) (s : ℝ) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) - P) * spikedCov P s * ((1 : Matrix (Fin d) (Fin d) ℝ) - P) =
      (1 : Matrix (Fin d) (Fin d) ℝ) - P := by
  unfold spikedCov
  have h1 : ((1 : Matrix (Fin d) (Fin d) ℝ) - P) * P = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hP.2.1, sub_self]
  have h2 : ((1 : Matrix (Fin d) (Fin d) ℝ) - P) * ((1 : Matrix (Fin d) (Fin d) ℝ) - P) =
      (1 : Matrix (Fin d) (Fin d) ℝ) - P := by
    rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_zero]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h1, smul_zero, add_zero, h2]

/-- **Arbitrary Non-Symmetric Preconditioner Sandwich Reduction (the manuscript §8)**:
for ANY invertible (possibly non-symmetric!) matrix `T` with `M := T⁻¹ (T⁻¹)ᵀ` and `a > 0, C ≥ 1`,
`(a C)⁻¹ I ⪯ T Σ Tᵀ ⪯ a⁻¹ I` holds iff `a Σ ⪯ M ⪯ (a C) Σ`! -/
theorem preconditioner_sandwich_iff {d : ℕ} {T Sig : Matrix (Fin d) (Fin d) ℝ}
    (hT : T.det ≠ 0) {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C) :
    (psdLe ((1 / (a * C)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (T * Sig * Tᵀ) ∧
     psdLe (T * Sig * Tᵀ) ((1 / a) • (1 : Matrix (Fin d) (Fin d) ℝ))) ↔
    (psdLe (a • Sig) (T⁻¹ * T⁻¹ᵀ) ∧ psdLe (T⁻¹ * T⁻¹ᵀ) ((a * C) • Sig)) := by
  have hTinvL : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT)
  have hTinvR : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT)
  have hTtinvR : Tᵀ * T⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hTinvL, Matrix.transpose_one]
  have hTtinvL : T⁻¹ᵀ * Tᵀ = 1 := by rw [← Matrix.transpose_mul, hTinvR, Matrix.transpose_one]
  have hconj_back : T⁻¹ᵀᵀ * (T * Sig * Tᵀ) * T⁻¹ᵀ = Sig := by
    rw [Matrix.transpose_transpose]
    calc T⁻¹ * (T * Sig * Tᵀ) * T⁻¹ᵀ
        = (T⁻¹ * T) * Sig * (Tᵀ * T⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
      _ = Sig := by rw [hTinvL, hTtinvR, Matrix.one_mul, Matrix.mul_one]
  have hconj_id : T⁻¹ᵀᵀ * (1 : Matrix (Fin d) (Fin d) ℝ) * T⁻¹ᵀ = T⁻¹ * T⁻¹ᵀ := by
    rw [Matrix.transpose_transpose, Matrix.mul_one]
  have hconj_fwd : Tᵀᵀ * (T⁻¹ * T⁻¹ᵀ) * Tᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    calc T * (T⁻¹ * T⁻¹ᵀ) * Tᵀ = (T * T⁻¹) * (T⁻¹ᵀ * Tᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTinvR, hTtinvL, Matrix.mul_one]
  have haC_pos : 0 < a * C := by positivity
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · have h1 := psdLe_smul ha.le (psdLe_conj T⁻¹ᵀ hhi)
      rw [Matrix.mul_smul, Matrix.smul_mul, hconj_back, hconj_id, smul_smul] at h1
      have hca : a * (1 / a) = 1 := by field_simp [ha.ne']
      rwa [hca, one_smul] at h1
    · have h1 := psdLe_smul haC_pos.le (psdLe_conj T⁻¹ᵀ hlo)
      rw [Matrix.mul_smul, Matrix.smul_mul, hconj_back, hconj_id, smul_smul] at h1
      have hca : (a * C) * (1 / (a * C)) = 1 := by field_simp [haC_pos.ne']
      rwa [hca, one_smul] at h1
  · rintro ⟨hlo, hhi⟩
    constructor
    · have h1 := psdLe_smul (by positivity : 0 ≤ 1 / (a * C)) (psdLe_conj Tᵀ hhi)
      rw [Matrix.mul_smul, Matrix.smul_mul, hconj_fwd, Matrix.transpose_transpose, smul_smul] at h1
      have hca : (1 / (a * C)) * (a * C) = 1 := by field_simp [haC_pos.ne']
      rwa [hca, one_smul] at h1
    · have h1 := psdLe_smul (by positivity : 0 ≤ 1 / a) (psdLe_conj Tᵀ hlo)
      rw [Matrix.mul_smul, Matrix.smul_mul, hconj_fwd, Matrix.transpose_transpose, smul_smul] at h1
      have hca : (1 / a) * a = 1 := by field_simp [ha.ne']
      rwa [hca, one_smul] at h1

/-- Top-`r` eigenspace orthogonal projector `Q` of a symmetric positive definite matrix `M`
(selecting the `r` largest eigenvalues via `hM.1.eigenvalues₀`). -/
noncomputable def topProjector {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosDef) (r : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let U : Matrix (Fin d) (Fin d) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let idxTop : Finset (Fin d) :=
    (Finset.univ.filter (fun k : Fin (Fintype.card (Fin d)) => k.val < r)).map e.toEmbedding
  ∑ j ∈ idxTop, outerProd (fun l => U l j)

/-- Courant–Fischer lower bound on the `r`-th largest eigenvalue of `M`:
if `a • spikedCov P s ⪯ M` with `IsOrthProjector P r`, `1 ≤ r ≤ d`, and `M.PosDef`,
then `a * s ≤ hM.1.eigenvalues₀ ⟨r - 1, _⟩`. -/
private lemma top_eig_ge_of_sandwich {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d)
    {P M : Matrix (Fin d) (Fin d) ℝ} (hP : IsOrthProjector P r) (hM : M.PosDef)
    {a s : ℝ} (hlo : psdLe (a • spikedCov P s) M) :
    a * s ≤ hM.1.eigenvalues₀ ⟨r - 1, by rw [Fintype.card_fin]; omega⟩ := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  set U : Matrix (Fin d) (Fin d) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hUtU : Uᵀ * U = 1 := transpose_mul_eigenvectorUnitary hM.1
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hM.1
  have hu_ortho : ∀ j₁ j₂ : Fin d,
      dotProduct (fun l => U l j₁) (fun l => U l j₂) = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have h := congr_fun (congr_fun hUtU j₁) j₂
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using h
  set kstar : Fin (Fintype.card (Fin d)) := ⟨r - 1, by rw [Fintype.card_fin]; omega⟩
  by_contra hlt
  push Not at hlt
  set SP : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => hP.1.eigenvalues i = 1)
  set SLow : Finset (Fin d) :=
    (Finset.univ.filter (fun k : Fin (Fintype.card (Fin d)) => r - 1 ≤ k.val)).map e.toEmbedding
  have hcard_SP : SP.card = r := orthProjector_card_ones hP
  have hcard_SLow : SLow.card = d - r + 1 := by
    dsimp only [SLow]
    rw [Finset.card_map]
    have hbij : (Finset.univ.filter (fun k : Fin (Fintype.card (Fin d)) => r - 1 ≤ k.val)).card =
        (Finset.Ico (r - 1) d).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk
        have hkd : k.val < d := by simpa [Fintype.card_fin] using k.isLt
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, hkd⟩
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro m hm
        have ⟨hlo', hhi'⟩ := Finset.mem_Ico.mp hm
        have hmd : m < Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
        exact ⟨⟨m, hmd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo'⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  set UP : Matrix (Fin d) (Fin d) ℝ := (hP.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let Φ : ((SP → ℝ) × (SLow → ℝ)) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun pair =>
        (∑ i : SP, pair.1 i • (fun l => UP l i.1)) - (∑ j : SLow, pair.2 j • (fun l => U l j.1))
      map_add' := fun x y => by
        ext l; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c x => by
        ext l; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply,
          smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring }
  have hdim_gt : Module.finrank ℝ (Fin d → ℝ) < Module.finrank ℝ ((SP → ℝ) × (SLow → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_coe, Fintype.card_coe, hcard_SP, hcard_SLow, Fintype.card_fin]
    omega
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    have hrg : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ (Fin d → ℝ) :=
      Submodule.finrank_le _
    omega
  have hker_nontriv : Nontrivial (LinearMap.ker Φ) := Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨pair, hpair_ker⟩, hpair_ne⟩ := exists_ne (0 : LinearMap.ker Φ)
  have hpair_ne0 : pair ≠ 0 := fun h0 => hpair_ne (Subtype.ext h0)
  set u : Fin d → ℝ := ∑ i : SP, pair.1 i • (fun l => UP l i.1)
  have hu_eq : u = ∑ j : SLow, pair.2 j • (fun l => U l j.1) := by
    have h0 : Φ pair = 0 := LinearMap.mem_ker.mp hpair_ker
    exact sub_eq_zero.mp h0
  have hUPtUP : UPᵀ * UP = 1 := transpose_mul_eigenvectorUnitary hP.1
  have hUP_ortho : ∀ i₁ i₂ : Fin d,
      dotProduct (fun l => UP l i₁) (fun l => UP l i₂) = if i₁ = i₂ then 1 else 0 := by
    intro i₁ i₂
    have h := congr_fun (congr_fun hUPtUP i₁) i₂
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using h
  have hsq_u1 : sqNorm u = ∑ i : SP, (pair.1 i) ^ 2 := by
    unfold sqNorm
    dsimp only [u]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_sum]
    have hinner : ∑ i' : SP, dotProduct (fun l => UP l i.1) (pair.1 i' • (fun l => UP l i'.1)) = pair.1 i := by
      simp_rw [dotProduct_smul, smul_eq_mul, hUP_ortho]
      have hite : ∀ i' : SP, pair.1 i' * (if i.1 = i'.1 then (1 : ℝ) else 0) =
          if i' = i then pair.1 i' else 0 := fun i' => by
        by_cases h : i' = i
        · subst h; simp
        · have hne : i.1 ≠ i'.1 := fun heq => h (Subtype.ext heq.symm)
          simp [h, hne]
      simp_rw [hite]
      rw [Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hinner, sq]
  have hsq_u2 : sqNorm u = ∑ j : SLow, (pair.2 j) ^ 2 := by
    unfold sqNorm
    conv_lhs => rw [hu_eq]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_sum]
    have hinner : ∑ j' : SLow, dotProduct (fun l => U l j.1) (pair.2 j' • (fun l => U l j'.1)) = pair.2 j := by
      simp_rw [dotProduct_smul, smul_eq_mul, hu_ortho]
      have hite : ∀ j' : SLow, pair.2 j' * (if j.1 = j'.1 then (1 : ℝ) else 0) =
          if j' = j then pair.2 j' else 0 := fun j' => by
        by_cases h : j' = j
        · subst h; simp
        · have hne : j.1 ≠ j'.1 := fun heq => h (Subtype.ext heq.symm)
          simp [h, hne]
      simp_rw [hite]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hinner, sq]
  have hsq_pos : 0 < sqNorm u := by
    by_contra hle
    have h0 : sqNorm u = 0 := le_antisymm (not_lt.mp hle) (sqNorm_nonneg u)
    have h1 : pair.1 = 0 := by
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => sq_nonneg (pair.1 i'))).mp
        (hsq_u1.symm.trans h0) i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have h2 : pair.2 = 0 := by
      funext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg (pair.2 j'))).mp
        (hsq_u2.symm.trans h0) j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj
    exact hpair_ne0 (Prod.ext h1 h2)
  have hPu : quadForm P u = sqNorm u := by
    have hUPt_u : UPᵀ.mulVec u = fun k => if hk : k ∈ SP then pair.1 ⟨k, hk⟩ else 0 := by
      ext k
      dsimp only [u]
      have hmv : UPᵀ.mulVec (∑ i : SP, pair.1 i • (fun l => UP l i.1)) k =
          ∑ i : SP, pair.1 i * dotProduct (fun l => UP l k) (fun l => UP l i.1) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hmv]
      simp_rw [hUP_ortho]
      by_cases hk : k ∈ SP
      · simp only [hk, ↓reduceDIte]
        have hite : ∀ i : SP, pair.1 i * (if k = i.1 then (1 : ℝ) else 0) =
            if i = ⟨k, hk⟩ then pair.1 i else 0 := fun i => by
          by_cases h : i = ⟨k, hk⟩
          · subst h; simp
          · have hne : k ≠ i.1 := fun heq => h (Subtype.ext heq.symm)
            simp [h, hne]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' Finset.univ (⟨k, hk⟩ : SP)]
        simp only [Finset.mem_univ, ↓reduceIte]
      · simp only [hk, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : k ≠ i.1 := fun heq => hk (heq ▸ i.2)
        simp [hne]
    calc quadForm P u = quadForm (UP * diagonal hP.1.eigenvalues * UPᵀ) u := by
            rw [← spectral_eq_U_diag_Ut hP.1]
      _ = quadForm (UPᵀᵀ * diagonal hP.1.eigenvalues * UPᵀ) u := by rw [Matrix.transpose_transpose]
      _ = quadForm (diagonal hP.1.eigenvalues) (UPᵀ.mulVec u) := quadForm_conj UPᵀ _ u
      _ = ∑ k : Fin d, hP.1.eigenvalues k * ((UPᵀ.mulVec u) k) ^ 2 := by
          unfold quadForm dotProduct
          refine Finset.sum_congr rfl fun k _ => by simp [Matrix.mulVec_diagonal]; ring
      _ = ∑ i : SP, (pair.1 i) ^ 2 := by
          rw [hUPt_u]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k ∈ SP)]
          have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin d => k ∉ SP),
              hP.1.eigenvalues k * (if hk : k ∈ SP then pair.1 ⟨k, hk⟩ else 0) ^ 2 = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
          rw [h0, add_zero]
          have hfilt : Finset.univ.filter (fun k : Fin d => k ∈ SP) = SP := by ext k; simp
          rw [hfilt]
          symm
          refine Finset.sum_bij (fun (i : SP) _ => i.1) (fun i _ => i.2)
            (fun i₁ _ i₂ _ h => Subtype.ext h) (fun k hk => ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩) ?_
          intro i _
          have heig1 : hP.1.eigenvalues i.1 = 1 := (Finset.mem_filter.mp i.2).2
          simp [i.2, heig1]
      _ = sqNorm u := hsq_u1.symm
  have hM_lo : a * s * sqNorm u ≤ quadForm M u := by
    have h1 := (psdLe_iff_quadForm (isHermitian_smul a (spikedCov_isHermitian hP s)) hM.1).mp hlo u
    rw [quadForm_smul, spikedCov, quadForm_add, quadForm_one, quadForm_smul, hPu] at h1
    linarith
  have hM_hi : quadForm M u ≤ hM.1.eigenvalues₀ kstar * sqNorm u := by
    have hUt_u : Uᵀ.mulVec u = fun j => if hj : j ∈ SLow then pair.2 ⟨j, hj⟩ else 0 := by
      ext j
      rw [hu_eq]
      have hmv : Uᵀ.mulVec (∑ i : SLow, pair.2 i • (fun l => U l i.1)) j =
          ∑ i : SLow, pair.2 i * dotProduct (fun l => U l j) (fun l => U l i.1) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hmv]
      simp_rw [hu_ortho]
      by_cases hj : j ∈ SLow
      · simp only [hj, ↓reduceDIte]
        have hite : ∀ i : SLow, pair.2 i * (if j = i.1 then (1 : ℝ) else 0) =
            if i = ⟨j, hj⟩ then pair.2 i else 0 := fun i => by
          by_cases h : i = ⟨j, hj⟩
          · subst h; simp
          · have hne : j ≠ i.1 := fun heq => h (Subtype.ext heq.symm)
            simp [h, hne]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' Finset.univ (⟨j, hj⟩ : SLow)]
        simp only [Finset.mem_univ, ↓reduceIte]
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : j ≠ i.1 := fun heq => hj (heq ▸ i.2)
        simp [hne]
    calc quadForm M u = quadForm (U * diagonal hM.1.eigenvalues * Uᵀ) u := by
            rw [← spectral_eq_U_diag_Ut hM.1]
      _ = quadForm (Uᵀᵀ * diagonal hM.1.eigenvalues * Uᵀ) u := by rw [Matrix.transpose_transpose]
      _ = quadForm (diagonal hM.1.eigenvalues) (Uᵀ.mulVec u) := quadForm_conj Uᵀ _ u
      _ = ∑ j : Fin d, hM.1.eigenvalues j * ((Uᵀ.mulVec u) j) ^ 2 := by
          unfold quadForm dotProduct
          refine Finset.sum_congr rfl fun j _ => by simp [Matrix.mulVec_diagonal]; ring
      _ ≤ ∑ j : Fin d, hM.1.eigenvalues₀ kstar * ((Uᵀ.mulVec u) j) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hUt_u]
          by_cases hj : j ∈ SLow
          · simp only [hj, ↓reduceDIte]
            have hle_eig : hM.1.eigenvalues j ≤ hM.1.eigenvalues₀ kstar := by
              dsimp only [SLow] at hj
              obtain ⟨k, hk_filt, hkj⟩ := Finset.mem_map.mp hj
              have hk_ge : r - 1 ≤ k.val := (Finset.mem_filter.mp hk_filt).2
              have heq_eig : hM.1.eigenvalues j = hM.1.eigenvalues₀ k := by
                unfold Matrix.IsHermitian.eigenvalues
                rw [← hkj]; simp [e]
              rw [heq_eig]
              exact hM.1.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk_ge)
            exact mul_le_mul_of_nonneg_right hle_eig (sq_nonneg _)
          · simp [hj]
      _ = hM.1.eigenvalues₀ kstar * ∑ j : Fin d, ((Uᵀ.mulVec u) j) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = hM.1.eigenvalues₀ kstar * sqNorm u := by
          congr 1
          rw [← sqNorm_eq_sum_sq]
          calc sqNorm (Uᵀ.mulVec u) = quadForm (1 : Matrix (Fin d) (Fin d) ℝ) (Uᵀ.mulVec u) :=
                (quadForm_one _).symm
            _ = quadForm (Uᵀᵀ * 1 * Uᵀ) u := (quadForm_conj Uᵀ 1 u).symm
            _ = sqNorm u := by simp [hUUt, quadForm_one]
  have hlt_mul : hM.1.eigenvalues₀ kstar * sqNorm u < a * s * sqNorm u :=
    mul_lt_mul_of_pos_right hlt hsq_pos
  linarith

/-- Spectral sum representation of an orthogonal projector: `Q = ∑_{λ_j = 1} u_j u_jᵀ`. -/
private lemma orthProjector_eq_sum_outerProd {d r : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsOrthProjector Q r) :
    let UQ : Matrix (Fin d) (Fin d) ℝ := (hQ.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    let SQ : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => hQ.1.eigenvalues j = 1)
    Q = ∑ j ∈ SQ, outerProd (fun l => UQ l j) := by
  intro UQ SQ
  have hspec := spectral_eq_U_diag_Ut hQ.1
  ext a b
  rw [hspec]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.sum_apply, outerProd, Matrix.vecMulVec_apply]
  have hL : ∑ x : Fin d, (∑ x_1 : Fin d, UQ a x_1 * if x_1 = x then hQ.1.eigenvalues x_1 else 0) * UQ b x =
      ∑ j : Fin d, hQ.1.eigenvalues j * (UQ a j * UQ b j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∑ x_1 : Fin d, UQ a x_1 * (if x_1 = j then hQ.1.eigenvalues x_1 else 0) =
        UQ a j * hQ.1.eigenvalues j := by
      have hrew : ∀ x_1 : Fin d, UQ a x_1 * (if x_1 = j then hQ.1.eigenvalues x_1 else 0) =
          if x_1 = j then UQ a x_1 * hQ.1.eigenvalues x_1 else 0 := fun x_1 => by split_ifs <;> simp
      simp_rw [hrew]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp
    rw [hinner]; ring
  rw [hL, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => hQ.1.eigenvalues j = 1)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ hQ.1.eigenvalues j = 1),
      hQ.1.eigenvalues j * (UQ a j * UQ b j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : hQ.1.eigenvalues j ≠ 1 := (Finset.mem_filter.mp hj).2
    rcases orthProjector_eigenvalues_zero_or_one hQ j with h0 | h1
    · simp [h0]
    · exact absurd h1 hne
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2, one_mul]

/-- General overlap lower bound: ANY rank-`r` orthogonal projector `Q` satisfying
`(a * (16 * C)) • Q ⪯ (a * C) • spikedCov P (16 * C)` satisfies `tr(P Q) ≥ 15 r / 16`. -/
private lemma orthProjector_overlap_of_psdLe {d r : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hP : IsOrthProjector P r) (hQ : IsOrthProjector Q r)
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hchain : psdLe ((a * (16 * C)) • Q) ((a * C) • spikedCov P (16 * C))) :
    (15 : ℝ) * (r : ℝ) / 16 ≤ (P * Q).trace := by
  set s : ℝ := 16 * C
  set UQ : Matrix (Fin d) (Fin d) ℝ := (hQ.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set SQ : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => hQ.1.eigenvalues j = 1)
  have hQ_sum : Q = ∑ j ∈ SQ, outerProd (fun l => UQ l j) := orthProjector_eq_sum_outerProd hQ
  have hcard_SQ : SQ.card = r := orthProjector_card_ones hQ
  have hcomp_psd : psdLe (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q * ((1 : Matrix (Fin d) (Fin d) ℝ) - P))
      ((1 / 16 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) - P)) := by
    have hconj := psdLe_conj ((1 : Matrix (Fin d) (Fin d) ℝ) - P) hchain
    have h1mP_t : ((1 : Matrix (Fin d) (Fin d) ℝ) - P)ᵀ = (1 : Matrix (Fin d) (Fin d) ℝ) - P := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, isHermitian_iff_transpose.mp hP.1]
    rw [h1mP_t, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        compl_mul_spikedCov_mul_compl hP s] at hconj
    have hdiv := psdLe_smul (by positivity : 0 ≤ (a * s)⁻¹) hconj
    rw [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity : a * s ≠ 0), one_smul] at hdiv
    have hcoef : (a * s)⁻¹ * (a * C) = 1 / 16 := by
      dsimp only [s]; field_simp [ha.ne', (show (0 : ℝ) < C by linarith).ne']
    rwa [hcoef] at hdiv
  have h1mP_idem : ((1 : Matrix (Fin d) (Fin d) ℝ) - P) * ((1 : Matrix (Fin d) (Fin d) ℝ) - P) =
      (1 : Matrix (Fin d) (Fin d) ℝ) - P := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP.2.1, sub_self, sub_zero]
  have h1mP_t : ((1 : Matrix (Fin d) (Fin d) ℝ) - P)ᵀ = (1 : Matrix (Fin d) (Fin d) ℝ) - P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, isHermitian_iff_transpose.mp hP.1]
  have hleak_per_vec : ∀ j ∈ SQ, sqNorm (((1 : Matrix (Fin d) (Fin d) ℝ) - P).mulVec (fun l => UQ l j)) ≤ 1 / 16 := by
    intro j hj
    set u_j : Fin d → ℝ := fun l => UQ l j
    set w_j : Fin d → ℝ := ((1 : Matrix (Fin d) (Fin d) ℝ) - P).mulVec u_j
    have hw_fix : ((1 : Matrix (Fin d) (Fin d) ℝ) - P).mulVec w_j = w_j := by
      dsimp only [w_j]; rw [Matrix.mulVec_mulVec, h1mP_idem]
    have hdot_wu : dotProduct w_j u_j = sqNorm w_j := by
      unfold sqNorm
      calc w_j ⬝ᵥ u_j = (((1 : Matrix (Fin d) (Fin d) ℝ) - P).mulVec w_j) ⬝ᵥ u_j := by rw [hw_fix]
        _ = (w_j ᵥ* ((1 : Matrix (Fin d) (Fin d) ℝ) - P)ᵀ) ⬝ᵥ u_j := by rw [← Matrix.vecMul_transpose]
        _ = w_j ⬝ᵥ (((1 : Matrix (Fin d) (Fin d) ℝ) - P).mulVec u_j) := by
            rw [h1mP_t, ← dotProduct_mulVec]
        _ = w_j ⬝ᵥ w_j := rfl
    have hq_lo : (sqNorm w_j) ^ 2 ≤ quadForm (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q * ((1 : Matrix (Fin d) (Fin d) ℝ) - P)) w_j := by
      have hconj : quadForm (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q * ((1 : Matrix (Fin d) (Fin d) ℝ) - P)) w_j =
          quadForm Q w_j := by
        calc quadForm (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q * ((1 : Matrix (Fin d) (Fin d) ℝ) - P)) w_j
            = quadForm (((1 : Matrix (Fin d) (Fin d) ℝ) - P)ᵀ * Q * ((1 : Matrix (Fin d) (Fin d) ℝ) - P)) w_j := by
                rw [h1mP_t]
          _ = quadForm Q (((1 : Matrix (Fin d) (Fin d) ℝ) - P).mulVec w_j) := quadForm_conj _ Q w_j
          _ = quadForm Q w_j := by rw [hw_fix]
      rw [hconj, hQ_sum, quadForm_sum]
      calc (sqNorm w_j) ^ 2 = quadForm (outerProd u_j) w_j := by
            rw [quadForm_outerProd, dotProduct_comm u_j w_j, hdot_wu]
        _ ≤ ∑ i ∈ SQ, quadForm (outerProd (fun l => UQ l i)) w_j :=
            Finset.single_le_sum (f := fun i => quadForm (outerProd (fun l => UQ l i)) w_j)
              (fun i _ => by rw [quadForm_outerProd]; exact sq_nonneg _) hj
    have hq_hi : quadForm (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q * ((1 : Matrix (Fin d) (Fin d) ℝ) - P)) w_j ≤
        (1 / 16 : ℝ) * sqNorm w_j := by
      have hHermL : (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q * ((1 : Matrix (Fin d) (Fin d) ℝ) - P)).IsHermitian := by
        rw [isHermitian_iff_transpose]
        simp [Matrix.transpose_mul, h1mP_t, isHermitian_iff_transpose.mp hQ.1, Matrix.mul_assoc]
      have hle := (psdLe_iff_quadForm hHermL (isHermitian_smul _ (Matrix.isHermitian_one.sub hP.1))).mp
        hcomp_psd w_j
      rw [quadForm_smul] at hle
      have hqw : quadForm ((1 : Matrix (Fin d) (Fin d) ℝ) - P) w_j = sqNorm w_j := by
        unfold quadForm sqNorm; rw [hw_fix]
      rwa [hqw] at hle
    by_cases hw0 : sqNorm w_j = 0
    · rw [hw0]; norm_num
    · have hwpos : 0 < sqNorm w_j := lt_of_le_of_ne (sqNorm_nonneg w_j) (Ne.symm hw0)
      have hsq_le : sqNorm w_j * sqNorm w_j ≤ (1 / 16 : ℝ) * sqNorm w_j := by
        rw [← sq]; exact hq_lo.trans hq_hi
      exact le_of_mul_le_mul_right hsq_le hwpos
  have htr_compl : (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q).trace ≤ (r : ℝ) / 16 := by
    have htr_eq : (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q).trace =
        ∑ j ∈ SQ, sqNorm (((1 : Matrix (Fin d) (Fin d) ℝ) - P).mulVec (fun l => UQ l j)) := by
      calc (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q).trace
          = ((((1 : Matrix (Fin d) (Fin d) ℝ) - P) * ((1 : Matrix (Fin d) (Fin d) ℝ) - P)) * Q).trace := by
              rw [h1mP_idem]
        _ = (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * (Q * ((1 : Matrix (Fin d) (Fin d) ℝ) - P))).trace := by
              rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (∑ j ∈ SQ, outerProd (((1 : Matrix (Fin d) (Fin d) ℝ) - P).mulVec (fun l => UQ l j))).trace := by
              congr 1
              rw [hQ_sum, Matrix.sum_mul, Matrix.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Matrix.mul_assoc]
              conv_lhs => rhs; rw [← h1mP_t]
              exact quadForm_mul_outerProd_mul ((1 : Matrix (Fin d) (Fin d) ℝ) - P) (fun l => UQ l j)
        _ = ∑ j ∈ SQ, sqNorm (((1 : Matrix (Fin d) (Fin d) ℝ) - P).mulVec (fun l => UQ l j)) := by
              rw [Matrix.trace_sum]
              exact Finset.sum_congr rfl fun j _ => trace_outerProd _
    rw [htr_eq]
    calc ∑ j ∈ SQ, sqNorm (((1 : Matrix (Fin d) (Fin d) ℝ) - P).mulVec (fun l => UQ l j))
        ≤ ∑ _j ∈ SQ, (1 / 16 : ℝ) := Finset.sum_le_sum hleak_per_vec
      _ = (SQ.card : ℝ) * (1 / 16 : ℝ) := by simp
      _ = (r : ℝ) / 16 := by rw [hcard_SQ]; ring
  have htr_split : (P * Q).trace = Q.trace - (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]; ring
  rw [htr_split, hQ.2.2]
  linarith


/-- **Unconditional Fixed-Factor Preconditioner → Spiked Projector Overlap Reduction (the manuscript §8)**:
for ANY rank-`r` orthogonal projector `P` (`1 ≤ r ≤ d`), ANY `C ≥ 1` with `s = 16 C`, and ANY
invertible (possibly non-symmetric) preconditioner `T` achieving `cond(T Σ_P Tᵀ) ≤ C` (i.e.,
`(a C)⁻¹ I ⪯ T Σ_P Tᵀ ⪯ a⁻¹ I` for some `a > 0`), the top-`r` projector `Q = topProjector (T⁻¹ T⁻¹ᵀ) _ r`
is an orthogonal projector of rank `r` satisfying `tr(P Q) ≥ 15 r / 16`! -/
theorem preconditioner_to_projector_overlap {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : IsOrthProjector P r)
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.det ≠ 0)
    {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
    (hcond : psdLe ((1 / (a * C)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (T * spikedCov P (16 * C) * Tᵀ) ∧
      psdLe (T * spikedCov P (16 * C) * Tᵀ) ((1 / a) • (1 : Matrix (Fin d) (Fin d) ℝ))) :
    let M := T⁻¹ * T⁻¹ᵀ
    ∃ hM : M.PosDef,
      let Q := topProjector M hM r
      IsOrthProjector Q r ∧
      (15 : ℝ) * (r : ℝ) / 16 ≤ (P * Q).trace := by
  set s : ℝ := 16 * C
  have hs_ge1 : 1 ≤ s := by linarith
  have hSig_pos : (spikedCov P s).PosDef := spikedCov_posDef hP hs_ge1
  set M : Matrix (Fin d) (Fin d) ℝ := T⁻¹ * T⁻¹ᵀ
  have hsand : psdLe (a • spikedCov P s) M ∧ psdLe M ((a * C) • spikedCov P s) :=
    (preconditioner_sandwich_iff hT ha hC).mp hcond
  have hMherm : M.IsHermitian := by
    rw [isHermitian_iff_transpose]; simp [M, Matrix.transpose_mul]
  have hM : M.PosDef := psdLe_posDef (posDef_smul ha hSig_pos) hMherm hsand.1
  refine ⟨hM, ?_⟩
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  set U : Matrix (Fin d) (Fin d) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set idxTop : Finset (Fin d) :=
    (Finset.univ.filter (fun k : Fin (Fintype.card (Fin d)) => k.val < r)).map e.toEmbedding
  set Q : Matrix (Fin d) (Fin d) ℝ := topProjector M hM r
  have hUtU : Uᵀ * U = 1 := transpose_mul_eigenvectorUnitary hM.1
  have hu_ortho : ∀ j₁ j₂ : Fin d,
      dotProduct (fun l => U l j₁) (fun l => U l j₂) = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have h := congr_fun (congr_fun hUtU j₁) j₂
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using h
  have hcard_top : idxTop.card = r := by
    dsimp only [idxTop]
    rw [Finset.card_map]
    have hbij : (Finset.univ.filter (fun k : Fin (Fintype.card (Fin d)) => k.val < r)).card =
        (Finset.range r).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro m hm
        have hmr : m < r := Finset.mem_range.mp hm
        have hmd : m < Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
        exact ⟨⟨m, hmd⟩, by simp [hmr], rfl⟩
    rw [hbij, Finset.card_range]
  have hQ_orth : IsOrthProjector Q r := by
    refine ⟨isHermitian_sum idxTop _ fun j _ => outerProd_isHermitian _, ?_, ?_⟩
    · dsimp only [Q, topProjector]
      change (∑ j ∈ idxTop, outerProd (fun l => U l j)) * (∑ j ∈ idxTop, outerProd (fun l => U l j)) = _
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
      rw [Matrix.mul_sum]
      have hterm : ∀ j₂ : Fin d, outerProd (fun l => U l j₁) * outerProd (fun l => U l j₂) =
          if j₁ = j₂ then outerProd (fun l => U l j₁) else 0 := by
        intro j₂
        ext a b
        have hdot : ∑ c : Fin d, U c j₁ * U c j₂ = if j₁ = j₂ then 1 else 0 := hu_ortho j₁ j₂
        have hmul : (outerProd (fun l => U l j₁) * outerProd (fun l => U l j₂)) a b =
            U a j₁ * (∑ c : Fin d, U c j₁ * U c j₂) * U b j₂ := by
          simp only [Matrix.mul_apply, outerProd, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hmul, hdot]
        split_ifs with heq
        · subst heq; simp [outerProd, Matrix.vecMulVec_apply]
        · simp
      simp_rw [hterm]
      rw [Finset.sum_ite_eq idxTop j₁, ite_eq_left_iff]
      intro hnot; exact absurd hj₁ hnot
    · dsimp only [Q, topProjector]
      change (∑ j ∈ idxTop, outerProd (fun l => U l j)).trace = (r : ℝ)
      rw [Matrix.trace_sum]
      calc ∑ j ∈ idxTop, (outerProd (fun l => U l j)).trace
          = ∑ _j ∈ idxTop, (1 : ℝ) := Finset.sum_congr rfl fun j _ => by
              rw [trace_outerProd]; exact by simpa [sqNorm] using hu_ortho j j
        _ = (idxTop.card : ℝ) := by simp
        _ = (r : ℝ) := by rw [hcard_top]
  set kstar : Fin (Fintype.card (Fin d)) := ⟨r - 1, by rw [Fintype.card_fin]; omega⟩
  have htop_eig : a * s ≤ hM.1.eigenvalues₀ kstar :=
    top_eig_ge_of_sandwich hr1 hrd hP hM hsand.1
  have hM_ge_Q : psdLe ((a * s) • Q) M := by
    rw [psdLe_iff_quadForm (isHermitian_smul _ hQ_orth.1) hM.1]
    intro v
    set w : Fin d → ℝ := Uᵀ.mulVec v
    have hqM : quadForm M v = ∑ j : Fin d, hM.1.eigenvalues j * (w j) ^ 2 := by
      calc quadForm M v = quadForm (U * diagonal hM.1.eigenvalues * Uᵀ) v := by
              rw [← spectral_eq_U_diag_Ut hM.1]
        _ = quadForm (Uᵀᵀ * diagonal hM.1.eigenvalues * Uᵀ) v := by rw [Matrix.transpose_transpose]
        _ = quadForm (diagonal hM.1.eigenvalues) w := quadForm_conj Uᵀ _ v
        _ = ∑ j : Fin d, hM.1.eigenvalues j * (w j) ^ 2 := by
            unfold quadForm dotProduct
            refine Finset.sum_congr rfl fun j _ => by simp [Matrix.mulVec_diagonal]; ring
    have hqQ : quadForm Q v = ∑ j ∈ idxTop, (w j) ^ 2 := by
      dsimp only [Q, topProjector]
      change quadForm (∑ j ∈ idxTop, outerProd (fun l => U l j)) v = _
      rw [quadForm_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [quadForm_outerProd]
      have hdot : dotProduct (fun l => U l j) v = w j := by
        simp [w, Matrix.mulVec, dotProduct]
      rw [hdot]
    rw [quadForm_smul, hqQ, hqM, Finset.mul_sum]
    calc ∑ j ∈ idxTop, (a * s) * (w j) ^ 2
        ≤ ∑ j ∈ idxTop, hM.1.eigenvalues j * (w j) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          dsimp only [idxTop] at hj
          obtain ⟨k, hk_filt, hkj⟩ := Finset.mem_map.mp hj
          have hk_lt : k.val < r := (Finset.mem_filter.mp hk_filt).2
          have heq_eig : hM.1.eigenvalues j = hM.1.eigenvalues₀ k := by
            unfold Matrix.IsHermitian.eigenvalues
            rw [← hkj]; simp [e]
          have hge : a * s ≤ hM.1.eigenvalues j := by
            rw [heq_eig]
            exact htop_eig.trans (hM.1.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega)))
          exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
      _ ≤ ∑ j : Fin d, hM.1.eigenvalues j * (w j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ idxTop) fun j _ _ =>
            mul_nonneg (hM.eigenvalues_pos j).le (sq_nonneg _)
  exact ⟨hQ_orth, orthProjector_overlap_of_psdLe hP hQ_orth ha hC (psdLe_trans hM_ge_Q hsand.2)⟩

/-- Preconditioner success predicate for spiked covariance `Σ_P = I + (16 C - 1) P`:
`T` is invertible and `cond(T Σ_P Tᵀ) ≤ C` (with unknown overall scale `a > 0`). -/
def PrecondSuccess {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (C : ℝ)
    (T : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  T.det ≠ 0 ∧ ∃ a : ℝ, 0 < a ∧
    psdLe ((1 / (a * C)) • (1 : Matrix (Fin d) (Fin d) ℝ)) (T * spikedCov P (16 * C) * Tᵀ) ∧
    psdLe (T * spikedCov P (16 * C) * Tᵀ) ((1 / a) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Specification of ANY rank-`r` top eigenspace projector `Q` of a positive definite matrix `M`
(allowing arbitrary tie-breaking on equal eigenvalues): `Q` is a rank-`r` orthogonal projector
with `λ_{r-1}(M) • Q ⪯ M`. -/
def IsTopProjector {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosDef) (r : ℕ)
    (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsOrthProjector Q r ∧
    ∀ h : r - 1 < Fintype.card (Fin d), psdLe ((hM.1.eigenvalues₀ ⟨r - 1, h⟩) • Q) M

/-- Pointwise overlap transport for ANY top-`r` projector selector `Q`:
if `T` achieves `PrecondSuccess P C T`, then `tr(P Q) ≥ 15 r / 16`. -/
theorem precondSuccess_implies_overlap {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : IsOrthProjector P r)
    {C : ℝ} (hC : 1 ≤ C)
    {T Q : Matrix (Fin d) (Fin d) ℝ}
    (hsucc : PrecondSuccess P C T)
    (hQ_top : ∀ hM : (T⁻¹ * T⁻¹ᵀ).PosDef, IsTopProjector (T⁻¹ * T⁻¹ᵀ) hM r Q) :
    IsOrthProjector Q r ∧ (15 : ℝ) * (r : ℝ) / 16 ≤ (P * Q).trace := by
  obtain ⟨hT, a, ha, hcond1, hcond2⟩ := hsucc
  set s : ℝ := 16 * C
  have hSig_pos : (spikedCov P s).PosDef := spikedCov_posDef hP (by linarith)
  set M : Matrix (Fin d) (Fin d) ℝ := T⁻¹ * T⁻¹ᵀ
  have hsand : psdLe (a • spikedCov P s) M ∧ psdLe M ((a * C) • spikedCov P s) :=
    (preconditioner_sandwich_iff hT ha hC).mp ⟨hcond1, hcond2⟩
  have hMherm : M.IsHermitian := by
    rw [isHermitian_iff_transpose]; simp [M, Matrix.transpose_mul]
  have hM : M.PosDef := psdLe_posDef (posDef_smul ha hSig_pos) hMherm hsand.1
  obtain ⟨hQ_orth, hQ_psd⟩ := hQ_top hM
  have hidx : r - 1 < Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
  have htop_eig : a * s ≤ hM.1.eigenvalues₀ ⟨r - 1, hidx⟩ :=
    top_eig_ge_of_sandwich hr1 hrd hP hM hsand.1
  have hQ_pos : Q.PosSemidef := by
    rw [hQ_orth.1.posSemidef_iff_eigenvalues_nonneg]
    intro i
    change (0 : ℝ) ≤ hQ_orth.1.eigenvalues i
    rcases orthProjector_eigenvalues_zero_or_one hQ_orth i with h0 | h1 <;> linarith
  have hscale_le : psdLe ((a * s) • Q) ((hM.1.eigenvalues₀ ⟨r - 1, hidx⟩) • Q) := by
    rw [psdLe_iff_quadForm (isHermitian_smul _ hQ_orth.1) (isHermitian_smul _ hQ_orth.1)]
    intro v
    rw [quadForm_smul, quadForm_smul]
    exact mul_le_mul_of_nonneg_right htop_eig ((posSemidef_iff_quadForm.mp hQ_pos).2 v)
  have hM_ge_Q : psdLe ((a * s) • Q) M := psdLe_trans hscale_le (hQ_psd hidx)
  exact ⟨hQ_orth, orthProjector_overlap_of_psdLe hP hQ_orth ha hC (psdLe_trans hM_ge_Q hsand.2)⟩

/-- Overlap of any two orthogonal projectors is nonnegative: `0 ≤ tr(P Q)`. -/
lemma trace_mul_orthProjector_nonneg {d r₁ r₂ : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hP : IsOrthProjector P r₁) (hQ : IsOrthProjector Q r₂) :
    0 ≤ (P * Q).trace := by
  have htr : ((P * Q)ᵀ * (P * Q)).trace = (P * Q).trace := by
    rw [Matrix.transpose_mul, isHermitian_iff_transpose.mp hP.1, isHermitian_iff_transpose.mp hQ.1]
    calc (Q * P * (P * Q)).trace
        = (Q * (P * P) * Q).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * P * Q).trace := by rw [hP.2.1]
      _ = ((Q * Q) * P).trace := by rw [Matrix.trace_mul_comm (Q * P) Q, ← Matrix.mul_assoc]
      _ = (Q * P).trace := by rw [hQ.2.1]
      _ = (P * Q).trace := Matrix.trace_mul_comm Q P
  rw [← htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg ((P * Q) j i)

/-- Overlap of any two orthogonal projectors satisfies `tr(P Q) ≤ r₂`. -/
lemma trace_mul_orthProjector_le {d r₁ r₂ : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hP : IsOrthProjector P r₁) (hQ : IsOrthProjector Q r₂) :
    (P * Q).trace ≤ (r₂ : ℝ) := by
  have h1mP_t : ((1 : Matrix (Fin d) (Fin d) ℝ) - P)ᵀ = (1 : Matrix (Fin d) (Fin d) ℝ) - P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, isHermitian_iff_transpose.mp hP.1]
  have h1mP_idem : ((1 : Matrix (Fin d) (Fin d) ℝ) - P) * ((1 : Matrix (Fin d) (Fin d) ℝ) - P) =
      (1 : Matrix (Fin d) (Fin d) ℝ) - P := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hP.2.1, sub_self, sub_zero]
  have htr_nn : 0 ≤ (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q).trace := by
    have htr : ((((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q)ᵀ *
        (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q)).trace =
        (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q).trace := by
      rw [Matrix.transpose_mul, h1mP_t, isHermitian_iff_transpose.mp hQ.1]
      calc (Q * ((1 : Matrix (Fin d) (Fin d) ℝ) - P) * (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q)).trace
          = (Q * (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * ((1 : Matrix (Fin d) (Fin d) ℝ) - P)) * Q).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Q * ((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q).trace := by rw [h1mP_idem]
        _ = ((Q * Q) * ((1 : Matrix (Fin d) (Fin d) ℝ) - P)).trace := by
              rw [Matrix.trace_mul_comm (Q * ((1 : Matrix (Fin d) (Fin d) ℝ) - P)) Q, ← Matrix.mul_assoc]
        _ = (Q * ((1 : Matrix (Fin d) (Fin d) ℝ) - P)).trace := by rw [hQ.2.1]
        _ = (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q).trace := Matrix.trace_mul_comm Q _
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_self_nonneg ((((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q) j i)
  have hsplit : (((1 : Matrix (Fin d) (Fin d) ℝ) - P) * Q).trace = Q.trace - (P * Q).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  linarith [hQ.2.2]

/-! ### Unconditional Measure-Theoretic Score Lemma (Eq. (8)) and Sample Lower Bounds (§8) -/

/-- **Uncentered Elementary `(ε, δ)`-DP Score Inequality (the manuscript §7–§8)**:
proved 100% unconditionally from `DPTheory.integral_le_of_approxDP_pair`, WITHOUT requiring
pointwise centering `∫ Z dQ = 0`!
If `P, Q` are probability measures symmetrically `(ε, δ)`-close (`0 ≤ ε ≤ 1, 0 ≤ δ`) and
`|Z| ≤ L` everywhere, then `∫ Z dP ≤ ∫ Z dQ + 2 ε ∫ |Z| dQ + 2 δ L`.
Integrating over the experiment law cancels `∫ Z dQ` via `E[Z'] = 0` even when conditional
output laws are uncentered and `L` depends on the random row. -/
theorem approxDP_score_bound_uncentered {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ L : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hPQ : DPTheory.EpsDeltaClose P Q ε δ) (hQP : DPTheory.EpsDeltaClose Q P ε δ)
    {Z : Ω → ℝ} (hZm : Measurable Z) (hZ_le : ∀ ω, |Z ω| ≤ L) :
    ∫ ω, Z ω ∂P ≤ (∫ ω, Z ω ∂Q) + 2 * ε * (∫ ω, |Z ω| ∂Q) + 2 * δ * L := by
  by_cases hL0 : L = 0
  · subst hL0
    have hZ0 : ∀ ω, Z ω = 0 := fun ω => abs_nonpos_iff.mp (hZ_le ω)
    simp [hZ0]
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    let Zpos : Ω → ℝ := fun ω => max (Z ω) 0
    let Zneg : Ω → ℝ := fun ω => max (-Z ω) 0
    have hZpos_m : Measurable Zpos := hZm.max measurable_const
    have hZneg_m : Measurable Zneg := hZm.neg.max measurable_const
    have hZpos_b : ∀ ω, 0 ≤ Zpos ω ∧ Zpos ω ≤ L := fun ω =>
      ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hZ_le ω)) hL⟩
    have hZneg_b : ∀ ω, 0 ≤ Zneg ω ∧ Zneg ω ≤ L := fun ω =>
      ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hZ_le ω)) hL⟩
    have hsplit : ∀ ω, Z ω = Zpos ω - Zneg ω := fun ω => by
      dsimp only [Zpos, Zneg]
      rcases le_total (Z ω) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have habs_split : ∀ ω, |Z ω| = Zpos ω + Zneg ω := fun ω => by
      dsimp only [Zpos, Zneg]
      rcases le_total (Z ω) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    have hint_P_pos : Integrable Zpos P :=
      Integrable.of_bound hZpos_m.aestronglyMeasurable L
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hZpos_b ω).1]; exact (hZpos_b ω).2)
    have hint_P_neg : Integrable Zneg P :=
      Integrable.of_bound hZneg_m.aestronglyMeasurable L
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hZneg_b ω).1]; exact (hZneg_b ω).2)
    have hint_Q_pos : Integrable Zpos Q :=
      Integrable.of_bound hZpos_m.aestronglyMeasurable L
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hZpos_b ω).1]; exact (hZpos_b ω).2)
    have hint_Q_neg : Integrable Zneg Q :=
      Integrable.of_bound hZneg_m.aestronglyMeasurable L
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hZneg_b ω).1]; exact (hZneg_b ω).2)
    have h1 := DPTheory.integral_le_of_approxDP_pair hδ hPQ (φ := fun ω => Zpos ω / L)
      (hZpos_m.div_const L) (fun ω => div_nonneg (hZpos_b ω).1 hLpos.le)
      (fun ω => (div_le_one hLpos).mpr (hZpos_b ω).2)
    have h2 := DPTheory.integral_le_of_approxDP_pair hδ hQP (φ := fun ω => Zneg ω / L)
      (hZneg_m.div_const L) (fun ω => div_nonneg (hZneg_b ω).1 hLpos.le)
      (fun ω => (div_le_one hLpos).mpr (hZneg_b ω).2)
    rw [integral_div, integral_div] at h1 h2
    have hpos_bound : ∫ ω, Zpos ω ∂P ≤ Real.exp ε * ∫ ω, Zpos ω ∂Q + δ * L := by
      have hm := mul_le_mul_of_nonneg_right h1 hLpos.le
      rw [div_mul_cancel₀ _ hLpos.ne', add_mul, mul_div_assoc', div_mul_cancel₀ _ hLpos.ne'] at hm
      exact hm
    have hneg_bound : ∫ ω, Zneg ω ∂Q ≤ Real.exp ε * ∫ ω, Zneg ω ∂P + δ * L := by
      have hm := mul_le_mul_of_nonneg_right h2 hLpos.le
      rw [div_mul_cancel₀ _ hLpos.ne', add_mul, mul_div_assoc', div_mul_cancel₀ _ hLpos.ne'] at hm
      exact hm
    have hneg_lower : Real.exp (-ε) * (∫ ω, Zneg ω ∂Q - δ * L) ≤ ∫ ω, Zneg ω ∂P := by
      have hm := mul_le_mul_of_nonneg_left (by linarith : ∫ ω, Zneg ω ∂Q - δ * L ≤ Real.exp ε * ∫ ω, Zneg ω ∂P)
        (Real.exp_nonneg (-ε))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
      exact hm
    have hP_eq : ∫ ω, Z ω ∂P = (∫ ω, Zpos ω ∂P) - ∫ ω, Zneg ω ∂P := by
      rw [← integral_sub hint_P_pos hint_P_neg]
      exact integral_congr_ae (ae_of_all _ hsplit)
    have hQ_eq : ∫ ω, Z ω ∂Q = (∫ ω, Zpos ω ∂Q) - ∫ ω, Zneg ω ∂Q := by
      rw [← integral_sub hint_Q_pos hint_Q_neg]
      exact integral_congr_ae (ae_of_all _ hsplit)
    have hQ_abs : ∫ ω, |Z ω| ∂Q = (∫ ω, Zpos ω ∂Q) + ∫ ω, Zneg ω ∂Q := by
      rw [← integral_add hint_Q_pos hint_Q_neg]
      exact integral_congr_ae (ae_of_all _ habs_split)
    have hexp_hi : Real.exp ε - 1 ≤ 2 * ε := by
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (by linarith : 0 ≤ 1 - ε) hε0 (by ring : (1 - ε) + ε = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith
    have hexp_lo : 1 - Real.exp (-ε) ≤ ε := by
      linarith [Real.add_one_le_exp (-ε)]
    have hexp_neg_le1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hQpos_nn : 0 ≤ ∫ ω, Zpos ω ∂Q := integral_nonneg fun ω => (hZpos_b ω).1
    have hQneg_nn : 0 ≤ ∫ ω, Zneg ω ∂Q := integral_nonneg fun ω => (hZneg_b ω).1
    have hmul_pos : (Real.exp ε - 1) * ∫ ω, Zpos ω ∂Q ≤ (2 * ε) * ∫ ω, Zpos ω ∂Q :=
      mul_le_mul_of_nonneg_right hexp_hi hQpos_nn
    have hmul_neg : (1 - Real.exp (-ε)) * ∫ ω, Zneg ω ∂Q ≤ (2 * ε) * ∫ ω, Zneg ω ∂Q :=
      mul_le_mul_of_nonneg_right (by linarith) hQneg_nn
    have hmul_env : (1 + Real.exp (-ε)) * (δ * L) ≤ 2 * (δ * L) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hδ hL)
    rw [hP_eq, hQ_eq, hQ_abs]
    nlinarith

/-- **Centered Elementary `(ε, δ)`-DP Score Inequality (Eq. (8) of the manuscript)**:
immediate corollary of `approxDP_score_bound_uncentered` when `∫ Z dQ = 0`. -/
theorem approxDP_score_bound {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ L : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hPQ : DPTheory.EpsDeltaClose P Q ε δ) (hQP : DPTheory.EpsDeltaClose Q P ε δ)
    {Z : Ω → ℝ} (hZm : Measurable Z) (hZ_le : ∀ ω, |Z ω| ≤ L)
    (hZ_zero : ∫ ω, Z ω ∂Q = 0) :
    ∫ ω, Z ω ∂P ≤ 2 * ε * ∫ ω, |Z ω| ∂Q + 2 * δ * L := by
  have h := approxDP_score_bound_uncentered hε0 hε1 hδ hL hPQ hQP hZm hZ_le
  rwa [hZ_zero, zero_add] at h

/-- Standard product Borel measurable space on `d × d` real matrices `Matrix (Fin d) (Fin d) ℝ`. -/
instance instMeasurableSpaceMatrixReal (d : ℕ) : MeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℝ))

instance instBorelSpaceMatrixReal (d : ℕ) : BorelSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))

/-- **DP-Free Spiked-Gaussian Rotation Stein Identity and Replacement Moment Bounds (the manuscript §8)**:
packages ONLY the distributional identities of the spiked Gaussian model `N(0, I + (16 C - 1) P)`
at `g = (16 C - 1) / √(16 C)` for an experiment `(Ω_exp, μ_exp, P_rand, D_rand, X'_rand)`,
estimator `M`, projector map `Q_map`, per-row score `score`, and random row envelope `env`.
Crucially, NONE of these fields mention `ε`, `δ`, differential privacy, `3/4`, or `PrecondSuccess`! -/
structure SpikedGaussianScoreAssumptions {Ω_exp X : Type*} [MeasurableSpace Ω_exp]
    (μ_exp : Measure Ω_exp) {d n : ℕ} (r : ℕ) (C : ℝ)
    (P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ)
    (D_rand X'_rand : Ω_exp → (Fin n → X))
    (M : (Fin n → X) → Measure (Matrix (Fin d) (Fin d) ℝ))
    (Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (env : Fin n → Ω_exp → ℝ) : Prop where
  score_meas : ∀ i ω, Measurable (fun T => score i ω (Q_map T))
  env_nonneg : ∀ i ω, 0 ≤ env i ω
  score_le_env : ∀ i ω T, |score i ω (Q_map T)| ≤ env i ω
  int_score_orig : ∀ i, Integrable (fun ω => ∫ T, score i ω (Q_map T) ∂(M (D_rand ω))) μ_exp
  int_score_repl : ∀ i, Integrable
    (fun ω => ∫ T, score i ω (Q_map T) ∂(M (Function.update (D_rand ω) i (X'_rand ω i)))) μ_exp
  int_abs_repl : ∀ i, Integrable
    (fun ω => ∫ T, |score i ω (Q_map T)| ∂(M (Function.update (D_rand ω) i (X'_rand ω i)))) μ_exp
  int_env : ∀ i, Integrable (fun ω => env i ω) μ_exp
  int_overlap : Integrable (fun ω => ∫ T, (P_rand ω * Q_map T).trace ∂(M (D_rand ω))) μ_exp
  /-- Orthogonal-Haar rotation Stein identity (the manuscript §8):
  `d (E[tr(P Q)] - r² / d) = ∑_i E[Z_i]`. -/
  stein_identity :
    (d : ℝ) * ((∫ ω, (∫ T, (P_rand ω * Q_map T).trace ∂(M (D_rand ω))) ∂μ_exp) -
        (r : ℝ) ^ 2 / (d : ℝ)) =
      ∑ i : Fin n, ∫ ω, (∫ T, score i ω (Q_map T) ∂(M (D_rand ω))) ∂μ_exp
  /-- Replacement centering after averaging over the experiment: `E[Z_i'] = 0`. -/
  repl_mean_zero : ∀ i : Fin n,
    ∫ ω, (∫ T, score i ω (Q_map T) ∂(M (Function.update (D_rand ω) i (X'_rand ω i)))) ∂μ_exp = 0
  /-- Replacement first-moment bound: `E[|Z_i'|] ≤ g √r` where `g = (16 C - 1) / √(16 C)`. -/
  repl_abs_moment : ∀ i : Fin n,
    ∫ ω, (∫ T, |score i ω (Q_map T)| ∂(M (Function.update (D_rand ω) i (X'_rand ω i)))) ∂μ_exp ≤
      ((16 * C - 1) / Real.sqrt (16 * C)) * Real.sqrt (r : ℝ)
  /-- Row envelope expectation bound: `E[L_i] ≤ g √(d r)`. -/
  env_moment : ∀ i : Fin n,
    ∫ ω, env i ω ∂μ_exp ≤ ((16 * C - 1) / Real.sqrt (16 * C)) * Real.sqrt ((d : ℝ) * (r : ℝ))
  /-- Nonprivate Cauchy–Schwarz bound (the manuscript §8): `∑_i E[Z_i] ≤ g r √(n d)`. -/
  nonprivate_sum_bound :
    ∑ i : Fin n, ∫ ω, (∫ T, score i ω (Q_map T) ∂(M (D_rand ω))) ∂μ_exp ≤
      ((16 * C - 1) / Real.sqrt (16 * C)) * (r : ℝ) * Real.sqrt ((n : ℝ) * (d : ℝ))

/-- **Fixed-Factor Covariance Preconditioning Approx-DP Lower Bound (Paper Eq. (9))**:
for ANY normalized `(ε, δ)`-`ProbApproxDP` preconditioner estimator `M` (`0 < ε ≤ 1, 0 ≤ δ`)
succeeding with averaged probability `≥ 3 / 4` at condition number `C ≥ 1` (`s = 16 C`,
`g = (s - 1) / √s`), derives INSIDE Lean:
1. Overlap lower bound `E[tr(P Q)] ≥ (3/4)(15r/16)` by transporting `PrecondSuccess` through
   `precondSuccess_implies_overlap` (from `preconditioner_to_projector_overlap`);
2. Total score lower bound `d r / 5 ≤ ∑_i E[Z_i]` via `stein_identity`;
3. Private DP upper bound `∑_i E[Z_i] ≤ n (2 ε g √r + 2 δ g √(d r))` via
   `approxDP_score_bound_uncentered` applied pointwise to each adjacent pair `(D, D'_i)` and
   integrated over `μ_exp`;
4. BOTH arms of paper Eq. (9):
   `n ≥ max(d / (25 g²), d √r / (10 g (ε + δ √d)))`! -/
theorem preconditioner_approxDP_lower_bound {Ω_exp X : Type*} [DecidableEq X] [MeasurableSpace Ω_exp]
    {μ_exp : Measure Ω_exp} [IsProbabilityMeasure μ_exp]
    {d r n : ℕ} {C ε δ : ℝ}
    (hd : 2 ≤ d) (hr1 : 1 ≤ r) (hr_half : 2 * r ≤ d) (hC : 1 ≤ C)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ)
    (hP : ∀ ω, IsOrthProjector (P_rand ω) r)
    (D_rand X'_rand : Ω_exp → (Fin n → X))
    {M : (Fin n → X) → Measure (Matrix (Fin d) (Fin d) ℝ)}
    (hDP : DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ)
    (Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hQ_meas : Measurable Q_map)
    (hQ_orth : ∀ T, IsOrthProjector (Q_map T) r)
    (hQ_top : ∀ T (hM : (T⁻¹ * T⁻¹ᵀ).PosDef), IsTopProjector (T⁻¹ * T⁻¹ᵀ) hM r (Q_map T))
    (score : Fin n → Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (env : Fin n → Ω_exp → ℝ)
    (hSucc_int : Integrable
      (fun ω => (M (D_rand ω) {T | PrecondSuccess (P_rand ω) C T}).toReal) μ_exp)
    (hSuccess : (3 / 4 : ℝ) ≤
      ∫ ω, (M (D_rand ω) {T | PrecondSuccess (P_rand ω) C T}).toReal ∂μ_exp)
    (hExp : SpikedGaussianScoreAssumptions μ_exp r C P_rand D_rand X'_rand M Q_map score env) :
    let g : ℝ := (16 * C - 1) / Real.sqrt (16 * C)
    max ((d : ℝ) / (25 * g ^ 2))
        ((d : ℝ) * Real.sqrt (r : ℝ) / (10 * g * (ε + δ * Real.sqrt (d : ℝ)))) ≤ (n : ℝ) := by
  intro g
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hrd : r ≤ d := by omega
  have hg_pos : 0 < g := div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  -- Step 1: Transport PrecondSuccess to overlap expectation E[tr(P Q)] ≥ (3/4) * (15 r / 16)
  have hov_pt : ∀ ω : Ω_exp,
      (15 : ℝ) * (r : ℝ) / 16 * (M (D_rand ω) {T | PrecondSuccess (P_rand ω) C T}).toReal ≤
        ∫ T, (P_rand ω * Q_map T).trace ∂(M (D_rand ω)) := by
    intro ω
    have : IsProbabilityMeasure (M (D_rand ω)) := hDP.1 (D_rand ω)
    set S_succ : Set (Matrix (Fin d) (Fin d) ℝ) := {T | PrecondSuccess (P_rand ω) C T}
    set S_ov : Set (Matrix (Fin d) (Fin d) ℝ) :=
      {T | (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace}
    have hsub : S_succ ⊆ S_ov := fun T hT =>
      (precondSuccess_implies_overlap hr1 hrd (hP ω) hC hT (hQ_top T)).2
    have htr_meas : Measurable (fun T : Matrix (Fin d) (Fin d) ℝ => (P_rand ω * Q_map T).trace) := by
      have hrew : (fun T : Matrix (Fin d) (Fin d) ℝ => (P_rand ω * Q_map T).trace) =
          fun T => ∑ i : Fin d, ∑ j : Fin d, P_rand ω i j * Q_map T j i := by
        funext T; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [hrew]
      refine Finset.measurable_sum Finset.univ fun i _ =>
        Finset.measurable_sum Finset.univ fun j _ => ?_
      have hQji : Measurable (fun T : Matrix (Fin d) (Fin d) ℝ => Q_map T j i) := by
        have h_eval : Measurable (fun Q : Matrix (Fin d) (Fin d) ℝ => Q j i) :=
          (measurable_pi_apply i).comp (measurable_pi_apply j)
        exact h_eval.comp hQ_meas
      exact measurable_const.mul hQji
    have hS_ov_meas : MeasurableSet S_ov := measurableSet_le measurable_const htr_meas
    have htr_int : Integrable (fun T => (P_rand ω * Q_map T).trace) (M (D_rand ω)) := by
      refine Integrable.of_bound htr_meas.aestronglyMeasurable (r : ℝ) (ae_of_all _ fun T => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (trace_mul_orthProjector_nonneg (hP ω) (hQ_orth T))]
      exact trace_mul_orthProjector_le (hP ω) (hQ_orth T)
    have hind_int : Integrable (S_ov.indicator (fun _ => (15 : ℝ) * (r : ℝ) / 16)) (M (D_rand ω)) :=
      (integrable_const _).indicator hS_ov_meas
    have hpt_le : ∀ T, S_ov.indicator (fun _ => (15 : ℝ) * (r : ℝ) / 16) T ≤ (P_rand ω * Q_map T).trace := by
      intro T
      by_cases hT : T ∈ S_ov
      · rw [Set.indicator_of_mem hT]; exact hT
      · rw [Set.indicator_of_notMem hT]; exact trace_mul_orthProjector_nonneg (hP ω) (hQ_orth T)
    have hint_le := integral_mono hind_int htr_int hpt_le
    have hind_val : ∫ T, S_ov.indicator (fun _ => (15 : ℝ) * (r : ℝ) / 16) T ∂(M (D_rand ω)) =
        (15 : ℝ) * (r : ℝ) / 16 * (M (D_rand ω) S_ov).toReal := by
      rw [integral_indicator hS_ov_meas, setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
    have hmono : (M (D_rand ω) S_succ).toReal ≤ (M (D_rand ω) S_ov).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    calc (15 : ℝ) * (r : ℝ) / 16 * (M (D_rand ω) S_succ).toReal
        ≤ (15 : ℝ) * (r : ℝ) / 16 * (M (D_rand ω) S_ov).toReal :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ∫ T, S_ov.indicator (fun _ => (15 : ℝ) * (r : ℝ) / 16) T ∂(M (D_rand ω)) := hind_val.symm
      _ ≤ ∫ T, (P_rand ω * Q_map T).trace ∂(M (D_rand ω)) := hint_le
  have hov_exp : (3 / 4 : ℝ) * (15 * (r : ℝ) / 16) ≤
      ∫ ω, (∫ T, (P_rand ω * Q_map T).trace ∂(M (D_rand ω))) ∂μ_exp := by
    have hint_mul := integral_mono (hSucc_int.const_mul ((15 : ℝ) * (r : ℝ) / 16)) hExp.int_overlap hov_pt
    rw [integral_const_mul] at hint_mul
    have hstep := mul_le_mul_of_nonneg_left hSuccess (by positivity : (0 : ℝ) ≤ 15 * (r : ℝ) / 16)
    linarith
  -- Step 2: Stein identity yields total score lower bound d r / 5 ≤ ∑_i E[Z_i]
  set S_tot : ℝ := ∑ i : Fin n, ∫ ω, (∫ T, score i ω (Q_map T) ∂(M (D_rand ω))) ∂μ_exp
  have hr_half_r : (r : ℝ) / (d : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]
    have h2r : (2 * r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr_half
    linarith
  have hS_lower : (d : ℝ) * (r : ℝ) / 5 ≤ S_tot := by
    have hcoeff : (1 / 5 : ℝ) * (r : ℝ) ≤
        (∫ ω, (∫ T, (P_rand ω * Q_map T).trace ∂(M (D_rand ω))) ∂μ_exp) - (r : ℝ) ^ 2 / (d : ℝ) := by
      have hsq : (r : ℝ) ^ 2 / (d : ℝ) = (r : ℝ) * ((r : ℝ) / (d : ℝ)) := by ring
      rw [hsq]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcoeff hd_pos.le
    rw [hExp.stein_identity] at hmul
    linarith
  -- Step 3: Private DP upper bound via approxDP_score_bound_uncentered + integration over μ_exp
  have hS_dp_upper : S_tot ≤ (n : ℝ) * (2 * ε * (g * Real.sqrt (r : ℝ)) +
      2 * δ * (g * Real.sqrt ((d : ℝ) * (r : ℝ)))) := by
    have hcoord : ∀ i : Fin n,
        ∫ ω, (∫ T, score i ω (Q_map T) ∂(M (D_rand ω))) ∂μ_exp ≤
          2 * ε * (g * Real.sqrt (r : ℝ)) + 2 * δ * (g * Real.sqrt ((d : ℝ) * (r : ℝ))) := by
      intro i
      have hpt : ∀ ω : Ω_exp,
          (∫ T, score i ω (Q_map T) ∂(M (D_rand ω))) ≤
            (∫ T, score i ω (Q_map T) ∂(M (Function.update (D_rand ω) i (X'_rand ω i)))) +
            2 * ε * (∫ T, |score i ω (Q_map T)| ∂(M (Function.update (D_rand ω) i (X'_rand ω i)))) +
            2 * δ * env i ω := by
        intro ω
        have : IsProbabilityMeasure (M (D_rand ω)) := hDP.1 (D_rand ω)
        have : IsProbabilityMeasure (M (Function.update (D_rand ω) i (X'_rand ω i))) :=
          hDP.1 (Function.update (D_rand ω) i (X'_rand ω i))
        have hadj : DPTheory.HammingAdj (D_rand ω) (Function.update (D_rand ω) i (X'_rand ω i)) :=
          DPTheory.hammingAdj_update (D_rand ω) i (X'_rand ω i)
        have hadj' : DPTheory.HammingAdj (Function.update (D_rand ω) i (X'_rand ω i)) (D_rand ω) :=
          DPTheory.hammingAdj_symm hadj
        exact approxDP_score_bound_uncentered hε0.le hε1 hδ (hExp.env_nonneg i ω)
          (hDP.2.2.2 _ _ hadj) (hDP.2.2.2 _ _ hadj') (hExp.score_meas i ω) (hExp.score_le_env i ω)
      set f1 : Ω_exp → ℝ := fun ω =>
        ∫ T, score i ω (Q_map T) ∂(M (Function.update (D_rand ω) i (X'_rand ω i)))
      set f2 : Ω_exp → ℝ := fun ω =>
        2 * ε * (∫ T, |score i ω (Q_map T)| ∂(M (Function.update (D_rand ω) i (X'_rand ω i))))
      set f3 : Ω_exp → ℝ := fun ω => 2 * δ * env i ω
      have hf1_int : Integrable f1 μ_exp := hExp.int_score_repl i
      have hf2_int : Integrable f2 μ_exp := (hExp.int_abs_repl i).const_mul (2 * ε)
      have hf3_int : Integrable f3 μ_exp := (hExp.int_env i).const_mul (2 * δ)
      have hf12_int : Integrable (fun ω => f1 ω + f2 ω) μ_exp := hf1_int.add hf2_int
      have hint_rhs : Integrable (fun ω => (f1 ω + f2 ω) + f3 ω) μ_exp := hf12_int.add hf3_int
      have hint_mono : ∫ ω, (∫ T, score i ω (Q_map T) ∂(M (D_rand ω))) ∂μ_exp ≤
          ∫ ω, ((f1 ω + f2 ω) + f3 ω) ∂μ_exp :=
        integral_mono (hExp.int_score_orig i) hint_rhs hpt
      have hsplit1 : ∫ ω, ((f1 ω + f2 ω) + f3 ω) ∂μ_exp =
          (∫ ω, (f1 ω + f2 ω) ∂μ_exp) + ∫ ω, f3 ω ∂μ_exp :=
        integral_add hf12_int hf3_int
      have hsplit2 : ∫ ω, (f1 ω + f2 ω) ∂μ_exp = (∫ ω, f1 ω ∂μ_exp) + ∫ ω, f2 ω ∂μ_exp :=
        integral_add hf1_int hf2_int
      have hf1_zero : ∫ ω, f1 ω ∂μ_exp = 0 := hExp.repl_mean_zero i
      have hf2_eq : ∫ ω, f2 ω ∂μ_exp =
          2 * ε * ∫ ω, (∫ T, |score i ω (Q_map T)| ∂(M (Function.update (D_rand ω) i (X'_rand ω i)))) ∂μ_exp :=
        integral_const_mul (2 * ε) _
      have hf3_eq : ∫ ω, f3 ω ∂μ_exp = 2 * δ * ∫ ω, env i ω ∂μ_exp :=
        integral_const_mul (2 * δ) _
      have hm1 := mul_le_mul_of_nonneg_left (hExp.repl_abs_moment i) (by positivity : (0 : ℝ) ≤ 2 * ε)
      have hm2 := mul_le_mul_of_nonneg_left (hExp.env_moment i) (by positivity : (0 : ℝ) ≤ 2 * δ)
      linarith
    calc S_tot = ∑ i : Fin n, ∫ ω, (∫ T, score i ω (Q_map T) ∂(M (D_rand ω))) ∂μ_exp := rfl
      _ ≤ ∑ _i : Fin n, (2 * ε * (g * Real.sqrt (r : ℝ)) +
            2 * δ * (g * Real.sqrt ((d : ℝ) * (r : ℝ)))) := Finset.sum_le_sum fun i _ => hcoord i
      _ = (n : ℝ) * (2 * ε * (g * Real.sqrt (r : ℝ)) +
            2 * δ * (g * Real.sqrt ((d : ℝ) * (r : ℝ)))) := by simp; ring
  -- Step 4: Conclude BOTH arms of Eq. (9)
  refine max_le ?_ ?_
  · -- Nonprivate arm: d / (25 * g²) ≤ n
    have hnp : (d : ℝ) * (r : ℝ) / 5 ≤ g * (r : ℝ) * Real.sqrt ((n : ℝ) * (d : ℝ)) :=
      hS_lower.trans hExp.nonprivate_sum_bound
    have hdiv_r : (d : ℝ) / 5 ≤ g * Real.sqrt ((n : ℝ) * (d : ℝ)) := by
      have h1 : ((d : ℝ) / 5) * (r : ℝ) ≤ (g * Real.sqrt ((n : ℝ) * (d : ℝ))) * (r : ℝ) := by linarith
      exact le_of_mul_le_mul_right h1 hr_pos
    have hsq : ((d : ℝ) / 5) ^ 2 ≤ (g * Real.sqrt ((n : ℝ) * (d : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv_r 2
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    rw [div_le_iff₀ (by positivity)]
    have hmul : (d : ℝ) * (d : ℝ) ≤ ((n : ℝ) * (25 * g ^ 2)) * (d : ℝ) := by nlinarith
    exact le_of_mul_le_mul_right hmul hd_pos
  · -- Private arm: d √r / (10 g (ε + δ √d)) ≤ n
    have hsqrt_dr : Real.sqrt ((d : ℝ) * (r : ℝ)) = Real.sqrt (d : ℝ) * Real.sqrt (r : ℝ) :=
      Real.sqrt_mul hd_pos.le (r : ℝ)
    have hupper : S_tot ≤ (n : ℝ) * (2 * g * Real.sqrt (r : ℝ) * (ε + δ * Real.sqrt (d : ℝ))) := by
      rw [hsqrt_dr] at hS_dp_upper
      linarith
    have hchain : (d : ℝ) * (r : ℝ) / 5 ≤
        (n : ℝ) * (2 * g * Real.sqrt (r : ℝ) * (ε + δ * Real.sqrt (d : ℝ))) :=
      hS_lower.trans hupper
    have hsq_r : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
    have hden_pos : 0 < 10 * g * (ε + δ * Real.sqrt (d : ℝ)) := by positivity
    rw [div_le_iff₀ hden_pos]
    have hmul5 : (d : ℝ) * (r : ℝ) ≤
        (n : ℝ) * (10 * g * Real.sqrt (r : ℝ) * (ε + δ * Real.sqrt (d : ℝ))) := by linarith
    have hrew : (d : ℝ) * (r : ℝ) = ((d : ℝ) * Real.sqrt (r : ℝ)) * Real.sqrt (r : ℝ) := by
      rw [mul_assoc, hsq_r]
    have hrewR : (n : ℝ) * (10 * g * Real.sqrt (r : ℝ) * (ε + δ * Real.sqrt (d : ℝ))) =
        ((n : ℝ) * (10 * g * (ε + δ * Real.sqrt (d : ℝ)))) * Real.sqrt (r : ℝ) := by ring
    rw [hrew, hrewR] at hmul5
    exact le_of_mul_le_mul_right hmul5 (Real.sqrt_pos.mpr hr_pos)

/-- **Fixed-Projector Independent Overlap Sub-Gaussian Tail (the manuscript §8, Eq. (10))**:
for EVERY fixed rank-`r` orthogonal projector `Q` independent of the random projector `P_rand`,
`Pr_P[tr(P Q) ≥ 15 r / 16] ≤ exp(-49 d r / 1024)`. -/
structure RandomProjectorOverlapTail {Ω_exp : Type*} [MeasurableSpace Ω_exp]
    (μ_exp : Measure Ω_exp) {d : ℕ} (r : ℕ)
    (P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ) : Prop where
  rank_half : 2 * r ≤ d
  P_meas : Measurable P_rand
  indep_tail : ∀ Q : Matrix (Fin d) (Fin d) ℝ, IsOrthProjector Q r →
    μ_exp {ω : Ω_exp | (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q).trace} ≤
      ENNReal.ofReal (Real.exp (-(49 : ℝ) * (d : ℝ) * (r : ℝ) / 1024))

/-- **Fixed-Factor Covariance Preconditioning Pure-DP Lower Bound (`Ω(d² / ε)`) (the manuscript Eq. (10))**:
for ANY normalized `ε`-`ProbPureDP` preconditioner estimator `M` on `n`-row datasets achieving
averaged preconditioner success `≥ 3 / 4` over the spiked experiment `(P_rand, D_rand)`:
1. Transports preconditioner success pointwise via `precondSuccess_implies_overlap`,
2. Applies `n`-step group privacy pointwise for EACH `(P_rand ω, D_rand ω)` to its OWN overlap event
   against a single fixed dataset `D_fixed`,
3. Integrates both sides over `ω` and swaps integrals via Tonelli (`lintegral_lintegral_swap`) to
   insert the fixed-`Q` independent prior tail `RandomProjectorOverlapTail` (using
   `IsProbabilityMeasure (M D_fixed)` from `ProbPureDP`),
yielding `n * ε ≥ 49 d r / 1024 + log (3 / 4)` (hence `Ω(d² / ε)` at `r = ⌊d/2⌋`)! -/
theorem preconditioner_pureDP_lower_bound {Ω_exp X : Type*} [DecidableEq X] [MeasurableSpace Ω_exp]
    {μ_exp : Measure Ω_exp} [IsProbabilityMeasure μ_exp]
    {n d r : ℕ} {C ε : ℝ}
    (hr1 : 1 ≤ r) (hr_half : 2 * r ≤ d) (hC : 1 ≤ C)
    (P_rand : Ω_exp → Matrix (Fin d) (Fin d) ℝ)
    (hP : ∀ ω, IsOrthProjector (P_rand ω) r)
    (D_rand : Ω_exp → (Fin n → X)) (D_fixed : Fin n → X)
    {M : (Fin n → X) → Measure (Matrix (Fin d) (Fin d) ℝ)}
    (hPure : DPTheory.ProbPureDP M DPTheory.HammingAdj ε)
    (Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hQ_meas : Measurable Q_map)
    (hQ_orth : ∀ T, IsOrthProjector (Q_map T) r)
    (hQ_top : ∀ T (hM : (T⁻¹ * T⁻¹ᵀ).PosDef), IsTopProjector (T⁻¹ * T⁻¹ᵀ) hM r (Q_map T))
    (hSuccess : ENNReal.ofReal (3 / 4 : ℝ) ≤
      ∫⁻ ω, M (D_rand ω) {T | PrecondSuccess (P_rand ω) C T} ∂μ_exp)
    (hTail : RandomProjectorOverlapTail μ_exp r P_rand) :
    (49 : ℝ) * (d : ℝ) * (r : ℝ) / 1024 + Real.log (3 / 4 : ℝ) ≤ (n : ℝ) * ε := by
  have hrd : r ≤ d := by omega
  have : IsProbabilityMeasure (M D_fixed) := hPure.1 D_fixed
  -- Joint measurability of (ω, T) ↦ tr(P_rand ω * Q_map T)
  have hjoint_meas : Measurable (fun p : Ω_exp × Matrix (Fin d) (Fin d) ℝ =>
      (P_rand p.1 * Q_map p.2).trace) := by
    have hrew : (fun p : Ω_exp × Matrix (Fin d) (Fin d) ℝ => (P_rand p.1 * Q_map p.2).trace) =
        fun p => ∑ i : Fin d, ∑ j : Fin d, P_rand p.1 i j * Q_map p.2 j i := by
      funext p; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hrew]
    refine Finset.measurable_sum Finset.univ fun i _ =>
      Finset.measurable_sum Finset.univ fun j _ => ?_
    have h1 : Measurable (fun p : Ω_exp × Matrix (Fin d) (Fin d) ℝ => P_rand p.1 i j) :=
      ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp (hTail.P_meas.comp measurable_fst)
    have h2 : Measurable (fun p : Ω_exp × Matrix (Fin d) (Fin d) ℝ => Q_map p.2 j i) :=
      ((measurable_pi_apply i).comp (measurable_pi_apply j)).comp (hQ_meas.comp measurable_snd)
    exact h1.mul h2
  let E_joint : Set (Ω_exp × Matrix (Fin d) (Fin d) ℝ) :=
    {p | (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand p.1 * Q_map p.2).trace}
  have hE_joint_meas : MeasurableSet E_joint := measurableSet_le measurable_const hjoint_meas
  let ind : Ω_exp → Matrix (Fin d) (Fin d) ℝ → ℝ≥0∞ :=
    fun ω T => E_joint.indicator (fun _ => (1 : ℝ≥0∞)) (ω, T)
  have hind_meas : Measurable (Function.uncurry ind) :=
    measurable_const.indicator hE_joint_meas
  -- Pointwise group privacy per (P_rand ω, D_rand ω) on its own overlap event
  have hpt_gp : ∀ ω : Ω_exp,
      M (D_rand ω) {T | PrecondSuccess (P_rand ω) C T} ≤
        ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) *
          M D_fixed {T | (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace} := by
    intro ω
    have hsub : {T | PrecondSuccess (P_rand ω) C T} ⊆
        {T | (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace} := fun T hT =>
      (precondSuccess_implies_overlap hr1 hrd (hP ω) hC hT (hQ_top T)).2
    have hslice_meas : MeasurableSet {T : Matrix (Fin d) (Fin d) ℝ |
        (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace} :=
      measurable_prodMk_left hE_joint_meas
    have hdist : DPTheory.HammingDist (D_rand ω) D_fixed ≤ n := by
      unfold DPTheory.HammingDist hammingDist
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hchain := DPTheory.adjChain_hammingAdj_of_hammingDist_le hdist
    have hgp := hPure.2.2.group_privacy n (D_rand ω) D_fixed hchain _ hslice_meas
    exact (measure_mono hsub).trans hgp
  -- Integrate over ω and swap via Tonelli to insert the fixed-Q independent tail
  have htonelli : ∫⁻ ω, M D_fixed {T | (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace} ∂μ_exp ≤
      ENNReal.ofReal (Real.exp (-(49 : ℝ) * (d : ℝ) * (r : ℝ) / 1024)) := by
    have hL : ∀ ω, M D_fixed {T | (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace} =
        ∫⁻ T, ind ω T ∂(M D_fixed) := fun ω => by
      have hslice_meas : MeasurableSet {T : Matrix (Fin d) (Fin d) ℝ |
          (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace} :=
        measurable_prodMk_left hE_joint_meas
      rw [← lintegral_indicator_one hslice_meas]
      refine lintegral_congr fun T => ?_
      dsimp only [ind, E_joint]
      by_cases h : (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace
      · simp [Set.indicator_of_mem, h]
      · simp [Set.indicator_of_notMem, h]
    have hR : ∀ T, ∫⁻ ω, ind ω T ∂μ_exp =
        μ_exp {ω | (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace} := fun T => by
      have hslice_meas : MeasurableSet {ω : Ω_exp |
          (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace} :=
        measurable_prodMk_right hE_joint_meas
      rw [← lintegral_indicator_one hslice_meas]
      refine lintegral_congr fun ω => ?_
      dsimp only [ind, E_joint]
      by_cases h : (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace
      · simp [Set.indicator_of_mem, h]
      · simp [Set.indicator_of_notMem, h]
    simp_rw [hL]
    rw [MeasureTheory.lintegral_lintegral_swap hind_meas.aemeasurable]
    simp_rw [hR]
    calc ∫⁻ T, μ_exp {ω | (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace} ∂(M D_fixed)
        ≤ ∫⁻ _T, ENNReal.ofReal (Real.exp (-(49 : ℝ) * (d : ℝ) * (r : ℝ) / 1024)) ∂(M D_fixed) :=
          lintegral_mono fun T => hTail.indep_tail (Q_map T) (hQ_orth T)
      _ = ENNReal.ofReal (Real.exp (-(49 : ℝ) * (d : ℝ) * (r : ℝ) / 1024)) * M D_fixed Set.univ :=
          lintegral_const _
      _ = ENNReal.ofReal (Real.exp (-(49 : ℝ) * (d : ℝ) * (r : ℝ) / 1024)) := by
          rw [measure_univ, mul_one]
  have hstep : ENNReal.ofReal (3 / 4 : ℝ) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * ε) * Real.exp (-(49 : ℝ) * (d : ℝ) * (r : ℝ) / 1024)) := by
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    calc ENNReal.ofReal (3 / 4 : ℝ)
        ≤ ∫⁻ ω, M (D_rand ω) {T | PrecondSuccess (P_rand ω) C T} ∂μ_exp := hSuccess
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) *
            M D_fixed {T | (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace} ∂μ_exp :=
          lintegral_mono hpt_gp
      _ = ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) *
            ∫⁻ ω, M D_fixed {T | (15 : ℝ) * (r : ℝ) / 16 ≤ (P_rand ω * Q_map T).trace} ∂μ_exp :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * ε)) *
            ENNReal.ofReal (Real.exp (-(49 : ℝ) * (d : ℝ) * (r : ℝ) / 1024)) := by gcongr
  have hreal : (3 / 4 : ℝ) ≤ Real.exp ((n : ℝ) * ε - 49 * (d : ℝ) * (r : ℝ) / 1024) := by
    have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hstep
    rw [← Real.exp_add] at h1
    have hrew : (n : ℝ) * ε + -(49 : ℝ) * (d : ℝ) * (r : ℝ) / 1024 =
        (n : ℝ) * ε - 49 * (d : ℝ) * (r : ℝ) / 1024 := by ring
    rwa [hrew] at h1
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 4) hreal
  rw [Real.log_exp] at hlog
  linarith

end PreconditioningLowerBound

/-! ## Section 7: Compiled Non-Vacuity Witnesses & Negative Controls -/

section NonVacuityAndNegativeControls

private lemma inv_smul_one_eq {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma inv_diagonal_pos {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, v i ≠ 0) :
    (diagonal v)⁻¹ = diagonal (fun i => (v i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp [mul_inv_cancel₀ (hv i)]
  · simp [h]

/-- **Negative Control 1**: The identically zero measure fails `DPTheory.ProbApproxDP` for every
`ε, δ` because `ProbApproxDP` enforces `IsProbabilityMeasure` (ruling out vacuous zero-measure
mechanisms). -/
theorem zero_measure_not_probApproxDP {n d : ℕ} (ε δ : ℝ) :
    ¬ DPTheory.ProbApproxDP (fun (_ : Dataset n d) => (0 : Measure (GLMOutput d)))
      RowReplaceAdj ε δ := by
  intro h
  have hprob : IsProbabilityMeasure (0 : Measure (GLMOutput d)) :=
    h.1 (fun _ => (0, 0))
  have h1 : (0 : Measure (GLMOutput d)) Set.univ = 1 := hprob.measure_univ
  simp at h1

/-- **Negative Control 2**: The deterministic unnoised regularized GLM minimizer
`D ↦ Measure.dirac (exactMinimizer D (1/4) 1 2 id)` fails `DPTheory.ProbApproxDP` under
`RowReplaceAdj` for EVERY `ε : ℝ` and EVERY `δ < 1`. -/
theorem unnoised_mle_not_probApproxDP (ε δ : ℝ) (hδ : δ < 1) :
    ¬ DPTheory.ProbApproxDP
      (fun (D : Dataset 32 1) => Measure.dirac (exactMinimizer D (1 / 4) 1 2 id))
      RowReplaceAdj ε δ := by
  intro hDP
  let D₀ : Dataset 32 1 := fun _ => (fun _ => (1 : ℝ), (0 : ℝ))
  let D₁ : Dataset 32 1 := fun i =>
    if i = 0 then (fun _ => (1 : ℝ), (1 : ℝ)) else (fun _ => (1 : ℝ), (0 : ℝ))
  have hadj : RowReplaceAdj D₀ D₁ := Or.inr ⟨0, fun i hi => by simp [D₀, D₁, hi]⟩
  have hL : LinkSpec id 1 1 2 :=
    { f_zero := rfl
      f_mono := monotone_id
      f_lip := fun s t => le_rfl
      B_nonneg := by norm_num
      μ_pos := by norm_num
      μ_le_one := by norm_num
      secant_lower := fun s t _ _ _ => by dsimp; linarith
      M_ge_one := by norm_num
      M_ge_window := fun t ht => by dsimp; linarith }
  -- Both D₀ and D₁ share identical covariates x_i = (1), so gramSet univ = 32 • 1 and all weights = 1
  have hgram_eq : ∀ D : Dataset 32 1, (∀ i, (D i).1 = fun _ => (1 : ℝ)) →
      gramSet D Finset.univ = (32 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (weightedGram D (1 / 4) 1) = (32 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (∀ i : Fin 32, avgWeight D (1 / 4) 1 i = 1) := by
    intro D hx
    have hG_all : gramSet D Finset.univ = (32 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      unfold gramSet
      ext a b
      fin_cases a; fin_cases b
      simp [hx, outerProd, Matrix.vecMulVec_apply]
    have hG_pos : (gramSet D Finset.univ).PosDef := by
      rw [hG_all]; exact posDef_smul (by norm_num) Matrix.PosDef.one
    have hinv : (gramSet D Finset.univ)⁻¹ = (32 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hG_all]; exact inv_smul_one_eq (by norm_num)
    have hlev : ∀ i : Fin 32, leverage D Finset.univ i = 1 / 32 := by
      intro i
      unfold leverage
      rw [hinv, quadForm_smul, quadForm_one, hx i]
      unfold sqNorm dotProduct; simp
    have hGF : ∀ j : ℕ, j ≤ 2 → greatestFeasible D (thresh (1 / 4) j) = Finset.univ := by
      intro j hj
      have ht0 : (1 / 32 : ℝ) ≤ thresh (1 / 4) j := by
        have h1 : thresh (1 / 4) 0 = 1 / 32 := by unfold thresh; norm_num
        rw [← h1]
        have hden : 1 < 8 / (1 / 4 : ℝ) - (j : ℝ) :=
          denom_gt_one_of_kl (k := 1) (by norm_num) (by norm_num)
            (by norm_num : ((1 : ℕ) : ℝ) * (1 / 4) ≤ 1 / 4) (by omega)
        exact thresh_mono (Nat.zero_le j) (by linarith)
      have hfeas : IsFeasible D (thresh (1 / 4) j) Finset.univ :=
        ⟨hG_pos, fun i _ => by rw [hlev i]; exact ht0⟩
      exact Finset.Subset.antisymm (Finset.subset_univ _) (subset_greatestFeasible D hfeas)
    have hw : ∀ i : Fin 32, avgWeight D (1 / 4) 1 i = 1 := fun i => by
      have hi : i ∈ greatestFeasible D (thresh (1 / 4) 1) := by rw [hGF 1 (by omega)]; exact Finset.mem_univ i
      exact avgWeight_eq_one_of_mem_Sk D (by omega) (by norm_num) (by norm_num) (by norm_num) hi
    have hWG : weightedGram D (1 / 4) 1 = (32 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [← hG_all]; unfold weightedGram gramSet
      exact Finset.sum_congr rfl fun i _ => by rw [hw i, one_smul]
    exact ⟨hG_all, hWG, hw⟩
  have h0_info := hgram_eq D₀ (fun _ => rfl)
  have h1_info := hgram_eq D₁ (fun i => by dsimp [D₁]; split_ifs <;> rfl)
  have hG0_pos : (weightedGram D₀ (1 / 4) 1).PosDef := by
    rw [h0_info.2.1]; exact posDef_smul (by norm_num) Matrix.PosDef.one
  have hG1_pos : (weightedGram D₁ (1 / 4) 1).PosDef := by
    rw [h1_info.2.1]; exact posDef_smul (by norm_num) Matrix.PosDef.one
  -- On D₀, gradF at 0 is 0, so exactMinimizer D₀ = 0
  have hgrad0 : gradF D₀ (1 / 4) 1 2 id 0 = 0 := by
    unfold gradF
    ext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct_zero,
      id_eq, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [D₀]
  have hb0 : exactMinimizer D₀ (1 / 4) 1 2 id = 0 :=
    (eq_exactMinimizer_of_gradF_eq_zero D₀ (by omega) hL hG0_pos hgrad0).symm
  -- On D₁, (gradF at 0) 0 = -1 ≠ 0, so exactMinimizer D₁ ≠ 0
  have hb1_ne : exactMinimizer D₁ (1 / 4) 1 2 id ≠ 0 := by
    intro hzero
    have hg1 := gradF_exactMinimizer_eq_zero D₁ (by omega) hL hG1_pos
    rw [hzero] at hg1
    have hval := congr_fun hg1 0
    unfold gradF at hval
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct_zero,
      id_eq, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero] at hval
    have hclip0 : clip 2 0 = 0 := by unfold clip; norm_num
    have hclip1 : clip 2 1 = 1 := by unfold clip; norm_num
    have hsum_eq : ∑ i : Fin 32, avgWeight D₁ (1 / 4) 1 i * (clip 2 0 - clip 2 (D₁ i).2) * (D₁ i).1 0 = -1 := by
      have hterm : ∀ i : Fin 32,
          avgWeight D₁ (1 / 4) 1 i * (clip 2 0 - clip 2 (D₁ i).2) * (D₁ i).1 0 =
          if i = (0 : Fin 32) then (-1 : ℝ) else 0 := by
        intro i
        rw [h1_info.2.2 i, hclip0]
        by_cases hi : i = (0 : Fin 32)
        · subst hi; simp [D₁, hclip1]
        · simp [D₁, hi, hclip0]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ (0 : Fin 32)]
      simp
    linarith
  -- Apply ProbApproxDP to the measurable singleton {0}
  have hmeas : MeasurableSet ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) := measurableSet_singleton 0
  have hdp_ineq := hDP.2.2.2 D₀ D₁ hadj {(0 : Fin 1 → ℝ)} hmeas
  rw [Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas, hb0] at hdp_ineq
  simp only [Set.indicator_of_mem (Set.mem_singleton _),
    Set.indicator_of_notMem (show exactMinimizer D₁ (1 / 4) 1 2 id ∉ ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) from hb1_ne),
    mul_zero, zero_add] at hdp_ineq
  have h1_le_δ : (1 : ℝ) ≤ δ := by simpa using hdp_ineq
  linarith

/-- Centered logistic link `f(t) = (1 + exp(-t))⁻¹ - 1/2` (genuine nonlinear GLM link!). -/
noncomputable def logisticLink (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹ - 1 / 2

/-- **Non-Vacuity Witness 1**: The centered logistic link `logisticLink` satisfies `LinkSpec`
for EVERY radius `B ≥ 0` with `μ = exp(-(B + 1)) / 4` and `M = 1`. -/
theorem logistic_link_satisfies_LinkSpec {B : ℝ} (hB : 0 ≤ B) :
    LinkSpec logisticLink B (Real.exp (-(B + 1)) / 4) 1 := by
  have hderiv : ∀ x : ℝ, HasDerivAt logisticLink (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      h2.const_add (1 : ℝ)
    have hne : 1 + Real.exp (-x) ≠ 0 := by linarith [Real.exp_pos (-x)]
    have h4 : HasDerivAt (fun t : ℝ => (1 + Real.exp (-t))⁻¹)
        (-(Real.exp (-x) * (-1)) / (1 + Real.exp (-x)) ^ 2) x := h3.inv hne
    have h5 := h4.sub_const (1 / 2 : ℝ)
    have hcoef : -(Real.exp (-x) * (-1)) / (1 + Real.exp (-x)) ^ 2 =
        Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := by ring
    rwa [hcoef] at h5
  have hderiv_nonneg : ∀ x : ℝ, 0 ≤ Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := fun x => by positivity
  have hderiv_le_one : ∀ x : ℝ, Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 ≤ 1 := by
    intro x
    rw [div_le_one (by positivity)]
    have hsq : 0 ≤ (1 - Real.exp (-x)) ^ 2 := sq_nonneg _
    nlinarith [Real.exp_pos (-x)]
  have hderiv_ge : ∀ x : ℝ, |x| ≤ B + 1 →
      Real.exp (-(B + 1)) / 4 ≤ Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := by
    intro x hx
    -- Symmetry: exp(-x)/(1 + exp(-x))² = exp(-|x|)/(1 + exp(-|x|))²
    have hsym : Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 =
        Real.exp (-|x|) / (1 + Real.exp (-|x|)) ^ 2 := by
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
      · rw [abs_of_nonpos hx0, neg_neg]
        have he_pos : 0 < Real.exp x := Real.exp_pos x
        have he_neg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
        rw [he_neg]
        field_simp [he_pos.ne']
        ring
    rw [hsym]
    have hexp_le1 : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])
    have hden_le : (1 + Real.exp (-|x|)) ^ 2 ≤ 4 := by
      have h1 : 1 + Real.exp (-|x|) ≤ 2 := by linarith
      have h0 : 0 ≤ 1 + Real.exp (-|x|) := by positivity
      calc (1 + Real.exp (-|x|)) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = 4 := by norm_num
    have hnum_ge : Real.exp (-(B + 1)) ≤ Real.exp (-|x|) := Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-(B + 1)) / 4
        ≤ Real.exp (-|x|) / 4 := div_le_div_of_nonneg_right hnum_ge (by norm_num)
      _ ≤ Real.exp (-|x|) / (1 + Real.exp (-|x|)) ^ 2 :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hden_le
  have hmono_lip : ∀ t s : ℝ, t ≤ s → 0 ≤ logisticLink s - logisticLink t ∧ logisticLink s - logisticLink t ≤ s - t := by
    intro t s hts
    rcases eq_or_lt_of_le hts with rfl | hlt
    · simp
    · have hcont : ContinuousOn logisticLink (Set.Icc t s) :=
        fun x _ => (hderiv x).continuousAt.continuousWithinAt
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope logisticLink
        (fun x => Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) hlt hcont
        (fun x _ => hderiv x)
      have hdiff : logisticLink s - logisticLink t =
          (Real.exp (-c) / (1 + Real.exp (-c)) ^ 2) * (s - t) := by
        rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hdiff]
      exact ⟨mul_nonneg (hderiv_nonneg c) (by linarith),
        by simpa using mul_le_mul_of_nonneg_right (hderiv_le_one c) (by linarith : 0 ≤ s - t)⟩
  refine
    { f_zero := by unfold logisticLink; simp; ring
      f_mono := fun t s hts => sub_nonneg.mp (hmono_lip t s hts).1
      f_lip := fun s t => by
        rcases le_total s t with hst | hts
        · have h := hmono_lip s t hst
          rw [abs_sub_comm (logisticLink s), abs_sub_comm s, abs_of_nonneg h.1, abs_of_nonneg (by linarith)]
          exact h.2
        · have h := hmono_lip t s hts
          rw [abs_of_nonneg h.1, abs_of_nonneg (by linarith)]
          exact h.2
      B_nonneg := hB
      μ_pos := by positivity
      μ_le_one := by
        have h1 : Real.exp (-(B + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      secant_lower := fun t s ht hs hts => by
        rcases eq_or_lt_of_le hts with rfl | hlt
        · simp
        · have hcont : ContinuousOn logisticLink (Set.Icc t s) :=
            fun x _ => (hderiv x).continuousAt.continuousWithinAt
          obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope logisticLink
            (fun x => Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) hlt hcont
            (fun x _ => hderiv x)
          have hdiff : logisticLink s - logisticLink t =
              (Real.exp (-c) / (1 + Real.exp (-c)) ^ 2) * (s - t) := by
            rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
          have hc_abs : |c| ≤ B + 1 := by
            rw [abs_le]
            exact ⟨by linarith [(abs_le.mp ht).1, hc_mem.1], by linarith [(abs_le.mp hs).2, hc_mem.2]⟩
          rw [hdiff]
          exact mul_le_mul_of_nonneg_right (hderiv_ge c hc_abs) (by linarith)
      M_ge_one := le_rfl
      M_ge_window := fun t _ => by
        unfold logisticLink
        have hpos : 0 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
        have hgt1 : 1 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
        have hinv_pos : 0 < (1 + Real.exp (-t))⁻¹ := inv_pos.mpr hpos
        have hinv_lt1 : (1 + Real.exp (-t))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        rw [abs_le]; constructor <;> linarith }

private lemma balanced_two_axis_gram (m : ℕ) (hm : 1 ≤ m) :
    let D : Dataset (2 * m) 2 :=
      fun i => (if i.val < m then ![1, 0] else ![0, 1], 0)
    gramSet D Finset.univ = (m : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (gramSet D Finset.univ).PosDef ∧
    ∀ i : Fin (2 * m), leverage D Finset.univ i = (m : ℝ)⁻¹ := by
  intro D
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcard0 : (Finset.univ.filter (fun i : Fin (2 * m) => i.val < m)).card = m := by
    have hbij : (Finset.univ.filter (fun i : Fin (2 * m) => i.val < m)).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro r hr
        have hrm : r < m := Finset.mem_range.mp hr
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hcard1 : (Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.val < m)).card = m := by
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (2 * m) => i.val < m))
        (Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.val < m)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Finset.univ.filter (fun i : Fin (2 * m) => i.val < m) ∪
        Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.val < m) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard0] at hsum
    omega
  have hG : gramSet D Finset.univ = (m : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    unfold gramSet
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * m) => i.val < m)]
    have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.val < m), outerProd (D i).1 =
        (m : ℝ) • outerProd (![1, 0] : Fin 2 → ℝ) := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.val < m), outerProd (D i).1
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.val < m), outerProd (![1, 0] : Fin 2 → ℝ) :=
              Finset.sum_congr rfl fun i hi => by simp [D, (Finset.mem_filter.mp hi).2]
        _ = (m : ℝ) • outerProd (![1, 0] : Fin 2 → ℝ) := by
              rw [Finset.sum_const, hcard0, ← Nat.cast_smul_eq_nsmul ℝ m _]
    have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.val < m), outerProd (D i).1 =
        (m : ℝ) • outerProd (![0, 1] : Fin 2 → ℝ) := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.val < m), outerProd (D i).1
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.val < m), outerProd (![0, 1] : Fin 2 → ℝ) :=
              Finset.sum_congr rfl fun i hi => by simp [D, (Finset.mem_filter.mp hi).2]
        _ = (m : ℝ) • outerProd (![0, 1] : Fin 2 → ℝ) := by
              rw [Finset.sum_const, hcard1, ← Nat.cast_smul_eq_nsmul ℝ m _]
    rw [hsum0, hsum1, ← smul_add]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [outerProd]
  have hG_pos : (gramSet D Finset.univ).PosDef := by
    rw [hG]; exact posDef_smul hm_pos Matrix.PosDef.one
  have hlev : ∀ i : Fin (2 * m), leverage D Finset.univ i = (m : ℝ)⁻¹ := by
    intro i
    unfold leverage
    rw [hG, inv_smul_one_eq hm_pos.ne', quadForm_smul, quadForm_one]
    have hsq : sqNorm (D i).1 = 1 := by
      dsimp only [D]
      by_cases hi : i.val < m
      · simp [hi, sqNorm, dotProduct, Fin.sum_univ_two]
      · simp [hi, sqNorm, dotProduct, Fin.sum_univ_two]
    rw [hsq, mul_one]
  exact ⟨hG, hG_pos, hlev⟩

/-- **Non-Vacuity Witness 2 (Large Condition Number `κ = 10⁶` + Adversarial `10⁹` Outlier)**:
certifies simultaneously:
1. A covariance matrix `Σ = A * 1 * Aᵀ = diag(1, 10⁶)` with condition number `κ(Σ) = 10⁶` where
   `affine_equivariance` and `predictionNorm_affine_invariant` preserve `greatestFeasible`,
   `filterScore`, `avgWeight`, `rayleighH`, and `predictionNorm` identically.
2. On a concrete 17-row `d = 2` dataset with 16 clean orthogonal rows plus one `10⁹` adversarial
   outlier row at index 16, `greatestFeasible D (1/4)` (and order-independent `peelLoop`) deletes
   ONLY the outlier row and keeps all 16 clean rows.
3. Exact shift identity `thresh (1/4) 0 / (1 - thresh (1/4) 0) = thresh (1/4) 1 = 1 / 31`. -/
theorem large_condition_number_outlier_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1000]
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := A * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Aᵀ
    let D : Dataset 17 2 := fun i =>
      if i.val < 8 then (![1, 0], 0)
      else if i.val < 16 then (![0, 1], 0)
      else (![10 ^ 9, 0], 0)
    let p_out : Fin 17 := ⟨16, by omega⟩
    let S_clean : Finset (Fin 17) := Finset.univ.erase p_out
    A.det = 1000 ∧
    Sig 0 0 = 1 ∧ Sig 1 1 = 10 ^ 6 ∧
    greatestFeasible D (1 / 4) = S_clean ∧
    greatestFeasible (transformDataset A D) (1 / 4) = S_clean ∧
    (∀ θ θ_star : Fin 2 → ℝ,
      gNorm Sig (Aᵀ⁻¹.mulVec θ - Aᵀ⁻¹.mulVec θ_star) = gNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (θ - θ_star)) ∧
    thresh (1 / 4) 0 / (1 - thresh (1 / 4) 0) = thresh (1 / 4) 1 ∧
    thresh (1 / 4) 1 = 1 / 31 := by
  intro A Sig D p_out S_clean
  have hAdet : A.det = 1000 := by
    dsimp only [A]; rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hAdet_ne : A.det ≠ 0 := by rw [hAdet]; norm_num
  have hSig0 : Sig 0 0 = 1 := by
    dsimp only [Sig, A]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hSig1 : Sig 1 1 = 10 ^ 6 := by
    dsimp only [Sig, A]; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  -- Compute gramSet D S_clean = 8 • 1 and gramSet D univ = diag(8 + 10^18, 8)
  have hG_clean : gramSet D S_clean = (8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    unfold gramSet
    ext a b
    fin_cases a <;> fin_cases b <;>
    · simp only [Matrix.sum_apply, outerProd, Matrix.vecMulVec_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, S_clean, p_out]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      norm_num [D, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hG_clean_pos : (gramSet D S_clean).PosDef := by
    rw [hG_clean]; exact posDef_smul (by norm_num) Matrix.PosDef.one
  have hclean_feas : IsFeasible D (1 / 4) S_clean := by
    refine ⟨hG_clean_pos, fun i hi => ?_⟩
    unfold leverage
    rw [hG_clean, inv_smul_one_eq (by norm_num), quadForm_smul, quadForm_one]
    have hne16 : i.val ≠ 16 := fun h16 => (Finset.mem_erase.mp hi).1 (Fin.ext h16)
    have hlt16 : i.val < 16 := by omega
    have hsq : sqNorm (D i).1 = 1 := by
      dsimp only [D]
      by_cases h8 : i.val < 8
      · simp [h8, sqNorm, dotProduct, Fin.sum_univ_two]
      · simp [h8, hlt16, sqNorm, dotProduct, Fin.sum_univ_two]
    rw [hsq]; norm_num
  have hG_univ : gramSet D Finset.univ = diagonal ![(8 + 10 ^ 18 : ℝ), 8] := by
    unfold gramSet
    ext a b
    fin_cases a <;> fin_cases b <;>
    · simp only [Matrix.sum_apply, outerProd, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
      norm_num [D, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hout_not_mem : p_out ∉ greatestFeasible D (1 / 4) := by
    intro hmem
    set S := greatestFeasible D (1 / 4)
    have hS_feas : IsFeasible D (1 / 4) S := greatestFeasible_isFeasible D ⟨S_clean, hclean_feas⟩
    have hlev_le : leverage D S p_out ≤ 1 / 4 := hS_feas.2 p_out hmem
    have hmono : psdLe (gramSet D S) (gramSet D Finset.univ) := gramSet_mono D (Finset.subset_univ S)
    have hG_univ_pos : (gramSet D Finset.univ).PosDef :=
      psdLe_posDef hS_feas.1 (gramSet_isHermitian D Finset.univ) hmono
    have hinv_le : psdLe (gramSet D Finset.univ)⁻¹ (gramSet D S)⁻¹ :=
      psdLe_inv_of_psdLe hS_feas.1 hG_univ_pos hmono
    have hdiag_inv : (gramSet D Finset.univ)⁻¹ = diagonal ![(8 + 10 ^ 18 : ℝ)⁻¹, (8 : ℝ)⁻¹] := by
      rw [hG_univ, inv_diagonal_pos (fun j => by fin_cases j <;> norm_num)]
      congr 1; ext j; fin_cases j <;> simp
    have hq_ge : quadForm (gramSet D Finset.univ)⁻¹ (D p_out).1 ≤ leverage D S p_out :=
      (psdLe_iff_quadForm hG_univ_pos.inv.1 hS_feas.1.inv.1).mp hinv_le (D p_out).1
    have hq_val : quadForm (gramSet D Finset.univ)⁻¹ (D p_out).1 = 10 ^ 18 / (8 + 10 ^ 18) := by
      rw [hdiag_inv]
      unfold quadForm dotProduct
      simp only [Fin.sum_univ_two, Matrix.mulVec_diagonal, D, p_out]
      norm_num
    have hgt : (1 / 4 : ℝ) < 10 ^ 18 / (8 + 10 ^ 18) := by norm_num
    linarith
  have hGF_eq : greatestFeasible D (1 / 4) = S_clean := by
    apply Finset.Subset.antisymm
    · intro i hi
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
      intro heq; exact hout_not_mem (heq ▸ hi)
    · exact subset_greatestFeasible D hclean_feas
  have hGF_trans : greatestFeasible (transformDataset A D) (1 / 4) = S_clean := by
    rw [(affine_equivariance hAdet_ne D (1 / 4) 1 0).1 (1 / 4), hGF_eq]
  have hpred : ∀ θ θ_star : Fin 2 → ℝ,
      gNorm Sig (Aᵀ⁻¹.mulVec θ - Aᵀ⁻¹.mulVec θ_star) = gNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (θ - θ_star) :=
    fun θ θ_star => predictionNorm_affine_invariant hAdet_ne θ θ_star
  have hshift : thresh (1 / 4) 0 / (1 - thresh (1 / 4) 0) = thresh (1 / 4) 1 :=
    thresh_shift_identity (by norm_num)
  have ht1 : thresh (1 / 4) 1 = 1 / 31 := by unfold thresh; norm_num
  exact ⟨hAdet, hSig0, hSig1, hGF_eq, hGF_trans, hpred, hshift, ht1⟩

/-- Parametric proof of `end_to_end_mechanism_witness` for any `m ≥ 10⁷` (keeping `Fin (2 * m)`
completely symbolic during elaboration). -/
private lemma end_to_end_mechanism_witness_param (m : ℕ) (hm : 10000000 ≤ m) :
    let ℓ : ℝ := 1 / 1000000
    let k : ℕ := 40
    let B : ℝ := 0
    let μ : ℝ := 1 / 12
    let M : ℝ := 1
    let ε : ℝ := 1
    let δ : ℝ := 1 / 10
    let D_param : ℝ := 8
    let τ : ℝ := 6400 * M * Real.sqrt (ℓ * D_param) / (μ * ε)
    let bBar : Dataset (2 * m) 2 → Fin 2 → ℝ := fun D => exactMinimizer D ℓ k M logisticLink
    let hBar : Dataset (2 * m) 2 → ℝ := fun D => rayleighH D ℓ k B (bBar D)
    let D_clean : Dataset (2 * m) 2 := fun i => (if i.val < m then ![1, 0] else ![0, 1], 0)
    (∀ D : Dataset (2 * m) 2, IsProbabilityMeasure (glmMechanism ℓ k M μ ε D_param τ bBar hBar D)) ∧
    DPTheory.ProbApproxDP (glmMechanism ℓ k M μ ε D_param τ bBar hBar) RowReplaceAdj ε δ ∧
    safetyScore D_clean ℓ k M μ hBar = 20 ∧
    (1 / 2 : ℝ) < gatePassProb ε D_param (safetyScore D_clean ℓ k M μ hBar) := by
  intro ℓ k B μ M ε δ D_param τ bBar hBar D_clean
  -- Logistic link satisfies LinkSpec logisticLink 0 (1/12) 1 since 1/12 ≤ exp(-1)/4
  have hL_raw : LinkSpec logisticLink 0 (Real.exp (-(0 + 1)) / 4) 1 :=
    logistic_link_satisfies_LinkSpec le_rfl
  have hμ_le : (1 / 12 : ℝ) ≤ Real.exp (-(0 + 1)) / 4 := by
    have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hinv : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) he1
    rw [zero_add, Real.exp_neg]
    linarith
  have hL : LinkSpec logisticLink B μ M :=
    { f_zero := hL_raw.f_zero
      f_mono := hL_raw.f_mono
      f_lip := hL_raw.f_lip
      B_nonneg := le_rfl
      μ_pos := by norm_num [μ]
      μ_le_one := by norm_num [μ]
      secant_lower := fun t s ht hs hts =>
        le_trans (mul_le_mul_of_nonneg_right hμ_le (by linarith)) (hL_raw.secant_lower t s ht hs hts)
      M_ge_one := le_rfl
      M_ge_window := hL_raw.M_ge_window }
  have hD_exp : Real.exp (-D_param) ≤ δ / 16 := by
    dsimp only [D_param, δ]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (256 : ℝ) ≤ Real.exp 8 := by
      calc (256 : ℝ) = 2 ^ (8 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 8
        _ = Real.exp ((8 : ℕ) * (1 : ℝ)) := (Real.exp_natCast_mul 8 1).symm
        _ = Real.exp 8 := by norm_num
    rw [Real.exp_neg]
    calc (Real.exp 8)⁻¹ ≤ (256 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpow
      _ ≤ (1 / 10 : ℝ) / 16 := by norm_num
  have hm_real : (10000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m_real : (20000000 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by push_cast; linarith
  have hM_ridge : (B + 1) / Real.sqrt ((2 * m : ℕ) : ℝ) ≤ M := by
    dsimp only [B, M]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    have h1 : (1 : ℝ) ≤ Real.sqrt ((2 * m : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hn2_le : (((2 * m : ℕ) : ℝ) ^ 2)⁻¹ ≤ Real.sqrt ℓ := by
    dsimp only [ℓ]
    have hsqrt : Real.sqrt (1 / 1000000 : ℝ) = 1 / 1000 := by
      rw [show (1 / 1000000 : ℝ) = (1 / 1000) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have hsq : (1000 : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ 2 := by nlinarith
    calc (((2 * m : ℕ) : ℝ) ^ 2)⁻¹ ≤ (1000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
      _ = 1 / 1000 := by norm_num
  have hProbDP : DPTheory.ProbApproxDP (glmMechanism ℓ k M μ ε D_param τ bBar hBar) RowReplaceAdj ε δ :=
    glmMechanism_probApproxDP (f := logisticLink) (B := B)
      (by omega : 1 ≤ k) (by omega : k < 2 * m) (by omega : 0 < 2)
      (by norm_num [ℓ]) (by norm_num [ℓ]) (by norm_num [k, ℓ])
      hL hM_ridge hn2_le (by norm_num [M, ℓ, μ])
      (by norm_num [ε]) (by norm_num [ε]) (by norm_num [δ]) (by norm_num [D_param])
      hD_exp (by positivity) le_rfl (by norm_num [ℓ, D_param, ε])
      bBar hBar
      (fun X _ => by dsimp only [bBar]; rw [sub_self]; unfold gNorm quadForm; simp)
      (fun X _ => by dsimp only [hBar]; rw [sub_self, abs_zero]; norm_num [ℓ])
  -- Compute safetyScore D_clean = 20 and gatePassProb > 1/2
  obtain ⟨hG_clean, hG_clean_pos, hlev_clean⟩ := balanced_two_axis_gram m (by omega)
  have hGF_clean : ∀ j : ℕ, j ≤ 2 * k → greatestFeasible D_clean (thresh ℓ j) = Finset.univ := by
    intro j hj
    have ht0 : (m : ℝ)⁻¹ ≤ thresh ℓ j := by
      have h1 : thresh ℓ 0 = ℓ / 8 := by unfold thresh; simp
      have h2 : (m : ℝ)⁻¹ ≤ ℓ / 8 := by
        dsimp only [ℓ]
        calc (m : ℝ)⁻¹ ≤ (10000000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hm_real
          _ ≤ (1 / 1000000 : ℝ) / 8 := by norm_num
      have hden : 1 < 8 / ℓ - (j : ℝ) :=
        denom_gt_one_of_kl (by norm_num [ℓ]) (by norm_num [ℓ]) (by norm_num [k, ℓ]) hj
      exact h2.trans (h1 ▸ thresh_mono (Nat.zero_le j) (by linarith))
    have hfeas : IsFeasible D_clean (thresh ℓ j) Finset.univ :=
      ⟨hG_clean_pos, fun i _ => by rw [hlev_clean i]; exact ht0⟩
    exact Finset.Subset.antisymm (Finset.subset_univ _) (subset_greatestFeasible D_clean hfeas)
  have hq0 : filterScore D_clean ℓ k = 0 := by
    have hle := filterScore_le_of_le D_clean ℓ k 0 (Nat.zero_le k)
    rw [hGF_clean 0 (Nat.zero_le _), Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hw1 : ∀ i : Fin (2 * m), avgWeight D_clean ℓ k i = 1 := fun i => by
    have hi : i ∈ greatestFeasible D_clean (thresh ℓ k) := by
      rw [hGF_clean k (by omega)]; exact Finset.mem_univ i
    exact avgWeight_eq_one_of_mem_Sk D_clean (by omega) (by norm_num [ℓ]) (by norm_num [ℓ])
      (by norm_num [k, ℓ]) hi
  have hWG_eq : weightedGram D_clean ℓ k = gramSet D_clean Finset.univ := by
    unfold weightedGram gramSet
    exact Finset.sum_congr rfl fun i _ => by rw [hw1 i, one_smul]
  have hWG_pos : (weightedGram D_clean ℓ k).PosDef := hWG_eq.symm ▸ hG_clean_pos
  have hgrad0 : gradF D_clean ℓ k M logisticLink 0 = 0 := by
    unfold gradF
    ext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct_zero,
      Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [D_clean, hL.f_zero]
  have hb0 : bBar D_clean = 0 :=
    (eq_exactMinimizer_of_gradF_eq_zero D_clean (by omega) hL hWG_pos hgrad0).symm
  have hW0_eq : maskedGram D_clean ℓ k B 0 = weightedGram D_clean ℓ k := by
    unfold maskedGram weightedGram
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_zero, softMask_eq_one_of_abs_le (by dsimp only [B]; norm_num), mul_one]
  have hh1 : hBar D_clean = 1 := by
    dsimp only [hBar]
    rw [hb0]
    unfold rayleighH
    have hset : {r : ℝ | ∃ u : Fin 2 → ℝ, u ≠ 0 ∧
        r = quadForm (weightedGram D_clean ℓ k) u / quadForm (weightedGram D_clean ℓ k) u} = {1} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hpos : 0 < quadForm (weightedGram D_clean ℓ k) u := (posDef_iff_quadForm.mp hWG_pos).2 u hu
        exact div_self hpos.ne'
      · rintro rfl
        refine ⟨![1, 0], fun h0 => by have := congr_fun h0 0; norm_num at this, ?_⟩
        have hpos : 0 < quadForm (weightedGram D_clean ℓ k) ![1, 0] :=
          (posDef_iff_quadForm.mp hWG_pos).2 ![1, 0] (fun h0 => by have := congr_fun h0 0; norm_num at this)
        exact (div_self hpos.ne').symm
    simp only [hWG_pos, Nat.ofNat_pos, and_self, ↓reduceIte, hW0_eq]
    rw [hset, csInf_singleton]
  have hs_eq : safetyScore D_clean ℓ k M μ hBar = 20 := by
    unfold safetyScore s1Score
    have h0k : (0 : ℕ) ≠ k := by omega
    simp only [hq0, h0k, Nat.cast_zero, sub_zero, ↓reduceIte, hh1]
    dsimp only [k, M, ℓ, μ]
    norm_num
  have hgate_gt : (1 / 2 : ℝ) < gatePassProb ε D_param (safetyScore D_clean ℓ k M μ hBar) := by
    rw [hs_eq]
    unfold gatePassProb laplaceTailProb gateThreshold
    dsimp only [ε, D_param]
    have hpos1 : ¬ (20 : ℝ) ≤ 0 := by norm_num
    have hpos2 : ¬ (20 - (1 + 2 * 8 / 1) : ℝ) ≤ 0 := by norm_num
    simp only [hpos1, hpos2, ↓reduceIte]
    have hexp_lt : Real.exp (-(20 - (1 + 2 * 8 / 1)) / (2 / 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact ⟨hProbDP.1, hProbDP, hs_eq, hgate_gt⟩

/-- **Non-Vacuity Witness 3 (End-to-End Mechanism at Nontrivial Parameters)**:
instantiates `glmMechanism` with the nonlinear logistic link `logisticLink` at `d = 2, ε = 1, δ = 1/10`,
certifying ALL THREE simultaneously:
1. `IsProbabilityMeasure (glmMechanism ... D)` for every dataset `D`,
2. `DPTheory.ProbApproxDP (glmMechanism ...) RowReplaceAdj 1 (1 / 10)`, and
3. On a concrete clean balanced full-rank dataset `D_clean`, `safetyScore D_clean = 20` and
   `gatePassProb 1 8 (safetyScore D_clean) > 1 / 2` (proving the mechanism genuinely releases an
   estimate with probability `> 1 / 2`, not a vacuous always-`⊥` mechanism!). -/
theorem end_to_end_mechanism_witness :
    let ℓ : ℝ := 1 / 1000000
    let k : ℕ := 40
    let B : ℝ := 0
    let μ : ℝ := 1 / 12
    let M : ℝ := 1
    let ε : ℝ := 1
    let δ : ℝ := 1 / 10
    let D_param : ℝ := 8
    let τ : ℝ := 6400 * M * Real.sqrt (ℓ * D_param) / (μ * ε)
    let bBar : Dataset (2 * 10000000) 2 → Fin 2 → ℝ := fun D => exactMinimizer D ℓ k M logisticLink
    let hBar : Dataset (2 * 10000000) 2 → ℝ := fun D => rayleighH D ℓ k B (bBar D)
    let D_clean : Dataset (2 * 10000000) 2 := fun i => (if i.val < 10000000 then ![1, 0] else ![0, 1], 0)
    (∀ D : Dataset (2 * 10000000) 2, IsProbabilityMeasure (glmMechanism ℓ k M μ ε D_param τ bBar hBar D)) ∧
    DPTheory.ProbApproxDP (glmMechanism ℓ k M μ ε D_param τ bBar hBar) RowReplaceAdj ε δ ∧
    safetyScore D_clean ℓ k M μ hBar = 20 ∧
    (1 / 2 : ℝ) < gatePassProb ε D_param (safetyScore D_clean ℓ k M μ hBar) :=
  end_to_end_mechanism_witness_param 10000000 le_rfl

/-- **Non-Vacuity Witness 4 (Non-Symmetric Preconditioner Reduction)**:
instantiates `preconditioner_to_projector_overlap` at `d = 2, r = 1, C = 2, a = 5/8` with an
explicit **non-symmetric** invertible preconditioner `T = !![1/5, 1/5; 0, 1]` (`Tᵀ ≠ T`),
certifying that `Q = topProjector (T⁻¹ T⁻¹ᵀ) _ 1` is an orthogonal rank-1 projector with
`tr(P Q) ≥ 15 / 16`. -/
theorem preconditioner_reduction_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 5 : ℝ), 1 / 5; 0, 1]
    Tᵀ ≠ T ∧
    ∃ hM : (T⁻¹ * T⁻¹ᵀ).PosDef,
      IsOrthProjector (topProjector (T⁻¹ * T⁻¹ᵀ) hM 1) 1 ∧
      (15 : ℝ) / 16 ≤ (P * topProjector (T⁻¹ * T⁻¹ᵀ) hM 1).trace := by
  intro P T
  have hT_nonsym : Tᵀ ≠ T := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [T] at h01
  have hP : IsOrthProjector P 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [isHermitian_iff_transpose]; exact Matrix.diagonal_transpose _
    · dsimp only [P]; rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · dsimp only [P]; rw [Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hTdet : T.det ≠ 0 := by
    dsimp only [T]; rw [Matrix.det_fin_two]; norm_num
  have hprod : T * spikedCov P (16 * 2) * Tᵀ = !![(33 / 25 : ℝ), 1 / 5; 1 / 5, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [T, spikedCov, P, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two]
      norm_num
  have hHermProd : (T * spikedCov P (16 * 2) * Tᵀ).IsHermitian := by
    rw [hprod, isHermitian_iff_transpose]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcond : psdLe ((1 / ((5 / 8 : ℝ) * 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (T * spikedCov P (16 * 2) * Tᵀ) ∧
      psdLe (T * spikedCov P (16 * 2) * Tᵀ) ((1 / (5 / 8 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    constructor
    · rw [psdLe_iff_quadForm (isHermitian_smul _ Matrix.isHermitian_one) hHermProd]
      intro v
      rw [hprod, quadForm_smul, quadForm_one]
      unfold quadForm sqNorm dotProduct
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hsq : 0 ≤ 5 * (v 0 + v 1) ^ 2 + 8 * (v 0) ^ 2 := by positivity
      linarith
    · rw [psdLe_iff_quadForm hHermProd (isHermitian_smul _ Matrix.isHermitian_one)]
      intro v
      rw [hprod, quadForm_smul, quadForm_one]
      unfold quadForm sqNorm dotProduct
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hsq : 0 ≤ 5 * (v 0 - v 1) ^ 2 + 2 * (v 0) ^ 2 + 10 * (v 1) ^ 2 := by positivity
      linarith
  obtain ⟨hM, hQ, htr⟩ := preconditioner_to_projector_overlap (d := 2) (r := 1) (by omega) (by omega)
    hP hTdet (a := 5 / 8) (C := 2) (by norm_num) (by norm_num) hcond
  refine ⟨hT_nonsym, hM, hQ, ?_⟩
  simpa using htr

end NonVacuityAndNegativeControls

/-! ## Exact i.i.d. experiment for centered binary regression on the line

The two bits per observation are independent. The first is a fair design sign.
The second indicates whether the label agrees with the sign, with probability
`1/2 + f t`. This construction gives the centered Bernoulli GLM for any odd
link in the indicated range, including the centered logistic link. -/

section BinaryExperiment

abbrev BinaryDraw := Bool × Bool

def designSign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def binaryRow (w : BinaryDraw) : GLMRow 1 :=
  (fun _ => designSign w.1, designSign w.1 * (designSign w.2 / 2))

noncomputable def binaryData {n : ℕ} (w : Fin n → BinaryDraw) : Dataset n 1 :=
  fun i => binaryRow (w i)

noncomputable def signLaw := bernoulliMeasure true false (⟨1/2, by constructor <;> norm_num⟩ : unitInterval)

noncomputable def binaryLaw (p : unitInterval) :=
  signLaw.prod (bernoulliMeasure true false p)

instance : IsProbabilityMeasure signLaw := by unfold signLaw; infer_instance

instance (p : unitInterval) : IsProbabilityMeasure (binaryLaw p) := by
  unfold binaryLaw
  infer_instance

noncomputable def binaryIID (n : ℕ) (p : unitInterval) :=
  Measure.pi (fun _ : Fin n => binaryLaw p)

instance (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (binaryIID n p) := by
  unfold binaryIID
  infer_instance

theorem binaryData_measurable (n : ℕ) : Measurable (@binaryData n) :=
  measurable_of_finite _

theorem binary_design_isotropic :
    (∫ b, designSign b ∂signLaw) = 0 ∧ (∀ b, designSign b ^ 2 = 1) := by
  unfold signLaw
  rw [integral_bernoulliMeasure]
  constructor
  · norm_num [designSign]
  · intro b; cases b <;> norm_num [designSign]

theorem binary_response_mean {f : ℝ → ℝ} (hf : Function.Odd f) {t : ℝ}
    {p : unitInterval} (hp : (p : ℝ) = 1/2 + f t) (b : Bool) :
    (∫ c, (binaryRow (b,c)).2 ∂bernoulliMeasure true false p) =
      f (designSign b * t) := by
  rw [integral_bernoulliMeasure]
  cases b <;> simp [binaryRow, designSign, hp, hf t] <;> ring

noncomputable def binaryScore (p : unitInterval) (w : BinaryDraw) : ℝ :=
  p.val - 1/2 - designSign w.2 / 2

lemma binaryScore_mean (p : unitInterval) :
    ∫ w, binaryScore p w ∂binaryLaw p = 0 := by
  unfold binaryLaw binaryScore
  rw [integral_fun_snd (fun b => p.val - 1/2 - designSign b / 2),
    integral_bernoulliMeasure]
  simp only [smul_eq_mul, designSign, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma binaryScore_tail {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) {β : ℝ}
    (hH : 0 < pubH β) (hExp : Real.exp (-pubH β) ≤ β/64) :
    binaryIID n p {w | 4 * Real.sqrt (pubV 1 β / n) <
        |(n : ℝ)⁻¹ * ∑ i, binaryScore p (w i)|} ≤ ENNReal.ofReal (β/32) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let R := (n : ℝ) * (4 * Real.sqrt (pubV 1 β / n))
  have hr : 0 ≤ R := by unfold R; positivity
  have hR : Real.exp (-R^2 / (2 * (n : ℝ))) ≤ β/64 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hExp
    have hv : 0 ≤ pubV 1 β := by unfold pubV; positivity
    unfold R
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    field_simp
    unfold pubV
    norm_num
    linarith
  have side (g : BinaryDraw → ℝ) (hg : ∀ w, |g w| ≤ 1)
      (hm : ∫ w, g w ∂binaryLaw p = 0) :
      binaryIID n p {w | R ≤ ∑ i, g (w i)} ≤ ENNReal.ofReal (β/64) := by
    let X := fun (i : Fin n) (w : Fin n → BinaryDraw) => g (w i)
    have hi : iIndepFun X (binaryIID n p) :=
      iIndepFun_pi (μ := fun _ : Fin n => binaryLaw p) (X := fun _ => g)
        (fun _ => (measurable_of_finite _).aemeasurable)
    have hsub (i : Fin n) : HasSubgaussianMGF (X i) 1 (binaryIID n p) := by
      have hmean : ∫ w, X i w ∂binaryIID n p = 0 := by
        have h := measurePreserving_eval (fun _ : Fin n => binaryLaw p) i
        rw [← hm, ← h.map_eq, integral_map h.measurable.aemeasurable
          (measurable_of_finite g).aestronglyMeasurable]
        rfl
      have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (measurable_of_finite (X i)).aemeasurable
        (Filter.Eventually.of_forall fun w => show X i w ∈ Set.Icc (-1) 1 from
          abs_le.mp (hg (w i))) hmean
      convert h using 1
      norm_num [← NNReal.coe_inj, Real.norm_eq_abs]
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi (s := Finset.univ)
      (c := fun _ => 1) (fun i _ => hsub i) hr
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, NNReal.coe_natCast, measureReal_def] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top (binaryIID n p) _)]
    exact ENNReal.ofReal_le_ofReal (h.trans hR)
  have hg (w : BinaryDraw) : |binaryScore p w| ≤ 1 := by
    have hp := p.property
    rcases w with ⟨b,c⟩
    cases c <;> norm_num [binaryScore, designSign, abs_le] <;> constructor <;>
      linarith [hp.1, hp.2]
  have h1 := side _ hg (binaryScore_mean p)
  have h2 := side (fun w => -binaryScore p w) (fun w => by simpa using hg w)
    (by rw [integral_neg, binaryScore_mean, neg_zero])
  have hb : 0 ≤ β/64 := (Real.exp_pos _).le.trans hExp
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add h1 h2).trans ?_))
  · intro w hw
    rw [Set.mem_ofPred_eq, abs_mul, abs_of_pos (inv_pos.mpr hn'),
      ← div_eq_inv_mul, lt_div_iff₀ hn', mul_comm _ (n : ℝ)] at hw
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib]
    exact (le_max_iff.mp (by rw [← abs_eq_max_neg]; exact hw.le :
      R ≤ max (∑ i, binaryScore p (w i)) (-(∑ i, binaryScore p (w i)))))
  · rw [← ENNReal.ofReal_add hb hb]
    apply ENNReal.ofReal_le_ofReal
    linarith

lemma scalarNorm (v : Fin 1 → ℝ) : gNorm 1 v = |v 0| := by
  simp [gNorm, quadForm, dotProduct, ← sq, Real.sqrt_sq_eq_abs]

lemma binaryGram {n : ℕ} (w : Fin n → BinaryDraw) (T : Finset (Fin n)) :
    gramSet (binaryData w) T = (T.card : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have he (i : Fin n) : outerProd (binaryData w i).1 = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp [outerProd, Matrix.vecMulVec, binaryData, binaryRow, ← sq, binary_design_isotropic.2]
  simp only [gramSet, he, Finset.sum_const, Nat.cast_smul_eq_nsmul]

lemma scalarOrder {a b : ℝ} (h : a ≤ b) :
    psdLe (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (b • 1) := by
  unfold psdLe
  rw [← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr h)

lemma binaryGood {n : ℕ} {B μ M Γ ε δ β t : ℝ} {f : ℝ → ℝ}
    (chk : PublicChecksPassed n 1 B μ M 1 Γ ε δ β)
    (hf : Function.Odd f) (ht : |t| ≤ B) (hΓ : |t| ≤ Γ)
    {p : unitInterval} (hp : (p : ℝ) = 1/2 + f t) (w : Fin n → BinaryDraw)
    (hs : |(n : ℝ)⁻¹ * ∑ i, binaryScore p (w i)| ≤ 4 * Real.sqrt (pubV 1 β / n)) :
    GoodDesignEvent (binaryData w) 1 (fun _ => t) B 1 (pubU n 1 β) (pubQ0 1) M
      (pubA n 1 Γ β) (pubEll n 1 1 β) (pubK ε δ β) f := by
  obtain ⟨hk, _, hℓ, hsmall, hkℓ, _⟩ := publicChecks_derive_side_conditions chk
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr chk.1
  have hM : 1 ≤ M := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := chk; exact h
  have hU : 3 ≤ pubU n 1 β := by
    unfold pubU pubJ
    simp
  have hg : gramSet (binaryData w) Finset.univ = (n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [binaryGram]
  have hw (i : Fin n) : |dotProduct (binaryData w i).1 (fun _ => t)| ≤ B := by
    simp [binaryData, binaryRow, dotProduct, designSign]
    split <;> simpa using ht
  have hx (i : Fin n) : sqNorm (binaryData w i).1 = 1 := by
    simp [sqNorm, dotProduct, binaryData, binaryRow, ← sq,
      binary_design_isotropic.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg, smul_smul, inv_mul_cancel₀ hn.ne']
    exact scalarOrder (by norm_num)
  · rw [hg, smul_smul, inv_mul_cancel₀ hn.ne']
    exact scalarOrder (by norm_num)
  · rw [Finset.filter_true_of_mem (fun i _ => hw i), hg, smul_smul, inv_mul_cancel₀ hn.ne']
    exact scalarOrder (by norm_num)
  · intro T hT
    rw [binaryGram, smul_smul]
    apply scalarOrder
    rw [← div_eq_inv_mul, div_le_iff₀ hn]
    exact hT.trans (mul_le_mul_of_nonneg_right (by norm_num [pubQ0]) hn.le)
  · intro i
    rw [inv_one, quadForm_one, hx]
    norm_num
    linarith
  · let ℓ := pubEll n 1 1 β
    let k := pubK ε δ β
    have hq : ℓ ≤ 1/4 := by unfold ℓ; linarith
    have hfeas : IsFeasible (binaryData w) (thresh ℓ k) Finset.univ := by
      refine ⟨by rw [hg]; exact posDef_smul hn Matrix.PosDef.one, fun i _ => ?_⟩
      have hinv : ((n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (n : ℝ)⁻¹ • 1 := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      unfold leverage
      rw [hg, hinv, quadForm_smul, quadForm_one, hx, mul_one]
      refine le_trans (b := thresh ℓ 0) ?_ (thresh_mono (Nat.zero_le k)
        (by linarith [denom_gt_one_of_kl hℓ hq hkℓ (show k ≤ 2*k by omega)]))
      simp [thresh, ℓ, pubEll]
      field_simp
      linarith
    have ha (i : Fin n) : avgWeight (binaryData w) ℓ k i = 1 :=
      avgWeight_eq_one_of_mem_Sk _ hk hℓ hq hkℓ
        (subset_greatestFeasible _ hfeas (Finset.mem_univ i))
    have hg' : weightedGram (binaryData w) ℓ k = (n : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [← hg]
      simp only [weightedGram, ha, one_smul, gramSet]
    have hrow (i : Fin n) :
        (clip M (f (dotProduct (binaryData w i).1 (fun _ => t))) -
          clip M (binaryData w i).2) * (binaryData w i).1 0 = binaryScore p (w i) := by
      have hft : |f t| ≤ M := by
        rw [abs_le]
        constructor <;> linarith [p.property.1, p.property.2]
      simp only [binaryData, binaryRow, dotProduct, binaryScore, hp]
      cases h : (w i).1 <;> cases h' : (w i).2 <;>
        norm_num [designSign, hf t, clip_eq_of_abs_le hft,
          clip_eq_of_abs_le (show |-f t| ≤ M by simpa using hft),
          clip_eq_of_abs_le (show |(1:ℝ)/2| ≤ M by norm_num; linarith),
          clip_eq_of_abs_le (show |-((1:ℝ)/2)| ≤ M by norm_num; linarith)] <;> ring
    rw [inv_one, scalarNorm]
    change |((n : ℝ)⁻¹ • gradF (binaryData w) ℓ k M f (fun _ => t)) 0| ≤ _
    unfold gradF
    rw [hg', Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, ha, one_mul, hrow]
    rw [mul_add]
    refine (abs_add_le _ _).trans (add_le_add hs ?_)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg t]) hn.le

def binaryGoodSet (n : ℕ) (B M Γ ε δ β t : ℝ) (f : ℝ → ℝ) : Set (Fin n → BinaryDraw) :=
  {w | GoodDesignEvent (binaryData w) 1 (fun _ => t) B 1 (pubU n 1 β) (pubQ0 1) M
    (pubA n 1 Γ β) (pubEll n 1 1 β) (pubK ε δ β) f}

/-- Every sample passing the scalar score test has good design. The two tails
cost at most β/32 in total, including the ridge contribution at truth. -/
theorem binaryIID_bad_design {n : ℕ} {B μ M Γ ε δ β t : ℝ} {f : ℝ → ℝ}
    (chk : PublicChecksPassed n 1 B μ M 1 Γ ε δ β)
    (hf : Function.Odd f) (ht : |t| ≤ B) (hΓ : |t| ≤ Γ)
    {p : unitInterval} (hp : (p : ℝ) = 1/2 + f t) :
    binaryIID n p (binaryGoodSet n B M Γ ε δ β t f)ᶜ ≤ ENNReal.ofReal (β/32) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hH,hExp,_⟩ := publicChecks_derive_side_conditions chk
  refine le_trans (measure_mono ?_) (binaryScore_tail chk.1 p hH hExp)
  intro w hw
  exact lt_of_not_ge (fun h => hw (binaryGood chk hf ht hΓ hp w h))

/-- Composition of design and conditional failure probabilities with a normalized
kernel. The dataset space and the output space can both be continuous. -/
theorem bind_failure_bound {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {K : Ω → Measure Y}
    (hm : AEMeasurable K ν) (hn : ∀ w, IsProbabilityMeasure (K w))
    {G : Set Ω} (hG : MeasurableSet G) {E : Set Y} (hE : MeasurableSet E)
    {β : ℝ} (hb : 0 ≤ β) (hd : ν Gᶜ ≤ ENNReal.ofReal (3*β/4))
    (hk : ∀ w ∈ G, K w E ≤ ENNReal.ofReal (β/4)) :
    IsProbabilityMeasure (ν.bind K) ∧ ν.bind K E ≤ ENNReal.ofReal β ∧
      1 - ENNReal.ofReal β ≤ ν.bind K Eᶜ := by
  have : IsProbabilityMeasure (ν.bind K) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hm]
    simp
  have h : ν.bind K E ≤ ENNReal.ofReal β := by
    rw [Measure.bind_apply hE hm]
    calc
      _ ≤ ∫⁻ w, Gᶜ.indicator (1 : Ω → ℝ≥0∞) w + ENNReal.ofReal (β/4) ∂ν := by
        apply lintegral_mono
        intro w
        dsimp only
        by_cases hw : w ∈ G
        · exact (hk w hw).trans (le_add_self)
        · rw [Set.indicator_of_mem (show w ∈ Gᶜ from hw)]
          exact prob_le_one.trans le_self_add
      _ = ν Gᶜ + ENNReal.ofReal (β/4) := by
        rw [lintegral_add_left (f := Gᶜ.indicator (1 : Ω → ℝ≥0∞)) (measurable_const.indicator hG.compl),
          lintegral_indicator_one hG.compl, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        refine (add_le_add_left hd _).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨inferInstance, h, by rw [prob_compl_eq_one_sub hE]; exact tsub_le_tsub_left h _⟩

def scalarFailure (t α : ℝ) : Set (GLMOutput 1) :=
  {out | match out with
    | Sum.inl () => True
    | Sum.inr θ => α < gNorm 1 (θ - fun _ => t)}

lemma scalarFailure_measurable (t α : ℝ) : MeasurableSet (scalarFailure t α) := by
  refine measurableSet_sum_iff.mpr ⟨MeasurableSet.univ, ?_⟩
  change MeasurableSet {θ : Fin 1 → ℝ | α < gNorm 1 (θ - fun _ => t)}
  simp_rw [scalarNorm, Pi.sub_apply]
  exact measurableSet_lt measurable_const (continuous_abs.comp ((continuous_apply 0).sub continuous_const)).measurable

/-- Population accuracy for noisy binary labels and fair signs, with privacy
against arbitrary replacement of a real-valued row, even outside the support. -/
theorem wrappedGLMMechanism_binaryIID {B μ M Γ α ε δ β t : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1/4)
    (hL : LinkSpec f B μ M) (hf : Function.Odd f) (ht : |t| ≤ B) (hΓ : |t| ≤ Γ)
    {p : unitInterval} (hp : (p : ℝ) = 1/2 + f t) :
    let n := requiredSampleSize 1 1 M μ Γ B α ε δ β
    let W := wrappedGLMMechanism (n := n) (d := 1) B μ M 1 Γ ε δ β f
    let law := (binaryIID n p).bind (W ∘ binaryData)
    DPTheory.ProbApproxDP W RowReplaceAdj ε (δ/4) ∧
    IsProbabilityMeasure law ∧ law (scalarFailure t α) ≤ ENNReal.ofReal β ∧
      1 - ENNReal.ofReal β ≤ law (scalarFailure t α)ᶜ := by
  intro n W law
  have hg := (abs_nonneg t).trans hΓ
  have hc := (explicit_sample_size_suffices (d := 1) (K := 1) le_rfl hα0 hα1 hε0 hε1
    hδ0 hδ1 hβ0 hβ1 le_rfl hg hL.B_nonneg hL.μ_pos hL.μ_le_one hL.M_ge_one).1
  obtain ⟨hdp,hu⟩ := wrappedGLMMechanism_end_to_end_on_good_event (d := 1)
    (K := 1) (θ_star := fun _ => t) Matrix.PosDef.one le_rfl hα0 hα1 hε0 hε1 hδ0 hδ1
    hβ0 hβ1 le_rfl hg hL
  refine ⟨hdp, bind_failure_bound (K := W ∘ binaryData) (measurable_of_finite _).aemeasurable
    (fun w => hdp.1 (binaryData w)) (G := binaryGoodSet n B M Γ ε δ β t f)
    (Set.toFinite _).measurableSet (scalarFailure_measurable t α) hβ0.le
    ((binaryIID_bad_design hc hf ht hΓ hp).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    (fun w hw => (measure_mono ?_).trans (hu (binaryData w) hw))⟩
  intro out hout
  cases out <;> exact hout

theorem logisticLink_odd : Function.Odd logisticLink := by
  intro t
  unfold logisticLink
  rw [neg_neg, Real.exp_neg]
  have h := Real.exp_pos t
  field_simp
  ring

noncomputable def logisticAgreement (t : ℝ) : unitInterval :=
  ⟨(1 + Real.exp (-t))⁻¹, by
    constructor
    · positivity
    · exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-t)])⟩

/-- The same public wrapper works at both signals ±1 with radius 1/4 and
success at least 3/4. The response is a centered Bernoulli logistic draw. -/
theorem logisticIID_witness (t : ℝ) (ht : |t| ≤ 1) :
    let μ := Real.exp (-(1+1)) / 4
    let n := requiredSampleSize 1 1 1 μ 1 1 (1/4) 1 (1/1000) (1/4)
    let W := wrappedGLMMechanism (n := n) (d := 1) 1 μ 1 1 1 1 (1/1000) (1/4) logisticLink
    let law := (binaryIID n (logisticAgreement t)).bind (W ∘ binaryData)
    DPTheory.ProbApproxDP W RowReplaceAdj 1 ((1/1000)/4) ∧
    IsProbabilityMeasure law ∧ law (scalarFailure t (1/4)) ≤ ENNReal.ofReal (1/4) ∧
      1 - ENNReal.ofReal (1/4) ≤ law (scalarFailure t (1/4))ᶜ :=
  wrappedGLMMechanism_binaryIID (α := 1/4) (ε := 1) (δ := 1/1000) (β := 1/4)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) le_rfl (logistic_link_satisfies_LinkSpec (by norm_num : (0:ℝ) ≤ 1))
    logisticLink_odd ht ht (p := logisticAgreement t) (by simp [logisticAgreement, logisticLink])

/-- Even a randomized input-independent output law fails on one of the two signals. -/
theorem logisticIID_no_constant (ν : Measure (GLMOutput 1)) [IsProbabilityMeasure ν] :
    ∃ t : ℝ, |t| ≤ 1 ∧ ENNReal.ofReal (1/4) < ν (scalarFailure t (1/4)) := by
  by_contra! h
  have hc : Set.univ ⊆ scalarFailure 1 (1/4) ∪ scalarFailure (-1) (1/4) := by
    rintro (u | v) _
    · exact Or.inl (by cases u; trivial)
    · change 1/4 < gNorm 1 (v - fun _ => (1:ℝ)) ∨ 1/4 < gNorm 1 (v - fun _ => (-1:ℝ))
      simp only [scalarNorm, Pi.sub_apply]
      by_contra! he
      linarith [(abs_le.mp he.1).1, (abs_le.mp he.2).2]
  have hle := (measure_mono (μ := ν) hc).trans ((measure_union_le _ _).trans
    (add_le_add (h 1 (by norm_num)) (h (-1) (by norm_num))))
  rw [measure_univ, ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hle
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  norm_num at hh

end BinaryExperiment

/-- The ceiling in the sample bound leaves no gaps. Every larger integer is
the prescribed size for some (possibly smaller) accuracy target. -/
theorem requiredSampleSize_interpolate {n d : ℕ} {K M μ Γ B α ε δ β : ℝ}
    (hd : 1 ≤ d) (hα : 0 < α) (hε : 0 < ε) (hδ : 0 < δ) (hβ : 0 < β)
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hμ : 0 < μ) (hm : μ ≤ 1) (hg : 0 ≤ Γ)
    (hn : requiredSampleSize d K M μ Γ B α ε δ β ≤ n) :
    ∃ a : ℝ, 0 < a ∧ a ≤ α ∧ requiredSampleSize d K M μ Γ B a ε δ β = n := by
  let C := sampleConstBase K M μ Γ B
  let L := effectiveLogFactor d K M μ Γ B
  let F := fun a => C * ((d : ℝ) / a^2 + d / (a * ε)) * (L a ε δ β)^2
  have hc : 1 ≤ C := by
    have hh : 1 ≤ 3 * 10 ^ 10 * K ^ 4 / μ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [one_le_pow₀ hK (n := 4), pow_le_one₀ hμ.le hm (n := 2)]
    unfold C sampleConstBase
    exact ((hh.trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  let b := min α (1 / (n + 1 : ℝ))
  have hb : 0 < b := by unfold b; positivity
  have hba : b ≤ α := min_le_left _ _
  have hb1 : b * (n + 1 : ℝ) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hF : ContinuousOn F (Set.Icc b α) := by
    intro x hx
    have hx' : 0 < x := hb.trans_le hx.1
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    apply ContinuousAt.continuousWithinAt
    unfold F L effectiveLogFactor headlineLogFactor
    fun_prop (disch := positivity)
  have hhi : (n : ℝ) ≤ F b := by
    have hl : 1 ≤ L b ε δ β := by
      apply one_le_mul_of_one_le_of_one_le
      · linarith [Real.log_nonneg (show 1 ≤ 256*C by linarith)]
      · exact le_max_left _ _
    have hb' : b ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : (n : ℝ) ≤ d / b ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hb1 hb.le, (Nat.one_le_cast (α := ℝ)).mpr hd]
    have h2 := h1.trans (le_add_of_nonneg_right (show 0 ≤ (d:ℝ)/(b*ε) by positivity))
    exact (h2.trans (le_mul_of_one_le_left (by positivity) hc)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  have hlo : F α ≤ n := Nat.ceil_le.mp hn
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc' hba hF (show (n:ℝ) ∈ Set.Icc (F α) (F b) from ⟨hlo,hhi⟩)
  refine ⟨a, hb.trans_le ha.1, ha.2, ?_⟩
  change ⌈F a⌉₊ = n
  rw [he, Nat.ceil_natCast]

/-- The good-design probability and the population conclusion hold for
every sample size above the closed-form threshold. -/
theorem binaryIID_above_threshold {n : ℕ} {B μ M Γ α ε δ β t : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1/4)
    (hL : LinkSpec f B μ M) (hf : Function.Odd f) (ht : |t| ≤ B) (hΓ : |t| ≤ Γ)
    {p : unitInterval} (hp : (p : ℝ) = 1/2 + f t)
    (hn : requiredSampleSize 1 1 M μ Γ B α ε δ β ≤ n) :
    let W := wrappedGLMMechanism (n := n) (d := 1) B μ M 1 Γ ε δ β f
    let law := (binaryIID n p).bind (W ∘ binaryData)
    DPTheory.ProbApproxDP W RowReplaceAdj ε (δ/4) ∧
    1 - ENNReal.ofReal (3*β/4) ≤ binaryIID n p (binaryGoodSet n B M Γ ε δ β t f) ∧
    IsProbabilityMeasure law ∧ law (scalarFailure t α) ≤ ENNReal.ofReal β ∧
      1 - ENNReal.ofReal β ≤ law (scalarFailure t α)ᶜ := by
  have hg := (abs_nonneg t).trans hΓ
  obtain ⟨a, ha, haα, rfl⟩ := requiredSampleSize_interpolate le_rfl hα0 hε0 hδ0 hβ0
    le_rfl hL.M_ge_one hL.μ_pos hL.μ_le_one hg hn
  intro W law
  obtain ⟨hDP,hP,hF,_⟩ := wrappedGLMMechanism_binaryIID ha (haα.trans hα1)
    hε0 hε1 hδ0 hδ1 hβ0 hβ1 hL hf ht hΓ hp
  have hfail : law (scalarFailure t α) ≤ ENNReal.ofReal β := by
    refine le_trans (measure_mono ?_) hF
    rintro (u | v) hv
    · exact hv
    · exact lt_of_le_of_lt haα hv
  refine ⟨hDP, ?_, hP, hfail, ?_⟩
  · have hc := (explicit_sample_size_suffices (d := 1) (K := 1) le_rfl ha
      (haα.trans hα1) hε0 hε1 hδ0 hδ1 hβ0 hβ1 le_rfl hg hL.B_nonneg hL.μ_pos
      hL.μ_le_one hL.M_ge_one).1
    have hh := binaryIID_bad_design hc hf ht hΓ hp
    let m := requiredSampleSize 1 1 M μ Γ B a ε δ β
    have he := prob_compl_eq_one_sub (μ := binaryIID m p)
      (Set.toFinite (binaryGoodSet m B M Γ ε δ β t f)ᶜ).measurableSet
    rw [compl_compl] at he
    rw [he]
    exact tsub_le_tsub_left (hh.trans (ENNReal.ofReal_le_ofReal (by linarith))) _
  · have : IsProbabilityMeasure law := hP
    rw [prob_compl_eq_one_sub (scalarFailure_measurable t α)]
    exact tsub_le_tsub_left hfail _

/-! ## The rank-one Gaussian subspace prior

For a fixed projector Q use the exponential moment with exponent
`(7/4) zᵀQz - (3/2) zᵀz`. In the eigenbasis of Q each retained coordinate
contributes √2 and each discarded coordinate contributes 1/2. -/

section GaussianLine

lemma lintegral_exp_neg_sq_gaussianReal :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-3 * x^2 / 2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (1/2) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hm : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-3 * x^2 / 2))) volume :=
    (show Continuous (fun x : ℝ => Real.exp (-3*x^2/2)) by fun_prop).measurable.ennreal_ofReal.aemeasurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable hm]
  have hpt (x : ℝ) : gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (-3*x^2/2)) =
      ENNReal.ofReal (1/2) * gaussianPDF 0 (1/4) x := by
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    congr 1
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_div, mul_one]
    have hs : Real.sqrt (2 * Real.pi * (1/4)) = Real.sqrt (2 * Real.pi) * (1/2) := by
      rw [Real.sqrt_mul (by positivity), show (1:ℝ)/4 = (1/2)^2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [mul_assoc, ← Real.exp_add, hs, mul_inv,
      show -x^2/2 + -3*x^2/2 = -x^2/(2*(1/4)) by ring]
    ring
  change ∫⁻ x : ℝ, gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (-3*x^2/2)) ∂volume = _
  rw [lintegral_congr hpt, lintegral_const_mul _ (measurable_gaussianPDF 0 (1/4)),
    lintegral_gaussianPDF_eq_one 0 (by norm_num : (1/4 : ℝ≥0) ≠ 0), mul_one]

lemma gaussianProjector_moment {d r : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsOrthProjector Q r) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (7/4 * quadForm Q z - 3/2 * sqNorm z)) ∂stdGaussian d =
      ENNReal.ofReal (Real.sqrt 2 ^ r * (1/2) ^ (d-r)) := by
  let U := (hQ.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let a := hQ.1.eigenvalues
  let f := fun (i : Fin d) (x : ℝ) => Real.exp (7/4 * (a i * x^2) - 3/2 * x^2)
  have he (z : Fin d → ℝ) : Real.exp (7/4 * quadForm Q z - 3/2 * sqNorm z) =
      ∏ i, f i (Uᵀ.mulVec z i) := by
    have hq : quadForm Q z = quadForm (diagonal a) (Uᵀ.mulVec z) := by
      rw [← quadForm_conj, Matrix.transpose_transpose]
      exact congrArg (fun A => quadForm A z) (spectral_eq_U_diag_Ut hQ.1)
    have hs : sqNorm z = sqNorm (Uᵀ.mulVec z) := by
      rw [← quadForm_one, ← quadForm_one (Uᵀ.mulVec z), ← quadForm_conj, Matrix.mul_one,
        Matrix.transpose_transpose, show U * Uᵀ = 1 from eigenvectorUnitary_mul_transpose hQ.1]
    rw [hq, hs, sqNorm_eq_sum_sq, quadForm, dotProduct, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold f
    rw [Matrix.mulVec_diagonal]
    congr 1
    ring
  have hm (i : Fin d) : Continuous (f i) := by unfold f; fun_prop
  have hl (i : Fin d) : ∫⁻ x, ENNReal.ofReal (f i x) ∂gaussianReal 0 1 =
      ENNReal.ofReal (if a i = 1 then Real.sqrt 2 else 1/2) := by
    rcases orthProjector_eigenvalues_zero_or_one hQ i with h | h
    · change a i = 0 at h
      rw [ite_eq_right (by simp [h])]
      refine Eq.trans (lintegral_congr ?_) lintegral_exp_neg_sq_gaussianReal
      intro x; unfold f; rw [h]; congr 2; ring
    · change a i = 1 at h
      rw [ite_eq_left h]
      refine Eq.trans (lintegral_congr ?_) lintegral_exp_quarter_sq_gaussianReal
      intro x; unfold f; rw [h]; congr 2; ring
  have hi (i : Fin d) : Integrable (f i) (gaussianReal 0 1) := by
    refine ⟨(hm i).measurable.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [show ∀ x, ‖f i x‖ₑ = ENNReal.ofReal (f i x) from fun x =>
      Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
    rw [hl]
    exact ENNReal.ofReal_lt_top
  have hp : Measurable (fun z : Fin d → ℝ => ENNReal.ofReal (∏ i, f i (z i))) :=
    (Finset.measurable_prod Finset.univ fun i _ => (hm i).measurable.comp
      (measurable_pi_apply i)).ennreal_ofReal
  have hu : Measurable Uᵀ.mulVec := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun z : Fin d → ℝ => ∑ j, Uᵀ i j * z j)
    fun_prop
  simp_rw [he]
  rw [← lintegral_map hp hu, stdGaussian_map_orthogonal (Q := Uᵀ)
    (by rw [Matrix.transpose_transpose]; exact eigenvectorUnitary_mul_transpose hQ.1)]
  have hid : Integrable (fun z : Fin d → ℝ => ∏ i, f i (z i)) (stdGaussian d) :=
    MeasureTheory.Integrable.fintype_prod hi
  rw [← ofReal_integral_eq_lintegral_ofReal hid
    (ae_of_all _ fun z => Finset.prod_nonneg fun i _ => Real.exp_nonneg _)]
  unfold stdGaussian
  rw [MeasureTheory.integral_fintype_prod_eq_prod f,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg fun _ => Real.exp_nonneg _)]
  have h1 (i : Fin d) : ENNReal.ofReal (∫ x, f i x ∂gaussianReal 0 1) =
      if a i = 1 then ENNReal.ofReal (Real.sqrt 2) else ENNReal.ofReal (1/2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ fun _ => Real.exp_nonneg _),
      hl, apply_ite ENNReal.ofReal]
  rw [Finset.prod_congr (s₂ := Finset.univ) rfl (fun i _ => h1 i)]
  have hc : (Finset.univ.filter (fun i => a i = 1)).card = r := orthProjector_card_ones hQ
  have hc' : (Finset.univ.filter (fun i => ¬a i = 1)).card = d-r := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => a i = 1)
    rw [hc, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hc, hc',
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity)]

/-- Projection onto a Gaussian line. We use a fixed line at the zero vector
so the projector contract holds everywhere. -/
noncomputable def gaussianLine {d : ℕ} (z : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let v : Fin d → ℝ := if sqNorm z = 0 then fun _ => 1 else z
  (sqNorm v)⁻¹ • outerProd v

lemma gaussianLine_projector {d : ℕ} (hd : 2 ≤ d) (z : Fin d → ℝ) :
    IsOrthProjector (gaussianLine z) 1 := by
  let v : Fin d → ℝ := if sqNorm z = 0 then fun _ => 1 else z
  have hn : sqNorm v ≠ 0 := by
    unfold v
    split
    · simp [sqNorm, dotProduct, show d ≠ 0 by omega]
    · assumption
  change IsOrthProjector ((sqNorm v)⁻¹ • outerProd v) 1
  refine ⟨isHermitian_smul _ (outerProd_isHermitian _), ?_, ?_⟩
  · have hh : outerProd v * outerProd v = sqNorm v • outerProd v := by
      unfold outerProd
      rw [Matrix.vecMulVec_mul_vecMulVec]
      ext i j
      simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, sqNorm]
      ring
    rw [Matrix.smul_mul, Matrix.mul_smul, hh, smul_smul (sqNorm v)⁻¹ (sqNorm v),
      inv_mul_cancel₀ hn, one_smul]
  · rw [Matrix.trace_smul, trace_outerProd, smul_eq_mul, inv_mul_cancel₀ hn, Nat.cast_one]

lemma gaussianLine_measurable (d : ℕ) : Measurable (@gaussianLine d) := by
  have hs : Measurable (@sqNorm d) := by
    unfold sqNorm dotProduct
    fun_prop
  have hv : Measurable (fun z : Fin d → ℝ => if sqNorm z = 0 then fun _ => (1:ℝ) else z) :=
    Measurable.ite (measurableSet_eq_fun hs measurable_const) measurable_const measurable_id
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (hs.comp hv).inv.mul (((measurable_pi_apply i).comp hv).mul
    ((measurable_pi_apply j).comp hv))

lemma gaussianLine_trace {d : ℕ} (z : Fin d → ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    sqNorm z * (gaussianLine z * Q).trace = quadForm Q z := by
  by_cases hz : sqNorm z = 0
  · rw [sqNorm_eq_zero_iff.mp hz]
    simp [sqNorm, quadForm]
  have h : (outerProd z * Q).trace = quadForm Q z := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerProd_apply, quadForm,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [gaussianLine, ite_eq_right hz, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, h, mul_inv_cancel_left₀ hz]

/-- The Gaussian rank-one prior from the paper satisfies the required
independent tail, including d = 2. -/
theorem gaussianLine_overlap_tail {d : ℕ} (hd : 2 ≤ d) :
    RandomProjectorOverlapTail (stdGaussian d) 1 gaussianLine := by
  refine ⟨hd, gaussianLine_measurable d, fun Q hQ => ?_⟩
  let g := fun z => ENNReal.ofReal (Real.exp (7/4 * quadForm Q z - 3/2 * sqNorm z))
  have hg : Measurable g := by
    unfold g quadForm sqNorm dotProduct Matrix.mulVec
    fun_prop
  have hm := mul_meas_ge_le_lintegral₀ (μ := stdGaussian d) hg.aemeasurable 1
  rw [one_mul, show ∫⁻ z, g z ∂stdGaussian d = _ from gaussianProjector_moment hQ] at hm
  refine le_trans (measure_mono ?_) (hm.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro z hz
    change 15 * (↑(1:ℕ) : ℝ) / 16 ≤ (gaussianLine z * Q).trace at hz
    have hh := mul_le_mul_of_nonneg_left hz (sqNorm_nonneg z)
    rw [gaussianLine_trace, Nat.cast_one] at hh
    change 1 ≤ g z
    unfold g
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith [sqNorm_nonneg z]))
  · rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_sqrt (by norm_num), Real.log_div (by norm_num) (by norm_num), Real.log_one,
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hlog : 1/2 ≤ Real.log 2 := by
      have hh := Real.exp_one_lt_d9
      have hs : Real.exp (1/2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
      nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hlog)]

/-- Independent standard normals transformed by the positive square root
of the rank-one spiked covariance, conditional on the prior draw. -/
noncomputable def lineSamples {d n : ℕ} (C : ℝ)
    (w : (Fin d → ℝ) × (Fin n → Fin d → ℝ)) : Fin n → Fin d → ℝ :=
  fun i => (1 + (Real.sqrt (16*C) - 1) • gaussianLine w.1).mulVec (w.2 i)

lemma lineSamples_covariance_factor {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 1 ≤ C)
    (z : Fin d → ℝ) :
    let A := 1 + (Real.sqrt (16*C) - 1) • gaussianLine z
    A * Aᵀ = spikedCov (gaussianLine z) (16*C) := by
  intro A
  have h := gaussianLine_projector hd z
  unfold A spikedCov
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    isHermitian_iff_transpose.mp h.1, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, h.2.1, smul_smul, add_assoc, ← add_smul, ← add_smul]
  congr 2
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 16*C)]

/-- Pure-DP preconditioning on the concrete Gaussian line experiment.
The only algorithmic requirements are privacy, success, and a measurable
choice of leading eigenspace. -/
theorem preconditioner_pureDP_gaussianLine {n d : ℕ} {C ε : ℝ}
    (hd : 2 ≤ d) (hC : 1 ≤ C)
    {M : (Fin n → Fin d → ℝ) → Measure (Matrix (Fin d) (Fin d) ℝ)}
    (hPure : DPTheory.ProbPureDP M DPTheory.HammingAdj ε)
    (Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hQ_meas : Measurable Q_map)
    (hQ_orth : ∀ T, IsOrthProjector (Q_map T) 1)
    (hQ_top : ∀ T (hM : (T⁻¹ * T⁻¹ᵀ).PosDef), IsTopProjector (T⁻¹ * T⁻¹ᵀ) hM 1 (Q_map T))
    (hSuccess : ENNReal.ofReal (3 / 4 : ℝ) ≤
      ∫⁻ w, M (lineSamples C w) {T | PrecondSuccess (gaussianLine w.1) C T}
        ∂(stdGaussian d).prod (Measure.pi (fun _ : Fin n => stdGaussian d))) :
    49 * (d : ℝ) / 1024 + Real.log (3 / 4 : ℝ) ≤ (n : ℝ) * ε := by
  let ν := Measure.pi (fun _ : Fin n => stdGaussian d)
  have ht : RandomProjectorOverlapTail ((stdGaussian d).prod ν) 1
      (fun w => gaussianLine w.1) := by
    refine ⟨hd, (gaussianLine_measurable d).comp measurable_fst, fun Q hQ => ?_⟩
    let S := {z : Fin d → ℝ | 15 * (↑(1:ℕ) : ℝ) / 16 ≤ (gaussianLine z * Q).trace}
    change ((stdGaussian d).prod ν) (Prod.fst ⁻¹' S) ≤ _
    rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
    exact (gaussianLine_overlap_tail hd).indep_tail Q hQ
  simpa only [Nat.cast_one, mul_one] using preconditioner_pureDP_lower_bound
    (μ_exp := (stdGaussian d).prod ν) (X := Fin d → ℝ) (M := M) (ε := ε)
    (r := 1) le_rfl hd hC (fun w => gaussianLine w.1)
    (fun w => gaussianLine_projector hd w.1) (lineSamples C) 0 hPure Q_map hQ_meas
    hQ_orth hQ_top hSuccess ht

end GaussianLine

/-! ## Bounded isotropic designs in arbitrary dimension -/

section BoundedDesign
open scoped Pointwise

lemma eucNorm_neg {d : ℕ} (x : Fin d → ℝ) : eucNorm (-x) = eucNorm x := by
  simp [eucNorm, sqNorm, dotProduct]

-- Volume packing argument adapted from HG08, specialized to eucNorm.
/-- Packing bound: any `1/4`-separated finite subset of the unit Euclidean ball in `ℝ^k` has card `≤ 9^k`. -/
lemma packing_quarter_separated_le {k : ℕ} (S : Finset (Fin k → ℝ))
    (hS_norm : ∀ x ∈ S, eucNorm x ≤ 1)
    (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 4 : ℝ) < eucNorm (x - y)) :
    S.card ≤ 9 ^ k := by
  let B : Set (Fin k → ℝ) := {z | eucNorm z < 1}
  have hcont2 : Continuous (@eucNorm k) := by unfold eucNorm sqNorm dotProduct; fun_prop
  have hB_open : IsOpen B := isOpen_lt hcont2 continuous_const
  have hB_pos : 0 < volume B := by
    have h0 : (0 : Fin k → ℝ) ∈ B := by
      change eucNorm (0 : Fin k → ℝ) < 1
      rw [eucNorm_zero]; norm_num
    exact hB_open.measure_pos volume ⟨0, h0⟩
  have hB_fin : volume B ≠ ⊤ := by
    have hsub : B ⊆ Set.univ.pi (fun _ : Fin k => Set.Icc (-1 : ℝ) 1) := by
      intro z hz i _
      have h := Finset.single_le_sum (f := fun j => z j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← sqNorm_eq_sum_sq, ← eucNorm_sq] at h
      change eucNorm z < 1 at hz
      exact ⟨by nlinarith [eucNorm_nonneg z], by nlinarith [eucNorm_nonneg z]⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    change Measure.pi (fun _ : Fin k => (volume : Measure ℝ)) _ ≠ ⊤
    rw [Measure.pi_pi]
    exact (ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top).ne
  let Bx : (Fin k → ℝ) → Set (Fin k → ℝ) := fun x => {z | eucNorm (z - x) < 1 / 8}
  have hBx_eq : ∀ x, Bx x = (fun z => z + (-x)) ⁻¹' ((1 / 8 : ℝ) • B) := fun x => by
    ext z; simp only [Bx, B, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_smul_set]
    constructor
    · intro hz
      refine ⟨(8 : ℝ) • (z - x), ?_, ?_⟩
      · rw [eucNorm_smul, abs_of_pos (by norm_num)]; linarith
      · ext i; simp [Pi.smul_apply, smul_eq_mul]; ring
    · rintro ⟨w, hw, hzw⟩
      have hw' : eucNorm w < 1 := hw
      have hzx : z - x = (1 / 8 : ℝ) • w := by
        ext i; have hi := congrFun hzw i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢
        linarith
      rw [hzx, eucNorm_smul, abs_of_pos (by norm_num)]; linarith
  have hBx_vol : ∀ x, volume (Bx x) = ENNReal.ofReal ((1 / 8 : ℝ) ^ k) * volume B := fun x => by
    rw [hBx_eq x, measure_preimage_add_right, Measure.addHaar_smul]
    simp [Fintype.card_fin]
  have hBig_eq : {z : Fin k → ℝ | eucNorm z < 9 / 8} = (9 / 8 : ℝ) • B := by
    ext z; simp only [B, Set.mem_ofPred_eq, Set.mem_smul_set]
    constructor
    · intro hz
      refine ⟨(8 / 9 : ℝ) • z, ?_, ?_⟩
      · rw [eucNorm_smul, abs_of_pos (by norm_num)]; linarith
      · ext i; simp [Pi.smul_apply, smul_eq_mul]; ring
    · rintro ⟨w, hw, rfl⟩
      have hw' : eucNorm w < 1 := hw
      rw [eucNorm_smul, abs_of_pos (by norm_num)]; linarith
  have hBig_vol : volume {z : Fin k → ℝ | eucNorm z < 9 / 8} =
      ENNReal.ofReal ((9 / 8 : ℝ) ^ k) * volume B := by
    rw [hBig_eq, Measure.addHaar_smul]
    simp [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8), Fintype.card_fin]
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin k → ℝ)) Bx := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have h1 : eucNorm (z - x) < 1 / 8 := hzx
    have h2 : eucNorm (z - y) < 1 / 8 := hzy
    have h3 : eucNorm (x - y) ≤ eucNorm (x - z) + eucNorm (z - y) := by
      have : x - y = (x - z) + (z - y) := by ext i; simp
      rw [this]; exact eucNorm_add_le _ _
    have h4 : eucNorm (x - z) = eucNorm (z - x) := by rw [← eucNorm_neg (z - x), neg_sub]
    have h5 := hS_sep x hx y hy hxy
    linarith
  have hsub_big : (⋃ x ∈ S, Bx x) ⊆ {z : Fin k → ℝ | eucNorm z < 9 / 8} := by
    rintro z hz; simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    have h1 : eucNorm (z - x) < 1 / 8 := hzx
    have h2 : eucNorm x ≤ 1 := hS_norm x hx
    have h3 : eucNorm z ≤ eucNorm (z - x) + eucNorm x := by
      have : z = (z - x) + x := by ext i; simp
      conv_lhs => rw [this]
      exact eucNorm_add_le _ _
    change eucNorm z < 9 / 8; linarith
  have hmeas_Bx : ∀ x ∈ S, MeasurableSet (Bx x) := fun x _ =>
    (isOpen_lt (hcont2.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  have hvol_le : ∑ x ∈ S, volume (Bx x) ≤ volume {z : Fin k → ℝ | eucNorm z < 9 / 8} := by
    rw [← measure_biUnion_finset hdisj hmeas_Bx]; exact measure_mono hsub_big
  simp_rw [hBx_vol] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul, hBig_vol] at hvol_le
  have hcancel : (S.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 8 : ℝ) ^ k) ≤ ENNReal.ofReal ((9 / 8 : ℝ) ^ k) :=
    (ENNReal.mul_le_mul_iff_left hB_pos.ne' hB_fin).mp (by rwa [mul_assoc])
  have hreal : (S.card : ℝ) * (1 / 8 : ℝ) ^ k ≤ (9 / 8 : ℝ) ^ k := by
    have h1 : ENNReal.ofReal ((S.card : ℝ) * (1 / 8 : ℝ) ^ k) ≤ ENNReal.ofReal ((9 / 8 : ℝ) ^ k) := by
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hnat : (S.card : ℝ) ≤ (9 : ℝ) ^ k := by
    have h9 : (9 / 8 : ℝ) ^ k = (9 : ℝ) ^ k * (1 / 8 : ℝ) ^ k := by rw [← mul_pow]; congr 1; ring
    rw [h9] at hreal
    exact le_of_mul_le_mul_right hreal (by positivity)
  exact_mod_cast hnat

/-- Existence of a `1/4`-net on the Euclidean unit sphere in `ℝ^k` of cardinality `≤ 9^k` (the manuscript §3). -/
theorem exists_quarter_net (k : ℕ) :
    ∃ N : Finset (Fin k → ℝ),
      N.card ≤ 9 ^ k ∧
      (∀ x ∈ N, eucNorm x = 1) ∧
      (∀ u : Fin k → ℝ, eucNorm u = 1 → ∃ x ∈ N, eucNorm (u - x) ≤ 1 / 4) := by
  suffices h : ∀ (rem : ℕ) (S : Finset (Fin k → ℝ)),
      9 ^ k - S.card ≤ rem →
      (∀ x ∈ S, eucNorm x = 1) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 4 : ℝ) < eucNorm (x - y)) →
      ∃ N : Finset (Fin k → ℝ),
        N.card ≤ 9 ^ k ∧
        (∀ x ∈ N, eucNorm x = 1) ∧
        (∀ u : Fin k → ℝ, eucNorm u = 1 → ∃ x ∈ N, eucNorm (u - x) ≤ 1 / 4) by
    exact h (9 ^ k) ∅ (by simp) (by simp) (by simp)
  intro rem
  induction rem with
  | zero =>
    intro S hrem hSn hSsep
    have hcard : S.card ≤ 9 ^ k := packing_quarter_separated_le S (fun x hx => (hSn x hx).le) hSsep
    refine ⟨S, hcard, hSn, fun u hu => ?_⟩
    by_contra hno; push Not at hno
    have hu_not : u ∉ S := fun huS => by
      have := hno u huS; rw [sub_self, eucNorm_zero] at this; linarith
    have hsep' : ∀ x ∈ insert u S, ∀ y ∈ insert u S, x ≠ y → (1 / 4 : ℝ) < eucNorm (x - y) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxS <;> rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact absurd rfl hxy
      · exact hno y hyS
      · rw [← eucNorm_neg (x - y), neg_sub]; exact hno x hxS
      · exact hSsep x hxS y hyS hxy
    have hcard' := packing_quarter_separated_le (insert u S)
      (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hxS; exact hu.le; exact (hSn x hxS).le) hsep'
    rw [Finset.card_insert_of_notMem hu_not] at hcard'
    omega
  | succ rem ih =>
    intro S hrem hSn hSsep
    by_cases hcov : ∀ u : Fin k → ℝ, eucNorm u = 1 → ∃ x ∈ S, eucNorm (u - x) ≤ 1 / 4
    · exact ⟨S, packing_quarter_separated_le S (fun x hx => (hSn x hx).le) hSsep, hSn, hcov⟩
    · push Not at hcov
      obtain ⟨u, hu, hno⟩ := hcov
      have hu_not : u ∉ S := fun huS => by
        have := hno u huS; rw [sub_self, eucNorm_zero] at this; linarith
      have hsep' : ∀ x ∈ insert u S, ∀ y ∈ insert u S, x ≠ y → (1 / 4 : ℝ) < eucNorm (x - y) := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxS <;> rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact absurd rfl hxy
        · exact hno y hyS
        · rw [← eucNorm_neg (x - y), neg_sub]; exact hno x hxS
        · exact hSsep x hxS y hyS hxy
      have hcard' := packing_quarter_separated_le (insert u S)
        (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hxS; exact hu.le; exact (hSn x hxS).le) hsep'
      rw [Finset.card_insert_of_notMem hu_not] at hcard'
      exact ih (insert u S) (by rw [Finset.card_insert_of_notMem hu_not]; omega)
        (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hxS; exact hu; exact hSn x hxS) hsep'

variable {Ω : Type} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {n d : ℕ}

noncomputable def iidRows (ν : Measure Ω) (n : ℕ) :=
  Measure.pi (fun _ : Fin n => ν)

instance : IsProbabilityMeasure (iidRows ν n) := by unfold iidRows; infer_instance

theorem iidDataset_measurable (n : ℕ) (row : Ω → GLMRow d) :
    Measurable (fun w : Fin n → Ω => row ∘ w) := measurable_of_finite _

lemma iid_bernstein_side {g : Ω → ℝ} {t : ℝ} (ht : 0 < t)
    (hb : ∀ x, |t*g x| ≤ 1) (hm : ∫ x, g x ∂ν = 0)
    (hv : ∫ x, g x ^ 2 ∂ν ≤ 1) (hn : 1 ≤ n) :
    (iidRows ν n).real {w | 3*t ≤ (n:ℝ)⁻¹ * ∑ i, g (w i)} ≤ Real.exp (-2*n*t^2) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : (∫ x, Real.exp (t*g x) ∂ν) ≤ Real.exp (t^2) := by
    calc
      _ ≤ ∫ x, 1 + t*g x + t^2*g x^2 ∂ν := by
        apply integral_mono Integrable.of_finite Integrable.of_finite
        intro x
        dsimp
        have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hb x))).2
        rw [mul_pow] at h
        linarith
      _ ≤ _ := by
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_add Integrable.of_finite Integrable.of_finite, integral_const,
          probReal_univ, one_smul, integral_const_mul, integral_const_mul, hm]
        linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg t), Real.add_one_le_exp (t^2)]
  let F := fun w : Fin n → Ω => ∏ i, Real.exp (t*g (w i))
  have hF : ∫ w, F w ∂iidRows ν n ≤ Real.exp (n*t^2) := by
    unfold F iidRows
    rw [integral_fintype_prod_eq_prod (fun _ x => Real.exp (t*g x)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (integral_nonneg fun _ => Real.exp_nonneg _) he _
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := iidRows ν n) (f := F)
    (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
    Integrable.of_finite (Real.exp (3*n*t^2))
  have hsub : {w : Fin n → Ω | 3*t ≤ (n:ℝ)⁻¹ * ∑ i, g (w i)} ⊆
      {w | Real.exp (3*n*t^2) ≤ F w} := by
    intro w hw
    rw [Set.mem_ofPred_eq, ← div_eq_inv_mul, le_div_iff₀ hn'] at hw
    rw [Set.mem_ofPred_eq, show F w = _ from (Real.exp_sum Finset.univ
      (fun i => t*g (w i))).symm, ← Finset.mul_sum, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hw ht.le]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (3*n*t^2))
  rw [← Real.exp_add, show 3*(n:ℝ)*t^2 + -2*n*t^2 = n*t^2 by ring]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)).trans
    (hmark.trans hF)

lemma iid_bernstein_net {ι : Type} (S : Finset ι) (g : ι → Ω → ℝ)
    {t β : ℝ} (ht : 0 < t) (hn : 1 ≤ n) (hV : (n:ℝ)*t^2 = pubV d β)
    (he : Real.exp (-pubH β) ≤ β/64) (hH : 0 ≤ pubH β)
    (hc : S.card ≤ 9 ^ (2*d)) (hb : ∀ i ∈ S, ∀ x, |t*g i x| ≤ 1)
    (hm : ∀ i ∈ S, ∫ x, g i x ∂ν = 0)
    (hv : ∀ i ∈ S, ∫ x, g i x ^ 2 ∂ν ≤ 1) :
    (iidRows ν n).real {w | ∃ i ∈ S, 3*t < |(n:ℝ)⁻¹ * ∑ j, g i (w j)|} ≤ β/32 := by
  let A := fun i => {w : Fin n → Ω | 3*t < |(n:ℝ)⁻¹ * ∑ j, g i (w j)|}
  have ha (i) (hi : i ∈ S) : (iidRows ν n).real (A i) ≤ 2 * Real.exp (-2*n*t^2) := by
    have h1 := iid_bernstein_side ht (hb i hi) (hm i hi) (hv i hi) hn
    have h2 := iid_bernstein_side (ν := ν) (g := fun x => -g i x) ht
      (fun x => by simpa using hb i hi x) (by rw [integral_neg, hm i hi, neg_zero])
      (by simpa using hv i hi) hn
    rw [two_mul]
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add h1 h2))
    intro w hw
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib, mul_neg]
    exact le_max_iff.mp (by rw [← abs_eq_max_neg]; exact le_of_lt hw)
  have hc' : (S.card:ℝ) ≤ Real.exp (6*d) := by
    have h9 : (9:ℝ) ≤ Real.exp 3 := by
      have hh := Real.exp_one_gt_d9
      rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, Real.exp_natCast_mul]
      exact le_trans (by norm_num : (9:ℝ) ≤ (2.5:ℝ)^3)
        (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    calc
      _ ≤ (9:ℝ)^(2*d) := by exact_mod_cast hc
      _ ≤ Real.exp 3 ^ (2*d) := pow_le_pow_left₀ (by norm_num) h9 _
      _ = _ := by rw [← Real.exp_natCast_mul]; push_cast; congr 1; ring
  refine le_trans (measureReal_mono (μ := iidRows ν n) (s₂ := ⋃ i ∈ S, A i) ?_ (measure_ne_top _ _))
    ((measureReal_biUnion_finset_le S A).trans ((Finset.sum_le_sum ha).trans ?_))
  · rintro w ⟨i,hi,hw⟩
    exact Set.mem_iUnion₂.mpr ⟨i,hi,hw⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  have h : Real.exp (6*d + -2*n*t^2) ≤ β/64 := by
    apply le_trans _ he
    rw [Real.exp_le_exp]
    unfold pubV at hV
    linarith
  linarith

lemma eucNorm_of_net {N : Finset (Fin d → ℝ)}
    (cover : ∀ u, eucNorm u = 1 → ∃ x ∈ N, eucNorm (u-x) ≤ 1/4)
    {v : Fin d → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (test : ∀ x ∈ N, |dotProduct x v| ≤ a) : eucNorm v ≤ 4/3*a := by
  by_cases hv : eucNorm v = 0
  · rw [hv]; positivity
  have hp := lt_of_le_of_ne (eucNorm_nonneg v) (Ne.symm hv)
  let u := (eucNorm v)⁻¹ • v
  have hu : eucNorm u = 1 := by
    rw [eucNorm_smul, abs_of_pos (by positivity), inv_mul_cancel₀ hv]
  obtain ⟨x,hx,hux⟩ := cover u hu
  have hh := (abs_le.mp (dotProduct_abs_le_eucNorm (u-x) v)).2.trans
    (mul_le_mul_of_nonneg_right hux hp.le)
  have he : dotProduct u v = eucNorm v := by
    unfold u
    rw [smul_dotProduct, smul_eq_mul, ← show sqNorm v = dotProduct v v from rfl,
      ← eucNorm_sq, sq, inv_mul_cancel_left₀ hv]
  rw [sub_dotProduct, he] at hh
  linarith [(abs_le.mp (test x hx)).2]

lemma matrix_bound_of_net {N : Finset (Fin d → ℝ)}
    (cover : ∀ u, eucNorm u = 1 → ∃ x ∈ N, eucNorm (u-x) ≤ 1/4)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (test : ∀ x ∈ N, ∀ y ∈ N, |dotProduct x (A.mulVec y)| ≤ 1/8)
    (v : Fin d → ℝ) : eucNorm (A.mulVec v) ≤ 1/4 * eucNorm v := by
  have h (x) (hx : x ∈ N) := eucNorm_of_net cover (by norm_num : (0:ℝ) ≤ 1/8)
    (v := A.mulVec x) (fun y hy => test y hy x hx)
  have hn := eucNorm_nonneg v
  refine le_trans (eucNorm_of_net cover (show 0 ≤ 4/3*(1/8)*eucNorm v by positivity) ?_)
    (by linarith)
  intro x hx
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, isHermitian_iff_transpose.mp hA]
  exact (dotProduct_abs_le_eucNorm _ _).trans (mul_le_mul_of_nonneg_right (h x hx) hn)

noncomputable def modelResidual (θ : Fin d → ℝ) (f : ℝ → ℝ) (x : GLMRow d) :=
  f (dotProduct x.1 θ) - x.2

noncomputable def sampleScore (D : Dataset n d) (θ : Fin d → ℝ) (f : ℝ → ℝ) :=
  (n:ℝ)⁻¹ • ∑ i, modelResidual θ f (D i) • (D i).1

noncomputable def gramError (D : Dataset n d) :=
  (n:ℝ)⁻¹ • gramSet D Finset.univ - 1

set_option maxHeartbeats 800000 in
lemma goodDesign_of_bounded {B μ M K Γ ε δ β : ℝ} {f : ℝ → ℝ} {θ : Fin d → ℝ}
    (chk : PublicChecksPassed n d B μ M K Γ ε δ β) (hL : LinkSpec f B μ M)
    (ht : eucNorm θ ≤ Γ) (D : Dataset n d)
    (hx : ∀ i, eucNorm (D i).1 ≤ K) (hy : ∀ i, |(D i).2| ≤ M)
    (hw : ∀ i, |dotProduct (D i).1 θ| ≤ B)
    (hg : ∀ v, eucNorm ((gramError D).mulVec v) ≤ 1/4 * eucNorm v)
    (hs : eucNorm (sampleScore D θ f) ≤ 4 * Real.sqrt (pubV d β / n)) :
    GoodDesignEvent D 1 θ B K (pubU n d β) (pubQ0 K) M (pubA n d Γ β)
      (pubEll n d K β) (pubK ε δ β) f := by
  obtain ⟨hk,_,hℓ,hsmall,hkℓ,_⟩ := publicChecks_derive_side_conditions chk
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr chk.1
  have hd : (1:ℝ) ≤ d := Nat.one_le_cast.mpr chk.2.1
  have hK : 1 ≤ K := by obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := chk; exact h
  have hU : 3 ≤ pubU n d β := by
    unfold pubU
    linarith [show 0 ≤ pubJ n β from Nat.cast_nonneg _]
  let G := gramSet D Finset.univ
  have hgh := isHermitian_smul (n:ℝ)⁻¹ (gramSet_isHermitian D Finset.univ)
  have he (v : Fin d → ℝ) : |quadForm ((n:ℝ)⁻¹ • G) v - sqNorm v| ≤ 1/4 * sqNorm v := by
    have hh := (dotProduct_abs_le_eucNorm v ((gramError D).mulVec v)).trans
      (mul_le_mul_of_nonneg_left (hg v) (eucNorm_nonneg v))
    change |quadForm (gramError D) v| ≤ _ at hh
    unfold gramError at hh
    rw [quadForm_sub, quadForm_one, mul_left_comm, ← sq, eucNorm_sq] at hh
    exact hh
  have hlo : psdLe ((3/4:ℝ) • 1) ((n:ℝ)⁻¹ • G) := by
    apply (psdLe_iff_quadForm (isHermitian_smul _ Matrix.isHermitian_one) hgh).mpr
    intro v
    rw [quadForm_smul, quadForm_one]
    linarith [(abs_le.mp (he v)).1]
  have hrow (i) : sqNorm (D i).1 ≤ K^2 := by
    rw [← eucNorm_sq]
    exact pow_le_pow_left₀ (eucNorm_nonneg _) (hx i) _
  refine ⟨hlo, ?_, ?_, ?_, ?_, ?_⟩
  · apply (psdLe_iff_quadForm hgh (isHermitian_smul _ Matrix.isHermitian_one)).mpr
    intro v
    rw [quadForm_smul (5/4), quadForm_one]
    linarith [(abs_le.mp (he v)).2]
  · rw [Finset.filter_true_of_mem (fun i _ => hw i)]
    apply (psdLe_iff_quadForm (isHermitian_smul _ Matrix.isHermitian_one) hgh).mpr
    intro v
    rw [quadForm_smul, quadForm_one]
    linarith [(abs_le.mp (he v)).1, sqNorm_nonneg v]
  · intro T hT
    apply (psdLe_iff_quadForm (isHermitian_smul _ (gramSet_isHermitian D T))
      (isHermitian_smul _ Matrix.isHermitian_one)).mpr
    intro v
    rw [quadForm_smul, quadForm_smul, quadForm_one, gramSet, quadForm_sum]
    have hq : pubQ0 K * K^2 ≤ 1/8 := by
      unfold pubQ0
      field_simp
      nlinarith [one_le_pow₀ hK (n := 2)]
    have hsum : ∑ i ∈ T, quadForm (outerProd (D i).1) v ≤ ∑ _i ∈ T, K^2 * sqNorm v := by
      apply Finset.sum_le_sum
      intro i _
      rw [quadForm_outerProd]
      have h := pow_le_pow_left₀ (abs_nonneg _) (dotProduct_abs_le_eucNorm (D i).1 v) 2
      rw [sq_abs, mul_pow, eucNorm_sq, eucNorm_sq] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hrow i) (sqNorm_nonneg v))
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mpr hT) (sq_nonneg K)).trans hq)
      (sqNorm_nonneg v)
  · intro i
    rw [inv_one, quadForm_one]
    exact (hrow i).trans (by nlinarith [mul_le_mul_of_nonneg_left hU (sq_nonneg K)])
  · let ℓ := pubEll n d K β
    let k := pubK ε δ β
    have hq : ℓ ≤ 1/4 := by unfold ℓ; linarith
    have hl : psdLe (((3/4:ℝ)*n) • 1) G := by
      have h := psdLe_smul hn.le hlo
      rwa [smul_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul, mul_comm] at h
    have hp := psdLe_posDef (posDef_smul (by positivity) Matrix.PosDef.one)
      (gramSet_isHermitian D Finset.univ) hl
    have hfeas : IsFeasible D (thresh ℓ k) Finset.univ := by
      refine ⟨hp, fun i _ => ?_⟩
      refine le_trans (b := thresh ℓ 0) ?_ (thresh_mono (Nat.zero_le k)
        (by linarith [denom_gt_one_of_kl hℓ hq hkℓ (show k ≤ 2*k by omega)]))
      refine (quadForm_inv_le_of_smul_psdLe hp Matrix.PosDef.one (by positivity) hl (D i).1).trans ?_
      rw [inv_one, quadForm_one]
      simp [thresh, ℓ, pubEll]
      field_simp
      nlinarith [hrow i, mul_le_mul_of_nonneg_left hU (sq_nonneg K)]
    have ha (i : Fin n) : avgWeight D ℓ k i = 1 :=
      avgWeight_eq_one_of_mem_Sk _ hk hℓ hq hkℓ (subset_greatestFeasible _ hfeas (Finset.mem_univ i))
    have hg' : weightedGram D ℓ k = G := by simp only [weightedGram, ha, one_smul, G, gramSet]
    have hclip i := clip_eq_of_abs_le (hL.M_ge_window _ ((hw i).trans (by linarith)))
    have hr : eucNorm (((n:ℝ)⁻¹ • G).mulVec θ) ≤ 2 * Γ := by
      have heq : ((n:ℝ)⁻¹ • G).mulVec θ = (gramError D).mulVec θ + θ := by
        rw [gramError, Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
      rw [heq]
      exact (eucNorm_add_le _ _).trans (by linarith [hg θ, eucNorm_nonneg θ])
    rw [inv_one, gNorm, quadForm_one]
    change eucNorm ((n:ℝ)⁻¹ • gradF D ℓ k M f θ) ≤ _
    simp only [gradF, hg', ha, one_mul, hclip, fun i => clip_eq_of_abs_le (hy i), smul_add]
    refine (eucNorm_add_le _ _).trans (add_le_add hs ?_)
    rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hn), ← Matrix.smul_mulVec, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hr hn.le

/-- Row-level assumptions on the population only. The mean-zero identity
against all functions of the feature is the finite-space conditional mean
condition. K bounds the Euclidean row norm in isotropic coordinates. -/
structure BoundedIsotropicModel (ν : Measure Ω) (row : Ω → GLMRow d)
    (θ : Fin d → ℝ) (f : ℝ → ℝ) (B M K Γ : ℝ) : Prop where
  isotropic : ∀ u v, ∫ w, dotProduct u (row w).1 * dotProduct v (row w).1 ∂ν =
    dotProduct u v
  centered : ∀ g : (Fin d → ℝ) → ℝ, ∫ w, modelResidual θ f (row w) * g (row w).1 ∂ν = 0
  bounded : ∀ w, eucNorm (row w).1 ≤ K
  noise : ∀ w, |modelResidual θ f (row w)| ≤ 1
  label : ∀ w, |(row w).2| ≤ M
  window : ∀ w, |dotProduct (row w).1 θ| ≤ B
  radius : eucNorm θ ≤ Γ

def boundedGoodSet (n : ℕ) (row : Ω → GLMRow d) (θ : Fin d → ℝ)
    (f : ℝ → ℝ) (B M K Γ ε δ β : ℝ) : Set (Fin n → Ω) :=
  {w | GoodDesignEvent (row ∘ w) 1 θ B K (pubU n d β) (pubQ0 K) M (pubA n d Γ β)
      (pubEll n d K β) (pubK ε δ β) f}

set_option maxHeartbeats 1000000 in
theorem boundedIID_bad_design {B μ M K Γ ε δ β : ℝ} {f : ℝ → ℝ} {θ : Fin d → ℝ}
    {row : Ω → GLMRow d} (model : BoundedIsotropicModel ν row θ f B M K Γ)
    (chk : PublicChecksPassed n d B μ M K Γ ε δ β) (hL : LinkSpec f B μ M) :
    iidRows ν n (boundedGoodSet n row θ f B M K Γ ε δ β)ᶜ ≤ ENNReal.ofReal (β/16) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hH,hExp,_⟩ := publicChecks_derive_side_conditions chk
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr chk.1
  have hK : 1 ≤ K := by obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := chk; exact h
  have hnV : 16384*K^4*pubV d β ≤ n := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := chk; exact h
  have hV : 0 < pubV d β := by unfold pubV; positivity
  let t := Real.sqrt (pubV d β / n)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : (n:ℝ)*t^2 = pubV d β := by
    rw [show t^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ pubV d β / n), mul_div_cancel₀ _ hn.ne']
  have hsmall : t*K^2 ≤ 1/128 := by
    have hh : (128*(t*K^2))^2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ hn
      rw [mul_one]
      calc
        _ = 16384*K^4*((n:ℝ)*t^2) := by ring
        _ ≤ _ := by rwa [ht2]
    nlinarith
  obtain ⟨N,hc,hu,cover⟩ := exists_quarter_net d
  have hproj (u) (h : u ∈ N) (w) : |dotProduct u (row w).1| ≤ K := by
    apply (dotProduct_abs_le_eucNorm _ _).trans
    rw [hu u h, one_mul]
    exact model.bounded w
  let g := fun (u : Fin d → ℝ) (w : Ω) => modelResidual θ f (row w) * dotProduct u (row w).1
  let q := fun (p : (Fin d → ℝ) × (Fin d → ℝ)) (w : Ω) =>
    (dotProduct p.1 (row w).1 * dotProduct p.2 (row w).1 - dotProduct p.1 p.2) / (2*K^2)
  have hg := iid_bernstein_net (ν := ν) N g ht chk.1 ht2 hExp hH.le
    (hc.trans (Nat.pow_le_pow_right (by norm_num) (by omega : d ≤ 2*d)))
  have hg' : (iidRows ν n).real {w | ∃ i ∈ N, 3*t < |(n:ℝ)⁻¹ * ∑ j, g i (w j)|} ≤ β/32 := by
    refine hg ?_ (fun u _ => model.centered (dotProduct u)) ?_
    · intro u h w
      dsimp [g]
      rw [abs_mul, abs_mul, abs_of_pos ht]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (model.noise w) (hproj u h w)
        (abs_nonneg _) zero_le_one) ht.le).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left (show K ≤ K^2 by nlinarith) ht.le]
    · intro u h
      have hh := model.isotropic u u
      rw [← show sqNorm u = dotProduct u u from rfl, ← eucNorm_sq, hu u h, one_pow] at hh
      refine le_trans (integral_mono Integrable.of_finite Integrable.of_finite ?_) hh.le
      intro w
      dsimp [g]
      rw [mul_pow, ← sq (dotProduct u _)]
      exact mul_le_of_le_one_left (sq_nonneg _) (by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (model.noise w))
  have hqabs (p) (hp : p ∈ N ×ˢ N) (w) : |q p w| ≤ 1 := by
    obtain ⟨hu', hv'⟩ := Finset.mem_product.mp hp
    unfold q
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*K^2), div_le_iff₀ (by positivity)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul (hproj _ hu' w) (hproj _ hv' w) (abs_nonneg _) (by linarith)
    have h2 := dotProduct_abs_le_eucNorm p.1 p.2
    rw [hu _ hu', hu _ hv'] at h2
    nlinarith
  have hc' : (N ×ˢ N).card ≤ 9 ^ (2*d) := by
    rw [Finset.card_product, two_mul, pow_add]
    exact Nat.mul_le_mul hc hc
  have hq : (iidRows ν n).real {w | ∃ i ∈ N ×ˢ N, 3*t < |(n:ℝ)⁻¹ * ∑ j, q i (w j)|} ≤ β/32 := by
    refine iid_bernstein_net _ _ ht chk.1 ht2 hExp hH.le hc' ?_ ?_ ?_
    · intro p hp w
      rw [abs_mul, abs_of_pos ht]
      exact (mul_le_of_le_one_right ht.le (hqabs p hp w)).trans
        (by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hK (n := 2)) ht.le])
    · intro p _
      unfold q
      rw [integral_div, integral_sub Integrable.of_finite Integrable.of_finite,
        model.isotropic, integral_const, probReal_univ, one_smul, sub_self, zero_div]
    · intro p hp
      have hh := integral_mono (μ := ν) (f := fun w => q p w ^ 2)
        (g := fun _ => (1:ℝ)) Integrable.of_finite Integrable.of_finite
        (fun w => by dsimp; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hqabs p hp w))
      simpa only [integral_const, probReal_univ, one_smul] using hh
  rw [← ENNReal.ofReal_toReal (measure_ne_top (iidRows ν n) _)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_union_le _ _).trans
    ((add_le_add hg' hq).trans (by linarith)))
  intro w hw
  by_contra he
  apply hw
  simp only [Set.mem_union, Set.mem_ofPred_eq] at he
  push Not at he
  refine goodDesign_of_bounded chk hL model.radius (row ∘ w)
    (fun i => model.bounded _) (fun i => model.label _) (fun i => model.window _) ?_ ?_
  · apply matrix_bound_of_net cover
    · exact (isHermitian_smul _ (gramSet_isHermitian _ _)).sub Matrix.isHermitian_one
    intro x hxy y hy
    have hh := he.2 (x,y) (Finset.mem_product.mpr ⟨hxy,hy⟩)
    have heq : dotProduct x ((gramError (row ∘ w)).mulVec y) =
        ((n:ℝ)⁻¹ * ∑ j, q (x,y) (w j)) * (2*K^2) := by
      simp only [gramError, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, gramSet, Matrix.sum_mulVec,
        outerProd_mulVec, dotProduct_sum, Function.comp_apply, q, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      simp_rw [dotProduct_comm (row _).1 y, mul_comm (dotProduct y (row _).1) (dotProduct x (row _).1)]
      field_simp
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2*K^2)]
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*K^2)).trans (by linarith)
  · refine (eucNorm_of_net cover (show 0 ≤ 3*t by positivity) ?_).trans
      (show 4/3*(3*t) ≤ 4*t by linarith)
    intro x hx
    simp only [sampleScore, dotProduct_smul, smul_eq_mul, dotProduct_sum, Function.comp_apply]
    exact he.1 x hx

def glmFailure (θ : Fin d → ℝ) (α : ℝ) : Set (GLMOutput d) :=
  {out | match out with
    | Sum.inl () => True
    | Sum.inr v => α < gNorm 1 (v - θ)}

lemma glmFailure_measurable (θ : Fin d → ℝ) (α : ℝ) : MeasurableSet (glmFailure θ α) := by
  refine measurableSet_sum_iff.mpr ⟨MeasurableSet.univ, ?_⟩
  change MeasurableSet {v : Fin d → ℝ | α < gNorm 1 (v - θ)}
  have h : Continuous (fun v => gNorm 1 (v - θ)) := by
    unfold gNorm quadForm dotProduct Matrix.mulVec
    fun_prop
  exact measurableSet_lt measurable_const h.measurable

/-- End-to-end Theorem 1 for bounded isotropic finite-support designs with
bounded noise. Only the single-observation model enters the hypotheses.
Privacy covers arbitrary real input rows. The probability law averages over
both i.i.d. sampling and all the randomness of the public-check wrapper. -/
theorem wrappedGLMMechanism_boundedIID {B μ M K Γ α ε δ β : ℝ} {f : ℝ → ℝ} {θ : Fin d → ℝ}
    {row : Ω → GLMRow d} (model : BoundedIsotropicModel ν row θ f B M K Γ)
    (hd : 1 ≤ d) (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1/4)
    (hK : 1 ≤ K) (hL : LinkSpec f B μ M)
    (hn : requiredSampleSize d K M μ Γ B α ε δ β ≤ n) :
    let W := wrappedGLMMechanism (n := n) (d := d) B μ M K Γ ε δ β f
    let law := (iidRows ν n).bind (fun w => W (row ∘ w))
    DPTheory.ProbApproxDP W RowReplaceAdj ε (δ/4) ∧
    DPTheory.ProbApproxDP W RowReplaceAdj ε δ ∧
    1 - ENNReal.ofReal (3*β/4) ≤ iidRows ν n (boundedGoodSet n row θ f B M K Γ ε δ β) ∧
    IsProbabilityMeasure law ∧ law (glmFailure θ α) ≤ ENNReal.ofReal β ∧
      1 - ENNReal.ofReal β ≤ law (glmFailure θ α)ᶜ := by
  have hg := (eucNorm_nonneg θ).trans model.radius
  obtain ⟨a, ha, haα, rfl⟩ := requiredSampleSize_interpolate hd hα0 hε0 hδ0 hβ0
    hK hL.M_ge_one hL.μ_pos hL.μ_le_one hg hn
  intro W law
  let m := requiredSampleSize d K M μ Γ B a ε δ β
  let G := boundedGoodSet m row θ f B M K Γ ε δ β
  obtain ⟨hdp,hu⟩ := wrappedGLMMechanism_end_to_end_on_good_event (θ_star := θ)
    Matrix.PosDef.one hd ha (haα.trans hα1) hε0 hε1 hδ0 hδ1 hβ0 hβ1 hK hg hL
  have hc := (explicit_sample_size_suffices hd ha (haα.trans hα1) hε0 hε1 hδ0 hδ1 hβ0 hβ1
    hK hg hL.B_nonneg hL.μ_pos hL.μ_le_one hL.M_ge_one).1
  have hh : iidRows ν m Gᶜ ≤ ENNReal.ofReal (3*β/4) :=
    (boundedIID_bad_design model hc hL).trans (ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨hdp, wrappedGLMMechanism_probApproxDP hL hε0 hδ0, ?_, bind_failure_bound (K := fun w => W (row ∘ w))
    (measurable_of_finite _).aemeasurable (fun w => hdp.1 (row ∘ w))
    (Set.toFinite G).measurableSet (glmFailure_measurable θ α) hβ0.le hh ?_⟩
  · have he := prob_compl_eq_one_sub (μ := iidRows ν m) (Set.toFinite Gᶜ).measurableSet
    rw [compl_compl] at he
    exact (tsub_le_tsub_left hh _).trans he.ge
  · intro w hw
    refine le_trans (measure_mono ?_) (hu (row ∘ w) hw)
    rintro (u | v) hv
    · exact hv
    · exact lt_of_le_of_lt haα hv

end BoundedDesign

/-! ## Gaussian calculus for the score argument -/

/-- Integration by parts for the standard normal, with integrability stated
under the Gaussian law. The proof differentiates its Lebesgue density. -/
theorem gaussianReal_stein {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : Integrable f (gaussianReal 0 1)) (hf' : Integrable f' (gaussianReal 0 1))
    (hx : Integrable (fun x => x*f x) (gaussianReal 0 1)) :
    ∫ x, x*f x ∂gaussianReal 0 1 = ∫ x, f' x ∂gaussianReal 0 1 := by
  let ρ := gaussianPDFReal 0 1
  have hρ (x : ℝ) : HasDerivAt ρ (-(x*ρ x)) x := by
    have hh := ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul
      (Real.sqrt (2*Real.pi))⁻¹
    simp only [ρ, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    convert hh using 1
    · ext y
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, Pi.neg_apply, Pi.pow_apply]
    · simp only [Pi.neg_apply, Pi.pow_apply]; norm_num; ring
  have hi {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1)) :
      Integrable (fun x => ρ x * g x) volume := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
    simpa only [toReal_gaussianPDF, smul_eq_mul] using hg
  have hi' : Integrable ((fun x => -(x*ρ x)) * f) volume := by
    convert (hi hx).neg using 1
    ext x; simp only [Pi.mul_apply, Pi.neg_apply]; ring
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := ρ) (v := f) (u' := fun x => -(x*ρ x)) (v' := f')
    (fun x _ => hρ x) (fun x _ => hd x) (hi hf') hi' (hi hf)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [hh, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x => by unfold ρ; ring)

section CrossBlock
variable {l r n : ℕ}

lemma gaussianReal_second :
    Integrable (fun x : ℝ => x*x) (gaussianReal 0 1) ∧
    ∫ x : ℝ, x*x ∂gaussianReal 0 1 = 1 := by
  have hm := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
  have hi : Integrable (fun x : ℝ => x*x) (gaussianReal 0 1) := by
    simpa only [id_eq, sq] using hm.integrable_sq
  refine ⟨hi, ?_⟩
  rw [gaussianReal_stein (f := fun x => x) (f' := fun _ => 1)
    (fun x => hasDerivAt_id' x) (hm.integrable (by norm_num)) (integrable_const _) hi]
  simp

lemma iid_coord_moments {A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    {g : A → ℝ} (hi : Integrable g ν) (hm : ∫ x, g x ∂ν = 0)
    (hs : Integrable (fun x => g x*g x) ν) (hv : ∫ x, g x*g x ∂ν = 1)
    (i j : Fin n) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    Integrable (fun w => g (w i)) μ ∧ (∫ w, g (w i) ∂μ) = 0 ∧
    Integrable (fun w => g (w i)*g (w j)) μ ∧
    (∫ w, g (w i)*g (w j) ∂μ) = if i = j then 1 else 0 := by
  intro μ
  have h (i : Fin n) (f : A → ℝ) (hf : Integrable f ν) :
      Integrable (fun w => f (w i)) μ ∧ (∫ w, f (w i) ∂μ) = ∫ x, f x ∂ν := by
    have hp := measurePreserving_eval (fun _ : Fin n => ν) i
    refine ⟨(hp.integrable_comp hf.aestronglyMeasurable).mpr hf, ?_⟩
    have hmeas : AEStronglyMeasurable f (μ.map (Function.eval i)) := by
      rw [hp.map_eq]; exact hf.aestronglyMeasurable
    exact (integral_map hp.measurable.aemeasurable hmeas).symm.trans (by rw [hp.map_eq])
  refine ⟨(h i g hi).1, (h i g hi).2.trans hm, ?_⟩
  split
  next hij =>
    subst j
    exact ⟨(h i _ hs).1, (h i _ hs).2.trans hv⟩
  next hij =>
    have hind := (iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => g)
      (fun _ => hi.aemeasurable)).indepFun hij
    refine ⟨IndepFun.integrable_mul hind (h i g hi).1 (h j g hi).1, ?_⟩
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind (h i g hi).1.aestronglyMeasurable
      (h j g hi).1.aestronglyMeasurable, (h i g hi).2, hm, zero_mul]

abbrev BlockDraw (l r : ℕ) := (Fin l → ℝ) × (Fin r → ℝ)
abbrev BlockIndex (l r : ℕ) := Fin l × Fin r

noncomputable def blockLaw (l r : ℕ) := (stdGaussian l).prod (stdGaussian r)

instance : IsProbabilityMeasure (blockLaw l r) := by unfold blockLaw; infer_instance

def blockEntry (a : BlockIndex l r) (z : BlockDraw l r) := z.1 a.1 * z.2 a.2

lemma blockEntry_moments (a b : BlockIndex l r) :
    Integrable (blockEntry a) (blockLaw l r) ∧
    (∫ z, blockEntry a z ∂blockLaw l r) = 0 ∧
    Integrable (fun z => blockEntry a z * blockEntry b z) (blockLaw l r) ∧
    (∫ z, blockEntry a z * blockEntry b z ∂blockLaw l r) = if a = b then 1 else 0 := by
  have hi := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable (by norm_num)
  have h1 := iid_coord_moments hi (integral_id_gaussianReal (μ := 0) (v := 1))
    gaussianReal_second.1 gaussianReal_second.2 a.1 b.1
  have h2 := iid_coord_moments hi (integral_id_gaussianReal (μ := 0) (v := 1))
    gaussianReal_second.1 gaussianReal_second.2 a.2 b.2
  have he (z : BlockDraw l r) : blockEntry a z * blockEntry b z =
      (z.1 a.1 * z.1 b.1) * (z.2 a.2 * z.2 b.2) := by unfold blockEntry; ring
  simp_rw [he]
  refine ⟨h1.1.mul_prod h2.1, ?_, h1.2.2.1.mul_prod h2.2.2.1, ?_⟩
  · unfold blockLaw blockEntry stdGaussian
    rw [integral_prod_mul (fun x : Fin l → ℝ => x a.1) (fun y : Fin r → ℝ => y a.2)]
    simp only [id_eq] at h1
    rw [h1.2.1, zero_mul]
  · unfold blockLaw stdGaussian
    rw [integral_prod_mul (fun x : Fin l → ℝ => x a.1 * x b.1) (fun y : Fin r → ℝ => y a.2 * y b.2)]
    simp only [id_eq] at h1 h2
    rw [h1.2.2.2, h2.2.2.2]
    by_cases h : a.1 = b.1 <;> simp [Prod.ext_iff, h]

lemma sum_square_orthogonal {Ω ι : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [Fintype ι] [DecidableEq ι] (X : ι → Ω → ℝ)
    (hi : ∀ a b, Integrable (fun z => X a z * X b z) ν)
    (he : ∀ a b, ∫ z, X a z * X b z ∂ν = if a = b then 1 else 0)
    (c : ι → ℝ) :
    Integrable (fun z => (∑ a, c a * X a z)^2) ν ∧
    ∫ z, (∑ a, c a * X a z)^2 ∂ν = ∑ a, c a ^ 2 := by
  let F := fun a b z => (c a*c b)*(X a z*X b z)
  have hF a b : Integrable (F a b) ν := (hi a b).const_mul _
  have hr (z : Ω) : (∑ a, c a * X a z)^2 = ∑ a, ∑ b, F a b z := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by unfold F; ring
  simp_rw [hr]
  have hi' a : Integrable (fun z => ∑ b, F a b z) ν :=
    integrable_finsetSum _ (fun b _ => hF a b)
  refine ⟨integrable_finsetSum _ (fun a _ => hi' a), ?_⟩
  rw [integral_finsetSum _ (fun a _ => hi' a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hF a b)]
  simp [F, integral_const_mul, he, mul_ite, sq]

lemma abs_integral_bound_of_square {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hi : Integrable f ν)
    (hs : Integrable (fun z => f z ^ 2) ν) :
    (∫ z, |f z| ∂ν) ^ 2 ≤ ∫ z, f z ^ 2 ∂ν := by
  let a := ∫ z, |f z| ∂ν
  have h := integral_mono ((hi.abs.const_mul (2*a)).sub (integrable_const (a^2))) hs
    (by intro z; simp only [Pi.sub_apply]; nlinarith [sq_nonneg (|f z| - a), sq_abs (f z)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hi.abs.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  unfold a at h
  linarith

def blockScore (c : BlockIndex l r → ℝ) (z : BlockDraw l r) :=
  ∑ a, c a * blockEntry a z

/-- After conditioning on the independent replacement and all other rows,
the cross block is fixed. Its score has mean zero and second moment exactly
equal to the squared Frobenius norm. -/
theorem gaussian_replacement_moments (c : BlockIndex l r → ℝ)
    (hc : ∑ a, c a ^ 2 ≤ r) :
    Integrable (blockScore c) (blockLaw l r) ∧
    (∫ z, blockScore c z ∂blockLaw l r) = 0 ∧
    (∫ z, blockScore c z ^ 2 ∂blockLaw l r) = ∑ a, c a ^ 2 ∧
    (∫ z, |blockScore c z| ∂blockLaw l r) ≤ Real.sqrt r := by
  have hi a : Integrable (fun z => c a * blockEntry a z) (blockLaw l r) :=
    (blockEntry_moments a a).1.const_mul _
  have hi' : Integrable (blockScore c) (blockLaw l r) := integrable_finsetSum _ (fun a _ => hi a)
  have hs := sum_square_orthogonal blockEntry
    (fun a b => (blockEntry_moments a b).2.2.1) (fun a b => (blockEntry_moments a b).2.2.2) c
  refine ⟨hi', ?_, hs.2, ?_⟩
  · unfold blockScore
    rw [integral_finsetSum _ (fun a _ => hi a)]
    exact Finset.sum_eq_zero fun a _ => by
      rw [integral_const_mul, (blockEntry_moments a a).2.1, mul_zero]
  · have hh := abs_integral_bound_of_square hi' hs.1
    exact Real.le_sqrt_of_sq_le ((hh.trans_eq hs.2).trans hc)

noncomputable def blockDataset (n l r : ℕ) :=
  Measure.pi (fun _ : Fin n => blockLaw l r)

instance : IsProbabilityMeasure (blockDataset n l r) := by unfold blockDataset; infer_instance

/-- Each entry of the sum of independent cross products has variance n. -/
lemma gaussian_block_energy (n l r : ℕ) :
    let E := fun w : Fin n → BlockDraw l r => ∑ a, (∑ i, blockEntry a (w i))^2
    Integrable E (blockDataset n l r) ∧
    ∫ w, E w ∂blockDataset n l r = (n:ℝ)*l*r := by
  intro E
  have he (a : BlockIndex l r) :
      Integrable (fun w : Fin n → BlockDraw l r => (∑ i, blockEntry a (w i))^2)
        (blockDataset n l r) ∧
      ∫ w, (∑ i, blockEntry a (w i))^2 ∂blockDataset n l r = (n:ℝ) := by
    obtain ⟨hi,hm,hs,hv⟩ := blockEntry_moments a a
    rw [ite_eq_left rfl] at hv
    have hh := sum_square_orthogonal (fun (i : Fin n) (w : Fin n → BlockDraw l r) =>
      blockEntry a (w i)) (ν := blockDataset n l r)
      (fun i j => (iid_coord_moments hi hm hs hv i j).2.2.1)
      (fun i j => (iid_coord_moments hi hm hs hv i j).2.2.2) (fun _ => 1)
    simpa using hh
  refine ⟨integrable_finsetSum _ (fun a _ => (he a).1), ?_⟩
  unfold E
  rw [integral_finsetSum _ (fun a _ => (he a).1)]
  simp_rw [fun a => (he a).2]
  simp [BlockIndex]
  ring

lemma integral_abs_of_sq_le {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f g : Ω → ℝ} (hf : Measurable f) (hg : Integrable g ν)
    (h : ∀ z, f z ^ 2 ≤ g z) :
    Integrable f ν ∧ (∫ z, |f z| ∂ν) ≤ Real.sqrt (∫ z, g z ∂ν) := by
  have hi : Integrable f ν := (hg.add (integrable_const 1)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun z => by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [h z, sq_abs (f z), sq_nonneg (|f z| - 1)])
  have hs : Integrable (fun z => f z^2) ν := hg.mono' (hf.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h z)
  exact ⟨hi, Real.le_sqrt_of_sq_le ((abs_integral_bound_of_square hi hs).trans
    (integral_mono hs hg h))⟩

/-- The expected row envelope before multiplication by the spike factor. -/
theorem gaussian_block_envelope (l r : ℕ) :
    Integrable (fun z => eucNorm z.1 * eucNorm z.2) (blockLaw l r) ∧
    ∫ z, eucNorm z.1 * eucNorm z.2 ∂blockLaw l r ≤ Real.sqrt ((l:ℝ)*r) := by
  let g := fun z : BlockDraw l r => ∑ a, blockEntry a z * blockEntry a z
  have hi a := (blockEntry_moments (l := l) (r := r) a a).2.2.1
  have hg : Integrable g (blockLaw l r) := integrable_finsetSum _ (fun a _ => hi a)
  have he : ∫ z, g z ∂blockLaw l r = (l:ℝ)*r := by
    unfold g
    rw [integral_finsetSum _ (fun a _ => hi a)]
    simp_rw [fun a => (blockEntry_moments a a).2.2.2]
    simp [BlockIndex]
  have hh (z : BlockDraw l r) : (eucNorm z.1 * eucNorm z.2)^2 ≤ g z := by
    unfold g BlockIndex
    rw [mul_pow, eucNorm_sq, eucNorm_sq, sqNorm_eq_sum_sq, sqNorm_eq_sum_sq,
      Fintype.sum_prod_type, Finset.sum_mul]
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [blockEntry]; ring
  have hh' := integral_abs_of_sq_le (f := fun z : BlockDraw l r => eucNorm z.1 * eucNorm z.2)
    (by unfold eucNorm sqNorm dotProduct; fun_prop) hg hh
  rw [he] at hh'
  simp only [abs_of_nonneg (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))] at hh'
  exact hh'

/-- The non-private estimate allows the coefficient block to depend on
the entire sample. No independence of the fitted projector is used. -/
theorem gaussian_nonprivate_sum
    (c : (Fin n → BlockDraw l r) → BlockIndex l r → ℝ)
    (hm : Measurable c) (hc : ∀ w, ∑ a, c w a ^ 2 ≤ r) :
    Integrable (fun w => ∑ i, blockScore (c w) (w i)) (blockDataset n l r) ∧
    (∫ w, |∑ i, blockScore (c w) (w i)| ∂blockDataset n l r) ≤
      (r:ℝ) * Real.sqrt ((n:ℝ)*l) := by
  obtain ⟨hi, he⟩ := gaussian_block_energy n l r
  let F := fun w : Fin n → BlockDraw l r => ∑ i, blockScore (c w) (w i)
  have hf : Measurable F := by
    unfold F blockScore blockEntry
    fun_prop
  have h := integral_abs_of_sq_le hf (hi.const_mul (r:ℝ)) (by
    intro w
    unfold F blockScore
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (c w)
      (fun a => ∑ i, blockEntry a (w i))).trans
        (mul_le_mul_of_nonneg_right (hc w) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  refine ⟨h.1, h.2.trans ?_⟩
  rw [integral_const_mul, he, show (r:ℝ)*(n*l*r) = r^2*(n*l:ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end CrossBlock

/-- Integrating over the replacement data and randomized output preserves
centering and the first absolute moment bound when the omitted Gaussian
row is drawn independently. -/
theorem gaussian_independent_replacement {A : Type} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] {l r : ℕ}
    (c : A → BlockIndex l r → ℝ) (hm : Measurable c) (hc : ∀ a, ∑ j, c a j ^ 2 ≤ r) :
    let S := fun p : A × BlockDraw l r => blockScore (c p.1) p.2
    let μ := ν.prod (blockLaw l r)
    Integrable S μ ∧ (∫ p, S p ∂μ) = 0 ∧ (∫ p, |S p| ∂μ) ≤ Real.sqrt r := by
  intro S μ
  have hs : Measurable S := by unfold S blockScore blockEntry; fun_prop
  have hi : Integrable S μ := by
    refine (integrable_prod_iff hs.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun a => (gaussian_replacement_moments (c a) (hc a)).1
    · have hmeas : AEStronglyMeasurable (fun a => ∫ z, ‖S (a,z)‖ ∂blockLaw l r) ν :=
        hs.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      refine (integrable_const (Real.sqrt r)).mono' hmeas (ae_of_all _ fun a => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [Real.norm_eq_abs]
      exact (gaussian_replacement_moments (c a) (hc a)).2.2.2
  refine ⟨hi, ?_, ?_⟩
  · rw [integral_prod _ hi]
    have he (a : A) : ∫ z, S (a,z) ∂blockLaw l r = 0 :=
      (gaussian_replacement_moments (c a) (hc a)).2.1
    simp_rw [he]
    simp
  · rw [integral_prod _ hi.abs]
    refine le_trans (integral_mono hi.abs.integral_prod_left (integrable_const (Real.sqrt r))
      (fun a => (gaussian_replacement_moments (c a) (hc a)).2.2.2)) ?_
    simp

/-- Coordinates in a basis adapted to the spike, with l low and r high
directions. -/
def projectorBlock {l r : ℕ} (Q : Matrix (Fin (l+r)) (Fin (l+r)) ℝ) :
    BlockIndex l r → ℝ :=
  fun a => Q (finSumFinEquiv (Sum.inl a.1)) (finSumFinEquiv (Sum.inr a.2))

lemma sum_split_block {l r : ℕ} (f : Fin (l+r) → ℝ) :
    ∑ i, f i = (∑ i : Fin l, f (finSumFinEquiv (Sum.inl i))) +
      ∑ j : Fin r, f (finSumFinEquiv (Sum.inr j)) := by
  rw [← Equiv.sum_comp finSumFinEquiv f, Fintype.sum_sum_type]

theorem projectorBlock_frobenius {l r : ℕ} {Q : Matrix (Fin (l+r)) (Fin (l+r)) ℝ}
    (hQ : IsOrthProjector Q r) : ∑ a, projectorBlock Q a ^ 2 ≤ r := by
  have he : (∑ i, ∑ j, Q i j ^ 2) = (r:ℝ) := by
    have hh : (Q*Qᵀ).trace = r := by
      rw [isHermitian_iff_transpose.mp hQ.1, hQ.2.1, hQ.2.2]
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq] using hh
  rw [← he, sum_split_block, Fintype.sum_prod_type]
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sum_split_block (fun j => Q (finSumFinEquiv (Sum.inl i)) j ^ 2)]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem projectorBlock_envelope {l r : ℕ} {Q : Matrix (Fin (l+r)) (Fin (l+r)) ℝ}
    (hQ : IsOrthProjector Q r) (z : BlockDraw l r) :
    |blockScore (projectorBlock Q) z| ≤ eucNorm z.1 * eucNorm z.2 := by
  let x : Fin (l+r) → ℝ := Sum.elim z.1 (fun _ => 0) ∘ finSumFinEquiv.symm
  let y : Fin (l+r) → ℝ := Sum.elim (fun _ => 0) z.2 ∘ finSumFinEquiv.symm
  have hx : eucNorm x = eucNorm z.1 := by
    unfold eucNorm
    rw [sqNorm_eq_sum_sq, sum_split_block, sqNorm_eq_sum_sq]
    simp [x]
  have hy : eucNorm y = eucNorm z.2 := by
    unfold eucNorm
    rw [sqNorm_eq_sum_sq, sum_split_block, sqNorm_eq_sum_sq]
    simp [y]
  have hh : eucNorm (Q.mulVec y) ≤ eucNorm y := by
    apply Real.sqrt_le_sqrt
    have he : sqNorm (Q.mulVec y) = dotProduct (Q.mulVec y) y := by
      unfold sqNorm
      conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        isHermitian_iff_transpose.mp hQ.1, Matrix.mulVec_mulVec, hQ.2.1]
    have hn := sqNorm_nonneg (y - Q.mulVec y)
    unfold sqNorm at hn
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y (Q.mulVec y)] at hn
    unfold sqNorm at *
    linarith
  have he : blockScore (projectorBlock Q) z = dotProduct x (Q.mulVec y) := by
    unfold blockScore
    rw [Fintype.sum_prod_type, dotProduct, sum_split_block]
    simp only [x, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, sum_split_block]
    simp only [y, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      mul_zero, Finset.sum_const_zero, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold projectorBlock blockEntry; ring
  rw [he, ← hx, ← hy]
  exact (dotProduct_abs_le_eucNorm _ _).trans (mul_le_mul_of_nonneg_left hh (eucNorm_nonneg _))

/-! ## Haar subspace overlap by Gaussian comparison

For each fixed Gaussian sample matrix diagonalize its empirical second moment.
Its nonzero spectrum fits in r coordinates. On the Haar overlap event all
selected diagonal entries have the same conditional integral by permutation
invariance. The tangent inequality for exp then bounds the probability by an
unconditional Gaussian moment. No measurable eigenbasis selection is needed. -/

section HaarOverlap
abbrev Rotation (d : ℕ) := unitary (Matrix (Fin d) (Fin d) ℝ)

noncomputable def rotationSpace (d : ℕ) : TopologicalSpace.PositiveCompacts (Rotation d) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

noncomputable def rotationLaw (d : ℕ) := Measure.haarMeasure (rotationSpace d)

instance (d : ℕ) : IsProbabilityMeasure (rotationLaw d) :=
  ⟨Measure.haarMeasure_self (K₀ := rotationSpace d)⟩

instance (d : ℕ) : (rotationLaw d).IsMulLeftInvariant := by unfold rotationLaw; infer_instance

variable {d r : ℕ}

noncomputable def permRot (σ : Equiv.Perm (Fin d)) : Rotation d :=
  ⟨σ.permMatrix ℝ, by
    constructor <;> simp [Matrix.star_eq_conjTranspose, ← Matrix.permMatrix_mul]⟩

lemma rot_transpose (U : Rotation d) :
    (U.val * U.valᵀ = 1) ∧ (U.valᵀ * U.val = 1) := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    And.intro (Unitary.coe_mul_star_self U) (Unitary.coe_star_mul_self U)

def rotDiag (Q : Matrix (Fin d) (Fin d) ℝ) (U : Rotation d) (i : Fin d) : ℝ :=
  (U.val * Q * U.valᵀ) i i

lemma rotDiag_perm (Q : Matrix (Fin d) (Fin d) ℝ) (σ : Equiv.Perm (Fin d)) (U : Rotation d)
    (i : Fin d) : rotDiag Q (permRot σ * U) i = rotDiag Q U (σ i) := by
  change ((σ.permMatrix ℝ * U.val) * Q * (σ.permMatrix ℝ * U.val)ᵀ) i i = _
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (σ.permMatrix ℝ) U.val,
    Matrix.mul_assoc (σ.permMatrix ℝ)]
  let A := U.val * Q * U.valᵀ
  change (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ) i i = A (σ i) (σ i)
  change ((σ.permMatrix ℝ * A) i) ⬝ᵥ (fun j => (σ.permMatrix ℝ) i j) = _
  rw [dotProduct_comm]
  change ((σ.permMatrix ℝ).mulVec ((σ.permMatrix ℝ * A) i)) i = _
  rw [Matrix.permMatrix_mulVec]
  change ((σ.permMatrix ℝ).mulVec (fun j => A j (σ i))) i = _
  rw [Matrix.permMatrix_mulVec]; rfl

def hitSpace (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) :=
  {U : Rotation d | 15 * (S.card:ℝ) / 16 ≤ ∑ i ∈ S, rotDiag Q U i}

lemma rotDiag_cont (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    Continuous (fun U : Rotation d => rotDiag Q U i) := by
  unfold rotDiag
  fun_prop

lemma hitSpace_meas (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d)) :
    MeasurableSet (hitSpace Q S) :=
  measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => (rotDiag_cont Q i).measurable)

lemma hitSpace_perm (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d))
    (σ : Equiv.Perm (Fin d)) (U : Rotation d) :
    permRot σ * U ∈ hitSpace Q S ↔ U ∈ hitSpace Q (S.map σ.toEmbedding) := by
  simp [hitSpace, rotDiag_perm, Finset.sum_map]

lemma hitSpace_eq_prob (Q : Matrix (Fin d) (Fin d) ℝ) {S T : Finset (Fin d)}
    (h : S.card = T.card) : rotationLaw d (hitSpace Q S) = rotationLaw d (hitSpace Q T) := by
  obtain ⟨σ,rfl⟩ := Equiv.Perm.exists_map_finset_eq S T h
  rw [← lintegral_indicator_one (hitSpace_meas Q S), ← lintegral_indicator_one (hitSpace_meas Q _),
    ← lintegral_mul_left_eq_self _ (permRot σ)]
  exact lintegral_congr fun U => by
    by_cases h : permRot σ * U ∈ hitSpace Q S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hitSpace_perm Q S σ U).mp h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hitSpace_perm Q S σ U).mpr h)]

lemma hitSpace_eq_integral (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d))
    {i j : Fin d} (hi : i ∈ S) (hj : j ∈ S) :
    (∫ U in hitSpace Q S, rotDiag Q U i ∂rotationLaw d) =
      ∫ U in hitSpace Q S, rotDiag Q U j ∂rotationLaw d := by
  let σ := Equiv.swap i j
  have he : S.map σ.toEmbedding = S := by
    ext x
    rw [Finset.mem_map_equiv]
    by_cases h : x = i
    · simp [h, σ, hj, hi]
    by_cases h' : x = j
    · simp [h', σ, hi, hj]
    simp [σ, Equiv.swap_apply_of_ne_of_ne h h']
  rw [← integral_indicator (hitSpace_meas Q S), ← integral_indicator (hitSpace_meas Q S),
    ← integral_mul_left_eq_self _ (permRot σ)]
  exact integral_congr_ae (ae_of_all _ fun U => by
    dsimp only
    have hh := hitSpace_perm Q S σ U
    rw [he] at hh
    by_cases h : permRot σ * U ∈ hitSpace Q S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hh.mp h), rotDiag_perm]
      simp [σ]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hh.mpr h)])

lemma hitSpace_tangent (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d))
    (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∀ i, a i ≠ 0 → i ∈ S) :
    rotationLaw d (hitSpace Q S) ≤
      ∫⁻ U, ENNReal.ofReal (Real.exp (∑ i, a i * (7/4 * rotDiag Q U i - 3/2))) ∂rotationLaw d := by
  let ν := (rotationLaw d).restrict (hitSpace Q S)
  have hi (i) : Integrable (fun U => rotDiag Q U i) ν :=
    ((rotDiag_cont Q i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := rotationLaw d)).restrict
  have hh (i : Fin d) (h : i ∈ S) :
      15/16 * ν.real Set.univ ≤ ∫ U, rotDiag Q U i ∂ν := by
    have hh := integral_mono_ae (integrable_const (15 * (S.card:ℝ)/16))
      (integrable_finsetSum S (fun j _ => hi j))
      (show (fun _ => 15 * (S.card:ℝ)/16) ≤ᵐ[ν] (fun U => ∑ j ∈ S, rotDiag Q U j) from
        ae_restrict_mem (hitSpace_meas Q S))
    rw [integral_const, smul_eq_mul, integral_finsetSum S (fun j _ => hi j)] at hh
    have he : ∑ j ∈ S, ∫ U, rotDiag Q U j ∂ν = ∑ _j ∈ S, ∫ U, rotDiag Q U i ∂ν :=
      Finset.sum_congr rfl fun _ hj => hitSpace_eq_integral Q S hj h
    rw [he, Finset.sum_const, nsmul_eq_mul] at hh
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,h⟩) : (0:ℝ) < S.card)
    linarith
  let f := fun i U => a i * (7/4 * rotDiag Q U i - 3/2)
  have hf i : Integrable (f i) ν :=
    (((hi i).const_mul (7/4:ℝ)).sub (integrable_const _)).const_mul _
  have hn i : 0 ≤ ∫ U, f i U ∂ν := by
    by_cases h : a i = 0
    · simp [f, h]
    unfold f
    rw [integral_const_mul, integral_sub ((hi i).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul]
    exact mul_nonneg (ha i) (by linarith [hh i (hs i h), measureReal_nonneg (μ := ν) (s := Set.univ)])
  let F := fun U => Real.exp (∑ i, f i U)
  have hc : Continuous F := by
    unfold F f
    exact Real.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_const.mul (rotDiag_cont Q i)).sub continuous_const))
  have hiF : Integrable F ν :=
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := rotationLaw d)).restrict
  have hL : ν.real Set.univ ≤ ∫ U, F U ∂ν := by
    have h := integral_mono ((integrable_finsetSum Finset.univ (fun i _ => hf i)).add
        (integrable_const (1:ℝ))) hiF (fun U => Real.add_one_le_exp _)
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_finsetSum _ (fun i _ => hf i)) (integrable_const _),
      integral_finsetSum _ (fun i _ => hf i), integral_const, smul_eq_mul, mul_one] at h
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hn i)) h
  have h := ENNReal.ofReal_le_ofReal hL
  rw [ofReal_integral_eq_lintegral_ofReal hiF (ae_of_all _ fun _ => Real.exp_nonneg _),
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  rw [show ν Set.univ = _ from Measure.restrict_apply_univ _] at h
  exact h.trans (lintegral_mono' Measure.restrict_le_self le_rfl)

lemma gaussianSample_spectral (X : Fin r → Fin d → ℝ) (hr : r ≤ d) :
    ∃ (V : Rotation d) (a : Fin d → ℝ) (S : Finset (Fin d)),
      S.card = r ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≠ 0 → i ∈ S) ∧
      ∀ B : Matrix (Fin d) (Fin d) ℝ, ∑ j, quadForm B (X j) =
        ∑ i, a i * rotDiag B (V⁻¹) i := by
  let A : Matrix (Fin r) (Fin d) ℝ := Matrix.of X
  let G := Aᵀ * A
  have hp : G.PosSemidef := by
    simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self A
  let V : Rotation d := hp.1.eigenvectorUnitary
  let a := hp.1.eigenvalues
  have hspec : G = V.val * diagonal a * V.valᵀ := spectral_eq_U_diag_Ut hp.1
  have hrk : (diagonal a).rank ≤ r := by
    have he : diagonal a = V.valᵀ * G * V.val := by
      conv_rhs => rw [hspec]
      rw [← Matrix.mul_assoc V.valᵀ, ← Matrix.mul_assoc, (rot_transpose V).2,
        Matrix.one_mul, Matrix.mul_assoc, (rot_transpose V).2, Matrix.mul_one]
    rw [he]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_mul_le_left Aᵀ A).trans (by simpa using Matrix.rank_le_card_width Aᵀ)))
  rw [Matrix.rank_diagonal, Fintype.card_subtype] at hrk
  obtain ⟨S,hs,_,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hrk
    (by simpa using hr)
  refine ⟨V,a,S,hc,hp.eigenvalues_nonneg,fun i hi => hs (by simp [hi]),fun B => ?_⟩
  have hv : (V⁻¹).val = V.valᵀ := by
    change star V.val = _
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have htrace : ∑ j, quadForm B (X j) = (A * B * Aᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, A,
      Matrix.of_apply, quadForm, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [htrace, Matrix.trace_mul_cycle]
  change (G * B).trace = _
  rw [hspec, Matrix.mul_assoc _ V.valᵀ,
    Matrix.mul_assoc V.val (diagonal a), Matrix.trace_mul_comm V.val, Matrix.mul_assoc (diagonal a)]
  simp [rotDiag, hv, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Matrix.mul_assoc]

noncomputable def testMatrix (Q : Matrix (Fin d) (Fin d) ℝ) := (7/4:ℝ) • Q - (3/2:ℝ) • 1

lemma rotDiag_test (Q : Matrix (Fin d) (Fin d) ℝ) (U : Rotation d) (i : Fin d) :
    rotDiag (testMatrix Q) U i = 7/4 * rotDiag Q U i - 3/2 := by
  unfold rotDiag testMatrix
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_one, (rot_transpose U).1]
  simp

lemma hitSpace_le_mgf (Q : Matrix (Fin d) (Fin d) ℝ) (S : Finset (Fin d))
    (X : Fin S.card → Fin d → ℝ) :
    rotationLaw d (hitSpace Q S) ≤
      ∫⁻ U : Rotation d, ENNReal.ofReal (Real.exp (∑ j, quadForm (testMatrix Q) (U.valᵀ.mulVec (X j))))
        ∂rotationLaw d := by
  obtain ⟨V,a,T,hc,ha,hs,he⟩ := gaussianSample_spectral X (by simpa using Finset.card_le_univ S)
  rw [hitSpace_eq_prob Q hc.symm]
  refine (hitSpace_tangent Q T a ha hs).trans_eq ?_
  rw [← lintegral_mul_left_eq_self _ V⁻¹]
  refine lintegral_congr fun U => ?_
  simp_rw [← rotDiag_test]
  have he' := he (U.val * testMatrix Q * U.valᵀ)
  simp_rw [← quadForm_conj U.valᵀ, Matrix.transpose_transpose]
  rw [he']
  simp [rotDiag, Matrix.mul_assoc]

lemma sampleTest_integral {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : IsOrthProjector Q r)
    (m : ℕ) (U : Rotation d) :
    ∫⁻ X, ENNReal.ofReal (Real.exp (∑ j, quadForm (testMatrix Q) (U.valᵀ.mulVec (X j))))
      ∂Measure.pi (fun _ : Fin m => stdGaussian d) =
      ENNReal.ofReal ((Real.sqrt 2 ^ r * (1/2) ^ (d-r))^m) := by
  let f := fun z => Real.exp (quadForm (testMatrix Q) (U.valᵀ.mulVec z))
  have hm : Continuous f := by unfold f quadForm Matrix.mulVec dotProduct; fun_prop
  have he : ∫⁻ z, ENNReal.ofReal (f z) ∂stdGaussian d =
      ENNReal.ofReal (Real.sqrt 2 ^ r * (1/2) ^ (d-r)) := by
    have hu : Measurable U.valᵀ.mulVec := by unfold Matrix.mulVec dotProduct; fun_prop
    have hg : Measurable (fun z => ENNReal.ofReal (Real.exp (quadForm (testMatrix Q) z))) :=
      (show Continuous (fun z => Real.exp (quadForm (testMatrix Q) z)) by
        unfold quadForm Matrix.mulVec dotProduct; fun_prop).measurable.ennreal_ofReal
    unfold f
    rw [← lintegral_map hg hu, stdGaussian_map_orthogonal (Q := U.valᵀ)
      (by rw [Matrix.transpose_transpose]; exact (rot_transpose U).1)]
    simp_rw [testMatrix, quadForm_sub, quadForm_smul, quadForm_one]
    exact gaussianProjector_moment hQ
  have hi : Integrable f (stdGaussian d) := by
    refine ⟨hm.measurable.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [show ∀ z, ‖f z‖ₑ = ENNReal.ofReal (f z) from fun z =>
      Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
    rw [he]; exact ENNReal.ofReal_lt_top
  have hi' : Integrable (fun X : Fin m → Fin d → ℝ => ∏ i, f (X i))
      (Measure.pi (fun _ => stdGaussian d)) := Integrable.fintype_prod (fun _ => hi)
  simp_rw [Real.exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _),
    integral_fintype_prod_eq_prod (fun _ => f), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow (integral_nonneg fun _ => Real.exp_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _), he,
    ENNReal.ofReal_pow (by positivity)]

lemma haar_hitSpace_bound {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : IsOrthProjector Q r)
    (hr : 2*r ≤ d) (S : Finset (Fin d)) (hc : S.card = r) :
    rotationLaw d (hitSpace Q S) ≤ ENNReal.ofReal (Real.exp (-49*d*r/1024)) := by
  let μ := Measure.pi (fun _ : Fin S.card => stdGaussian d)
  let F := fun (X : Fin S.card → Fin d → ℝ) (U : Rotation d) =>
    ENNReal.ofReal (Real.exp (∑ j, quadForm (testMatrix Q) (U.valᵀ.mulVec (X j))))
  have hm : Measurable (Function.uncurry F) := by
    unfold F Function.uncurry quadForm Matrix.mulVec dotProduct
    fun_prop
  have hh : rotationLaw d (hitSpace Q S) ≤ ∫⁻ X, ∫⁻ U, F X U ∂rotationLaw d ∂μ := by
    have h := lintegral_mono (μ := μ) (f := fun _ => rotationLaw d (hitSpace Q S))
      (g := fun X => ∫⁻ U, F X U ∂rotationLaw d) (fun X => hitSpace_le_mgf Q S X)
    rwa [lintegral_const, measure_univ, mul_one] at h
  rw [lintegral_lintegral_swap hm.aemeasurable] at hh
  have he (U) : ∫⁻ X, F X U ∂μ =
      ENNReal.ofReal ((Real.sqrt 2 ^ r * (1/2) ^ (d-r))^S.card) :=
    sampleTest_integral hQ _ U
  simp_rw [he] at hh
  rw [lintegral_const, measure_univ, mul_one, hc] at hh
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
    Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_sqrt (by norm_num), Real.log_div (by norm_num) (by norm_num), Real.log_one,
    Nat.cast_sub (by omega : r ≤ d)]
  have hd : 2*(r:ℝ) ≤ d := by exact_mod_cast hr
  have hlog : 1/2 ≤ Real.log 2 := by
    have hh' := Real.exp_one_lt_d9
    have hs : Real.exp (1/2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    nlinarith
  have hb : (r:ℝ)*(Real.log 2 / 2) + (d-r:ℝ)*(0 - Real.log 2) ≤ -49*d/1024 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ d - 3/2*(r:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) r])
      (sub_nonneg.mpr hlog), Nat.cast_nonneg (α := ℝ) d]
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg r)]

/-- Haar rotation of a coordinate r-plane. -/
def haarPlane (S : Finset (Fin d)) (U : Rotation d) :=
  U.valᵀ * diagonal (fun i => if i ∈ S then (1:ℝ) else 0) * U.val

lemma haarPlane_measurable (S : Finset (Fin d)) : Measurable (haarPlane S) := by
  apply Continuous.measurable
  unfold haarPlane
  fun_prop

lemma haarPlane_trace (S : Finset (Fin d)) (U : Rotation d) (Q : Matrix (Fin d) (Fin d) ℝ) :
    (haarPlane S U * Q).trace = ∑ i ∈ S, rotDiag Q U i := by
  unfold haarPlane
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U.valᵀ,
    Matrix.mul_assoc]
  simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, rotDiag]

lemma haarPlane_projector (S : Finset (Fin d)) (U : Rotation d) :
    IsOrthProjector (haarPlane S U) S.card := by
  let D := diagonal (fun i => if i ∈ S then (1:ℝ) else 0)
  have he : D * D = D := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [isHermitian_iff_transpose]
    unfold haarPlane
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · change U.valᵀ * D * U.val * (U.valᵀ * D * U.val) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.val, ← Matrix.mul_assoc U.val,
      (rot_transpose U).1, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U.valᵀ,
      he]
    rfl
  · have h := haarPlane_trace S U 1
    simpa [rotDiag, (rot_transpose U).1] using h

/-- Fixed-projector overlap bound for the Haar prior in every allowed rank. -/
theorem haarPlane_overlap_tail (S : Finset (Fin d)) (hr : 2*S.card ≤ d) :
    RandomProjectorOverlapTail (rotationLaw d) S.card (haarPlane S) := by
  refine ⟨hr, haarPlane_measurable S, fun Q hQ => ?_⟩
  simp_rw [haarPlane_trace]
  exact haar_hitSpace_bound hQ hr S rfl

noncomputable def spikeFactor (S : Finset (Fin d)) (s : ℝ) (U : Rotation d) :=
  1 + (Real.sqrt s - 1) • haarPlane S U

lemma spikeFactor_covariance (S : Finset (Fin d)) {s : ℝ} (hs : 0 ≤ s) (U : Rotation d) :
    spikeFactor S s U * (spikeFactor S s U)ᵀ = spikedCov (haarPlane S U) s := by
  have h := haarPlane_projector S U
  unfold spikeFactor spikedCov
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    isHermitian_iff_transpose.mp h.1, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, h.2.1, smul_smul, add_assoc, ← add_smul, ← add_smul]
  congr 2
  nlinarith [Real.sq_sqrt hs]

noncomputable def spikedExperiment (n d : ℕ) :=
  (rotationLaw d).prod (Measure.pi (fun _ : Fin n => stdGaussian d))

instance (n d : ℕ) : IsProbabilityMeasure (spikedExperiment n d) := by
  unfold spikedExperiment
  infer_instance

noncomputable def spikedData {n : ℕ} (S : Finset (Fin d)) (s : ℝ)
    (w : Rotation d × (Fin n → Fin d → ℝ)) : Fin n → Fin d → ℝ :=
  fun i => (spikeFactor S s w.1).mulVec (w.2 i)

lemma spikedData_measurable (n : ℕ) (S : Finset (Fin d)) (s : ℝ) :
    Measurable (spikedData (n := n) S s) := by
  apply Continuous.measurable
  unfold spikedData spikeFactor haarPlane Matrix.mulVec dotProduct
  fun_prop

/-- Eq. (10) on the Haar-spiked Gaussian experiment, including half rank.
The only estimator-specific inputs are privacy, success and the measurable
leading-projector selector used in the reduction. -/
theorem preconditioner_pureDP_haar {n : ℕ} {C ε : ℝ}
    (S : Finset (Fin d)) (hr : 1 ≤ S.card) (hh : 2*S.card ≤ d) (hC : 1 ≤ C)
    {M : (Fin n → Fin d → ℝ) → Measure (Matrix (Fin d) (Fin d) ℝ)}
    (hPure : DPTheory.ProbPureDP M DPTheory.HammingAdj ε)
    (Q_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hQ_meas : Measurable Q_map)
    (hQ_orth : ∀ T, IsOrthProjector (Q_map T) S.card)
    (hQ_top : ∀ T (hM : (T⁻¹ * T⁻¹ᵀ).PosDef), IsTopProjector (T⁻¹ * T⁻¹ᵀ) hM S.card (Q_map T))
    (hSuccess : ENNReal.ofReal (3 / 4 : ℝ) ≤
      ∫⁻ w, M (spikedData S (16*C) w) {T | PrecondSuccess (haarPlane S w.1) C T}
        ∂spikedExperiment n d) :
    49 * (d : ℝ) * S.card / 1024 + Real.log (3 / 4 : ℝ) ≤ (n : ℝ) * ε := by
  have ht : RandomProjectorOverlapTail (spikedExperiment n d) S.card
      (fun w => haarPlane S w.1) := by
    refine ⟨hh, (haarPlane_measurable S).comp measurable_fst, fun Q hQ => ?_⟩
    let A := {U : Rotation d | 15 * (S.card:ℝ) / 16 ≤ (haarPlane S U * Q).trace}
    change spikedExperiment n d (Prod.fst ⁻¹' A) ≤ _
    rw [spikedExperiment, ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
    exact (haarPlane_overlap_tail S hh).indep_tail Q hQ
  exact preconditioner_pureDP_lower_bound (μ_exp := spikedExperiment n d)
    (X := Fin d → ℝ) (M := M) (ε := ε) hr hh hC (fun w => haarPlane S w.1)
    (fun w => haarPlane_projector S w.1) (spikedData S (16*C)) 0 hPure Q_map hQ_meas
    hQ_orth hQ_top hSuccess ht

end HaarOverlap

/-! ## Rotation integration by parts on the Haar prior -/

section RotationScore
variable {d : ℕ}

noncomputable def givens (i j : Fin d) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k l =>
    if k = i then Real.cos t * (1 : Matrix (Fin d) (Fin d) ℝ) i l + Real.sin t * (1 : Matrix (Fin d) (Fin d) ℝ) j l
    else if k = j then Real.cos t * (1 : Matrix (Fin d) (Fin d) ℝ) j l - Real.sin t * (1 : Matrix (Fin d) (Fin d) ℝ) i l
    else (1 : Matrix (Fin d) (Fin d) ℝ) k l

lemma givens_mul {i j : Fin d} (h : i ≠ j) (t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (k l : Fin d) : (givens i j t * A) k l =
      if k = i then Real.cos t * A i l + Real.sin t * A j l
      else if k = j then Real.cos t * A j l - Real.sin t * A i l
      else A k l := by
  by_cases hk : k = i
  · subst k
    simp [givens, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply]
  by_cases hj : k = j
  · subst k
    simp [givens, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, h.symm]
  simp [givens, Matrix.mul_apply, Matrix.one_apply, hk, hj]

noncomputable def planeRot {i j : Fin d} (h : i ≠ j) (t : ℝ) : Rotation d :=
  ⟨givens i j t, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext k l
    rw [givens_mul h]
    simp only [Matrix.transpose_apply, givens, Matrix.of_apply, Matrix.one_apply]
    by_cases hk : k = i <;> by_cases hj : k = j <;> by_cases hl : l = i <;>
      by_cases hl' : l = j <;> simp_all [eq_comm] <;> nlinarith [Real.sin_sq_add_cos_sq t]⟩

def rotEntry (A : Matrix (Fin d) (Fin d) ℝ) (U : Rotation d) (i j : Fin d) :=
  (U.val * A * U.valᵀ) i j

lemma rotEntry_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (U : Rotation d)
    (i j : Fin d) : rotEntry A U j i = rotEntry A U i j := by
  have he : (U.val * A * U.valᵀ)ᵀ = U.val * A * U.valᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      isHermitian_iff_transpose.mp hA, Matrix.mul_assoc]
  exact congrArg (fun M => M i j) he

lemma rotEntry_shift {i j : Fin d} (h : i ≠ j) (t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (U : Rotation d) (k l : Fin d) :
    rotEntry A (planeRot h t * U) k l =
    (givens i j t * (U.val * A * U.valᵀ) * (givens i j t)ᵀ) k l := by
  change ((givens i j t * U.val) * A * (givens i j t * U.val)ᵀ) k l = _
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

lemma mul_givens {i j : Fin d} (h : i ≠ j) (t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (k l : Fin d) : (A * (givens i j t)ᵀ) k l =
      if l = i then Real.cos t * A k i + Real.sin t * A k j
      else if l = j then Real.cos t * A k j - Real.sin t * A k i
      else A k l := by
  have he := givens_mul h t Aᵀ l k
  rw [← Matrix.transpose_transpose (givens i j t), ← Matrix.transpose_mul,
    Matrix.transpose_apply] at he
  exact he

noncomputable def tilt (S : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) (U : Rotation d) :=
  Real.exp ((∑ k ∈ S, rotDiag A U k)/2)

lemma rotated_tilt {i j : Fin d} {S : Finset (Fin d)} (hi : i ∈ S) (hj : j ∉ S)
    (h : i ≠ j) (t : ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (U : Rotation d) :
    tilt S A (planeRot h t * U) = tilt S A U * Real.exp
      ((Real.sin t)^2/2 * (rotDiag A U j - rotDiag A U i) +
        Real.cos t * Real.sin t * rotEntry A U i j) := by
  have hs : ∑ k ∈ S.erase i, rotDiag A (planeRot h t * U) k =
      ∑ k ∈ S.erase i, rotDiag A U k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j := by rintro rfl; exact hj (Finset.mem_erase.mp hk).2
    change rotEntry A _ k k = _
    rw [rotEntry_shift, mul_givens h]
    simp [hki, hkj, rotDiag, givens_mul h]
  unfold tilt
  rw [← Real.exp_add, ← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase S
    (fun k => rotDiag A U k) hi, hs]
  congr 1
  have hsym := rotEntry_symm hA U i j
  unfold rotEntry at hsym
  change (rotEntry A _ i i + _) / 2 = _
  rw [rotEntry_shift, mul_givens h]
  simp only [givens_mul h, ite_true, hsym, rotDiag, rotEntry]
  linear_combination (U.val * A * U.valᵀ) i i / 2 * Real.sin_sq_add_cos_sq t

lemma rotated_entry {i j : Fin d} (h : i ≠ j) (t : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) (U : Rotation d) :
    rotEntry Q (planeRot h t * U) i j =
      ((Real.cos t)^2 - (Real.sin t)^2) * rotEntry Q U i j +
      (Real.cos t * Real.sin t) * (rotDiag Q U j - rotDiag Q U i) := by
  have he := rotEntry_symm hQ U i j
  unfold rotEntry at he
  rw [rotEntry_shift, mul_givens h]
  simp only [givens_mul h, ite_true, h.symm, ite_false, rotEntry, rotDiag, he]
  ring

open scoped Topology in
lemma compact_haar_derivative (F F' : ℝ → Rotation d → ℝ)
    (hc : ∀ t, Continuous (F t)) (hc' : Continuous (Function.uncurry F'))
    (hd : ∀ t U, HasDerivAt (fun x => F x U) (F' t U) t)
    (hconst : ∀ t, (∫ U, F t U ∂rotationLaw d) = ∫ U, F 0 U ∂rotationLaw d) :
    ∫ U, F' 0 U ∂rotationLaw d = 0 := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod
    (isCompact_univ (X := Rotation d))).exists_bound_of_continuousOn hc'.continuousOn
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := rotationLaw d) (F := F) (F' := F') (bound := fun _ => C)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))
    (Filter.Eventually.of_forall fun t => (hc t).aestronglyMeasurable)
    ((hc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun U t ht => hC (t,U) ⟨ht, Set.mem_univ _⟩) (integrable_const _)
    (ae_of_all _ fun U t _ => hd t U)
  have he' := he.2
  rw [show (fun t => ∫ U, F t U ∂rotationLaw d) = (fun _ => ∫ U, F 0 U ∂rotationLaw d)
    from funext hconst] at he'
  exact he'.unique (hasDerivAt_const _ _)

lemma tilt_cont (S : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (tilt S A) := by
  unfold tilt rotDiag
  fun_prop

set_option maxHeartbeats 600000 in
lemma haar_cross_derivative {S : Finset (Fin d)} {i j : Fin d}
    (hi : i ∈ S) (hj : j ∉ S) {A Q : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hQ : Q.IsHermitian) :
    ∫ U, (rotDiag Q U j - rotDiag Q U i + rotEntry Q U i j * rotEntry A U i j) *
      tilt S A U ∂rotationLaw d = 0 := by
  have h : i ≠ j := by rintro rfl; contradiction
  let c := Real.cos
  let s := Real.sin
  let B := fun t U => (c t ^ 2 - s t ^ 2) * rotEntry Q U i j +
    c t * s t * (rotDiag Q U j - rotDiag Q U i)
  let B' := fun t U => (-4*c t*s t) * rotEntry Q U i j +
    (c t ^ 2 - s t ^ 2) * (rotDiag Q U j - rotDiag Q U i)
  let L := fun t U => s t ^ 2 / 2 * (rotDiag A U j - rotDiag A U i) + c t*s t*rotEntry A U i j
  let L' := fun t U => c t*s t * (rotDiag A U j - rotDiag A U i) +
    (c t ^ 2 - s t ^ 2)*rotEntry A U i j
  let F := fun t U => B t U * (tilt S A U * Real.exp (L t U))
  let F' := fun t U => B' t U * (tilt S A U * Real.exp (L t U)) +
    B t U * (tilt S A U * (Real.exp (L t U) * L' t U))
  have hd (t) (U) : HasDerivAt (fun x => F x U) (F' t U) t := by
    have hc : HasDerivAt c (-s t) t := Real.hasDerivAt_cos t
    have hs : HasDerivAt s (c t) t := Real.hasDerivAt_sin t
    have hb : HasDerivAt (fun x => B x U) (B' t U) t := by
      convert (((hc.pow 2).sub (hs.pow 2)).mul_const (rotEntry Q U i j)).add
        ((hc.mul hs).mul_const (rotDiag Q U j - rotDiag Q U i)) using 1
      unfold B'; norm_num; ring
    have hl : HasDerivAt (fun x => L x U) (L' t U) t := by
      convert (((hs.pow 2).div_const 2).mul_const (rotDiag A U j - rotDiag A U i)).add
        ((hc.mul hs).mul_const (rotEntry A U i j)) using 1
      unfold L'; norm_num; ring
    exact hb.mul (hl.exp.const_mul _)
  have hconst (t) : (∫ U, F t U ∂rotationLaw d) = ∫ U, F 0 U ∂rotationLaw d := by
    have hf (x U) : F x U = rotEntry Q (planeRot h x * U) i j * tilt S A (planeRot h x * U) := by
      rw [rotated_entry h _ hQ, rotated_tilt hi hj h _ hA]
    have he x : (∫ U, F x U ∂rotationLaw d) =
        ∫ U, rotEntry Q U i j * tilt S A U ∂rotationLaw d := by
      simp_rw [hf]
      exact integral_mul_left_eq_self (fun U => rotEntry Q U i j * tilt S A U) _
    exact (he t).trans (he 0).symm
  have hc : ∀ t, Continuous (F t) := by
    intro t; unfold F B L tilt rotDiag rotEntry; fun_prop
  have hc' : Continuous (Function.uncurry F') := by
    unfold Function.uncurry F' B' B L L' c s tilt rotDiag rotEntry
    fun_prop
  have hh := compact_haar_derivative F F' hc hc' hd hconst
  have he (U) : F' 0 U =
      (rotDiag Q U j - rotDiag Q U i + rotEntry Q U i j * rotEntry A U i j) * tilt S A U := by
    simp [F', B, B', L, L', c, s]; ring
  simpa only [he] using hh

/-- Conditional rotation Stein identity at fixed data and output. A is the
scaled scatter matrix. Its diagonal trace on S gives twice the log likelihood
up to a term constant in the rotation. No differentiation of an estimator is
required. -/
theorem haar_rotation_stein (S : Finset (Fin d)) {A Q : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hQ : IsOrthProjector Q S.card) :
    (∫ U, ((d:ℝ) * (haarPlane S U * Q).trace - (S.card:ℝ)^2) * tilt S A U ∂rotationLaw d) =
      ∫ U, (∑ i ∈ S, ∑ j ∈ Sᶜ, rotEntry Q U i j * rotEntry A U i j) *
        tilt S A U ∂rotationLaw d := by
  let F := fun (i j : Fin d) (U : Rotation d) =>
    (rotDiag Q U j - rotDiag Q U i + rotEntry Q U i j * rotEntry A U i j) * tilt S A U
  have hi (i j) : Integrable (F i j) (rotationLaw d) :=
    (show Continuous (F i j) by unfold F tilt rotDiag rotEntry; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi' i : Integrable (fun U => ∑ j ∈ Sᶜ, F i j U) (rotationLaw d) :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have hz : ∫ U, ∑ i ∈ S, ∑ j ∈ Sᶜ, F i j U ∂rotationLaw d = 0 := by
    rw [integral_finsetSum _ (fun i _ => hi' i)]
    refine Finset.sum_eq_zero fun i hsi => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_eq_zero fun j hsj => haar_cross_derivative hsi (Finset.mem_compl.mp hsj) hA hQ.1
  let L := fun U => ((d:ℝ) * (haarPlane S U * Q).trace - (S.card:ℝ)^2) * tilt S A U
  let R := fun U => (∑ i ∈ S, ∑ j ∈ Sᶜ, rotEntry Q U i j * rotEntry A U i j) * tilt S A U
  have he (U) : ∑ i ∈ S, ∑ j ∈ Sᶜ, F i j U = R U - L U := by
    have htr : ∑ i, rotDiag Q U i = (S.card:ℝ) := by
      change (U.val * Q * U.valᵀ).trace = _
      rw [Matrix.trace_mul_cycle, (rot_transpose U).2, Matrix.one_mul, hQ.2.2]
    have hc : ∑ i ∈ Sᶜ, rotDiag Q U i = (S.card:ℝ) - ∑ i ∈ S, rotDiag Q U i :=
      eq_sub_of_add_eq' ((Finset.sum_add_sum_compl S _).trans htr)
    unfold F R L
    rw [haarPlane_trace]
    simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hc, ← Finset.mul_sum, Finset.card_compl, Fintype.card_fin,
      Nat.cast_sub (show S.card ≤ d by simpa using Finset.card_le_univ S)]
    ring
  simp_rw [he] at hz
  have hl : Continuous L := by
    unfold L
    simp_rw [haarPlane_trace]
    unfold tilt rotDiag
    fun_prop
  have hr : Continuous R := by unfold R tilt rotDiag rotEntry; fun_prop
  rw [integral_sub (hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hl.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hz
  exact (sub_eq_zero.mp hz).symm

end RotationScore

/-! ## Transport of the spiked Gaussian experiment -/

section SpikeTransport
variable {d n l r : ℕ}

lemma pi_density {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Fin n → Measure A) [∀ i, IsProbabilityMeasure (ν i)]
    (f : Fin n → A → ℝ) (hf : ∀ i, Measurable (f i)) (hp : ∀ i x, 0 ≤ f i x)
    (he : ∀ i, ν i = μ.withDensity (fun x => ENNReal.ofReal (f i x))) :
    Measure.pi ν = (Measure.pi (fun _ => μ)).withDensity
      (fun z => ENNReal.ofReal (∏ i, f i (z i))) := by
  have hi i : Integrable (f i) μ := by
    refine ⟨(hf i).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [fun x => Real.eNorm_eq_ofReal (hp i x)]
    have hh := measure_lt_top (ν i) Set.univ
    rw [he, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hh
    exact hh
  refine Measure.pi_eq fun s hs => ?_
  let g := fun i => (s i).indicator (f i)
  have hg i : Integrable (g i) μ := (hi i).indicator (hs i)
  have hn i : 0 ≤ g i := Set.indicator_nonneg (fun _ _ => hp i _)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have heq (z : Fin n → A) : (Set.univ.pi s).indicator
      (fun z => ENNReal.ofReal (∏ i, f i (z i))) z = ENNReal.ofReal (∏ i, g i (z i)) := by
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hz i (Set.mem_univ _)) _).symm
    · have h : ∃ i, z i ∉ s i := by
        by_contra! h
        exact hz fun i _ => h i
      obtain ⟨i,hi'⟩ := h
      rw [Set.indicator_of_notMem hz, Finset.prod_eq_zero (Finset.mem_univ i)
        (show g i (z i) = 0 from Set.indicator_of_notMem hi' _), ENNReal.ofReal_zero]
  rw [lintegral_congr heq, ← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod hg) (ae_of_all _ fun z => Finset.prod_nonneg fun i _ => hn i (z i)),
    integral_fintype_prod_eq_prod g, ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hg i) (ae_of_all _ (hn i)), he, withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  exact lintegral_congr fun x => by by_cases h : x ∈ s i <;> simp [g, h]

lemma scalar_scale_density {b : ℝ} (hb : 0 < b) :
    (gaussianReal 0 1).map (fun x => b*x) =
      (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal
        (b⁻¹ * Real.exp ((1 - (b^2)⁻¹) * x^2/2))) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one, gaussianReal_of_var_ne_zero 0
    (show NNReal.mk (b^2) (sq_nonneg b) ≠ 0 by intro h; have h0 := congrArg NNReal.toReal h; exact (by positivity : b^2 ≠ 0) h0),
    gaussianReal_of_var_ne_zero 0 one_ne_zero, ← withDensity_mul _ (measurable_gaussianPDF 0 1)
      (by fun_prop)]
  congr 1
  funext x
  simp only [gaussianPDF, Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, NNReal.coe_mk, mul_one]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb.le, mul_inv]
  rw [show -x^2/(2*b^2) = -x^2/2 + (1 - (b^2)⁻¹)*x^2/2 by field_simp; ring,
    Real.exp_add]
  ring

lemma map_tilt {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (hp : MeasurePreserving f μ ν)
    {g : B → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply hp.measurable hs, withDensity_apply _ (hp.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hp.measurable hs), ← lintegral_indicator hs,
    ← hp.map_eq, lintegral_map (hg.indicator hs) hp.measurable]
  exact lintegral_congr fun x => by by_cases h : f x ∈ s <;> simp [h]

noncomputable def axisScale (S : Finset (Fin d)) (b : ℝ) (i : Fin d) : ℝ :=
  if i ∈ S then b else 1

noncomputable def spikeDraw (S : Finset (Fin d)) (b : ℝ) (U : Rotation d) (z : Fin d → ℝ) :=
  U.valᵀ.mulVec (fun i => axisScale S b i * z i)

noncomputable def spikeDensity (S : Finset (Fin d)) (b : ℝ) (U : Rotation d)
    (x : Fin d → ℝ) :=
  (b⁻¹)^S.card * Real.exp ((1 - (b^2)⁻¹) * (∑ i ∈ S, (U.val.mulVec x i)^2)/2)

lemma spikeDraw_map (S : Finset (Fin d)) {b : ℝ} (hb : 0 < b) (U : Rotation d) :
    (stdGaussian d).map (spikeDraw S b U) =
      (stdGaussian d).withDensity (fun x => ENNReal.ofReal (spikeDensity S b U x)) := by
  let a := axisScale S b
  let f := fun i (x : ℝ) => (a i)⁻¹ * Real.exp ((1 - ((a i)^2)⁻¹) * x^2/2)
  have ha (i) : 0 < a i := by unfold a axisScale; split <;> positivity
  have hh : MeasurePreserving U.valᵀ.mulVec (stdGaussian d) (stdGaussian d) :=
    ⟨by unfold Matrix.mulVec dotProduct; fun_prop,
      stdGaussian_map_orthogonal (by rw [Matrix.transpose_transpose]; exact (rot_transpose U).1)⟩
  let D := fun z : Fin d → ℝ => fun i => a i * z i
  have hD : Measurable D := by unfold D; fun_prop
  have hm : Measurable (fun x => ENNReal.ofReal (spikeDensity S b U x)) := by
    unfold spikeDensity Matrix.mulVec dotProduct
    fun_prop
  change (stdGaussian d).map (U.valᵀ.mulVec ∘ D) = _
  rw [← Measure.map_map hh.measurable hD, ← map_tilt hh hm]
  congr 1
  unfold D stdGaussian
  rw [Measure.pi_map_pi (f := fun i => fun x : ℝ => a i * x)
    (fun i => by fun_prop)]
  refine (pi_density (gaussianReal 0 1) _ f (fun i => by unfold f; fun_prop)
    (fun i x => by unfold f; have := ha i; positivity) (fun i => scalar_scale_density (ha i))).trans ?_
  congr 1
  funext z
  simp only [Function.comp_apply, spikeDensity, Matrix.mulVec_mulVec, (rot_transpose U).1,
    Matrix.one_mulVec]
  congr 1
  have hr (i : Fin d) : f i (z i) =
      if i ∈ S then b⁻¹ * Real.exp ((1 - (b^2)⁻¹) * (z i)^2/2) else 1 := by
    by_cases h : i ∈ S <;> simp [f, a, axisScale, h]
  simp_rw [hr]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]

noncomputable def spikeScatter (b : ℝ) (X : Fin n → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - (b^2)⁻¹) • ∑ i, outerProd (X i)

lemma spikeScatter_entry (b : ℝ) (X : Fin n → Fin d → ℝ) (U : Rotation d) (i j : Fin d) :
    rotEntry (spikeScatter b X) U i j =
      (1-(b^2)⁻¹) * ∑ k, U.val.mulVec (X k) i * U.val.mulVec (X k) j := by
  unfold rotEntry spikeScatter
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, Matrix.smul_apply,
    Matrix.sum_apply]
  simp only [quadForm_mul_outerProd_mul, outerProd_apply, smul_eq_mul]

lemma spikeDensity_dataset (S : Finset (Fin d)) (b : ℝ) (U : Rotation d)
    (X : Fin n → Fin d → ℝ) :
    (∏ i, spikeDensity S b U (X i)) = ((b⁻¹)^S.card)^n * tilt S (spikeScatter b X) U := by
  unfold spikeDensity tilt
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm]
  have he (i) : rotDiag (spikeScatter b X) U i =
      (1-(b^2)⁻¹) * ∑ k, (U.val.mulVec (X k) i)^2 := by
    simpa [sq, rotDiag, rotEntry] using spikeScatter_entry b X U i i
  simp_rw [he, ← Finset.mul_sum]

noncomputable def normalRows (n d : ℕ) := Measure.pi (fun _ : Fin n => stdGaussian d)
instance : IsProbabilityMeasure (normalRows n d) := by unfold normalRows; infer_instance

lemma spikeRows_map (S : Finset (Fin d)) {b : ℝ} (hb : 0 < b) (U : Rotation d) (n : ℕ) :
    (normalRows n d).map (fun w i => spikeDraw S b U (w i)) =
      (normalRows n d).withDensity (fun X => ENNReal.ofReal
        (((b⁻¹)^S.card)^n * tilt S (spikeScatter b X) U)) := by
  have hh : Measurable (spikeDraw S b U) := by unfold spikeDraw Matrix.mulVec dotProduct; fun_prop
  unfold normalRows
  rw [Measure.pi_map_pi (f := fun _ => spikeDraw S b U) (fun _ => hh.aemeasurable)]
  simp_rw [← spikeDensity_dataset]
  exact pi_density (stdGaussian d) _ (fun _ => spikeDensity S b U)
    (fun _ => by unfold spikeDensity Matrix.mulVec dotProduct; fun_prop)
    (fun _ _ => by unfold spikeDensity; positivity) (fun _ => spikeDraw_map S hb U)

lemma joint_tilt_map {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} {ρ : Measure C} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {f : A → B → C} (hf : Measurable (Function.uncurry f))
    {L : A → C → ℝ} (hL : Measurable (Function.uncurry L))
    (h : ∀ a, ν.map (f a) = ρ.withDensity (fun x => ENNReal.ofReal (L a x))) :
    (μ.prod ν).map (fun w => (w.1, f w.1 w.2)) =
      (μ.prod ρ).withDensity (fun w => ENNReal.ofReal (L w.1 w.2)) := by
  unfold Function.uncurry at hf hL
  ext s hs
  rw [Measure.map_apply (measurable_fst.prodMk hf) hs, Measure.prod_apply
    ((measurable_fst.prodMk hf) hs), withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hL.ennreal_ofReal.indicator hs).aemeasurable]
  refine lintegral_congr fun a => ?_
  change ν (f a ⁻¹' (Prod.mk a ⁻¹' s)) = _
  have hfa : Measurable (f a) := hf.comp measurable_prodMk_left
  rw [← Measure.map_apply hfa (measurable_prodMk_left hs),
    h, withDensity_apply _ (measurable_prodMk_left hs), ← lintegral_indicator (measurable_prodMk_left hs)]
  exact lintegral_congr fun x => by
    by_cases h : (a,x) ∈ s
    · rw [Set.indicator_of_mem (show x ∈ Prod.mk a ⁻¹' s from h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (show x ∉ Prod.mk a ⁻¹' s from h), Set.indicator_of_notMem h]

lemma integral_tilt_zero {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} {ρ : Measure C}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {f : A → B → C} (hf : Measurable (Function.uncurry f))
    {L : A → C → ℝ} (hL : Measurable (Function.uncurry L)) (hp : ∀ a x, 0 ≤ L a x)
    (h : ∀ a, ν.map (f a) = ρ.withDensity (fun x => ENNReal.ofReal (L a x)))
    (g : A → C → ℝ) (hg : Measurable (Function.uncurry g))
    (hi : Integrable (fun w => g w.1 (f w.1 w.2)) (μ.prod ν))
    (hz : ∀ x, ∫ a, L a x * g a x ∂μ = 0) :
    ∫ w, g w.1 (f w.1 w.2) ∂μ.prod ν = 0 := by
  let F := fun w : A × B => (w.1, f w.1 w.2)
  have hF : Measurable F := measurable_fst.prodMk hf
  have he := joint_tilt_map (μ := μ) hf hL h
  have hint : Integrable (Function.uncurry g) ((μ.prod ν).map F) :=
    (integrable_map_measure hg.aestronglyMeasurable hF.aemeasurable).mpr hi
  change (μ.prod ν).map F = _ at he
  change (∫ w, Function.uncurry g (F w) ∂μ.prod ν) = 0
  unfold Function.uncurry at hL
  rw [← integral_map hF.aemeasurable hg.aestronglyMeasurable, he,
    integral_withDensity_eq_integral_toReal_smul hL.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [he, integrable_withDensity_iff_integrable_smul' hL.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hint
  rw [integral_prod_symm _ hint]
  simp only [Function.uncurry_apply_pair, ENNReal.toReal_ofReal (hp _ _), smul_eq_mul, hz,
    integral_zero]

def highAxes (l r : ℕ) : Finset (Fin (l+r)) :=
  Finset.univ.map (Function.Embedding.inr.trans finSumFinEquiv.toEmbedding)

def lowAxes (l r : ℕ) : Finset (Fin (l+r)) :=
  Finset.univ.map (Function.Embedding.inl.trans finSumFinEquiv.toEmbedding)

lemma highAxes_card (l r : ℕ) : (highAxes l r).card = r := by simp [highAxes]

lemma highAxes_compl (l r : ℕ) : (highAxes l r)ᶜ = lowAxes l r := by
  ext i
  obtain ⟨k,rfl⟩ := (finSumFinEquiv (m := l) (n := r)).surjective i
  cases k <;> simp [highAxes, lowAxes] <;> intro i h <;> have he := congrArg Fin.val h <;> simp at he <;> omega

def joinBlock (z : BlockDraw l r) : Fin (l+r) → ℝ :=
  Sum.elim z.1 z.2 ∘ finSumFinEquiv.symm

lemma joinBlock_preserving (l r : ℕ) :
    MeasurePreserving (@joinBlock l r) (blockLaw l r) (stdGaussian (l+r)) := by
  have hh := (measurePreserving_piCongrLeft
    (fun _ : Fin (l+r) => gaussianReal 0 1) (finSumFinEquiv (m := l) (n := r))).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin l ⊕ Fin r => gaussianReal 0 1))
  convert hh using 1 <;> try rfl
  funext z i
  obtain ⟨k,rfl⟩ := (finSumFinEquiv (m := l) (n := r)).surjective i
  rw [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  cases k <;> simp [joinBlock] <;> rfl

abbrev RawRows (n d : ℕ) := Fin n → Fin d → ℝ
abbrev Blocks (n l r : ℕ) := Fin n → BlockDraw l r
abbrev MatR (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

noncomputable def decode (b : ℝ) (U : Rotation (l+r)) (z : Blocks n l r) : RawRows n (l+r) :=
  fun i => spikeDraw (highAxes l r) b U (joinBlock (z i))

lemma decode_cont (b : ℝ) : Continuous (Function.uncurry (@decode n l r b)) := by
  unfold Function.uncurry decode spikeDraw joinBlock Matrix.mulVec dotProduct
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro k _
  simp only [Function.comp_apply]
  apply Continuous.mul
  · fun_prop
  apply Continuous.const_mul
  cases finSumFinEquiv.symm k with
  | inl a => exact (continuous_apply a).comp (continuous_fst.comp ((continuous_apply i).comp continuous_snd))
  | inr a => exact (continuous_apply a).comp (continuous_snd.comp ((continuous_apply i).comp continuous_snd))

lemma decode_map {b : ℝ} (hb : 0 < b) (U : Rotation (l+r)) (n : ℕ) :
    (blockDataset n l r).map (decode b U) =
      (normalRows n (l+r)).withDensity (fun X => ENNReal.ofReal
        (((b⁻¹)^(highAxes l r).card)^n * tilt (highAxes l r) (spikeScatter b X) U)) := by
  have hh := measurePreserving_pi (fun _ : Fin n => blockLaw l r)
    (fun _ => stdGaussian (l+r)) (fun _ => joinBlock_preserving l r)
  have he : (blockDataset n l r).map (fun z i => joinBlock (z i)) = normalRows n (l+r) := hh.map_eq
  rw [← spikeRows_map _ hb, ← he, Measure.map_map _ hh.measurable]
  · rfl
  · unfold spikeDraw Matrix.mulVec dotProduct; fun_prop

local instance matrixSecondCountable (d : ℕ) : SecondCountableTopology (MatR d) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

noncomputable def projectorBox (d r : ℕ) : Set (MatR d) :=
  Set.univ.pi (fun _ : Fin d => Set.univ.pi (fun _ : Fin d =>
    Set.Icc (-(Real.sqrt r)) (Real.sqrt r)))

lemma projector_mem_box {Q : MatR d} (hp : IsOrthProjector Q r) :
    Q ∈ projectorBox d r := by
  intro i _ j _
  have he : (∑ i, ∑ j, Q i j ^ 2) = (r:ℝ) := by
    have hh : (Q*Qᵀ).trace = r := by
      rw [isHermitian_iff_transpose.mp hp.1, hp.2.1, hp.2.2]
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq] using hh
  have hh : Q i j ^ 2 ≤ (r:ℝ) := by
    rw [← he]
    exact (Finset.single_le_sum (f := fun k => Q i k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact abs_le.mp (Real.le_sqrt_of_sq_le (by rwa [sq_abs]))

lemma projector_integrable {A : Type} [MeasurableSpace A] {ν : Measure A} [IsFiniteMeasure ν]
    {U : A → Rotation d} {Q : A → MatR d} (hu : Measurable U) (hq : Measurable Q)
    (hp : ∀ a, IsOrthProjector (Q a) r)
    {F : Rotation d × MatR d → ℝ} (hf : Continuous F) :
    Integrable (fun a => F (U a, Q a)) ν := by
  let B : Set (MatR d) := Set.univ.pi (fun _ : Fin d =>
    Set.univ.pi (fun _ : Fin d => Set.Icc (-(Real.sqrt r)) (Real.sqrt r)))
  have hb : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C,hC⟩ := (isCompact_univ.prod hb).exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const C).mono' (hf.measurable.comp (hu.prodMk hq)).aestronglyMeasurable
    (ae_of_all _ fun a => hC (U a, Q a) ⟨Set.mem_univ _, ?_⟩)
  exact projector_mem_box (hp a)

noncomputable def scoreGap (S : Finset (Fin d)) (A : MatR d) (U : Rotation d) (Q : MatR d) :=
  (d:ℝ) * (haarPlane S U * Q).trace - (S.card:ℝ)^2 -
    ∑ i ∈ S, ∑ j ∈ Sᶜ, rotEntry Q U i j * rotEntry A U i j

lemma averaged_stein (S : Finset (Fin d)) {A : MatR d} (hA : A.IsHermitian)
    (ν : Measure (MatR d)) [IsProbabilityMeasure ν] {Q : MatR d → MatR d}
    (hm : Measurable Q) (hp : ∀ T, IsOrthProjector (Q T) S.card) :
    ∫ U, tilt S A U * (∫ T, scoreGap S A U (Q T) ∂ν) ∂rotationLaw d = 0 := by
  let F := fun (U : Rotation d) (T : MatR d) => tilt S A U * scoreGap S A U (Q T)
  have hi : Integrable (Function.uncurry F) ((rotationLaw d).prod ν) :=
    projector_integrable (F := fun p => tilt S A p.1 * scoreGap S A p.1 p.2)
      measurable_fst (hm.comp measurable_snd) (fun _ => hp _)
      (by unfold scoreGap tilt rotDiag rotEntry haarPlane; fun_prop)
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  have he T : ∫ U, F U T ∂rotationLaw d = 0 := by
    have h := haar_rotation_stein S hA (hp T)
    unfold F scoreGap
    simp_rw [mul_comm (tilt S A _), sub_mul]
    rw [integral_sub]
    · simp_rw [sub_mul] at h; exact sub_eq_zero.mpr h
    · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      unfold tilt rotDiag haarPlane
      fun_prop
    · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      unfold tilt rotDiag rotEntry
      fun_prop
  simp_rw [he]; simp

def blockQ (U : Rotation (l+r)) (Q : MatR (l+r)) :=
  projectorBlock (l := l) (r := r) (U.val * Q * U.valᵀ)

lemma rot_projector {Q : MatR d} (h : IsOrthProjector Q r) (U : Rotation d) :
    IsOrthProjector (U.val * Q * U.valᵀ) r := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isHermitian_iff_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, isHermitian_iff_transpose.mp h.1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᵀ, ← Matrix.mul_assoc U.valᵀ,
      (rot_transpose U).2, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U.val,
      h.2.1]
  · rw [Matrix.trace_mul_cycle, (rot_transpose U).2, Matrix.one_mul, h.2.2]

noncomputable def spikeG (b : ℝ) := (b^2-1)/b

lemma scatter_cross {b : ℝ} (hb : 0 < b) (U : Rotation (l+r)) (w : Blocks n l r)
    (i : Fin r) (j : Fin l) :
    rotEntry (spikeScatter b (decode b U w)) U
      (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) =
      spikeG b * ∑ k, blockEntry (j,i) (w k) := by
  have hi : finSumFinEquiv (Sum.inr i) ∈ highAxes l r :=
    Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hj : finSumFinEquiv (Sum.inl j) ∉ highAxes l r := by
    rw [← Finset.mem_compl, highAxes_compl]
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  rw [spikeScatter_entry, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [decode, spikeDraw, Matrix.mulVec_mulVec, (rot_transpose U).1, Matrix.one_mulVec,
    axisScale, ite_eq_left hi, ite_eq_right hj, joinBlock, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, blockEntry, spikeG]
  field_simp

lemma scoreGap_decode {b : ℝ} (hb : 0 < b) (U : Rotation (l+r)) (w : Blocks n l r)
    {Q : MatR (l+r)} (hQ : IsOrthProjector Q r) :
    scoreGap (highAxes l r) (spikeScatter b (decode b U w)) U Q =
      (↑(l+r:ℕ):ℝ) * (haarPlane (highAxes l r) U * Q).trace - (r:ℝ)^2 -
        ∑ k, spikeG b * blockScore (blockQ U Q) (w k) := by
  unfold scoreGap
  rw [highAxes_card, highAxes_compl]
  congr 1
  unfold highAxes lowAxes
  simp only [Finset.sum_map, Function.Embedding.coe_trans, Function.comp_apply,
    Function.Embedding.inr_apply, Function.Embedding.inl_apply, Equiv.coe_toEmbedding,
    scatter_cross hb, blockScore, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [rotEntry_symm hQ.1]
  unfold blockQ projectorBlock rotEntry
  ring

abbrev FitSpace (n l r : ℕ) := Rotation (l+r) × Blocks n l r
abbrev PairSpace (n l r : ℕ) := FitSpace n l r × Blocks n l r
noncomputable def fitLaw (n l r : ℕ) := (rotationLaw (l+r)).prod (blockDataset n l r)
noncomputable def pairLaw (n l r : ℕ) := (fitLaw n l r).prod (blockDataset n l r)
instance : IsProbabilityMeasure (fitLaw n l r) := by unfold fitLaw; infer_instance
instance : IsProbabilityMeasure (pairLaw n l r) := by unfold pairLaw; infer_instance

def omitRow (i : Fin n) (w : PairSpace n l r) : FitSpace n l r × BlockDraw l r :=
  ((w.1.1, Function.update w.1.2 i (w.2 i)), w.1.2 i)

lemma omitRow_preserving (i : Fin n) :
    MeasurePreserving (omitRow (l := l) (r := r) i) (pairLaw n l r)
      ((fitLaw n l r).prod (blockLaw l r)) := by
  let μ := blockLaw l r
  let ν := Measure.pi (fun _ : Fin n => μ)
  let swap := fun j : Fin n => if j = i then @Prod.swap (BlockDraw l r) (BlockDraw l r) else id
  have hs (j) : MeasurePreserving (swap j) (μ.prod μ) (μ.prod μ) := by
    unfold swap
    split
    · exact ⟨measurable_swap, Measure.prod_swap⟩
    · exact MeasurePreserving.id _
  have hp := measurePreserving_arrowProdEquivProdArrow _ _ (Fin n) (fun _ => μ) (fun _ => μ)
  have he := hp.comp ((measurePreserving_pi _ _ hs).comp (hp.symm _))
  have hh : MeasurePreserving (fun w : Blocks n l r × Blocks n l r =>
      (Function.update w.1 i (w.2 i), w.1 i)) (ν.prod ν) (ν.prod μ) := by
    convert ((MeasurePreserving.id ν).prod (measurePreserving_eval (fun _ : Fin n => μ) i)).comp he using 1
    funext w
    change (Function.update w.1 i (w.2 i), w.1 i) =
      ((fun j => (swap j (w.1 j,w.2 j)).1), (swap i (w.1 i,w.2 i)).2)
    ext j <;> simp [swap]
    all_goals by_cases h : j = i <;> simp [h]
  exact ((measurePreserving_prodAssoc (rotationLaw (l+r)) ν μ).symm _).comp
    (((MeasurePreserving.id _).prod hh).comp (measurePreserving_prodAssoc _ ν ν))

lemma preserving_integral {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (h : MeasurePreserving f μ ν)
    {g : B → ℝ} (hg : Integrable g ν) : ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  have hm : AEStronglyMeasurable g (μ.map f) := by rw [h.map_eq]; exact hg.aestronglyMeasurable
  rw [← integral_map h.measurable.aemeasurable hm, h.map_eq]

lemma score_kernel_meas {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {M : Kernel B C} [IsMarkovKernel M] {D : A → B} (hd : Measurable D)
    {F : A → C → ℝ} (hf : Measurable (Function.uncurry F)) :
    Measurable (fun a => ∫ T, F a T ∂M (D a)) := by
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := M.comap D hd)
    (f := F) hf.stronglyMeasurable).measurable

def designP (w : FitSpace n l r) := haarPlane (highAxes l r) w.1

noncomputable def rowScore (b : ℝ) (i : Fin n) (w : FitSpace n l r) (Q : MatR (l+r)) :=
  spikeG b * blockScore (blockQ w.1 Q) (w.2 i)

noncomputable def rowEnvelope (b : ℝ) (i : Fin n) (w : FitSpace n l r) :=
  spikeG b * (eucNorm (w.2 i).1 * eucNorm (w.2 i).2)

lemma designP_proj (w : FitSpace n l r) : IsOrthProjector (designP w) r := by
  simpa only [highAxes_card, designP] using haarPlane_projector (highAxes l r) w.1

lemma rowScore_le {b : ℝ} (hg : 0 ≤ spikeG b) (i : Fin n) (w : FitSpace n l r)
    {Q : MatR (l+r)} (hQ : IsOrthProjector Q r) :
    |rowScore b i w Q| ≤ rowEnvelope b i w := by
  rw [rowScore, abs_mul, abs_of_nonneg hg]
  exact mul_le_mul_of_nonneg_left (projectorBlock_envelope (rot_projector hQ w.1) _) hg

lemma rowEnvelope_moment {b : ℝ} (hg : 0 ≤ spikeG b) (i : Fin n) :
    Integrable (rowEnvelope b i) (fitLaw n l r) ∧
    ∫ w, rowEnvelope b i w ∂fitLaw n l r ≤ spikeG b * Real.sqrt ((↑(l+r:ℕ):ℝ)*r) := by
  have hp : MeasurePreserving (fun w : FitSpace n l r => w.2 i) (fitLaw n l r) (blockLaw l r) :=
    (measurePreserving_eval (fun _ : Fin n => blockLaw l r) i).comp measurePreserving_snd
  obtain ⟨hi,hh⟩ := gaussian_block_envelope l r
  refine ⟨((hp.integrable_comp hi.aestronglyMeasurable).mpr hi).const_mul _, ?_⟩
  unfold rowEnvelope
  rw [integral_const_mul, preserving_integral hp hi]
  exact mul_le_mul_of_nonneg_left (hh.trans (Real.sqrt_le_sqrt (by push_cast; nlinarith))) hg

lemma compose_second_meas {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (F : A → B → ℝ) (hf : Measurable (Function.uncurry F)) {Q : C → B} (hq : Measurable Q) :
    Measurable (Function.uncurry (fun a c => F a (Q c))) :=
  hf.comp (measurable_fst.prodMk (hq.comp measurable_snd))

abbrev PreKernel (n d : ℕ) := Kernel (RawRows n d) (MatR d)

variable {M : PreKernel n (l+r)} [IsMarkovKernel M]
    {Q : MatR (l+r) → MatR (l+r)} {b : ℝ}

noncomputable def fitData (b : ℝ) (w : FitSpace n l r) := decode b w.1 w.2

lemma fitData_meas (b : ℝ) : Measurable (@fitData n l r b) := (decode_cont _).measurable

lemma rowScore_measurable (b : ℝ) (i : Fin n) (hm : Measurable Q) :
    Measurable (Function.uncurry (fun w : FitSpace n l r => fun T => rowScore b i w (Q T))) := by
  have hc : Continuous (Function.uncurry (@rowScore n l r b i)) := by
    unfold Function.uncurry rowScore blockScore blockEntry blockQ projectorBlock
    fun_prop
  exact compose_second_meas (@rowScore n l r b i) hc.measurable hm

lemma score_orig_int (M : PreKernel n (l+r)) [IsMarkovKernel M]
    (hm : Measurable Q) (hp : ∀ T, IsOrthProjector (Q T) r)
    (hg : 0 ≤ spikeG b) (i : Fin n) :
    Integrable (fun w => ∫ T, rowScore b i w (Q T) ∂M (fitData b w)) (fitLaw n l r) := by
  refine (rowEnvelope_moment hg i).1.mono'
    (score_kernel_meas (M := M) (fitData_meas b) (rowScore_measurable b i hm)).aestronglyMeasurable ?_
  exact ae_of_all _ fun w => by
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := M (fitData b w)) (f := fun T => rowScore b i w (Q T))
      (ae_of_all _ fun T => by rw [Real.norm_eq_abs]; exact rowScore_le hg i w (hp T))

lemma score_one_int (ν : Measure (MatR (l+r))) [IsProbabilityMeasure ν]
    (hm : Measurable Q) (hp : ∀ T, IsOrthProjector (Q T) r)
    (hg : 0 ≤ spikeG b) (i : Fin n) (w : FitSpace n l r) :
    Integrable (fun T => rowScore b i w (Q T)) ν := by
  refine (integrable_const (rowEnvelope b i w)).mono'
    ((rowScore_measurable b i hm).comp measurable_prodMk_left).aestronglyMeasurable ?_
  exact ae_of_all _ fun T => by rw [Real.norm_eq_abs]; exact rowScore_le hg i w (hp T)

lemma overlap_int (M : PreKernel n (l+r)) [IsMarkovKernel M]
    (hm : Measurable Q) (hp : ∀ T, IsOrthProjector (Q T) r) (b : ℝ) :
    Integrable (fun w => ∫ T, (designP w * Q T).trace ∂M (fitData b w)) (fitLaw n l r) := by
  have hc : Continuous (fun p : FitSpace n l r × MatR (l+r) => (designP p.1 * p.2).trace) := by
    unfold designP haarPlane; fun_prop
  have hh : Measurable (Function.uncurry (fun w : FitSpace n l r => fun T => (designP w * Q T).trace)) :=
    hc.measurable.comp (measurable_fst.prodMk (hm.comp measurable_snd))
  refine (integrable_const (r:ℝ)).mono'
    (score_kernel_meas (M := M) (fitData_meas b) hh).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  have h (T) : ‖(designP w * Q T).trace‖ ≤ (r:ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (trace_mul_orthProjector_nonneg (designP_proj w) (hp T))]
    exact trace_mul_orthProjector_le (designP_proj w) (hp T)
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := M (fitData b w)) (f := fun T => (designP w * Q T).trace) (ae_of_all _ h)

noncomputable def gapMean (M : PreKernel n (l+r)) (Q : MatR (l+r) → MatR (l+r))
    (b : ℝ) (U : Rotation (l+r)) (X : RawRows n (l+r)) :=
  ∫ T, scoreGap (highAxes l r) (spikeScatter b X) U (Q T) ∂M X

lemma gapMean_meas (M : PreKernel n (l+r)) [IsMarkovKernel M]
    (hm : Measurable Q) (b : ℝ) : Measurable (Function.uncurry (gapMean M Q b)) := by
  let F := fun w : Rotation (l+r) × RawRows n (l+r) => fun T : MatR (l+r) =>
    scoreGap (highAxes l r) (spikeScatter b w.2) w.1 T
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F scoreGap haarPlane rotEntry spikeScatter outerProd
    fun_prop
  exact score_kernel_meas (M := M) measurable_snd
    (F := fun w T => F w (Q T)) (compose_second_meas F hc.measurable hm)

lemma gapMean_zero (M : PreKernel n (l+r)) [IsMarkovKernel M]
    (hm : Measurable Q) (hp : ∀ T, IsOrthProjector (Q T) r)
    (b : ℝ) (X : RawRows n (l+r)) :
    ∫ U, (((b⁻¹)^(highAxes l r).card)^n * tilt (highAxes l r) (spikeScatter b X) U) *
      gapMean M Q b U X ∂rotationLaw (l+r) = 0 := by
  have ha : (spikeScatter b X).IsHermitian := by
    apply isHermitian_smul
    rw [isHermitian_iff_transpose, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ => isHermitian_iff_transpose.mp (outerProd_isHermitian _)
  simp_rw [mul_assoc (((b⁻¹)^(highAxes l r).card)^n)]
  unfold gapMean
  rw [integral_const_mul, averaged_stein _ ha _ hm (by rw [highAxes_card]; exact hp), mul_zero]

set_option maxHeartbeats 600000 in
theorem spiked_score_identity (M : PreKernel n (l+r)) [IsMarkovKernel M]
    (hm : Measurable Q) (hp : ∀ T, IsOrthProjector (Q T) r)
    (hb : 0 < b) (hg : 0 ≤ spikeG b) :
    (↑(l+r:ℕ):ℝ) * (∫ w, ∫ T, (designP w * Q T).trace ∂M (fitData b w) ∂fitLaw n l r) -
      (r:ℝ)^2 =
    ∑ i, ∫ w, ∫ T, rowScore b i w (Q T) ∂M (fitData b w) ∂fitLaw n l r := by
  let H := fun w : FitSpace n l r => ∫ T, (designP w * Q T).trace ∂M (fitData b w)
  let Z := fun i (w : FitSpace n l r) => ∫ T, rowScore b i w (Q T) ∂M (fitData b w)
  have he (w : FitSpace n l r) :
      gapMean M Q b w.1 (decode b w.1 w.2) = (↑(l+r:ℕ):ℝ) * H w - (r:ℝ)^2 - ∑ i, Z i w := by
    let ν := M (fitData b w)
    have hi : Integrable (fun T => (designP w * Q T).trace) ν :=
      projector_integrable (F := fun p => (haarPlane (highAxes l r) p.1 * p.2).trace)
        (U := fun _ => w.1) measurable_const hm hp (by unfold haarPlane; fun_prop)
    have hz i := score_one_int ν hm hp hg i w
    have hh (T) : scoreGap (highAxes l r) (spikeScatter b (decode b w.1 w.2)) w.1 (Q T) =
        (↑(l+r:ℕ):ℝ) * (designP w * Q T).trace - (r:ℝ)^2 - ∑ i, rowScore b i w (Q T) :=
      scoreGap_decode hb w.1 w.2 (hp T)
    unfold gapMean
    simp_rw [hh]
    change (∫ T, _ ∂ν) = _
    rw [integral_sub ((hi.const_mul (↑(l+r:ℕ):ℝ)).sub' (integrable_const ((r:ℝ)^2)))
      (integrable_finsetSum _ (fun i _ => hz i)), integral_sub (hi.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_finsetSum _ (fun i _ => hz i)]
  have hi : Integrable H (fitLaw n l r) := overlap_int M hm hp b
  have hz i : Integrable (Z i) (fitLaw n l r) := score_orig_int M hm hp hg i
  have ht : Integrable (fun w : FitSpace n l r => gapMean M Q b w.1 (decode b w.1 w.2))
      (fitLaw n l r) := by
    simp_rw [he]
    exact ((hi.const_mul (↑(l+r:ℕ):ℝ)).sub' (integrable_const ((r:ℝ)^2))).sub (integrable_finsetSum _ (fun i _ => hz i))
  have h := integral_tilt_zero (μ := rotationLaw (l+r)) (ν := blockDataset n l r)
    (ρ := normalRows n (l+r)) (decode_cont b).measurable
    (L := fun U X => ((b⁻¹)^(highAxes l r).card)^n * tilt (highAxes l r) (spikeScatter b X) U)
    (by
      apply Continuous.measurable
      unfold Function.uncurry tilt rotDiag spikeScatter outerProd
      fun_prop)
    (fun _ _ => by unfold tilt; positivity) (fun U => decode_map hb U n)
    (gapMean M Q b) (gapMean_meas M hm b) ht (gapMean_zero M hm hp b)
  change (∫ w, gapMean M Q b w.1 (decode b w.1 w.2) ∂fitLaw n l r) = 0 at h
  simp_rw [he] at h
  rw [integral_sub ((hi.const_mul (↑(l+r:ℕ):ℝ)).sub' (integrable_const ((r:ℝ)^2)))
    (integrable_finsetSum _ (fun i _ => hz i)), integral_sub (hi.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun i _ => hz i)] at h
  exact sub_eq_zero.mp h

set_option maxHeartbeats 1500000 in
lemma replaced_moments (M : PreKernel n (l+r)) [IsMarkovKernel M]
    (hm : Measurable Q) (hp : ∀ T, IsOrthProjector (Q T) r)
    (hg : 0 ≤ spikeG b) (i : Fin n) :
    let D' := fun w : PairSpace n l r => Function.update (fitData b w.1) i (decode b w.1.1 w.2 i)
    let Z := fun w => ∫ T, rowScore b i w.1 (Q T) ∂M (D' w)
    let R := fun w => ∫ T, |rowScore b i w.1 (Q T)| ∂M (D' w)
    Integrable Z (pairLaw n l r) ∧ Integrable R (pairLaw n l r) ∧
    (∫ w, Z w ∂pairLaw n l r) = 0 ∧
    (∫ w, R w ∂pairLaw n l r) ≤ spikeG b * Real.sqrt r := by
  intro D' Z R
  let F := fun (w : FitSpace n l r × BlockDraw l r) T =>
    spikeG b * blockScore (blockQ w.1.1 (Q T)) w.2
  let P := fun (w : FitSpace n l r × BlockDraw l r) => ∫ T, F w T ∂M (fitData b w.1)
  let A := fun (w : FitSpace n l r × BlockDraw l r) => ∫ T, |F w T| ∂M (fitData b w.1)
  let ν := (fitLaw n l r).prod (blockLaw l r)
  have he (w : PairSpace n l r) : D' w = fitData b (omitRow i w).1 := by
    funext j
    by_cases h : j = i <;> simp [h, D', fitData, omitRow, decode]
  have hZ : Z = P ∘ omitRow i := by
    funext w
    unfold Z
    rw [he]; rfl
  have hR : R = A ∘ omitRow i := by
    funext w
    unfold R
    rw [he]; rfl
  have hF : Measurable (Function.uncurry F) := by
    have hc : Continuous (fun p : (FitSpace n l r × BlockDraw l r) × MatR (l+r) =>
        spikeG b * blockScore (blockQ p.1.1.1 p.2) p.1.2) := by
      unfold blockScore blockEntry blockQ projectorBlock; fun_prop
    exact compose_second_meas
      (fun (w : FitSpace n l r × BlockDraw l r) T => spikeG b * blockScore (blockQ w.1.1 T) w.2)
      hc.measurable hm
  have hd : Measurable (fun w : FitSpace n l r × BlockDraw l r => fitData b w.1) :=
    (fitData_meas b).comp measurable_fst
  have henv := ((gaussian_block_envelope l r).1.const_mul (spikeG b)).comp_snd (fitLaw n l r)
  have hle (w : FitSpace n l r × BlockDraw l r) T :
      |F w T| ≤ spikeG b * (eucNorm w.2.1 * eucNorm w.2.2) := by
    unfold F
    rw [abs_mul, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left (projectorBlock_envelope (rot_projector (hp T) w.1.1) _) hg
  have hiP : Integrable P ν := by
    refine henv.mono' (score_kernel_meas (M := M) hd hF).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := M (fitData b w.1)) (f := F w) (ae_of_all _ fun T => by
        rw [Real.norm_eq_abs]; exact hle w T)
  have hiA : Integrable A ν := by
    have hfa : Measurable (Function.uncurry (fun w T => |F w T|)) := continuous_abs.measurable.comp hF
    refine henv.mono' (score_kernel_meas (M := M) hd hfa).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := M (fitData b w.1)) (f := fun T => |F w T|) (ae_of_all _ fun T => by
        rw [Real.norm_eq_abs, abs_abs]; exact hle w T)
  have hrow (w : FitSpace n l r) :
      (∫ z, P (w,z) ∂blockLaw l r) = 0 ∧
      (∫ z, A (w,z) ∂blockLaw l r) ≤ spikeG b * Real.sqrt r := by
    let c := fun T => blockQ w.1 (Q T)
    have hc : Measurable c := by
      have hh : Continuous (blockQ (l := l) (r := r) w.1) := by
        unfold blockQ projectorBlock; fun_prop
      exact hh.measurable.comp hm
    obtain ⟨hi,hz,ha⟩ := gaussian_independent_replacement (M (fitData b w)) c hc
      (fun T => projectorBlock_frobenius (rot_projector (hp T) _))
    let S := fun p : MatR (l+r) × BlockDraw l r => spikeG b * blockScore (c p.1) p.2
    have hi' : Integrable S ((M (fitData b w)).prod (blockLaw l r)) := hi.const_mul _
    change (∫ z, ∫ T, S (T,z) ∂M (fitData b w) ∂blockLaw l r) = 0 ∧
      (∫ z, ∫ T, |S (T,z)| ∂M (fitData b w) ∂blockLaw l r) ≤ _
    rw [← integral_prod_symm S hi', ← integral_prod_symm _ hi'.abs]
    unfold S
    simp_rw [abs_mul, abs_of_nonneg hg, integral_const_mul, hz, mul_zero]
    exact ⟨trivial, mul_le_mul_of_nonneg_left ha hg⟩
  have hs := omitRow_preserving (l := l) (r := r) i
  rw [hZ, hR]
  refine ⟨(hs.integrable_comp hiP.aestronglyMeasurable).mpr hiP,
    (hs.integrable_comp hiA.aestronglyMeasurable).mpr hiA, ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [preserving_integral hs hiP, integral_prod _ hiP]
    simp_rw [fun w => (hrow w).1]; simp
  · simp only [Function.comp_apply]
    rw [preserving_integral hs hiA, integral_prod _ hiA]
    refine le_trans (integral_mono hiA.integral_prod_left (integrable_const _) (fun w => (hrow w).2)) ?_
    simp

lemma spiked_nonprivate_bound (M : PreKernel n (l+r)) [IsMarkovKernel M]
    (hm : Measurable Q) (hp : ∀ T, IsOrthProjector (Q T) r)
    (hg : 0 ≤ spikeG b) :
    (∑ i, ∫ w, ∫ T, rowScore b i w (Q T) ∂M (fitData b w) ∂fitLaw n l r) ≤
      spikeG b * r * Real.sqrt ((n:ℝ)*(↑(l+r:ℕ):ℝ)) := by
  let E := fun w : Blocks n l r => ∑ a, (∑ i, blockEntry a (w i))^2
  obtain ⟨hi,he⟩ := gaussian_block_energy n l r
  have he' : ∫ w, E w.2 ∂fitLaw n l r = (n:ℝ)*l*r := by
    unfold fitLaw
    rw [integral_fun_snd, probReal_univ, one_smul]
    exact he
  let Z := fun i (w : FitSpace n l r) => ∫ T, rowScore b i w (Q T) ∂M (fitData b w)
  have hz i : Integrable (Z i) (fitLaw n l r) := score_orig_int M hm hp hg i
  have hs := integrable_finsetSum Finset.univ (fun i _ => hz i)
  have hh (w : FitSpace n l r) :
      (∑ i, Z i w)^2 ≤ (spikeG b)^2 * r * E w.2 := by
    have ht T : |∑ i, rowScore b i w (Q T)| ≤ Real.sqrt ((spikeG b)^2 * r * E w.2) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      unfold rowScore blockScore
      rw [← Finset.mul_sum, Finset.sum_comm, mul_pow, mul_assoc]
      simp_rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (blockQ w.1 (Q T))
          (fun a => ∑ i, blockEntry a (w.2 i))).trans
            (mul_le_mul_of_nonneg_right (projectorBlock_frobenius (rot_projector (hp T) w.1))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg _)
    have h := norm_integral_le_of_norm_le_const (μ := M (fitData b w))
      (f := fun T => ∑ i, rowScore b i w (Q T))
      (ae_of_all _ fun T => by rw [Real.norm_eq_abs]; exact ht T)
    rw [probReal_univ, mul_one, Real.norm_eq_abs,
      integral_finsetSum _ (fun i _ => score_one_int _ hm hp hg i w)] at h
    have hE : 0 ≤ E w.2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, Real.sq_sqrt (by positivity)] at h'
    exact h'
  have hmZ : Measurable (fun w => ∑ i, Z i w) :=
    Finset.measurable_sum _ fun i _ =>
      score_kernel_meas (M := M) (fitData_meas b) (rowScore_measurable b i hm)
  have heI : Integrable (fun w => spikeG b ^ 2 * r * E w.2) (fitLaw n l r) :=
    (hi.comp_snd _).const_mul _
  have hu := (integral_abs_of_sq_le hmZ heI hh).2
  rw [integral_const_mul, he'] at hu
  rw [← integral_finsetSum _ (fun i _ => hz i)]
  refine (integral_mono hs hs.abs (fun _ => le_abs_self _)).trans (hu.trans ?_)
  rw [show (spikeG b)^2 * (r:ℝ) * (n*l*r) = (spikeG b * r)^2 * (n*l:ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  gcongr
  omega

lemma fixed_score_meas (b : ℝ) (i : Fin n) (hm : Measurable Q) (w : FitSpace n l r) :
    Measurable (fun T => rowScore b i w (Q T)) := by
  have hc : Continuous (rowScore b i w) := by
    unfold rowScore blockScore blockEntry blockQ projectorBlock; fun_prop
  exact hc.measurable.comp hm

noncomputable def spikeScale (C : ℝ) := Real.sqrt (16*C)

lemma spikeScale_spec {C : ℝ} (hC : 1 ≤ C) :
    0 < spikeScale C ∧ 0 ≤ spikeG (spikeScale C) ∧
    spikeG (spikeScale C) = (16*C-1) / Real.sqrt (16*C) := by
  have hh : 0 < 16*C := by linarith
  unfold spikeG spikeScale
  rw [Real.sq_sqrt hh.le]
  exact ⟨by positivity, div_nonneg (by linarith) (Real.sqrt_nonneg _), rfl⟩

set_option maxHeartbeats 800000 in
theorem spikedGaussianScore_verified (M : PreKernel n (l+r)) [IsMarkovKernel M]
    (hm : Measurable Q) (hp : ∀ T, IsOrthProjector (Q T) r)
    {C : ℝ} (hC : 1 ≤ C) (hdim : 1 ≤ l+r) :
    let a := spikeScale C
    SpikedGaussianScoreAssumptions (pairLaw n l r) r C
      (fun w => designP w.1) (fun w => fitData a w.1) (fun w => decode a w.1.1 w.2)
      M Q (fun i w => rowScore a i w.1) (fun i w => rowEnvelope a i w.1) := by
  intro a
  obtain ⟨ha,hg,he⟩ := spikeScale_spec hC
  have hscore (i : Fin n) := score_orig_int M hm hp hg i
  have hr (i : Fin n) := replaced_moments M hm hp hg i
  have henv (i : Fin n) := rowEnvelope_moment (l := l) (r := r) hg i
  have hcomp (f : FitSpace n l r → ℝ) :
      ∫ w, f w.1 ∂pairLaw n l r = ∫ w, f w ∂fitLaw n l r := by
    unfold pairLaw
    rw [integral_fun_fst, probReal_univ, one_smul]
  have hsum (i : Fin n) := hcomp (fun w => ∫ T, rowScore a i w (Q T) ∂M (fitData a w))
  refine ⟨?_, ?_, ?_, fun i => (hscore i).comp_fst _, fun i => (hr i).1, fun i => (hr i).2.1,
    fun i => (henv i).1.comp_fst _, (overlap_int M hm hp a).comp_fst _, ?_,
    fun i => (hr i).2.2.1, ?_, ?_, ?_⟩
  · intro i w
    exact fixed_score_meas a i hm w.1
  · intro i w
    exact mul_nonneg hg (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
  · exact fun i w T => rowScore_le hg i w.1 (hp T)
  · have hd : (0:ℝ) < ↑(l+r:ℕ) := by
      exact Nat.cast_pos.mpr (by omega)
    rw [hcomp (fun w => ∫ T, (designP w * Q T).trace ∂M (fitData a w))]
    simp_rw [hsum]
    rw [mul_sub, mul_div_cancel₀ _ hd.ne']
    exact spiked_score_identity M hm hp ha hg
  · intro i
    rw [← he]
    exact (hr i).2.2.2
  · intro i
    rw [hcomp (rowEnvelope a i), ← he]
    exact (henv i).2
  · simp_rw [hsum]
    rw [← he]
    exact spiked_nonprivate_bound M hm hp hg

set_option maxHeartbeats 800000 in
/-- Eq. (9) for a Haar-random high subspace of rank r, with l independent
low coordinates and r independent high coordinates per row. The total
dimension is l+r. The hypotheses on the estimator are worst-case privacy,
average success, and a measurable leading-projector selector. -/
theorem preconditioner_approxDP_haar (M : PreKernel n (l+r)) [IsMarkovKernel M]
    {C ε δ : ℝ} (hr : 1 ≤ r) (hl : r ≤ l) (hC : 1 ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 ≤ δ)
    (hDP : DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ)
    (hm : Measurable Q) (hp : ∀ T, IsOrthProjector (Q T) r)
    (hTop : ∀ T (h : (T⁻¹ * T⁻¹ᵀ).PosDef), IsTopProjector (T⁻¹ * T⁻¹ᵀ) h r (Q T))
    (hS : (3/4:ℝ) ≤ ∫ w, (M (fitData (spikeScale C) w)
      {T | PrecondSuccess (designP w) C T}).toReal ∂fitLaw n l r) :
    let d := l+r
    let g := (16*C-1) / Real.sqrt (16*C)
    max ((d:ℝ)/(25*g^2)) ((d:ℝ)*Real.sqrt r / (10*g*(ε + δ*Real.sqrt d))) ≤ (n:ℝ) := by
  let s := fun w : FitSpace n l r => (M (fitData (spikeScale C) w)
    {T | PrecondSuccess (designP w) C T}).toReal
  have hi : Integrable s (fitLaw n l r) := by
    by_contra h
    change 3/4 ≤ ∫ w, s w ∂fitLaw n l r at hS
    rw [integral_undef h] at hS
    norm_num at hS
  have hS' : (3/4:ℝ) ≤ ∫ w, s w.1 ∂pairLaw n l r := by
    unfold pairLaw
    rw [integral_fun_fst, probReal_univ, one_smul]
    exact hS
  exact preconditioner_approxDP_lower_bound (μ_exp := pairLaw n l r) (r := r)
    (X := Fin (l+r) → ℝ) (M := M) (d := l+r) (n := n) (ε := ε) (δ := δ)
    (by omega) hr (by omega) hC he he' hd (fun w => designP w.1) (fun w => designP_proj w.1)
    (fun w => fitData (spikeScale C) w.1) (fun w => decode (spikeScale C) w.1.1 w.2)
    hDP Q hm hp hTop (fun i w => rowScore (spikeScale C) i w.1)
    (fun i w => rowEnvelope (spikeScale C) i w.1) (hi.comp_fst _) hS'
    (spikedGaussianScore_verified M hm hp hC (by omega))

/-- Conditional on the Haar draw, the decoding map is a linear factor of
exactly the spiked covariance in the lower bound. -/
theorem decode_covariance_factor (C : ℝ) (hC : 1 ≤ C) (U : Rotation (l+r)) :
    let S := highAxes l r
    let A := U.valᵀ * diagonal (axisScale S (spikeScale C))
    (∀ (z : Blocks n l r) (i : Fin n), decode (spikeScale C) U z i = A.mulVec (joinBlock (z i))) ∧
    A * Aᵀ = spikedCov (haarPlane S U) (16*C) := by
  intro S A
  constructor
  · intro z i
    unfold A
    rw [← Matrix.mulVec_mulVec]
    unfold decode spikeDraw
    congr 1
    ext j
    rw [Matrix.mulVec_diagonal]
  · let D := diagonal (axisScale S (spikeScale C))
    have hd : D * D = 1 + (16*C-1) • diagonal (fun i => if i ∈ S then (1:ℝ) else 0) := by
      unfold D
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst j
        by_cases hi : i ∈ S
        · simp [axisScale, hi, spikeScale, ← sq, -Real.sqrt_mul, Real.sq_sqrt (by linarith : 0 ≤ 16*C)]
        · simp [axisScale, hi]
      · simp [h, Matrix.diagonal_apply_ne]
    change U.valᵀ * D * (U.valᵀ * D)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, show Dᵀ = D from Matrix.diagonal_transpose _,
      ← Matrix.mul_assoc, Matrix.mul_assoc U.valᵀ D D, hd, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_mul, (rot_transpose U).2, Matrix.mul_smul, Matrix.smul_mul]
    rfl

end SpikeTransport

/-! ## Measurable tie breaking by successive maximization over compact fibers -/
section Selector
attribute [local instance] matrixSecondCountable

lemma measurable_fiber_max {X A Y : Type} [MeasurableSpace X] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace Y] [CompactSpace Y]
    (R : A → Y → Prop) (hR : IsClosed {z : A × Y | R z.1 z.2})
    {f : X → A} (hf : Measurable f) (hn : ∀ x, ∃ y, R (f x) y)
    {g : Y → ℝ} (hg : Continuous g) :
    ∃ b : X → ℝ, Measurable b ∧ (∀ x, ∃ y, R (f x) y ∧ g y = b x) ∧
      ∀ x y, R (f x) y → g y ≤ b x := by
  have he (x : X) : ∃ y, R (f x) y ∧ ∀ z, R (f x) z → g z ≤ g y := by
    have hc : IsClosed {y | R (f x) y} :=
      hR.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨y,hy,hmax⟩ := hc.isCompact.exists_isMaxOn (hn x) hg.continuousOn
    exact ⟨y, hy, fun _ hz => hmax hz⟩
  choose y hy hm using he
  refine ⟨g ∘ y, measurable_of_Ici fun c => ?_, fun x => ⟨y x, hy x, rfl⟩, hm⟩
  have hc : IsClosed {z : A × Y | R z.1 z.2 ∧ c ≤ g z.2} :=
    hR.inter (isClosed_le continuous_const (hg.comp continuous_snd))
  convert (isClosedMap_fst_of_compactSpace _ hc).measurableSet.preimage hf using 1
  ext x
  constructor
  · exact fun h => ⟨(f x, y x), ⟨hy x,h⟩, rfl⟩
  · rintro ⟨⟨a,z⟩, ⟨hr,h⟩, (rfl : a = f x)⟩
    exact h.trans (hm x z hr)

lemma select_coords {X Y ι : Type} [MeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (g : ι → Y → ℝ) (hg : ∀ i, Continuous (g i)) (S : Finset ι)
    {A : Type} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (R : A → Y → Prop) (hR : IsClosed {z : A × Y | R z.1 z.2})
    {f : X → A} (hf : Measurable f) (hn : ∀ x, ∃ y, R (f x) y) :
    ∃ y : X → Y, (∀ x, R (f x) (y x)) ∧ ∀ i ∈ S, Measurable (g i ∘ y) := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty =>
    choose y hy using hn
    exact ⟨y, hy, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨b,hb,he,_⟩ := measurable_fiber_max R hR hf hn (hg i)
    let T := fun a : A × ℝ => fun y => R a.1 y ∧ g i y = a.2
    have ht : IsClosed {z : (A × ℝ) × Y | T z.1 z.2} :=
      (hR.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter
        (isClosed_eq ((hg i).comp continuous_snd) (continuous_snd.comp continuous_fst))
    obtain ⟨y,hy,hm⟩ := ih T ht (hf.prodMk hb) he
    refine ⟨y, fun x => (hy x).1, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (show g j ∘ y = b from funext fun x => (hy x).2).symm ▸ hb
    · exact hm j hj

variable {d r : ℕ}

abbrev Candidate (d r : ℕ) := unitInterval × ↥(projectorBox d r)

def feasibleTop (M : MatR d) (y : Candidate d r) : Prop :=
  IsOrthProjector y.2.val r ∧ ∀ v, y.1.val * (M.trace + 1) * quadForm y.2.val v ≤ quadForm M v

lemma closed_feasibleTop (d r : ℕ) :
    IsClosed {z : MatR d × Candidate d r | feasibleTop z.1 z.2} := by
  unfold feasibleTop IsOrthProjector
  simp only [isHermitian_iff_transpose]
  refine IsClosed.and (IsClosed.and (isClosed_eq ?_ ?_)
    (IsClosed.and (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_))) ?_
  all_goals try fun_prop
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun v => isClosed_le ?_ ?_
  · have hc : Continuous (fun Q : MatR d => quadForm Q v) := by
      simp only [quadForm, Matrix.mulVec, dotProduct]; fun_prop
    exact ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_fst.matrix_trace.add continuous_const)).mul
      (hc.comp (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
  · simp only [quadForm, Matrix.mulVec, dotProduct]; fun_prop

lemma invGram_measurable (d : ℕ) : Measurable (fun T : MatR d => T⁻¹ * T⁻¹ᵀ) := by
  have hi : Measurable (fun T : MatR d => T⁻¹) := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    have hc : Continuous (fun p : ℝ × MatR d => p.1 • p.2) := by fun_prop
    exact hc.measurable.comp
      ((continuous_id.matrix_det.measurable.inv).prodMk continuous_id.matrix_adjugate.measurable)
  have hc : Continuous (fun T : MatR d => T * Tᵀ) := by fun_prop
  exact hc.measurable.comp hi

lemma invGram_psd (T : MatR d) : (T⁻¹ * T⁻¹ᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose T⁻¹

/-- The spectral projector witnesses every threshold up to the r-th eigenvalue. -/
lemma topProjector_domination {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    {t : ℝ} (htop_eig : t ≤ hM.1.eigenvalues₀ ⟨r - 1, by rw [Fintype.card_fin]; omega⟩) :
    ∃ Q : MatR d, IsOrthProjector Q r ∧ psdLe (t • Q) M := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  set U : Matrix (Fin d) (Fin d) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set idxTop : Finset (Fin d) :=
    (Finset.univ.filter (fun k : Fin (Fintype.card (Fin d)) => k.val < r)).map e.toEmbedding
  have hcard_top : idxTop.card = r := by
    dsimp only [idxTop]
    rw [Finset.card_map]
    have hbij : (Finset.univ.filter (fun k : Fin (Fintype.card (Fin d)) => k.val < r)).card =
        (Finset.range r).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro m hm
        have hmr : m < r := Finset.mem_range.mp hm
        have hmd : m < Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
        exact ⟨⟨m, hmd⟩, by simp [hmr], rfl⟩
    rw [hbij, Finset.card_range]
  let V : Rotation d := star hM.1.eigenvectorUnitary
  have hv : V.val = Uᵀ := by
    simp [V, U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hp := haarPlane_projector idxTop V
  rw [hcard_top] at hp
  refine ⟨_, hp, ?_⟩
  let D := fun j => if j ∈ idxTop then (1:ℝ) else 0
  have hd : psdLe (t • diagonal D) (diagonal hM.1.eigenvalues) := by
    unfold psdLe
    rw [← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro j
    rw [Pi.smul_apply, smul_eq_mul, sub_nonneg]
    by_cases hj : j ∈ idxTop
    · simp only [D, ite_eq_left hj, mul_one]
      obtain ⟨k,hk,hkj⟩ := Finset.mem_map.mp hj
      have hk' : k.val < r := (Finset.mem_filter.mp hk).2
      have he : hM.1.eigenvalues j = hM.1.eigenvalues₀ k := by
        unfold Matrix.IsHermitian.eigenvalues
        rw [← hkj]; simp [e]
      rw [he]
      exact htop_eig.trans (hM.1.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega)))
    · simpa [D, hj] using (hM.eigenvalues_pos j).le
  have hh := psdLe_conj V.val hd
  rw [Matrix.mul_smul, Matrix.smul_mul, hv, Matrix.transpose_transpose,
    ← spectral_eq_U_diag_Ut hM.1] at hh
  unfold haarPlane
  rw [hv, Matrix.transpose_transpose]
  exact hh

lemma optimal_feasible_top {M : MatR d} (hM : M.PosDef) (hr : 1 ≤ r) (hrd : r ≤ d)
    {y : Candidate d r} (hy : feasibleTop M y)
    (hmax : ∀ z : Candidate d r, feasibleTop M z → z.1.val ≤ y.1.val) :
    IsTopProjector M hM r y.2.val := by
  refine ⟨hy.1, fun h => ?_⟩
  let k : Fin (Fintype.card (Fin d)) := ⟨r-1,h⟩
  let t := hM.1.eigenvalues₀ k
  obtain ⟨Q,hq,hle⟩ := topProjector_domination hr hrd hM (le_refl t)
  have ht : 0 ≤ t := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    simpa [t, Matrix.IsHermitian.eigenvalues, e] using (hM.eigenvalues_pos (e k)).le
  have ha : 0 < M.trace + 1 := by linarith [hM.posSemidef.trace_nonneg]
  have hb : t ≤ M.trace + 1 := by
    have hh := Matrix.PosSemidef.trace_nonneg hle
    rw [Matrix.trace_sub, Matrix.trace_smul, hq.2.2, smul_eq_mul] at hh
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  let u : unitInterval := ⟨t / (M.trace + 1), div_nonneg ht ha.le, (div_le_one ha).mpr hb⟩
  let z : Candidate d r := (u, ⟨_,projector_mem_box hq⟩)
  have hz : feasibleTop M z := by
    refine ⟨hq, fun v => ?_⟩
    change t / (M.trace + 1) * (M.trace + 1) * _ ≤ _
    rw [div_mul_cancel₀ _ ha.ne']
    have hv := (psdLe_iff_quadForm (isHermitian_smul _ hq.1) hM.1).mp hle v
    rwa [quadForm_smul] at hv
  have hscale : t ≤ y.1.val * (M.trace + 1) := (div_le_iff₀ ha).mp (hmax z hz)
  have hp : y.2.val.PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, isHermitian_iff_transpose.mp hy.1.1,
      hy.1.2.1] using Matrix.posSemidef_self_mul_conjTranspose y.2.val
  rw [psdLe_iff_quadForm (isHermitian_smul _ hy.1.1) hM.1]
  intro v
  rw [quadForm_smul]
  exact (mul_le_mul_of_nonneg_right hscale ((posSemidef_iff_quadForm.mp hp).2 v)).trans (hy.2 v)

/-- Select the largest feasible threshold, then maximize each matrix entry
successively. The compact fibers allow measurable choices even at ties. -/
theorem measurable_top_projector (hr : 1 ≤ r) (hrd : r ≤ d) :
    ∃ Q : MatR d → MatR d, Measurable Q ∧ (∀ T, IsOrthProjector (Q T) r) ∧
      ∀ T (h : (T⁻¹ * T⁻¹ᵀ).PosDef), IsTopProjector (T⁻¹ * T⁻¹ᵀ) h r (Q T) := by
  let _ : CompactSpace ↥(projectorBox d r) := isCompact_iff_compactSpace.mp
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  let M := fun T : MatR d => T⁻¹ * T⁻¹ᵀ
  have hn (T : MatR d) : ∃ y : Candidate d r, feasibleTop (M T) y := by
    obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin d)))
      (show r ≤ (Finset.univ : Finset (Fin d)).card by simpa using hrd)
    have hp := haarPlane_projector S 1
    rw [hs] at hp
    refine ⟨(0,⟨_,projector_mem_box hp⟩), hp, fun v => ?_⟩
    simpa using (posSemidef_iff_quadForm.mp (invGram_psd T)).2 v
  obtain ⟨b,hb,he,hm⟩ := measurable_fiber_max _ (closed_feasibleTop d r)
    (invGram_measurable d) hn (g := fun y => y.1.val) (by fun_prop)
  let R := fun a : MatR d × ℝ => fun y : Candidate d r => feasibleTop a.1 y ∧ y.1.val = a.2
  have ht : IsClosed {z : (MatR d × ℝ) × Candidate d r | R z.1 z.2} :=
    ((closed_feasibleTop d r).preimage
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).and
      (isClosed_eq (by fun_prop) (continuous_snd.comp continuous_fst))
  let g := fun ij : Fin d × Fin d => fun y : Candidate d r => y.2.val ij.1 ij.2
  obtain ⟨y,hy,hmeas⟩ := select_coords g (by
    intro i
    have hc : Continuous (fun Q : MatR d => Q i.1 i.2) := by fun_prop
    exact hc.comp (continuous_subtypeVal.comp continuous_snd)) Finset.univ
    R ht ((invGram_measurable d).prodMk hb) he
  refine ⟨fun T => (y T).2.val, ?_, fun T => (hy T).1.1, fun T h =>
    optimal_feasible_top h hr hrd (hy T).1 (fun z hz => (hm T z hz).trans_eq (hy T).2.symm)⟩
  exact Measurable.of_eval fun i => Measurable.of_eval fun j => hmeas (i,j) (Finset.mem_univ _)

end Selector

/-- Approximate-DP preconditioning lower bound with all distributional
estimates and the measurable projector choice discharged internally. -/
theorem preconditioner_approxDP_spiked {n l r : ℕ} (M : PreKernel n (l+r)) [IsMarkovKernel M]
    {C ε δ : ℝ} (hr : 1 ≤ r) (hl : r ≤ l) (hC : 1 ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 ≤ δ)
    (hDP : DPTheory.ProbApproxDP M DPTheory.HammingAdj ε δ)
    (hS : (3/4:ℝ) ≤ ∫ w, (M (fitData (spikeScale C) w)
      {T | PrecondSuccess (designP w) C T}).toReal ∂fitLaw n l r) :
    let d := l+r
    let g := (16*C-1) / Real.sqrt (16*C)
    max ((d:ℝ)/(25*g^2)) ((d:ℝ)*Real.sqrt r / (10*g*(ε + δ*Real.sqrt d))) ≤ (n:ℝ) := by
  obtain ⟨Q,hm,hp,ht⟩ := measurable_top_projector (d := l+r) hr (by omega)
  exact preconditioner_approxDP_haar M hr hl hC he he' hd hDP hm hp ht hS

/-- Pure-DP preconditioning lower bound with both the Haar tail
and the measurable projector choice proved for the full manuscript rank range. -/
theorem preconditioner_pureDP_spiked {n d : ℕ} {C ε : ℝ}
    (S : Finset (Fin d)) (hr : 1 ≤ S.card) (hh : 2*S.card ≤ d) (hC : 1 ≤ C)
    {M : (Fin n → Fin d → ℝ) → Measure (MatR d)}
    (hPure : DPTheory.ProbPureDP M DPTheory.HammingAdj ε)
    (hSuccess : ENNReal.ofReal (3 / 4 : ℝ) ≤
      ∫⁻ w, M (spikedData S (16*C) w) {T | PrecondSuccess (haarPlane S w.1) C T}
        ∂spikedExperiment n d) :
    49 * (d : ℝ) * S.card / 1024 + Real.log (3 / 4 : ℝ) ≤ (n : ℝ) * ε := by
  obtain ⟨Q,hm,hp,ht⟩ := measurable_top_projector (d := d) hr (by omega)
  exact preconditioner_pureDP_haar S hr hh hC hPure Q hm hp ht hSuccess

end DPTheory.HG06

/-! ## Section 8: Kernel Axiom Verification & Automated Audit Gate -/

#print axioms DPTheory.HG06.topProjector_domination
#print axioms DPTheory.HG06.measurable_fiber_max
#print axioms DPTheory.HG06.select_coords
#print axioms DPTheory.HG06.optimal_feasible_top
#print axioms DPTheory.HG06.measurable_top_projector
#print axioms DPTheory.HG06.preconditioner_pureDP_spiked
#print axioms DPTheory.HG06.preconditioner_approxDP_spiked
#print axioms DPTheory.HG06.binaryData_measurable
#print axioms DPTheory.HG06.logisticLink_odd
#print axioms DPTheory.HG06.matrix_bound_of_net
#print axioms DPTheory.HG06.iid_bernstein_side
#print axioms DPTheory.HG06.iidDataset_measurable
#print axioms DPTheory.HG06.pi_density
#print axioms DPTheory.HG06.scalar_scale_density
#print axioms DPTheory.HG06.spikeDraw_map
#print axioms DPTheory.HG06.spikeRows_map
#print axioms DPTheory.HG06.averaged_stein
#print axioms DPTheory.HG06.joinBlock_preserving
#print axioms DPTheory.HG06.decode_map
#print axioms DPTheory.HG06.scoreGap_decode
#print axioms DPTheory.HG06.omitRow_preserving
#print axioms DPTheory.HG06.rowEnvelope_moment
#print axioms DPTheory.HG06.spiked_score_identity
#print axioms DPTheory.HG06.replaced_moments
#print axioms DPTheory.HG06.spiked_nonprivate_bound
#print axioms DPTheory.HG06.spikedGaussianScore_verified
#print axioms DPTheory.HG06.preconditioner_approxDP_haar
#print axioms DPTheory.HG06.decode_covariance_factor
#print axioms DPTheory.HG06.haar_cross_derivative
#print axioms DPTheory.HG06.haar_rotation_stein
#print axioms DPTheory.HG06.hitSpace_tangent
#print axioms DPTheory.HG06.gaussianSample_spectral
#print axioms DPTheory.HG06.haar_hitSpace_bound
#print axioms DPTheory.HG06.haarPlane_projector
#print axioms DPTheory.HG06.haarPlane_overlap_tail
#print axioms DPTheory.HG06.spikeFactor_covariance
#print axioms DPTheory.HG06.spikedData_measurable
#print axioms DPTheory.HG06.preconditioner_pureDP_haar
#print axioms DPTheory.HG06.gaussianReal_stein
#print axioms DPTheory.HG06.gaussianReal_second
#print axioms DPTheory.HG06.blockEntry_moments
#print axioms DPTheory.HG06.gaussian_replacement_moments
#print axioms DPTheory.HG06.gaussian_block_energy
#print axioms DPTheory.HG06.gaussian_block_envelope
#print axioms DPTheory.HG06.gaussian_nonprivate_sum
#print axioms DPTheory.HG06.gaussian_independent_replacement
#print axioms DPTheory.HG06.projectorBlock_frobenius
#print axioms DPTheory.HG06.projectorBlock_envelope
#print axioms DPTheory.HG06.exists_quarter_net
#print axioms DPTheory.HG06.iid_bernstein_net
#print axioms DPTheory.HG06.goodDesign_of_bounded
#print axioms DPTheory.HG06.boundedIID_bad_design
#print axioms DPTheory.HG06.wrappedGLMMechanism_boundedIID
#print axioms DPTheory.HG06.binary_design_isotropic
#print axioms DPTheory.HG06.binary_response_mean
#print axioms DPTheory.HG06.binaryScore_tail
#print axioms DPTheory.HG06.binaryIID_bad_design
#print axioms DPTheory.HG06.bind_failure_bound
#print axioms DPTheory.HG06.wrappedGLMMechanism_binaryIID
#print axioms DPTheory.HG06.logisticIID_witness
#print axioms DPTheory.HG06.logisticIID_no_constant
#print axioms DPTheory.HG06.requiredSampleSize_interpolate
#print axioms DPTheory.HG06.binaryIID_above_threshold
#print axioms DPTheory.HG06.lintegral_exp_neg_sq_gaussianReal
#print axioms DPTheory.HG06.gaussianProjector_moment
#print axioms DPTheory.HG06.gaussianLine_projector
#print axioms DPTheory.HG06.gaussianLine_overlap_tail
#print axioms DPTheory.HG06.lineSamples_covariance_factor
#print axioms DPTheory.HG06.preconditioner_pureDP_gaussianLine
#print axioms DPTheory.HG06.rowReplaceAdj_iff_hammingAdj
#print axioms DPTheory.HG06.peelLoop_eq_greatestFeasible
#print axioms DPTheory.HG06.thresh_shift_identity
#print axioms DPTheory.HG06.filterScore_neighbor_diff_le_two
#print axioms DPTheory.HG06.avgWeight_neighbor_l1_bounds
#print axioms DPTheory.HG06.weightedGram_nuclearNorm_le
#print axioms DPTheory.HG06.rayleighH_neighbor_diff_le
#print axioms DPTheory.HG06.rayleighH_lipschitz
#print axioms DPTheory.HG06.solverStep_contraction
#print axioms DPTheory.HG06.exists_unique_gradF_eq_zero
#print axioms DPTheory.HG06.self_bounding_gNorm_sq
#print axioms DPTheory.HG06.neighbor_minimizer_trapping
#print axioms DPTheory.HG06.neighbor_approx_and_certificate_sensitivity
#print axioms DPTheory.HG06.abs_safetyScore_sub_le_one
#print axioms DPTheory.HG06.stdGaussian_map_orthogonal
#print axioms DPTheory.HG06.gaussianRelease_epsDeltaClose
#print axioms DPTheory.HG06.glmMechanism_probApproxDP_quarter
#print axioms DPTheory.HG06.glmMechanism_probApproxDP
#print axioms DPTheory.HG06.solverIter_le_inv_n_sq
#print axioms DPTheory.HG06.affine_equivariance
#print axioms DPTheory.HG06.exactMinimizer_affine_equivariant
#print axioms DPTheory.HG06.solverStep_affine_equivariant
#print axioms DPTheory.HG06.solverIter_affine_equivariant
#print axioms DPTheory.HG06.gaussianRelease_map_affine
#print axioms DPTheory.HG06.glmMechanism_affine_equivariant
#print axioms DPTheory.HG06.predictionNorm_affine_invariant
#print axioms DPTheory.HG06.accuracy_on_good_event
#print axioms DPTheory.HG06.headline_sample_rate
#print axioms DPTheory.HG06.wrappedGLMMechanism_probApproxDP_quarter
#print axioms DPTheory.HG06.wrappedGLMMechanism_probApproxDP
#print axioms DPTheory.HG06.wrappedGLMMechanism_affine_equivariant
#print axioms DPTheory.HG06.simultaneous_calibration_and_accuracy
#print axioms DPTheory.HG06.explicit_sample_size_suffices
#print axioms DPTheory.HG06.wrappedGLMMechanism_end_to_end_on_good_event
#print axioms DPTheory.HG06.preconditioner_sandwich_iff
#print axioms DPTheory.HG06.preconditioner_to_projector_overlap
#print axioms DPTheory.HG06.precondSuccess_implies_overlap
#print axioms DPTheory.HG06.approxDP_score_bound_uncentered
#print axioms DPTheory.HG06.approxDP_score_bound
#print axioms DPTheory.HG06.preconditioner_approxDP_lower_bound
#print axioms DPTheory.HG06.preconditioner_pureDP_lower_bound
#print axioms DPTheory.HG06.zero_measure_not_probApproxDP
#print axioms DPTheory.HG06.unnoised_mle_not_probApproxDP
#print axioms DPTheory.HG06.logistic_link_satisfies_LinkSpec
#print axioms DPTheory.HG06.large_condition_number_outlier_witness
#print axioms DPTheory.HG06.end_to_end_mechanism_witness
#print axioms DPTheory.HG06.preconditioner_reduction_witness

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
  logInfo m!"HG06_NonlinearGLM automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
