/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
meta import Lean.Util.CollectAxioms

/-!
# Paper 6 (Open Problem #06): Unconditional `ρ`-zCDP Learning of Margin-Free Halfspaces in Finite Precision via Accelerated Spectral-Duality Rescaling
(`DPTheory.Papers.Paper06_Halfspaces`)

Formalization of `sources/prob06_book.tex` on top of the verified `DPTheory` stack
(`DPTheory.Defs`, `DPTheory.Composition`, `DPTheory.Mechanisms`, `DPTheory.Information`).

Note: `lakefile.toml` and root `DPTheory.lean` wiring is intentionally deferred per workspace
isolation rules; this file compiles standalone via
`lake env lean DPTheory/Papers/Paper06_Halfspaces.lean`.

## Formalization Scope & Not Formalized

Every privacy guarantee in this file uses probability-guarded predicates (`DPTheory.ProbZCDP` and
`DPTheory.ProbApproxDP`), and every utility theorem is stated on genuine probability measures
(`IsProbabilityMeasure` with paper parameter ranges `α, β ∈ (0, 1/2)`, `ε ∈ (0, 1]`, `δ ∈ (0, 1/2)`),
eliminating zero-measure vacuity in both privacy and utility. Zero `sorry`, zero `admit`, zero custom
`axiom`, zero `native_decide`, zero `opaque`, and zero user `unsafe`/`partial`/`extern`/`implemented_by`
appear anywhere in the file (verified automatically by the bottom `run_cmd` audit gate).

### Paper-to-Lean Declaration Map

| Paper Element (`sources/prob06_book.tex`) | Lean Declaration(s) | Status & Fidelity |
|---|---|---|
| Eq. (1) zCDP-to-`(ε,δ)` budget & Bun–Steinke Prop. 1.3 + Rényi post-processing | `probZCDP_toProbApproxDP`, `rhoBudget`, `rhoBudget_props`, `rhoBudget_ge_standard`, `probZCDP_toProbApproxDP_calibrated`, `renyiDiv_map_le`, `probZCDP_postprocess_map`, `probApproxDP_postprocess_map` | **Fully proved from first principles** over the exact paper range `ε ∈ (0, 1]`, `δ ∈ (0, 1/2)` (`ε² / (8 ln(1/δ)) ≤ rhoBudget ε δ`), plus first-principles Rényi data-processing inequality (`renyiDiv_map_le`) and `ProbZCDP` measurable post-processing. |
| Eq. (2)–(4) Huberized hinge `ψ_γ`, dual weight `q_γ`, halting surrogate `h_γ`, convexity & `1/γ`-smoothness | `psiGamma`, `qGamma`, `hGamma`, `empErr`, `empPsi`, `empH`, `gradEmpPsi`, `hGamma_eq_min`, `pd_pointwise_identity`, `pd_pointwise_ge`, `halting_sandwich_pointwise`, `psiGamma_convex_and_smooth`, `psiGamma_lipschitz`, `qGamma_lipschitz`, `halting_sandwich`, `empH_zero`, `empPsi_convex_and_smooth` | **Fully proved from first principles.** |
| Lemma 1 (`lem:roundness`, Cone Roundness on `{-U,…,U}^d` and `{0,1}^d`) | `lemma1_roundness_ball_inscribed`, `lemma1_roundness_volume_ratio`, `lemma1_roundness_bool_log`, `lemma1_hadamard_norm_to_roundness` | **Fully proved** for the inscribed ball, exact `D`-dimensional Lebesgue volume ratio on `EuclideanSpace ℝ (Fin D)`, Hadamard norm-to-roundness reduction, and Boolean `ln(1/ρ₀)` formula. Polyhedral vertex existence + Cramer/Hadamard integer witness extraction (`|w*_j| ≤ (U √D)^D`) is taken as an explicit hypothesis `wstar`/`hcoord`. |
| Section 3, Step 2 (Unconditional replacement sensitivities for Accesses 1–4) | `precondDataset`, `access1_grad_sensitivity`, `access2_empH_sensitivity`, `localDualWeight`, `empDualMass`, `access3_dualMass_sensitivity`, `empSecondMomentMat`, `flattenMat`, `access4_secondMoment_sensitivity` | **Fully proved from first principles** on ALL inputs (realizable or adversarial, including zero rows) via `HammingAdj`. |
| Theorem 1 (`thm:privacy`, Unconditional One-Shot `ρ`-zCDP & `(ε,δ)`-DP of Genuine Adaptive Algorithm 1) | `frobNormSq_specMap_sub_le`, `symRescalingMat`, `continuous_symRescalingFlat`, `Alg1PubState`, `alg1StateStep`, `alg1State`, `alg1Basis`, `alg1Basis_isUnit`, `alg1DecodeOutput`, `alg1AdaptiveTranscriptKernel`, `alg1AdaptiveTranscript`, `alg1AdaptiveOutputKernel`, `alg1AdaptiveOutput`, `theorem1_alg1_adaptive_privacy` (plus conditional/fixed-schedule helpers `theorem1_privacy_adaptive_probZCDP`, `theorem1_privacy_adaptive_probApproxDP`, `theorem1_alg1_schedule_probZCDP_and_probApproxDP`) | **Fully proved from first principles with zero external assumptions.** Constructs the genuine adaptive outer-round Markov kernel where each round's basis `B_r(history)` depends measurably on prior rounds' noisy transcripts (symmetrization, mass guard, eigenvalue-clipped spectral rescaling, halting, abort, exhaustion), proving unconditional `ProbZCDP` of the transcript, `ProbZCDP` of the decoded first-halt output, and `ProbApproxDP` of the decoded output on ALL datasets. |
| Lemma 2 (`lem:pd`, Accelerated Primal-Dual Certificate for Noisy Linear Coupling) | `tauLC`, `alphaLC`, `bigALC`, `bigALCPrev`, `LCTrajectory`, `rAGD`, `empDualVec`, `lemma2_accelerated_primal_dual` | **Fully proved from first principles** (mirror-descent 3-point inequality, proximal maximization, smoothness, Young's inequality, exact telescoping). |
| Remark 1 (`rem:cancellation`, Exact Momentum-Noise Cancellation) | `lcWeight`, `sum_sq_fin_succ`, `remark1_momentum_noise_cancellation` | **Fully proved from first principles** (`∑ w_k² = 2(2K+1)/(3K(K+1)) ≤ 4/(3K)` and exact `K`-cancellation `σ_avg² ≤ 8/(3 n² ρ₁)`). |
| Algorithm 1 line 18 (Unconditional well-conditioning of eigenvalue-clipped rescaling) | `specMap`, `det_le_det_of_loewner`, `one_add_sum_le_prod_one_add`, `unconditional_rescaling_conditioning`, `volume_growth_constant_bounds` | **Fully proved from first principles** via Mathlib's `Matrix.IsHermitian.spectral_theorem` (including self-contained Loewner determinant monotonicity `A ⪯ B → det A ≤ det B`). |
| Lemma 3 (`lem:growth`, Eq. (9) Multi-Rank Spectral Cone Volume Growth) | `lemma3_cone_volume_growth` | **Fully proved from first principles** in exact `D`-dimensional Lebesgue measure on `EuclideanSpace ℝ (Fin D)` (halting correctness, dual lower bound `Z̃ > (5/32) α_emp`, inactive `[0,2]` clipping, `det(L_r) ≥ 2`, cone-wide distortion `‖L_r u*‖₂² < 1 + 3/(4D)`, and exact volume expansion `≥ 2/e^{3/8} ≥ 1.35`). |
| Table 2 & Theorem 2 Steps 1–2 (Unified Constant-1300 Budget, Continuous & Discrete) | `table2_constant_1300_continuous`, `table2_constant_1300_discrete` | **Fully proved** for all deterministic parameter and constant-`1300` inequalities across `E₁`–`E₅` (both continuous Gaussian and `1.001×`-variance calibrated Discrete Gaussian). |
| Theorem 2 (`thm:main`, Parts 1 & 2, Connected Adaptive Privacy + Conditional Utility, PAC Learning on `[-U, U]^d` / `{-U,…,U}^d` & `{0,1}^d`, Arithmetic Complexity) | `roundCount`, `alg1InnerSteps`, `alg1SampleThreshold`, `alg1PrescribedSpec`, `alg1RoundTrajectory`, `alg1EventE1`–`alg1EventE5`, `alg1_events_imply_lemma3_bounds`, `theorem2_volume_contradiction_termination`, `theorem2_part1_homogeneous_lp`, `theorem2_part1_absolute_violations`, `LabeledEx`, `liftLabeled`, `hammingAdj_liftSample`, `probZCDP_comp_liftSample`, `probApproxDP_comp_liftSample`, `popErr`, `measurable_popErr`, `outputPopErr`, `measurable_outputPopErr`, `iidSampleLaw`, `alg1PACJointLaw`, `vcSampleThreshold`, `HalfspaceRelativeVCBound`, `pac_union_bound_transfer`, `theorem2_part2_pac_halfspaces`, `theorem2_part2_pac_boolean_cube`, `theorem2_arithmetic_complexity` | **Connected to the SAME adaptive execution law `alg1AdaptiveTranscript`/`alg1AdaptiveOutput`; conditional on explicit external concentration tail bounds, a uniform external relative-deviation VC bound, and (for Part 2) a supplied Hadamard-bounded real separator.** All algorithmic invariants (basis invertibility, `LCTrajectory`, Hermitian `E`, Table 2 transport at explicit constant-1300 threshold `alg1SampleThreshold`, `5 R β₀ = β / 2` union bound, no-abort, volume contradiction, first-halt decoding, labeled-dataset privacy transfer via `liftSample`, measurability of `popErr`/`outputPopErr`, IID joint law integration over the real box `[-U, U]^d × {-1,+1}` covering `{-U,…,U}^d` and `{0,1}^d` at `U = 1`, and the `U = 1` log identity) are proved from first principles. Explicit hypotheses: per-round concentration tails (`hTails`/`hTails_all`), supplied real witness `w*` (`hw_ge`, `hw_coord`, `h𝒟_supp`), and uniform external VC convergence (`HalfspaceRelativeVCBound C_VC` applied to `vcSampleThreshold C_VC d α β ≤ n`). Asymptotic `O(·)` simplifications of the PAC sample rate are not formalized. |
| Appendix A, Lemma 4 (`lem:fp`, Eq. (12)–(13) Matrix-Level Hybrid Finite-Precision Analysis) | `sq_le_two_pow_two_mul_sub_one`, `lemma4_part1_unconditional_conditioning`, `lemma4_perturbed_bounds_and_halting_sandwich`, `lemma4_fp_volume_growth_factor`, `SingValBounds`, `opNormLe_abs_det_le`, `perturbation_id_singVal_and_det`, `cone_volume_transport_linear`, `lemma4_part1_matrix_conditioning`, `lemma4_part2_halting_returned_output`, `lemma4_part3_perturbed_cone_volume_growth` | **Matrix-level conditioning, returned-output guarantee, and perturbed `D`-dimensional Lebesgue cone-volume growth are proved from explicit matrix perturbation hypotheses (narrower than the paper's full bit-model Lemma 4).** Derives `SingValBounds`, `κ(B_r) ≤ 3.2^r < 2^(2R)`, and Eq. (12) `OpNormLe Δ_r (2^(-42)/D)` by matrix induction on stored bases `B : Fin (R+1) → Matrix`, proves `empErr S (B_r ū) ≤ (14/15) α_emp < α_emp` on halt, and transports actual cone Lebesgue volume through `L_r`, `(I + Δ_eig)⁻¹`, and `(I + Δ_r)⁻¹` to get a non-strict multiplicative bound `≥ 1.352 ≥ 1.35` (which holds even for empty cones; positive cone volume follows separately from realizability). Positive mass, `‖p̂/Z‖₂ < γ`, Loewner sandwich, and perturbation bounds are explicit inputs (no noisy mass guard, nonhalting hypothesis, fallback avoidance, bit-model machine, or discrete privacy proof is included here). |
| Appendix B, Remark 2 (`rem:bit-privacy`, Sharp `1/4`-Net Eigen-Quadratic Lower Bound) | `remark2_quarter_net_eigen_bound`, `remark2_quarter_net_constant` | **Fully proved from first principles** (`|vᵀ E v| ≥ (7/8) |λ|` with vanishing cross term `uᵀ E w = 0`, and `(8/7) √(2 ln 9 + ln 2) < 2.58`). |
| Non-Vacuity Witnesses & Negative Controls | `zero_measure_not_probZCDP`, `zero_measure_not_probApproxDP`, `deterministic_nonconstant_not_probZCDP`, `zero_measure_not_probMeasure`, `never_halting_fails_prob_utility`, `halfspaceRelativeVCBound_const_gt`, `witness_theorem1_alg1_concrete`, `witness_adaptive_basis_feedback_2round`, `witness_unconditional_rescaling_adversarial`, `witness_lemma1_bool_d2`, `witness_lemma2_primal_dual_concrete` | **Fully proved** (including concrete 2-round adaptive privacy without existential hiding, 2-round adaptive basis-feedback witness showing distinct round-1 gradient means at `x = 0`, negative controls rejecting zero-measure and never-halting outputs, and a quantitative universal lower bound `1 / (12 ln 4) < C_VC` proving `HalfspaceRelativeVCBound C_VC` cannot be trivially satisfied by `C_VC = 0` or an arbitrarily small `C_VC`). |

### Source Errata Noted During Formalization
1. **`sources/prob06_book.tex`, line 1083 (Appendix A, Lemma 4, Step (d), Item 2)**: the printed display writes `$c_D^D \le e^{99/256} < 1.4722$` and then asserts `$\frac{1.9970}{1.4722} > 1.3565$`. That intermediate quotient is numerically false (`1.9970 / 1.4722 ≈ 1.3564733 < 1.3565`). The mathematical theorem and final constant (`> 1.352 > 1.35`) remain valid because `e^{99/256} ≈ 1.472141 < 1.47216` and `1.9970 / 1.47216 ≈ 1.356510 > 1.3565`; `lemma4_fp_volume_growth_factor` and `lemma4_part3_perturbed_cone_volume_growth` prove and use this tighter verified bound `1.47216`.

### Explicitly Not Formalized
1. **External Concentration, Learning-Theory Tail Proofs & Asymptotic PAC Rate Simplifications**: Laurent–Massart `χ²` tails (`LM00`), predictable subgaussian martingale Chernoff concentration (`E₃`), Gaussian scalar tails (`E₄`), Gordon's Gaussian operator-norm theorem (`DS01`), `1/4`-net covering number `|𝒩| ≤ 9^D` (`Ver18`), and relative-deviation VC uniform convergence for halfspaces (`SSBD14` Theorem 28.3) are encapsulated as explicit `Prop` hypotheses (`hTails`, `hTails_all`, and the uniform predicate `HalfspaceRelativeVCBound C_VC` applied to `vcSampleThreshold C_VC d α β ≤ n`) in `theorem2_part1_homogeneous_lp` and `theorem2_part2_pac_halfspaces`. Asymptotic `O(·)` simplifications of the combined PAC sample complexity are not formalized.
2. **Polyhedral Vertex Existence / Cramer–Hadamard Witness Extraction**: Muroga's integer witness construction (`|w*_j| ≤ (U √D)^D`) on `{0,1}^d` / `{-U,…,U}^d` is an input hypothesis (`wstar`, `hw_ge`, `hw_coord`) to `lemma1_roundness_ball_inscribed`, `lemma1_hadamard_norm_to_roundness`, and `theorem2_part2_pac_halfspaces` (whose support condition covers the real box `[-U, U]^d × {-1,+1}` with a supplied real separator `w*`, without enforcing integrality or Boolean coordinates).
3. **Bit-Model Machine / Floating-Point & Discrete Gaussian Implementation**: IEEE-754 rounding operations (`fl`, `round_{Δ,0}`), Higham dot-product / pairwise-summation error propagation, backward-stable symmetric QR eigensolver guarantees (`GVL13`, `Dem97`), noisy mass-guard / nonhalting / fallback-avoidance coupling in the finite-precision loop, Canonne–Kamath–Steinke Discrete Gaussian exact coin-flip sampler & `mathcal{N}_ℤ` zCDP theorem (`CKS20` Theorems 14 & 32), and formal Turing-machine / bit-complexity cost models are not formalized; instead, the exact matrix-level perturbation, conditioning, halting, and non-strict multiplicative Lebesgue cone-volume inequalities of Lemma 4 and Remark 2 (including `P = 8R + 20D`, Eq. (12)–(13), Table 2 at `1.001×` variance, and the `7/8` one-net bound) are proved directly from explicit matrix perturbation hypotheses.
4. **Workspace Wiring**: `lakefile.toml` and `DPTheory.lean` are intentionally untouched per task isolation rules.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset Real
open scoped ENNReal NNReal BigOperators Matrix

namespace DPTheory
namespace Paper06

/-!
## Section 1: Euclidean Geometry, Huberized Hinge `ψ_γ`, Capped Halting `h_γ`, and Cone Roundness
-/

section GeometryAndLosses

/-- Standard Euclidean inner product on `Fin D → ℝ`. -/
def dot {D : ℕ} (u v : Fin D → ℝ) : ℝ :=
  ∑ j : Fin D, u j * v j

/-- Squared Euclidean norm `‖u‖₂² = ∑ j, u_j²`. -/
def normSq {D : ℕ} (u : Fin D → ℝ) : ℝ :=
  ∑ j : Fin D, (u j) ^ 2

/-- Euclidean `ℓ₂` norm `‖u‖₂ = √(∑ j, u_j²)`. -/
noncomputable def l2Norm {D : ℕ} (u : Fin D → ℝ) : ℝ :=
  Real.sqrt (normSq u)

/-- Squared Frobenius norm of a `D × D` real matrix. -/
def frobNormSq {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  ∑ i : Fin D, ∑ j : Fin D, (A i j) ^ 2

/-- Frobenius norm `‖A‖_F = √(∑_{i,j} A_{ij}²)`. -/
noncomputable def frobNorm {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- Closed Euclidean unit ball `B₂(0, 1) = {v ∈ ℝ^D : ‖v‖₂ ≤ 1}`. -/
def unitBall (D : ℕ) : Set (Fin D → ℝ) :=
  {v | l2Norm v ≤ 1}

/-- Unit sphere `𝕊^{D-1} = {v ∈ ℝ^D : ‖v‖₂ = 1}`. -/
def unitSphere (D : ℕ) : Set (Fin D → ℝ) :=
  {v | l2Norm v = 1}

/-- Scalar clipping operator `clip_{[a,b]}(z) = min(b, max(a, z))`. -/
def clip (a b z : ℝ) : ℝ :=
  min b (max a z)

lemma clip_ge_left {a b z : ℝ} (hab : a ≤ b) : a ≤ clip a b z :=
  le_min hab (le_max_left a z)

lemma clip_le_right (a b z : ℝ) : clip a b z ≤ b :=
  min_le_left b (max a z)

lemma clip_eq_self {a b z : ℝ} (ha : a ≤ z) (hb : z ≤ b) : clip a b z = z := by
  unfold clip
  rw [max_eq_right ha, min_eq_right hb]

lemma clip_eq_left {a b z : ℝ} (hab : a ≤ b) (hz : z ≤ a) : clip a b z = a := by
  unfold clip
  rw [max_eq_left hz, min_eq_right hab]

lemma clip_eq_right {a b z : ℝ} (hab : a ≤ b) (hz : b ≤ z) : clip a b z = b := by
  unfold clip
  rw [max_eq_right (hab.trans hz), min_eq_left hz]

lemma dot_comm {D : ℕ} (u v : Fin D → ℝ) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma dot_self {D : ℕ} (u : Fin D → ℝ) : dot u u = normSq u := by
  unfold dot normSq
  exact Finset.sum_congr rfl fun j _ => (sq _).symm

lemma normSq_nonneg {D : ℕ} (u : Fin D → ℝ) : 0 ≤ normSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Norm_nonneg {D : ℕ} (u : Fin D → ℝ) : 0 ≤ l2Norm u :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {D : ℕ} (u : Fin D → ℝ) : (l2Norm u) ^ 2 = normSq u :=
  Real.sq_sqrt (normSq_nonneg u)

lemma l2Norm_eq_zero_iff {D : ℕ} {u : Fin D → ℝ} : l2Norm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hsq : normSq u = 0 := by
      have := congrArg (· ^ 2) h
      simpa [l2Norm_sq] using this
    funext j
    have hj : (u j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (u i)).mp hsq j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl
    simp [l2Norm, normSq]

lemma normSq_eq_zero_iff {D : ℕ} {u : Fin D → ℝ} : normSq u = 0 ↔ u = 0 := by
  rw [← l2Norm_eq_zero_iff, l2Norm]
  exact ⟨fun h => by rw [h, Real.sqrt_zero],
    fun h => by have := congrArg (· ^ 2) h; simpa [Real.sq_sqrt (normSq_nonneg u)] using this⟩

lemma dot_zero_left {D : ℕ} (v : Fin D → ℝ) : dot 0 v = 0 := by
  simp [dot]

lemma dot_zero_right {D : ℕ} (u : Fin D → ℝ) : dot u 0 = 0 := by
  simp [dot]

lemma dot_neg_left {D : ℕ} (u v : Fin D → ℝ) : dot (-u) v = -dot u v := by
  simp [dot, Finset.sum_neg_distrib]

lemma dot_neg_right {D : ℕ} (u v : Fin D → ℝ) : dot u (-v) = -dot u v := by
  rw [dot_comm, dot_neg_left, dot_comm]

lemma dot_smul_left {D : ℕ} (c : ℝ) (u v : Fin D → ℝ) : dot (c • u) v = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_assoc]

lemma dot_smul_right {D : ℕ} (c : ℝ) (u v : Fin D → ℝ) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_add_left {D : ℕ} (u₁ u₂ v : Fin D → ℝ) : dot (u₁ + u₂) v = dot u₁ v + dot u₂ v := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp [add_mul]

lemma dot_add_right {D : ℕ} (u v₁ v₂ : Fin D → ℝ) : dot u (v₁ + v₂) = dot u v₁ + dot u v₂ := by
  rw [dot_comm, dot_add_left, dot_comm, dot_comm v₂]

lemma dot_sub_left {D : ℕ} (u₁ u₂ v : Fin D → ℝ) : dot (u₁ - u₂) v = dot u₁ v - dot u₂ v := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp [sub_mul]

lemma dot_sub_right {D : ℕ} (u v₁ v₂ : Fin D → ℝ) : dot u (v₁ - v₂) = dot u v₁ - dot u v₂ := by
  rw [dot_comm, dot_sub_left, dot_comm, dot_comm v₂]

lemma dot_sum_left {D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin D → ℝ) (v : Fin D → ℝ) :
    dot (∑ i ∈ s, f i) v = ∑ i ∈ s, dot (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dot_add_left, ih, Finset.sum_insert ha]

lemma dot_sum_right {D : ℕ} {ι : Type*} (s : Finset ι) (u : Fin D → ℝ) (f : ι → Fin D → ℝ) :
    dot u (∑ i ∈ s, f i) = ∑ i ∈ s, dot u (f i) := by
  rw [dot_comm, dot_sum_left]
  exact Finset.sum_congr rfl fun i _ => dot_comm _ _

lemma normSq_smul {D : ℕ} (c : ℝ) (u : Fin D → ℝ) : normSq (c • u) = c ^ 2 * normSq u := by
  unfold normSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_pow]

lemma l2Norm_smul {D : ℕ} (c : ℝ) (u : Fin D → ℝ) : l2Norm (c • u) = |c| * l2Norm u := by
  unfold l2Norm
  rw [normSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma normSq_neg {D : ℕ} (u : Fin D → ℝ) : normSq (-u) = normSq u := by
  unfold normSq
  exact Finset.sum_congr rfl fun j _ => by simp

lemma l2Norm_neg {D : ℕ} (u : Fin D → ℝ) : l2Norm (-u) = l2Norm u := by
  unfold l2Norm
  rw [normSq_neg]

lemma normSq_add {D : ℕ} (u v : Fin D → ℝ) :
    normSq (u + v) = normSq u + 2 * dot u v + normSq v := by
  unfold normSq dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp; ring

lemma normSq_sub {D : ℕ} (u v : Fin D → ℝ) :
    normSq (u - v) = normSq u - 2 * dot u v + normSq v := by
  unfold normSq dot
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp; ring

/-- Cauchy–Schwarz inequality in squared form. -/
lemma dot_sq_le_normSq_mul {D : ℕ} (u v : Fin D → ℝ) :
    (dot u v) ^ 2 ≤ normSq u * normSq v := by
  unfold dot normSq
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Cauchy–Schwarz inequality: `|⟨u, v⟩| ≤ ‖u‖₂ ‖v‖₂`. -/
lemma abs_dot_le_l2Norm_mul {D : ℕ} (u v : Fin D → ℝ) :
    |dot u v| ≤ l2Norm u * l2Norm v := by
  have h1 : |dot u v| ^ 2 ≤ (l2Norm u * l2Norm v) ^ 2 := by
    rw [sq_abs, mul_pow, l2Norm_sq, l2Norm_sq]
    exact dot_sq_le_normSq_mul u v
  nlinarith [abs_nonneg (dot u v), mul_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)]

lemma dot_le_l2Norm_mul {D : ℕ} (u v : Fin D → ℝ) :
    dot u v ≤ l2Norm u * l2Norm v :=
  (le_abs_self _).trans (abs_dot_le_l2Norm_mul u v)

/-- Triangle inequality for `l2Norm`. -/
lemma l2Norm_add_le {D : ℕ} (u v : Fin D → ℝ) :
    l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  have h1 : (l2Norm (u + v)) ^ 2 ≤ (l2Norm u + l2Norm v) ^ 2 := by
    rw [l2Norm_sq, normSq_add]
    have hcs := dot_le_l2Norm_mul u v
    nlinarith [l2Norm_sq u, l2Norm_sq v]
  nlinarith [l2Norm_nonneg (u + v), l2Norm_nonneg u, l2Norm_nonneg v]

lemma l2Norm_sub_le {D : ℕ} (u v : Fin D → ℝ) :
    l2Norm (u - v) ≤ l2Norm u + l2Norm v := by
  rw [sub_eq_add_neg]
  simpa [l2Norm_neg] using l2Norm_add_le u (-v)

lemma l2Norm_sum_le {D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin D → ℝ) :
    l2Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2Norm, normSq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l2Norm_add_le _ _).trans (add_le_add_right ih _)

/-- Euclidean projection onto the closed unit ball `B₂(0, 1)`. -/
noncomputable def projBall {D : ℕ} (w : Fin D → ℝ) : Fin D → ℝ :=
  if l2Norm w ≤ 1 then w else (l2Norm w)⁻¹ • w

lemma projBall_mem {D : ℕ} (w : Fin D → ℝ) : l2Norm (projBall w) ≤ 1 := by
  unfold projBall
  split_ifs with h
  · exact h
  · have hpos : 0 < l2Norm w := lt_of_lt_of_le zero_lt_one (le_of_not_ge h)
    rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- First-order variational optimality of Euclidean projection onto `B₂(0, 1)`:
for every `w ∈ ℝ^D` and every `u ∈ B₂(0, 1)`, `⟨Π(w) - w, u - Π(w)⟩ ≥ 0`. -/
theorem projBall_optimality {D : ℕ} (w u : Fin D → ℝ) (hu : l2Norm u ≤ 1) :
    0 ≤ dot (projBall w - w) (u - projBall w) := by
  unfold projBall
  split_ifs with h
  · simp [dot_zero_left]
  · have hgt : 1 < l2Norm w := lt_of_not_ge h
    have hpos : 0 < l2Norm w := lt_trans zero_lt_one hgt
    have h1 : (l2Norm w)⁻¹ • w - w = ((l2Norm w)⁻¹ - 1) • w := by
      ext j; simp; ring
    rw [h1, dot_smul_left, dot_sub_right, dot_smul_right, dot_self, ← l2Norm_sq]
    have hcoeff : (l2Norm w)⁻¹ - 1 < 0 := by
      have : (l2Norm w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      linarith
    have hdot_le : dot w u ≤ l2Norm w := by
      calc dot w u ≤ l2Norm w * l2Norm u := dot_le_l2Norm_mul w u
        _ ≤ l2Norm w * 1 := mul_le_mul_of_nonneg_left hu hpos.le
        _ = l2Norm w := mul_one _
    have hsq_eq : (l2Norm w)⁻¹ * (l2Norm w) ^ 2 = l2Norm w := by
      field_simp [hpos.ne']
    nlinarith

/-- Proximal maximization property of the projected gradient step:
`y = Π_{B₂(0,1)}(x - (1/(2β)) g)` maximizes `v ↦ ⟨g, x - v⟩ - β ‖x - v‖₂²` over `v ∈ B₂(0, 1)`. -/
theorem projBall_prox_max {D : ℕ} {β : ℝ} (hβ : 0 < β) (x g v : Fin D → ℝ)
    (hv : l2Norm v ≤ 1) :
    let y := projBall (x - (1 / (2 * β)) • g)
    dot g (x - v) - β * normSq (x - v) ≤ dot g (x - y) - β * normSq (x - y) := by
  intro y
  have hopt := projBall_optimality (x - (1 / (2 * β)) • g) v hv
  change 0 ≤ dot (y - (x - (1 / (2 * β)) • g)) (v - y) at hopt
  have hlin : y - (x - (1 / (2 * β)) • g) = (y - x) + (1 / (2 * β)) • g := by
    ext j; simp; ring
  rw [hlin, dot_add_left, dot_smul_left] at hopt
  have hscaled : 0 ≤ 2 * β * dot (y - x) (v - y) + dot g (v - y) := by
    have hmul := mul_nonneg (show 0 ≤ 2 * β by positivity) hopt
    have hc : 2 * β * (1 / (2 * β) * dot g (v - y)) = dot g (v - y) := by
      field_simp [hβ.ne']
    linarith
  have hxv : x - v = (x - y) - (v - y) := by ext j; simp
  have hnorm_exp : normSq (x - v) = normSq (x - y) - 2 * dot (x - y) (v - y) + normSq (v - y) := by
    rw [hxv, normSq_sub]
  have hdot_yx : dot (y - x) (v - y) = -dot (x - y) (v - y) := by
    have : y - x = -(x - y) := by ext j; simp
    rw [this, dot_neg_left]
  have hgv : dot g (x - v) = dot g (x - y) - dot g (v - y) := by
    rw [hxv, dot_sub_right]
  have hnn : 0 ≤ β * normSq (v - y) := mul_nonneg hβ.le (normSq_nonneg _)
  nlinarith

/-- Vector normalization `v ↦ v / ‖v‖₂` (or `0` if `v = 0`), matching Algorithm 1 line 5. -/
noncomputable def normalizeVec {D : ℕ} (v : Fin D → ℝ) : Fin D → ℝ :=
  if l2Norm v = 0 then 0 else (l2Norm v)⁻¹ • v

lemma l2Norm_normalizeVec_le_one {D : ℕ} (v : Fin D → ℝ) :
    l2Norm (normalizeVec v) ≤ 1 := by
  unfold normalizeVec
  split_ifs with h
  · simp [l2Norm, normSq]
  · have hpos : 0 < l2Norm v := lt_of_le_of_ne (l2Norm_nonneg v) (Ne.symm h)
    rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

lemma l2Norm_normalizeVec_eq_one {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) :
    l2Norm (normalizeVec v) = 1 := by
  unfold normalizeVec
  have hne : l2Norm v ≠ 0 := mt l2Norm_eq_zero_iff.mp hv
  simp only [hne, ↓reduceIte]
  have hpos : 0 < l2Norm v := lt_of_le_of_ne (l2Norm_nonneg v) (Ne.symm hne)
  rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-! ### Huberized Hinge Loss `ψ_γ`, Clipped Dual Weight `q_γ`, and Capped Halting Surrogate `h_γ` -/

/-- Clipped dual weight `q_γ(t) = clip_{[0,1]}((γ - t) / γ) ∈ [0, 1]`. -/
noncomputable def qGamma (γ t : ℝ) : ℝ :=
  clip 0 1 ((γ - t) / γ)

/-- Huberized hinge loss `ψ_γ(t)` (Eq. (2) of `prob06_book.tex`). -/
noncomputable def psiGamma (γ t : ℝ) : ℝ :=
  if t ≤ 0 then γ / 2 - t
  else if t < γ then (γ - t) ^ 2 / (2 * γ)
  else 0

/-- Capped halting surrogate `h_γ(t) = q_γ(t)² ∈ [0, 1]` (Eq. (2) of `prob06_book.tex`). -/
noncomputable def hGamma (γ t : ℝ) : ℝ :=
  (qGamma γ t) ^ 2

lemma qGamma_nonneg (γ t : ℝ) : 0 ≤ qGamma γ t :=
  clip_ge_left zero_le_one

lemma qGamma_le_one (γ t : ℝ) : qGamma γ t ≤ 1 :=
  clip_le_right 0 1 _

lemma qGamma_of_nonpos {γ t : ℝ} (hγ : 0 < γ) (ht : t ≤ 0) : qGamma γ t = 1 := by
  unfold qGamma
  refine clip_eq_right zero_le_one ?_
  rw [one_le_div hγ]
  linarith

lemma qGamma_of_mem {γ t : ℝ} (hγ : 0 < γ) (ht0 : 0 ≤ t) (htγ : t ≤ γ) :
    qGamma γ t = (γ - t) / γ := by
  unfold qGamma
  refine clip_eq_self (div_nonneg (by linarith) hγ.le) ?_
  rw [div_le_one hγ]
  linarith

lemma qGamma_of_ge {γ t : ℝ} (hγ : 0 < γ) (ht : γ ≤ t) : qGamma γ t = 0 := by
  unfold qGamma
  exact clip_eq_left zero_le_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le)

lemma hGamma_nonneg (γ t : ℝ) : 0 ≤ hGamma γ t := sq_nonneg _

lemma hGamma_le_one (γ t : ℝ) : hGamma γ t ≤ 1 := by
  unfold hGamma
  nlinarith [qGamma_nonneg γ t, qGamma_le_one γ t]

lemma hGamma_of_nonpos {γ t : ℝ} (hγ : 0 < γ) (ht : t ≤ 0) : hGamma γ t = 1 := by
  simp [hGamma, qGamma_of_nonpos hγ ht]

lemma hGamma_of_mem {γ t : ℝ} (hγ : 0 < γ) (ht0 : 0 ≤ t) (htγ : t ≤ γ) :
    hGamma γ t = ((γ - t) / γ) ^ 2 := by
  simp [hGamma, qGamma_of_mem hγ ht0 htγ]

lemma hGamma_of_ge {γ t : ℝ} (hγ : 0 < γ) (ht : γ ≤ t) : hGamma γ t = 0 := by
  simp [hGamma, qGamma_of_ge hγ ht]

lemma psiGamma_nonneg {γ : ℝ} (hγ : 0 < γ) (t : ℝ) : 0 ≤ psiGamma γ t := by
  unfold psiGamma
  split_ifs with h1 h2
  · linarith
  · positivity
  · exact le_rfl

/-- Exact identity `h_γ(t) = min(1, (2/γ) ψ_γ(t))` (Eq. (2)). -/
theorem hGamma_eq_min {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    hGamma γ t = min 1 ((2 / γ) * psiGamma γ t) := by
  unfold psiGamma
  by_cases h1 : t ≤ 0
  · simp only [h1, ↓reduceIte, hGamma_of_nonpos hγ h1]
    have hge : 1 ≤ (2 / γ) * (γ / 2 - t) := by
      have hrew : (2 / γ) * (γ / 2 - t) = 1 + (-2 * t) / γ := by field_simp [hγ.ne']; ring
      rw [hrew]
      have hnn : 0 ≤ (-2 * t) / γ := div_nonneg (by linarith) hγ.le
      linarith
    exact (min_eq_left hge).symm
  · push Not at h1
    simp only [not_le.mpr h1, ↓reduceIte]
    by_cases h2 : t < γ
    · simp only [h2, ↓reduceIte, hGamma_of_mem hγ h1.le h2.le]
      have heq : (2 / γ) * ((γ - t) ^ 2 / (2 * γ)) = ((γ - t) / γ) ^ 2 := by
        field_simp [hγ.ne']
      rw [heq]
      have hle : ((γ - t) / γ) ^ 2 ≤ 1 := by
        have h01 : 0 ≤ (γ - t) / γ ∧ (γ - t) / γ ≤ 1 := by
          refine ⟨div_nonneg (by linarith) hγ.le, ?_⟩
          rw [div_le_one hγ]; linarith
        nlinarith
      exact (min_eq_right hle).symm
    · push Not at h2
      simp only [not_lt.mpr h2, ↓reduceIte, hGamma_of_ge hγ h2, mul_zero]
      exact (min_eq_right zero_le_one).symm

/-- **Exact Primal–Dual Pointwise Identity (Eq. (3) of `prob06_book.tex`)**:
for every `γ > 0` and every `t ∈ ℝ`, `q_γ(t) (γ - t) = ψ_γ(t) + (γ / 2) q_γ(t)²`. -/
theorem pd_pointwise_identity {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    qGamma γ t * (γ - t) = psiGamma γ t + (γ / 2) * (qGamma γ t) ^ 2 := by
  unfold psiGamma
  by_cases h1 : t ≤ 0
  · simp only [h1, ↓reduceIte, qGamma_of_nonpos hγ h1]
    ring
  · push Not at h1
    simp only [not_le.mpr h1, ↓reduceIte]
    by_cases h2 : t < γ
    · simp only [h2, ↓reduceIte, qGamma_of_mem hγ h1.le h2.le]
      field_simp [hγ.ne']
      ring
    · push Not at h2
      simp only [not_lt.mpr h2, ↓reduceIte, qGamma_of_ge hγ h2]
      ring

/-- Corollary of Eq. (3): `q_γ(t) (γ - t) ≥ ψ_γ(t)`. -/
theorem pd_pointwise_ge {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    psiGamma γ t ≤ qGamma γ t * (γ - t) := by
  rw [pd_pointwise_identity hγ t]
  have : 0 ≤ (γ / 2) * (qGamma γ t) ^ 2 := by positivity
  linarith

/-- Pointwise halting sandwich (Eq. (4) pointwise): `1[t ≤ 0] ≤ h_γ(t) ≤ (2/γ) ψ_γ(t)`. -/
theorem halting_sandwich_pointwise {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    (if t ≤ 0 then (1 : ℝ) else 0) ≤ hGamma γ t ∧
      hGamma γ t ≤ (2 / γ) * psiGamma γ t := by
  constructor
  · split_ifs with ht
    · rw [hGamma_of_nonpos hγ ht]
    · exact hGamma_nonneg γ t
  · rw [hGamma_eq_min hγ t]
    exact min_le_right _ _

/-- Exact convexity + `(1/γ)`-smoothness two-sided quadratic sandwich for `ψ_γ`:
for all `γ > 0` and `s, t ∈ ℝ`,
`ψ_γ(t) - q_γ(t)(s - t) ≤ ψ_γ(s) ≤ ψ_γ(t) - q_γ(t)(s - t) + (1/(2γ))(s - t)²`. -/
theorem psiGamma_convex_and_smooth {γ : ℝ} (hγ : 0 < γ) (s t : ℝ) :
    psiGamma γ t - qGamma γ t * (s - t) ≤ psiGamma γ s ∧
      psiGamma γ s ≤ psiGamma γ t - qGamma γ t * (s - t) + (s - t) ^ 2 / (2 * γ) := by
  -- Helper characterization: ψ_γ(u) = max_{q ∈ [0,1]} (q(γ - u) - (γ/2) q²),
  -- attained uniquely at q = q_γ(u)!
  have hvar : ∀ u q : ℝ, 0 ≤ q → q ≤ 1 →
      q * (γ - u) - (γ / 2) * q ^ 2 ≤ psiGamma γ u := by
    intro u q hq0 hq1
    unfold psiGamma
    by_cases h1 : u ≤ 0
    · simp only [h1, ↓reduceIte]
      have : (γ / 2 - u) - (q * (γ - u) - (γ / 2) * q ^ 2) =
          (γ / 2) * (1 - q) ^ 2 + (1 - q) * (-u) := by ring
      nlinarith
    · push Not at h1
      simp only [not_le.mpr h1, ↓reduceIte]
      by_cases h2 : u < γ
      · simp only [h2, ↓reduceIte]
        have hdiff : (γ - u) ^ 2 / (2 * γ) - (q * (γ - u) - (γ / 2) * q ^ 2) =
            (γ - u - γ * q) ^ 2 / (2 * γ) := by
          field_simp [hγ.ne']
          ring
        have hnn : 0 ≤ (γ - u - γ * q) ^ 2 / (2 * γ) := by positivity
        linarith
      · push Not at h2
        simp only [not_lt.mpr h2, ↓reduceIte]
        have h1' : q * (γ - u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0 (by linarith)
        have h2' : 0 ≤ (γ / 2) * q ^ 2 := by positivity
        linarith
  exact ⟨by
    have hv := hvar s (qGamma γ t) (qGamma_nonneg γ t) (qGamma_le_one γ t)
    have hid := pd_pointwise_identity hγ t
    linarith, by
    have hdiff_le : ∀ a b : ℝ,
        psiGamma γ a ≤ psiGamma γ b - qGamma γ b * (a - b) + (a - b) ^ 2 / (2 * γ) := by
      intro a b
      unfold psiGamma
      by_cases ha1 : a ≤ 0 <;> by_cases hb1 : b ≤ 0
      · simp only [ha1, hb1, ↓reduceIte, qGamma_of_nonpos hγ hb1]
        have : 0 ≤ (a - b) ^ 2 / (2 * γ) := by positivity
        linarith
      · push Not at hb1
        simp only [ha1, not_le.mpr hb1, ↓reduceIte]
        by_cases hb2 : b < γ
        · simp only [hb2, ↓reduceIte, qGamma_of_mem hγ hb1.le hb2.le]
          have hid : (γ - b) ^ 2 / (2 * γ) - (γ - b) / γ * (a - b) + (a - b) ^ 2 / (2 * γ) -
              (γ / 2 - a) = a ^ 2 / (2 * γ) := by
            field_simp [hγ.ne']; ring
          have : 0 ≤ a ^ 2 / (2 * γ) := by positivity
          linarith
        · push Not at hb2
          simp only [not_lt.mpr hb2, ↓reduceIte, qGamma_of_ge hγ hb2]
          have hid : (a - b) ^ 2 / (2 * γ) - (γ / 2 - a) =
              ((a - b + γ) ^ 2 + 2 * γ * (b - γ)) / (2 * γ) := by
            field_simp [hγ.ne']; ring
          have : 0 ≤ ((a - b + γ) ^ 2 + 2 * γ * (b - γ)) / (2 * γ) := by
            apply div_nonneg _ (by positivity)
            nlinarith [sq_nonneg (a - b + γ)]
          linarith
      · push Not at ha1
        simp only [not_le.mpr ha1, hb1, ↓reduceIte, qGamma_of_nonpos hγ hb1]
        by_cases ha2 : a < γ
        · simp only [ha2, ↓reduceIte]
          have hid : (γ / 2 - b) - 1 * (a - b) + (a - b) ^ 2 / (2 * γ) -
              (γ - a) ^ 2 / (2 * γ) = (b ^ 2 - 2 * a * b) / (2 * γ) := by
            field_simp [hγ.ne']; ring
          have : 0 ≤ (b ^ 2 - 2 * a * b) / (2 * γ) := by
            apply div_nonneg _ (by positivity)
            nlinarith
          linarith
        · push Not at ha2
          simp only [not_lt.mpr ha2, ↓reduceIte]
          have hid : (γ / 2 - b) - 1 * (a - b) + (a - b) ^ 2 / (2 * γ) =
              ((a - b - γ) ^ 2 + 2 * γ * (-b)) / (2 * γ) := by
            field_simp [hγ.ne']; ring
          have : 0 ≤ ((a - b - γ) ^ 2 + 2 * γ * (-b)) / (2 * γ) := by
            apply div_nonneg _ (by positivity)
            nlinarith [sq_nonneg (a - b - γ)]
          linarith
      · push Not at ha1 hb1
        simp only [not_le.mpr ha1, not_le.mpr hb1, ↓reduceIte]
        by_cases ha2 : a < γ <;> by_cases hb2 : b < γ
        · simp only [ha2, hb2, ↓reduceIte, qGamma_of_mem hγ hb1.le hb2.le]
          have hid : (γ - b) ^ 2 / (2 * γ) - (γ - b) / γ * (a - b) + (a - b) ^ 2 / (2 * γ) -
              (γ - a) ^ 2 / (2 * γ) = 0 := by
            field_simp [hγ.ne']; ring
          linarith
        · push Not at hb2
          simp only [ha2, not_lt.mpr hb2, ↓reduceIte, qGamma_of_ge hγ hb2]
          have hid : (a - b) ^ 2 / (2 * γ) - (γ - a) ^ 2 / (2 * γ) =
              ((b - γ) * (b + γ - 2 * a)) / (2 * γ) := by
            field_simp [hγ.ne']; ring
          have : 0 ≤ ((b - γ) * (b + γ - 2 * a)) / (2 * γ) := by
            apply div_nonneg _ (by positivity)
            nlinarith
          linarith
        · push Not at ha2
          simp only [not_lt.mpr ha2, hb2, ↓reduceIte, qGamma_of_mem hγ hb1.le hb2.le]
          have hid : (γ - b) ^ 2 / (2 * γ) - (γ - b) / γ * (a - b) + (a - b) ^ 2 / (2 * γ) =
              (a - γ) ^ 2 / (2 * γ) := by
            field_simp [hγ.ne']; ring
          have : 0 ≤ (a - γ) ^ 2 / (2 * γ) := by positivity
          linarith
        · push Not at ha2 hb2
          simp only [not_lt.mpr ha2, not_lt.mpr hb2, ↓reduceIte, qGamma_of_ge hγ hb2]
          have : 0 ≤ (a - b) ^ 2 / (2 * γ) := by positivity
          linarith
    exact hdiff_le s t⟩

/-- `ψ_γ` is 1-Lipschitz on `ℝ`. -/
theorem psiGamma_lipschitz {γ : ℝ} (hγ : 0 < γ) (s t : ℝ) :
    |psiGamma γ s - psiGamma γ t| ≤ |s - t| := by
  have h1 := (psiGamma_convex_and_smooth hγ s t).1
  have h2 := (psiGamma_convex_and_smooth hγ t s).1
  rw [abs_le]
  constructor
  · have hq0 := qGamma_nonneg γ t
    have hq1 := qGamma_le_one γ t
    have : -|s - t| ≤ -qGamma γ t * (s - t) := by
      rcases le_total s t with hst | hts
      · rw [abs_of_nonpos (by linarith)]; nlinarith
      · rw [abs_of_nonneg (by linarith)]; nlinarith
    linarith
  · have hq0 := qGamma_nonneg γ s
    have hq1 := qGamma_le_one γ s
    have : qGamma γ s * (t - s) ≤ |s - t| := by
      rcases le_total s t with hst | hts
      · rw [abs_of_nonpos (by linarith)]; nlinarith
      · rw [abs_of_nonneg (by linarith)]; nlinarith
    linarith

/-- `q_γ` is `(1/γ)`-Lipschitz on `ℝ`. -/
theorem qGamma_lipschitz {γ : ℝ} (hγ : 0 < γ) (s t : ℝ) :
    |qGamma γ s - qGamma γ t| ≤ |s - t| / γ := by
  have hmax_lip : ∀ a x y : ℝ, |max a x - max a y| ≤ |x - y| := by
    intro a x y
    rw [abs_le]
    constructor <;> [skip; skip]
    · rcases le_total a y with hay | hya
      · rw [max_eq_right hay]; linarith [le_max_right a x, neg_abs_le (x - y)]
      · rw [max_eq_left hya]; linarith [le_max_left a x, abs_nonneg (x - y)]
    · rcases le_total a x with hax | hxa
      · rw [max_eq_right hax]; linarith [le_max_right a y, le_abs_self (x - y)]
      · rw [max_eq_left hxa]; linarith [le_max_left a y, abs_nonneg (x - y)]
  have hmin_lip : ∀ b x y : ℝ, |min b x - min b y| ≤ |x - y| := by
    intro b x y
    rw [abs_le]
    constructor
    · rcases le_total b x with hbx | hxb
      · rw [min_eq_left hbx]; linarith [min_le_left b y, abs_nonneg (x - y)]
      · rw [min_eq_right hxb]; linarith [min_le_right b y, neg_abs_le (x - y)]
    · rcases le_total b y with hby | hyb
      · rw [min_eq_left hby]; linarith [min_le_left b x, abs_nonneg (x - y)]
      · rw [min_eq_right hyb]; linarith [min_le_right b x, le_abs_self (x - y)]
  unfold qGamma clip
  refine (hmin_lip 1 _ _).trans ((hmax_lip 0 _ _).trans ?_)
  have heq : (γ - s) / γ - (γ - t) / γ = -(s - t) / γ := by ring
  rw [heq, abs_div, abs_neg, abs_of_pos hγ]

/-- Empirical 0–1 error `err̂_S(w) = (1/n) ∑_i 1[⟨w, a_i⟩ ≤ 0]`. -/
noncomputable def empErr {D n : ℕ} (S : Fin n → Fin D → ℝ) (w : Fin D → ℝ) : ℝ :=
  (∑ i : Fin n, if dot w (S i) ≤ 0 then (1 : ℝ) else 0) / (n : ℝ)

/-- Empirical Huberized hinge loss `Ψ_γ(u; S̃) = (1/n) ∑_i ψ_γ(⟨u, ã_i⟩)`. -/
noncomputable def empPsi {D n : ℕ} (γ : ℝ) (S : Fin n → Fin D → ℝ) (u : Fin D → ℝ) : ℝ :=
  (∑ i : Fin n, psiGamma γ (dot u (S i))) / (n : ℝ)

/-- Empirical capped halting surrogate `H(u; S̃) = (1/n) ∑_i h_γ(⟨u, ã_i⟩)`. -/
noncomputable def empH {D n : ℕ} (γ : ℝ) (S : Fin n → Fin D → ℝ) (u : Fin D → ℝ) : ℝ :=
  (∑ i : Fin n, hGamma γ (dot u (S i))) / (n : ℝ)

/-- Exact empirical gradient `∇Ψ_γ(u; S̃) = -(1/n) ∑_i q_γ(⟨u, ã_i⟩) ã_i`. -/
noncomputable def gradEmpPsi {D n : ℕ} (γ : ℝ) (S : Fin n → Fin D → ℝ) (u : Fin D → ℝ) :
    Fin D → ℝ :=
  (-(1 / (n : ℝ))) • ∑ i : Fin n, qGamma γ (dot u (S i)) • S i

/-- Open homogeneous feasible cone `K₀(S) = {w ∈ ℝ^D : ∀ i, ⟨w, a_i⟩ > 0}`. -/
def feasibleCone {D n : ℕ} (S : Fin n → Fin D → ℝ) : Set (Fin D → ℝ) :=
  {w | ∀ i : Fin n, 0 < dot w (S i)}

/-- **Exact Halting Sandwich (Eq. (4) of `prob06_book.tex`)**:
`err̂_{S̃}(u) ≤ H(u; S̃) ≤ (2/γ) Ψ_γ(u; S̃)`. -/
theorem halting_sandwich {D n : ℕ} {γ : ℝ} (hγ : 0 < γ) (S : Fin n → Fin D → ℝ)
    (u : Fin D → ℝ) :
    empErr S u ≤ empH γ S u ∧ empH γ S u ≤ (2 / γ) * empPsi γ S u := by
  unfold empErr empH empPsi
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact Finset.sum_le_sum fun i _ => (halting_sandwich_pointwise hγ (dot u (S i))).1
  · rw [mul_div_assoc', Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact Finset.sum_le_sum fun i _ => (halting_sandwich_pointwise hγ (dot u (S i))).2

/-- Empirical `H(0; S̃) = 1` for `n ≥ 1`. -/
lemma empH_zero {D n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) (S : Fin n → Fin D → ℝ) :
    empH γ S 0 = 1 := by
  unfold empH
  have hterm : ∀ i : Fin n, hGamma γ (dot 0 (S i)) = 1 := fun i => by
    rw [dot_zero_left, hGamma_of_nonpos hγ le_rfl]
  simp_rw [hterm]
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [Finset.sum_const, nsmul_eq_mul, div_self hne]

/-- Convexity and `(1/γ)`-smoothness of the empirical objective `Ψ_γ(·; S̃)` when `‖ã_i‖₂ ≤ 1`:
`Ψ_γ(x) + ⟨∇Ψ_γ(x), y - x⟩ ≤ Ψ_γ(y) ≤ Ψ_γ(x) + ⟨∇Ψ_γ(x), y - x⟩ + (1/(2γ)) ‖y - x‖₂²`. -/
theorem empPsi_convex_and_smooth {D n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ)
    (S : Fin n → Fin D → ℝ) (hnorm : ∀ i, l2Norm (S i) ≤ 1) (x y : Fin D → ℝ) :
    empPsi γ S x + dot (gradEmpPsi γ S x) (y - x) ≤ empPsi γ S y ∧
      empPsi γ S y ≤ empPsi γ S x + dot (gradEmpPsi γ S x) (y - x) +
        normSq (y - x) / (2 * γ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hgrad_dot : dot (gradEmpPsi γ S x) (y - x) =
      -((∑ i : Fin n, qGamma γ (dot x (S i)) * (dot y (S i) - dot x (S i))) / (n : ℝ)) := by
    unfold gradEmpPsi
    rw [dot_smul_left, dot_sum_left]
    have hterm : ∀ i : Fin n,
        dot (qGamma γ (dot x (S i)) • S i) (y - x) =
          qGamma γ (dot x (S i)) * (dot y (S i) - dot x (S i)) := fun i => by
      rw [dot_smul_left, dot_comm (S i), dot_sub_left]
    simp_rw [hterm]
    ring
  rw [hgrad_dot]
  unfold empPsi
  constructor
  · have hsum : ∑ i : Fin n, (psiGamma γ (dot x (S i)) -
        qGamma γ (dot x (S i)) * (dot y (S i) - dot x (S i))) ≤
        ∑ i : Fin n, psiGamma γ (dot y (S i)) :=
      Finset.sum_le_sum fun i _ => (psiGamma_convex_and_smooth hγ (dot y (S i)) (dot x (S i))).1
    rw [Finset.sum_sub_distrib] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hn_pos.le
    rw [sub_div] at hdiv
    linarith
  · have hsum : ∑ i : Fin n, psiGamma γ (dot y (S i)) ≤
        ∑ i : Fin n, (psiGamma γ (dot x (S i)) -
          qGamma γ (dot x (S i)) * (dot y (S i) - dot x (S i)) +
          normSq (y - x) / (2 * γ)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 := (psiGamma_convex_and_smooth hγ (dot y (S i)) (dot x (S i))).2
      have hcs : (dot y (S i) - dot x (S i)) ^ 2 ≤ normSq (y - x) := by
        rw [← dot_sub_left]
        calc (dot (y - x) (S i)) ^ 2
            ≤ normSq (y - x) * normSq (S i) := dot_sq_le_normSq_mul (y - x) (S i)
          _ ≤ normSq (y - x) * 1 := by
              apply mul_le_mul_of_nonneg_left _ (normSq_nonneg _)
              have := hnorm i
              nlinarith [l2Norm_sq (S i), l2Norm_nonneg (S i)]
          _ = normSq (y - x) := mul_one _
      have hdiv_le : (dot y (S i) - dot x (S i)) ^ 2 / (2 * γ) ≤ normSq (y - x) / (2 * γ) :=
        div_le_div_of_nonneg_right hcs (by positivity)
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hn_pos.le
    rw [add_div, sub_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
    linarith

/-! ### Lemma 1 (Muroga–Hadamard Initial Cone Roundness, `lem:roundness`) -/

/-- Exact equivalence between `Fin D → ℝ` and `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def toEuclid {D : ℕ} (v : Fin D → ℝ) : EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm v

lemma norm_toEuclid {D : ℕ} (v : Fin D → ℝ) : ‖toEuclid v‖ = l2Norm v := by
  rw [EuclideanSpace.norm_eq]
  unfold l2Norm normSq
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp [toEuclid, Real.norm_eq_abs, sq_abs]

lemma dist_toEuclid {D : ℕ} (u v : Fin D → ℝ) : dist (toEuclid u) (toEuclid v) = l2Norm (u - v) := by
  rw [dist_eq_norm]
  have : toEuclid u - toEuclid v = toEuclid (u - v) := rfl
  rw [this, norm_toEuclid]

/-- **Lemma 1 (Part A — Inscribed Ball from Integer Witness, `lem:roundness`)**:
Given a realizable witness `w* ∈ ℝ^D` with `‖w*‖₂ ≥ 1`, `⟨w*, a_i⟩ ≥ 1` for all `i`, and
`‖a_i‖₂ ≤ U √D` (`U ≥ 1`, `D ≥ 2`), setting
`ρ₀ := 1 / (2 U √D ‖w*‖₂)` and `ŵ := (1 - ρ₀) (w* / ‖w*‖₂)`,
we have `ρ₀ < 1/2` and `B₂(ŵ, ρ₀) ⊆ K₀(S) ∩ B₂(0, 1)`. -/
theorem lemma1_roundness_ball_inscribed {D n : ℕ} (hD : 2 ≤ D)
    {U : ℝ} (hU : 1 ≤ U) (S : Fin n → Fin D → ℝ)
    (ha_norm : ∀ i, l2Norm (S i) ≤ U * Real.sqrt D)
    (wstar : Fin D → ℝ) (hw_ge : 1 ≤ l2Norm wstar)
    (hw_feas : ∀ i, 1 ≤ dot wstar (S i)) :
    let ρ₀ := 1 / (2 * U * Real.sqrt D * l2Norm wstar)
    let what := ((1 - ρ₀) / l2Norm wstar) • wstar
    0 < ρ₀ ∧ ρ₀ < 1 / 2 ∧
      ∀ w : Fin D → ℝ, l2Norm (w - what) ≤ ρ₀ →
        w ∈ feasibleCone S ∧ l2Norm w ≤ 1 := by
  intro ρ₀ what
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hsqrtD_ge : Real.sqrt 2 ≤ Real.sqrt D := Real.sqrt_le_sqrt (by exact_mod_cast hD)
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hsqrtD_gt1 : (1 : ℝ) < Real.sqrt D := lt_of_lt_of_le hsqrt2_gt1 hsqrtD_ge
  have hsqrtD_pos : 0 < Real.sqrt D := lt_trans zero_lt_one hsqrtD_gt1
  have hw_pos : 0 < l2Norm wstar := lt_of_lt_of_le zero_lt_one hw_ge
  have hden_pos : 0 < 2 * U * Real.sqrt D * l2Norm wstar := by positivity
  have hρ_pos : 0 < ρ₀ := one_div_pos.mpr hden_pos
  have hden_gt2 : (2 : ℝ) < 2 * U * Real.sqrt D * l2Norm wstar := by
    have h1 : 1 < U * Real.sqrt D := by nlinarith
    nlinarith
  have hρ_lt : ρ₀ < 1 / 2 := by
    dsimp [ρ₀]
    rw [one_div_lt_one_div hden_pos two_pos]
    exact hden_gt2
  refine ⟨hρ_pos, hρ_lt, fun w hw_ball => ?_⟩
  have hwhat_norm : l2Norm what = 1 - ρ₀ := by
    dsimp [what]
    rw [l2Norm_smul, abs_of_pos (div_pos (by linarith) hw_pos), div_mul_cancel₀ _ hw_pos.ne']
  constructor
  · -- w ∈ feasibleCone S
    intro i
    have hdecomp : w = what + (w - what) := by ext j; simp
    rw [hdecomp, dot_add_left]
    have h1 : (1 - ρ₀) / l2Norm wstar ≤ dot what (S i) := by
      dsimp [what]
      rw [dot_smul_left]
      have hcoeff : 0 ≤ (1 - ρ₀) / l2Norm wstar := div_nonneg (by linarith) hw_pos.le
      have := mul_le_mul_of_nonneg_left (hw_feas i) hcoeff
      linarith
    have h2 : -(ρ₀ * (U * Real.sqrt D)) ≤ dot (w - what) (S i) := by
      have habs := abs_dot_le_l2Norm_mul (w - what) (S i)
      have hprod : l2Norm (w - what) * l2Norm (S i) ≤ ρ₀ * (U * Real.sqrt D) :=
        mul_le_mul hw_ball (ha_norm i) (l2Norm_nonneg _) hρ_pos.le
      have := (abs_le.mp (habs.trans hprod)).1
      linarith
    have hU_ne : U ≠ 0 := by linarith
    have hprod_eq : ρ₀ * (U * Real.sqrt D) = 1 / (2 * l2Norm wstar) := by
      dsimp [ρ₀]
      field_simp [hU_ne, hsqrtD_pos.ne', hw_pos.ne']
    have hpos_margin : 0 < (1 - ρ₀) / l2Norm wstar - 1 / (2 * l2Norm wstar) := by
      have : (1 - ρ₀) / l2Norm wstar - 1 / (2 * l2Norm wstar) =
          (1 / 2 - ρ₀) / l2Norm wstar := by field_simp [hw_pos.ne']; ring
      rw [this]
      exact div_pos (by linarith) hw_pos
    linarith
  · -- ‖w‖₂ ≤ 1
    have hdecomp : w = what + (w - what) := by ext j; simp
    calc l2Norm w = l2Norm (what + (w - what)) := by rw [← hdecomp]
      _ ≤ l2Norm what + l2Norm (w - what) := l2Norm_add_le _ _
      _ ≤ (1 - ρ₀) + ρ₀ := by rw [hwhat_norm]; linarith
      _ = 1 := by ring

/-- **Lemma 1 (Part B — Exact Euclidean Volume Ratio, `lem:roundness`)**:
If `B₂(ŵ, ρ₀) ⊆ K₀(S) ∩ B₂(0, 1)` with `ρ₀ ≥ 0`, then in `D`-dimensional Lebesgue measure on
`EuclideanSpace ℝ (Fin D)`,
`vol(K₀(S) ∩ B₂(0, 1)) ≥ ρ₀^D · vol(B₂(0, 1))`. -/
theorem lemma1_roundness_volume_ratio {D n : ℕ} (hD : 0 < D) (S : Fin n → Fin D → ℝ)
    (what : Fin D → ℝ) {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀)
    (hsub : ∀ w : Fin D → ℝ, l2Norm (w - what) ≤ ρ₀ →
      w ∈ feasibleCone S ∧ l2Norm w ≤ 1) :
    ENNReal.ofReal (ρ₀ ^ D) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) ≤
      volume (toEuclid '' (feasibleCone S ∩ unitBall D)) := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hball_sub : Metric.closedBall (toEuclid what) ρ₀ ⊆
      toEuclid '' (feasibleCone S ∩ unitBall D) := by
    intro x hx
    let w : Fin D → ℝ := EuclideanSpace.equiv (Fin D) ℝ x
    have hx_eq : toEuclid w = x := (EuclideanSpace.equiv (Fin D) ℝ).symm_apply_apply x
    have hdist : l2Norm (w - what) ≤ ρ₀ := by
      rw [← dist_toEuclid, hx_eq]
      exact Metric.mem_closedBall.mp hx
    exact ⟨w, hsub w hdist, hx_eq⟩
  calc ENNReal.ofReal (ρ₀ ^ D) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1)
      = volume (Metric.closedBall (toEuclid what) ρ₀) := by
        rw [EuclideanSpace.volume_closedBall (Fin D) (toEuclid what) ρ₀,
            EuclideanSpace.volume_closedBall (Fin D) 0 1,
            Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
            ENNReal.ofReal_pow hρ]
    _ ≤ volume (toEuclid '' (feasibleCone S ∩ unitBall D)) := measure_mono hball_sub

/-- **Lemma 1 (Part C — Explicit Muroga–Hadamard Roundness Formula on `{-U,…,U}^d` and `{0,1}^d`)**:
With `ρ₀ = 1 / (2 U D (U √D)^D)` and `U = 1`, `ln(1/ρ₀) = ((D + 2)/2) ln D + ln 2`. -/
theorem lemma1_roundness_bool_log {D : ℕ} (hD : 2 ≤ D) :
    let ρ₀ : ℝ := 1 / (2 * (D : ℝ) * (Real.sqrt D) ^ D)
    0 < ρ₀ ∧ Real.log (1 / ρ₀) = ((D : ℝ) + 2) / 2 * Real.log D + Real.log 2 := by
  intro ρ₀
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hden_pos : 0 < 2 * (D : ℝ) * (Real.sqrt D) ^ D := by positivity
  refine ⟨one_div_pos.mpr hden_pos, ?_⟩
  have hinv : 1 / ρ₀ = 2 * (D : ℝ) * (Real.sqrt D) ^ D := by
    dsimp [ρ₀]; rw [one_div_one_div]
  rw [hinv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul two_ne_zero hD_pos.ne', Real.log_pow, Real.log_sqrt hD_pos.le]
  ring

/-- Bounding `‖w*‖₂ ≤ √D · (U √D)^D` from coordinatewise Hadamard bound `|w*_j| ≤ (U √D)^D`,
yielding `1 / (2 U D (U √D)^D) ≤ 1 / (2 U √D ‖w*‖₂)`. -/
theorem lemma1_hadamard_norm_to_roundness {D : ℕ} (hD : 2 ≤ D) {U : ℝ} (hU : 1 ≤ U)
    (wstar : Fin D → ℝ) (hw_ge : 1 ≤ l2Norm wstar)
    (hcoord : ∀ j : Fin D, |wstar j| ≤ (U * Real.sqrt D) ^ D) :
    l2Norm wstar ≤ Real.sqrt D * (U * Real.sqrt D) ^ D ∧
      1 / (2 * U * (D : ℝ) * (U * Real.sqrt D) ^ D) ≤
        1 / (2 * U * Real.sqrt D * l2Norm wstar) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hB_nn : 0 ≤ (U * Real.sqrt D) ^ D := by positivity
  have hnorm_le : l2Norm wstar ≤ Real.sqrt D * (U * Real.sqrt D) ^ D := by
    have hsq : normSq wstar ≤ (D : ℝ) * ((U * Real.sqrt D) ^ D) ^ 2 := by
      unfold normSq
      calc ∑ j : Fin D, (wstar j) ^ 2
          ≤ ∑ _j : Fin D, ((U * Real.sqrt D) ^ D) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have := hcoord j
            rw [← sq_abs]
            nlinarith [abs_nonneg (wstar j)]
        _ = (D : ℝ) * ((U * Real.sqrt D) ^ D) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hsq2 : (l2Norm wstar) ^ 2 ≤ (Real.sqrt D * (U * Real.sqrt D) ^ D) ^ 2 := by
      rw [l2Norm_sq, mul_pow, Real.sq_sqrt hD_pos.le]
      exact hsq
    nlinarith [l2Norm_nonneg wstar, mul_nonneg hsqrt_pos.le hB_nn]
  refine ⟨hnorm_le, ?_⟩
  have hw_pos : 0 < l2Norm wstar := lt_of_lt_of_le zero_lt_one hw_ge
  apply one_div_le_one_div_of_le (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hnorm_le (show 0 ≤ 2 * U * Real.sqrt D by positivity)
  calc 2 * U * Real.sqrt D * l2Norm wstar
      ≤ 2 * U * Real.sqrt D * (Real.sqrt D * (U * Real.sqrt D) ^ D) := hmul
    _ = 2 * U * (Real.sqrt D * Real.sqrt D) * (U * Real.sqrt D) ^ D := by ring
    _ = 2 * U * (D : ℝ) * (U * Real.sqrt D) ^ D := by rw [Real.mul_self_sqrt hD_pos.le]

end GeometryAndLosses

/-!
## Section 2: Continuous Adaptive `ProbZCDP` Composition and Unconditional Privacy (Theorem 1)
-/

section UnconditionalPrivacy

/-! ### Rényi Divergence Tensorization, Adaptive Density Composition, and Bun–Steinke Conversion -/

/-- Helper: extract absolute continuity and moment bound from `renyiDiv r P Q ≤ ofReal a`. -/
lemma renyiDiv_extract_moment {β : Type*} [MeasurableSpace β]
    {r : ℝ} (hr : 1 < r) (P Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {a : ℝ} (ha : 0 ≤ a) (hle : renyiDiv r P Q ≤ ENNReal.ofReal a) :
    P ≪ Q ∧ ∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q ≤ ENNReal.ofReal (Real.exp ((r - 1) * a)) := by
  have hr1 : 0 < r - 1 := by linarith
  by_cases hac : P ≪ Q
  · refine ⟨hac, ?_⟩
    by_cases hI : ∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q = ⊤
    · simp [renyiDiv, hr, hac, hI] at hle
    · rw [renyiDiv_of_ac hr hac hI] at hle
      have hreal := (ENNReal.ofReal_le_ofReal_iff ha).mp hle
      by_cases hI0 : (∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q).toReal = 0
      · have h0 : ∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hI0 |>.resolve_right hI
        rw [h0]; exact bot_le
      · have hIpos : 0 < (∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hI0)
        have hlog : Real.log (∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q).toReal ≤ (r - 1) * a := by
          have := mul_le_mul_of_nonneg_left hreal hr1.le
          rwa [← mul_assoc, mul_inv_cancel₀ hr1.ne', one_mul] at this
        have hexp := Real.exp_le_exp.mpr hlog
        rw [Real.exp_log hIpos] at hexp
        rw [← ENNReal.ofReal_toReal hI]
        exact ENNReal.ofReal_le_ofReal hexp
  · rw [renyiDiv_of_not_ac hr hac] at hle
    exact absurd (top_le_iff.mp hle) ENNReal.ofReal_ne_top

/-- Helper: conclude `renyiDiv r P Q ≤ ofReal a` from absolute continuity and moment bound. -/
lemma renyiDiv_le_of_moment {β : Type*} [MeasurableSpace β]
    {r : ℝ} (hr : 1 < r) (P Q : Measure β)
    {a : ℝ} (ha : 0 ≤ a) (hac : P ≪ Q)
    (hI_le : ∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q ≤ ENNReal.ofReal (Real.exp ((r - 1) * a))) :
    renyiDiv r P Q ≤ ENNReal.ofReal a := by
  have hr1 : 0 < r - 1 := by linarith
  have hI_ne_top : ∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI_le
  rw [renyiDiv_of_ac hr hac hI_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have htoReal : (∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q).toReal ≤ Real.exp ((r - 1) * a) := by
    have h := (ENNReal.toReal_le_toReal hI_ne_top ENNReal.ofReal_ne_top).mpr hI_le
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
  by_cases h0 : (∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q).toReal = 0
  · rw [h0, Real.log_zero, mul_zero]; exact ha
  · have hpos : 0 < (∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    have hlog := Real.log_le_log hpos htoReal
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hr1).le
    rwa [← mul_assoc, inv_mul_cancel₀ hr1.ne', one_mul] at hmul

/-- Rényi divergence is preserved by measurable equivalences (`MeasurableEquiv`). -/
lemma renyiDiv_map_equiv {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (r : ℝ) (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (e : β ≃ᵐ γ) :
    renyiDiv r (P.map e) (Q.map e) = renyiDiv r P Q := by
  have : IsProbabilityMeasure (P.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (Q.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ]; simp⟩
  by_cases hr : 1 < r
  · have hac_iff : P.map e ≪ Q.map e ↔ P ≪ Q := by
      constructor
      · intro h
        rw [Measure.AbsolutelyContinuous]
        intro s hs
        by_cases hsm : MeasurableSet s
        · have h1 : (Q.map e) (e '' s) = 0 := by
            rw [Measure.map_apply e.measurable (e.measurableSet_image.mpr hsm),
                Set.preimage_image_eq _ e.injective]
            exact hs
          have h2 := h h1
          rwa [Measure.map_apply e.measurable (e.measurableSet_image.mpr hsm),
               Set.preimage_image_eq _ e.injective] at h2
        · obtain ⟨t, hst, htm, htq⟩ := exists_measurable_superset_of_null hs
          have h1 : (Q.map e) (e '' t) = 0 := by
            rw [Measure.map_apply e.measurable (e.measurableSet_image.mpr htm),
                Set.preimage_image_eq _ e.injective]
            exact htq
          have h2 := h h1
          rw [Measure.map_apply e.measurable (e.measurableSet_image.mpr htm),
              Set.preimage_image_eq _ e.injective] at h2
          exact measure_mono_null hst h2
      · intro h
        exact Measure.AbsolutelyContinuous.map h e.measurable
    by_cases hac : P ≪ Q
    · have hac' : P.map e ≪ Q.map e := hac_iff.mpr hac
      have hwd : P.map e = (Q.map e).withDensity (fun c => P.rnDeriv Q (e.symm c)) := by
        ext S hS
        rw [withDensity_apply _ hS, Measure.map_apply e.measurable hS, ← lintegral_indicator hS]
        have hcomp_m : Measurable (S.indicator (fun c => P.rnDeriv Q (e.symm c))) :=
          ((P.measurable_rnDeriv Q).comp e.symm.measurable).indicator hS
        rw [lintegral_map hcomp_m e.measurable]
        conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P Q hac,
                        withDensity_apply _ (e.measurable hS),
                        ← lintegral_indicator (e.measurable hS)]
        refine lintegral_congr fun b => ?_
        by_cases hb : e b ∈ S
        · simp [Set.indicator_of_mem hb, Set.indicator_of_mem (show b ∈ e ⁻¹' S from hb)]
        · simp [Set.indicator_of_notMem hb, Set.indicator_of_notMem (show b ∉ e ⁻¹' S from hb)]
      have hrn : (P.map e).rnDeriv (Q.map e) =ᵐ[Q.map e] fun c => P.rnDeriv Q (e.symm c) := by
        conv_lhs => rw [hwd]
        exact Measure.rnDeriv_withDensity (Q.map e)
          ((P.measurable_rnDeriv Q).comp e.symm.measurable)
      have hI : ∫⁻ c, ((P.map e).rnDeriv (Q.map e) c) ^ r ∂(Q.map e) =
          ∫⁻ b, (P.rnDeriv Q b) ^ r ∂Q := by
        have hcongr : ∫⁻ c, ((P.map e).rnDeriv (Q.map e) c) ^ r ∂(Q.map e) =
            ∫⁻ c, (P.rnDeriv Q (e.symm c)) ^ r ∂(Q.map e) :=
          lintegral_congr_ae (hrn.mono fun c hc => by simp [hc])
        have hmr : Measurable (fun c => (P.rnDeriv Q (e.symm c)) ^ r) :=
          ((P.measurable_rnDeriv Q).comp e.symm.measurable).pow_const r
        rw [hcongr, lintegral_map hmr e.measurable]
        simp
      simp only [renyiDiv, hr, ↓reduceIte, hac, hac', hI]
    · have hnot' : ¬ P.map e ≪ Q.map e := fun h => hac (hac_iff.mp h)
      rw [renyiDiv_of_not_ac hr hnot', renyiDiv_of_not_ac hr hac]
  · simp [renyiDiv, hr]

/-- **Continuous Adaptive `compProd` Rényi Composition via Jointly Measurable Density Ratio**:
if `D_r(P₁ ‖ Q₁) ≤ a₁` and `κ₁ b = (κ₂ b).withDensity (g b ·)` for a jointly measurable density
ratio `g : β × γ → ℝ≥0∞` whose `r`-th moment under `κ₂ b` is uniformly bounded by
`exp((r - 1) a₂)`, then `D_r(P₁ ⊗ κ₁ ‖ Q₁ ⊗ κ₂) ≤ a₁ + a₂`! -/
theorem renyiDiv_compProd_of_density {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {r : ℝ} (hr : 1 < r)
    (P₁ Q₁ : Measure β) [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    (κ₁ κ₂ : Kernel β γ) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (g : β × γ → ℝ≥0∞) (hg : Measurable g)
    (hwd_k : ∀ b, κ₁ b = (κ₂ b).withDensity (fun c => g (b, c)))
    {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h₁ : renyiDiv r P₁ Q₁ ≤ ENNReal.ofReal a₁)
    (h₂ : ∀ b, ∫⁻ c, (g (b, c)) ^ r ∂(κ₂ b) ≤ ENNReal.ofReal (Real.exp ((r - 1) * a₂))) :
    renyiDiv r (P₁.compProd κ₁) (Q₁.compProd κ₂) ≤ ENNReal.ofReal (a₁ + a₂) := by
  obtain ⟨hac₁, hI₁⟩ := renyiDiv_extract_moment hr P₁ Q₁ ha₁ h₁
  let f₁ : β → ℝ≥0∞ := P₁.rnDeriv Q₁
  have hf₁m : Measurable f₁ := P₁.measurable_rnDeriv Q₁
  have hfgm : Measurable (fun p : β × γ => f₁ p.1 * g p) :=
    (hf₁m.comp measurable_fst).mul hg
  have hwd : P₁.compProd κ₁ = (Q₁.compProd κ₂).withDensity (fun p => f₁ p.1 * g p) := by
    ext S hS
    rw [withDensity_apply _ hS, Measure.compProd_apply hS, ← lintegral_indicator hS,
        Measure.lintegral_compProd (hfgm.indicator hS)]
    have hP₁ : P₁ = Q₁.withDensity f₁ := (Measure.withDensity_rnDeriv_eq P₁ Q₁ hac₁).symm
    conv_lhs => rw [hP₁]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hf₁m.aemeasurable
          (Kernel.measurable_kernel_prodMk_left hS).aemeasurable]
    refine lintegral_congr fun b => ?_
    change f₁ b * κ₁ b (Prod.mk b ⁻¹' S) = _
    have hgi : Measurable ((Prod.mk b ⁻¹' S).indicator (fun c => g (b, c))) :=
      (hg.comp (measurable_const.prodMk measurable_id)).indicator (measurable_prodMk_left hS)
    rw [hwd_k b, withDensity_apply _ (measurable_prodMk_left hS),
        ← lintegral_indicator (measurable_prodMk_left hS),
        ← lintegral_const_mul _ hgi]
    refine lintegral_congr fun c => ?_
    by_cases hbc : (b, c) ∈ S
    · simp [Set.indicator_of_mem hbc, Set.indicator_of_mem (show c ∈ Prod.mk b ⁻¹' S from hbc)]
    · simp [Set.indicator_of_notMem hbc,
            Set.indicator_of_notMem (show c ∉ Prod.mk b ⁻¹' S from hbc)]
  have hac : P₁.compProd κ₁ ≪ Q₁.compProd κ₂ := by
    rw [hwd]; exact withDensity_absolutelyContinuous _ _
  have hrn : (P₁.compProd κ₁).rnDeriv (Q₁.compProd κ₂) =ᵐ[Q₁.compProd κ₂]
      fun p => f₁ p.1 * g p := by
    conv_lhs => rw [hwd]
    exact Measure.rnDeriv_withDensity (Q₁.compProd κ₂) hfgm
  refine renyiDiv_le_of_moment hr _ _ (add_nonneg ha₁ ha₂) hac ?_
  calc ∫⁻ p, ((P₁.compProd κ₁).rnDeriv (Q₁.compProd κ₂) p) ^ r ∂(Q₁.compProd κ₂)
      = ∫⁻ p, (f₁ p.1 * g p) ^ r ∂(Q₁.compProd κ₂) :=
          lintegral_congr_ae (hrn.mono fun p hp => by simp [hp])
    _ = ∫⁻ b, ∫⁻ c, (f₁ b) ^ r * (g (b, c)) ^ r ∂(κ₂ b) ∂Q₁ := by
          have hm : Measurable (fun p : β × γ => (f₁ p.1 * g p) ^ r) := hfgm.pow_const r
          rw [Measure.lintegral_compProd hm]
          refine lintegral_congr fun b => lintegral_congr fun c => ?_
          exact ENNReal.mul_rpow_of_nonneg _ _ (by linarith)
    _ = ∫⁻ b, (f₁ b) ^ r * (∫⁻ c, (g (b, c)) ^ r ∂(κ₂ b)) ∂Q₁ := by
          refine lintegral_congr fun b => ?_
          exact lintegral_const_mul _ ((hg.comp (measurable_const.prodMk measurable_id)).pow_const r)
    _ ≤ ∫⁻ b, (f₁ b) ^ r * ENNReal.ofReal (Real.exp ((r - 1) * a₂)) ∂Q₁ :=
          lintegral_mono fun b => by gcongr; exact h₂ b
    _ = (∫⁻ b, (f₁ b) ^ r ∂Q₁) * ENNReal.ofReal (Real.exp ((r - 1) * a₂)) :=
          lintegral_mul_const _ (hf₁m.pow_const r)
    _ ≤ ENNReal.ofReal (Real.exp ((r - 1) * a₁)) * ENNReal.ofReal (Real.exp ((r - 1) * a₂)) := by
          gcongr
    _ = ENNReal.ofReal (Real.exp ((r - 1) * (a₁ + a₂))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 2; ring

/-- Tensorization of Rényi divergence across 2-products of probability measures. -/
theorem renyiDiv_prod_le_add {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {r : ℝ} (hr : 1 < r)
    (P₁ Q₁ : Measure β) (P₂ Q₂ : Measure γ)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h₁ : renyiDiv r P₁ Q₁ ≤ ENNReal.ofReal a₁)
    (h₂ : renyiDiv r P₂ Q₂ ≤ ENNReal.ofReal a₂) :
    renyiDiv r (P₁.prod P₂) (Q₁.prod Q₂) ≤ ENNReal.ofReal (a₁ + a₂) := by
  obtain ⟨hac₂, hI₂⟩ := renyiDiv_extract_moment hr P₂ Q₂ ha₂ h₂
  rw [← Measure.compProd_const (μ := P₁) (ν := P₂), ← Measure.compProd_const (μ := Q₁) (ν := Q₂)]
  refine renyiDiv_compProd_of_density hr P₁ Q₁ (Kernel.const β P₂) (Kernel.const β Q₂)
    (fun p => P₂.rnDeriv Q₂ p.2) ((P₂.measurable_rnDeriv Q₂).comp measurable_snd)
    (fun _ => (Measure.withDensity_rnDeriv_eq P₂ Q₂ hac₂).symm) ha₁ ha₂ h₁ (fun _ => hI₂)

/-- Tensorization of Rényi divergence across `Fin k`-indexed product probability measures. -/
theorem renyiDiv_pi_le_sum {k : ℕ} {β : Fin k → Type*} [∀ j, MeasurableSpace (β j)]
    {r : ℝ} (hr : 1 < r)
    (P Q : ∀ j : Fin k, Measure (β j))
    [∀ j, IsProbabilityMeasure (P j)] [∀ j, IsProbabilityMeasure (Q j)]
    (a : Fin k → ℝ) (ha : ∀ j, 0 ≤ a j)
    (h : ∀ j, renyiDiv r (P j) (Q j) ≤ ENNReal.ofReal (a j)) :
    renyiDiv r (Measure.pi P) (Measure.pi Q) ≤ ENNReal.ofReal (∑ j : Fin k, a j) := by
  induction k with
  | zero =>
    have heq : P = Q := funext fun j => j.elim0
    subst heq; simp
  | succ k ih =>
    let P' : ∀ j : Fin k, Measure (β (Fin.succAbove 0 j)) := fun j => P (Fin.succAbove 0 j)
    let Q' : ∀ j : Fin k, Measure (β (Fin.succAbove 0 j)) := fun j => Q (Fin.succAbove 0 j)
    let a' : Fin k → ℝ := fun j => a (Fin.succAbove 0 j)
    have hrest := ih P' Q' a' (fun j => ha _) (fun j => h _)
    have hsum_nn : 0 ≤ ∑ j : Fin k, a' j := Finset.sum_nonneg fun j _ => ha _
    have hprod := renyiDiv_prod_le_add hr (P 0) (Q 0) (Measure.pi P') (Measure.pi Q')
      (ha 0) hsum_nn (h 0) hrest
    let e := (MeasurableEquiv.piFinSuccAbove β 0).symm
    have hmap_eq : ∀ (R : ∀ j : Fin (k + 1), Measure (β j)) [∀ j, IsProbabilityMeasure (R j)],
        ((R 0).prod (Measure.pi fun j : Fin k => R (Fin.succAbove 0 j))).map e = Measure.pi R := by
      intro R _
      have hmp := measurePreserving_piFinSuccAbove R 0
      rw [← hmp.map_eq, Measure.map_map e.measurable (MeasurableEquiv.piFinSuccAbove β 0).measurable,
          MeasurableEquiv.symm_comp_self, Measure.map_id]
    rw [← hmap_eq P, ← hmap_eq Q, renyiDiv_map_equiv r _ _ e]
    simpa [Fin.sum_univ_succ, a', P', Q'] using hprod

/-- **Bun–Steinke Proposition 1.3 (`ProbZCDP` → `ProbApproxDP`)**:
for `ρ > 0` and `δ ∈ (0, 1)`, `ρ`-`ProbZCDP` implies `(ρ + 2 √(ρ ln(1/δ)), δ)`-`ProbApproxDP`. -/
theorem probZCDP_toProbApproxDP {α β : Type*} [MeasurableSpace β]
    {M : α → Measure β} {Adj : α → α → Prop}
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM : ProbZCDP M Adj ρ) :
    ProbApproxDP M Adj (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) δ := by
  obtain ⟨hprob, _, hzcdp⟩ := hM
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  let ε : ℝ := ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))
  have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
  refine ⟨hprob, hε_nn, hδ0.le, ?_⟩
  intro x y hxy E hE
  have : IsProbabilityMeasure (M x) := hprob x
  have : IsProbabilityMeasure (M y) := hprob y
  let s : ℝ := Real.sqrt (Real.log (1 / δ) / ρ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hlog_pos hρ)
  let r : ℝ := 1 + s
  have hr : 1 < r := by dsimp [r]; linarith
  have hr1 : r - 1 = s := by dsimp [r]; ring
  obtain ⟨hac, hI_le⟩ := renyiDiv_extract_moment hr (M x) (M y) (by positivity) (hzcdp x y hxy r hr)
  let f : β → ℝ≥0∞ := (M x).rnDeriv (M y)
  have hfm : Measurable f := (M x).measurable_rnDeriv (M y)
  let T : Set β := {z | ENNReal.ofReal (Real.exp ε) < f z}
  have hTm : MeasurableSet T := measurableSet_lt measurable_const hfm
  have hP_eq : M x E = ∫⁻ z in E, f z ∂(M y) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (M x) (M y) hac, withDensity_apply _ hE]
  have hsplit : ∫⁻ z in E, f z ∂(M y) =
      (∫⁻ z in E \ T, f z ∂(M y)) + ∫⁻ z in E ∩ T, f z ∂(M y) := by
    have hunion : E = (E \ T) ∪ (E ∩ T) := by
      ext z; by_cases hz : z ∈ T <;> simp
    have hdisj : Disjoint (E \ T) (E ∩ T) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
    conv_lhs => rw [hunion]
    exact lintegral_union (hE.inter hTm) hdisj
  have hpart1 : ∫⁻ z in E \ T, f z ∂(M y) ≤ ENNReal.ofReal (Real.exp ε) * M y E := by
    calc ∫⁻ z in E \ T, f z ∂(M y)
        ≤ ∫⁻ _z in E \ T, ENNReal.ofReal (Real.exp ε) ∂(M y) :=
          setLIntegral_mono' (hE.diff hTm) fun _ hz => not_lt.mp hz.2
      _ = ENNReal.ofReal (Real.exp ε) * M y (E \ T) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp ε) * M y E := by gcongr; exact Set.sdiff_subset
  have hpart2 : ∫⁻ z in E ∩ T, f z ∂(M y) ≤ ENNReal.ofReal δ := by
    have hpt : ∀ z ∈ E ∩ T, f z ≤ ENNReal.ofReal (Real.exp (-(s * ε))) * (f z) ^ r := by
      intro z hz
      have hpow : ENNReal.ofReal (Real.exp (s * ε)) ≤ (f z) ^ s := by
        have h1 := ENNReal.rpow_le_rpow hz.2.le hs_pos.le
        have h2 : (ENNReal.ofReal (Real.exp ε)) ^ s = ENNReal.ofReal (Real.exp (s * ε)) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε)]
          congr 1
          rw [← Real.exp_mul, mul_comm]
        rwa [h2] at h1
      have hmul : ENNReal.ofReal (Real.exp (-(s * ε))) *
          (ENNReal.ofReal (Real.exp (s * ε)) * f z) ≤
          ENNReal.ofReal (Real.exp (-(s * ε))) * ((f z) ^ s * f z) := by
        gcongr
      have hlhs : ENNReal.ofReal (Real.exp (-(s * ε))) *
          (ENNReal.ofReal (Real.exp (s * ε)) * f z) = f z := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      have hrhs : (f z) ^ s * f z = (f z) ^ r := by
        have := (ENNReal.rpow_add_of_nonneg (x := f z) s 1 hs_pos.le zero_le_one).symm
        simpa [r, add_comm] using this
      rwa [hlhs, hrhs] at hmul
    calc ∫⁻ z in E ∩ T, f z ∂(M y)
        ≤ ∫⁻ z in E ∩ T, ENNReal.ofReal (Real.exp (-(s * ε))) * (f z) ^ r ∂(M y) :=
          setLIntegral_mono' (hE.inter hTm) hpt
      _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-(s * ε))) * (f z) ^ r ∂(M y) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp (-(s * ε))) * ∫⁻ z, (f z) ^ r ∂(M y) :=
          lintegral_const_mul _ (hfm.pow_const r)
      _ ≤ ENNReal.ofReal (Real.exp (-(s * ε))) * ENNReal.ofReal (Real.exp ((r - 1) * (r * ρ))) := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (-(s * ε) + (r - 1) * (r * ρ))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      _ = ENNReal.ofReal δ := by
          congr 1
          have hexp_eq : -(s * ε) + (r - 1) * (r * ρ) = -Real.log (1 / δ) := by
            have hs2 : s ^ 2 * ρ = Real.log (1 / δ) := by
              dsimp [s]
              rw [Real.sq_sqrt (div_nonneg hlog_pos.le hρ.le)]
              field_simp [hρ.ne']
            have hprod : s * Real.sqrt (ρ * Real.log (1 / δ)) = Real.log (1 / δ) := by
              dsimp [s]
              rw [← Real.sqrt_mul (div_nonneg hlog_pos.le hρ.le)]
              have hdiv : Real.log (1 / δ) / ρ * (ρ * Real.log (1 / δ)) =
                  (Real.log (1 / δ)) ^ 2 := by field_simp [hρ.ne']
              rw [hdiv, Real.sqrt_sq hlog_pos.le]
            dsimp [ε]
            rw [hr1]
            have hr_eq : r = 1 + s := rfl
            rw [hr_eq]
            linear_combination hs2 - 2 * hprod
          rw [hexp_eq, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
  rw [hP_eq, hsplit]
  exact add_le_add hpart1 hpart2

/-- Calibrated zCDP budget from Eq. (1) of `prob06_book.tex`:
`ρ(ε, δ) := (√(ln(1/δ) + ε) - √(ln(1/δ)))²`. -/
noncomputable def rhoBudget (ε δ : ℝ) : ℝ :=
  (Real.sqrt (Real.log (1 / δ) + ε) - Real.sqrt (Real.log (1 / δ))) ^ 2

/-- Properties of `rhoBudget` (Eq. (1) of `prob06_book.tex`):
positivity, exact inversion `ρ + 2√(ρ ln(1/δ)) = ε`, and lower bounds
`ρ ≥ ε² / (4(ln(1/δ) + ε))` and `ρ ≥ ε² / (8 ln(1/δ))` for `ε ∈ (0, 1], δ ∈ (0, 1/2)`. -/
theorem rhoBudget_props {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < rhoBudget ε δ ∧
      rhoBudget ε δ + 2 * Real.sqrt (rhoBudget ε δ * Real.log (1 / δ)) = ε ∧
      ε ^ 2 / (4 * (Real.log (1 / δ) + ε)) ≤ rhoBudget ε δ := by
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  set L := Real.log (1 / δ)
  have hdiff_pos : 0 < Real.sqrt (L + ε) - Real.sqrt L := by
    have : Real.sqrt L < Real.sqrt (L + ε) := Real.sqrt_lt_sqrt hlog.le (by linarith)
    linarith
  have hρ_pos : 0 < rhoBudget ε δ := sq_pos_of_pos hdiff_pos
  have hinv : rhoBudget ε δ + 2 * Real.sqrt (rhoBudget ε δ * L) = ε := by
    unfold rhoBudget
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdiff_pos.le]
    have h1 : (Real.sqrt (L + ε) - Real.sqrt L) ^ 2 +
        2 * ((Real.sqrt (L + ε) - Real.sqrt L) * Real.sqrt L) =
        (Real.sqrt (L + ε)) ^ 2 - (Real.sqrt L) ^ 2 := by ring
    rw [h1, Real.sq_sqrt (by linarith), Real.sq_sqrt hlog.le]
    ring
  have hsum_pos : 0 < Real.sqrt (L + ε) + Real.sqrt L := by positivity
  have hrat : Real.sqrt (L + ε) - Real.sqrt L = ε / (Real.sqrt (L + ε) + Real.sqrt L) := by
    rw [eq_div_iff hsum_pos.ne']
    have : (Real.sqrt (L + ε) - Real.sqrt L) * (Real.sqrt (L + ε) + Real.sqrt L) =
        (Real.sqrt (L + ε)) ^ 2 - (Real.sqrt L) ^ 2 := by ring
    rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt hlog.le]
    ring
  have hlb : ε ^ 2 / (4 * (L + ε)) ≤ rhoBudget ε δ := by
    unfold rhoBudget
    rw [hrat, div_pow]
    have hden_le : (Real.sqrt (L + ε) + Real.sqrt L) ^ 2 ≤ 4 * (L + ε) := by
      have hle : Real.sqrt L ≤ Real.sqrt (L + ε) := Real.sqrt_le_sqrt (by linarith)
      have hsq : (Real.sqrt (L + ε) + Real.sqrt L) ^ 2 ≤ (2 * Real.sqrt (L + ε)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg L, Real.sqrt_nonneg (L + ε)]
      have h4 : (2 * Real.sqrt (L + ε)) ^ 2 = 4 * (L + ε) := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      linarith
    exact div_le_div_of_nonneg_left (sq_nonneg ε) (sq_pos_of_pos hsum_pos) hden_le
  exact ⟨hρ_pos, hinv, hlb⟩

/-- Standard regime lower bound of Eq. (1) of `prob06_book.tex`:
for the exact paper range `ε ∈ (0, 1]` and `δ ∈ (0, 1 / 2)`,
`ε² / (8 ln(1 / δ)) ≤ rhoBudget ε δ`.
Proof: from `(ε - ρ)² = 4 ρ L` (with `L = ln(1 / δ) ≥ 1 - δ > 1/2`),
`ε² = ρ (4 L + 2 ε - ρ) ≤ ρ (4 L + 4 L) = 8 ρ L`. -/
theorem rhoBudget_ge_standard {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ε ^ 2 / (8 * Real.log (1 / δ)) ≤ rhoBudget ε δ := by
  set L : ℝ := Real.log (1 / δ)
  have hL_ge : 1 / 2 ≤ L := by
    have hlog_le : Real.log δ ≤ δ - 1 := Real.log_le_sub_one_of_pos hδ0
    have hL_eq : L = -Real.log δ := by simp [L]
    linarith
  have hprops := rhoBudget_props hε hδ0 (by linarith)
  have hρ_pos : 0 < rhoBudget ε δ := hprops.1
  have hinv : rhoBudget ε δ + 2 * Real.sqrt (rhoBudget ε δ * L) = ε := hprops.2.1
  have hsq_sqrt : (Real.sqrt (rhoBudget ε δ * L)) ^ 2 = rhoBudget ε δ * L :=
    Real.sq_sqrt (mul_pos hρ_pos (by linarith)).le
  rw [div_le_iff₀ (by linarith : 0 < 8 * L)]
  have h2ε : 2 * ε ≤ 4 * L := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2ε hρ_pos.le, sq_nonneg (rhoBudget ε δ)]

/-- Calibrated conversion: `rhoBudget ε δ`-`ProbZCDP` implies `(ε, δ)`-`ProbApproxDP`. -/
theorem probZCDP_toProbApproxDP_calibrated {α β : Type*} [MeasurableSpace β]
    {M : α → Measure β} {Adj : α → α → Prop}
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM : ProbZCDP M Adj (rhoBudget ε δ)) :
    ProbApproxDP M Adj ε δ := by
  obtain ⟨hρ_pos, hinv, _⟩ := rhoBudget_props hε hδ0 hδ1
  have h := probZCDP_toProbApproxDP hρ_pos hδ0 hδ1 hM
  rwa [hinv] at h

/-- **Data-Processing Inequality for Rényi Divergence (`renyiDiv_map_le`)**:
for any `r > 1`, probability measures `P, Q`, and measurable function `f : β → γ`,
`D_r(P.map f ‖ Q.map f) ≤ D_r(P ‖ Q)`.
Proved from first principles via Young's inequality (`ENNReal.young_inequality`) and
monotone convergence on truncated Radon–Nikodym derivatives `min(h, M)`. -/
theorem renyiDiv_map_le {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {r : ℝ} (hr : 1 < r) (P Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : β → γ} (hf : Measurable f) :
    renyiDiv r (P.map f) (Q.map f) ≤ renyiDiv r P Q := by
  by_cases hac : P ≪ Q
  · by_cases hItop : ∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q = ⊤
    · simp [renyiDiv, hr, hac, hItop]
    · have hac' : P.map f ≪ Q.map f := hac.map hf
      have : IsProbabilityMeasure (P.map f) :=
        ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
      have : IsProbabilityMeasure (Q.map f) :=
        ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
      let g : β → ℝ≥0∞ := P.rnDeriv Q
      let h : γ → ℝ≥0∞ := (P.map f).rnDeriv (Q.map f)
      have hgm : Measurable g := P.measurable_rnDeriv Q
      have hhm : Measurable h := (P.map f).measurable_rnDeriv (Q.map f)
      have hq_conj : r.HolderConjugate (r / (r - 1)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨hr, ?_⟩
        have hr0 : r ≠ 0 := by linarith
        have hr1 : r - 1 ≠ 0 := by linarith
        field_simp [hr0, hr1]
        ring
      have hr0 : 0 < r := by linarith
      have hr1 : 0 < r - 1 := by linarith
      -- Truncated moment bound for every M : ℕ
      have htrunc : ∀ M : ℕ,
          ∫⁻ y, (min (h y) (M : ℝ≥0∞)) ^ r ∂(Q.map f) ≤ ∫⁻ x, (g x) ^ r ∂Q := by
        intro M
        let hM : γ → ℝ≥0∞ := fun y => min (h y) (M : ℝ≥0∞)
        have hhMm : Measurable hM := hhm.min measurable_const
        have hM_le_h : ∀ y, hM y ≤ h y := fun y => min_le_left _ _
        have hM_le_M : ∀ y, hM y ≤ (M : ℝ≥0∞) := fun y => min_le_right _ _
        have hI_M_ne_top : ∫⁻ y, (hM y) ^ r ∂(Q.map f) ≠ ⊤ := by
          have hle : ∫⁻ y, (hM y) ^ r ∂(Q.map f) ≤ ∫⁻ _y, ((M : ℝ≥0∞) ^ r) ∂(Q.map f) :=
            lintegral_mono fun y => ENNReal.rpow_le_rpow (hM_le_M y) hr0.le
          have hconst : ∫⁻ _y, ((M : ℝ≥0∞) ^ r) ∂(Q.map f) = (M : ℝ≥0∞) ^ r := by simp
          rw [hconst] at hle
          exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le (ENNReal.natCast_ne_top M)) hle
        -- Pointwise Young inequality: r * g(x) * hM(f x)^(r-1) ≤ g(x)^r + (r - 1) * hM(f x)^r
        have hpt : ∀ x : β,
            ENNReal.ofReal r * (g x * (hM (f x)) ^ (r - 1)) ≤
              (g x) ^ r + ENNReal.ofReal (r - 1) * (hM (f x)) ^ r := by
          intro x
          have hy := ENNReal.young_inequality (g x) ((hM (f x)) ^ (r - 1)) hq_conj
          have hpow_q : ((hM (f x)) ^ (r - 1)) ^ (r / (r - 1)) = (hM (f x)) ^ r := by
            rw [← ENNReal.rpow_mul]
            congr 1
            field_simp [hr1.ne']
          rw [hpow_q] at hy
          have hmul := mul_le_mul_of_nonneg_left hy (zero_le (a := ENNReal.ofReal r))
          rw [mul_add] at hmul
          have hterm1 : ENNReal.ofReal r * ((g x) ^ r / ENNReal.ofReal r) = (g x) ^ r := by
            rw [ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top]
          have hterm2 : ENNReal.ofReal r * ((hM (f x)) ^ r / ENNReal.ofReal (r / (r - 1))) =
              ENNReal.ofReal (r - 1) * (hM (f x)) ^ r := by
            rw [div_eq_mul_inv, mul_left_comm, ← ENNReal.ofReal_inv_of_pos (div_pos hr0 hr1),
                ← ENNReal.ofReal_mul hr0.le, mul_comm]
            congr 1
            congr 1
            field_simp [hr0.ne', hr1.ne']
          rwa [hterm1, hterm2] at hmul
        -- Integrate both sides wrt Q
        have hint := lintegral_mono (μ := Q) hpt
        have hmf1 : Measurable (fun a => g a * (hM (f a)) ^ (r - 1)) :=
          hgm.mul ((hhMm.comp hf).pow_const (r - 1))
        have hmf2 : Measurable (fun a => (hM (f a)) ^ r) := (hhMm.comp hf).pow_const r
        rw [lintegral_const_mul _ hmf1, lintegral_add_left (hgm.pow_const r),
            lintegral_const_mul _ hmf2, ← lintegral_map (hhMm.pow_const r) hf] at hint
        -- Identify LHS: ∫ g(x) * hM(f x)^(r-1) dQ = ∫ hM(y)^(r-1) d(P.map f) ≥ ∫ hM(y)^r d(Q.map f)
        have hlhs_ge : ∫⁻ y, (hM y) ^ r ∂(Q.map f) ≤
            ∫⁻ x, g x * (hM (f x)) ^ (r - 1) ∂Q := by
          have hP_eq : ∫⁻ x, g x * (hM (f x)) ^ (r - 1) ∂Q = ∫⁻ y, (hM y) ^ (r - 1) ∂(P.map f) := by
            rw [lintegral_map (hhMm.pow_const (r - 1)) hf, ← Measure.withDensity_rnDeriv_eq P Q hac]
            change ∫⁻ x, g x * (hM (f x)) ^ (r - 1) ∂Q =
              ∫⁻ a, (hM (f a)) ^ (r - 1) ∂(Q.withDensity g)
            rw [lintegral_withDensity_eq_lintegral_mul₀ hgm.aemeasurable
                  (show AEMeasurable (fun a => (hM (f a)) ^ (r - 1)) Q from
                    ((hhMm.comp hf).pow_const (r - 1)).aemeasurable)]
            rfl
          have hPf_eq : ∫⁻ y, (hM y) ^ (r - 1) ∂(P.map f) =
              ∫⁻ y, h y * (hM y) ^ (r - 1) ∂(Q.map f) := by
            conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (P.map f) (Q.map f) hac']
            change ∫⁻ y, (hM y) ^ (r - 1) ∂((Q.map f).withDensity h) = _
            rw [lintegral_withDensity_eq_lintegral_mul₀ hhm.aemeasurable
                  ((hhMm.pow_const (r - 1)).aemeasurable)]
            rfl
          rw [hP_eq, hPf_eq]
          refine lintegral_mono fun y => ?_
          calc (hM y) ^ r
              = (hM y) ^ (1 + (r - 1)) := by congr 1; ring
            _ = hM y * (hM y) ^ (r - 1) := by
                rw [ENNReal.rpow_add_of_nonneg (x := hM y) 1 (r - 1) zero_le_one hr1.le,
                    ENNReal.rpow_one]
            _ ≤ h y * (hM y) ^ (r - 1) := by gcongr; exact hM_le_h y
        have hstep1 : ENNReal.ofReal r * ∫⁻ y, (hM y) ^ r ∂(Q.map f) ≤
            (∫⁻ x, (g x) ^ r ∂Q) + ENNReal.ofReal (r - 1) * ∫⁻ y, (hM y) ^ r ∂(Q.map f) :=
          (mul_le_mul_of_nonneg_left hlhs_ge bot_le).trans hint
        have hr_split : ENNReal.ofReal r = 1 + ENNReal.ofReal (r - 1) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hr1.le]
          congr 1; ring
        rw [hr_split, add_mul, one_mul] at hstep1
        have hfin : ENNReal.ofReal (r - 1) * ∫⁻ y, (hM y) ^ r ∂(Q.map f) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_M_ne_top
        exact (ENNReal.add_le_add_iff_right hfin).mp hstep1
      -- Pass M → ∞ via Monotone Convergence Theorem
      have hI_le : ∫⁻ y, (h y) ^ r ∂(Q.map f) ≤ ∫⁻ x, (g x) ^ r ∂Q := by
        have hmon : Monotone (fun (M : ℕ) (y : γ) => (min (h y) (M : ℝ≥0∞)) ^ r) := by
          intro M₁ M₂ hM y
          exact ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.mpr hM)) hr0.le
        have hsup : (fun y : γ => (h y) ^ r) = fun y => ⨆ M : ℕ, (min (h y) (M : ℝ≥0∞)) ^ r := by
          funext y
          apply le_antisymm
          · by_cases htop : h y = ⊤
            · rw [htop, ENNReal.top_rpow_of_pos hr0, top_le_iff, eq_top_iff]
              refine le_of_forall_lt fun b hb => ?_
              have hb_r_ne : b ^ (1 / r) ≠ ⊤ :=
                ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hr0).le hb.ne
              obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hb_r_ne
              have hb_lt : b < (min (⊤ : ℝ≥0∞) (M : ℝ≥0∞)) ^ r := by
                rw [min_eq_right le_top]
                have h1 := ENNReal.rpow_lt_rpow hM hr0
                rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at h1
              exact lt_of_lt_of_le hb_lt
                (le_iSup (fun k : ℕ => (min (⊤ : ℝ≥0∞) (k : ℝ≥0∞)) ^ r) M)
            · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt htop
              have hmin : min (h y) (M : ℝ≥0∞) = h y := min_eq_left hM.le
              calc (h y) ^ r = (min (h y) (M : ℝ≥0∞)) ^ r := by rw [hmin]
                _ ≤ ⨆ k : ℕ, (min (h y) (k : ℝ≥0∞)) ^ r :=
                  le_iSup (fun k : ℕ => (min (h y) (k : ℝ≥0∞)) ^ r) M
          · exact iSup_le fun M => ENNReal.rpow_le_rpow (min_le_left _ _) hr0.le
        rw [hsup, lintegral_iSup (fun M => (hhm.min measurable_const).pow_const r) hmon]
        exact iSup_le htrunc
      have hI'_ne_top : ∫⁻ y, (h y) ^ r ∂(Q.map f) ≠ ⊤ := ne_top_of_le_ne_top hItop hI_le
      rw [renyiDiv_of_ac hr hac' hI'_ne_top, renyiDiv_of_ac hr hac hItop]
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr1.le)
      have hI'_ge1 : 1 ≤ ∫⁻ y, (h y) ^ r ∂(Q.map f) := by
        -- By Jensen (or Young at b = 1): 1 = ∫ h d(Q.map f) ≤ (∫ h^r)^{1/r} ⇒ 1 ≤ ∫ h^r
        have h1 : ∀ y : γ, ENNReal.ofReal r * h y ≤ (h y) ^ r + ENNReal.ofReal (r - 1) := by
          intro y
          have hy := ENNReal.young_inequality (h y) 1 hq_conj
          rw [ENNReal.one_rpow] at hy
          have hmul := mul_le_mul_of_nonneg_left hy (zero_le (a := ENNReal.ofReal r))
          rw [mul_one, mul_add] at hmul
          have ht1 : ENNReal.ofReal r * ((h y) ^ r / ENNReal.ofReal r) = (h y) ^ r :=
            ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
          have ht2 : ENNReal.ofReal r * (1 / ENNReal.ofReal (r / (r - 1))) = ENNReal.ofReal (r - 1) := by
            rw [one_div, ← ENNReal.ofReal_inv_of_pos (div_pos hr0 hr1),
                ← ENNReal.ofReal_mul hr0.le]
            congr 1
            field_simp [hr0.ne', hr1.ne']
          rwa [ht1, ht2] at hmul
        have hint := lintegral_mono (μ := Q.map f) h1
        rw [lintegral_const_mul _ hhm, lintegral_add_right _ measurable_const,
            lintegral_const, measure_univ, mul_one] at hint
        have hmean1 : ∫⁻ y, h y ∂(Q.map f) = 1 := by
          have := Measure.withDensity_rnDeriv_eq (P.map f) (Q.map f) hac'
          have hset := congrArg (fun m : Measure γ => m Set.univ) this
          simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
              measure_univ] at hset
          exact hset
        rw [hmean1, mul_one] at hint
        have hr_split : ENNReal.ofReal r = 1 + ENNReal.ofReal (r - 1) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hr1.le]; congr 1; ring
        rw [hr_split] at hint
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hint
      have hI'_pos : 0 < (∫⁻ y, (h y) ^ r ∂(Q.map f)).toReal :=
        ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hI'_ge1).ne' hI'_ne_top
      exact Real.log_le_log hI'_pos (ENNReal.toReal_mono hItop hI_le)
  · rw [renyiDiv_of_not_ac hr hac]
    exact le_top

/-- Deterministic measurable post-processing for `ProbZCDP`:
if `M` satisfies `ρ`-`ProbZCDP` and `f : β → γ` is measurable, then `x ↦ (M x).map f`
also satisfies `ρ`-`ProbZCDP`! -/
theorem probZCDP_postprocess_map {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {M : α → Measure β} {Adj : α → α → Prop} {ρ : ℝ}
    (hM : ProbZCDP M Adj ρ) {f : β → γ} (hf : Measurable f) :
    ProbZCDP (fun x => (M x).map f) Adj ρ := by
  obtain ⟨hprob, hρ, hz⟩ := hM
  refine ⟨fun x => by
    have := hprob x
    exact ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩, hρ, ?_⟩
  intro x y hxy r hr
  have := hprob x; have := hprob y
  exact (renyiDiv_map_le hr (M x) (M y) hf).trans (hz x y hxy r hr)

/-- Deterministic post-processing for `ProbApproxDP`. -/
theorem probApproxDP_postprocess_map {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {M : α → Measure β} {Adj : α → α → Prop} {ε δ : ℝ}
    (hM : ProbApproxDP M Adj ε δ) {f : β → γ} (hf : Measurable f) :
    ProbApproxDP (fun x => (M x).map f) Adj ε δ := by
  obtain ⟨hprob, hε, hδ, hadp⟩ := hM
  refine ⟨fun x => ?_, hε, hδ, hadp.postprocess_map hf⟩
  have := hprob x
  exact ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩

/-! ### Adaptive Continuous Gaussian Kernels (Scalar, Vector, Matrix) and `ProbZCDP` -/

/-- Exact product Gaussian density on `Fin m → ℝ`: `∏ j, gaussianPDF (μ j) v (x j)`. -/
noncomputable def gaussianVecPDF {m : ℕ} (μ : Fin m → ℝ) (v : ℝ≥0) (x : Fin m → ℝ) : ℝ≥0∞ :=
  ∏ j : Fin m, gaussianPDF (μ j) v (x j)

/-- Exact product Gaussian density ratio on `Fin m → ℝ`. -/
noncomputable def gaussianVecRatio {m : ℕ} (μ₁ μ₂ : Fin m → ℝ) (v : ℝ≥0) (x : Fin m → ℝ) : ℝ≥0∞ :=
  ∏ j : Fin m, (gaussianPDF (μ₁ j) v (x j) / gaussianPDF (μ₂ j) v (x j))

/-- Joint measurability of `gaussianPDF (q ω) v (x ω)` in `ω` for measurable `q, x : Ω → ℝ`. -/
lemma measurable_gaussianPDF_comp {Ω : Type*} [MeasurableSpace Ω]
    {q x : Ω → ℝ} (hq : Measurable q) (hx : Measurable x) (v : ℝ≥0) :
    Measurable (fun ω => gaussianPDF (q ω) v (x ω)) := by
  unfold gaussianPDF gaussianPDFReal
  refine Measurable.ennreal_ofReal ?_
  refine measurable_const.mul (Real.measurable_exp.comp ?_)
  exact (((hx.sub hq).pow_const 2).neg).div measurable_const

/-- Joint measurability of `gaussianPDF (q b) v x` in `(b, x)` whenever `q : β → ℝ` is measurable. -/
lemma measurable_gaussianPDF_uncurry {β : Type*} [MeasurableSpace β]
    {q : β → ℝ} (hq : Measurable q) (v : ℝ≥0) :
    Measurable (fun p : β × ℝ => gaussianPDF (q p.1) v p.2) :=
  measurable_gaussianPDF_comp (hq.comp measurable_fst) measurable_snd v

/-- Measurability of the adaptive Gaussian kernel `b ↦ gaussianReal (q b) v`. -/
lemma measurable_gaussianReal_comp {β : Type*} [MeasurableSpace β]
    {q : β → ℝ} (hq : Measurable q) {v : ℝ≥0} (hv : v ≠ 0) :
    Measurable (fun b => gaussianReal (q b) v) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have heq : (fun b => gaussianReal (q b) v s) =
      fun b => ∫⁻ x, s.indicator (fun x => gaussianPDF (q b) v x) x ∂volume := by
    funext b
    rw [gaussianReal_of_var_ne_zero (q b) hv, withDensity_apply _ hs, ← lintegral_indicator hs]
  rw [heq]
  have hind : Measurable (fun p : β × ℝ => s.indicator (fun x => gaussianPDF (q p.1) v x) p.2) := by
    have hset : MeasurableSet (Set.univ ×ˢ s : Set (β × ℝ)) := MeasurableSet.univ.prod hs
    have heq' : (fun p : β × ℝ => s.indicator (fun x => gaussianPDF (q p.1) v x) p.2) =
        (Set.univ ×ˢ s).indicator (fun p : β × ℝ => gaussianPDF (q p.1) v p.2) := by
      funext ⟨b, x⟩
      by_cases hx : x ∈ s <;> simp [hx]
    rw [heq']
    exact (measurable_gaussianPDF_uncurry hq v).indicator hset
  exact hind.lintegral_prod_right'

/-- Adaptive scalar Gaussian Markov kernel `b ↦ N(q b, v)`. -/
noncomputable def gaussianRealKernel {β : Type*} [MeasurableSpace β]
    (q : β → ℝ) (hq : Measurable q) (v : ℝ≥0) (hv : v ≠ 0) : Kernel β ℝ where
  toFun b := gaussianReal (q b) v
  measurable' := measurable_gaussianReal_comp hq hv

instance instIsMarkovKernelGaussianReal {β : Type*} [MeasurableSpace β]
    (q : β → ℝ) (hq : Measurable q) (v : ℝ≥0) (hv : v ≠ 0) :
    IsMarkovKernel (gaussianRealKernel q hq v hv) :=
  ⟨fun b => inferInstanceAs (IsProbabilityMeasure (gaussianReal (q b) v))⟩

/-- Exact `r`-th moment of the Gaussian PDF ratio under `N(μ₂, v)`. -/
lemma lintegral_gaussianPDF_ratio_rpow {r : ℝ} (_hr : 1 < r) (μ₁ μ₂ : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x, (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r ∂(gaussianReal μ₂ v) =
      ENNReal.ofReal (Real.exp (r * (r - 1) * (μ₁ - μ₂) ^ 2 / (2 * (v : ℝ)))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2v_ne : (2 : ℝ) * (v : ℝ) ≠ 0 := by positivity
  let μr : ℝ := r * μ₁ + (1 - r) * μ₂
  let C : ℝ := Real.exp (r * (r - 1) * (μ₁ - μ₂) ^ 2 / (2 * (v : ℝ)))
  have hpoint : ∀ x : ℝ,
      (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r * gaussianPDF μ₂ v x =
        ENNReal.ofReal C * gaussianPDF μr v x := by
    intro x
    have hp1 : 0 < gaussianPDFReal μ₁ v x := gaussianPDFReal_pos μ₁ v x hv
    have hp2 : 0 < gaussianPDFReal μ₂ v x := gaussianPDFReal_pos μ₂ v x hv
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_div_of_pos hp2,
        ENNReal.ofReal_rpow_of_pos (div_pos hp1 hp2),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hp1 hp2).le r),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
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
  calc ∫⁻ x, (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r ∂(gaussianReal μ₂ v)
      = ∫⁻ x, (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r * gaussianPDF μ₂ v x := by
          rw [gaussianReal_of_var_ne_zero μ₂ hv]
          have hm : AEMeasurable (fun x => (gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) ^ r) volume :=
            (((measurable_gaussianPDF μ₁ v).div (measurable_gaussianPDF μ₂ v)).pow_const r).aemeasurable
          rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF μ₂ v).aemeasurable hm]
          exact lintegral_congr fun x => mul_comm _ _
    _ = ∫⁻ x, ENNReal.ofReal C * gaussianPDF μr v x := lintegral_congr hpoint
    _ = ENNReal.ofReal C * ∫⁻ x, gaussianPDF μr v x :=
          lintegral_const_mul _ (measurable_gaussianPDF μr v)
    _ = ENNReal.ofReal C := by rw [lintegral_gaussianPDF_eq_one μr hv, mul_one]

/-- Exact density relation between two Gaussians with the same variance `v ≠ 0`. -/
lemma gaussianReal_eq_withDensity_ratio (μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal μ₁ v =
      (gaussianReal μ₂ v).withDensity (fun x => gaussianPDF μ₁ v x / gaussianPDF μ₂ v x) := by
  rw [gaussianReal_of_var_ne_zero μ₁ hv, gaussianReal_of_var_ne_zero μ₂ hv]
  change volume.withDensity (gaussianPDF μ₁ v) =
    (volume.withDensity (gaussianPDF μ₂ v)).withDensity (gaussianPDF μ₁ v / gaussianPDF μ₂ v)
  rw [← withDensity_mul volume (measurable_gaussianPDF μ₂ v)
        ((measurable_gaussianPDF μ₁ v).div (measurable_gaussianPDF μ₂ v))]
  congr 1
  funext x
  have hpos : gaussianPDF μ₂ v x ≠ 0 := (gaussianPDF_pos μ₂ hv x).ne'
  exact (ENNReal.mul_div_cancel hpos gaussianPDF_ne_top).symm

/-- Multivariate isotropic Gaussian mechanism on `Fin m → ℝ` with per-coordinate variance `v`. -/
noncomputable def gaussianVecMeasure {m : ℕ} (μ : Fin m → ℝ) (v : ℝ≥0) : Measure (Fin m → ℝ) :=
  Measure.pi (fun j : Fin m => gaussianReal (μ j) v)

instance instIsProbabilityMeasureGaussianVecMeasure {m : ℕ} (μ : Fin m → ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianVecMeasure μ v) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun j : Fin m => gaussianReal (μ j) v)))

/-- Exact Lebesgue density representation of `gaussianVecMeasure μ v`:
`N(μ, v I_m) = (Measure.pi (fun _ => volume)).withDensity (gaussianVecPDF μ v)`. -/
lemma gaussianVecMeasure_eq_withDensity_volume {m : ℕ} (μ : Fin m → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianVecMeasure μ v =
      (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))).withDensity (gaussianVecPDF μ v) := by
  induction m with
  | zero =>
    have heq : (fun j : Fin 0 => gaussianReal (μ j) v) = fun _ => (volume : Measure ℝ) :=
      funext fun j => j.elim0
    have hpdf1 : gaussianVecPDF μ v = fun _ => 1 := funext fun _ => by simp [gaussianVecPDF]
    simp [gaussianVecMeasure, heq, hpdf1]
  | succ m ih =>
    let μ' : Fin m → ℝ := fun j => μ (Fin.succAbove 0 j)
    have hrest := ih μ'
    have h0 := gaussianReal_of_var_ne_zero (μ 0) hv
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have hf0m : Measurable (gaussianPDF (μ 0) v) := measurable_gaussianPDF (μ 0) v
    have hfrm : Measurable (gaussianVecPDF μ' v) :=
      Finset.measurable_prod Finset.univ fun j _ =>
        (measurable_gaussianPDF (μ' j) v).comp (measurable_pi_apply j)
    have hprod_wd :
        (gaussianReal (μ 0) v).prod (gaussianVecMeasure μ' v) =
          ((volume : Measure ℝ).prod (Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))).withDensity
            (fun p : ℝ × (Fin m → ℝ) => gaussianPDF (μ 0) v p.1 * gaussianVecPDF μ' v p.2) := by
      ext S hS
      have hfm : Measurable (S.indicator (fun p : ℝ × (Fin m → ℝ) =>
          gaussianPDF (μ 0) v p.1 * gaussianVecPDF μ' v p.2)) :=
        ((hf0m.comp measurable_fst).mul (hfrm.comp measurable_snd)).indicator hS
      rw [withDensity_apply _ hS, Measure.prod_apply hS, ← lintegral_indicator hS,
          lintegral_prod _ hfm.aemeasurable]
      conv_lhs => rw [h0]
      rw [lintegral_withDensity_eq_lintegral_mul₀ hf0m.aemeasurable
            (measurable_measure_prodMk_left hS).aemeasurable]
      refine lintegral_congr fun x => ?_
      change gaussianPDF (μ 0) v x * gaussianVecMeasure μ' v (Prod.mk x ⁻¹' S) = _
      rw [hrest, withDensity_apply _ (measurable_prodMk_left hS),
          ← lintegral_indicator (measurable_prodMk_left hS),
          ← lintegral_const_mul _ (hfrm.indicator (measurable_prodMk_left hS))]
      refine lintegral_congr fun y => ?_
      by_cases hxy : (x, y) ∈ S
      · simp [Set.indicator_of_mem hxy, Set.indicator_of_mem (show y ∈ Prod.mk x ⁻¹' S from hxy)]
      · simp [Set.indicator_of_notMem hxy, Set.indicator_of_notMem (show y ∉ Prod.mk x ⁻¹' S from hxy)]
    have hmap_eq : ∀ (ν : Fin (m + 1) → Measure ℝ) [∀ j, SigmaFinite (ν j)],
        ((ν 0).prod (Measure.pi fun j : Fin m => ν (Fin.succAbove 0 j))).map e = Measure.pi ν := by
      intro ν _
      have hmp := measurePreserving_piFinSuccAbove ν 0
      rw [← hmp.map_eq, Measure.map_map e.measurable
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).measurable,
          MeasurableEquiv.symm_comp_self, Measure.map_id]
    have hpdf_e : ∀ p : ℝ × (Fin m → ℝ),
        gaussianVecPDF μ v (e p) = gaussianPDF (μ 0) v p.1 * gaussianVecPDF μ' v p.2 := by
      intro p
      unfold gaussianVecPDF
      rw [Fin.prod_univ_succ]
      simp [e, μ', MeasurableEquiv.piFinSuccAbove]
    have hgm : Measurable (gaussianVecPDF μ v) :=
      Finset.measurable_prod Finset.univ fun j _ =>
        (measurable_gaussianPDF (μ j) v).comp (measurable_pi_apply j)
    ext S hS
    have h1 := hmap_eq (fun j => gaussianReal (μ j) v)
    have h2 := hmap_eq (fun _ => (volume : Measure ℝ))
    change gaussianVecMeasure μ v S = _
    unfold gaussianVecMeasure at h1 ⊢
    rw [← h1, ← h2, withDensity_apply _ hS, Measure.map_apply e.measurable hS,
        ← lintegral_indicator hS, lintegral_map (hgm.indicator hS) e.measurable]
    change ((gaussianReal (μ 0) v).prod (gaussianVecMeasure μ' v)) (e ⁻¹' S) = _
    rw [hprod_wd, withDensity_apply _ (e.measurable hS), ← lintegral_indicator (e.measurable hS)]
    refine lintegral_congr fun p => ?_
    by_cases hp : e p ∈ S
    · simp [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ e ⁻¹' S from hp), hpdf_e p]
    · simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ e ⁻¹' S from hp)]

/-- Measurability of `b ↦ gaussianVecMeasure (q b) v` for any measurable `q : β → Fin m → ℝ`. -/
lemma measurable_gaussianVecMeasure_comp {β : Type*} [MeasurableSpace β] {m : ℕ}
    {q : β → Fin m → ℝ} (hq : Measurable q) {v : ℝ≥0} (hv : v ≠ 0) :
    Measurable (fun b => gaussianVecMeasure (q b) v) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have heq : (fun b => gaussianVecMeasure (q b) v s) =
      fun b => ∫⁻ x, s.indicator (fun x => gaussianVecPDF (q b) v x) x ∂
        (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))) := by
    funext b
    rw [gaussianVecMeasure_eq_withDensity_volume (q b) hv, withDensity_apply _ hs,
        ← lintegral_indicator hs]
  rw [heq]
  have hpdf_m : Measurable (fun p : β × (Fin m → ℝ) => gaussianVecPDF (q p.1) v p.2) := by
    unfold gaussianVecPDF
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    exact measurable_gaussianPDF_comp
      (((measurable_pi_apply j).comp hq).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd) v
  have hind : Measurable (fun p : β × (Fin m → ℝ) =>
      s.indicator (fun x => gaussianVecPDF (q p.1) v x) p.2) := by
    have hset : MeasurableSet (Set.univ ×ˢ s : Set (β × (Fin m → ℝ))) := MeasurableSet.univ.prod hs
    have heq' : (fun p : β × (Fin m → ℝ) =>
        s.indicator (fun x => gaussianVecPDF (q p.1) v x) p.2) =
        (Set.univ ×ˢ s).indicator (fun p : β × (Fin m → ℝ) => gaussianVecPDF (q p.1) v p.2) := by
      funext ⟨b, x⟩
      by_cases hx : x ∈ s <;> simp [hx]
    rw [heq']
    exact hpdf_m.indicator hset
  exact hind.lintegral_prod_right'

/-- Adaptive multivariate Gaussian Markov kernel `b ↦ N(q b, v I_m)`. -/
noncomputable def gaussianVecKernel {β : Type*} [MeasurableSpace β] {m : ℕ}
    (q : β → Fin m → ℝ) (hq : Measurable q) (v : ℝ≥0) (hv : v ≠ 0) : Kernel β (Fin m → ℝ) where
  toFun b := gaussianVecMeasure (q b) v
  measurable' := measurable_gaussianVecMeasure_comp hq hv

instance instIsMarkovKernelGaussianVec {β : Type*} [MeasurableSpace β] {m : ℕ}
    (q : β → Fin m → ℝ) (hq : Measurable q) (v : ℝ≥0) (hv : v ≠ 0) :
    IsMarkovKernel (gaussianVecKernel q hq v hv) :=
  ⟨fun b => instIsProbabilityMeasureGaussianVecMeasure (q b) v⟩

/-- Exact product-density relation for `gaussianVecMeasure`:
`N(μ₁, v I_m) = N(μ₂, v I_m).withDensity (gaussianVecRatio μ₁ μ₂ v)`. -/
lemma gaussianVecMeasure_eq_withDensity_ratio {m : ℕ} (μ₁ μ₂ : Fin m → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianVecMeasure μ₁ v =
      (gaussianVecMeasure μ₂ v).withDensity (gaussianVecRatio μ₁ μ₂ v) := by
  rw [gaussianVecMeasure_eq_withDensity_volume μ₁ hv,
      gaussianVecMeasure_eq_withDensity_volume μ₂ hv]
  have hm2 : Measurable (gaussianVecPDF μ₂ v) :=
    Finset.measurable_prod Finset.univ fun j _ =>
      (measurable_gaussianPDF (μ₂ j) v).comp (measurable_pi_apply j)
  have hmr : Measurable (gaussianVecRatio μ₁ μ₂ v) :=
    Finset.measurable_prod Finset.univ fun j _ =>
      ((measurable_gaussianPDF (μ₁ j) v).comp (measurable_pi_apply j)).div
        ((measurable_gaussianPDF (μ₂ j) v).comp (measurable_pi_apply j))
  rw [← withDensity_mul _ hm2 hmr]
  congr 1
  funext x
  change gaussianVecPDF μ₁ v x = gaussianVecPDF μ₂ v x * gaussianVecRatio μ₁ μ₂ v x
  unfold gaussianVecPDF gaussianVecRatio
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hpos : gaussianPDF (μ₂ j) v (x j) ≠ 0 := (gaussianPDF_pos (μ₂ j) hv (x j)).ne'
  exact (ENNReal.mul_div_cancel hpos gaussianPDF_ne_top).symm

/-- Exact `r`-th moment of `gaussianVecRatio μ₁ μ₂ v` under `N(μ₂, v I_m)`. -/
lemma lintegral_gaussianVecRatio_rpow {m : ℕ} {r : ℝ} (hr : 1 < r)
    (μ₁ μ₂ : Fin m → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x, (gaussianVecRatio μ₁ μ₂ v x) ^ r ∂(gaussianVecMeasure μ₂ v) =
      ENNReal.ofReal (Real.exp (r * (r - 1) * normSq (μ₁ - μ₂) / (2 * (v : ℝ)))) := by
  induction m with
  | zero =>
    simp [gaussianVecRatio, gaussianVecMeasure, normSq]
  | succ m ih =>
    let μ₁' : Fin m → ℝ := fun j => μ₁ (Fin.succAbove 0 j)
    let μ₂' : Fin m → ℝ := fun j => μ₂ (Fin.succAbove 0 j)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have hmap : ((gaussianReal (μ₂ 0) v).prod (gaussianVecMeasure μ₂' v)).map e =
        gaussianVecMeasure μ₂ v := by
      have hmp := measurePreserving_piFinSuccAbove (fun j : Fin (m + 1) => gaussianReal (μ₂ j) v) 0
      change ((gaussianReal (μ₂ 0) v).prod
        (Measure.pi fun j : Fin m => gaussianReal (μ₂ (Fin.succAbove 0 j)) v)).map e =
        Measure.pi (fun j : Fin (m + 1) => gaussianReal (μ₂ j) v)
      rw [← hmp.map_eq, Measure.map_map e.measurable
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).measurable,
          MeasurableEquiv.symm_comp_self, Measure.map_id]
    have hgrm : Measurable (gaussianVecRatio μ₁ μ₂ v) :=
      Finset.measurable_prod Finset.univ fun j _ =>
        ((measurable_gaussianPDF (μ₁ j) v).comp (measurable_pi_apply j)).div
          ((measurable_gaussianPDF (μ₂ j) v).comp (measurable_pi_apply j))
    have hratio_e : ∀ p : ℝ × (Fin m → ℝ),
        (gaussianVecRatio μ₁ μ₂ v (e p)) ^ r =
          (gaussianPDF (μ₁ 0) v p.1 / gaussianPDF (μ₂ 0) v p.1) ^ r *
            (gaussianVecRatio μ₁' μ₂' v p.2) ^ r := by
      intro p
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
      congr 1
      unfold gaussianVecRatio
      rw [Fin.prod_univ_succ]
      simp [e, μ₁', μ₂', MeasurableEquiv.piFinSuccAbove]
    have hf0m : Measurable (fun x => (gaussianPDF (μ₁ 0) v x / gaussianPDF (μ₂ 0) v x) ^ r) :=
      ((measurable_gaussianPDF (μ₁ 0) v).div (measurable_gaussianPDF (μ₂ 0) v)).pow_const r
    have hfrm : Measurable (fun y => (gaussianVecRatio μ₁' μ₂' v y) ^ r) :=
      (Finset.measurable_prod Finset.univ fun j _ =>
        ((measurable_gaussianPDF (μ₁' j) v).comp (measurable_pi_apply j)).div
          ((measurable_gaussianPDF (μ₂' j) v).comp (measurable_pi_apply j))).pow_const r
    rw [← hmap, lintegral_map (hgrm.pow_const r) e.measurable]
    simp_rw [hratio_e]
    have hprod_m : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        (gaussianPDF (μ₁ 0) v p.1 / gaussianPDF (μ₂ 0) v p.1) ^ r *
          (gaussianVecRatio μ₁' μ₂' v p.2) ^ r) :=
      (hf0m.comp measurable_fst).mul (hfrm.comp measurable_snd)
    rw [lintegral_prod _ hprod_m.aemeasurable]
    simp_rw [lintegral_const_mul _ hfrm]
    rw [lintegral_mul_const _ hf0m, lintegral_gaussianPDF_ratio_rpow hr (μ₁ 0) (μ₂ 0) hv,
        ih μ₁' μ₂', ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    have hnorm : normSq (μ₁ - μ₂) = (μ₁ 0 - μ₂ 0) ^ 2 + normSq (μ₁' - μ₂') := by
      unfold normSq
      rw [Fin.sum_univ_succ]
      rfl
    rw [hnorm]
    ring

/-- **Adaptive Continuous Gaussian Vector Composition (`ProbZCDP`)**:
if `M₁` is `ρ₁`-`ProbZCDP`, and the adaptive vector query `q : α → β → Fin m → ℝ` is measurable in
`b` with `ℓ₂`-sensitivity `≤ Δ₂`, then adding `N(0, v I_m)` with `v ≥ Δ₂² / (2 ρ₂)` yields
exact `(ρ₁ + ρ₂)`-`ProbZCDP` on the joint pair `(b, z)`! -/
theorem probZCDP_adaptive_compProd_gaussianVec {α β : Type*} [MeasurableSpace β] {m : ℕ}
    {Adj : α → α → Prop} {M₁ : α → Measure β}
    {q : α → β → Fin m → ℝ} (hq : ∀ x, Measurable (q x))
    {v : ℝ≥0} (hv : v ≠ 0) {ρ₁ ρ₂ Δ₂ : ℝ} (hρ₂ : 0 < ρ₂) (_hΔ : 0 ≤ Δ₂)
    (h₁ : ProbZCDP M₁ Adj ρ₁)
    (hsens : ∀ x y, Adj x y → ∀ b, normSq (q x b - q y b) ≤ Δ₂ ^ 2)
    (hvar : Δ₂ ^ 2 / (2 * ρ₂) ≤ (v : ℝ)) :
    ProbZCDP (fun x => (M₁ x).compProd (gaussianVecKernel (q x) (hq x) v hv)) Adj (ρ₁ + ρ₂) := by
  obtain ⟨hprob₁, hρ₁_nn, hz₁⟩ := h₁
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine ⟨fun x => by have := hprob₁ x; infer_instance, add_nonneg hρ₁_nn hρ₂.le, ?_⟩
  intro x y hxy r hr
  have := hprob₁ x; have := hprob₁ y
  let g : β × (Fin m → ℝ) → ℝ≥0∞ := fun p => gaussianVecRatio (q x p.1) (q y p.1) v p.2
  have hg : Measurable g := by
    unfold g gaussianVecRatio
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    exact (measurable_gaussianPDF_comp
        (((measurable_pi_apply j).comp (hq x)).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd) v).div
      (measurable_gaussianPDF_comp
        (((measurable_pi_apply j).comp (hq y)).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd) v)
  have hle := renyiDiv_compProd_of_density hr (M₁ x) (M₁ y)
    (gaussianVecKernel (q x) (hq x) v hv) (gaussianVecKernel (q y) (hq y) v hv)
    g hg (fun b => gaussianVecMeasure_eq_withDensity_ratio (q x b) (q y b) hv)
    (mul_nonneg (by linarith) hρ₁_nn) (mul_nonneg (by linarith) hρ₂.le)
    (hz₁ x y hxy r hr) (fun b => by
      change ∫⁻ z, (gaussianVecRatio (q x b) (q y b) v z) ^ r ∂(gaussianVecMeasure (q y b) v) ≤ _
      rw [lintegral_gaussianVecRatio_rpow hr (q x b) (q y b) hv]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h2ρv : Δ₂ ^ 2 ≤ 2 * ρ₂ * (v : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ρ₂)).mp hvar
        linarith
      have hns := hsens x y hxy b
      have hdiv : r * (r - 1) * normSq (q x b - q y b) / (2 * (v : ℝ)) ≤ (r - 1) * (r * ρ₂) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (v : ℝ))]
        have hr_pos : 0 < r := by linarith
        have hr1_pos : 0 < r - 1 := by linarith
        nlinarith [mul_nonneg hr_pos.le hr1_pos.le]
      exact hdiv)
  simpa [mul_add] using hle

/-- **Adaptive Continuous Scalar Gaussian Composition (`ProbZCDP`)**. -/
theorem probZCDP_adaptive_compProd_gaussianReal {α β : Type*} [MeasurableSpace β]
    {Adj : α → α → Prop} {M₁ : α → Measure β}
    {q : α → β → ℝ} (hq : ∀ x, Measurable (q x))
    {v : ℝ≥0} (hv : v ≠ 0) {ρ₁ ρ₂ Δ₂ : ℝ} (hρ₂ : 0 < ρ₂) (_hΔ : 0 ≤ Δ₂)
    (h₁ : ProbZCDP M₁ Adj ρ₁)
    (hsens : ∀ x y, Adj x y → ∀ b, |q x b - q y b| ≤ Δ₂)
    (hvar : Δ₂ ^ 2 / (2 * ρ₂) ≤ (v : ℝ)) :
    ProbZCDP (fun x => (M₁ x).compProd (gaussianRealKernel (q x) (hq x) v hv)) Adj (ρ₁ + ρ₂) := by
  obtain ⟨hprob₁, hρ₁_nn, hz₁⟩ := h₁
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine ⟨fun x => by have := hprob₁ x; infer_instance, add_nonneg hρ₁_nn hρ₂.le, ?_⟩
  intro x y hxy r hr
  have := hprob₁ x; have := hprob₁ y
  let g : β × ℝ → ℝ≥0∞ := fun p => gaussianPDF (q x p.1) v p.2 / gaussianPDF (q y p.1) v p.2
  have hg : Measurable g :=
    (measurable_gaussianPDF_uncurry (hq x) v).div (measurable_gaussianPDF_uncurry (hq y) v)
  have hle := renyiDiv_compProd_of_density hr (M₁ x) (M₁ y)
    (gaussianRealKernel (q x) (hq x) v hv) (gaussianRealKernel (q y) (hq y) v hv)
    g hg (fun b => gaussianReal_eq_withDensity_ratio (q x b) (q y b) hv)
    (mul_nonneg (by linarith) hρ₁_nn) (mul_nonneg (by linarith) hρ₂.le)
    (hz₁ x y hxy r hr) (fun b => by
      change ∫⁻ z, (gaussianPDF (q x b) v z / gaussianPDF (q y b) v z) ^ r ∂(gaussianReal (q y b) v) ≤ _
      rw [lintegral_gaussianPDF_ratio_rpow hr (q x b) (q y b) hv]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h2ρv : Δ₂ ^ 2 ≤ 2 * ρ₂ * (v : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ρ₂)).mp hvar
        linarith
      have hsq : (q x b - q y b) ^ 2 ≤ Δ₂ ^ 2 := by
        have h := hsens x y hxy b
        rw [← sq_abs]
        nlinarith [abs_nonneg (q x b - q y b)]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (v : ℝ))]
      have hr_pos : 0 < r := by linarith
      have hr1_pos : 0 < r - 1 := by linarith
      nlinarith [mul_nonneg hr_pos.le hr1_pos.le])
  simpa [mul_add] using hle

/-- Map a `ProbZCDP` mechanism through a measurable equivalence (`MeasurableEquiv`). -/
theorem probZCDP_map_equiv {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {M : α → Measure β} {Adj : α → α → Prop} {ρ : ℝ}
    (hM : ProbZCDP M Adj ρ) (e : β ≃ᵐ γ) :
    ProbZCDP (fun x => (M x).map e) Adj ρ := by
  obtain ⟨hprob, hρ, hz⟩ := hM
  refine ⟨fun x => by
    have := hprob x
    exact ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ]; simp⟩, hρ, ?_⟩
  intro x y hxy r hr
  have := hprob x; have := hprob y
  rw [renyiDiv_map_equiv r (M x) (M y) e]
  exact hz x y hxy r hr

/-- **Adaptive `K`-step Gaussian Vector Composition (`ProbZCDP`)** via `adaptivePi`. -/
theorem probZCDP_adaptive_pi_gaussianVec {α : Type*} {m : ℕ} {Adj : α → α → Prop}
    (q : ∀ k : ℕ, α → (Fin k → Fin m → ℝ) → Fin m → ℝ)
    (hq : ∀ k x, Measurable (q k x))
    (v : ℝ≥0) (hv : v ≠ 0) {ρ_step Δ₂ : ℝ} (hρ : 0 < ρ_step) (hΔ : 0 ≤ Δ₂)
    (hsens : ∀ k x y, Adj x y → ∀ h, normSq (q k x h - q k y h) ≤ Δ₂ ^ 2)
    (hvar : Δ₂ ^ 2 / (2 * ρ_step) ≤ (v : ℝ)) (K : ℕ) :
    ProbZCDP (adaptivePi (fun k x => gaussianVecKernel (q k x) (hq k x) v hv) K)
      Adj ((K : ℝ) * ρ_step) := by
  induction K with
  | zero =>
    refine ⟨fun _ => inferInstance, by simp, ?_⟩
    intro x y _ r _
    simp [adaptivePi]
  | succ K ih =>
    have hcomp := probZCDP_adaptive_compProd_gaussianVec (hq K) hv hρ hΔ ih (hsens K) hvar
    let esnoc : ((Fin K → Fin m → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin (K + 1) → Fin m → ℝ) :=
      (MeasurableEquiv.prodComm).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => Fin m → ℝ) (Fin.last K)).symm
    have hsnoc_eq : (esnoc : ((Fin K → Fin m → ℝ) × (Fin m → ℝ)) → Fin (K + 1) → Fin m → ℝ) =
        fun p => Fin.snoc (α := fun _ => Fin m → ℝ) p.1 p.2 := by
      funext ⟨h, z⟩
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [esnoc, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
      · intro j
        simp [esnoc, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
    have hmapped := probZCDP_map_equiv hcomp esnoc
    have hrew : (fun x => ((adaptivePi (fun k x => gaussianVecKernel (q k x) (hq k x) v hv) K x).compProd
          (gaussianVecKernel (q K x) (hq K x) v hv)).map esnoc) =
        adaptivePi (fun k x => gaussianVecKernel (q k x) (hq k x) v hv) (K + 1) := by
      funext x
      simp only [adaptivePi, hsnoc_eq]
    rw [hrew] at hmapped
    have hbudget : (K : ℝ) * ρ_step + ρ_step = ((K + 1 : ℕ) : ℝ) * ρ_step := by
      push_cast; ring
    rwa [hbudget] at hmapped

/-! ### Unconditional Sensitivities of Algorithm 1 (Section 3, Step 2) -/

/-- Local preconditioning `a_i ↦ normalizeVec (Bᵀ a_i)` (Algorithm 1 line 5).
Notice this is well-defined and satisfies `‖ã_i‖₂ ≤ 1` for EVERY matrix `B` and EVERY vector `a_i`
(even if `B` is singular or `a_i = 0`)! -/
noncomputable def precondDataset {D n : ℕ} (B : Matrix (Fin D) (Fin D) ℝ)
    (S : Fin n → Fin D → ℝ) : Fin n → Fin D → ℝ :=
  fun i => normalizeVec (B.transpose.mulVec (S i))

lemma precondDataset_norm_le_one {D n : ℕ} (B : Matrix (Fin D) (Fin D) ℝ)
    (S : Fin n → Fin D → ℝ) (i : Fin n) :
    l2Norm (precondDataset B S i) ≤ 1 :=
  l2Norm_normalizeVec_le_one _

/-- Helper: Hamming adjacency (`HammingAdj S S'`) means `S` and `S'` agree everywhere except
at most one index `i* : Fin n`. -/
lemma hammingAdj_exists_diff {n : ℕ} {X : Type*} [DecidableEq X]
    {S S' : Fin n → X} (h : HammingAdj S S') :
    S = S' ∨ ∃ i₀ : Fin n, ∀ j : Fin n, j ≠ i₀ → S j = S' j := by
  unfold HammingAdj HammingDist hammingDist at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · left
    funext j
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun i => S i ≠ S' i) := by simp [hne]
    have hpos : 0 < (Finset.univ.filter (fun i => S i ≠ S' i)).card :=
      Finset.card_pos.mpr ⟨j, hmem⟩
    omega
  · right
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    refine ⟨i₀, fun j hj => ?_⟩
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun i => S i ≠ S' i) := by simp [hne]
    rw [hi₀, Finset.mem_singleton] at hmem
    exact hj hmem

/-- **Unconditional Access 1 Sensitivity**: for ANY public `B`, ANY public `x`, and ANY neighboring
`S ∼ S'` (realizable, contradictory, or rank-deficient), `‖g_k(S) - g_k(S')‖₂ ≤ 2 / n`. -/
theorem access1_grad_sensitivity {D n : ℕ} (hn : 0 < n) (γ : ℝ)
    (B : Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ)
    {S S' : Fin n → Fin D → ℝ} (h : HammingAdj S S') :
    l2Norm (gradEmpPsi γ (precondDataset B S) x - gradEmpPsi γ (precondDataset B S') x) ≤
      2 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases hammingAdj_exists_diff h with rfl | ⟨i₀, hdiff⟩
  · simp [l2Norm, normSq]; positivity
  · let f : (Fin D → ℝ) → Fin D → ℝ := fun a =>
      let ta := normalizeVec (B.transpose.mulVec a)
      qGamma γ (dot x ta) • ta
    have hf_le : ∀ a, l2Norm (f a) ≤ 1 := fun a => by
      dsimp [f]
      rw [l2Norm_smul, abs_of_nonneg (qGamma_nonneg _ _)]
      calc qGamma γ (dot x (normalizeVec (B.transpose.mulVec a))) *
              l2Norm (normalizeVec (B.transpose.mulVec a))
          ≤ 1 * 1 := mul_le_mul (qGamma_le_one _ _) (l2Norm_normalizeVec_le_one _)
              (l2Norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hsub : gradEmpPsi γ (precondDataset B S) x - gradEmpPsi γ (precondDataset B S') x =
        (-(1 / (n : ℝ))) • (f (S i₀) - f (S' i₀)) := by
      unfold gradEmpPsi precondDataset
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single i₀]
      · intro j _ hj
        rw [hdiff j hj, sub_self]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    rw [hsub, l2Norm_smul, abs_neg, abs_of_pos (one_div_pos.mpr hn_pos)]
    calc (1 / (n : ℝ)) * l2Norm (f (S i₀) - f (S' i₀))
        ≤ (1 / (n : ℝ)) * (l2Norm (f (S i₀)) + l2Norm (f (S' i₀))) :=
          mul_le_mul_of_nonneg_left (l2Norm_sub_le _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (hf_le _) (hf_le _)) (by positivity)
      _ = 2 / (n : ℝ) := by ring

/-- **Unconditional Access 2 Sensitivity**: for ANY public `B`, `ū`, and ANY neighboring `S ∼ S'`,
`|H(ū; S̃) - H(ū; S̃')| ≤ 1 / n`. -/
theorem access2_empH_sensitivity {D n : ℕ} (hn : 0 < n) (γ : ℝ)
    (B : Matrix (Fin D) (Fin D) ℝ) (u : Fin D → ℝ)
    {S S' : Fin n → Fin D → ℝ} (h : HammingAdj S S') :
    |empH γ (precondDataset B S) u - empH γ (precondDataset B S') u| ≤ 1 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases hammingAdj_exists_diff h with rfl | ⟨i₀, hdiff⟩
  · simp
  · unfold empH precondDataset
    rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · rw [abs_div, abs_of_pos hn_pos]
      apply div_le_div_of_nonneg_right _ hn_pos.le
      rw [abs_le]
      have h10 := hGamma_nonneg γ (dot u (normalizeVec (B.transpose.mulVec (S i₀))))
      have h11 := hGamma_le_one γ (dot u (normalizeVec (B.transpose.mulVec (S i₀))))
      have h20 := hGamma_nonneg γ (dot u (normalizeVec (B.transpose.mulVec (S' i₀))))
      have h21 := hGamma_le_one γ (dot u (normalizeVec (B.transpose.mulVec (S' i₀))))
      constructor <;> linarith
    · intro j _ hj; rw [hdiff j hj, sub_self]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

/-- Local per-example averaged dual weight `q̄_i = (2/(K(K+1))) ∑_{k=0}^{K-1} (k+1) q_γ(⟨x_{k+1}, ã_i⟩)`. -/
noncomputable def localDualWeight {D K : ℕ} (γ : ℝ) (xs : Fin K → Fin D → ℝ)
    (a_tilde : Fin D → ℝ) : ℝ :=
  if K = 0 then 0
  else (2 / ((K : ℝ) * ((K : ℝ) + 1))) *
    ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) * qGamma γ (dot (xs k) a_tilde)

/-- Exact identity `∑_{k=0}^{K-1} (k + 1) = K (K + 1) / 2` in `ℝ`. -/
lemma sum_fin_succ_eq (K : ℕ) :
    ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma localDualWeight_nonneg {D K : ℕ} (γ : ℝ) (xs : Fin K → Fin D → ℝ)
    (a_tilde : Fin D → ℝ) : 0 ≤ localDualWeight γ xs a_tilde := by
  unfold localDualWeight
  split_ifs with hK
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
    exact mul_nonneg (by positivity) (qGamma_nonneg _ _)

lemma localDualWeight_le_one {D K : ℕ} (γ : ℝ) (xs : Fin K → Fin D → ℝ)
    (a_tilde : Fin D → ℝ) : localDualWeight γ xs a_tilde ≤ 1 := by
  unfold localDualWeight
  split_ifs with hK
  · exact zero_le_one
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    calc (2 / ((K : ℝ) * ((K : ℝ) + 1))) *
            ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) * qGamma γ (dot (xs k) a_tilde)
        ≤ (2 / ((K : ℝ) * ((K : ℝ) + 1))) * ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) * 1 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (qGamma_le_one _ _) (by positivity)
      _ = (2 / ((K : ℝ) * ((K : ℝ) + 1))) * ((K : ℝ) * ((K : ℝ) + 1) / 2) := by
          simp_rw [mul_one]; rw [sum_fin_succ_eq]
      _ = 1 := by field_simp [hK_pos.ne', (by linarith : (K : ℝ) + 1 ≠ 0)]

/-- Empirical dual mass `Z = (1/n) ∑_i q̄_i` (Access 3 query). -/
noncomputable def empDualMass {D n K : ℕ} (γ : ℝ) (xs : Fin K → Fin D → ℝ)
    (S_tilde : Fin n → Fin D → ℝ) : ℝ :=
  (∑ i : Fin n, localDualWeight γ xs (S_tilde i)) / (n : ℝ)

/-- **Unconditional Access 3 Sensitivity**: `|Z(S) - Z(S')| ≤ 1 / n`. -/
theorem access3_dualMass_sensitivity {D n K : ℕ} (hn : 0 < n) (γ : ℝ)
    (B : Matrix (Fin D) (Fin D) ℝ) (xs : Fin K → Fin D → ℝ)
    {S S' : Fin n → Fin D → ℝ} (h : HammingAdj S S') :
    |empDualMass γ xs (precondDataset B S) - empDualMass γ xs (precondDataset B S')| ≤
      1 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases hammingAdj_exists_diff h with rfl | ⟨i₀, hdiff⟩
  · simp
  · unfold empDualMass precondDataset
    rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · rw [abs_div, abs_of_pos hn_pos]
      apply div_le_div_of_nonneg_right _ hn_pos.le
      rw [abs_le]
      have h10 := localDualWeight_nonneg γ xs (normalizeVec (B.transpose.mulVec (S i₀)))
      have h11 := localDualWeight_le_one γ xs (normalizeVec (B.transpose.mulVec (S i₀)))
      have h20 := localDualWeight_nonneg γ xs (normalizeVec (B.transpose.mulVec (S' i₀)))
      have h21 := localDualWeight_le_one γ xs (normalizeVec (B.transpose.mulVec (S' i₀)))
      constructor <;> linarith
    · intro j _ hj; rw [hdiff j hj, sub_self]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

/-- Empirical dual-weighted second-moment matrix `S_M = (1/n) ∑_i q̄_i ã_i ã_iᵀ` (Access 4 query),
flattened as a vector in `Fin (D * D) → ℝ` via `finProdFinEquiv`. -/
noncomputable def empSecondMomentMat {D n K : ℕ} (γ : ℝ) (xs : Fin K → Fin D → ℝ)
    (S_tilde : Fin n → Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  fun a b => (∑ i : Fin n, localDualWeight γ xs (S_tilde i) * S_tilde i a * S_tilde i b) / (n : ℝ)

/-- Flattening a `D × D` matrix into `Fin (D * D) → ℝ` preserves squared Frobenius/Euclidean norm. -/
def flattenMat {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : Fin (D * D) → ℝ :=
  fun idx => A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

lemma normSq_flattenMat {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    normSq (flattenMat A) = frobNormSq A := by
  unfold normSq flattenMat frobNormSq
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

lemma frobNormSq_outer {D : ℕ} (c : ℝ) (v : Fin D → ℝ) :
    frobNormSq (fun a b => c * v a * v b) = c ^ 2 * (normSq v) ^ 2 := by
  unfold frobNormSq normSq
  have hterm : ∀ a b : Fin D, (c * v a * v b) ^ 2 = c ^ 2 * (v a) ^ 2 * (v b) ^ 2 := fun a b => by ring
  simp_rw [hterm, ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- **Unconditional Access 4 Frobenius Sensitivity**:
for ANY public `B`, `xs`, and ANY neighboring `S ∼ S'`, `‖S_M(S) - S_M(S')‖_F ≤ 2 / n`. -/
theorem access4_secondMoment_sensitivity {D n K : ℕ} (hn : 0 < n) (γ : ℝ)
    (B : Matrix (Fin D) (Fin D) ℝ) (xs : Fin K → Fin D → ℝ)
    {S S' : Fin n → Fin D → ℝ} (h : HammingAdj S S') :
    l2Norm (flattenMat (empSecondMomentMat γ xs (precondDataset B S) -
        empSecondMomentMat γ xs (precondDataset B S'))) ≤ 2 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases hammingAdj_exists_diff h with rfl | ⟨i₀, hdiff⟩
  · simp [l2Norm, normSq, flattenMat]; positivity
  · let M_ex : (Fin D → ℝ) → Fin (D * D) → ℝ := fun a =>
      let ta := normalizeVec (B.transpose.mulVec a)
      let w := localDualWeight γ xs ta
      flattenMat (Matrix.of fun r c => w * ta r * ta c)
    have hM_le : ∀ a, l2Norm (M_ex a) ≤ 1 := fun a => by
      let ta := normalizeVec (B.transpose.mulVec a)
      let w := localDualWeight γ xs ta
      change Real.sqrt (normSq (flattenMat (Matrix.of fun r c => w * ta r * ta c))) ≤ 1
      rw [normSq_flattenMat,
          show frobNormSq (Matrix.of fun r c => w * ta r * ta c) = w ^ 2 * (normSq ta) ^ 2 from
            frobNormSq_outer w ta]
      have hw0 : 0 ≤ w := localDualWeight_nonneg γ xs ta
      have hw1 : w ≤ 1 := localDualWeight_le_one γ xs ta
      have hv1 : normSq ta ≤ 1 := by
        have := l2Norm_normalizeVec_le_one (B.transpose.mulVec a)
        nlinarith [l2Norm_sq ta, l2Norm_nonneg ta]
      have hsq : w ^ 2 * (normSq ta) ^ 2 ≤ 1 := by
        have h1 : w ^ 2 ≤ 1 := by nlinarith
        have h2 : (normSq ta) ^ 2 ≤ 1 := by nlinarith [normSq_nonneg ta]
        nlinarith [sq_nonneg w]
      exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
    have hsub : flattenMat (empSecondMomentMat γ xs (precondDataset B S) -
        empSecondMomentMat γ xs (precondDataset B S')) =
        (1 / (n : ℝ)) • (M_ex (S i₀) - M_ex (S' i₀)) := by
      funext idx
      dsimp [flattenMat, empSecondMomentMat, precondDataset, M_ex]
      rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
      · ring
      · intro j _ hj; rw [hdiff j hj, sub_self]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    rw [hsub, l2Norm_smul, abs_of_pos (one_div_pos.mpr hn_pos)]
    calc (1 / (n : ℝ)) * l2Norm (M_ex (S i₀) - M_ex (S' i₀))
        ≤ (1 / (n : ℝ)) * (l2Norm (M_ex (S i₀)) + l2Norm (M_ex (S' i₀))) :=
          mul_le_mul_of_nonneg_left (l2Norm_sub_le _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (hM_le _) (hM_le _)) (by positivity)
      _ = 2 / (n : ℝ) := by ring

/-! ### Full-Transcript Mechanism of Algorithm 1 and Theorem 1 (`thm:privacy`) -/

/-- Exact variances of the 4 accesses in Algorithm 1 line 3 for a round budget `ρ_round > 0`,
splitting `ρ₁ = ρ₄ = (3/8) ρ_round` and `ρ₂ = ρ₃ = (1/8) ρ_round`. -/
structure Alg1PrivacySpec (D n K R : ℕ) where
  γ : ℝ
  ρ_round : ℝ
  hn : 0 < n
  hK : 0 < K
  hR : 0 < R
  hρ_pos : 0 < ρ_round

/-- Per-access variance parameters (all strictly positive `ℝ≥0` values matching Algorithm 1 line 3). -/
noncomputable def Alg1PrivacySpec.varG {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) : ℝ≥0 :=
  ⟨2 * (K : ℝ) / ((n : ℝ) ^ 2 * ((3 / 8 : ℝ) * sp.ρ_round)), by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr sp.hK
    have := sp.hρ_pos; positivity⟩

noncomputable def Alg1PrivacySpec.varL {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) : ℝ≥0 :=
  ⟨1 / (2 * (n : ℝ) ^ 2 * ((1 / 8 : ℝ) * sp.ρ_round)), by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
    have := sp.hρ_pos; positivity⟩

noncomputable def Alg1PrivacySpec.varZ {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) : ℝ≥0 :=
  ⟨1 / (2 * (n : ℝ) ^ 2 * ((1 / 8 : ℝ) * sp.ρ_round)), by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
    have := sp.hρ_pos; positivity⟩

noncomputable def Alg1PrivacySpec.varM {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) : ℝ≥0 :=
  ⟨2 / ((n : ℝ) ^ 2 * ((3 / 8 : ℝ) * sp.ρ_round)), by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
    have := sp.hρ_pos; positivity⟩

lemma Alg1PrivacySpec.varG_ne_zero {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) :
    sp.varG ≠ 0 := by
  intro h
  have h0 : (sp.varG : ℝ) = 0 := congrArg NNReal.toReal h
  have hpos : 0 < (sp.varG : ℝ) := by
    change 0 < 2 * (K : ℝ) / ((n : ℝ) ^ 2 * ((3 / 8 : ℝ) * sp.ρ_round))
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr sp.hK
    have := sp.hρ_pos; positivity
  linarith

lemma Alg1PrivacySpec.varL_ne_zero {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) :
    sp.varL ≠ 0 := by
  intro h
  have h0 : (sp.varL : ℝ) = 0 := congrArg NNReal.toReal h
  have hpos : 0 < (sp.varL : ℝ) := by
    change 0 < 1 / (2 * (n : ℝ) ^ 2 * ((1 / 8 : ℝ) * sp.ρ_round))
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
    have := sp.hρ_pos; positivity
  linarith

lemma Alg1PrivacySpec.varZ_ne_zero {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) :
    sp.varZ ≠ 0 := by
  intro h
  have h0 : (sp.varZ : ℝ) = 0 := congrArg NNReal.toReal h
  have hpos : 0 < (sp.varZ : ℝ) := by
    change 0 < 1 / (2 * (n : ℝ) ^ 2 * ((1 / 8 : ℝ) * sp.ρ_round))
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
    have := sp.hρ_pos; positivity
  linarith

lemma Alg1PrivacySpec.varM_ne_zero {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) :
    sp.varM ≠ 0 := by
  intro h
  have h0 : (sp.varM : ℝ) = 0 := congrArg NNReal.toReal h
  have hpos : 0 < (sp.varM : ℝ) := by
    change 0 < 2 / ((n : ℝ) ^ 2 * ((3 / 8 : ℝ) * sp.ρ_round))
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
    have := sp.hρ_pos; positivity
  linarith

/-- One outer round's full public transcript type:
`((g̃_0, …, g̃_{K-1}), H̃, Z̃, W_0)`. -/
abbrev RoundTranscript (D K : ℕ) :=
  (((Fin K → Fin D → ℝ) × ℝ) × ℝ) × (Fin (D * D) → ℝ)

/-- Measurability of `qGamma γ` on `ℝ`. -/
lemma measurable_qGamma (γ : ℝ) : Measurable (qGamma γ) := by
  unfold qGamma clip
  exact measurable_const.min (measurable_const.max ((measurable_const.sub measurable_id).div_const γ))

/-- Measurability of `hGamma γ` on `ℝ`. -/
lemma measurable_hGamma (γ : ℝ) : Measurable (hGamma γ) :=
  (measurable_qGamma γ).pow_const 2

/-- Measurability of `dot · a` on `Fin D → ℝ`. -/
lemma measurable_dot_left {D : ℕ} (a : Fin D → ℝ) : Measurable (fun u : Fin D → ℝ => dot u a) :=
  Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).mul measurable_const

/-- Measurability of `gradEmpPsi γ S_tilde : (Fin D → ℝ) → (Fin D → ℝ)`. -/
lemma measurable_gradEmpPsi {D n : ℕ} (γ : ℝ) (S_tilde : Fin n → Fin D → ℝ) :
    Measurable (gradEmpPsi γ S_tilde) := by
  rw [measurable_pi_iff]
  intro j
  have heq : (fun u => gradEmpPsi γ S_tilde u j) =
      fun u => (-(1 / (n : ℝ))) * ∑ i : Fin n, qGamma γ (dot u (S_tilde i)) * S_tilde i j := by
    funext u
    simp [gradEmpPsi, Finset.sum_apply]
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
    ((measurable_qGamma γ).comp (measurable_dot_left (S_tilde i))).mul measurable_const)

/-- Measurability of `empH γ S_tilde : (Fin D → ℝ) → ℝ`. -/
lemma measurable_empH {D n : ℕ} (γ : ℝ) (S_tilde : Fin n → Fin D → ℝ) :
    Measurable (empH γ S_tilde) :=
  (Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_hGamma γ).comp (measurable_dot_left (S_tilde i))).div_const _

/-- Measurability of `localDualWeight γ · a_tilde : (Fin K → Fin D → ℝ) → ℝ`. -/
lemma measurable_localDualWeight {D K : ℕ} (γ : ℝ) (a_tilde : Fin D → ℝ) :
    Measurable (fun xs : Fin K → Fin D → ℝ => localDualWeight γ xs a_tilde) := by
  unfold localDualWeight
  split_ifs
  · exact measurable_const
  · exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ =>
      measurable_const.mul ((measurable_qGamma γ).comp
        ((measurable_dot_left a_tilde).comp (measurable_pi_apply k))))

/-- Measurability of `empDualMass γ · S_tilde : (Fin K → Fin D → ℝ) → ℝ`. -/
lemma measurable_empDualMass {D n K : ℕ} (γ : ℝ) (S_tilde : Fin n → Fin D → ℝ) :
    Measurable (fun xs : Fin K → Fin D → ℝ => empDualMass γ xs S_tilde) :=
  (Finset.measurable_sum Finset.univ fun i _ =>
    measurable_localDualWeight γ (S_tilde i)).div_const _

/-- Measurability of `flattenMat (empSecondMomentMat γ · S_tilde)`. -/
lemma measurable_empSecondMomentFlat {D n K : ℕ} (γ : ℝ) (S_tilde : Fin n → Fin D → ℝ) :
    Measurable (fun xs : Fin K → Fin D → ℝ => flattenMat (empSecondMomentMat γ xs S_tilde)) := by
  rw [measurable_pi_iff]
  intro idx
  unfold flattenMat empSecondMomentMat
  exact (Finset.measurable_sum Finset.univ fun i _ =>
    ((measurable_localDualWeight γ (S_tilde i)).mul measurable_const).mul measurable_const).div_const _

/-- Public deterministic linear-coupling state map: given the prefix of noisy gradients
`gs : Fin k → Fin D → ℝ`, produces the public iterate pair `(y_k, z_k)` and next query point
`x_{k+1} = τ_k z_k + (1 - τ_k) y_k` (Algorithm 1 lines 6–11). -/
noncomputable def lcState {D : ℕ} (γ : ℝ) :
    ∀ k : ℕ, (Fin k → Fin D → ℝ) → (Fin D → ℝ) × (Fin D → ℝ)
  | 0, _ => (0, 0)
  | k + 1, gs =>
      let prev := lcState γ k (Fin.init gs)
      let τk : ℝ := 2 / ((k : ℝ) + 2)
      let αk : ℝ := (((k : ℝ) + 1) * γ) / 4
      let xk1 : Fin D → ℝ := τk • prev.2 + (1 - τk) • prev.1
      let gk : Fin D → ℝ := gs (Fin.last k)
      (projBall (xk1 - (γ / 2) • gk), projBall (prev.2 - αk • gk))

noncomputable def lcQueryPoint {D : ℕ} (γ : ℝ) (k : ℕ) (gs : Fin k → Fin D → ℝ) : Fin D → ℝ :=
  let st := lcState γ k gs
  let τk : ℝ := 2 / ((k : ℝ) + 2)
  τk • st.2 + (1 - τk) • st.1

lemma measurable_l2Norm {D : ℕ} : Measurable (l2Norm (D := D)) :=
  Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun j _ =>
    (measurable_pi_apply j).pow_const 2)

lemma measurable_projBall {D : ℕ} : Measurable (projBall (D := D)) := by
  rw [measurable_pi_iff]
  intro j
  have heq : (fun w : Fin D → ℝ => projBall w j) =
      fun w => if l2Norm w ≤ 1 then w j else (l2Norm w)⁻¹ * w j := by
    funext w; unfold projBall; split_ifs <;> simp
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_l2Norm measurable_const)
    (measurable_pi_apply j) (measurable_l2Norm.inv.mul (measurable_pi_apply j))

lemma measurable_const_smul_vec {Ω : Type*} [MeasurableSpace Ω] {D : ℕ} (c : ℝ)
    {f : Ω → Fin D → ℝ} (hf : Measurable f) :
    Measurable (fun ω => c • f ω) := by
  rw [measurable_pi_iff]
  intro j
  exact measurable_const.mul ((measurable_pi_apply j).comp hf)

lemma measurable_lcState {D : ℕ} (γ : ℝ) : ∀ k : ℕ, Measurable (lcState (D := D) γ k)
  | 0 => measurable_const
  | k + 1 => by
      have ih : Measurable (lcState (D := D) γ k) := measurable_lcState γ k
      have hinit : Measurable (fun gs : Fin (k + 1) → Fin D → ℝ => Fin.init gs) := by
        rw [measurable_pi_iff]
        intro j; exact measurable_pi_apply (Fin.castSucc j)
      have hprev : Measurable (fun gs : Fin (k + 1) → Fin D → ℝ => lcState γ k (Fin.init gs)) :=
        ih.comp hinit
      have hy : Measurable (fun gs : Fin (k + 1) → Fin D → ℝ => (lcState γ k (Fin.init gs)).1) :=
        measurable_fst.comp hprev
      have hz : Measurable (fun gs : Fin (k + 1) → Fin D → ℝ => (lcState γ k (Fin.init gs)).2) :=
        measurable_snd.comp hprev
      have hx : Measurable (fun gs : Fin (k + 1) → Fin D → ℝ =>
          (2 / ((k : ℝ) + 2)) • (lcState γ k (Fin.init gs)).2 +
          (1 - 2 / ((k : ℝ) + 2)) • (lcState γ k (Fin.init gs)).1) :=
        (measurable_const_smul_vec _ hz).add (measurable_const_smul_vec _ hy)
      have hgk : Measurable (fun gs : Fin (k + 1) → Fin D → ℝ => gs (Fin.last k)) :=
        measurable_pi_apply (Fin.last k)
      exact (measurable_projBall.comp (hx.sub (measurable_const_smul_vec _ hgk))).prodMk
        (measurable_projBall.comp (hz.sub (measurable_const_smul_vec _ hgk)))

lemma measurable_lcQueryPoint {D : ℕ} (γ : ℝ) (k : ℕ) :
    Measurable (lcQueryPoint (D := D) γ k) := by
  unfold lcQueryPoint
  exact (measurable_const_smul_vec _ (measurable_snd.comp (measurable_lcState (D := D) γ k))).add
    (measurable_const_smul_vec _ (measurable_fst.comp (measurable_lcState (D := D) γ k)))

/-- Vector of all `K` query points `x_1, …, x_K` deterministically reconstructed from
`gs : Fin K → Fin D → ℝ`. -/
noncomputable def lcAllQueryPoints {D K : ℕ} (γ : ℝ) (gs : Fin K → Fin D → ℝ) :
    Fin K → Fin D → ℝ :=
  fun k => lcQueryPoint γ k.val (fun j : Fin k.val => gs ⟨j.val, lt_trans j.isLt k.isLt⟩)

lemma measurable_lcAllQueryPoints {D K : ℕ} (γ : ℝ) :
    Measurable (lcAllQueryPoints (D := D) (K := K) γ) := by
  rw [measurable_pi_iff]
  intro k
  refine (measurable_lcQueryPoint (D := D) γ k.val).comp ?_
  rw [measurable_pi_iff]
  intro j
  exact measurable_pi_apply (⟨j.val, lt_trans j.isLt k.isLt⟩ : Fin K)

/-- **Single-round full-transcript mechanism of Algorithm 1** for a fixed public basis `B`:
composes Access 1 (`K` adaptive gradient steps), Access 2 (`H̃`), Access 3 (`Z̃`), and Access 4 (`W_0`). -/
noncomputable def alg1Access1Measure {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (B : Matrix (Fin D) (Fin D) ℝ) : (Fin n → Fin D → ℝ) → Measure (Fin K → Fin D → ℝ) :=
  adaptivePi (fun (k : ℕ) (S : Fin n → Fin D → ℝ) =>
    gaussianVecKernel
      (fun gs : Fin k → Fin D → ℝ => gradEmpPsi sp.γ (precondDataset B S) (lcQueryPoint sp.γ k gs))
      ((measurable_gradEmpPsi sp.γ (precondDataset B S)).comp (measurable_lcQueryPoint sp.γ k))
      sp.varG sp.varG_ne_zero) K

noncomputable def alg1Access2Measure {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (B : Matrix (Fin D) (Fin D) ℝ) (S : Fin n → Fin D → ℝ) :
    Measure ((Fin K → Fin D → ℝ) × ℝ) :=
  (alg1Access1Measure sp B S).compProd
    (gaussianRealKernel
      (fun gs => empH sp.γ (precondDataset B S) (lcState sp.γ K gs).1)
      ((measurable_empH sp.γ (precondDataset B S)).comp
        (measurable_fst.comp (measurable_lcState sp.γ K)))
      sp.varL sp.varL_ne_zero)

noncomputable def alg1Access3Measure {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (B : Matrix (Fin D) (Fin D) ℝ) (S : Fin n → Fin D → ℝ) :
    Measure (((Fin K → Fin D → ℝ) × ℝ) × ℝ) :=
  (alg1Access2Measure sp B S).compProd
    (gaussianRealKernel
      (fun p => empDualMass sp.γ (lcAllQueryPoints sp.γ p.1) (precondDataset B S))
      (((measurable_empDualMass sp.γ (precondDataset B S)).comp
        (measurable_lcAllQueryPoints sp.γ)).comp measurable_fst)
      sp.varZ sp.varZ_ne_zero)

noncomputable def alg1RoundMeasure {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (B : Matrix (Fin D) (Fin D) ℝ) (S : Fin n → Fin D → ℝ) :
    Measure (RoundTranscript D K) :=
  (alg1Access3Measure sp B S).compProd
    (gaussianVecKernel
      (fun p => flattenMat (empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1)
        (precondDataset B S)))
      (((measurable_empSecondMomentFlat sp.γ (precondDataset B S)).comp
        (measurable_lcAllQueryPoints sp.γ)).comp (measurable_fst.comp measurable_fst))
      sp.varM sp.varM_ne_zero)

/-- Access 1 unconditional `(3/8) ρ_round`-`ProbZCDP`. -/
lemma alg1Access1Measure_probZCDP {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (B : Matrix (Fin D) (Fin D) ℝ) :
    ProbZCDP (alg1Access1Measure sp B) HammingAdj ((3 / 8 : ℝ) * sp.ρ_round) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr sp.hK
  have hρ_pos := sp.hρ_pos
  let ρ_step : ℝ := ((3 / 8 : ℝ) * sp.ρ_round) / (K : ℝ)
  have hρ_step_pos : 0 < ρ_step := by dsimp [ρ_step]; positivity
  have hm1 : ProbZCDP (alg1Access1Measure sp B) HammingAdj ((K : ℝ) * ρ_step) := by
    refine probZCDP_adaptive_pi_gaussianVec
      (q := fun (k : ℕ) (S : Fin n → Fin D → ℝ) (gs : Fin k → Fin D → ℝ) =>
        gradEmpPsi sp.γ (precondDataset B S) (lcQueryPoint sp.γ k gs))
      (fun k S => (measurable_gradEmpPsi sp.γ (precondDataset B S)).comp
        (measurable_lcQueryPoint sp.γ k))
      sp.varG sp.varG_ne_zero hρ_step_pos
      (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ)) ?_ ?_ K
    · intro k S S' hSS' gs
      have h1 := access1_grad_sensitivity sp.hn sp.γ B (lcQueryPoint sp.γ k gs) hSS'
      nlinarith [l2Norm_sq (gradEmpPsi sp.γ (precondDataset B S) (lcQueryPoint sp.γ k gs) -
          gradEmpPsi sp.γ (precondDataset B S') (lcQueryPoint sp.γ k gs)),
        l2Norm_nonneg (gradEmpPsi sp.γ (precondDataset B S) (lcQueryPoint sp.γ k gs) -
          gradEmpPsi sp.γ (precondDataset B S') (lcQueryPoint sp.γ k gs))]
    · change (2 / (n : ℝ)) ^ 2 / (2 * ρ_step) ≤
          2 * (K : ℝ) / ((n : ℝ) ^ 2 * ((3 / 8 : ℝ) * sp.ρ_round))
      dsimp [ρ_step]
      exact le_of_eq (by field_simp [hn_pos.ne', hK_pos.ne', hρ_pos.ne'])
  have hKρ : (K : ℝ) * ρ_step = (3 / 8 : ℝ) * sp.ρ_round := by
    dsimp [ρ_step]; exact mul_div_cancel₀ _ hK_pos.ne'
  rwa [hKρ] at hm1

/-- Access 1 + Access 2 unconditional `(4/8) ρ_round`-`ProbZCDP`. -/
lemma alg1Access2Measure_probZCDP {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (B : Matrix (Fin D) (Fin D) ℝ) :
    ProbZCDP (alg1Access2Measure sp B) HammingAdj ((3 / 8 : ℝ) * sp.ρ_round + (1 / 8 : ℝ) * sp.ρ_round) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
  have hρ_pos := sp.hρ_pos
  exact probZCDP_adaptive_compProd_gaussianReal
    (M₁ := alg1Access1Measure sp B)
    (q := fun S gs => empH sp.γ (precondDataset B S) (lcState sp.γ K gs).1)
    (fun S => (measurable_empH sp.γ (precondDataset B S)).comp
      (measurable_fst.comp (measurable_lcState sp.γ K)))
    sp.varL_ne_zero (by positivity : 0 < (1 / 8 : ℝ) * sp.ρ_round)
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)) (alg1Access1Measure_probZCDP sp B)
    (fun S S' hSS' gs => access2_empH_sensitivity sp.hn sp.γ B (lcState sp.γ K gs).1 hSS')
    (by
      change (1 / (n : ℝ)) ^ 2 / (2 * ((1 / 8 : ℝ) * sp.ρ_round)) ≤
        1 / (2 * (n : ℝ) ^ 2 * ((1 / 8 : ℝ) * sp.ρ_round))
      exact le_of_eq (by field_simp [hn_pos.ne', hρ_pos.ne']))

/-- Access 1–3 unconditional `(5/8) ρ_round`-`ProbZCDP`. -/
lemma alg1Access3Measure_probZCDP {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (B : Matrix (Fin D) (Fin D) ℝ) :
    ProbZCDP (alg1Access3Measure sp B) HammingAdj
      ((3 / 8 : ℝ) * sp.ρ_round + (1 / 8 : ℝ) * sp.ρ_round + (1 / 8 : ℝ) * sp.ρ_round) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
  have hρ_pos := sp.hρ_pos
  exact probZCDP_adaptive_compProd_gaussianReal
    (M₁ := alg1Access2Measure sp B)
    (q := fun S p => empDualMass sp.γ (lcAllQueryPoints sp.γ p.1) (precondDataset B S))
    (fun S => ((measurable_empDualMass sp.γ (precondDataset B S)).comp
      (measurable_lcAllQueryPoints sp.γ)).comp measurable_fst)
    sp.varZ_ne_zero (by positivity : 0 < (1 / 8 : ℝ) * sp.ρ_round)
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)) (alg1Access2Measure_probZCDP sp B)
    (fun S S' hSS' p => access3_dualMass_sensitivity sp.hn sp.γ B (lcAllQueryPoints sp.γ p.1) hSS')
    (by
      change (1 / (n : ℝ)) ^ 2 / (2 * ((1 / 8 : ℝ) * sp.ρ_round)) ≤
        1 / (2 * (n : ℝ) ^ 2 * ((1 / 8 : ℝ) * sp.ρ_round))
      exact le_of_eq (by field_simp [hn_pos.ne', hρ_pos.ne']))

/-- **Single-round unconditional `ρ_round`-`ProbZCDP`** of Algorithm 1 (Section 3, Step 2):
for EVERY public matrix `B` (even singular) and EVERY neighboring pair `S ∼ S'`,
a full round of Accesses 1–4 satisfies `ρ_round`-`ProbZCDP`! -/
theorem alg1RoundMeasure_probZCDP {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (B : Matrix (Fin D) (Fin D) ℝ) :
    ProbZCDP (alg1RoundMeasure sp B) HammingAdj sp.ρ_round := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
  have hρ_pos := sp.hρ_pos
  have hm1234 := probZCDP_adaptive_compProd_gaussianVec
    (M₁ := alg1Access3Measure sp B)
    (q := fun S p => flattenMat (empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1)
      (precondDataset B S)))
    (fun S => ((measurable_empSecondMomentFlat sp.γ (precondDataset B S)).comp
      (measurable_lcAllQueryPoints sp.γ)).comp (measurable_fst.comp measurable_fst))
    sp.varM_ne_zero (by positivity : 0 < (3 / 8 : ℝ) * sp.ρ_round)
    (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ)) (alg1Access3Measure_probZCDP sp B)
    (fun S S' hSS' p => by
      have h1 := access4_secondMoment_sensitivity sp.hn sp.γ B (lcAllQueryPoints sp.γ p.1.1) hSS'
      have hflat : flattenMat (empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1)
            (precondDataset B S)) -
          flattenMat (empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1)
            (precondDataset B S')) =
          flattenMat (empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1) (precondDataset B S) -
            empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1) (precondDataset B S')) := rfl
      rw [hflat]
      nlinarith [l2Norm_sq (flattenMat (empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1)
            (precondDataset B S) -
          empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1) (precondDataset B S'))),
        l2Norm_nonneg (flattenMat (empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1)
            (precondDataset B S) -
          empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1) (precondDataset B S')))])
    (by
      change (2 / (n : ℝ)) ^ 2 / (2 * ((3 / 8 : ℝ) * sp.ρ_round)) ≤
        2 / ((n : ℝ) ^ 2 * ((3 / 8 : ℝ) * sp.ρ_round))
      exact le_of_eq (by field_simp [hn_pos.ne', hρ_pos.ne']))
  have htot : (3 / 8 : ℝ) * sp.ρ_round + (1 / 8 : ℝ) * sp.ρ_round +
      (1 / 8 : ℝ) * sp.ρ_round + (3 / 8 : ℝ) * sp.ρ_round = sp.ρ_round := by ring
  rw [htot] at hm1234
  exact hm1234

/-- **Multi-round adaptive `ProbZCDP` composition for `R` rounds**:
if each outer round kernel `κ r` has a jointly measurable density ratio wrt `κ r S'` satisfying
uniform `r`-th Rényi moment bound `exp((r - 1) r ρ_round)` (as every Gaussian-perturbation round
does for any measurable basis update `B_r(history)`), then the `R`-round adaptive transcript
`adaptivePi κ R` satisfies `(R · ρ_round)`-`ProbZCDP`! -/
theorem probZCDP_adaptive_pi_of_density {α β : Type*} [MeasurableSpace β]
    {Adj : α → α → Prop}
    (κ : ∀ r : ℕ, α → Kernel (Fin r → β) β) [∀ r x, IsMarkovKernel (κ r x)]
    {ρ_round : ℝ} (hρ : 0 ≤ ρ_round)
    (hdens : ∀ r x y, Adj x y →
      ∃ g : (Fin r → β) × β → ℝ≥0∞, Measurable g ∧
        (∀ h, κ r x h = (κ r y h).withDensity (fun b => g (h, b))) ∧
        (∀ order : ℝ, 1 < order → ∀ h,
          ∫⁻ b, (g (h, b)) ^ order ∂(κ r y h) ≤
            ENNReal.ofReal (Real.exp ((order - 1) * (order * ρ_round)))))
    (R : ℕ) :
    ProbZCDP (adaptivePi κ R) Adj ((R : ℝ) * ρ_round) := by
  induction R with
  | zero =>
    refine ⟨fun _ => inferInstance, by simp, ?_⟩
    intro x y _ order _
    simp [adaptivePi]
  | succ R ih =>
    obtain ⟨hprob_ih, hρ_ih, hz_ih⟩ := ih
    let esnoc : ((Fin R → β) × β) ≃ᵐ (Fin (R + 1) → β) :=
      (MeasurableEquiv.prodComm).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R + 1) => β) (Fin.last R)).symm
    have hsnoc_eq : (esnoc : ((Fin R → β) × β) → Fin (R + 1) → β) =
        fun p => Fin.snoc (α := fun _ => β) p.1 p.2 := by
      funext ⟨h, z⟩
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [esnoc, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
      · intro j
        simp [esnoc, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
    have hcomp : ProbZCDP (fun x => (adaptivePi κ R x).compProd (κ R x))
        Adj ((R : ℝ) * ρ_round + ρ_round) := by
      refine ⟨fun x => by have := hprob_ih x; infer_instance, add_nonneg hρ_ih hρ, ?_⟩
      intro x y hxy order horder
      have := hprob_ih x; have := hprob_ih y
      obtain ⟨g, hg, hwd, hmom⟩ := hdens R x y hxy
      have hle := renyiDiv_compProd_of_density horder
        (adaptivePi κ R x) (adaptivePi κ R y) (κ R x) (κ R y)
        g hg hwd (mul_nonneg (by linarith) hρ_ih) (mul_nonneg (by linarith) hρ)
        (hz_ih x y hxy order horder) (hmom order horder)
      simpa [mul_add] using hle
    have hmapped := probZCDP_map_equiv hcomp esnoc
    have hrew : (fun x => ((adaptivePi κ R x).compProd (κ R x)).map esnoc) =
        adaptivePi κ (R + 1) := by
      funext x; simp only [adaptivePi, hsnoc_eq]
    rw [hrew] at hmapped
    have hbudget : (R : ℝ) * ρ_round + ρ_round = ((R + 1 : ℕ) : ℝ) * ρ_round := by
      push_cast; ring
    rwa [hbudget] at hmapped

/-- Conditional multi-round adaptive `ProbZCDP` wrapper: given any family of Markov kernels `κ r`
satisfying the uniform per-round density-moment hypothesis `hdens`, `adaptivePi κ R` satisfies
`rhoBudget ε δ`-`ProbZCDP`. For the concrete, zero-assumption adaptive outer-round instantiation
of Algorithm 1 (with actual spectral-rescaling basis feedback `B_r(history)`), see
`theorem1_alg1_adaptive_privacy` in Section 3.5 below. -/
theorem theorem1_privacy_adaptive_probZCDP {D n K R : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R)
    (κ : ∀ r : ℕ, (Fin n → Fin D → ℝ) → Kernel (Fin r → RoundTranscript D K) (RoundTranscript D K))
    [∀ r S, IsMarkovKernel (κ r S)]
    (hdens : ∀ r S S', HammingAdj S S' →
      ∃ g : (Fin r → RoundTranscript D K) × RoundTranscript D K → ℝ≥0∞, Measurable g ∧
        (∀ h, κ r S h = (κ r S' h).withDensity (fun b => g (h, b))) ∧
        (∀ order : ℝ, 1 < order → ∀ h,
          ∫⁻ b, (g (h, b)) ^ order ∂(κ r S' h) ≤
            ENNReal.ofReal (Real.exp ((order - 1) * (order * (rhoBudget ε δ / (R : ℝ))))))) :
    ProbZCDP (adaptivePi κ R) HammingAdj (rhoBudget ε δ) := by
  have hρ_pos := (rhoBudget_props hε hδ0 hδ1).1
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have h := probZCDP_adaptive_pi_of_density κ (div_nonneg hρ_pos.le hR_pos.le) hdens R
  have hmul : (R : ℝ) * (rhoBudget ε δ / (R : ℝ)) = rhoBudget ε δ :=
    mul_div_cancel₀ _ hR_pos.ne'
  rwa [hmul] at h

/-- Conditional multi-round adaptive `(ε, δ)`-`ProbApproxDP` wrapper with post-processing
(assuming per-round density hypothesis `hdens`). For the concrete, zero-assumption adaptive
Algorithm 1 instantiation, see `theorem1_alg1_adaptive_privacy` below. -/
theorem theorem1_privacy_adaptive_probApproxDP {D n K R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R)
    (κ : ∀ r : ℕ, (Fin n → Fin D → ℝ) → Kernel (Fin r → RoundTranscript D K) (RoundTranscript D K))
    [∀ r S, IsMarkovKernel (κ r S)]
    (hdens : ∀ r S S', HammingAdj S S' →
      ∃ g : (Fin r → RoundTranscript D K) × RoundTranscript D K → ℝ≥0∞, Measurable g ∧
        (∀ h, κ r S h = (κ r S' h).withDensity (fun b => g (h, b))) ∧
        (∀ order : ℝ, 1 < order → ∀ h,
          ∫⁻ b, (g (h, b)) ^ order ∂(κ r S' h) ≤
            ENNReal.ofReal (Real.exp ((order - 1) * (order * (rhoBudget ε δ / (R : ℝ)))))))
    (decode : (Fin R → RoundTranscript D K) → Ω) (hdec : Measurable decode) :
    ProbApproxDP (fun S => (adaptivePi κ R S).map decode) HammingAdj ε δ :=
  probApproxDP_postprocess_map
    (probZCDP_toProbApproxDP_calibrated hε hδ0 hδ1
      (theorem1_privacy_adaptive_probZCDP hε hδ0 hδ1 hR κ hdens)) hdec

/-- **Fixed-Schedule Privacy Specialization for `R`-Round `alg1RoundMeasure`**:
for any fixed public basis schedule `B : Fin R → Matrix (Fin D) (Fin D) ℝ` (independent rounds
at fixed `S`), the product transcript satisfies `rhoBudget ε δ`-`ProbZCDP` and any measurable
post-processing satisfies `(ε, δ)`-`ProbApproxDP`. For the genuine adaptive outer-round Algorithm 1
mechanism where each round's basis `B_r(history)` is updated from prior noisy transcripts via
symmetrization, mass guard, and spectral rescaling, see `theorem1_alg1_adaptive_privacy` below. -/
theorem theorem1_alg1_schedule_probZCDP_and_probApproxDP {D n K R : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (γ : ℝ) (hn : 0 < n) (hK : 0 < K) (hR : 0 < R)
    (B : Fin R → Matrix (Fin D) (Fin D) ℝ)
    (decode : (Fin R → RoundTranscript D K) → Ω) (hdec : Measurable decode) :
    let sp : Alg1PrivacySpec D n K R :=
      ⟨γ, rhoBudget ε δ / (R : ℝ), hn, hK, hR,
        div_pos (rhoBudget_props hε hδ0 hδ1).1 (Nat.cast_pos.mpr hR)⟩
    let fullMech : (Fin n → Fin D → ℝ) → Measure (Fin R → RoundTranscript D K) :=
      fun S => Measure.pi (fun r : Fin R => alg1RoundMeasure sp (B r) S)
    ProbZCDP fullMech HammingAdj (rhoBudget ε δ) ∧
      ProbApproxDP (fun S => (fullMech S).map decode) HammingAdj ε δ := by
  intro sp fullMech
  have hρ_pos := (rhoBudget_props hε hδ0 hδ1).1
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hround : ∀ r : Fin R, ProbZCDP (alg1RoundMeasure sp (B r)) HammingAdj sp.ρ_round :=
    fun r => alg1RoundMeasure_probZCDP sp (B r)
  have hzcdp : ProbZCDP fullMech HammingAdj (rhoBudget ε δ) := by
    refine ⟨fun S => by
      have : ∀ r : Fin R, IsProbabilityMeasure (alg1RoundMeasure sp (B r) S) :=
        fun r => (hround r).1 S
      infer_instance, hρ_pos.le, ?_⟩
    intro S S' hSS' order horder
    have : ∀ r : Fin R, IsProbabilityMeasure (alg1RoundMeasure sp (B r) S) :=
      fun r => (hround r).1 S
    have : ∀ r : Fin R, IsProbabilityMeasure (alg1RoundMeasure sp (B r) S') :=
      fun r => (hround r).1 S'
    have hpi := renyiDiv_pi_le_sum horder
      (fun r => alg1RoundMeasure sp (B r) S)
      (fun r => alg1RoundMeasure sp (B r) S')
      (fun _ => order * sp.ρ_round)
      (fun _ => mul_nonneg (by linarith) sp.hρ_pos.le)
      (fun r => (hround r).2.2 S S' hSS' order horder)
    have hsum : ∑ _r : Fin R, order * sp.ρ_round = order * rhoBudget ε δ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sp]
      field_simp [hR_pos.ne']
    rwa [hsum] at hpi
  exact ⟨hzcdp, probApproxDP_postprocess_map
    (probZCDP_toProbApproxDP_calibrated hε hδ0 hδ1 hzcdp) hdec⟩

end UnconditionalPrivacy

/-!
## Section 3: Accelerated Primal–Dual Certificate (Lemma 2, Remark 1) and Spectral Cone Volume Growth (Lemma 3)
-/

section PrimalDualAndGrowth

/-! ### Linear-Coupling Step Parameters and Exact Identities -/

/-- Coupling weight `τ_k = 2 / (k + 2)` (Algorithm 1 line 8). -/
noncomputable def tauLC (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2)

/-- Mirror-descent step size `α_k = (k + 1) γ / 4` (Algorithm 1 line 8). -/
noncomputable def alphaLC (γ : ℝ) (k : ℕ) : ℝ := (((k : ℝ) + 1) * γ) / 4

/-- Cumulative weight `A_k = (k + 1)(k + 2) γ / 8` (Lemma 2). -/
noncomputable def bigALC (γ : ℝ) (k : ℕ) : ℝ := (((k : ℝ) + 1) * ((k : ℝ) + 2) * γ) / 8

/-- Shifted cumulative weight `A_{k-1} = k(k + 1) γ / 8` with `A_{-1} = 0`. -/
noncomputable def bigALCPrev (γ : ℝ) (k : ℕ) : ℝ := ((k : ℝ) * ((k : ℝ) + 1) * γ) / 8

lemma bigALCPrev_zero (γ : ℝ) : bigALCPrev γ 0 = 0 := by
  simp [bigALCPrev]

lemma bigALCPrev_succ (γ : ℝ) (k : ℕ) : bigALCPrev γ (k + 1) = bigALC γ k := by
  unfold bigALCPrev bigALC
  push_cast
  ring

lemma tauLC_pos (k : ℕ) : 0 < tauLC k := by
  unfold tauLC; positivity

lemma tauLC_le_one (k : ℕ) : tauLC k ≤ 1 := by
  unfold tauLC
  rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma alphaLC_pos {γ : ℝ} (hγ : 0 < γ) (k : ℕ) : 0 < alphaLC γ k := by
  unfold alphaLC; positivity

lemma bigALC_pos {γ : ℝ} (hγ : 0 < γ) (k : ℕ) : 0 < bigALC γ k := by
  unfold bigALC; positivity

lemma bigALC_eq_div (γ : ℝ) (k : ℕ) : bigALC γ k = alphaLC γ k / tauLC k := by
  unfold bigALC alphaLC tauLC
  have hne : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

lemma bigALC_mul_one_sub_tau (γ : ℝ) (k : ℕ) :
    bigALC γ k * (1 - tauLC k) = bigALCPrev γ k := by
  unfold bigALC bigALCPrev tauLC
  have hne : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

lemma bigALC_sub_prev (γ : ℝ) (k : ℕ) :
    bigALC γ k - bigALCPrev γ k = alphaLC γ k := by
  unfold bigALC bigALCPrev alphaLC
  ring

lemma inv_two_alpha_tau_gt {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    1 / γ < 1 / (2 * alphaLC γ k * tauLC k) := by
  unfold alphaLC tauLC
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have heq : 2 * (((k : ℝ) + 1) * γ / 4) * (2 / ((k : ℝ) + 2)) =
      γ * (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
    field_simp [hk2.ne']
    ring
  rw [heq]
  have hlt : γ * (((k : ℝ) + 1) / ((k : ℝ) + 2)) < γ := by
    have hfrac : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one hk2]; linarith
    nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) hlt

lemma sum_alphaLC (γ : ℝ) (K : ℕ) :
    ∑ k : Fin K, alphaLC γ k.val = (K : ℝ) * ((K : ℝ) + 1) * γ / 8 := by
  unfold alphaLC
  have h1 : ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) * γ / 4 =
      (γ / 4) * ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, sum_fin_succ_eq]
  ring

/-- Trajectory of `K` noisy projected linear-coupling steps (Algorithm 1 lines 6–11). -/
structure LCTrajectory (D n K : ℕ) where
  γ : ℝ
  hγ : 0 < γ
  hn : 0 < n
  hK : 0 < K
  S_tilde : Fin n → Fin D → ℝ
  hnorm : ∀ i, l2Norm (S_tilde i) ≤ 1
  ξ : Fin K → Fin D → ℝ
  y : Fin (K + 1) → Fin D → ℝ
  z : Fin (K + 1) → Fin D → ℝ
  x : Fin K → Fin D → ℝ
  hy0 : y 0 = 0
  hz0 : z 0 = 0
  hx_def : ∀ k : Fin K, x k = tauLC k.val • z k.castSucc + (1 - tauLC k.val) • y k.castSucc
  hy_step : ∀ k : Fin K,
    y k.succ = projBall (x k - (γ / 2) • (gradEmpPsi γ S_tilde (x k) + ξ k))
  hz_step : ∀ k : Fin K,
    z k.succ = projBall (z k.castSucc - alphaLC γ k.val • (gradEmpPsi γ S_tilde (x k) + ξ k))

lemma LCTrajectory.y_mem_ball {D n K : ℕ} (tr : LCTrajectory D n K) (j : Fin (K + 1)) :
    l2Norm (tr.y j) ≤ 1 := by
  refine Fin.cases ?_ ?_ j
  · rw [tr.hy0]; simp [l2Norm, normSq]
  · intro k; rw [tr.hy_step k]; exact projBall_mem _

lemma LCTrajectory.z_mem_ball {D n K : ℕ} (tr : LCTrajectory D n K) (j : Fin (K + 1)) :
    l2Norm (tr.z j) ≤ 1 := by
  refine Fin.cases ?_ ?_ j
  · rw [tr.hz0]; simp [l2Norm, normSq]
  · intro k; rw [tr.hz_step k]; exact projBall_mem _

/-- Exact error residual `R_AGD` in Lemma 2 (Eq. (5) of `prob06_book.tex`). -/
noncomputable def rAGD {D n K : ℕ} (tr : LCTrajectory D n K) : ℝ :=
  let A_last := ((K : ℝ) * ((K : ℝ) + 1) * tr.γ) / 8
  4 / (tr.γ * (K : ℝ) * ((K : ℝ) + 1)) +
  (tr.γ / (2 * A_last)) * (∑ k : Fin K, bigALC tr.γ k.val * normSq (tr.ξ k)) +
  l2Norm ((1 / A_last) • ∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k) +
  |(1 / A_last) * ∑ k : Fin K, alphaLC tr.γ k.val * dot (tr.ξ k) (tr.z k.castSucc)|

/-- Empirical dual vector `p = (1/n) ∑_i q̄_i ã_i` (Lemma 2). -/
noncomputable def empDualVec {D n K : ℕ} (γ : ℝ) (xs : Fin K → Fin D → ℝ)
    (S_tilde : Fin n → Fin D → ℝ) : Fin D → ℝ :=
  (1 / (n : ℝ)) • ∑ i : Fin n, localDualWeight γ xs (S_tilde i) • S_tilde i

/-- **Lemma 2 (Accelerated Primal–Dual Certificate, `lem:pd`, Eq. (5) of `prob06_book.tex`)**:
deterministically along any noisy projected linear-coupling trajectory `tr`,
`γ Z - ‖p‖₂ ≥ Ψ_γ(y_K; S̃) - R_AGD`! -/
theorem lemma2_accelerated_primal_dual {D n K : ℕ} (tr : LCTrajectory D n K) :
    let Z := empDualMass tr.γ tr.x tr.S_tilde
    let p := empDualVec tr.γ tr.x tr.S_tilde
    tr.γ * Z - l2Norm p ≥ empPsi tr.γ tr.S_tilde (tr.y (Fin.last K)) - rAGD tr := by
  intro Z p
  have hγ : 0 < tr.γ := tr.hγ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr tr.hn
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr tr.hK
  set β : ℝ := 1 / tr.γ with hβ_def
  have hβ_pos : 0 < β := one_div_pos.mpr hγ
  set A_last : ℝ := ((K : ℝ) * ((K : ℝ) + 1) * tr.γ) / 8 with hAlast_def
  have hAlast_pos : 0 < A_last := by positivity
  -- Per-step quantities Z_k and p_k
  let Zk : Fin K → ℝ := fun k => (∑ i : Fin n, qGamma tr.γ (dot (tr.x k) (tr.S_tilde i))) / (n : ℝ)
  let pk : Fin K → Fin D → ℝ := fun k =>
    (1 / (n : ℝ)) • ∑ i : Fin n, qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) • tr.S_tilde i
  -- Prove the one-step potential inequality (Eq. (8)) for any test point u ∈ B₂(0, 1)
  have honestep : ∀ (u : Fin D → ℝ), l2Norm u ≤ 1 → ∀ k : Fin K,
      bigALC tr.γ k.val * empPsi tr.γ tr.S_tilde (tr.y k.succ) -
        bigALCPrev tr.γ k.val * empPsi tr.γ tr.S_tilde (tr.y k.castSucc) -
        alphaLC tr.γ k.val * tr.γ * Zk k + alphaLC tr.γ k.val * dot u (pk k) ≤
      (1 / 2) * normSq (tr.z k.castSucc - u) - (1 / 2) * normSq (tr.z k.succ - u) +
        (tr.γ * bigALC tr.γ k.val / 2) * normSq (tr.ξ k) -
        alphaLC tr.γ k.val * dot (tr.ξ k) (tr.z k.castSucc - u) := by
    intro u hu k
    set gk := gradEmpPsi tr.γ tr.S_tilde (tr.x k)
    set gtilde := gk + tr.ξ k
    set αk := alphaLC tr.γ k.val
    set τk := tauLC k.val
    set Ak := bigALC tr.γ k.val
    set Ak_prev := bigALCPrev tr.γ k.val
    have hαk_pos : 0 < αk := alphaLC_pos hγ k.val
    have hτk_pos : 0 < τk := tauLC_pos k.val
    have hτk_le1 : τk ≤ 1 := tauLC_le_one k.val
    have hAk_pos : 0 < Ak := bigALC_pos hγ k.val
    have hAk_prev_nn : 0 ≤ Ak_prev := by dsimp [Ak_prev, bigALCPrev]; positivity
    -- Step 1: Mirror-descent optimality (Eq. (6))
    have hmd : αk * dot gtilde (tr.z k.castSucc - u) ≤
        (1 / 2) * normSq (tr.z k.castSucc - u) - (1 / 2) * normSq (tr.z k.succ - u) +
        αk * dot gtilde (tr.z k.castSucc - tr.z k.succ) -
        (1 / 2) * normSq (tr.z k.castSucc - tr.z k.succ) := by
      have hopt := projBall_optimality (tr.z k.castSucc - αk • gtilde) u hu
      rw [← tr.hz_step k] at hopt
      have hlin : tr.z k.succ - (tr.z k.castSucc - αk • gtilde) =
          (tr.z k.succ - tr.z k.castSucc) + αk • gtilde := by ext j; simp; ring
      rw [hlin, dot_add_left, dot_smul_left] at hopt
      -- Three-point identity: ‖z_k - u‖² - ‖z_{k+1} - u‖² - ‖z_k - z_{k+1}‖² = 2 ⟨z_{k+1} - z_k, u - z_{k+1}⟩
      have h3pt : normSq (tr.z k.castSucc - u) - normSq (tr.z k.succ - u) -
          normSq (tr.z k.castSucc - tr.z k.succ) =
          2 * dot (tr.z k.succ - tr.z k.castSucc) (u - tr.z k.succ) := by
        have hdecomp : tr.z k.castSucc - u = (tr.z k.castSucc - tr.z k.succ) + (tr.z k.succ - u) := by
          ext j; simp
        rw [hdecomp, normSq_add]
        have hneg1 : tr.z k.succ - tr.z k.castSucc = -(tr.z k.castSucc - tr.z k.succ) := by
          ext j; simp
        have hneg2 : u - tr.z k.succ = -(tr.z k.succ - u) := by ext j; simp
        rw [hneg1, hneg2, dot_neg_left, dot_neg_right, neg_neg]
        ring
      have hsplit_g : dot gtilde (tr.z k.castSucc - u) =
          dot gtilde (tr.z k.castSucc - tr.z k.succ) - dot gtilde (u - tr.z k.succ) := by
        have : tr.z k.castSucc - u = (tr.z k.castSucc - tr.z k.succ) - (u - tr.z k.succ) := by
          ext j; simp
        rw [this, dot_sub_right]
      rw [hsplit_g]
      linarith
    -- Step 2: Coupling to gradient step (Eq. (7))
    let vk1 : Fin D → ℝ := τk • tr.z k.succ + (1 - τk) • tr.y k.castSucc
    have hvk1_ball : l2Norm vk1 ≤ 1 := by
      dsimp [vk1]
      calc l2Norm (τk • tr.z k.succ + (1 - τk) • tr.y k.castSucc)
          ≤ l2Norm (τk • tr.z k.succ) + l2Norm ((1 - τk) • tr.y k.castSucc) := l2Norm_add_le _ _
        _ = τk * l2Norm (tr.z k.succ) + (1 - τk) * l2Norm (tr.y k.castSucc) := by
            rw [l2Norm_smul, l2Norm_smul, abs_of_pos hτk_pos, abs_of_nonneg (by linarith)]
        _ ≤ τk * 1 + (1 - τk) * 1 := by
            have hz := tr.z_mem_ball k.succ
            have hy := tr.y_mem_ball k.castSucc
            nlinarith
        _ = 1 := by ring
    have hxv_eq : tr.x k - vk1 = τk • (tr.z k.castSucc - tr.z k.succ) := by
      rw [tr.hx_def k]; dsimp [vk1]; ext j; simp; ring
    have hgrad_step : αk * dot gtilde (tr.z k.castSucc - tr.z k.succ) -
        (1 / 2) * normSq (tr.z k.castSucc - tr.z k.succ) ≤
        Ak * (empPsi tr.γ tr.S_tilde (tr.x k) - empPsi tr.γ tr.S_tilde (tr.y k.succ)) +
        (tr.γ * Ak / 2) * normSq (tr.ξ k) := by
      -- First rewrite in terms of vk1 using Ak = αk / τk and 1/(2 αk τk) > β
      have h1 : αk * dot gtilde (tr.z k.castSucc - tr.z k.succ) -
          (1 / 2) * normSq (tr.z k.castSucc - tr.z k.succ) ≤
          Ak * (dot gtilde (tr.x k - vk1) - β * normSq (tr.x k - vk1)) := by
        rw [hxv_eq, dot_smul_right, normSq_smul]
        have hAk_τ : Ak * τk = αk := by
          rw [show Ak = αk / τk from bigALC_eq_div tr.γ k.val, div_mul_cancel₀ _ hτk_pos.ne']
        have hquad_coeff : Ak * (β * τk ^ 2) ≤ 1 / 2 := by
          have hgt := inv_two_alpha_tau_gt hγ k.val
          have hmul := mul_le_mul_of_nonneg_right hgt.le (show 0 ≤ 2 * αk * τk by positivity)
          rw [one_div_mul_cancel (by positivity : 2 * αk * τk ≠ 0)] at hmul
          have hlhs : (1 / tr.γ) * (2 * αk * τk) = 2 * (Ak * (β * τk ^ 2)) := by
            rw [hβ_def, show Ak = αk / τk from bigALC_eq_div tr.γ k.val]
            field_simp [hγ.ne', hτk_pos.ne']
          linarith
        have hnn : 0 ≤ normSq (tr.z k.castSucc - tr.z k.succ) := normSq_nonneg _
        have hexp : Ak * (τk * dot gtilde (tr.z k.castSucc - tr.z k.succ) -
            β * (τk ^ 2 * normSq (tr.z k.castSucc - tr.z k.succ))) =
            (Ak * τk) * dot gtilde (tr.z k.castSucc - tr.z k.succ) -
            (Ak * (β * τk ^ 2)) * normSq (tr.z k.castSucc - tr.z k.succ) := by ring
        rw [hexp, hAk_τ]
        nlinarith
      -- Apply proximal maximization of y_{k+1} = projBall(x_k - (γ/2) gtilde)
      have hy_eq : tr.y k.succ = projBall (tr.x k - (1 / (2 * β)) • gtilde) := by
        rw [tr.hy_step k, hβ_def]
        have hγ2 : 1 / (2 * (1 / tr.γ)) = tr.γ / 2 := by field_simp [hγ.ne']
        rw [hγ2]
      have hprox := projBall_prox_max hβ_pos (tr.x k) gtilde vk1 hvk1_ball
      rw [← hy_eq] at hprox
      have h2 : Ak * (dot gtilde (tr.x k - vk1) - β * normSq (tr.x k - vk1)) ≤
          Ak * (dot gtilde (tr.x k - tr.y k.succ) - β * normSq (tr.x k - tr.y k.succ)) :=
        mul_le_mul_of_nonneg_left hprox hAk_pos.le
      -- Split gtilde = gk + ξ_k and -β = -β/2 - β/2
      have hsplit : dot gtilde (tr.x k - tr.y k.succ) - β * normSq (tr.x k - tr.y k.succ) =
          (dot gk (tr.x k - tr.y k.succ) - (β / 2) * normSq (tr.x k - tr.y k.succ)) +
          (dot (tr.ξ k) (tr.x k - tr.y k.succ) - (β / 2) * normSq (tr.x k - tr.y k.succ)) := by
        dsimp [gtilde]; rw [dot_add_left]; ring
      -- Smoothness bound for the first piece
      have hsmooth : dot gk (tr.x k - tr.y k.succ) - (β / 2) * normSq (tr.x k - tr.y k.succ) ≤
          empPsi tr.γ tr.S_tilde (tr.x k) - empPsi tr.γ tr.S_tilde (tr.y k.succ) := by
        have hs := (empPsi_convex_and_smooth tr.hn hγ tr.S_tilde tr.hnorm (tr.x k) (tr.y k.succ)).2
        change empPsi tr.γ tr.S_tilde (tr.y k.succ) ≤
          empPsi tr.γ tr.S_tilde (tr.x k) + dot gk (tr.y k.succ - tr.x k) +
          normSq (tr.y k.succ - tr.x k) / (2 * tr.γ) at hs
        have hneg_dot : dot gk (tr.x k - tr.y k.succ) = -dot gk (tr.y k.succ - tr.x k) := by
          have : tr.x k - tr.y k.succ = -(tr.y k.succ - tr.x k) := by ext j; simp
          rw [this, dot_neg_right]
        have hnorm_sym : normSq (tr.x k - tr.y k.succ) = normSq (tr.y k.succ - tr.x k) := by
          have : tr.x k - tr.y k.succ = -(tr.y k.succ - tr.x k) := by ext j; simp
          rw [this, normSq_neg]
        have hβ2 : (β / 2) * normSq (tr.y k.succ - tr.x k) = normSq (tr.y k.succ - tr.x k) / (2 * tr.γ) := by
          rw [hβ_def]; ring
        rw [hneg_dot, hnorm_sym, hβ2]
        linarith
      -- Young's inequality for the noise piece: ⟨ξ_k, d⟩ - (β/2)‖d‖² ≤ (γ/2)‖ξ_k‖²
      have hyoung : dot (tr.ξ k) (tr.x k - tr.y k.succ) - (β / 2) * normSq (tr.x k - tr.y k.succ) ≤
          (tr.γ / 2) * normSq (tr.ξ k) := by
        have hsq_nn : 0 ≤ normSq (Real.sqrt (tr.γ / 2) • tr.ξ k -
            Real.sqrt (β / 2) • (tr.x k - tr.y k.succ)) := normSq_nonneg _
        rw [normSq_sub, normSq_smul, normSq_smul, dot_smul_left, dot_smul_right,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq_nn
        have hprod : Real.sqrt (tr.γ / 2) * Real.sqrt (β / 2) = 1 / 2 := by
          rw [← Real.sqrt_mul (by positivity), hβ_def]
          have : tr.γ / 2 * (1 / tr.γ / 2) = (1 / 2 : ℝ) ^ 2 := by field_simp [hγ.ne']
          rw [this, Real.sqrt_sq (by positivity)]
        have hprod2 : 2 * (Real.sqrt (tr.γ / 2) * (Real.sqrt (β / 2) *
            dot (tr.ξ k) (tr.x k - tr.y k.succ))) = dot (tr.ξ k) (tr.x k - tr.y k.succ) := by
          linear_combination 2 * dot (tr.ξ k) (tr.x k - tr.y k.succ) * hprod
        linarith
      have h3 : Ak * (dot gtilde (tr.x k - tr.y k.succ) - β * normSq (tr.x k - tr.y k.succ)) ≤
          Ak * (empPsi tr.γ tr.S_tilde (tr.x k) - empPsi tr.γ tr.S_tilde (tr.y k.succ)) +
          (tr.γ * Ak / 2) * normSq (tr.ξ k) := by
        rw [hsplit]
        nlinarith
      exact h1.trans (h2.trans h3)
    -- Step 3: Linear coupling identity α_k (x_{k+1} - u) = α_k (z_k - u) + A_{k-1} (y_k - x_{k+1})
    have hlc_id : αk • (tr.x k - u) =
        αk • (tr.z k.castSucc - u) + Ak_prev • (tr.y k.castSucc - tr.x k) := by
      have hA_sub : Ak_prev = Ak * (1 - τk) := (bigALC_mul_one_sub_tau tr.γ k.val).symm
      have hAk_τ : Ak * τk = αk := by
        rw [show Ak = αk / τk from bigALC_eq_div tr.γ k.val, div_mul_cancel₀ _ hτk_pos.ne']
      have hxk : tr.x k = τk • tr.z k.castSucc + (1 - τk) • tr.y k.castSucc := tr.hx_def k
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hxk]
      have : αk * (τk * tr.z k.castSucc j + (1 - τk) * tr.y k.castSucc j - u j) -
          (αk * (tr.z k.castSucc j - u j) +
            Ak_prev * (tr.y k.castSucc j - (τk * tr.z k.castSucc j + (1 - τk) * tr.y k.castSucc j))) =
          ((Ak * τk - αk) * (1 - τk) - (Ak * (1 - τk) - Ak_prev) * τk) *
            (tr.y k.castSucc j - tr.z k.castSucc j) := by
        rw [hA_sub, ← hAk_τ]; ring
      linarith
    have hupper : αk * dot gk (tr.x k - u) ≤
        (1 / 2) * normSq (tr.z k.castSucc - u) - (1 / 2) * normSq (tr.z k.succ - u) +
        (Ak - Ak_prev) * empPsi tr.γ tr.S_tilde (tr.x k) +
        Ak_prev * empPsi tr.γ tr.S_tilde (tr.y k.castSucc) -
        Ak * empPsi tr.γ tr.S_tilde (tr.y k.succ) +
        (tr.γ * Ak / 2) * normSq (tr.ξ k) - αk * dot (tr.ξ k) (tr.z k.castSucc - u) := by
      have hdot_lc : αk * dot gk (tr.x k - u) =
          αk * dot gk (tr.z k.castSucc - u) + Ak_prev * dot gk (tr.y k.castSucc - tr.x k) := by
        rw [← dot_smul_right, hlc_id, dot_add_right, dot_smul_right, dot_smul_right]
      have hconv := (empPsi_convex_and_smooth tr.hn hγ tr.S_tilde tr.hnorm (tr.x k) (tr.y k.castSucc)).1
      change empPsi tr.γ tr.S_tilde (tr.x k) + dot gk (tr.y k.castSucc - tr.x k) ≤
        empPsi tr.γ tr.S_tilde (tr.y k.castSucc) at hconv
      have hgk_split : dot gk (tr.z k.castSucc - u) =
          dot gtilde (tr.z k.castSucc - u) - dot (tr.ξ k) (tr.z k.castSucc - u) := by
        dsimp [gtilde]; rw [dot_add_left]; ring
      have hconv_scaled : Ak_prev * dot gk (tr.y k.castSucc - tr.x k) ≤
          Ak_prev * (empPsi tr.γ tr.S_tilde (tr.y k.castSucc) - empPsi tr.γ tr.S_tilde (tr.x k)) :=
        mul_le_mul_of_nonneg_left (by linarith) hAk_prev_nn
      have hdist1 : αk * (dot gtilde (tr.z k.castSucc - u) - dot (tr.ξ k) (tr.z k.castSucc - u)) =
          αk * dot gtilde (tr.z k.castSucc - u) - αk * dot (tr.ξ k) (tr.z k.castSucc - u) := by ring
      have hdist2 : Ak * (empPsi tr.γ tr.S_tilde (tr.x k) - empPsi tr.γ tr.S_tilde (tr.y k.succ)) +
          Ak_prev * (empPsi tr.γ tr.S_tilde (tr.y k.castSucc) - empPsi tr.γ tr.S_tilde (tr.x k)) =
          (Ak - Ak_prev) * empPsi tr.γ tr.S_tilde (tr.x k) +
          Ak_prev * empPsi tr.γ tr.S_tilde (tr.y k.castSucc) -
          Ak * empPsi tr.γ tr.S_tilde (tr.y k.succ) := by ring
      rw [hdot_lc, hgk_split, hdist1]
      linarith
    -- Pointwise primal-dual lower bound: ⟨g_k, x_{k+1} - u⟩ ≥ Ψ_γ(x_{k+1}) - γ Z_k + ⟨u, p_k⟩
    have hlower : empPsi tr.γ tr.S_tilde (tr.x k) - tr.γ * Zk k + dot u (pk k) ≤
        dot gk (tr.x k - u) := by
      have hgk_exp : dot gk (tr.x k - u) =
          (∑ i : Fin n, qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) *
            (tr.γ - dot (tr.x k) (tr.S_tilde i))) / (n : ℝ) -
          (∑ i : Fin n, qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) *
            (tr.γ - dot u (tr.S_tilde i))) / (n : ℝ) := by
        dsimp [gk, gradEmpPsi]
        rw [dot_smul_left, dot_sum_left, ← sub_div, ← Finset.sum_sub_distrib]
        have hterm : ∀ i : Fin n,
            dot (qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) • tr.S_tilde i) (tr.x k - u) =
              -(qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) * (tr.γ - dot (tr.x k) (tr.S_tilde i)) -
                qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) * (tr.γ - dot u (tr.S_tilde i))) := by
          intro i
          rw [dot_smul_left, dot_comm (tr.S_tilde i), dot_sub_left]
          ring
        simp_rw [hterm, Finset.sum_neg_distrib]
        ring
      have hterm1 : empPsi tr.γ tr.S_tilde (tr.x k) ≤
          (∑ i : Fin n, qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) *
            (tr.γ - dot (tr.x k) (tr.S_tilde i))) / (n : ℝ) := by
        unfold empPsi
        apply div_le_div_of_nonneg_right _ hn_pos.le
        exact Finset.sum_le_sum fun i _ => pd_pointwise_ge hγ (dot (tr.x k) (tr.S_tilde i))
      have hterm2 : (∑ i : Fin n, qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) *
            (tr.γ - dot u (tr.S_tilde i))) / (n : ℝ) = tr.γ * Zk k - dot u (pk k) := by
        dsimp [Zk, pk]
        rw [dot_smul_right, dot_sum_right]
        have hsplit_sum :
            ∑ i : Fin n, qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) *
              (tr.γ - dot u (tr.S_tilde i)) =
            tr.γ * (∑ i : Fin n, qGamma tr.γ (dot (tr.x k) (tr.S_tilde i))) -
              ∑ i : Fin n, dot u (qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) • tr.S_tilde i) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dot_smul_right]; ring
        rw [hsplit_sum, sub_div]
        ring
      linarith
    have hlower_scaled := mul_le_mul_of_nonneg_left hlower hαk_pos.le
    have hα_eq : αk = Ak - Ak_prev := (bigALC_sub_prev tr.γ k.val).symm
    have hα_psi : αk * empPsi tr.γ tr.S_tilde (tr.x k) =
        (Ak - Ak_prev) * empPsi tr.γ tr.S_tilde (tr.x k) := by rw [hα_eq]
    linarith
  -- Now telescope `honestep` over k = 0, …, K - 1!
  have htelescope : ∀ (u : Fin D → ℝ), l2Norm u ≤ 1 →
      empPsi tr.γ tr.S_tilde (tr.y (Fin.last K)) - tr.γ * Z + dot u p ≤ rAGD tr := by
    intro u hu
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin K) _ => honestep u hu k
    -- Telescope ∑ (A_k Ψ(y_{k+1}) - A_{k-1} Ψ(y_k)) = A_last Ψ(y_K)
    have htele_psi : ∀ m (hm : m ≤ K),
        ∑ k : Fin m, (bigALC tr.γ k.val * empPsi tr.γ tr.S_tilde (tr.y ⟨k.val + 1, by omega⟩) -
          bigALCPrev tr.γ k.val * empPsi tr.γ tr.S_tilde (tr.y ⟨k.val, by omega⟩)) =
        bigALCPrev tr.γ m * empPsi tr.γ tr.S_tilde (tr.y ⟨m, by omega⟩) := by
      intro m
      induction m with
      | zero => intro _; simp [bigALCPrev_zero]
      | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega), bigALCPrev_succ]
        ring
    have htele_z : ∀ m (hm : m ≤ K),
        ∑ k : Fin m, ((1 / 2 : ℝ) * normSq (tr.z ⟨k.val, by omega⟩ - u) -
          (1 / 2 : ℝ) * normSq (tr.z ⟨k.val + 1, by omega⟩ - u)) =
        (1 / 2 : ℝ) * normSq (tr.z 0 - u) - (1 / 2 : ℝ) * normSq (tr.z ⟨m, by omega⟩ - u) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        ring
    have hZ_sum : ∑ k : Fin K, alphaLC tr.γ k.val * Zk k = A_last * Z := by
      dsimp [Z, Zk, empDualMass, localDualWeight, alphaLC]
      simp only [tr.hK.ne', ↓reduceIte]
      have h1 : ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) * tr.γ / 4 *
          ((∑ i : Fin n, qGamma tr.γ (dot (tr.x k) (tr.S_tilde i))) / (n : ℝ)) =
          (tr.γ / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ k : Fin K,
            (((k : ℕ) : ℝ) + 1) * qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h2 : A_last * ((∑ i : Fin n, 2 / ((K : ℝ) * ((K : ℝ) + 1)) *
          ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) * qGamma tr.γ (dot (tr.x k) (tr.S_tilde i))) / (n : ℝ)) =
          (tr.γ / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ k : Fin K,
            (((k : ℕ) : ℝ) + 1) * qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) := by
        rw [hAlast_def, ← Finset.mul_sum]
        have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hK_pos.ne', hK1, hn_pos.ne']
        ring
      rw [h1, h2]
    have hp_sum : ∑ k : Fin K, alphaLC tr.γ k.val * dot u (pk k) = A_last * dot u p := by
      dsimp [p, pk, empDualVec, localDualWeight, alphaLC]
      simp only [tr.hK.ne', ↓reduceIte]
      rw [dot_smul_right, dot_sum_right]
      have h1 : ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) * tr.γ / 4 *
          dot u ((1 / (n : ℝ)) • ∑ i : Fin n, qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) • tr.S_tilde i) =
          (tr.γ / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ k : Fin K,
            (((k : ℕ) : ℝ) + 1) * qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) * dot u (tr.S_tilde i) := by
        simp_rw [dot_smul_right, dot_sum_right, dot_smul_right]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h2 : A_last * ((1 / (n : ℝ)) * ∑ i : Fin n,
          dot u ((2 / ((K : ℝ) * ((K : ℝ) + 1)) *
            ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) * qGamma tr.γ (dot (tr.x k) (tr.S_tilde i))) • tr.S_tilde i)) =
          (tr.γ / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ k : Fin K,
            (((k : ℕ) : ℝ) + 1) * qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) * dot u (tr.S_tilde i) := by
        have hinner : ∀ i : Fin n,
            dot u ((2 / ((K : ℝ) * ((K : ℝ) + 1)) *
              ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) * qGamma tr.γ (dot (tr.x k) (tr.S_tilde i))) • tr.S_tilde i) =
            (2 / ((K : ℝ) * ((K : ℝ) + 1))) * ∑ k : Fin K,
              (((k : ℕ) : ℝ) + 1) * qGamma tr.γ (dot (tr.x k) (tr.S_tilde i)) * dot u (tr.S_tilde i) := by
          intro i
          rw [dot_smul_right, mul_assoc, Finset.sum_mul]
        simp_rw [hinner]
        rw [← Finset.mul_sum, hAlast_def]
        have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hK_pos.ne', hK1, hn_pos.ne']
        ring
      rw [h1, h2]
    -- Rewrite LHS and RHS sums
    have hLHS : ∑ k : Fin K, (bigALC tr.γ k.val * empPsi tr.γ tr.S_tilde (tr.y k.succ) -
        bigALCPrev tr.γ k.val * empPsi tr.γ tr.S_tilde (tr.y k.castSucc) -
        alphaLC tr.γ k.val * tr.γ * Zk k + alphaLC tr.γ k.val * dot u (pk k)) =
        A_last * (empPsi tr.γ tr.S_tilde (tr.y (Fin.last K)) - tr.γ * Z + dot u p) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have htele1 : ∑ k : Fin K, (bigALC tr.γ k.val * empPsi tr.γ tr.S_tilde (tr.y k.succ) -
          bigALCPrev tr.γ k.val * empPsi tr.γ tr.S_tilde (tr.y k.castSucc)) =
          A_last * empPsi tr.γ tr.S_tilde (tr.y (Fin.last K)) := by
        have hA_K : bigALCPrev tr.γ K = A_last := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero tr.hK.ne'
          simp [bigALCPrev, A_last]
        have h := htele_psi K le_rfl
        rw [hA_K] at h
        exact h
      have hZ2 : ∑ k : Fin K, alphaLC tr.γ k.val * tr.γ * Zk k = tr.γ * (A_last * Z) := by
        rw [← hZ_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [htele1, hZ2, hp_sum]
      ring
    have hRHS : ∑ k : Fin K, ((1 / 2) * normSq (tr.z k.castSucc - u) -
        (1 / 2) * normSq (tr.z k.succ - u) +
        (tr.γ * bigALC tr.γ k.val / 2) * normSq (tr.ξ k) -
        alphaLC tr.γ k.val * dot (tr.ξ k) (tr.z k.castSucc - u)) ≤
        1 / 2 + (tr.γ / 2) * (∑ k : Fin K, bigALC tr.γ k.val * normSq (tr.ξ k)) +
        dot (∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k) u -
        ∑ k : Fin K, alphaLC tr.γ k.val * dot (tr.ξ k) (tr.z k.castSucc) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have htele2 : ∑ k : Fin K, ((1 / 2 : ℝ) * normSq (tr.z k.castSucc - u) -
          (1 / 2 : ℝ) * normSq (tr.z k.succ - u)) ≤ 1 / 2 := by
        have heq_t : ∑ k : Fin K, ((1 / 2 : ℝ) * normSq (tr.z k.castSucc - u) -
            (1 / 2 : ℝ) * normSq (tr.z k.succ - u)) =
            (1 / 2 : ℝ) * normSq (tr.z 0 - u) - (1 / 2 : ℝ) * normSq (tr.z (Fin.last K) - u) :=
          htele_z K le_rfl
        rw [heq_t, tr.hz0, zero_sub, normSq_neg]
        have hu2 : normSq u ≤ 1 := by nlinarith [l2Norm_sq u, l2Norm_nonneg u]
        have hnn : 0 ≤ normSq (tr.z (Fin.last K) - u) := normSq_nonneg _
        linarith
      have hquad_eq : ∑ k : Fin K, (tr.γ * bigALC tr.γ k.val / 2) * normSq (tr.ξ k) =
          (tr.γ / 2) * ∑ k : Fin K, bigALC tr.γ k.val * normSq (tr.ξ k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      have hlin_eq : ∑ k : Fin K, alphaLC tr.γ k.val * dot (tr.ξ k) (tr.z k.castSucc - u) =
          (∑ k : Fin K, alphaLC tr.γ k.val * dot (tr.ξ k) (tr.z k.castSucc)) -
          dot (∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k) u := by
        rw [dot_sum_left, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by
          rw [dot_sub_right, dot_smul_left]; ring
      linarith
    have hcomb : A_last * (empPsi tr.γ tr.S_tilde (tr.y (Fin.last K)) - tr.γ * Z + dot u p) ≤
        A_last * rAGD tr := by
      have h1 := hLHS ▸ (hsum_le.trans hRHS)
      have hdot_u : dot (∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k) u ≤
          A_last * l2Norm ((1 / A_last) • ∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k) := by
        rw [l2Norm_smul, abs_of_pos (one_div_pos.mpr hAlast_pos)]
        have hcancel : A_last * ((1 / A_last) * l2Norm (∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k)) =
            l2Norm (∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k) := by
          field_simp [hAlast_pos.ne']
        rw [hcancel]
        calc dot (∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k) u
            ≤ l2Norm (∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k) * l2Norm u := dot_le_l2Norm_mul _ _
          _ ≤ l2Norm (∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k) * 1 :=
              mul_le_mul_of_nonneg_left hu (l2Norm_nonneg _)
          _ = l2Norm (∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k) := mul_one _
      have hmart : -(∑ k : Fin K, alphaLC tr.γ k.val * dot (tr.ξ k) (tr.z k.castSucc)) ≤
          A_last * |(1 / A_last) * ∑ k : Fin K, alphaLC tr.γ k.val * dot (tr.ξ k) (tr.z k.castSucc)| := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hAlast_pos)]
        have hcancel : A_last * ((1 / A_last) *
            |∑ k : Fin K, alphaLC tr.γ k.val * dot (tr.ξ k) (tr.z k.castSucc)|) =
            |∑ k : Fin K, alphaLC tr.γ k.val * dot (tr.ξ k) (tr.z k.castSucc)| := by
          field_simp [hAlast_pos.ne']
        rw [hcancel]
        exact neg_le_abs _
      have hAlast_terms : A_last * rAGD tr =
          1 / 2 + (tr.γ / 2) * (∑ k : Fin K, bigALC tr.γ k.val * normSq (tr.ξ k)) +
          A_last * l2Norm ((1 / A_last) • ∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k) +
          A_last * |(1 / A_last) * ∑ k : Fin K, alphaLC tr.γ k.val * dot (tr.ξ k) (tr.z k.castSucc)| := by
        unfold rAGD
        change A_last * (4 / (tr.γ * (K : ℝ) * ((K : ℝ) + 1)) +
          tr.γ / (2 * A_last) * (∑ k : Fin K, bigALC tr.γ k.val * normSq (tr.ξ k)) +
          l2Norm ((1 / A_last) • ∑ k : Fin K, alphaLC tr.γ k.val • tr.ξ k) +
          |(1 / A_last) * ∑ k : Fin K, alphaLC tr.γ k.val * dot (tr.ξ k) (tr.z k.castSucc)|) = _
        have h1' : A_last * (4 / (tr.γ * (K : ℝ) * ((K : ℝ) + 1))) = 1 / 2 := by
          rw [hAlast_def]; field_simp [hγ.ne', hK_pos.ne', (by positivity : (K : ℝ) + 1 ≠ 0)]; ring
        have h2' : A_last * (tr.γ / (2 * A_last)) = tr.γ / 2 := by
          field_simp [hAlast_pos.ne']
        linear_combination h1' + (∑ k : Fin K, bigALC tr.γ k.val * normSq (tr.ξ k)) * h2'
      linarith
    exact le_of_mul_le_mul_left hcomb hAlast_pos
  -- Choose u = p / ‖p‖₂ (or u = 0 if p = 0)
  by_cases hp0 : l2Norm p = 0
  · have h := htelescope 0 (by simp [l2Norm, normSq])
    rw [dot_zero_left] at h
    linarith
  · have hp_pos : 0 < l2Norm p := lt_of_le_of_ne (l2Norm_nonneg p) (Ne.symm hp0)
    have hu_norm : l2Norm ((l2Norm p)⁻¹ • p) ≤ 1 := by
      rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']
    have h := htelescope ((l2Norm p)⁻¹ • p) hu_norm
    have hdot_p : dot ((l2Norm p)⁻¹ • p) p = l2Norm p := by
      rw [dot_smul_left, dot_self, ← l2Norm_sq]
      field_simp [hp_pos.ne']
    rw [hdot_p] at h
    linarith

/-! ### Remark 1 (`rem:cancellation` — Exact Momentum-Noise Cancellation) -/

/-- Normalized linear-coupling weight `w_k = α_k / A_{K-1} = 2(k + 1) / (K(K + 1))`. -/
noncomputable def lcWeight (K k : ℕ) : ℝ :=
  2 * ((k : ℝ) + 1) / ((K : ℝ) * ((K : ℝ) + 1))

/-- Exact sum of squares `∑_{k=0}^{K-1} (k + 1)² = K(K + 1)(2K + 1) / 6`. -/
lemma sum_sq_fin_succ (K : ℕ) :
    ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) ^ 2 =
      (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- **Remark 1 (Exact Momentum-Noise Cancellation, `rem:cancellation`)**:
for every `K ≥ 1`, `n ≥ 1`, `ρ₁ > 0`:
1. `∑_{k=0}^{K-1} w_k² = 2(2K + 1) / (3 K (K + 1)) ≤ 4 / (3 K)`;
2. With `σ_g² = 2K / (n² ρ₁)`, the normalized noise variance cancels `K` identically:
   `σ_avg² = σ_g² ∑ w_k² ≤ 8 / (3 n² ρ₁)`. -/
theorem remark1_momentum_noise_cancellation {K n : ℕ} (hK : 0 < K) (hn : 0 < n)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) :
    (∑ k : Fin K, (lcWeight K k.val) ^ 2 =
      2 * (2 * (K : ℝ) + 1) / (3 * (K : ℝ) * ((K : ℝ) + 1))) ∧
    (∑ k : Fin K, (lcWeight K k.val) ^ 2 ≤ 4 / (3 * (K : ℝ))) ∧
    ((2 * (K : ℝ) / ((n : ℝ) ^ 2 * ρ₁)) * (∑ k : Fin K, (lcWeight K k.val) ^ 2) ≤
      8 / (3 * (n : ℝ) ^ 2 * ρ₁)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : ∑ k : Fin K, (lcWeight K k.val) ^ 2 =
      2 * (2 * (K : ℝ) + 1) / (3 * (K : ℝ) * ((K : ℝ) + 1)) := by
    unfold lcWeight
    have hpull : ∑ k : Fin K, (2 * (((k : ℕ) : ℝ) + 1) / ((K : ℝ) * ((K : ℝ) + 1))) ^ 2 =
        (4 / ((K : ℝ) * ((K : ℝ) + 1)) ^ 2) * ∑ k : Fin K, (((k : ℕ) : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [div_pow]; ring
    rw [hpull, sum_sq_fin_succ]
    field_simp [hK_pos.ne', hK1_pos.ne']
    ring
  have hle : ∑ k : Fin K, (lcWeight K k.val) ^ 2 ≤ 4 / (3 * (K : ℝ)) := by
    rw [hsum, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hcancel : (2 * (K : ℝ) / ((n : ℝ) ^ 2 * ρ₁)) * (∑ k : Fin K, (lcWeight K k.val) ^ 2) ≤
      8 / (3 * (n : ℝ) ^ 2 * ρ₁) := by
    calc (2 * (K : ℝ) / ((n : ℝ) ^ 2 * ρ₁)) * (∑ k : Fin K, (lcWeight K k.val) ^ 2)
        ≤ (2 * (K : ℝ) / ((n : ℝ) ^ 2 * ρ₁)) * (4 / (3 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 8 / (3 * (n : ℝ) ^ 2 * ρ₁) := by
          field_simp [hK_pos.ne', hn_pos.ne', hρ₁.ne']
          ring
  exact ⟨hsum, hle, hcancel⟩

/-! ### Spectral Matrix Algebra, Unconditional Well-Conditioning, and Lemma 3 (`lem:growth`) -/

/-- Loewner order on `D × D` real matrices: `A ⪯ B` iff `vᵀ A v ≤ vᵀ B v` for all `v ∈ ℝ^D`. -/
def MatLe {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  ∀ v : Fin D → ℝ, dot v (A.mulVec v) ≤ dot v (B.mulVec v)

/-- Operator-norm upper bound `‖A‖_op ≤ c`: `‖A v‖₂ ≤ c ‖v‖₂` for all `v ∈ ℝ^D`. -/
def OpNormLe {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (c : ℝ) : Prop :=
  ∀ v : Fin D → ℝ, l2Norm (A.mulVec v) ≤ c * l2Norm v

lemma dot_mulVec_eq_star_dotProduct {D : ℕ} (u v : Fin D → ℝ) :
    dot u v = dotProduct u v := rfl

lemma dot_mulVec_transpose {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (u v : Fin D → ℝ) :
    dot u (A.mulVec v) = dot (A.transpose.mulVec u) v := by
  unfold dot Matrix.mulVec dotProduct
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Operator norm bound implies two-sided Loewner bound `-c I ⪯ A ⪯ c I`. -/
lemma opNormLe_abs_quad {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} {c : ℝ}
    (h : OpNormLe A c) (v : Fin D → ℝ) :
    |dot v (A.mulVec v)| ≤ c * normSq v := by
  calc |dot v (A.mulVec v)|
      ≤ l2Norm v * l2Norm (A.mulVec v) := abs_dot_le_l2Norm_mul v (A.mulVec v)
    _ ≤ l2Norm v * (c * l2Norm v) := mul_le_mul_of_nonneg_left (h v) (l2Norm_nonneg v)
    _ = c * (l2Norm v) ^ 2 := by ring
    _ = c * normSq v := by rw [l2Norm_sq]

/-- Spectral functional calculus `f(A) = U diag(f(λ_i)) Uᵀ` for real symmetric `A`
via Mathlib's `Matrix.IsHermitian.spectral_theorem`. -/
noncomputable def specMap {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ) *
    Matrix.diagonal (fun i => f (hA.eigenvalues i)) *
    star (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)

lemma specMap_isHermitian {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : (specMap hA f).IsHermitian := by
  unfold specMap Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
  have hdiag : (Matrix.diagonal (star fun i => f (hA.eigenvalues i))) =
      Matrix.diagonal (fun i => f (hA.eigenvalues i)) := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  rw [hdiag, Matrix.mul_assoc]

lemma specMap_mul {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian)
    (f g : ℝ → ℝ) :
    specMap hA f * specMap hA g = specMap hA (fun t => f t * g t) := by
  unfold specMap
  set U : Matrix (Fin D) (Fin D) ℝ := (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  calc (U * Matrix.diagonal (fun i => f (hA.eigenvalues i)) * star U) *
        (U * Matrix.diagonal (fun i => g (hA.eigenvalues i)) * star U)
      = U * Matrix.diagonal (fun i => f (hA.eigenvalues i)) * (star U * U) *
          Matrix.diagonal (fun i => g (hA.eigenvalues i)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => f (hA.eigenvalues i)) *
          Matrix.diagonal (fun i => g (hA.eigenvalues i))) * star U := by
        rw [hUU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => f (hA.eigenvalues i) * g (hA.eigenvalues i)) * star U := by
        rw [Matrix.diagonal_mul_diagonal]

lemma specMap_one {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) :
    specMap hA (fun _ => 1) = 1 := by
  unfold specMap
  rw [Matrix.diagonal_one, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma specMap_id {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) :
    specMap hA id = A := by
  have h := hA.spectral_theorem
  unfold specMap
  simpa [Unitary.conjStarAlgAut_apply, Function.comp] using h.symm

lemma specMap_det {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (specMap hA f).det = ∏ i : Fin D, f (hA.eigenvalues i) := by
  unfold specMap
  set U : Matrix (Fin D) (Fin D) ℝ := (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hUdet : U.det * (star U).det = 1 := by
    rw [← Matrix.det_mul, hUU, Matrix.det_one]
  calc U.det * (∏ i : Fin D, f (hA.eigenvalues i)) * (star U).det
      = (U.det * (star U).det) * (∏ i : Fin D, f (hA.eigenvalues i)) := by ring
    _ = ∏ i : Fin D, f (hA.eigenvalues i) := by rw [hUdet, one_mul]

/-- Orthogonal preservation of `normSq` by `star U` for unitary real matrix `U`. -/
lemma normSq_star_eigenvectorUnitary_mulVec {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsHermitian) (v : Fin D → ℝ) :
    normSq ((star (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)).mulVec v) = normSq v := by
  set U : Matrix (Fin D) (Fin D) ℝ := (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hT : (star U).transpose = U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose]
  rw [← dot_self, dot_mulVec_transpose, hT, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec, dot_self]

/-- Exact diagonalized quadratic form `vᵀ f(A) v = ∑_i f(λ_i) ((Uᵀ v)_i)²`. -/
lemma specMap_quadForm {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (v : Fin D → ℝ) :
    dot v ((specMap hA f).mulVec v) =
      ∑ i : Fin D, f (hA.eigenvalues i) *
        ((star (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)).mulVec v i) ^ 2 := by
  unfold specMap
  set U : Matrix (Fin D) (Fin D) ℝ := (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)
  have hUT : U.transpose = star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_transpose, hUT,
      ← Matrix.mulVec_mulVec]
  let w : Fin D → ℝ := (star U).mulVec v
  change dot w ((Matrix.diagonal (fun i => f (hA.eigenvalues i))).mulVec w) = _
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mulVec_diagonal]
  ring

/-- Eigenvalues of a symmetric matrix lie in `[a, b]` iff `a ‖v‖² ≤ vᵀ A v ≤ b ‖v‖²`. -/
lemma specMap_eigenvalue_ge_of_loewner {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian)
    {c : ℝ} (hloew : ∀ v : Fin D → ℝ, c * normSq v ≤ dot v (A.mulVec v)) (i : Fin D) :
    c ≤ hA.eigenvalues i := by
  let U : Matrix (Fin D) (Fin D) ℝ := hA.eigenvectorUnitary
  let e_i : Fin D → ℝ := Pi.single i 1
  let v : Fin D → ℝ := U.mulVec e_i
  have hv_w : (star U).mulVec v = e_i := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, Unitary.coe_star_mul_self hA.eigenvectorUnitary,
      Matrix.one_mulVec]
  have hv_norm : normSq v = 1 := by
    rw [← normSq_star_eigenvectorUnitary_mulVec hA v, hv_w]
    unfold normSq e_i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hv_quad : dot v (A.mulVec v) = hA.eigenvalues i := by
    conv_lhs => rw [← specMap_id hA]
    rw [specMap_quadForm hA id v, hv_w]
    rw [Finset.sum_eq_single i]
    · simp [e_i]
    · intro j _ hj; simp [e_i, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h := hloew v
  rw [hv_norm, hv_quad, mul_one] at h
  exact h

/-- Product of reals all `≥ 1` is `≥ 1`. -/
lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hih : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- **Exact Loewner Determinant Monotonicity**:
if `A, B` are real symmetric, `A ≻ 0` (all eigenvalues `> 0`), and `A ⪯ B`, then `det(A) ≤ det(B)`. -/
theorem det_le_det_of_loewner {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_pos : ∀ i, 0 < hA.eigenvalues i) (hle : MatLe A B) :
    A.det ≤ B.det := by
  let S : Matrix (Fin D) (Fin D) ℝ := specMap hA (fun t => (Real.sqrt t)⁻¹)
  have hS_herm : S.IsHermitian := specMap_isHermitian hA _
  have hS_T : S.transpose = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS_herm
  have hSAS : S * A * S = 1 := by
    conv_lhs => rw [← specMap_id hA]
    dsimp [S]
    rw [specMap_mul, specMap_mul]
    have hfun : (fun t => (Real.sqrt t)⁻¹ * id t * (Real.sqrt t)⁻¹) =
        fun t => if 0 < t then (1 : ℝ) else 0 := by
      funext t
      by_cases ht : 0 < t
      · simp only [ht, ↓reduceIte, id]
        have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        field_simp [hs]
        exact (Real.sq_sqrt ht.le).symm
      · push Not at ht
        simp [ht, Real.sqrt_eq_zero_of_nonpos ht]
    have hdiag_eq : specMap hA (fun t => (Real.sqrt t)⁻¹ * id t * (Real.sqrt t)⁻¹) =
        specMap hA (fun _ => 1) := by
      unfold specMap
      congr 2
      congr 1
      funext i
      have hi := hA_pos i
      have hs : Real.sqrt (hA.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
      simp only [id]
      field_simp [hs]
      exact (Real.sq_sqrt hi.le).symm
    rw [hdiag_eq, specMap_one]
  let C : Matrix (Fin D) (Fin D) ℝ := S * B * S
  have hC_herm : C.IsHermitian := by
    dsimp [C]; unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS_herm.eq, hB.eq, Matrix.mul_assoc]
  have hC_ge_one : ∀ v : Fin D → ℝ, 1 * normSq v ≤ dot v (C.mulVec v) := by
    intro v
    have hSv_quad : dot v (C.mulVec v) = dot (S.mulVec v) (B.mulVec (S.mulVec v)) := by
      dsimp [C]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_transpose, hS_T,
          ← Matrix.mulVec_mulVec]
    have h1_quad : dot (S.mulVec v) (A.mulVec (S.mulVec v)) = normSq v := by
      calc dot (S.mulVec v) (A.mulVec (S.mulVec v))
          = dot v ((S * A * S).mulVec v) := by
            symm
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_transpose, hS_T,
                ← Matrix.mulVec_mulVec]
        _ = dot v ((1 : Matrix (Fin D) (Fin D) ℝ).mulVec v) := by rw [hSAS]
        _ = normSq v := by rw [Matrix.one_mulVec, dot_self]
    rw [hSv_quad, one_mul, ← h1_quad]
    exact hle (S.mulVec v)
  have hC_det_ge1 : 1 ≤ C.det := by
    rw [hC_herm.det_eq_prod_eigenvalues]
    exact one_le_prod_real Finset.univ _ fun i _ => specMap_eigenvalue_ge_of_loewner hC_herm hC_ge_one i
  have hA_det_pos : 0 < A.det := by
    rw [hA.det_eq_prod_eigenvalues]
    exact Finset.prod_pos fun i _ => hA_pos i
  have hS_det_sq : S.det * S.det * A.det = 1 := by
    have h := congrArg Matrix.det hSAS
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
    linarith
  have hC_det : C.det = S.det * S.det * B.det := by
    dsimp [C]; rw [Matrix.det_mul, Matrix.det_mul]; ring
  nlinarith

/-- Elementary DVZ20 trace-to-determinant inequality:
for `x_i ≥ 0`, `1 + ∑_i x_i ≤ ∏_i (1 + x_i)`. -/
lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hxs : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- **Unconditional Well-Conditioning of Eigenvalue-Clipped Spectral Rescaling (Algorithm 1 line 18)**:
for EVERY real symmetric matrix `H` (even from non-realizable/adversarial data!),
define `L_r := specMap hH (fun t => √(1 + 3 clip_{[0,2]}(t)))` and
`L_r⁻¹ := specMap hH (fun t => (√(1 + 3 clip_{[0,2]}(t)))⁻¹)`. Then unconditionally:
1. `L_r * L_r⁻¹ = 1` and `L_r⁻¹ * L_r = 1` (nonsingular);
2. `(1 / 7) ‖v‖₂² ≤ ‖L_r⁻¹ v‖₂² ≤ ‖v‖₂²` (i.e. `(1/√7) I_D ⪯ L_r⁻¹ ⪯ I_D`);
3. `1 ≤ det(L_r)`. -/
theorem unconditional_rescaling_conditioning {D : ℕ} {H : Matrix (Fin D) (Fin D) ℝ}
    (hH : H.IsHermitian) :
    let L := specMap hH (fun t => Real.sqrt (1 + 3 * clip 0 2 t))
    let Linv := specMap hH (fun t => (Real.sqrt (1 + 3 * clip 0 2 t))⁻¹)
    L * Linv = 1 ∧ Linv * L = 1 ∧ 1 ≤ L.det ∧
      ∀ v : Fin D → ℝ, (1 / 7 : ℝ) * normSq v ≤ normSq (Linv.mulVec v) ∧
        normSq (Linv.mulVec v) ≤ normSq v := by
  intro L Linv
  have hclip_pos : ∀ t : ℝ, 1 ≤ 1 + 3 * clip 0 2 t ∧ 1 + 3 * clip 0 2 t ≤ 7 := fun t => by
    have h0 := clip_ge_left (z := t) (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := clip_le_right 0 2 t
    constructor <;> linarith
  have hmul1 : L * Linv = 1 := by
    dsimp [L, Linv]; rw [specMap_mul]
    have h1 : specMap hH (fun t => Real.sqrt (1 + 3 * clip 0 2 t) *
        (Real.sqrt (1 + 3 * clip 0 2 t))⁻¹) = specMap hH (fun _ => 1) := by
      unfold specMap; congr 2; congr 1; funext i
      have hpos : 0 < Real.sqrt (1 + 3 * clip 0 2 (hH.eigenvalues i)) :=
        Real.sqrt_pos.mpr (by linarith [(hclip_pos (hH.eigenvalues i)).1])
      exact mul_inv_cancel₀ hpos.ne'
    rw [h1, specMap_one]
  have hmul2 : Linv * L = 1 := by
    dsimp [L, Linv]; rw [specMap_mul]
    have h1 : specMap hH (fun t => (Real.sqrt (1 + 3 * clip 0 2 t))⁻¹ *
        Real.sqrt (1 + 3 * clip 0 2 t)) = specMap hH (fun _ => 1) := by
      unfold specMap; congr 2; congr 1; funext i
      have hpos : 0 < Real.sqrt (1 + 3 * clip 0 2 (hH.eigenvalues i)) :=
        Real.sqrt_pos.mpr (by linarith [(hclip_pos (hH.eigenvalues i)).1])
      exact inv_mul_cancel₀ hpos.ne'
    rw [h1, specMap_one]
  have hdet : 1 ≤ L.det := by
    dsimp [L]; rw [specMap_det]
    refine one_le_prod_real Finset.univ _ fun i _ => ?_
    exact Real.one_le_sqrt.mpr (hclip_pos (hH.eigenvalues i)).1
  refine ⟨hmul1, hmul2, hdet, fun v => ?_⟩
  have hLinv_T : Linv.transpose = Linv := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      specMap_isHermitian hH (fun t => (Real.sqrt (1 + 3 * clip 0 2 t))⁻¹)
  have hnorm_eq : normSq (Linv.mulVec v) =
      ∑ i : Fin D, (1 + 3 * clip 0 2 (hH.eigenvalues i))⁻¹ *
        ((star (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)).mulVec v i) ^ 2 := by
    rw [← dot_self, dot_mulVec_transpose, hLinv_T, Matrix.mulVec_mulVec]
    dsimp only [Linv]
    rw [specMap_mul, dot_comm, specMap_quadForm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : 0 ≤ 1 + 3 * clip 0 2 (hH.eigenvalues i) := by linarith [(hclip_pos (hH.eigenvalues i)).1]
    have hinv : (Real.sqrt (1 + 3 * clip 0 2 (hH.eigenvalues i)))⁻¹ *
        (Real.sqrt (1 + 3 * clip 0 2 (hH.eigenvalues i)))⁻¹ =
        (1 + 3 * clip 0 2 (hH.eigenvalues i))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h1]
    rw [hinv]
  have hsum_w : ∑ i : Fin D,
      ((star (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)).mulVec v i) ^ 2 = normSq v :=
    normSq_star_eigenvectorUnitary_mulVec hH v
  rw [hnorm_eq]
  constructor
  · rw [← hsum_w, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hc := hclip_pos (hH.eigenvalues i)
    have hinv : (1 / 7 : ℝ) ≤ (1 + 3 * clip 0 2 (hH.eigenvalues i))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by linarith) hc.2
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  · rw [← hsum_w]
    refine Finset.sum_le_sum fun i _ => ?_
    have hc := hclip_pos (hH.eigenvalues i)
    have hinv : (1 + 3 * clip 0 2 (hH.eigenvalues i))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hc.1
    nlinarith [sq_nonneg ((star (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)).mulVec v i)]

/-- Elementary numerical bound: `1.35 < 1.374 < 2 / exp (3 / 8)` and
`(1 + 3 / (4 D))^(D / 2) ≤ exp (3 / 8)` for every `D ≥ 1`. -/
theorem volume_growth_constant_bounds {D : ℕ} (hD : 1 ≤ D) :
    (1 + 3 / (4 * (D : ℝ))) ^ ((D : ℝ) / 2) ≤ Real.exp (3 / 8) ∧
      (1.374 : ℝ) < 2 / Real.exp (3 / 8) ∧
      (1.35 : ℝ) < 1.374 := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hpow : (1 + 3 / (4 * (D : ℝ))) ^ ((D : ℝ) / 2) ≤ Real.exp (3 / 8) := by
    have h1 : 1 + 3 / (4 * (D : ℝ)) ≤ Real.exp (3 / (4 * (D : ℝ))) := by
      have := Real.add_one_le_exp (3 / (4 * (D : ℝ)))
      linarith
    have h2 : (1 + 3 / (4 * (D : ℝ))) ^ ((D : ℝ) / 2) ≤
        (Real.exp (3 / (4 * (D : ℝ)))) ^ ((D : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.exp_mul] at h2
    have hexp : 3 / (4 * (D : ℝ)) * ((D : ℝ) / 2) = 3 / 8 := by field_simp [hD_pos.ne']; ring
    rwa [hexp] at h2
  have hexp_lt : Real.exp (3 / 8 : ℝ) < 1.4555 := by
    have hb := Real.exp_bound (x := (3 / 8 : ℝ)) (n := 4)
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    linarith [(abs_le.mp hb).2]
  have hdiv : (1.374 : ℝ) < 2 / Real.exp (3 / 8) := by
    rw [lt_div_iff₀ (Real.exp_pos _)]
    nlinarith
  exact ⟨hpow, hdiv, by norm_num⟩

lemma smul_mat_mulVec {D : ℕ} (c : ℝ) (A : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℝ) :
    (c • A).mulVec v = c • (A.mulVec v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma smul_one_mulVec {D : ℕ} (c : ℝ) (v : Fin D → ℝ) :
    (c • (1 : Matrix (Fin D) (Fin D) ℝ)).mulVec v = c • v := by
  rw [smul_mat_mulVec, Matrix.one_mulVec]

/-- **Lemma 3 (Multi-Rank Spectral Cone Volume Growth, `lem:growth`, Eq. (9) of `prob06_book.tex`)**:
On a realizable dataset `S` with nonsingular public basis `B_r` and round-`r` noise hypotheses
(i)–(iv) from Lemma 3 (`γ = 1/(8D)`, `τ = 1/(16D)`, `ξ = α_emp γ / 8`, `D ≥ 2`, `α_emp ∈ (0, 1/8]`):
1. **Halting case (`H̃ ≤ (3/4) α_emp`)**: `w_out = B_r y_K ≠ 0` and `err̂_S(w_out) < α_emp`.
2. **Non-halting case (`H̃ > (3/4) α_emp`)**:
   - `Z̃ > (5/32) α_emp > (1/8) α_emp` (does not abort),
   - `0 ⪯ M ⪯ M̃ + τ I_D ⪯ M + 2 τ I_D ⪯ 2 I_D` (clipping to `[0, 2]` is inactive!),
   - `det(L_r) ≥ 2` and `∀ u* ∈ K_r ∩ 𝕊^{D-1}, ‖L_r u*‖₂² < 1 + 3/(4D)`,
   - Exact `D`-dimensional Lebesgue volume expansion on `EuclideanSpace ℝ (Fin D)`:
     `vol(K_{r+1} ∩ B₂(0, 1)) ≥ (2 / e^{3/8}) · vol(K_r ∩ B₂(0, 1)) ≥ 1.35 · vol(K_r ∩ B₂(0, 1))`! -/
theorem lemma3_cone_volume_growth {D n K : ℕ} (hD : 2 ≤ D) (hn : 0 < n) (_hK : 0 < K)
    {α_emp : ℝ} (hα0 : 0 < α_emp) (hα1 : α_emp ≤ 1 / 8)
    (S : Fin n → Fin D → ℝ) (hS_nz : ∀ i, S i ≠ 0)
    (B_r : Matrix (Fin D) (Fin D) ℝ) (hB_inv : IsUnit B_r.det)
    (tr : LCTrajectory D n K)
    (hγ_eq : tr.γ = 1 / (8 * (D : ℝ)))
    (hS_eq : tr.S_tilde = precondDataset B_r S)
    (ν_L ν_Z : ℝ) (E : Matrix (Fin D) (Fin D) ℝ) (hE_herm : E.IsHermitian)
    -- Noise bounds (i)-(iv) of Lemma 3
    (h_i : rAGD tr ≤ α_emp * tr.γ / 8)
    (h_ii : |ν_L| ≤ α_emp / 8)
    (h_iii : |ν_Z| ≤ 5 * α_emp / (1536 * (D : ℝ)))
    (h_iv : OpNormLe E (5 * α_emp / (1024 * (D : ℝ)))) :
    let yK := tr.y (Fin.last K)
    let H_tilde := empH tr.γ tr.S_tilde yK + ν_L
    let Z := empDualMass tr.γ tr.x tr.S_tilde
    let Z_tilde := Z + ν_Z
    let S_M := empSecondMomentMat tr.γ tr.x tr.S_tilde
    let M_tilde := (1 / Z_tilde) • (S_M + E)
    let τ : ℝ := 1 / (16 * (D : ℝ))
    let H_mat := M_tilde + τ • (1 : Matrix (Fin D) (Fin D) ℝ)
    let K_r : Set (Fin D → ℝ) := {u | B_r.mulVec u ∈ feasibleCone S}
    (H_tilde ≤ (3 / 4 : ℝ) * α_emp →
      B_r.mulVec yK ≠ 0 ∧ empErr S (B_r.mulVec yK) < α_emp) ∧
    (H_tilde > (3 / 4 : ℝ) * α_emp →
      (5 / 32 : ℝ) * α_emp < Z_tilde ∧ (1 / 8 : ℝ) * α_emp < Z_tilde ∧
      ∃ hH : H_mat.IsHermitian,
        let L_r := specMap hH (fun t => Real.sqrt (1 + 3 * clip 0 2 t))
        let L_inv := specMap hH (fun t => (Real.sqrt (1 + 3 * clip 0 2 t))⁻¹)
        let K_next : Set (Fin D → ℝ) := {u | (B_r * L_inv).mulVec u ∈ feasibleCone S}
        2 ≤ L_r.det ∧
        (∀ u ∈ K_r ∩ unitSphere D, normSq (L_r.mulVec u) < 1 + 3 / (4 * (D : ℝ))) ∧
        ENNReal.ofReal (2 / Real.exp (3 / 8)) * volume (toEuclid '' (K_r ∩ unitBall D)) ≤
          volume (toEuclid '' (K_next ∩ unitBall D)) ∧
        ENNReal.ofReal (1.35 : ℝ) * volume (toEuclid '' (K_r ∩ unitBall D)) ≤
          volume (toEuclid '' (K_next ∩ unitBall D))) := by
  intro yK H_tilde Z Z_tilde S_M M_tilde τ H_mat K_r
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hγ_pos : 0 < tr.γ := tr.hγ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Step 1: Unconditional nonsingularity of B_r implies v_i = B_rᵀ a_i ≠ 0 and ‖ã_i‖₂ = 1
  have hv_nz : ∀ i : Fin n, B_r.transpose.mulVec (S i) ≠ 0 := by
    intro i h0
    have hBT_unit : IsUnit B_r.transpose.det := by simpa [Matrix.det_transpose] using hB_inv
    have hSi0 : S i = 0 := by
      have hmul := congrArg (fun v => (B_r.transpose⁻¹).mulVec v) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBT_unit,
          Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
    exact hS_nz i hSi0
  have ha_unit : ∀ i : Fin n, l2Norm (tr.S_tilde i) = 1 := fun i => by
    rw [hS_eq]; exact l2Norm_normalizeVec_eq_one (hv_nz i)
  -- Sign equivalence: ⟨B_r u, a_i⟩ ≤ 0 ↔ ⟨u, ã_i⟩ ≤ 0
  have hsign_iff : ∀ (u : Fin D → ℝ) (i : Fin n),
      dot (B_r.mulVec u) (S i) ≤ 0 ↔ dot u (tr.S_tilde i) ≤ 0 := by
    intro u i
    rw [hS_eq, precondDataset, normalizeVec]
    have hne : l2Norm (B_r.transpose.mulVec (S i)) ≠ 0 :=
      mt l2Norm_eq_zero_iff.mp (hv_nz i)
    simp only [hne, ↓reduceIte]
    have hpos : 0 < (l2Norm (B_r.transpose.mulVec (S i)))⁻¹ :=
      inv_pos.mpr (lt_of_le_of_ne (l2Norm_nonneg _) (Ne.symm hne))
    rw [dot_smul_right, dot_comm u, ← dot_mulVec_transpose, dot_comm (S i)]
    exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos hpos.le h, fun h => by nlinarith⟩
  have herr_eq : ∀ u : Fin D → ℝ, empErr S (B_r.mulVec u) = empErr tr.S_tilde u := by
    intro u; unfold empErr
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    simp [hsign_iff u i]
  constructor
  · -- Step 2: Halting case
    intro hhalt
    have hH_le : empH tr.γ tr.S_tilde yK ≤ (7 / 8 : ℝ) * α_emp := by
      have := (abs_le.mp h_ii).1
      linarith
    have herr_lt : empErr S (B_r.mulVec yK) < α_emp := by
      rw [herr_eq yK]
      have hsand := (halting_sandwich hγ_pos tr.S_tilde yK).1
      linarith
    have hyK_nz : yK ≠ 0 := by
      intro h0
      have hH0 : empH tr.γ tr.S_tilde yK = 1 := by rw [h0]; exact empH_zero hn hγ_pos tr.S_tilde
      linarith
    have hw_nz : B_r.mulVec yK ≠ 0 := by
      intro h0
      have hmul := congrArg (fun v => (B_r⁻¹).mulVec v) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_inv,
          Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hyK_nz hmul
    exact ⟨hw_nz, herr_lt⟩
  · -- Step 3: Non-halting case
    intro hnohalt
    have hH_gt : (5 / 8 : ℝ) * α_emp < empH tr.γ tr.S_tilde yK := by
      have := (abs_le.mp h_ii).2
      linarith
    have hPsi_gt : (5 / 16 : ℝ) * α_emp * tr.γ < empPsi tr.γ tr.S_tilde yK := by
      have hsand := (halting_sandwich hγ_pos tr.S_tilde yK).2
      have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le hH_gt hsand) (show 0 < tr.γ / 2 by positivity)
      have hrhs : tr.γ / 2 * (2 / tr.γ * empPsi tr.γ tr.S_tilde yK) = empPsi tr.γ tr.S_tilde yK := by
        field_simp [hγ_pos.ne']
      linarith
    set p := empDualVec tr.γ tr.x tr.S_tilde
    have hpd := lemma2_accelerated_primal_dual tr
    have hgap : (3 / 16 : ℝ) * α_emp * tr.γ < tr.γ * Z - l2Norm p := by
      dsimp [Z, p] at hpd ⊢
      linarith
    have hZ_gt : (3 / 16 : ℝ) * α_emp < Z := by
      have h1 : (3 / 16 : ℝ) * α_emp * tr.γ < tr.γ * Z := by linarith [l2Norm_nonneg p]
      nlinarith
    have hZ_pos : 0 < Z := by linarith
    have hp_over_Z : l2Norm p / Z < tr.γ := by
      rw [div_lt_iff₀ hZ_pos]
      have : 0 < (3 / 16 : ℝ) * α_emp * tr.γ := by positivity
      linarith
    have hZtilde_gt : (5 / 32 : ℝ) * α_emp < Z_tilde := by
      have hν := (abs_le.mp h_iii).1
      have h1 : 5 * α_emp / (1536 * (D : ℝ)) ≤ 5 * α_emp / (1536 * 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        linarith
      dsimp [Z_tilde]
      linarith
    have hZtilde_gt8 : (1 / 8 : ℝ) * α_emp < Z_tilde := by linarith
    have hZtilde_pos : 0 < Z_tilde := by linarith
    refine ⟨hZtilde_gt, hZtilde_gt8, ?_⟩
    -- Step 4: Spectral properties of M = (1/Z) S_M and H_mat = M_tilde + τ I
    have hSM_herm : S_M.IsHermitian := by
      unfold Matrix.IsHermitian
      ext a b
      rw [Matrix.conjTranspose_apply]
      simp only [star_trivial, S_M, empSecondMomentMat]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hH_herm : H_mat.IsHermitian := by
      dsimp [H_mat, M_tilde]
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_add, Matrix.conjTranspose_one, hSM_herm.eq, hE_herm.eq]
      simp
    refine ⟨hH_herm, ?_⟩
    set L_r := specMap hH_herm (fun t => Real.sqrt (1 + 3 * clip 0 2 t))
    set L_inv := specMap hH_herm (fun t => (Real.sqrt (1 + 3 * clip 0 2 t))⁻¹)
    set K_next : Set (Fin D → ℝ) := {u | (B_r * L_inv).mulVec u ∈ feasibleCone S}
    let M : Matrix (Fin D) (Fin D) ℝ := (1 / Z) • S_M
    have hM_herm : M.IsHermitian := by
      dsimp [M]; unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, hSM_herm.eq]; simp
    -- Quadratic form of M: vᵀ M v = (1/(nZ)) ∑_i q̄_i ⟨v, ã_i⟩² ≥ 0
    have hM_quad : ∀ v : Fin D → ℝ, dot v (M.mulVec v) =
        (∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) * (dot v (tr.S_tilde i)) ^ 2) /
          ((n : ℝ) * Z) := by
      intro v
      dsimp [M, S_M, empSecondMomentMat, dot, Matrix.mulVec, dotProduct]
      have hlhs : ∑ a : Fin D, v a * ∑ b : Fin D,
          (1 / Z) * ((∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) *
            tr.S_tilde i a * tr.S_tilde i b) / (n : ℝ)) * v b =
          (∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) *
            (∑ a : Fin D, v a * tr.S_tilde i a) * (∑ b : Fin D, v b * tr.S_tilde i b)) /
            ((n : ℝ) * Z) := by
        have hstep1 : ∀ a : Fin D, v a * ∑ b : Fin D,
            (1 / Z) * ((∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) *
              tr.S_tilde i a * tr.S_tilde i b) / (n : ℝ)) * v b =
            (∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) *
              (v a * tr.S_tilde i a) * (∑ b : Fin D, v b * tr.S_tilde i b)) / ((n : ℝ) * Z) := by
          intro a
          rw [Finset.mul_sum, Finset.sum_div]
          have hpull : ∑ b : Fin D, v a * ((1 / Z) * ((∑ i : Fin n,
              localDualWeight tr.γ tr.x (tr.S_tilde i) * tr.S_tilde i a * tr.S_tilde i b) / (n : ℝ)) * v b) =
              ∑ b : Fin D, ∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) *
                (v a * tr.S_tilde i a) * (v b * tr.S_tilde i b) / ((n : ℝ) * Z) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hpull, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
        simp_rw [hstep1]
        rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hleft : ∑ a : Fin D, localDualWeight tr.γ tr.x (tr.S_tilde i) * (v a * tr.S_tilde i a) *
            ∑ b : Fin D, v b * tr.S_tilde i b =
            ∑ a : Fin D, ∑ b : Fin D, localDualWeight tr.γ tr.x (tr.S_tilde i) *
              (v a * tr.S_tilde i a) * (v b * tr.S_tilde i b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
        have hright : localDualWeight tr.γ tr.x (tr.S_tilde i) * (∑ a : Fin D, v a * tr.S_tilde i a) *
            (∑ b : Fin D, v b * tr.S_tilde i b) =
            ∑ a : Fin D, ∑ b : Fin D, localDualWeight tr.γ tr.x (tr.S_tilde i) *
              (v a * tr.S_tilde i a) * (v b * tr.S_tilde i b) := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
        rw [hleft, hright]
      simpa [sq, mul_assoc] using hlhs
    have hM_psd : MatLe 0 M := fun v => by
      rw [Matrix.zero_mulVec, dot_zero_right, hM_quad v]
      exact div_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (localDualWeight_nonneg _ _ _) (sq_nonneg _)) (by positivity)
    have hM_tr : M.trace = 1 := by
      dsimp [M, S_M, empSecondMomentMat, Matrix.trace, Matrix.diag]
      have h1 : ∑ a : Fin D, (1 / Z) * ((∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) *
          tr.S_tilde i a * tr.S_tilde i a) / (n : ℝ)) =
          (1 / ((n : ℝ) * Z)) * ∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) *
            normSq (tr.S_tilde i) := by
        unfold normSq
        have hstep : ∑ a : Fin D, (1 / Z) * ((∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) *
            tr.S_tilde i a * tr.S_tilde i a) / (n : ℝ)) =
            ∑ a : Fin D, ∑ i : Fin n, (1 / ((n : ℝ) * Z)) *
              (localDualWeight tr.γ tr.x (tr.S_tilde i) * (tr.S_tilde i a) ^ 2) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hstep, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [h1]
      have hns : ∀ i : Fin n, normSq (tr.S_tilde i) = 1 := fun i => by
        rw [← l2Norm_sq, ha_unit i]; ring
      simp_rw [hns, mul_one]
      have hZ_def : Z = (∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i)) / (n : ℝ) := rfl
      have hsum_pos : 0 < ∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) := by
        have := hZ_pos; rw [hZ_def] at this; exact (div_pos_iff_of_pos_right hn_pos).mp this
      rw [hZ_def]
      field_simp [hn_pos.ne', hsum_pos.ne']
    have hM_le_one : MatLe M 1 := fun v => by
      rw [Matrix.one_mulVec, dot_self, hM_quad v]
      have hcs : ∀ i : Fin n, (dot v (tr.S_tilde i)) ^ 2 ≤ normSq v := fun i => by
        have h := dot_sq_le_normSq_mul v (tr.S_tilde i)
        have hns : normSq (tr.S_tilde i) = 1 := by rw [← l2Norm_sq, ha_unit i]; ring
        rwa [hns, mul_one] at h
      calc (∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) * (dot v (tr.S_tilde i)) ^ 2) /
            ((n : ℝ) * Z)
          ≤ (∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) * normSq v) / ((n : ℝ) * Z) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hcs i) (localDualWeight_nonneg _ _ _)
        _ = normSq v := by
            rw [← Finset.sum_mul]
            have hZ_def : Z = (∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i)) / (n : ℝ) := rfl
            have hsum_eq : ∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) = (n : ℝ) * Z := by
              rw [hZ_def]; field_simp [hn_pos.ne']
            rw [hsum_eq, mul_div_cancel_left₀ _ (by positivity)]
    -- Operator-norm perturbation |vᵀ (M_tilde - M) v| < τ ‖v‖²
    have hpert : ∀ v : Fin D → ℝ, |dot v ((M_tilde - M).mulVec v)| ≤
        (5 / (96 * (D : ℝ))) * normSq v := by
      intro v
      have hdecomp : M_tilde - M = (1 / Z_tilde) • E - (ν_Z / Z_tilde) • M := by
        have hZeq : Z_tilde = Z + ν_Z := rfl
        dsimp [M_tilde, M]
        ext a b
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        field_simp [hZ_pos.ne', hZtilde_pos.ne']
        rw [hZeq]
        ring
      rw [hdecomp, Matrix.sub_mulVec, dot_sub_right, Matrix.smul_mulVec, Matrix.smul_mulVec,
          dot_smul_right, dot_smul_right]
      have h1 : |(1 / Z_tilde) * dot v (E.mulVec v)| ≤
          (5 * α_emp / (1024 * (D : ℝ))) / Z_tilde * normSq v := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hZtilde_pos)]
        have hE := opNormLe_abs_quad h_iv v
        calc (1 / Z_tilde) * |dot v (E.mulVec v)|
            ≤ (1 / Z_tilde) * (5 * α_emp / (1024 * (D : ℝ)) * normSq v) :=
              mul_le_mul_of_nonneg_left hE (by positivity)
          _ = (5 * α_emp / (1024 * (D : ℝ))) / Z_tilde * normSq v := by ring
      have h2 : |(ν_Z / Z_tilde) * dot v (M.mulVec v)| ≤
          (5 * α_emp / (1536 * (D : ℝ))) / Z_tilde * normSq v := by
        rw [abs_mul, abs_div, abs_of_pos hZtilde_pos]
        have hM0 : 0 ≤ dot v (M.mulVec v) := by
          have := hM_psd v; rwa [Matrix.zero_mulVec, dot_zero_right] at this
        have hM1 : dot v (M.mulVec v) ≤ normSq v := by
          have := hM_le_one v; rwa [Matrix.one_mulVec, dot_self] at this
        rw [abs_of_nonneg hM0]
        exact mul_le_mul (div_le_div_of_nonneg_right h_iii hZtilde_pos.le) hM1 hM0 (by positivity)
      have hcoeff : (5 * α_emp / (1024 * (D : ℝ))) / Z_tilde +
          (5 * α_emp / (1536 * (D : ℝ))) / Z_tilde ≤ 5 / (96 * (D : ℝ)) := by
        have hsum : (5 * α_emp / (1024 * (D : ℝ))) / Z_tilde +
            (5 * α_emp / (1536 * (D : ℝ))) / Z_tilde =
            (25 * α_emp / (3072 * (D : ℝ))) / Z_tilde := by
          field_simp [hD_pos.ne', hZtilde_pos.ne']; ring
        rw [hsum, div_le_iff₀ hZtilde_pos]
        have hmul : (25 * α_emp / (3072 * (D : ℝ))) ≤
            (5 / (96 * (D : ℝ))) * ((5 / 32 : ℝ) * α_emp) := by
          field_simp [hD_pos.ne']; norm_num
        have hpos5 : (0 : ℝ) < 5 / (96 * (D : ℝ)) := by positivity
        have hlt := mul_lt_mul_of_pos_left hZtilde_gt hpos5
        linarith
      have htri : |(1 / Z_tilde) * dot v (E.mulVec v) - (ν_Z / Z_tilde) * dot v (M.mulVec v)| ≤
          |(1 / Z_tilde) * dot v (E.mulVec v)| + |(ν_Z / Z_tilde) * dot v (M.mulVec v)| := by
        exact abs_sub _ _
      have hmul_c : ((5 * α_emp / (1024 * (D : ℝ))) / Z_tilde +
          (5 * α_emp / (1536 * (D : ℝ))) / Z_tilde) * normSq v ≤
          (5 / (96 * (D : ℝ))) * normSq v := by
        exact mul_le_mul_of_nonneg_right hcoeff (normSq_nonneg v)
      linarith
    -- Therefore M ⪯ H_mat ⪯ M + 2 τ I_D ⪯ 2 I_D (so clipping is inactive!)
    have hM_le_H : MatLe M H_mat := fun v => by
      dsimp [H_mat]
      rw [Matrix.add_mulVec, dot_add_right, smul_one_mulVec, dot_smul_right, dot_self]
      have hp := (abs_le.mp (hpert v)).1
      rw [Matrix.sub_mulVec, dot_sub_right] at hp
      have hτ_gt : 5 / (96 * (D : ℝ)) ≤ τ := by
        dsimp [τ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      nlinarith [normSq_nonneg v]
    have hH_le_M2τ : MatLe H_mat (M + (2 * τ) • (1 : Matrix (Fin D) (Fin D) ℝ)) := fun v => by
      dsimp [H_mat]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, dot_add_right, dot_add_right,
          smul_one_mulVec, smul_one_mulVec, dot_smul_right, dot_smul_right, dot_self]
      have hp := (abs_le.mp (hpert v)).2
      rw [Matrix.sub_mulVec, dot_sub_right] at hp
      have hτ_gt : 5 / (96 * (D : ℝ)) ≤ τ := by
        dsimp [τ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      nlinarith [normSq_nonneg v]
    -- Eigenvalues of H_mat lie in [0, 2], so clip 0 2 (λ_i) = λ_i!
    have hH_eig_02 : ∀ i : Fin D, 0 ≤ hH_herm.eigenvalues i ∧ hH_herm.eigenvalues i ≤ 2 := by
      intro i
      constructor
      · refine specMap_eigenvalue_ge_of_loewner hH_herm (fun v => ?_) i
        have h0 := hM_psd v
        rw [Matrix.zero_mulVec, dot_zero_right] at h0
        linarith [hM_le_H v]
      · have hneg : (-H_mat).IsHermitian := by
          unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_neg, hH_herm.eq]
        -- Direct test with eigenvector v = U e_i
        let U : Matrix (Fin D) (Fin D) ℝ := hH_herm.eigenvectorUnitary
        let e_i : Fin D → ℝ := Pi.single i 1
        let v : Fin D → ℝ := U.mulVec e_i
        have hv_w : (star U).mulVec v = e_i := by
          dsimp [v]; rw [Matrix.mulVec_mulVec, Unitary.coe_star_mul_self hH_herm.eigenvectorUnitary,
            Matrix.one_mulVec]
        have hv_norm : normSq v = 1 := by
          rw [← normSq_star_eigenvectorUnitary_mulVec hH_herm v, hv_w]
          unfold normSq e_i
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hv_quad : dot v (H_mat.mulVec v) = hH_herm.eigenvalues i := by
          conv_lhs => rw [← specMap_id hH_herm]
          rw [specMap_quadForm hH_herm id v, hv_w]
          rw [Finset.sum_eq_single i]
          · simp [e_i]
          · intro j _ hj; simp [e_i, Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hle := hH_le_M2τ v
        rw [hv_quad, Matrix.add_mulVec, dot_add_right, smul_one_mulVec,
            dot_smul_right, dot_self, hv_norm] at hle
        have hM1 : dot v (M.mulVec v) ≤ 1 := by
          have := hM_le_one v; rwa [Matrix.one_mulVec, dot_self, hv_norm] at this
        have h2τ : 2 * τ ≤ 1 := by
          dsimp [τ]; rw [show 2 * (1 / (16 * (D : ℝ))) = 1 / (8 * (D : ℝ)) by ring,
            div_le_one (by positivity)]; linarith
        linarith
    -- Inactive clipping: L_r = specMap hH_herm (fun t => √(1 + 3 t))
    have hLr_unclipped : L_r = specMap hH_herm (fun t => Real.sqrt (1 + 3 * t)) := by
      dsimp [L_r]; unfold specMap; congr 2; congr 1; funext i; dsimp only
      rw [clip_eq_self (hH_eig_02 i).1 (hH_eig_02 i).2]
    have hLr_sq : L_r * L_r = (1 : Matrix (Fin D) (Fin D) ℝ) + (3 : ℝ) • H_mat := by
      rw [hLr_unclipped, specMap_mul]
      have h1 : specMap hH_herm (fun t => Real.sqrt (1 + 3 * t) * Real.sqrt (1 + 3 * t)) =
          specMap hH_herm (fun t => 1 + 3 * t) := by
        unfold specMap; congr 2; congr 1; funext i
        exact Real.mul_self_sqrt (by linarith [(hH_eig_02 i).1])
      rw [h1]
      have hlin : specMap hH_herm (fun t => 1 + 3 * t) =
          specMap hH_herm (fun _ => 1) + (3 : ℝ) • specMap hH_herm id := by
        unfold specMap
        rw [show Matrix.diagonal (fun i => (1 : ℝ) + 3 * hH_herm.eigenvalues i) =
            Matrix.diagonal (fun _ => (1 : ℝ)) + (3 : ℝ) • Matrix.diagonal (fun i => id (hH_herm.eigenvalues i)) by
          ext a b; by_cases hab : a = b <;> simp [hab]]
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hlin, specMap_one, specMap_id]
    -- Step 5a: Determinant lower bound det(L_r) ≥ 2 via Loewner monotonicity + DVZ20 trace bound!
    have hdet_ge2 : 2 ≤ L_r.det := by
      let A := (1 : Matrix (Fin D) (Fin D) ℝ) + (3 : ℝ) • M
      let B := (1 : Matrix (Fin D) (Fin D) ℝ) + (3 : ℝ) • H_mat
      have hA_herm : A.IsHermitian := by
        dsimp [A]; unfold Matrix.IsHermitian
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hM_herm.eq]; simp
      have hB_herm : B.IsHermitian := by
        dsimp [B]; unfold Matrix.IsHermitian
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH_herm.eq]; simp
      have hA_eig_pos : ∀ i : Fin D, 0 < hA_herm.eigenvalues i := fun i => by
        have hge : 1 ≤ hA_herm.eigenvalues i :=
          specMap_eigenvalue_ge_of_loewner hA_herm (fun v => by
            dsimp [A]
            rw [Matrix.add_mulVec, dot_add_right, Matrix.one_mulVec, dot_self,
                smul_mat_mulVec, dot_smul_right]
            have h0 := hM_psd v; rw [Matrix.zero_mulVec, dot_zero_right] at h0
            linarith) i
        linarith
      have hAB : MatLe A B := fun v => by
        dsimp [A, B]
        rw [Matrix.add_mulVec, Matrix.add_mulVec, dot_add_right, dot_add_right,
            smul_mat_mulVec 3 M v, smul_mat_mulVec 3 H_mat v, dot_smul_right, dot_smul_right]
        linarith [hM_le_H v]
      have hdet_AB : A.det ≤ B.det := det_le_det_of_loewner hA_herm hB_herm hA_eig_pos hAB
      have hA_det_ge4 : 4 ≤ A.det := by
        have hA_eq : A = specMap hM_herm (fun t => 1 + 3 * t) := by
          dsimp [A]
          have hlin : specMap hM_herm (fun t => 1 + 3 * t) =
              specMap hM_herm (fun _ => 1) + (3 : ℝ) • specMap hM_herm id := by
            unfold specMap
            rw [show Matrix.diagonal (fun i => (1 : ℝ) + 3 * hM_herm.eigenvalues i) =
                Matrix.diagonal (fun _ => (1 : ℝ)) +
                (3 : ℝ) • Matrix.diagonal (fun i => id (hM_herm.eigenvalues i)) by
              ext a b; by_cases hab : a = b <;> simp [hab]]
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [hlin, specMap_one, specMap_id]
        rw [hA_eq, specMap_det]
        have hM_eig_nn : ∀ i : Fin D, 0 ≤ 3 * hM_herm.eigenvalues i := fun i => by
          have h0 : 0 ≤ hM_herm.eigenvalues i :=
            specMap_eigenvalue_ge_of_loewner hM_herm (fun v => by
              have := hM_psd v; rw [Matrix.zero_mulVec, dot_zero_right] at this; linarith) i
          linarith
        have hprod := one_add_sum_le_prod_one_add Finset.univ
          (fun i : Fin D => 3 * hM_herm.eigenvalues i) (fun i _ => hM_eig_nn i)
        have htr : ∑ i : Fin D, 3 * hM_herm.eigenvalues i = 3 := by
          rw [← Finset.mul_sum]
          have htrM : ∑ i : Fin D, hM_herm.eigenvalues i = M.trace :=
            (hM_herm.trace_eq_sum_eigenvalues).symm
          rw [htrM, hM_tr, mul_one]
        linarith
      have hB_eq_sq : B.det = (L_r.det) ^ 2 := by
        have h := congrArg Matrix.det hLr_sq
        rw [Matrix.det_mul, ← sq] at h
        exact h.symm
      have hLr_det_nn : 0 ≤ L_r.det := by
        have := (unconditional_rescaling_conditioning hH_herm).2.2.1
        linarith
      nlinarith
    -- Step 5b: Cone-wide norm distortion ∀ u* ∈ K_r ∩ 𝕊^{D-1}, ‖L_r u*‖₂² < 1 + 3/(4D)
    have hdistort : ∀ u ∈ K_r ∩ unitSphere D, normSq (L_r.mulVec u) < 1 + 3 / (4 * (D : ℝ)) := by
      intro u ⟨hu_cone, hu_sph⟩
      have hu_norm1 : l2Norm u = 1 := hu_sph
      have hu_ns1 : normSq u = 1 := by rw [← l2Norm_sq, hu_norm1]; ring
      -- For every i, 0 < ⟨u, ã_i⟩ ≤ 1
      have hpos_i : ∀ i : Fin n, 0 < dot u (tr.S_tilde i) ∧ dot u (tr.S_tilde i) ≤ 1 := by
        intro i
        constructor
        · by_contra hle; push Not at hle
          have h1 := (hsign_iff u i).mpr hle
          have h2 := hu_cone i
          linarith
        · calc dot u (tr.S_tilde i) ≤ l2Norm u * l2Norm (tr.S_tilde i) := dot_le_l2Norm_mul _ _
            _ = 1 * 1 := by rw [hu_norm1, ha_unit i]
            _ = 1 := mul_one 1
      -- uᵀ M u ≤ ⟨u, p/Z⟩ ≤ ‖p/Z‖₂ < γ = 1/(8D)
      have huMu : dot u (M.mulVec u) < tr.γ := by
        rw [hM_quad u]
        have hsq_le : ∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) *
            (dot u (tr.S_tilde i)) ^ 2 ≤
            ∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) * dot u (tr.S_tilde i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have ⟨h0, h1⟩ := hpos_i i
          exact mul_le_mul_of_nonneg_left (by nlinarith) (localDualWeight_nonneg _ _ _)
        have hdot_pZ : (∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) *
            dot u (tr.S_tilde i)) / ((n : ℝ) * Z) = dot u p / Z := by
          dsimp [p, empDualVec]
          rw [dot_smul_right, dot_sum_right]
          simp_rw [dot_smul_right]
          ring
        calc (∑ i : Fin n, localDualWeight tr.γ tr.x (tr.S_tilde i) * (dot u (tr.S_tilde i)) ^ 2) /
              ((n : ℝ) * Z)
            ≤ dot u p / Z := by rw [← hdot_pZ]; exact div_le_div_of_nonneg_right hsq_le (by positivity)
          _ ≤ (l2Norm u * l2Norm p) / Z :=
              div_le_div_of_nonneg_right (dot_le_l2Norm_mul u p) hZ_pos.le
          _ = l2Norm p / Z := by rw [hu_norm1, one_mul]
          _ < tr.γ := hp_over_Z
      have hLr_T : L_r.transpose = L_r := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          specMap_isHermitian hH_herm (fun t => Real.sqrt (1 + 3 * clip 0 2 t))
      have hnorm_Lr : normSq (L_r.mulVec u) = 1 + 3 * dot u (H_mat.mulVec u) := by
        rw [← dot_self, dot_mulVec_transpose, hLr_T, Matrix.mulVec_mulVec, hLr_sq, dot_comm,
            Matrix.add_mulVec, dot_add_right, Matrix.one_mulVec, dot_self, hu_ns1,
            smul_mat_mulVec, dot_smul_right]
      have huHu : dot u (H_mat.mulVec u) < 1 / (4 * (D : ℝ)) := by
        have hle := hH_le_M2τ u
        have hle_rhs : dot u ((M + (2 * τ) • (1 : Matrix (Fin D) (Fin D) ℝ)).mulVec u) =
            dot u (M.mulVec u) + 2 * τ := by
          rw [Matrix.add_mulVec, dot_add_right, smul_one_mulVec,
              dot_smul_right, dot_self, hu_ns1, mul_one]
        rw [hle_rhs] at hle
        dsimp [τ] at hle
        rw [hγ_eq] at huMu
        have hsum : 1 / (8 * (D : ℝ)) + 2 * (1 / (16 * (D : ℝ))) = 1 / (4 * (D : ℝ)) := by
          field_simp [hD_pos.ne']; ring
        linarith
      rw [hnorm_Lr]
      have h34 : 3 * (1 / (4 * (D : ℝ))) = 3 / (4 * (D : ℝ)) := by ring
      linarith
    -- Step 5c: Exact D-dimensional Lebesgue cone-volume expansion!
    set cD : ℝ := Real.sqrt (1 + 3 / (4 * (D : ℝ)))
    have hcD_pos : 0 < cD := Real.sqrt_pos.mpr (by positivity)
    -- Linear map on EuclideanSpace ℝ (Fin D) corresponding to L_r
    let eLin : (Fin D → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
      (EuclideanSpace.equiv (Fin D) ℝ).symm.toLinearEquiv
    let L_lin : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
      eLin.toLinearMap.comp (L_r.mulVecLin.comp eLin.symm.toLinearMap)
    have hL_lin_apply : ∀ u : Fin D → ℝ, L_lin (toEuclid u) = toEuclid (L_r.mulVec u) := fun u => by
      change eLin (L_r.mulVec (eLin.symm (eLin u))) = eLin (L_r.mulVec u)
      rw [eLin.symm_apply_apply]
    have hL_lin_det : LinearMap.det L_lin = L_r.det := by
      dsimp [L_lin]
      rw [LinearMap.det_conj L_r.mulVecLin eLin]
      exact Matrix.det_mulVecLin L_r
    have hcond := unconditional_rescaling_conditioning hH_herm
    have hLinv_Lr : L_inv * L_r = 1 := hcond.2.1
    -- Inclusion: L_lin '' (toEuclid '' (K_r ∩ B₂(0,1))) ⊆ cD • (toEuclid '' (K_next ∩ B₂(0,1)))
    have hsub : L_lin '' (toEuclid '' (K_r ∩ unitBall D)) ⊆
        (cD • ·) '' (toEuclid '' (K_next ∩ unitBall D)) := by
      rintro _ ⟨_, ⟨u, ⟨hu_cone, hu_ball⟩, rfl⟩, rfl⟩
      rw [hL_lin_apply u]
      let v : Fin D → ℝ := cD⁻¹ • (L_r.mulVec u)
      have hv_eq : cD • toEuclid v = toEuclid (L_r.mulVec u) := by
        have h1 : cD • v = L_r.mulVec u := by
          dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hcD_pos.ne', one_smul]
        change toEuclid (cD • v) = toEuclid (L_r.mulVec u)
        rw [h1]
      refine ⟨toEuclid v, ⟨v, ⟨?_, ?_⟩, rfl⟩, hv_eq⟩
      · -- v ∈ K_next
        intro i
        have hmul : (B_r * L_inv).mulVec v = cD⁻¹ • (B_r.mulVec u) := by
          dsimp [v]
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hLinv_Lr, Matrix.mul_one]
        rw [hmul, dot_smul_left]
        exact mul_pos (inv_pos.mpr hcD_pos) (hu_cone i)
      · -- l2Norm v ≤ 1
        change l2Norm v ≤ 1
        by_cases hu0 : l2Norm u = 0
        · have hu_eq0 : u = 0 := l2Norm_eq_zero_iff.mp hu0
          have hv0 : v = 0 := by simp [v, hu_eq0]
          rw [hv0]; simp [l2Norm, normSq]
        · have hu_pos : 0 < l2Norm u := lt_of_le_of_ne (l2Norm_nonneg u) (Ne.symm hu0)
          let uhat : Fin D → ℝ := (l2Norm u)⁻¹ • u
          have huhat_cone : uhat ∈ K_r := fun i => by
            dsimp [uhat]; rw [Matrix.mulVec_smul, dot_smul_left]
            exact mul_pos (inv_pos.mpr hu_pos) (hu_cone i)
          have huhat_sph : uhat ∈ unitSphere D := by
            dsimp [unitSphere, uhat]
            rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
          have hdist := hdistort uhat ⟨huhat_cone, huhat_sph⟩
          have hL_norm : l2Norm (L_r.mulVec u) ≤ cD * l2Norm u := by
            have hu_scale : u = l2Norm u • uhat := by
              dsimp [uhat]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
            conv_lhs => rw [hu_scale, Matrix.mulVec_smul, l2Norm_smul, abs_of_pos hu_pos]
            have hLr_uhat : l2Norm (L_r.mulVec uhat) ≤ cD := by
              unfold l2Norm; exact Real.sqrt_le_sqrt hdist.le
            nlinarith
          dsimp [v]
          rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hcD_pos)]
          calc cD⁻¹ * l2Norm (L_r.mulVec u)
              ≤ cD⁻¹ * (cD * l2Norm u) := mul_le_mul_of_nonneg_left hL_norm (inv_pos.mpr hcD_pos).le
            _ = l2Norm u := by field_simp [hcD_pos.ne']
            _ ≤ 1 := hu_ball
    -- Compare Lebesgue volumes via addHaar_image_linearMap and addHaar_smul
    have hvol_lhs : volume (L_lin '' (toEuclid '' (K_r ∩ unitBall D))) =
        ENNReal.ofReal |L_r.det| * volume (toEuclid '' (K_r ∩ unitBall D)) := by
      rw [Measure.addHaar_image_linearMap, hL_lin_det]
    have hvol_rhs : volume ((cD • ·) '' (toEuclid '' (K_next ∩ unitBall D))) =
        ENNReal.ofReal (cD ^ D) * volume (toEuclid '' (K_next ∩ unitBall D)) := by
      let cD_lin : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) := cD • LinearMap.id
      have hlin_cD : (fun x : EuclideanSpace ℝ (Fin D) => cD • x) = ⇑cD_lin := rfl
      rw [hlin_cD, Measure.addHaar_image_linearMap, LinearMap.det_smul, LinearMap.det_id,
          mul_one, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hcD_pos D)]
    have hvol_le : ENNReal.ofReal |L_r.det| * volume (toEuclid '' (K_r ∩ unitBall D)) ≤
        ENNReal.ofReal (cD ^ D) * volume (toEuclid '' (K_next ∩ unitBall D)) := by
      rw [← hvol_lhs, ← hvol_rhs]
      exact measure_mono hsub
    have hcD_pow_le : cD ^ D ≤ Real.exp (3 / 8) := by
      have h1 := (volume_growth_constant_bounds (show 1 ≤ D by omega)).1
      have heq : cD ^ D = (1 + 3 / (4 * (D : ℝ))) ^ ((D : ℝ) / 2) := by
        dsimp [cD]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rwa [heq]
    have hvol_exp : ENNReal.ofReal (2 / Real.exp (3 / 8)) *
        volume (toEuclid '' (K_r ∩ unitBall D)) ≤
        volume (toEuclid '' (K_next ∩ unitBall D)) := by
      have hcD_pow_pos : 0 < cD ^ D := pow_pos hcD_pos D
      have h2_le : ENNReal.ofReal 2 * volume (toEuclid '' (K_r ∩ unitBall D)) ≤
          ENNReal.ofReal (cD ^ D) * volume (toEuclid '' (K_next ∩ unitBall D)) := by
        calc ENNReal.ofReal 2 * volume (toEuclid '' (K_r ∩ unitBall D))
            ≤ ENNReal.ofReal |L_r.det| * volume (toEuclid '' (K_r ∩ unitBall D)) := by
              gcongr
              rw [abs_of_nonneg (by linarith)]
              exact hdet_ge2
          _ ≤ ENNReal.ofReal (cD ^ D) * volume (toEuclid '' (K_next ∩ unitBall D)) := hvol_le
      have hmul := mul_le_mul_of_nonneg_left h2_le (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (cD ^ D)⁻¹)
      rw [← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hcD_pow_pos.le),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hcD_pow_pos.le),
          inv_mul_cancel₀ hcD_pow_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
      refine le_trans ?_ hmul
      gcongr
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hcD_pow_pos hcD_pow_le) (by norm_num)
    have hvol_135 : ENNReal.ofReal (1.35 : ℝ) * volume (toEuclid '' (K_r ∩ unitBall D)) ≤
        volume (toEuclid '' (K_next ∩ unitBall D)) := by
      have ⟨_, hgt1, hgt2⟩ := volume_growth_constant_bounds (show 1 ≤ D by omega)
      exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) bot_le).trans
        hvol_exp
    exact ⟨hdet_ge2, hdistort, hvol_exp, hvol_135⟩

end PrimalDualAndGrowth

/-!
## Section 3.5: Spectral Continuity, Genuine Adaptive Outer-Round Algorithm 1 Mechanism, and Unconditional Privacy (Theorem 1)
-/

section AdaptiveAlgorithm1

open MeasureTheory ProbabilityTheory

/-! ### Matrix Flattening, Symmetrization, and Frobenius-Lipschitz Continuity of `specMap` -/

/-- Inverse of `flattenMat`: reconstructs a `D × D` matrix from a vector in `Fin (D * D) → ℝ`. -/
def unflattenMat {D : ℕ} (w : Fin (D * D) → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  fun a b => w (finProdFinEquiv (a, b))

@[simp]
lemma flattenMat_unflattenMat {D : ℕ} (w : Fin (D * D) → ℝ) :
    flattenMat (unflattenMat w) = w := by
  funext idx
  dsimp [flattenMat, unflattenMat]
  rw [Equiv.apply_symm_apply]

@[simp]
lemma unflattenMat_flattenMat {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    unflattenMat (flattenMat A) = A := by
  ext a b
  simp [flattenMat, unflattenMat]

/-- Exact symmetrization `A ↦ (1/2) (A + Aᵀ)`. -/
noncomputable def symmetrizeMat {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (1 / 2 : ℝ) • (A + A.transpose)

lemma symmetrizeMat_isHermitian {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    (symmetrizeMat A).IsHermitian := by
  unfold symmetrizeMat Matrix.IsHermitian
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul, star_trivial]
  ring

lemma symmetrizeMat_eq_self_of_isHermitian {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsHermitian) : symmetrizeMat A = A := by
  have hT : A.transpose = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  ext a b
  simp only [symmetrizeMat, hT, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

lemma frobNormSq_transpose {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    frobNormSq A.transpose = frobNormSq A := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  rfl

lemma frobNormSq_symmetrizeMat_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    frobNormSq (symmetrizeMat A) ≤ frobNormSq A := by
  have hpt : ∀ i j : Fin D, ((symmetrizeMat A) i j) ^ 2 ≤
      ((A i j) ^ 2 + (A j i) ^ 2) / 2 := fun i j => by
    simp only [symmetrizeMat, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul]
    nlinarith [sq_nonneg (A i j - A j i)]
  have hsum : frobNormSq (symmetrizeMat A) ≤
      (frobNormSq A + frobNormSq A.transpose) / 2 := by
    unfold frobNormSq
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => hpt i j
  rw [frobNormSq_transpose] at hsum
  linarith

/-- Clipped inverse-square-root spectral map scalar function `f(t) = (√(1 + 3 clip_{[0,2]}(t)))⁻¹`. -/
noncomputable def rescalingFn (t : ℝ) : ℝ :=
  (Real.sqrt (1 + 3 * clip 0 2 t))⁻¹

/-- Exact `(3 / 2)`-Lipschitz bound for `rescalingFn` on `ℝ` (used both for measurability of
`specMap` and for Lemma 4 Step (d) eigensolver perturbation!). -/
theorem rescalingFn_lipschitz (s t : ℝ) :
    |rescalingFn s - rescalingFn t| ≤ (3 / 2 : ℝ) * |s - t| := by
  set a : ℝ := 1 + 3 * clip 0 2 s
  set b : ℝ := 1 + 3 * clip 0 2 t
  have ha1 : 1 ≤ a := by linarith [clip_ge_left (z := s) (by norm_num : (0 : ℝ) ≤ 2)]
  have hb1 : 1 ≤ b := by linarith [clip_ge_left (z := t) (by norm_num : (0 : ℝ) ≤ 2)]
  have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
  have hsb : 1 ≤ Real.sqrt b := Real.one_le_sqrt.mpr hb1
  have hdiff : rescalingFn s - rescalingFn t =
      (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt b + Real.sqrt a)) := by
    unfold rescalingFn
    change (Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹ = _
    have hden_ne : Real.sqrt a * Real.sqrt b * (Real.sqrt b + Real.sqrt a) ≠ 0 := by positivity
    have hsq_a : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt (by linarith)
    have hsq_b : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt (by linarith)
    field_simp [hden_ne, (show Real.sqrt a ≠ 0 by positivity), (show Real.sqrt b ≠ 0 by positivity)]
    nlinarith
  have hden_ge : (2 : ℝ) ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt b + Real.sqrt a) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt a * Real.sqrt b := by nlinarith
    have h2 : (2 : ℝ) ≤ Real.sqrt b + Real.sqrt a := by linarith
    nlinarith
  have habs_inv : |rescalingFn s - rescalingFn t| ≤ |b - a| / 2 := by
    rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt a * Real.sqrt b * (Real.sqrt b + Real.sqrt a))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden_ge
  have hclip_lip : |clip 0 2 t - clip 0 2 s| ≤ |t - s| := by
    have hmax_lip : ∀ x y : ℝ, |max (0 : ℝ) x - max 0 y| ≤ |x - y| := fun x y => by
      rw [abs_le]
      constructor
      · rcases le_total (0 : ℝ) y with h0y | hy0
        · rw [max_eq_right h0y]; linarith [le_max_right (0 : ℝ) x, neg_abs_le (x - y)]
        · rw [max_eq_left hy0]; linarith [le_max_left (0 : ℝ) x, abs_nonneg (x - y)]
      · rcases le_total (0 : ℝ) x with h0x | hx0
        · rw [max_eq_right h0x]; linarith [le_max_right (0 : ℝ) y, le_abs_self (x - y)]
        · rw [max_eq_left hx0]; linarith [le_max_left (0 : ℝ) y, abs_nonneg (x - y)]
    have hmin_lip : ∀ x y : ℝ, |min (2 : ℝ) x - min 2 y| ≤ |x - y| := fun x y => by
      rw [abs_le]
      constructor
      · rcases le_total (2 : ℝ) x with h2x | hx2
        · rw [min_eq_left h2x]; linarith [min_le_left (2 : ℝ) y, abs_nonneg (x - y)]
        · rw [min_eq_right hx2]; linarith [min_le_right (2 : ℝ) y, neg_abs_le (x - y)]
      · rcases le_total (2 : ℝ) y with h2y | hy2
        · rw [min_eq_left h2y]; linarith [min_le_left (2 : ℝ) x, abs_nonneg (x - y)]
        · rw [min_eq_right hy2]; linarith [min_le_right (2 : ℝ) x, le_abs_self (x - y)]
    unfold clip
    exact (hmin_lip _ _).trans (hmax_lip t s)
  have hba : |b - a| ≤ 3 * |s - t| := by
    have heq : b - a = 3 * (clip 0 2 t - clip 0 2 s) := by dsimp [a, b]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_sub_comm s t]
    exact mul_le_mul_of_nonneg_left hclip_lip (by norm_num)
  linarith

/-- Left orthogonal invariance of squared Frobenius norm: `‖U X‖_F² = ‖X‖_F²` when `Uᵀ U = I`. -/
lemma frobNormSq_orthogonal_left {D : ℕ} {U : Matrix (Fin D) (Fin D) ℝ}
    (hU : star U * U = 1) (X : Matrix (Fin D) (Fin D) ℝ) :
    frobNormSq (U * X) = frobNormSq X := by
  have hUT : U.transpose * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  unfold frobNormSq
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => (X i j) ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  let v : Fin D → ℝ := fun k => X k j
  have hcol : ∑ i : Fin D, ((U * X) i j) ^ 2 = normSq (U.mulVec v) := by
    unfold normSq
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
  rw [hcol, ← dot_self, dot_mulVec_transpose, Matrix.mulVec_mulVec, hUT, Matrix.one_mulVec,
      dot_self]
  rfl

/-- Right orthogonal invariance of squared Frobenius norm: `‖X V‖_F² = ‖X‖_F²` when `V Vᵀ = I`. -/
lemma frobNormSq_orthogonal_right {D : ℕ} {V : Matrix (Fin D) (Fin D) ℝ}
    (hV : V * star V = 1) (X : Matrix (Fin D) (Fin D) ℝ) :
    frobNormSq (X * V) = frobNormSq X := by
  have hstar_Vt : star V.transpose * V.transpose = 1 := by
    have : star V.transpose = V := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_transpose]
    rw [this]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hV
  rw [← frobNormSq_transpose (X * V), Matrix.transpose_mul,
      frobNormSq_orthogonal_left hstar_Vt X.transpose, frobNormSq_transpose]

/-- **Spectral Functional-Calculus Frobenius-Lipschitz Inequality** (Lemma 4 Step (d) of
`prob06_book.tex`): for ANY `L`-Lipschitz scalar function `f` (`L ≥ 0`) and ANY real symmetric
matrices `A, B`, `‖f(A) - f(B)‖_F² ≤ L² ‖A - B‖_F²`!
In particular, `specMap hA f` is eigenbasis-independent and continuous in `A`. -/
theorem frobNormSq_specMap_sub_le {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {f : ℝ → ℝ} {L : ℝ} (_hL : 0 ≤ L) (hf : ∀ s t, |f s - f t| ≤ L * |s - t|) :
    frobNormSq (specMap hA f - specMap hB f) ≤ L ^ 2 * frobNormSq (A - B) := by
  set U : Matrix (Fin D) (Fin D) ℝ := (hA.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)
  set V : Matrix (Fin D) (Fin D) ℝ := (hB.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hV1 : star V * V = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hV2 : V * star V = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hstarU : star (star U) * star U = 1 := by rwa [star_star]
  set W : Matrix (Fin D) (Fin D) ℝ := star U * V
  have hconj : ∀ g : ℝ → ℝ,
      star U * (specMap hA g - specMap hB g) * V =
        Matrix.of fun i j => (g (hA.eigenvalues i) - g (hB.eigenvalues j)) * W i j := by
    intro g
    have h1 : star U * specMap hA g * V =
        Matrix.diagonal (fun i => g (hA.eigenvalues i)) * W := by
      unfold specMap
      calc star U * (U * Matrix.diagonal (fun i => g (hA.eigenvalues i)) * star U) * V
          = (star U * U) * Matrix.diagonal (fun i => g (hA.eigenvalues i)) * (star U * V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => g (hA.eigenvalues i)) * W := by
            rw [hU1, Matrix.one_mul]
    have h2 : star U * specMap hB g * V =
        W * Matrix.diagonal (fun j => g (hB.eigenvalues j)) := by
      unfold specMap
      calc star U * (V * Matrix.diagonal (fun j => g (hB.eigenvalues j)) * star V) * V
          = (star U * V) * Matrix.diagonal (fun j => g (hB.eigenvalues j)) * (star V * V) := by
            simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun j => g (hB.eigenvalues j)) := by
            rw [hV1, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    ring
  have hf_eq : frobNormSq (specMap hA f - specMap hB f) =
      ∑ i : Fin D, ∑ j : Fin D, ((f (hA.eigenvalues i) - f (hB.eigenvalues j)) * W i j) ^ 2 := by
    rw [← frobNormSq_orthogonal_right hV2, ← frobNormSq_orthogonal_left hstarU,
        ← Matrix.mul_assoc, hconj f]
    rfl
  have hid_eq : frobNormSq (A - B) =
      ∑ i : Fin D, ∑ j : Fin D, ((hA.eigenvalues i - hB.eigenvalues j) * W i j) ^ 2 := by
    calc frobNormSq (A - B)
        = frobNormSq (specMap hA id - specMap hB id) := by rw [specMap_id hA, specMap_id hB]
      _ = frobNormSq (star U * (specMap hA id - specMap hB id) * V) := by
            rw [← frobNormSq_orthogonal_right hV2, ← frobNormSq_orthogonal_left hstarU,
                ← Matrix.mul_assoc]
      _ = ∑ i : Fin D, ∑ j : Fin D, ((hA.eigenvalues i - hB.eigenvalues j) * W i j) ^ 2 := by
            rw [hconj id]; rfl
  rw [hf_eq, hid_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hlip := hf (hA.eigenvalues i) (hB.eigenvalues j)
  have hsq : (f (hA.eigenvalues i) - f (hB.eigenvalues j)) ^ 2 ≤
      L ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [sq_abs, mul_pow, sq_abs] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (W i j))
  linarith [show ((f (hA.eigenvalues i) - f (hB.eigenvalues j)) * W i j) ^ 2 =
      (f (hA.eigenvalues i) - f (hB.eigenvalues j)) ^ 2 * (W i j) ^ 2 by ring,
    show L ^ 2 * ((hA.eigenvalues i - hB.eigenvalues j) * W i j) ^ 2 =
      L ^ 2 * (hA.eigenvalues i - hB.eigenvalues j) ^ 2 * (W i j) ^ 2 by ring]

/-- Eigenbasis-independence of `specMap` for any Lipschitz `f`: if `A = B`, then
`specMap hA f = specMap hB f`. -/
lemma specMap_congr_of_lipschitz {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℝ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ s t, |f s - f t| ≤ L * |s - t|) :
    specMap hA f = specMap hB f := by
  have hle := frobNormSq_specMap_sub_le hA hB hL hf
  have h0 : frobNormSq (A - B) = 0 := by
    rw [hAB, sub_self]; simp [frobNormSq]
  rw [h0, mul_zero] at hle
  have hnn : 0 ≤ frobNormSq (specMap hA f - specMap hB f) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heq0 : frobNormSq (specMap hA f - specMap hB f) = 0 := le_antisymm hle hnn
  ext a b
  have ha0 : ∑ j : Fin D, ((specMap hA f - specMap hB f) a j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp
      heq0 a (Finset.mem_univ a)
  have hab0 : ((specMap hA f - specMap hB f) a b) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp ha0 b (Finset.mem_univ b)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hab0)

/-- Symmetrized eigenvalue-clipped rescaling matrix operator:
`W ↦ specMap (symmetrizeMat_isHermitian W) rescalingFn`. -/
noncomputable def symRescalingMat {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  specMap (symmetrizeMat_isHermitian W) rescalingFn

/-- On any Hermitian matrix `H`, `symRescalingMat H` agrees identically with `specMap hH rescalingFn`. -/
lemma symRescalingMat_eq_specMap {D : ℕ} {H : Matrix (Fin D) (Fin D) ℝ} (hH : H.IsHermitian) :
    symRescalingMat H = specMap hH rescalingFn :=
  specMap_congr_of_lipschitz (symmetrizeMat_eq_self_of_isHermitian hH)
    (symmetrizeMat_isHermitian H) hH (by norm_num) rescalingFn_lipschitz

/-- Flattened version of `symRescalingMat` on `Fin (D * D) → ℝ`. -/
noncomputable def symRescalingFlat {D : ℕ} (w : Fin (D * D) → ℝ) : Fin (D * D) → ℝ :=
  flattenMat (symRescalingMat (unflattenMat w))

/-- Continuity (hence Borel measurability) of the spectral rescaling operator `symRescalingFlat`
on `Fin (D * D) → ℝ`, proved directly from the `(3/2)`-Frobenius Lipschitz bound! -/
theorem continuous_symRescalingFlat {D : ℕ} : Continuous (symRescalingFlat (D := D)) := by
  rw [Metric.continuous_iff]
  intro w ε hε
  refine ⟨ε / ((3 / 2 : ℝ) * (D : ℝ) + 1), div_pos hε (by positivity), fun w' hw' => ?_⟩
  have hdiff_frob : frobNormSq (symRescalingMat (unflattenMat w') - symRescalingMat (unflattenMat w)) ≤
      (3 / 2 : ℝ) ^ 2 * frobNormSq (unflattenMat (w' - w)) := by
    have h1 := frobNormSq_specMap_sub_le (symmetrizeMat_isHermitian (unflattenMat w'))
      (symmetrizeMat_isHermitian (unflattenMat w)) (by norm_num) rescalingFn_lipschitz
    have hlin : symmetrizeMat (unflattenMat w') - symmetrizeMat (unflattenMat w) =
        symmetrizeMat (unflattenMat (w' - w)) := by
      ext a b
      simp only [symmetrizeMat, unflattenMat, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.transpose_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [hlin] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (frobNormSq_symmetrizeMat_le _) (by norm_num))
  have hfrob_dist : frobNormSq (unflattenMat (w' - w)) ≤ (D : ℝ) ^ 2 * (dist w' w) ^ 2 := by
    have hflat : frobNormSq (unflattenMat (w' - w)) = normSq (w' - w) := by
      rw [← normSq_flattenMat, flattenMat_unflattenMat]
    rw [hflat]
    unfold normSq
    calc ∑ idx : Fin (D * D), (w' idx - w idx) ^ 2
        ≤ ∑ _idx : Fin (D * D), (dist w' w) ^ 2 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          have hcoord : |w' idx - w idx| ≤ dist w' w := by
            rw [← Real.dist_eq]; exact dist_le_pi_dist w' w idx
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hcoord 2
          rwa [sq_abs] at hsq
      _ = ((D * D : ℕ) : ℝ) * (dist w' w) ^ 2 := by simp
      _ = (D : ℝ) ^ 2 * (dist w' w) ^ 2 := by push_cast; ring
  have hcoord_lt : ∀ idx : Fin (D * D),
      dist (symRescalingFlat w' idx) (symRescalingFlat w idx) < ε := by
    intro idx
    rw [Real.dist_eq]
    have hsq_le : (symRescalingFlat w' idx - symRescalingFlat w idx) ^ 2 ≤
        frobNormSq (symRescalingMat (unflattenMat w') - symRescalingMat (unflattenMat w)) := by
      have hflat : frobNormSq (symRescalingMat (unflattenMat w') - symRescalingMat (unflattenMat w)) =
          normSq (symRescalingFlat w' - symRescalingFlat w) := by
        rw [← normSq_flattenMat]
        rfl
      rw [hflat]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ((symRescalingFlat w' - symRescalingFlat w) j))
        (Finset.mem_univ idx)
    have hcomb : (symRescalingFlat w' idx - symRescalingFlat w idx) ^ 2 ≤
        ((3 / 2 : ℝ) * (D : ℝ) * dist w' w) ^ 2 := by
      have hr : ((3 / 2 : ℝ) * (D : ℝ) * dist w' w) ^ 2 =
          (3 / 2 : ℝ) ^ 2 * ((D : ℝ) ^ 2 * (dist w' w) ^ 2) := by ring
      rw [hr]
      exact hsq_le.trans (hdiff_frob.trans (mul_le_mul_of_nonneg_left hfrob_dist (by norm_num)))
    have habs : |symRescalingFlat w' idx - symRescalingFlat w idx| ≤
        (3 / 2 : ℝ) * (D : ℝ) * dist w' w := by
      have h1 := Real.sqrt_le_sqrt hcomb
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1
    have hstrict : (3 / 2 : ℝ) * (D : ℝ) * dist w' w < ε := by
      have hpos : (0 : ℝ) < (3 / 2 : ℝ) * (D : ℝ) + 1 := by positivity
      have hlt := (lt_div_iff₀ hpos).mp hw'
      nlinarith [dist_nonneg (x := w') (y := w)]
    exact lt_of_le_of_lt habs hstrict
  rw [dist_pi_lt_iff hε]
  exact hcoord_lt

lemma measurable_symRescalingFlat {D : ℕ} : Measurable (symRescalingFlat (D := D)) :=
  continuous_symRescalingFlat.measurable

/-! ### Full Measurable Outer-Round State Recursion of Algorithm 1 -/

/-- Final output type of Algorithm 1: `Sum.inl ()` represents `⊥` (abort or round exhaustion),
and `Sum.inr w` represents a returned halfspace vector `w ∈ ℝ^D`. -/
abbrev Alg1Output (D : ℕ) := Unit ⊕ (Fin D → ℝ)

/-- Public state of Algorithm 1 between outer rounds:
`(flattenMat B_r, stopped_r, output_r)`, where `stopped_r = true` means Algorithm 1 has already
halted or aborted in an earlier round and `output_r` holds that first-stop result. -/
abbrev Alg1PubState (D : ℕ) := (Fin (D * D) → ℝ) × Bool × Alg1Output D

/-- Single outer-round deterministic public state transition of Algorithm 1 (lines 13–18):
given current state `(B_flat, stopped, out)` and round transcript `(((gs, H̃), Z̃), W_0)`:
- if already stopped (`stopped = true`), freezes `(B_flat, true, out)` (padded rounds ignored);
- if `H̃ ≤ (3/4) α_emp`, halts with `Sum.inr (B_r y_K)` and freezes `B`;
- else if `Z̃ ≤ (1/8) α_emp`, aborts with `Sum.inl ()` (`⊥`) and freezes `B`;
- else symmetrizes `W_0`, divides by `Z̃`, shifts by `τ I_D`, applies clipped spectral rescaling
  `L_r⁻¹ = symRescalingMat ((1/Z̃) sym(W_0) + τ I_D)`, and updates `B_{r+1} = B_r L_r⁻¹`. -/
noncomputable def alg1StateStep {D K : ℕ} (γ α_emp τ_shift : ℝ)
    (st : Alg1PubState D) (t : RoundTranscript D K) : Alg1PubState D :=
  if st.2.1 then st
  else
    let B : Matrix (Fin D) (Fin D) ℝ := unflattenMat st.1
    let gs : Fin K → Fin D → ℝ := t.1.1.1
    let H_tilde : ℝ := t.1.1.2
    let Z_tilde : ℝ := t.1.2
    let W0 : Matrix (Fin D) (Fin D) ℝ := unflattenMat t.2
    let u_bar : Fin D → ℝ := (lcState γ K gs).1
    if H_tilde ≤ (3 / 4 : ℝ) * α_emp then
      (st.1, true, Sum.inr (B.mulVec u_bar))
    else if Z_tilde ≤ (1 / 8 : ℝ) * α_emp then
      (st.1, true, Sum.inl ())
    else
      let H_mat : Matrix (Fin D) (Fin D) ℝ :=
        (1 / Z_tilde) • symmetrizeMat W0 + τ_shift • (1 : Matrix (Fin D) (Fin D) ℝ)
      let Linv : Matrix (Fin D) (Fin D) ℝ := symRescalingMat H_mat
      (flattenMat (B * Linv), false, Sum.inl ())

lemma measurable_mulVec_flat {D : ℕ} :
    Measurable (fun p : (Fin (D * D) → ℝ) × (Fin D → ℝ) => (unflattenMat p.1).mulVec p.2) := by
  rw [measurable_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct, unflattenMat]
  exact Finset.measurable_sum Finset.univ fun j _ =>
    ((measurable_pi_apply (finProdFinEquiv (i, j))).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)

lemma measurable_matMul_flat {D : ℕ} :
    Measurable (fun p : (Fin (D * D) → ℝ) × (Fin (D * D) → ℝ) =>
      flattenMat (unflattenMat p.1 * unflattenMat p.2)) := by
  rw [measurable_pi_iff]
  intro idx
  simp only [flattenMat, unflattenMat, Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ =>
    ((measurable_pi_apply (finProdFinEquiv ((finProdFinEquiv.symm idx).1, k))).comp measurable_fst).mul
      ((measurable_pi_apply (finProdFinEquiv (k, (finProdFinEquiv.symm idx).2))).comp measurable_snd)

lemma measurable_alg1StateStep {D K : ℕ} (γ α_emp τ_shift : ℝ) :
    Measurable (fun p : Alg1PubState D × RoundTranscript D K =>
      alg1StateStep γ α_emp τ_shift p.1 p.2) := by
  have hst1 : Measurable (fun p : Alg1PubState D × RoundTranscript D K => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hstop : Measurable (fun p : Alg1PubState D × RoundTranscript D K => p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hgs : Measurable (fun p : Alg1PubState D × RoundTranscript D K => p.2.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have hH : Measurable (fun p : Alg1PubState D × RoundTranscript D K => p.2.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have hZ : Measurable (fun p : Alg1PubState D × RoundTranscript D K => p.2.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hW0 : Measurable (fun p : Alg1PubState D × RoundTranscript D K => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hubar : Measurable (fun p : Alg1PubState D × RoundTranscript D K =>
      (lcState γ K p.2.1.1.1).1) :=
    measurable_fst.comp ((measurable_lcState γ K).comp hgs)
  have hhalt_branch : Measurable (fun p : Alg1PubState D × RoundTranscript D K =>
      (p.1.1, true, (Sum.inr ((unflattenMat p.1.1).mulVec (lcState γ K p.2.1.1.1).1) : Alg1Output D))) :=
    hst1.prodMk (measurable_const.prodMk (measurable_inr.comp (measurable_mulVec_flat.comp (hst1.prodMk hubar))))
  have habort_branch : Measurable (fun p : Alg1PubState D × RoundTranscript D K =>
      (p.1.1, true, (Sum.inl () : Alg1Output D))) :=
    hst1.prodMk (measurable_const.prodMk measurable_const)
  have hHmat_flat : Measurable (fun p : Alg1PubState D × RoundTranscript D K =>
      flattenMat ((1 / p.2.1.2) • symmetrizeMat (unflattenMat p.2.2) +
        τ_shift • (1 : Matrix (Fin D) (Fin D) ℝ))) := by
    rw [measurable_pi_iff]
    intro idx
    simp only [flattenMat, symmetrizeMat, unflattenMat, Matrix.add_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    have h1 : Measurable (fun p : Alg1PubState D × RoundTranscript D K => 1 / p.2.1.2) :=
      measurable_const.div hZ
    have hw1 : Measurable (fun p : Alg1PubState D × RoundTranscript D K =>
        p.2.2 (finProdFinEquiv ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2))) :=
      (measurable_pi_apply _).comp hW0
    have hw2 : Measurable (fun p : Alg1PubState D × RoundTranscript D K =>
        p.2.2 (finProdFinEquiv ((finProdFinEquiv.symm idx).2, (finProdFinEquiv.symm idx).1))) :=
      (measurable_pi_apply _).comp hW0
    exact (h1.mul (measurable_const.mul (hw1.add hw2))).add measurable_const
  have hLinv_flat : Measurable (fun p : Alg1PubState D × RoundTranscript D K =>
      flattenMat (symRescalingMat ((1 / p.2.1.2) • symmetrizeMat (unflattenMat p.2.2) +
        τ_shift • (1 : Matrix (Fin D) (Fin D) ℝ)))) := by
    have heq : (fun p : Alg1PubState D × RoundTranscript D K =>
        flattenMat (symRescalingMat ((1 / p.2.1.2) • symmetrizeMat (unflattenMat p.2.2) +
          τ_shift • (1 : Matrix (Fin D) (Fin D) ℝ)))) =
        fun p => symRescalingFlat (flattenMat ((1 / p.2.1.2) • symmetrizeMat (unflattenMat p.2.2) +
          τ_shift • (1 : Matrix (Fin D) (Fin D) ℝ))) := by
      funext p; simp [symRescalingFlat]
    rw [heq]
    exact measurable_symRescalingFlat.comp hHmat_flat
  have hcont_branch : Measurable (fun p : Alg1PubState D × RoundTranscript D K =>
      (flattenMat (unflattenMat p.1.1 *
        symRescalingMat ((1 / p.2.1.2) • symmetrizeMat (unflattenMat p.2.2) +
          τ_shift • (1 : Matrix (Fin D) (Fin D) ℝ))),
       false, (Sum.inl () : Alg1Output D))) := by
    have hBnext : Measurable (fun p : Alg1PubState D × RoundTranscript D K =>
        flattenMat (unflattenMat p.1.1 *
          symRescalingMat ((1 / p.2.1.2) • symmetrizeMat (unflattenMat p.2.2) +
            τ_shift • (1 : Matrix (Fin D) (Fin D) ℝ)))) := by
      have heq : (fun p : Alg1PubState D × RoundTranscript D K =>
          flattenMat (unflattenMat p.1.1 *
            symRescalingMat ((1 / p.2.1.2) • symmetrizeMat (unflattenMat p.2.2) +
              τ_shift • (1 : Matrix (Fin D) (Fin D) ℝ)))) =
          fun p => flattenMat (unflattenMat p.1.1 * unflattenMat (flattenMat (symRescalingMat
            ((1 / p.2.1.2) • symmetrizeMat (unflattenMat p.2.2) +
              τ_shift • (1 : Matrix (Fin D) (Fin D) ℝ))))) := by
        funext p; simp
      rw [heq]
      exact measurable_matMul_flat.comp (hst1.prodMk hLinv_flat)
    exact hBnext.prodMk (measurable_const.prodMk measurable_const)
  have heq_step : (fun p : Alg1PubState D × RoundTranscript D K =>
      alg1StateStep γ α_emp τ_shift p.1 p.2) =
      fun p => if p.1.2.1 = true then p.1
        else if p.2.1.1.2 ≤ (3 / 4 : ℝ) * α_emp then
          (p.1.1, true, Sum.inr ((unflattenMat p.1.1).mulVec (lcState γ K p.2.1.1.1).1))
        else if p.2.1.2 ≤ (1 / 8 : ℝ) * α_emp then
          (p.1.1, true, Sum.inl ())
        else
          (flattenMat (unflattenMat p.1.1 *
            symRescalingMat ((1 / p.2.1.2) • symmetrizeMat (unflattenMat p.2.2) +
              τ_shift • (1 : Matrix (Fin D) (Fin D) ℝ))),
           false, Sum.inl ()) := by
    funext p
    simp [alg1StateStep]
  rw [heq_step]
  refine Measurable.ite (measurableSet_eq_fun hstop measurable_const) measurable_fst ?_
  refine Measurable.ite (measurableSet_le hH measurable_const) hhalt_branch ?_
  exact Measurable.ite (measurableSet_le hZ measurable_const) habort_branch hcont_branch

/-- Recursive public state of Algorithm 1 after `r` rounds, starting at `B_0 = I_D`, `stopped = false`,
and evolving via `alg1StateStep` on the observed transcript prefix `h : Fin r → RoundTranscript D K`. -/
noncomputable def alg1State {D K : ℕ} (γ α_emp τ_shift : ℝ) :
    ∀ r : ℕ, (Fin r → RoundTranscript D K) → Alg1PubState D
  | 0, _ => (flattenMat (1 : Matrix (Fin D) (Fin D) ℝ), false, Sum.inl ())
  | r + 1, h =>
      alg1StateStep γ α_emp τ_shift
        (alg1State γ α_emp τ_shift r (Fin.init h)) (h (Fin.last r))

lemma measurable_alg1State {D K : ℕ} (γ α_emp τ_shift : ℝ) :
    ∀ r : ℕ, Measurable (alg1State (D := D) (K := K) γ α_emp τ_shift r)
  | 0 => measurable_const
  | r + 1 => by
      have ih := measurable_alg1State (D := D) (K := K) γ α_emp τ_shift r
      have hinit : Measurable (fun h : Fin (r + 1) → RoundTranscript D K => Fin.init h) := by
        rw [measurable_pi_iff]
        intro j; exact measurable_pi_apply (Fin.castSucc j)
      have hlast : Measurable (fun h : Fin (r + 1) → RoundTranscript D K => h (Fin.last r)) :=
        measurable_pi_apply (Fin.last r)
      exact (measurable_alg1StateStep γ α_emp τ_shift).comp ((ih.comp hinit).prodMk hlast)

/-- Adaptive public basis matrix `B_r(h)` at the start of round `r`, determined strictly by the
prior transcript prefix `h : Fin r → RoundTranscript D K`. -/
noncomputable def alg1Basis {D K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ)
    (h : Fin r → RoundTranscript D K) : Matrix (Fin D) (Fin D) ℝ :=
  unflattenMat (alg1State γ α_emp τ_shift r h).1

/-- Deterministic first-halt output decoder of Algorithm 1 on an `R`-round padded transcript:
returns `Sum.inr w` for the FIRST halting round's `w = B_r y_K`, or `Sum.inl ()` (`⊥`) on abort
or round exhaustion. -/
noncomputable def alg1DecodeOutput {D K : ℕ} (γ α_emp τ_shift : ℝ) (R : ℕ)
    (h : Fin R → RoundTranscript D K) : Alg1Output D :=
  (alg1State γ α_emp τ_shift R h).2.2

lemma measurable_alg1DecodeOutput {D K : ℕ} (γ α_emp τ_shift : ℝ) (R : ℕ) :
    Measurable (alg1DecodeOutput (D := D) (K := K) γ α_emp τ_shift R) :=
  measurable_snd.comp (measurable_snd.comp (measurable_alg1State γ α_emp τ_shift R))

/-- **Proved Deterministic Invariant (Unconditional Invertibility of `B_r(h)`)**:
for EVERY transcript prefix `h : Fin r → RoundTranscript D K` (even from adversarial/non-realizable
data or arbitrary noise), the adaptive basis `alg1Basis γ α_emp τ_shift r h` is invertible! -/
theorem alg1Basis_isUnit {D K : ℕ} (γ α_emp τ_shift : ℝ) :
    ∀ (r : ℕ) (h : Fin r → RoundTranscript D K),
      IsUnit (alg1Basis γ α_emp τ_shift r h).det
  | 0, _ => by
      simp [alg1Basis, alg1State]
  | r + 1, h => by
      have ih := alg1Basis_isUnit γ α_emp τ_shift r (Fin.init h)
      unfold alg1Basis alg1State alg1StateStep
      dsimp only
      split_ifs with h1 h2 h3
      · exact ih
      · exact ih
      · exact ih
      · rw [unflattenMat_flattenMat, Matrix.det_mul]
        refine ih.mul ?_
        set H_mat : Matrix (Fin D) (Fin D) ℝ :=
          (1 / (h (Fin.last r)).1.2) • symmetrizeMat (unflattenMat (h (Fin.last r)).2) +
            τ_shift • (1 : Matrix (Fin D) (Fin D) ℝ)
        have hcond := unconditional_rescaling_conditioning (symmetrizeMat_isHermitian H_mat)
        have hmul : (specMap (symmetrizeMat_isHermitian H_mat)
              (fun t => Real.sqrt (1 + 3 * clip 0 2 t))).det *
            (symRescalingMat H_mat).det = 1 := by
          change (specMap (symmetrizeMat_isHermitian H_mat)
              (fun t => Real.sqrt (1 + 3 * clip 0 2 t))).det *
            (specMap (symmetrizeMat_isHermitian H_mat)
              (fun t => (Real.sqrt (1 + 3 * clip 0 2 t))⁻¹)).det = 1
          rw [← Matrix.det_mul, hcond.1, Matrix.det_one]
        exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hmul; norm_num at hmul

/-! ### Jointly Measurable Queries and Genuine Adaptive Outer-Round Markov Kernels -/

lemma measurable_normalizeVec {D : ℕ} : Measurable (normalizeVec (D := D)) := by
  rw [measurable_pi_iff]
  intro j
  have heq : (fun v : Fin D → ℝ => normalizeVec v j) =
      fun v => if l2Norm v = 0 then 0 else (l2Norm v)⁻¹ * v j := by
    funext v; unfold normalizeVec; split_ifs <;> simp
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun measurable_l2Norm measurable_const)
    measurable_const (measurable_l2Norm.inv.mul (measurable_pi_apply j))

lemma measurable_precondDataset_pair {D n : ℕ} :
    Measurable (fun p : (Fin n → Fin D → ℝ) × (Fin (D * D) → ℝ) =>
      precondDataset (unflattenMat p.2) p.1) := by
  rw [measurable_pi_iff]
  intro i
  refine measurable_normalizeVec.comp ?_
  rw [measurable_pi_iff]
  intro j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, unflattenMat]
  exact Finset.measurable_sum Finset.univ fun k _ =>
    ((measurable_pi_apply (finProdFinEquiv (k, j))).comp measurable_snd).mul
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst))

lemma measurable_dot_pair {D : ℕ} :
    Measurable (fun p : (Fin D → ℝ) × (Fin D → ℝ) => dot p.1 p.2) :=
  Finset.measurable_sum Finset.univ fun j _ =>
    ((measurable_pi_apply j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)

lemma measurable_gradEmpPsi_pair {D n : ℕ} (γ : ℝ) :
    Measurable (fun p : (Fin n → Fin D → ℝ) × (Fin D → ℝ) => gradEmpPsi γ p.1 p.2) := by
  rw [measurable_pi_iff]
  intro j
  have heq : (fun p : (Fin n → Fin D → ℝ) × (Fin D → ℝ) => gradEmpPsi γ p.1 p.2 j) =
      fun p => (-(1 / (n : ℝ))) * ∑ i : Fin n, qGamma γ (dot p.2 (p.1 i)) * p.1 i j := by
    funext p; simp [gradEmpPsi, Finset.sum_apply]
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
    ((measurable_qGamma γ).comp (measurable_dot_pair.comp
      (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)))

lemma measurable_empH_pair {D n : ℕ} (γ : ℝ) :
    Measurable (fun p : (Fin n → Fin D → ℝ) × (Fin D → ℝ) => empH γ p.1 p.2) :=
  (Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_hGamma γ).comp (measurable_dot_pair.comp
      (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))).div_const _

lemma measurable_localDualWeight_pair {D K : ℕ} (γ : ℝ) :
    Measurable (fun p : (Fin K → Fin D → ℝ) × (Fin D → ℝ) => localDualWeight γ p.1 p.2) := by
  unfold localDualWeight
  split_ifs
  · exact measurable_const
  · refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ => ?_)
    have harg : Measurable (fun p : (Fin K → Fin D → ℝ) × (Fin D → ℝ) => (p.1 k, p.2)) :=
      ((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd
    have hdot : Measurable (fun p : (Fin K → Fin D → ℝ) × (Fin D → ℝ) => dot (p.1 k) p.2) :=
      measurable_dot_pair.comp harg
    exact measurable_const.mul ((measurable_qGamma γ).comp hdot)

lemma measurable_empDualMass_pair {D n K : ℕ} (γ : ℝ) :
    Measurable (fun p : (Fin K → Fin D → ℝ) × (Fin n → Fin D → ℝ) => empDualMass γ p.1 p.2) :=
  (Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_localDualWeight_pair γ).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).div_const _

lemma measurable_empSecondMomentFlat_pair {D n K : ℕ} (γ : ℝ) :
    Measurable (fun p : (Fin K → Fin D → ℝ) × (Fin n → Fin D → ℝ) =>
      flattenMat (empSecondMomentMat γ p.1 p.2)) := by
  rw [measurable_pi_iff]
  intro idx
  unfold flattenMat empSecondMomentMat
  exact (Finset.measurable_sum Finset.univ fun i _ =>
    (((measurable_localDualWeight_pair γ).comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).mul
      ((measurable_pi_apply (finProdFinEquiv.symm idx).1).comp
        ((measurable_pi_apply i).comp measurable_snd))).mul
      ((measurable_pi_apply (finProdFinEquiv.symm idx).2).comp
        ((measurable_pi_apply i).comp measurable_snd))).div_const _

/-- Helper: measurable preconditioning of dataset `S` by adaptive basis `B_r(h)`. -/
lemma measurable_precondDataset_alg1Basis {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ) :
    Measurable (fun p : (Fin n → Fin D → ℝ) × (Fin r → RoundTranscript D K) =>
      precondDataset (alg1Basis γ α_emp τ_shift r p.2) p.1) := by
  have harg : Measurable (fun p : (Fin n → Fin D → ℝ) × (Fin r → RoundTranscript D K) =>
      (p.1, (alg1State γ α_emp τ_shift r p.2).1)) :=
    measurable_fst.prodMk
      (measurable_fst.comp ((measurable_alg1State (D := D) (K := K) γ α_emp τ_shift r).comp
        measurable_snd))
  have hcomp := measurable_precondDataset_pair (D := D) (n := n) |>.comp harg
  simpa only [Function.comp_def, alg1Basis] using hcomp

/-- Helper: `Kernel.map` preserves `IsMarkovKernel` for any measurable map `f`. -/
lemma isMarkovKernel_map_of_measurable {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ]
    (κ : Kernel α β) [IsMarkovKernel κ] {f : β → γ} (hf : Measurable f) :
    IsMarkovKernel (κ.map f) :=
  ⟨fun a => by
    rw [Kernel.map_apply _ hf]
    exact ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩⟩

/-- Bridge lemma: evaluating a `Kernel.compProd` at fixed input `a` equals `Measure.compProd`
with the fiber kernel at `a`. -/
lemma kernel_compProd_eval {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (κ : Kernel α β) [IsSFiniteKernel κ] (η : Kernel (α × β) γ) [IsSFiniteKernel η] (a : α) :
    (κ ⊗ₖ η) a = (κ a).compProd (η.comap (fun b => (a, b)) (measurable_const.prodMk measurable_id)) := by
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  rfl

/-- Adaptive Access 1 gradient query as a standalone function on `(S, (h, gs))`. -/
noncomputable def alg1QueryGrad {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r k : ℕ)
    (p : (Fin n → Fin D → ℝ) × ((Fin r → RoundTranscript D K) × (Fin k → Fin D → ℝ))) :
    Fin D → ℝ :=
  gradEmpPsi γ (precondDataset (alg1Basis γ α_emp τ_shift r p.2.1) p.1) (lcQueryPoint γ k p.2.2)

/-- Helper: explicit-function measurable composition avoiding `isDefEq` unfolding. -/
private lemma measurable_of_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (f : β → γ) (g : α → β) (h : α → γ)
    (heq : ∀ x, h x = f (g x)) (hf : Measurable f) (hg : Measurable g) :
    Measurable h := by
  have : h = f ∘ g := funext heq
  rw [this]
  exact hf.comp hg

lemma measurable_alg1QueryGrad {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r k : ℕ) :
    Measurable (alg1QueryGrad (D := D) (n := n) (K := K) γ α_emp τ_shift r k) :=
  measurable_of_comp
    (fun q : (Fin n → Fin D → ℝ) × (Fin D → ℝ) => gradEmpPsi γ q.1 q.2)
    (fun p : (Fin n → Fin D → ℝ) × ((Fin r → RoundTranscript D K) × (Fin k → Fin D → ℝ)) =>
      (precondDataset (alg1Basis γ α_emp τ_shift r p.2.1) p.1, lcQueryPoint γ k p.2.2))
    (alg1QueryGrad γ α_emp τ_shift r k)
    (fun _ => rfl)
    (measurable_gradEmpPsi_pair γ)
    ((measurable_of_comp
        (fun a : (Fin n → Fin D → ℝ) × (Fin r → RoundTranscript D K) =>
          precondDataset (alg1Basis γ α_emp τ_shift r a.2) a.1)
        (fun p : (Fin n → Fin D → ℝ) × ((Fin r → RoundTranscript D K) × (Fin k → Fin D → ℝ)) =>
          (p.1, p.2.1))
        _ (fun _ => rfl)
        (measurable_precondDataset_alg1Basis γ α_emp τ_shift r)
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_lcQueryPoint γ k).comp (measurable_snd.comp measurable_snd)))

/-- Adaptive Access 2 halting surrogate query on `(S, (h, gs))`. -/
noncomputable def alg1QueryH {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ)
    (p : (Fin n → Fin D → ℝ) × ((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ))) : ℝ :=
  empH γ (precondDataset (alg1Basis γ α_emp τ_shift r p.2.1) p.1) (lcState γ K p.2.2).1

lemma measurable_alg1QueryH {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ) :
    Measurable (alg1QueryH (D := D) (n := n) (K := K) γ α_emp τ_shift r) :=
  measurable_of_comp
    (fun q : (Fin n → Fin D → ℝ) × (Fin D → ℝ) => empH γ q.1 q.2)
    (fun p : (Fin n → Fin D → ℝ) × ((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) =>
      (precondDataset (alg1Basis γ α_emp τ_shift r p.2.1) p.1, (lcState γ K p.2.2).1))
    (alg1QueryH γ α_emp τ_shift r)
    (fun _ => rfl)
    (measurable_empH_pair γ)
    ((measurable_of_comp
        (fun a : (Fin n → Fin D → ℝ) × (Fin r → RoundTranscript D K) =>
          precondDataset (alg1Basis γ α_emp τ_shift r a.2) a.1)
        (fun p : (Fin n → Fin D → ℝ) × ((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) =>
          (p.1, p.2.1))
        _ (fun _ => rfl)
        (measurable_precondDataset_alg1Basis γ α_emp τ_shift r)
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_fst.comp ((measurable_lcState γ K).comp (measurable_snd.comp measurable_snd))))

/-- Adaptive Access 3 dual mass query on `(S, ((h, gs), H̃))`. -/
noncomputable def alg1QueryZ {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ)
    (p : (Fin n → Fin D → ℝ) × (((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) × ℝ)) : ℝ :=
  empDualMass γ (lcAllQueryPoints γ p.2.1.2)
    (precondDataset (alg1Basis γ α_emp τ_shift r p.2.1.1) p.1)

lemma measurable_alg1QueryZ {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ) :
    Measurable (alg1QueryZ (D := D) (n := n) (K := K) γ α_emp τ_shift r) :=
  measurable_of_comp
    (fun q : (Fin K → Fin D → ℝ) × (Fin n → Fin D → ℝ) => empDualMass γ q.1 q.2)
    (fun p : (Fin n → Fin D → ℝ) × (((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) × ℝ) =>
      (lcAllQueryPoints γ p.2.1.2, precondDataset (alg1Basis γ α_emp τ_shift r p.2.1.1) p.1))
    (alg1QueryZ γ α_emp τ_shift r)
    (fun _ => rfl)
    (measurable_empDualMass_pair γ)
    (((measurable_lcAllQueryPoints γ).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_of_comp
        (fun a : (Fin n → Fin D → ℝ) × (Fin r → RoundTranscript D K) =>
          precondDataset (alg1Basis γ α_emp τ_shift r a.2) a.1)
        (fun p : (Fin n → Fin D → ℝ) × (((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) × ℝ) =>
          (p.1, p.2.1.1))
        _ (fun _ => rfl)
        (measurable_precondDataset_alg1Basis γ α_emp τ_shift r)
        (measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd)))))

/-- Adaptive Access 4 flattened second-moment matrix query on `(S, (((h, gs), H̃), Z̃))`. -/
noncomputable def alg1QueryM {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ)
    (p : (Fin n → Fin D → ℝ) ×
      ((((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) × ℝ) × ℝ)) :
    Fin (D * D) → ℝ :=
  flattenMat (empSecondMomentMat γ (lcAllQueryPoints γ p.2.1.1.2)
    (precondDataset (alg1Basis γ α_emp τ_shift r p.2.1.1.1) p.1))

lemma measurable_alg1QueryM {D n K : ℕ} (γ α_emp τ_shift : ℝ) (r : ℕ) :
    Measurable (alg1QueryM (D := D) (n := n) (K := K) γ α_emp τ_shift r) :=
  measurable_of_comp
    (fun q : (Fin K → Fin D → ℝ) × (Fin n → Fin D → ℝ) =>
      flattenMat (empSecondMomentMat γ q.1 q.2))
    (fun p : (Fin n → Fin D → ℝ) ×
        ((((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) × ℝ) × ℝ) =>
      (lcAllQueryPoints γ p.2.1.1.2,
        precondDataset (alg1Basis γ α_emp τ_shift r p.2.1.1.1) p.1))
    (alg1QueryM γ α_emp τ_shift r)
    (fun _ => rfl)
    (measurable_empSecondMomentFlat_pair γ)
    (((measurable_lcAllQueryPoints γ).comp
        (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))).prodMk
      (measurable_of_comp
        (fun a : (Fin n → Fin D → ℝ) × (Fin r → RoundTranscript D K) =>
          precondDataset (alg1Basis γ α_emp τ_shift r a.2) a.1)
        (fun p : (Fin n → Fin D → ℝ) ×
            ((((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) × ℝ) × ℝ) =>
          (p.1, p.2.1.1.1))
        _ (fun _ => rfl)
        (measurable_precondDataset_alg1Basis γ α_emp τ_shift r)
        (measurable_fst.prodMk
          (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))))))

/-- Adaptive inner Access 1 Markov kernel: starting from an `r`-round transcript kernel `prev`,
runs `k` adaptive gradient-descent steps using the adaptive basis `B_r(h)` determined by the
prior transcript `h : Fin r → RoundTranscript D K`! -/
noncomputable def alg1AdaptiveAccess1Kernel {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) (r : ℕ)
    (prev : Kernel (Fin n → Fin D → ℝ) (Fin r → RoundTranscript D K)) :
    ∀ k : ℕ, Kernel (Fin n → Fin D → ℝ) ((Fin r → RoundTranscript D K) × (Fin k → Fin D → ℝ))
  | 0 => prev.map (fun h => (h, Fin.elim0))
  | k + 1 =>
      ((alg1AdaptiveAccess1Kernel sp α_emp τ_shift r prev k) ⊗ₖ
        gaussianVecKernel (alg1QueryGrad sp.γ α_emp τ_shift r k)
          (measurable_alg1QueryGrad sp.γ α_emp τ_shift r k) sp.varG sp.varG_ne_zero).map
        (fun p => (p.1.1, Fin.snoc (α := fun _ => Fin D → ℝ) p.1.2 p.2))

instance instIsMarkovKernelAlg1Access1 {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) (r : ℕ)
    (prev : Kernel (Fin n → Fin D → ℝ) (Fin r → RoundTranscript D K)) [IsMarkovKernel prev]
    (k : ℕ) : IsMarkovKernel (alg1AdaptiveAccess1Kernel sp α_emp τ_shift r prev k) := by
  induction k with
  | zero =>
      unfold alg1AdaptiveAccess1Kernel
      have hm : Measurable (fun h : Fin r → RoundTranscript D K =>
          (h, (Fin.elim0 : Fin 0 → Fin D → ℝ))) :=
        measurable_id.prodMk measurable_const
      exact isMarkovKernel_map_of_measurable prev hm
  | succ k ih =>
      unfold alg1AdaptiveAccess1Kernel
      have hm : Measurable (fun p : ((Fin r → RoundTranscript D K) × (Fin k → Fin D → ℝ)) ×
          (Fin D → ℝ) => (p.1.1, Fin.snoc (α := fun _ => Fin D → ℝ) p.1.2 p.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_finSnoc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact isMarkovKernel_map_of_measurable _ hm

/-- One full adaptive outer round appended to an `r`-round transcript kernel `prev`:
computes the adaptive basis `B_r(h)` from `h : Fin r → RoundTranscript D K`, runs Accesses 1–4
sequentially on `precondDataset (B_r h) S`, and appends the resulting `RoundTranscript D K`
via `Fin.snoc`! -/
noncomputable def alg1AdaptiveRoundAppendKernel {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) (r : ℕ)
    (prev : Kernel (Fin n → Fin D → ℝ) (Fin r → RoundTranscript D K)) :
    Kernel (Fin n → Fin D → ℝ) (Fin (r + 1) → RoundTranscript D K) :=
  let κ₁ := alg1AdaptiveAccess1Kernel sp α_emp τ_shift r prev K
  let κ₂ := κ₁ ⊗ₖ gaussianRealKernel (alg1QueryH sp.γ α_emp τ_shift r)
    (measurable_alg1QueryH sp.γ α_emp τ_shift r) sp.varL sp.varL_ne_zero
  let κ₃ := κ₂ ⊗ₖ gaussianRealKernel (alg1QueryZ sp.γ α_emp τ_shift r)
    (measurable_alg1QueryZ sp.γ α_emp τ_shift r) sp.varZ sp.varZ_ne_zero
  let κ₄ := κ₃ ⊗ₖ gaussianVecKernel (alg1QueryM sp.γ α_emp τ_shift r)
    (measurable_alg1QueryM sp.γ α_emp τ_shift r) sp.varM sp.varM_ne_zero
  κ₄.map (fun p => Fin.snoc (α := fun _ => RoundTranscript D K) p.1.1.1.1
    ((((p.1.1.1.2, p.1.1.2), p.1.2), p.2)))

instance instIsMarkovKernelAlg1RoundAppend {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) (r : ℕ)
    (prev : Kernel (Fin n → Fin D → ℝ) (Fin r → RoundTranscript D K)) [IsMarkovKernel prev] :
    IsMarkovKernel (alg1AdaptiveRoundAppendKernel sp α_emp τ_shift r prev) := by
  unfold alg1AdaptiveRoundAppendKernel
  have hm : Measurable (fun p :
      ((((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) × ℝ) × ℝ) × (Fin (D * D) → ℝ) =>
      Fin.snoc (α := fun _ => RoundTranscript D K) p.1.1.1.1 ((((p.1.1.1.2, p.1.1.2), p.1.2), p.2))) :=
    measurable_finSnoc.comp
      ((measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
        ((((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
            (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  exact isMarkovKernel_map_of_measurable _ hm

/-- **Genuine Adaptive `r`-Round Full-Transcript Markov Kernel of Algorithm 1**:
starts at `B_0 = I_D` and recursively updates `B_r(h)` from prior noisy transcripts via
symmetrization, mass guard, and clipped spectral rescaling! -/
noncomputable def alg1AdaptiveTranscriptKernel {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) :
    ∀ r : ℕ, Kernel (Fin n → Fin D → ℝ) (Fin r → RoundTranscript D K)
  | 0 => Kernel.const _ (Measure.dirac Fin.elim0)
  | r + 1 => alg1AdaptiveRoundAppendKernel sp α_emp τ_shift r
      (alg1AdaptiveTranscriptKernel sp α_emp τ_shift r)

instance instIsMarkovKernelAlg1Transcript {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) (r : ℕ) :
    IsMarkovKernel (alg1AdaptiveTranscriptKernel sp α_emp τ_shift r) := by
  induction r with
  | zero =>
      unfold alg1AdaptiveTranscriptKernel
      infer_instance
  | succ r ih =>
      unfold alg1AdaptiveTranscriptKernel
      exact instIsMarkovKernelAlg1RoundAppend sp α_emp τ_shift r _

/-- Full adaptive transcript law `S ↦ alg1AdaptiveTranscriptKernel sp α_emp τ_shift r S`. -/
noncomputable def alg1AdaptiveTranscript {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) (r : ℕ) (S : Fin n → Fin D → ℝ) :
    Measure (Fin r → RoundTranscript D K) :=
  alg1AdaptiveTranscriptKernel sp α_emp τ_shift r S

/-- **Decoded Output Markov Kernel of Algorithm 1**: pushes the adaptive `r`-round transcript
through the first-halt decoder `alg1DecodeOutput`, returning `Sum.inr w` on first halt or
`Sum.inl ()` (`⊥`) on abort / exhaustion. -/
noncomputable def alg1AdaptiveOutputKernel {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) (r : ℕ) :
    Kernel (Fin n → Fin D → ℝ) (Alg1Output D) :=
  (alg1AdaptiveTranscriptKernel sp α_emp τ_shift r).map (alg1DecodeOutput sp.γ α_emp τ_shift r)

instance instIsMarkovKernelAlg1Output {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) (r : ℕ) :
    IsMarkovKernel (alg1AdaptiveOutputKernel sp α_emp τ_shift r) :=
  isMarkovKernel_map_of_measurable _ (measurable_alg1DecodeOutput sp.γ α_emp τ_shift r)

/-- Final decoded output distribution of Algorithm 1 on dataset `S`. -/
noncomputable def alg1AdaptiveOutput {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) (r : ℕ) (S : Fin n → Fin D → ℝ) :
    Measure (Alg1Output D) :=
  alg1AdaptiveOutputKernel sp α_emp τ_shift r S

lemma alg1AdaptiveOutput_eq_map {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) (r : ℕ) (S : Fin n → Fin D → ℝ) :
    alg1AdaptiveOutput sp α_emp τ_shift r S =
      (alg1AdaptiveTranscript sp α_emp τ_shift r S).map (alg1DecodeOutput sp.γ α_emp τ_shift r) := by
  unfold alg1AdaptiveOutput alg1AdaptiveOutputKernel alg1AdaptiveTranscript
  exact Kernel.map_apply _ (measurable_alg1DecodeOutput sp.γ α_emp τ_shift r) _

/-! ### Unconditional Adaptive `ProbZCDP` & `ProbApproxDP` Proofs (Theorem 1, `thm:privacy`) -/

/-- Access 1 adaptive inner-loop `ProbZCDP` composition starting from any `ρ_prev`-`ProbZCDP`
prior transcript kernel `prev`. -/
lemma alg1AdaptiveAccess1_probZCDP {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) (r : ℕ)
    (prev : Kernel (Fin n → Fin D → ℝ) (Fin r → RoundTranscript D K)) [IsMarkovKernel prev]
    {ρ_prev : ℝ} (hprev : ProbZCDP (fun S => prev S) HammingAdj ρ_prev) :
    ∀ k : ℕ, ProbZCDP (fun S => alg1AdaptiveAccess1Kernel sp α_emp τ_shift r prev k S)
      HammingAdj (ρ_prev + (k : ℝ) * (((3 / 8 : ℝ) * sp.ρ_round) / (K : ℝ)))
  | 0 => by
      have hm0 : Measurable (fun h : Fin r → RoundTranscript D K =>
          (h, (Fin.elim0 : Fin 0 → Fin D → ℝ))) := measurable_id.prodMk measurable_const
      have heq_map : (fun S => alg1AdaptiveAccess1Kernel sp α_emp τ_shift r prev 0 S) =
          fun S => (prev S).map (fun h => (h, (Fin.elim0 : Fin 0 → Fin D → ℝ))) := by
        funext S; exact Kernel.map_apply _ hm0 S
      rw [heq_map, Nat.cast_zero, zero_mul, add_zero]
      exact probZCDP_postprocess_map hprev hm0
  | k + 1 => by
      have ih := alg1AdaptiveAccess1_probZCDP sp α_emp τ_shift r prev hprev k
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr sp.hK
      have hρ_pos := sp.hρ_pos
      let ρ_step : ℝ := ((3 / 8 : ℝ) * sp.ρ_round) / (K : ℝ)
      have hρ_step_pos : 0 < ρ_step := by dsimp [ρ_step]; positivity
      let prev_k := alg1AdaptiveAccess1Kernel sp α_emp τ_shift r prev k
      let q_k : (Fin n → Fin D → ℝ) →
          ((Fin r → RoundTranscript D K) × (Fin k → Fin D → ℝ)) → Fin D → ℝ := fun S p =>
        alg1QueryGrad sp.γ α_emp τ_shift r k (S, p)
      have hq_k : ∀ S, Measurable (q_k S) := fun S =>
        (measurable_alg1QueryGrad sp.γ α_emp τ_shift r k).comp
          (measurable_const.prodMk measurable_id)
      have hcomp := probZCDP_adaptive_compProd_gaussianVec
        (M₁ := fun S => prev_k S) (q := q_k) hq_k sp.varG_ne_zero hρ_step_pos
        (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ)) ih
        (fun S S' hSS' p => by
          have h1 := access1_grad_sensitivity sp.hn sp.γ
            (alg1Basis sp.γ α_emp τ_shift r p.1) (lcQueryPoint sp.γ k p.2) hSS'
          change normSq (gradEmpPsi sp.γ (precondDataset (alg1Basis sp.γ α_emp τ_shift r p.1) S)
              (lcQueryPoint sp.γ k p.2) -
            gradEmpPsi sp.γ (precondDataset (alg1Basis sp.γ α_emp τ_shift r p.1) S')
              (lcQueryPoint sp.γ k p.2)) ≤ _
          nlinarith [l2Norm_sq (gradEmpPsi sp.γ (precondDataset (alg1Basis sp.γ α_emp τ_shift r p.1) S)
              (lcQueryPoint sp.γ k p.2) -
            gradEmpPsi sp.γ (precondDataset (alg1Basis sp.γ α_emp τ_shift r p.1) S')
              (lcQueryPoint sp.γ k p.2)),
            l2Norm_nonneg (gradEmpPsi sp.γ (precondDataset (alg1Basis sp.γ α_emp τ_shift r p.1) S)
              (lcQueryPoint sp.γ k p.2) -
            gradEmpPsi sp.γ (precondDataset (alg1Basis sp.γ α_emp τ_shift r p.1) S')
              (lcQueryPoint sp.γ k p.2))])
        (by
          change (2 / (n : ℝ)) ^ 2 / (2 * ρ_step) ≤
            2 * (K : ℝ) / ((n : ℝ) ^ 2 * ((3 / 8 : ℝ) * sp.ρ_round))
          dsimp [ρ_step]
          exact le_of_eq (by field_simp [hn_pos.ne', hK_pos.ne', hρ_pos.ne']))
      have hmap_fn : Measurable (fun p : ((Fin r → RoundTranscript D K) × (Fin k → Fin D → ℝ)) ×
          (Fin D → ℝ) => (p.1.1, Fin.snoc (α := fun _ => Fin D → ℝ) p.1.2 p.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_finSnoc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hpost := probZCDP_postprocess_map hcomp hmap_fn
      have heq_mech : (fun S => ((prev_k S).compProd
            (gaussianVecKernel (q_k S) (hq_k S) sp.varG sp.varG_ne_zero)).map
            (fun p => (p.1.1, Fin.snoc (α := fun _ => Fin D → ℝ) p.1.2 p.2))) =
          fun S => alg1AdaptiveAccess1Kernel sp α_emp τ_shift r prev (k + 1) S := by
        funext S
        simp only [alg1AdaptiveAccess1Kernel, Kernel.map_apply _ hmap_fn]
        congr 1
        rw [kernel_compProd_eval]
        rfl
      rw [heq_mech] at hpost
      have hbud : ρ_prev + (k : ℝ) * ρ_step + ρ_step = ρ_prev + ((k + 1 : ℕ) : ℝ) * ρ_step := by
        push_cast; ring
      rwa [hbud] at hpost

/-- One adaptive outer round (Accesses 1–4 with adaptive basis `B_r(h)`) adds exactly `sp.ρ_round`
to the `ProbZCDP` budget! -/
lemma alg1AdaptiveRoundAppend_probZCDP {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) (r : ℕ)
    (prev : Kernel (Fin n → Fin D → ℝ) (Fin r → RoundTranscript D K)) [IsMarkovKernel prev]
    {ρ_prev : ℝ} (hprev : ProbZCDP (fun S => prev S) HammingAdj ρ_prev) :
    ProbZCDP (fun S => alg1AdaptiveRoundAppendKernel sp α_emp τ_shift r prev S)
      HammingAdj (ρ_prev + sp.ρ_round) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr sp.hn
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr sp.hK
  have hρ_pos := sp.hρ_pos
  -- Access 1: + (3/8) ρ_round
  have h1_raw := alg1AdaptiveAccess1_probZCDP sp α_emp τ_shift r prev hprev K
  have h1_bud : ρ_prev + (K : ℝ) * (((3 / 8 : ℝ) * sp.ρ_round) / (K : ℝ)) =
      ρ_prev + (3 / 8 : ℝ) * sp.ρ_round := by
    rw [mul_div_cancel₀ _ hK_pos.ne']
  rw [h1_bud] at h1_raw
  let κ₁ := alg1AdaptiveAccess1Kernel sp α_emp τ_shift r prev K
  -- Access 2: + (1/8) ρ_round
  let q_H : (Fin n → Fin D → ℝ) →
      ((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) → ℝ :=
    fun S p => alg1QueryH sp.γ α_emp τ_shift r (S, p)
  have hq_H : ∀ S, Measurable (q_H S) := fun S =>
    (measurable_alg1QueryH sp.γ α_emp τ_shift r).comp (measurable_const.prodMk measurable_id)
  have h2 := probZCDP_adaptive_compProd_gaussianReal
    (M₁ := fun S => κ₁ S) (q := q_H) hq_H sp.varL_ne_zero
    (by positivity : 0 < (1 / 8 : ℝ) * sp.ρ_round)
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)) h1_raw
    (fun S S' hSS' p => access2_empH_sensitivity sp.hn sp.γ
      (alg1Basis sp.γ α_emp τ_shift r p.1) (lcState sp.γ K p.2).1 hSS')
    (by
      change (1 / (n : ℝ)) ^ 2 / (2 * ((1 / 8 : ℝ) * sp.ρ_round)) ≤
        1 / (2 * (n : ℝ) ^ 2 * ((1 / 8 : ℝ) * sp.ρ_round))
      exact le_of_eq (by field_simp [hn_pos.ne', hρ_pos.ne']))
  -- Access 3: + (1/8) ρ_round
  let q_Z : (Fin n → Fin D → ℝ) →
      (((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) × ℝ) → ℝ :=
    fun S p => alg1QueryZ sp.γ α_emp τ_shift r (S, p)
  have hq_Z : ∀ S, Measurable (q_Z S) := fun S =>
    (measurable_alg1QueryZ sp.γ α_emp τ_shift r).comp (measurable_const.prodMk measurable_id)
  have h3 := probZCDP_adaptive_compProd_gaussianReal
    (q := q_Z) hq_Z sp.varZ_ne_zero
    (by positivity : 0 < (1 / 8 : ℝ) * sp.ρ_round)
    (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)) h2
    (fun S S' hSS' p => access3_dualMass_sensitivity sp.hn sp.γ
      (alg1Basis sp.γ α_emp τ_shift r p.1.1) (lcAllQueryPoints sp.γ p.1.2) hSS')
    (by
      change (1 / (n : ℝ)) ^ 2 / (2 * ((1 / 8 : ℝ) * sp.ρ_round)) ≤
        1 / (2 * (n : ℝ) ^ 2 * ((1 / 8 : ℝ) * sp.ρ_round))
      exact le_of_eq (by field_simp [hn_pos.ne', hρ_pos.ne']))
  -- Access 4: + (3/8) ρ_round
  let q_M : (Fin n → Fin D → ℝ) →
      ((((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) × ℝ) × ℝ) → Fin (D * D) → ℝ :=
    fun S p => alg1QueryM sp.γ α_emp τ_shift r (S, p)
  have hq_M : ∀ S, Measurable (q_M S) := fun S =>
    (measurable_alg1QueryM sp.γ α_emp τ_shift r).comp (measurable_const.prodMk measurable_id)
  have h4 := probZCDP_adaptive_compProd_gaussianVec
    (q := q_M) hq_M sp.varM_ne_zero
    (by positivity : 0 < (3 / 8 : ℝ) * sp.ρ_round)
    (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ)) h3
    (fun S S' hSS' p => by
      have h1 := access4_secondMoment_sensitivity sp.hn sp.γ
        (alg1Basis sp.γ α_emp τ_shift r p.1.1.1) (lcAllQueryPoints sp.γ p.1.1.2) hSS'
      have hflat : q_M S p - q_M S' p =
          flattenMat (empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1.2)
              (precondDataset (alg1Basis sp.γ α_emp τ_shift r p.1.1.1) S) -
            empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1.2)
              (precondDataset (alg1Basis sp.γ α_emp τ_shift r p.1.1.1) S')) := rfl
      rw [hflat]
      nlinarith [l2Norm_sq (flattenMat (empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1.2)
            (precondDataset (alg1Basis sp.γ α_emp τ_shift r p.1.1.1) S) -
          empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1.2)
            (precondDataset (alg1Basis sp.γ α_emp τ_shift r p.1.1.1) S'))),
        l2Norm_nonneg (flattenMat (empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1.2)
            (precondDataset (alg1Basis sp.γ α_emp τ_shift r p.1.1.1) S) -
          empSecondMomentMat sp.γ (lcAllQueryPoints sp.γ p.1.1.2)
            (precondDataset (alg1Basis sp.γ α_emp τ_shift r p.1.1.1) S')))])
    (by
      change (2 / (n : ℝ)) ^ 2 / (2 * ((3 / 8 : ℝ) * sp.ρ_round)) ≤
        2 / ((n : ℝ) ^ 2 * ((3 / 8 : ℝ) * sp.ρ_round))
      exact le_of_eq (by field_simp [hn_pos.ne', hρ_pos.ne']))
  have hm_snoc : Measurable (fun p :
      ((((Fin r → RoundTranscript D K) × (Fin K → Fin D → ℝ)) × ℝ) × ℝ) × (Fin (D * D) → ℝ) =>
      Fin.snoc (α := fun _ => RoundTranscript D K) p.1.1.1.1 ((((p.1.1.1.2, p.1.1.2), p.1.2), p.2))) :=
    measurable_finSnoc.comp
      ((measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
        ((((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
            (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  have hpost := probZCDP_postprocess_map h4 hm_snoc
  have heq_mech : (fun S => (((((κ₁ S).compProd
          (gaussianRealKernel (q_H S) (hq_H S) sp.varL sp.varL_ne_zero)).compProd
          (gaussianRealKernel (q_Z S) (hq_Z S) sp.varZ sp.varZ_ne_zero)).compProd
          (gaussianVecKernel (q_M S) (hq_M S) sp.varM sp.varM_ne_zero)).map
          (fun p => Fin.snoc (α := fun _ => RoundTranscript D K) p.1.1.1.1
            ((((p.1.1.1.2, p.1.1.2), p.1.2), p.2))))) =
      fun S => alg1AdaptiveRoundAppendKernel sp α_emp τ_shift r prev S := by
    funext S
    simp only [alg1AdaptiveRoundAppendKernel, Kernel.map_apply _ hm_snoc]
    congr 1
    rw [kernel_compProd_eval, kernel_compProd_eval, kernel_compProd_eval]
    rfl
  rw [heq_mech] at hpost
  have htot : ρ_prev + (3 / 8 : ℝ) * sp.ρ_round + (1 / 8 : ℝ) * sp.ρ_round +
      (1 / 8 : ℝ) * sp.ρ_round + (3 / 8 : ℝ) * sp.ρ_round = ρ_prev + sp.ρ_round := by ring
  rwa [htot] at hpost

/-- **Adaptive `r`-Round Transcript `ProbZCDP`** (zero external assumptions!):
for EVERY `r : ℕ`, the genuine adaptive `r`-round Algorithm 1 transcript satisfies
`(r * sp.ρ_round)`-`ProbZCDP` under replacement adjacency `HammingAdj`. -/
theorem alg1AdaptiveTranscript_probZCDP {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R)
    (α_emp τ_shift : ℝ) :
    ∀ r : ℕ, ProbZCDP (alg1AdaptiveTranscript sp α_emp τ_shift r)
      HammingAdj ((r : ℝ) * sp.ρ_round)
  | 0 => by
      refine ⟨fun S => by
        simp only [alg1AdaptiveTranscript, alg1AdaptiveTranscriptKernel, Kernel.const_apply]
        infer_instance, by simp, ?_⟩
      intro S S' _ order _
      simp [alg1AdaptiveTranscript, alg1AdaptiveTranscriptKernel]
  | r + 1 => by
      have ih := alg1AdaptiveTranscript_probZCDP sp α_emp τ_shift r
      have hstep := alg1AdaptiveRoundAppend_probZCDP sp α_emp τ_shift r
        (alg1AdaptiveTranscriptKernel sp α_emp τ_shift r) ih
      have hbud : (r : ℝ) * sp.ρ_round + sp.ρ_round = ((r + 1 : ℕ) : ℝ) * sp.ρ_round := by
        push_cast; ring
      rw [hbud] at hstep
      exact hstep

/-- **Theorem 1 (Full Unconditional Adaptive Privacy of Algorithm 1, `thm:privacy`)**:
for EVERY `ε > 0`, `δ ∈ (0, 1)`, `n, K, R > 0`, and EVERY pair of neighboring datasets `S ∼ S'`
(realizable, contradictory, or rank-deficient), the genuine adaptive outer-round Algorithm 1
mechanism (with measurable basis feedback `B_r(history)` updated via symmetrization, mass guard,
and clipped spectral rescaling) satisfies **ALL THREE** guarantees simultaneously with **ZERO
external density assumptions**:
1. Full `R`-round adaptive transcript is `rhoBudget ε δ`-`ProbZCDP`;
2. Decoded first-halt output `alg1AdaptiveOutput` (returning `Sum.inr (B_r y_K)` on first halt
   or `Sum.inl ()` on abort/exhaustion) is `rhoBudget ε δ`-`ProbZCDP`;
3. Decoded first-halt output `alg1AdaptiveOutput` is `(ε, δ)`-`ProbApproxDP`! -/
theorem theorem1_alg1_adaptive_privacy {D n K R : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (γ α_emp τ_shift : ℝ) (hn : 0 < n) (hK : 0 < K) (hR : 0 < R) :
    let sp : Alg1PrivacySpec D n K R :=
      ⟨γ, rhoBudget ε δ / (R : ℝ), hn, hK, hR,
        div_pos (rhoBudget_props hε hδ0 hδ1).1 (Nat.cast_pos.mpr hR)⟩
    ProbZCDP (alg1AdaptiveTranscript sp α_emp τ_shift R) HammingAdj (rhoBudget ε δ) ∧
    ProbZCDP (alg1AdaptiveOutput sp α_emp τ_shift R) HammingAdj (rhoBudget ε δ) ∧
    ProbApproxDP (alg1AdaptiveOutput sp α_emp τ_shift R) HammingAdj ε δ := by
  intro sp
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hz_raw := alg1AdaptiveTranscript_probZCDP sp α_emp τ_shift R
  have hmul : (R : ℝ) * sp.ρ_round = rhoBudget ε δ := mul_div_cancel₀ _ hR_pos.ne'
  rw [hmul] at hz_raw
  have hz_out : ProbZCDP (alg1AdaptiveOutput sp α_emp τ_shift R) HammingAdj (rhoBudget ε δ) := by
    have heq : alg1AdaptiveOutput sp α_emp τ_shift R =
        fun S => (alg1AdaptiveTranscript sp α_emp τ_shift R S).map
          (alg1DecodeOutput sp.γ α_emp τ_shift R) := by
      funext S; exact alg1AdaptiveOutput_eq_map sp α_emp τ_shift R S
    rw [heq]
    exact probZCDP_postprocess_map hz_raw (measurable_alg1DecodeOutput sp.γ α_emp τ_shift R)
  have hapx_out : ProbApproxDP (alg1AdaptiveOutput sp α_emp τ_shift R) HammingAdj ε δ :=
    probZCDP_toProbApproxDP_calibrated hε hδ0 hδ1 hz_out
  exact ⟨hz_raw, hz_out, hapx_out⟩

end AdaptiveAlgorithm1

/-! ## Section 4: Main Theorem (`thm:main`), Table 2 Budget, Finite Precision (`lem:fp`), and Discrete-Gaussian Sharp One-Net (`rem:bit-privacy`) -/

section MainTheoremAndFinitePrecision

open MeasureTheory

/-! ### 4.1 Volume-Contradiction Termination (Theorem 2, Step 3) -/

/-- Outer round count `R = ⌈D ln(1/ρ₀) / ln(1.35)⌉` from Algorithm 1 and Theorem 2. -/
noncomputable def roundCount (D : ℕ) (ρ₀ : ℝ) : ℕ :=
  Nat.ceil ((D : ℝ) * Real.log (1 / ρ₀) / Real.log (1.35 : ℝ))

/-- Exact positivity and volume-amplification inequality:
for `D ≥ 1` and `ρ₀ ∈ (0, 1)`, `R = roundCount D ρ₀ ≥ 1` and `1.35 ^ R * ρ₀ ^ D ≥ 1`. -/
lemma roundCount_props {D : ℕ} (hD : 1 ≤ D) {ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) :
    1 ≤ roundCount D ρ₀ ∧
      (1 : ℝ) ≤ (1.35 : ℝ) ^ (roundCount D ρ₀) * ρ₀ ^ D := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hlog_ρ : 0 < Real.log (1 / ρ₀) := Real.log_pos ((one_lt_div hρ0).mpr hρ1)
  have hlog_135 : 0 < Real.log (1.35 : ℝ) := Real.log_pos (by norm_num)
  have hratio_pos : 0 < (D : ℝ) * Real.log (1 / ρ₀) / Real.log (1.35 : ℝ) := by positivity
  have hR_pos : 1 ≤ roundCount D ρ₀ := Nat.one_le_iff_ne_zero.mpr (by
    unfold roundCount
    exact (Nat.ceil_pos.mpr hratio_pos).ne')
  have hR_ge : (D : ℝ) * Real.log (1 / ρ₀) / Real.log (1.35 : ℝ) ≤ (roundCount D ρ₀ : ℝ) :=
    Nat.le_ceil _
  have hmul : (D : ℝ) * Real.log (1 / ρ₀) ≤ (roundCount D ρ₀ : ℝ) * Real.log (1.35 : ℝ) :=
    (div_le_iff₀ hlog_135).mp hR_ge
  have hexp := Real.exp_le_exp.mpr hmul
  have hlhs : Real.exp ((D : ℝ) * Real.log (1 / ρ₀)) = (ρ₀ ^ D)⁻¹ := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (one_div_pos.mpr hρ0), Real.rpow_natCast,
        one_div, inv_pow]
  have hrhs : Real.exp ((roundCount D ρ₀ : ℝ) * Real.log (1.35 : ℝ)) =
      (1.35 : ℝ) ^ (roundCount D ρ₀) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  rw [hlhs, hrhs] at hexp
  have hρD_pos : 0 < ρ₀ ^ D := pow_pos hρ0 D
  have hprod := mul_le_mul_of_nonneg_right hexp hρD_pos.le
  rw [inv_mul_cancel₀ hρD_pos.ne'] at hprod
  exact ⟨hR_pos, hprod⟩

/-- **Volume-Contradiction Termination Theorem (Theorem 2, Step 3)**:
on any execution with `D ≥ 1`, `ρ₀ ∈ (0, 1)`, `R = roundCount D ρ₀`, initial cone roundness
`vol(K_0 ∩ B₂(0,1)) ≥ ρ₀^D · vol(B₂(0,1))`, and strict per-round volume expansion factor `c > 1.35`
(e.g. `c = 2 / exp(3/8) > 1.374 > 1.35` from Lemma 3, or `c = 1.352 > 1.35` from Lemma 4) whenever
round `r` does not halt, Algorithm 1 MUST halt in some round `r < R`. -/
theorem theorem2_volume_contradiction_termination {D : ℕ} (hD : 1 ≤ D)
    {ρ₀ c : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hc : (1.35 : ℝ) < c)
    (K : Fin (roundCount D ρ₀ + 1) → Set (Fin D → ℝ))
    (halted : Fin (roundCount D ρ₀) → Prop)
    (hinit : ENNReal.ofReal (ρ₀ ^ D) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) ≤
      volume (toEuclid '' (K 0 ∩ unitBall D)))
    (hstep : ∀ r : Fin (roundCount D ρ₀), ¬ halted r →
      ENNReal.ofReal c * volume (toEuclid '' (K r.castSucc ∩ unitBall D)) ≤
        volume (toEuclid '' (K r.succ ∩ unitBall D))) :
    ∃ r : Fin (roundCount D ρ₀), halted r := by
  have ⟨hR_pos, h135_ge⟩ := roundCount_props hD hρ0 hρ1
  by_contra hnever
  push Not at hnever
  -- Induction: vol(K_m ∩ B₂) ≥ c^m * ρ₀^D * vol(B₂) for all m ≤ roundCount D ρ₀
  have hind : ∀ (m : ℕ) (hm : m ≤ roundCount D ρ₀),
      ENNReal.ofReal (c ^ m * ρ₀ ^ D) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) ≤
        volume (toEuclid '' (K ⟨m, by omega⟩ ∩ unitBall D)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using hinit
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hst := hstep ⟨m, by omega⟩ (hnever ⟨m, by omega⟩)
      have hmul := mul_le_mul_of_nonneg_left hih (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal c)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ c)] at hmul
      have hpow : c * (c ^ m * ρ₀ ^ D) = c ^ (m + 1) * ρ₀ ^ D := by rw [pow_succ]; ring
      rw [hpow] at hmul
      exact hmul.trans hst
  have hR := hind (roundCount D ρ₀) le_rfl
  -- Strict inequality c^R * ρ₀^D > 1 since c > 1.35 and R ≥ 1
  have hcR_gt : (1 : ℝ) < c ^ (roundCount D ρ₀) * ρ₀ ^ D := by
    have hlt_pow : (1.35 : ℝ) ^ (roundCount D ρ₀) < c ^ (roundCount D ρ₀) :=
      pow_lt_pow_left₀ hc (by norm_num) (by omega)
    have hρD_pos : 0 < ρ₀ ^ D := pow_pos hρ0 D
    have hlt := mul_lt_mul_of_pos_right hlt_pow hρD_pos
    linarith
  -- Upper bound vol(K_R ∩ B₂) ≤ vol(closedBall 0 1)
  have hsub_set : toEuclid '' (K ⟨roundCount D ρ₀, by omega⟩ ∩ unitBall D) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1 := by
    rintro _ ⟨u, ⟨_, hu_ball⟩, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, norm_toEuclid]
    exact hu_ball
  have hsub : volume (toEuclid '' (K ⟨roundCount D ρ₀, by omega⟩ ∩ unitBall D)) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) :=
    measure_mono hsub_set
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hvol_formula : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) =
      ENNReal.ofReal (Real.sqrt Real.pi ^ D / Real.Gamma ((D : ℝ) / 2 + 1)) := by
    rw [EuclideanSpace.volume_closedBall (Fin D) 0 1, Fintype.card_fin,
        ENNReal.ofReal_one, one_pow, one_mul]
  have hball_pos : (0 : ℝ≥0∞) < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
    rw [hvol_formula, ENNReal.ofReal_pos]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) D) (Real.Gamma_pos_of_pos (by positivity))
  have hball_ne_top : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) ≠ ⊤ := by
    rw [hvol_formula]
    exact ENNReal.ofReal_ne_top
  have hcomb : ENNReal.ofReal (c ^ (roundCount D ρ₀) * ρ₀ ^ D) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) ≤
      ENNReal.ofReal 1 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
    simpa using hR.trans hsub
  have h1_lt : ENNReal.ofReal 1 < ENNReal.ofReal (c ^ (roundCount D ρ₀) * ρ₀ ^ D) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hcR_gt
  have hstrict : ENNReal.ofReal 1 * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) <
      ENNReal.ofReal (c ^ (roundCount D ρ₀) * ρ₀ ^ D) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) := by
    rw [mul_comm (ENNReal.ofReal 1), mul_comm (ENNReal.ofReal (c ^ (roundCount D ρ₀) * ρ₀ ^ D))]
    exact ENNReal.mul_lt_mul_right hball_pos.ne' hball_ne_top h1_lt
  exact not_lt_of_ge hcomb hstrict

/-! ### 4.2 Unified Constant-1300 Concentration Budget (Table 2, Theorem 2 Steps 1–2, Remark 2) -/

/-- **Table 2 — Continuous Gaussian Constant-1300 Budget Verification (Theorem 2, Steps 1–2)**:
for `D ≥ 2`, `α ∈ (0, 1/2)`, `α_emp = α / 4`, `γ = 1 / (8 D)`, `ξ = α_emp γ / 8`,
`K = ⌈10 / (γ √α_emp)⌉`, `β₀ ∈ (0, 1)`, `M₀ = √D + √(2 ln(1/β₀))`, and
`S₀ ≥ 1300 D M₀ / α_emp`, EVERY deterministic budget inequality in Steps 1–2 of Theorem 2
and Table 2 holds simultaneously! -/
theorem table2_constant_1300_continuous {D : ℕ} (hD : 2 ≤ D)
    {α β₀ S₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 < β₀) (hβ1 : β₀ < 1)
    (hS0 : 1300 * (D : ℝ) * (Real.sqrt (D : ℝ) + Real.sqrt (2 * Real.log (1 / β₀))) / (α / 4) ≤ S₀) :
    let α_emp : ℝ := α / 4
    let γ : ℝ := 1 / (8 * (D : ℝ))
    let ξ : ℝ := α_emp * γ / 8
    let K : ℕ := Nat.ceil (10 / (γ * Real.sqrt α_emp))
    let M₀ : ℝ := Real.sqrt (D : ℝ) + Real.sqrt (2 * Real.log (1 / β₀))
    -- Step-count bounds
    ((K : ℝ) ≤ 10.1 / (γ * Real.sqrt α_emp)) ∧
    (4 / (γ * (K : ℝ) * ((K : ℝ) + 1)) < ξ / 3) ∧
    -- Event E₁ (quadratic noise)
    ((γ / 2) * ((16 / (3 * S₀ ^ 2)) * (2 * (K : ℝ) ^ 2 * (D : ℝ) +
      3 * (K : ℝ) * Real.log (1 / β₀))) < ξ / 6) ∧
    -- Events E₂ & E₃ (normalized linear & martingale noise)
    ((8 / (3 * S₀)) * M₀ < ξ / 6) ∧
    -- Event E₄ (scalar noises ν_L, ν_Z)
    (4 * M₀ / S₀ < α_emp / 16 ∧ 4 * M₀ / S₀ < 5 * α_emp / (1536 * (D : ℝ))) ∧
    -- Event E₅ (Gordon matrix operator norm)
    (8 * M₀ / (Real.sqrt 3 * S₀) < 5 * α_emp / (1024 * (D : ℝ))) ∧
    -- Combined R_AGD bound < (5/6) ξ < ξ
    (4 / (γ * (K : ℝ) * ((K : ℝ) + 1)) + ξ / 6 + ξ / 6 + ξ / 6 < (5 / 6 : ℝ) * ξ) := by
  intro α_emp γ ξ K M₀
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hαe_pos : 0 < α_emp := by dsimp [α_emp]; linarith
  have hαe_lt : α_emp < 1 / 8 := by dsimp [α_emp]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
  have hlog_pos : 0 < Real.log (1 / β₀) := Real.log_pos ((one_lt_div hβ0).mpr hβ1)
  have hM0_pos : 0 < M₀ := by dsimp [M₀]; positivity
  have hS0_pos : 0 < S₀ := lt_of_lt_of_le (by positivity) hS0
  have hsqα_pos : 0 < Real.sqrt α_emp := Real.sqrt_pos.mpr hαe_pos
  have hsqα_lt : Real.sqrt α_emp < 1 / Real.sqrt 8 := by
    have h1 : Real.sqrt α_emp < Real.sqrt (1 / 8 : ℝ) := Real.sqrt_lt_sqrt hαe_pos.le hαe_lt
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at h1
  -- Lower bound 10 / (γ √α_emp) > 452
  have h10_gt : (452 : ℝ) < 10 / (γ * Real.sqrt α_emp) := by
    have hsq8 : Real.sqrt 8 > (2.828 : ℝ) := by
      rw [gt_iff_lt, Real.lt_sqrt (by norm_num)]; norm_num
    have hγsq : γ * Real.sqrt α_emp < 1 / (16 * 2.828) := by
      have hγ_le : γ ≤ 1 / 16 := by
        dsimp [γ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hsq_lt2 : Real.sqrt α_emp < 1 / 2.828 := by
        calc Real.sqrt α_emp < 1 / Real.sqrt 8 := hsqα_lt
          _ < 1 / 2.828 := one_div_lt_one_div_of_lt (by norm_num) hsq8
      calc γ * Real.sqrt α_emp ≤ (1 / 16 : ℝ) * Real.sqrt α_emp :=
            mul_le_mul_of_nonneg_right hγ_le hsqα_pos.le
        _ < (1 / 16 : ℝ) * (1 / 2.828) := mul_lt_mul_of_pos_left hsq_lt2 (by norm_num)
        _ = 1 / (16 * 2.828) := by ring
    rw [lt_div_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hγsq (by norm_num : (0 : ℝ) < 452)
    linarith
  have hK_ge : 10 / (γ * Real.sqrt α_emp) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_lt_add1 : (K : ℝ) < 10 / (γ * Real.sqrt α_emp) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
  have hK_le : (K : ℝ) ≤ 10.1 / (γ * Real.sqrt α_emp) := by
    have h1 : (1 : ℝ) < 0.1 * (10 / (γ * Real.sqrt α_emp)) := by linarith
    have h2 : 10 / (γ * Real.sqrt α_emp) + 0.1 * (10 / (γ * Real.sqrt α_emp)) =
        11 / (γ * Real.sqrt α_emp) := by ring
    have h3 : (1 : ℝ) ≤ 0.1 / (γ * Real.sqrt α_emp) := by
      have : (0.1 : ℝ) * (452 : ℝ) < 0.1 * (10 / (γ * Real.sqrt α_emp)) := by linarith
      have : (0.1 : ℝ) * (10 / (γ * Real.sqrt α_emp)) = 1 / (γ * Real.sqrt α_emp) := by ring
      have : (10 : ℝ) < 1 / (γ * Real.sqrt α_emp) := by linarith
      have : 0.1 / (γ * Real.sqrt α_emp) = 0.1 * (1 / (γ * Real.sqrt α_emp)) := by ring
      linarith
    have h4 : 10 / (γ * Real.sqrt α_emp) + 0.1 / (γ * Real.sqrt α_emp) =
        10.1 / (γ * Real.sqrt α_emp) := by ring
    linarith
  have hK_808 : (K : ℝ) ≤ 80.8 * (D : ℝ) / Real.sqrt α_emp := by
    have heq : 10.1 / (γ * Real.sqrt α_emp) = 80.8 * (D : ℝ) / Real.sqrt α_emp := by
      dsimp [γ]; field_simp [hD_pos.ne', hsqα_pos.ne']; ring
    rwa [heq] at hK_le
  -- Bound 4 / (γ K (K + 1)) < ξ / 3
  have hdet_lt : 4 / (γ * (K : ℝ) * ((K : ℝ) + 1)) < ξ / 3 := by
    have hK2 : 100 / (γ ^ 2 * α_emp) ≤ (K : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hK_ge 2
      have hlhs : (10 / (γ * Real.sqrt α_emp)) ^ 2 = 100 / (γ ^ 2 * α_emp) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hαe_pos.le]; norm_num
      rwa [hlhs] at hsq
    have hdenom : 100 / (γ * α_emp) < γ * (K : ℝ) * ((K : ℝ) + 1) := by
      have h1 : γ * (K : ℝ) ^ 2 < γ * (K : ℝ) * ((K : ℝ) + 1) := by nlinarith only [hγ_pos, hK_pos]
      have h2 : 100 / (γ * α_emp) ≤ γ * (K : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hK2 hγ_pos.le
        have heq : γ * (100 / (γ ^ 2 * α_emp)) = 100 / (γ * α_emp) := by
          field_simp [hγ_pos.ne', hαe_pos.ne']
        rwa [heq] at this
      linarith
    calc 4 / (γ * (K : ℝ) * ((K : ℝ) + 1))
        < 4 / (100 / (γ * α_emp)) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) hdenom
      _ = 4 * α_emp * γ / 100 := by field_simp [hγ_pos.ne', hαe_pos.ne']
      _ < ξ / 3 := by dsimp [ξ]; linarith [mul_pos hαe_pos hγ_pos]
  -- S₀² lower bound using M₀² ≥ D + 2 ln(1/β₀)
  have hM0_sq : (D : ℝ) + 2 * Real.log (1 / β₀) ≤ M₀ ^ 2 := by
    dsimp [M₀]
    have h1 := Real.sq_sqrt hD_pos.le
    have h2 := Real.sq_sqrt (show 0 ≤ 2 * Real.log (1 / β₀) by positivity)
    have h3 : 0 ≤ Real.sqrt (D : ℝ) * Real.sqrt (2 * Real.log (1 / β₀)) := by positivity
    nlinarith only [h1, h2, h3]
  have hS0_sq : 1300 ^ 2 * (D : ℝ) ^ 2 * ((D : ℝ) + 2 * Real.log (1 / β₀)) / α_emp ^ 2 ≤ S₀ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hS0 2
    have h1 : (1300 * (D : ℝ) * M₀ / α_emp) ^ 2 = 1300 ^ 2 * (D : ℝ) ^ 2 * M₀ ^ 2 / α_emp ^ 2 := by
      ring
    rw [h1] at hsq
    refine le_trans ?_ hsq
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM0_sq (by positivity)) (by positivity)
  -- Event E₁
  have hE1 : (γ / 2) * ((16 / (3 * S₀ ^ 2)) * (2 * (K : ℝ) ^ 2 * (D : ℝ) +
      3 * (K : ℝ) * Real.log (1 / β₀))) < ξ / 6 := by
    have h2K2D : 2 * (K : ℝ) ^ 2 * (D : ℝ) ≤ 13120 * (D : ℝ) ^ 3 / α_emp := by
      have hsq := pow_le_pow_left₀ hK_pos.le hK_808 2
      rw [div_pow, Real.sq_sqrt hαe_pos.le] at hsq
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2)) hD_pos.le
      have hrhs : 2 * ((80.8 * (D : ℝ)) ^ 2 / α_emp) * (D : ℝ) ≤ 13120 * (D : ℝ) ^ 3 / α_emp := by
        rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hαe_pos]
        have hD3 : 0 < (D : ℝ) ^ 3 := pow_pos hD_pos 3
        have heq : 2 * (80.8 * (D : ℝ)) ^ 2 * (D : ℝ) = 13057.28 * (D : ℝ) ^ 3 := by ring
        linarith
      exact hmul.trans hrhs
    have h3Klog : 3 * (K : ℝ) * Real.log (1 / β₀) ≤ 243 * (D : ℝ) * Real.log (1 / β₀) / α_emp := by
      have hsqα_le1 : Real.sqrt α_emp ≤ 1 := by
        rw [Real.sqrt_le_one]; linarith
      have hK_le_a : (K : ℝ) ≤ 80.8 * (D : ℝ) / α_emp := by
        calc (K : ℝ) ≤ 80.8 * (D : ℝ) / Real.sqrt α_emp := hK_808
          _ ≤ 80.8 * (D : ℝ) / α_emp := by
              rw [div_le_div_iff₀ hsqα_pos hαe_pos]
              have hle_sq : α_emp ≤ Real.sqrt α_emp := by
                have := mul_le_mul_of_nonneg_left hsqα_le1 hsqα_pos.le
                rwa [Real.mul_self_sqrt hαe_pos.le, mul_one] at this
              exact mul_le_mul_of_nonneg_left hle_sq (by positivity)
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK_le_a (by norm_num : (0 : ℝ) ≤ 3)) hlog_pos.le
      refine hmul.trans ?_
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hαe_pos]
      have hDlog : 0 < (D : ℝ) * Real.log (1 / β₀) := mul_pos hD_pos hlog_pos
      have heq : 3 * (80.8 * (D : ℝ)) * Real.log (1 / β₀) = 242.4 * ((D : ℝ) * Real.log (1 / β₀)) := by ring
      linarith
    have hsum_le : 2 * (K : ℝ) ^ 2 * (D : ℝ) + 3 * (K : ℝ) * Real.log (1 / β₀) ≤
        (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀)) / α_emp := by
      rw [add_div]; linarith
    have hnum_lt : 128 * (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀)) <
        1300 ^ 2 * (D : ℝ) ^ 2 * ((D : ℝ) + 2 * Real.log (1 / β₀)) := by
      have hD3 : 0 < (D : ℝ) ^ 3 := pow_pos hD_pos 3
      have hDlog : 0 < (D : ℝ) * Real.log (1 / β₀) := mul_pos hD_pos hlog_pos
      have hD2log : (D : ℝ) * Real.log (1 / β₀) ≤ (D : ℝ) ^ 2 * Real.log (1 / β₀) := by
        have : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith only [hD_ge2]
        exact mul_le_mul_of_nonneg_right this hlog_pos.le
      have hl : 128 * (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀)) =
          1679360 * (D : ℝ) ^ 3 + 31104 * ((D : ℝ) * Real.log (1 / β₀)) := by ring
      have hr : 1300 ^ 2 * (D : ℝ) ^ 2 * ((D : ℝ) + 2 * Real.log (1 / β₀)) =
          1690000 * (D : ℝ) ^ 3 + 3380000 * ((D : ℝ) ^ 2 * Real.log (1 / β₀)) := by ring
      linarith
    have hquot : (128 * (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀))) /
        (S₀ ^ 2 * α_emp) < α_emp := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hS0_sq (pow_pos hαe_pos 2).le
      rw [div_mul_cancel₀ _ (pow_pos hαe_pos 2).ne'] at hmul
      have h1 : α_emp * (S₀ ^ 2 * α_emp) = S₀ ^ 2 * α_emp ^ 2 := by ring
      linarith
    have hscale : (γ / 2) * ((16 / (3 * S₀ ^ 2)) *
        ((13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀)) / α_emp)) =
        (γ / 48) * ((128 * (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀))) /
          (S₀ ^ 2 * α_emp)) := by
      field_simp [hS0_pos.ne', hαe_pos.ne']; ring
    have hle1 : (γ / 2) * ((16 / (3 * S₀ ^ 2)) * (2 * (K : ℝ) ^ 2 * (D : ℝ) +
        3 * (K : ℝ) * Real.log (1 / β₀))) ≤
        (γ / 48) * ((128 * (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀))) /
          (S₀ ^ 2 * α_emp)) := by
      rw [← hscale]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
    have hlt2 : (γ / 48) * ((128 * (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀))) /
        (S₀ ^ 2 * α_emp)) < ξ / 6 := by
      have hξ6 : ξ / 6 = (γ / 48) * α_emp := by dsimp [ξ]; ring
      rw [hξ6]
      exact mul_lt_mul_of_pos_left hquot (by positivity)
    exact lt_of_le_of_lt hle1 hlt2
  -- Ratio bound M₀ / S₀ ≤ α_emp / (1300 D)
  have hM0_div_S0 : M₀ / S₀ ≤ α_emp / (1300 * (D : ℝ)) := by
    rw [div_le_div_iff₀ hS0_pos (by positivity)]
    have h1 := (div_le_iff₀ hαe_pos).mp hS0
    linarith
  have hαD_pos : 0 < α_emp * (D : ℝ) := mul_pos hαe_pos hD_pos
  -- Events E₂ & E₃
  have hE23 : (8 / (3 * S₀)) * M₀ < ξ / 6 := by
    have hlhs : (8 / (3 * S₀)) * M₀ = (8 / 3) * (M₀ / S₀) := by ring
    have hξ6 : ξ / 6 = α_emp / (384 * (D : ℝ)) := by dsimp [ξ, γ]; field_simp [hD_pos.ne']; ring
    rw [hlhs, hξ6]
    calc (8 / 3 : ℝ) * (M₀ / S₀)
        ≤ (8 / 3 : ℝ) * (α_emp / (1300 * (D : ℝ))) := mul_le_mul_of_nonneg_left hM0_div_S0 (by norm_num)
      _ < α_emp / (384 * (D : ℝ)) := by
          rw [show (8 / 3 : ℝ) * (α_emp / (1300 * (D : ℝ))) = (8 * α_emp) / (3900 * (D : ℝ)) by ring,
              div_lt_div_iff₀ (by positivity) (by positivity)]
          have h1 : 8 * α_emp * (384 * (D : ℝ)) = 3072 * (α_emp * (D : ℝ)) := by ring
          have h2 : α_emp * (3900 * (D : ℝ)) = 3900 * (α_emp * (D : ℝ)) := by ring
          linarith
  -- Event E₄
  have hE4 : 4 * M₀ / S₀ < α_emp / 16 ∧ 4 * M₀ / S₀ < 5 * α_emp / (1536 * (D : ℝ)) := by
    have hle : 4 * M₀ / S₀ ≤ 4 * (α_emp / (1300 * (D : ℝ))) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hM0_div_S0 (by norm_num)
    constructor
    · calc 4 * M₀ / S₀ ≤ 4 * (α_emp / (1300 * (D : ℝ))) := hle
        _ < α_emp / 16 := by
            rw [show 4 * (α_emp / (1300 * (D : ℝ))) = α_emp / (325 * (D : ℝ)) by ring,
                div_lt_div_iff₀ (by positivity) (by norm_num)]
            have : 16 * α_emp < 325 * (α_emp * (D : ℝ)) := by nlinarith only [hαe_pos, hD_ge2]
            linarith
    · calc 4 * M₀ / S₀ ≤ 4 * (α_emp / (1300 * (D : ℝ))) := hle
        _ < 5 * α_emp / (1536 * (D : ℝ)) := by
            rw [show 4 * (α_emp / (1300 * (D : ℝ))) = α_emp / (325 * (D : ℝ)) by ring,
                div_lt_div_iff₀ (by positivity) (by positivity)]
            have h1 : α_emp * (1536 * (D : ℝ)) = 1536 * (α_emp * (D : ℝ)) := by ring
            have h2 : 5 * α_emp * (325 * (D : ℝ)) = 1625 * (α_emp * (D : ℝ)) := by ring
            linarith
  -- Event E₅ (Gordon)
  have hE5 : 8 * M₀ / (Real.sqrt 3 * S₀) < 5 * α_emp / (1024 * (D : ℝ)) := by
    have hsq3 : (1.732 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h1 : 8 * M₀ / (Real.sqrt 3 * S₀) = (8 / Real.sqrt 3) * (M₀ / S₀) := by ring
    rw [h1]
    calc (8 / Real.sqrt 3) * (M₀ / S₀)
        ≤ (8 / Real.sqrt 3) * (α_emp / (1300 * (D : ℝ))) :=
          mul_le_mul_of_nonneg_left hM0_div_S0 (by positivity)
      _ < (8 / 1.732) * (α_emp / (1300 * (D : ℝ))) := by
          gcongr
      _ < 5 * α_emp / (1024 * (D : ℝ)) := by
          rw [show (8 / (1.732 : ℝ)) * (α_emp / (1300 * (D : ℝ))) =
              (8 * α_emp) / (1.732 * 1300 * (D : ℝ)) by ring,
              div_lt_div_iff₀ (by positivity) (by positivity)]
          have hl : 8 * α_emp * (1024 * (D : ℝ)) = 8192 * (α_emp * (D : ℝ)) := by ring
          have hr : 5 * α_emp * (1.732 * 1300 * (D : ℝ)) = 11258 * (α_emp * (D : ℝ)) := by ring
          linarith
  refine ⟨hK_le, hdet_lt, hE1, hE23, hE4, hE5, ?_⟩
  linarith

/-- **Table 2 — Discrete Gaussian with Certified Rational Variance Calibration (`ρ / ρ' ≤ 1.001`)**:
under the exact same constant-`1300` threshold (`S₀ ≥ 1300 D M₀ / α_emp`) and rational calibration
factor `cal = ρ / ρ' ∈ [1, 1.001]` (Remark 2, `rem:bit-privacy`), ALL FIVE events `E₁`–`E₅`
(including the sharp `1/4`-net bound `2.58 σ'_M M₀`) still hold strictly! -/
theorem table2_constant_1300_discrete {D : ℕ} (hD : 2 ≤ D)
    {α β₀ S₀ cal : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 < β₀) (hβ1 : β₀ < 1)
    (_hcal1 : 1 ≤ cal) (hcal2 : cal ≤ 1.001)
    (hS0 : 1300 * (D : ℝ) * (Real.sqrt (D : ℝ) + Real.sqrt (2 * Real.log (1 / β₀))) / (α / 4) ≤ S₀) :
    let α_emp : ℝ := α / 4
    let γ : ℝ := 1 / (8 * (D : ℝ))
    let ξ : ℝ := α_emp * γ / 8
    let K : ℕ := Nat.ceil (10 / (γ * Real.sqrt α_emp))
    let M₀ : ℝ := Real.sqrt (D : ℝ) + Real.sqrt (2 * Real.log (1 / β₀))
    -- Event E₁ (discrete quadratic noise: 128 * 1.001 * 13120 < 1300²)
    (cal * (γ / 2) * ((16 / (3 * S₀ ^ 2)) * (2 * (K : ℝ) ^ 2 * (D : ℝ) +
      3 * (K : ℝ) * Real.log (1 / β₀))) < ξ / 6) ∧
    -- Events E₂ & E₃ (discrete normalized linear & martingale noise)
    (Real.sqrt cal * (8 / (3 * S₀)) * M₀ < ξ / 6) ∧
    -- Event E₄ (discrete scalar noises)
    (Real.sqrt cal * (4 * M₀ / S₀) < α_emp / 16 ∧
      Real.sqrt cal * (4 * M₀ / S₀) < 5 * α_emp / (1536 * (D : ℝ))) ∧
    -- Event E₅ (discrete sharp 1/4-net operator norm: 2.58 * 4 √1.001 / (1300 √3) < 5/1024)
    (2.58 * (4 * Real.sqrt cal / (Real.sqrt 3 * S₀)) * M₀ < 5 * α_emp / (1024 * (D : ℝ))) := by
  intro α_emp γ ξ K M₀
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hαe_pos : 0 < α_emp := by dsimp [α_emp]; linarith
  have hαe_lt : α_emp < 1 / 8 := by dsimp [α_emp]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hlog_pos : 0 < Real.log (1 / β₀) := Real.log_pos ((one_lt_div hβ0).mpr hβ1)
  have hM0_pos : 0 < M₀ := by dsimp [M₀]; positivity
  have hS0_pos : 0 < S₀ := lt_of_lt_of_le (by positivity) hS0
  have hsqcal_le : Real.sqrt cal ≤ 1.0005 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hM0_div_S0 : M₀ / S₀ ≤ α_emp / (1300 * (D : ℝ)) := by
    rw [div_le_div_iff₀ hS0_pos (by positivity)]
    have h1 := (div_le_iff₀ hαe_pos).mp hS0
    linarith
  have hcont := table2_constant_1300_continuous hD hα0 hα1 hβ0 hβ1 hS0
  have hK_le : (K : ℝ) ≤ 10.1 / (γ * Real.sqrt α_emp) := hcont.1
  have hsqα_pos : 0 < Real.sqrt α_emp := Real.sqrt_pos.mpr hαe_pos
  have hK_808 : (K : ℝ) ≤ 80.8 * (D : ℝ) / Real.sqrt α_emp := by
    have heq : 10.1 / (γ * Real.sqrt α_emp) = 80.8 * (D : ℝ) / Real.sqrt α_emp := by
      dsimp [γ]; field_simp [hD_pos.ne', hsqα_pos.ne']; ring
    rwa [heq] at hK_le
  have hM0_sq : (D : ℝ) + 2 * Real.log (1 / β₀) ≤ M₀ ^ 2 := by
    dsimp [M₀]
    have h1 := Real.sq_sqrt hD_pos.le
    have h2 := Real.sq_sqrt (show 0 ≤ 2 * Real.log (1 / β₀) by positivity)
    have h3 : 0 ≤ Real.sqrt (D : ℝ) * Real.sqrt (2 * Real.log (1 / β₀)) := by positivity
    nlinarith only [h1, h2, h3]
  have hS0_sq : 1300 ^ 2 * (D : ℝ) ^ 2 * ((D : ℝ) + 2 * Real.log (1 / β₀)) / α_emp ^ 2 ≤ S₀ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hS0 2
    have h1 : (1300 * (D : ℝ) * M₀ / α_emp) ^ 2 = 1300 ^ 2 * (D : ℝ) ^ 2 * M₀ ^ 2 / α_emp ^ 2 := by ring
    rw [h1] at hsq
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM0_sq (by positivity)) (by positivity)).trans hsq
  have hαD_pos : 0 < α_emp * (D : ℝ) := mul_pos hαe_pos hD_pos
  -- Event E₁ (discrete): 128 * 1.001 * 13120 = 1681039.36 < 1690000 = 1300²
  have hE1 : cal * (γ / 2) * ((16 / (3 * S₀ ^ 2)) * (2 * (K : ℝ) ^ 2 * (D : ℝ) +
      3 * (K : ℝ) * Real.log (1 / β₀))) < ξ / 6 := by
    have h2K2D : 2 * (K : ℝ) ^ 2 * (D : ℝ) ≤ 13120 * (D : ℝ) ^ 3 / α_emp := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_808 2
      rw [div_pow, Real.sq_sqrt hαe_pos.le] at hsq
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2)) hD_pos.le
      refine hmul.trans ?_
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hαe_pos]
      have hD3 : 0 < (D : ℝ) ^ 3 := pow_pos hD_pos 3
      have heq : 2 * (80.8 * (D : ℝ)) ^ 2 * (D : ℝ) = 13057.28 * (D : ℝ) ^ 3 := by ring
      linarith
    have h3Klog : 3 * (K : ℝ) * Real.log (1 / β₀) ≤ 243 * (D : ℝ) * Real.log (1 / β₀) / α_emp := by
      have hsqα_le1 : Real.sqrt α_emp ≤ 1 := by rw [Real.sqrt_le_one]; linarith
      have hK_le_a : (K : ℝ) ≤ 80.8 * (D : ℝ) / α_emp := by
        calc (K : ℝ) ≤ 80.8 * (D : ℝ) / Real.sqrt α_emp := hK_808
          _ ≤ 80.8 * (D : ℝ) / α_emp := by
              rw [div_le_div_iff₀ hsqα_pos hαe_pos]
              have hle_sq : α_emp ≤ Real.sqrt α_emp := by
                have := mul_le_mul_of_nonneg_left hsqα_le1 hsqα_pos.le
                rwa [Real.mul_self_sqrt hαe_pos.le, mul_one] at this
              exact mul_le_mul_of_nonneg_left hle_sq (by positivity)
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hK_le_a (by norm_num : (0 : ℝ) ≤ 3)) hlog_pos.le
      refine hmul.trans ?_
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hαe_pos]
      have hDlog : 0 < (D : ℝ) * Real.log (1 / β₀) := mul_pos hD_pos hlog_pos
      have heq : 3 * (80.8 * (D : ℝ)) * Real.log (1 / β₀) = 242.4 * ((D : ℝ) * Real.log (1 / β₀)) := by ring
      linarith
    have hsum_le : 2 * (K : ℝ) ^ 2 * (D : ℝ) + 3 * (K : ℝ) * Real.log (1 / β₀) ≤
        (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀)) / α_emp := by
      rw [add_div]; linarith
    have hnum_lt : 128 * 1.001 * (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀)) <
        1300 ^ 2 * (D : ℝ) ^ 2 * ((D : ℝ) + 2 * Real.log (1 / β₀)) := by
      have hD3 : 0 < (D : ℝ) ^ 3 := pow_pos hD_pos 3
      have hDlog : 0 < (D : ℝ) * Real.log (1 / β₀) := mul_pos hD_pos hlog_pos
      have hD2log : (D : ℝ) * Real.log (1 / β₀) ≤ (D : ℝ) ^ 2 * Real.log (1 / β₀) := by
        have : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith only [hD_ge2]
        exact mul_le_mul_of_nonneg_right this hlog_pos.le
      have hl : 128 * 1.001 * (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀)) =
          1681039.36 * (D : ℝ) ^ 3 + 31135.104 * ((D : ℝ) * Real.log (1 / β₀)) := by ring
      have hr : 1300 ^ 2 * (D : ℝ) ^ 2 * ((D : ℝ) + 2 * Real.log (1 / β₀)) =
          1690000 * (D : ℝ) ^ 3 + 3380000 * ((D : ℝ) ^ 2 * Real.log (1 / β₀)) := by ring
      linarith
    have hquot : (128 * 1.001 * (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀))) /
        (S₀ ^ 2 * α_emp) < α_emp := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hS0_sq (pow_pos hαe_pos 2).le
      rw [div_mul_cancel₀ _ (pow_pos hαe_pos 2).ne'] at hmul
      have h1 : α_emp * (S₀ ^ 2 * α_emp) = S₀ ^ 2 * α_emp ^ 2 := by ring
      linarith
    have hscale : 1.001 * (γ / 2) * ((16 / (3 * S₀ ^ 2)) *
        ((13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀)) / α_emp)) =
        (γ / 48) * ((128 * 1.001 * (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀))) /
          (S₀ ^ 2 * α_emp)) := by
      field_simp [hS0_pos.ne', hαe_pos.ne']; ring
    have hle1 : cal * (γ / 2) * ((16 / (3 * S₀ ^ 2)) * (2 * (K : ℝ) ^ 2 * (D : ℝ) +
        3 * (K : ℝ) * Real.log (1 / β₀))) ≤
        (γ / 48) * ((128 * 1.001 * (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀))) /
          (S₀ ^ 2 * α_emp)) := by
      rw [← hscale]
      refine mul_le_mul (mul_le_mul_of_nonneg_right hcal2 (by positivity))
        (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity) (by positivity)
    have hlt2 : (γ / 48) * ((128 * 1.001 * (13120 * (D : ℝ) ^ 3 + 243 * (D : ℝ) * Real.log (1 / β₀))) /
        (S₀ ^ 2 * α_emp)) < ξ / 6 := by
      have hξ6 : ξ / 6 = (γ / 48) * α_emp := by dsimp [ξ]; ring
      rw [hξ6]
      exact mul_lt_mul_of_pos_left hquot (by positivity)
    exact lt_of_le_of_lt hle1 hlt2
  -- Events E₂ & E₃ (discrete)
  have hE23 : Real.sqrt cal * (8 / (3 * S₀)) * M₀ < ξ / 6 := by
    have hlhs : Real.sqrt cal * (8 / (3 * S₀)) * M₀ = (8 * Real.sqrt cal / 3) * (M₀ / S₀) := by ring
    have hξ6 : ξ / 6 = α_emp / (384 * (D : ℝ)) := by dsimp [ξ, γ]; field_simp [hD_pos.ne']; ring
    rw [hlhs, hξ6]
    calc (8 * Real.sqrt cal / 3) * (M₀ / S₀)
        ≤ (8 * 1.0005 / 3) * (α_emp / (1300 * (D : ℝ))) :=
          mul_le_mul (by linarith) hM0_div_S0 (by positivity) (by norm_num)
      _ < α_emp / (384 * (D : ℝ)) := by
          rw [show (8 * (1.0005 : ℝ) / 3) * (α_emp / (1300 * (D : ℝ))) =
              (8 * 1.0005 * α_emp) / (3900 * (D : ℝ)) by ring,
              div_lt_div_iff₀ (by positivity) (by positivity)]
          have hl : 8 * 1.0005 * α_emp * (384 * (D : ℝ)) = 3073.536 * (α_emp * (D : ℝ)) := by ring
          have hr : α_emp * (3900 * (D : ℝ)) = 3900 * (α_emp * (D : ℝ)) := by ring
          linarith
  -- Event E₄ (discrete)
  have hE4 : Real.sqrt cal * (4 * M₀ / S₀) < α_emp / 16 ∧
      Real.sqrt cal * (4 * M₀ / S₀) < 5 * α_emp / (1536 * (D : ℝ)) := by
    have hle : Real.sqrt cal * (4 * M₀ / S₀) ≤ (4 * 1.0005) * (α_emp / (1300 * (D : ℝ))) := by
      rw [show Real.sqrt cal * (4 * M₀ / S₀) = (4 * Real.sqrt cal) * (M₀ / S₀) by ring]
      exact mul_le_mul (by linarith) hM0_div_S0 (by positivity) (by norm_num)
    constructor
    · calc Real.sqrt cal * (4 * M₀ / S₀) ≤ (4 * 1.0005) * (α_emp / (1300 * (D : ℝ))) := hle
        _ < α_emp / 16 := by
            rw [show (4 * (1.0005 : ℝ)) * (α_emp / (1300 * (D : ℝ))) =
                (4 * 1.0005 * α_emp) / (1300 * (D : ℝ)) by ring,
                div_lt_div_iff₀ (by positivity) (by norm_num)]
            have : 4 * 1.0005 * α_emp * 16 < 1300 * (α_emp * (D : ℝ)) := by
              nlinarith only [hαe_pos, hD_ge2]
            linarith
    · calc Real.sqrt cal * (4 * M₀ / S₀) ≤ (4 * 1.0005) * (α_emp / (1300 * (D : ℝ))) := hle
        _ < 5 * α_emp / (1536 * (D : ℝ)) := by
            rw [show (4 * (1.0005 : ℝ)) * (α_emp / (1300 * (D : ℝ))) =
                (4 * 1.0005 * α_emp) / (1300 * (D : ℝ)) by ring,
                div_lt_div_iff₀ (by positivity) (by positivity)]
            have hl : 4 * 1.0005 * α_emp * (1536 * (D : ℝ)) = 6147.072 * (α_emp * (D : ℝ)) := by ring
            have hr : 5 * α_emp * (1300 * (D : ℝ)) = 6500 * (α_emp * (D : ℝ)) := by ring
            linarith
  -- Event E₅ (discrete sharp 1/4-net)
  have hE5 : 2.58 * (4 * Real.sqrt cal / (Real.sqrt 3 * S₀)) * M₀ <
      5 * α_emp / (1024 * (D : ℝ)) := by
    have hsq3 : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlhs : 2.58 * (4 * Real.sqrt cal / (Real.sqrt 3 * S₀)) * M₀ =
        (2.58 * 4 * Real.sqrt cal / Real.sqrt 3) * (M₀ / S₀) := by ring
    rw [hlhs]
    calc (2.58 * 4 * Real.sqrt cal / Real.sqrt 3) * (M₀ / S₀)
        ≤ (2.58 * 4 * 1.0005 / Real.sqrt 3) * (α_emp / (1300 * (D : ℝ))) := by
          refine mul_le_mul ?_ hM0_div_S0 (by positivity) (by positivity)
          exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ < (2.58 * 4 * 1.0005 / 1.732) * (α_emp / (1300 * (D : ℝ))) := by gcongr
      _ < 5 * α_emp / (1024 * (D : ℝ)) := by
          rw [show (2.58 * 4 * (1.0005 : ℝ) / 1.732) * (α_emp / (1300 * (D : ℝ))) =
              (2.58 * 4 * 1.0005 * α_emp) / (1.732 * 1300 * (D : ℝ)) by ring,
              div_lt_div_iff₀ (by positivity) (by positivity)]
          have hl : 2.58 * 4 * 1.0005 * α_emp * (1024 * (D : ℝ)) = 10572.96384 * (α_emp * (D : ℝ)) := by ring
          have hr : 5 * α_emp * (1.732 * 1300 * (D : ℝ)) = 11258 * (α_emp * (D : ℝ)) := by ring
          linarith
  exact ⟨hE1, hE23, hE4, hE5⟩

/-! ### 4.3 Main Theorem 2 (`thm:main` — Connected Adaptive Execution Law, Parts 1 & 2, PAC Learning) -/

/-- Prescribed inner linear-coupling step count `K = ⌈10 / (γ √α_emp)⌉` from Algorithm 1 line 1
(`γ = 1/(8D)`, `α_emp = α/4`). -/
noncomputable def alg1InnerSteps (D : ℕ) (α : ℝ) : ℕ :=
  Nat.ceil (10 / ((1 / (8 * (D : ℝ))) * Real.sqrt (α / 4)))

lemma alg1InnerSteps_pos {D : ℕ} (hD : 2 ≤ D) {α : ℝ} (hα0 : 0 < α) :
    0 < alg1InnerSteps D α := by
  unfold alg1InnerSteps
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  exact Nat.ceil_pos.mpr (by positivity)

/-- Explicit constant-`1300` sample complexity threshold from Eq. (10) of `prob06_book.tex`:
`n ≥ 1300 D √R M₀ / (α_emp √ρ)` with `R = roundCount D ρ₀`, `β₀ = β / (10 R)`,
`M₀ = √D + √(2 ln(1 / β₀))`, and `ρ = rhoBudget ε δ`. -/
noncomputable def alg1SampleThreshold (D : ℕ) (α β ε δ ρ₀ : ℝ) : ℝ :=
  let R : ℕ := roundCount D ρ₀
  let α_emp : ℝ := α / 4
  let ρ : ℝ := rhoBudget ε δ
  let β₀ : ℝ := β / (10 * (R : ℝ))
  let M₀ : ℝ := Real.sqrt (D : ℝ) + Real.sqrt (2 * Real.log (1 / β₀))
  1300 * (D : ℝ) * Real.sqrt (R : ℝ) * M₀ / (α_emp * Real.sqrt ρ)

/-- Helper: exceeding `alg1SampleThreshold` implies the Table 2 signal-to-noise bound
`S₀ = n √ρ / √R ≥ 1300 D M₀ / α_emp`. -/
lemma alg1SampleThreshold_implies_S0 {D n : ℕ} (hD : 2 ≤ D)
    {α β ε δ ρ₀ : ℝ} (hα0 : 0 < α) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1)
    (hn_thresh : alg1SampleThreshold D α β ε δ ρ₀ ≤ (n : ℝ)) :
    let R : ℕ := roundCount D ρ₀
    let β₀ : ℝ := β / (10 * (R : ℝ))
    let M₀ : ℝ := Real.sqrt (D : ℝ) + Real.sqrt (2 * Real.log (1 / β₀))
    let S₀ : ℝ := (n : ℝ) * Real.sqrt (rhoBudget ε δ) / Real.sqrt (R : ℝ)
    1300 * (D : ℝ) * M₀ / (α / 4) ≤ S₀ := by
  intro R β₀ M₀ S₀
  have hR_ge1 : 1 ≤ R := (roundCount_props (show 1 ≤ D by omega) hρ0 hρ1).1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hsqR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr hR_pos
  have hρ_pos : 0 < rhoBudget ε δ := (rhoBudget_props hε hδ0 hδ1).1
  have hsqρ_pos : 0 < Real.sqrt (rhoBudget ε δ) := Real.sqrt_pos.mpr hρ_pos
  have hαe_pos : 0 < α / 4 := by linarith
  have h1 : 1300 * (D : ℝ) * Real.sqrt (R : ℝ) * M₀ ≤ (n : ℝ) * (α / 4 * Real.sqrt (rhoBudget ε δ)) :=
    (div_le_iff₀ (mul_pos hαe_pos hsqρ_pos)).mp hn_thresh
  dsimp [S₀]
  rw [div_le_div_iff₀ hαe_pos hsqR_pos]
  linarith

/-- Prescribed `Alg1PrivacySpec` instantiated directly from Algorithm 1's public parameters
(`γ = 1/(8D)`, `K = alg1InnerSteps D α`, `R = roundCount D ρ₀`, `ρ_round = rhoBudget ε δ / R`). -/
noncomputable def alg1PrescribedSpec {D n : ℕ} (hD : 2 ≤ D) (hn : 0 < n)
    {α ε δ ρ₀ : ℝ} (hα0 : 0 < α) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) :
    Alg1PrivacySpec D n (alg1InnerSteps D α) (roundCount D ρ₀) where
  γ := 1 / (8 * (D : ℝ))
  ρ_round := rhoBudget ε δ / (roundCount D ρ₀ : ℝ)
  hn := hn
  hK := alg1InnerSteps_pos hD hα0
  hR := (roundCount_props (show 1 ≤ D by omega) hρ0 hρ1).1
  hρ_pos := div_pos (rhoBudget_props hε hδ0 hδ1).1
    (Nat.cast_pos.mpr (roundCount_props (show 1 ≤ D by omega) hρ0 hρ1).1)

/-! #### Deterministic Prefix, Noise, and `LCTrajectory` Extraction from Actual Transcripts -/

/-- Prefix of an `R`-round transcript up to round `m ≤ R`. -/
def trPrefix {D K R : ℕ} (tr : Fin R → RoundTranscript D K) (m : ℕ) (hm : m ≤ R) :
    Fin m → RoundTranscript D K :=
  fun j => tr ⟨j.val, lt_of_lt_of_le j.isLt hm⟩

/-- Public state of Algorithm 1 at step `m ≤ R` of transcript `tr`. -/
noncomputable def alg1StateAt {D K R : ℕ} (γ α_emp τ_shift : ℝ)
    (tr : Fin R → RoundTranscript D K) (m : ℕ) (hm : m ≤ R) : Alg1PubState D :=
  alg1State γ α_emp τ_shift m (trPrefix tr m hm)

/-- Public adaptive basis `B_m` at step `m ≤ R` of transcript `tr`. -/
noncomputable def alg1BasisAt {D K R : ℕ} (γ α_emp τ_shift : ℝ)
    (tr : Fin R → RoundTranscript D K) (m : ℕ) (hm : m ≤ R) : Matrix (Fin D) (Fin D) ℝ :=
  alg1Basis γ α_emp τ_shift m (trPrefix tr m hm)

lemma alg1StateAt_succ {D K R : ℕ} (γ α_emp τ_shift : ℝ)
    (tr : Fin R → RoundTranscript D K) (m : ℕ) (hm : m + 1 ≤ R) :
    alg1StateAt γ α_emp τ_shift tr (m + 1) hm =
      alg1StateStep γ α_emp τ_shift
        (alg1StateAt γ α_emp τ_shift tr m (by omega)) (tr ⟨m, hm⟩) := by
  unfold alg1StateAt
  simp only [alg1State]
  have hinit : Fin.init (trPrefix tr (m + 1) hm) = trPrefix tr m (by omega) := by
    funext j; rfl
  have hlast : trPrefix tr (m + 1) hm (Fin.last m) = tr ⟨m, hm⟩ := rfl
  rw [hinit, hlast]

/-- Extracted Access-1 gradient noise `ξ_k = g̃_k - ∇Ψ_γ(x_{k+1}; S̃)` in round `r` of transcript `tr`. -/
noncomputable def alg1RoundGradNoise {D n K R : ℕ} (γ α_emp τ_shift : ℝ)
    (S : Fin n → Fin D → ℝ) (tr : Fin R → RoundTranscript D K) (r : Fin R) :
    Fin K → Fin D → ℝ :=
  let B_r := alg1BasisAt γ α_emp τ_shift tr r.val r.isLt.le
  let gs := (tr r).1.1.1
  fun k => gs k - gradEmpPsi γ (precondDataset B_r S) (lcAllQueryPoints γ gs k)

/-- Extracted Access-2 scalar halting noise `ν_L = H̃ - H(y_K; S̃)` in round `r`. -/
noncomputable def alg1RoundNoiseL {D n K R : ℕ} (γ α_emp τ_shift : ℝ)
    (S : Fin n → Fin D → ℝ) (tr : Fin R → RoundTranscript D K) (r : Fin R) : ℝ :=
  let B_r := alg1BasisAt γ α_emp τ_shift tr r.val r.isLt.le
  let gs := (tr r).1.1.1
  (tr r).1.1.2 - empH γ (precondDataset B_r S) (lcState γ K gs).1

/-- Extracted Access-3 scalar dual-mass noise `ν_Z = Z̃ - Z` in round `r`. -/
noncomputable def alg1RoundNoiseZ {D n K R : ℕ} (γ α_emp τ_shift : ℝ)
    (S : Fin n → Fin D → ℝ) (tr : Fin R → RoundTranscript D K) (r : Fin R) : ℝ :=
  let B_r := alg1BasisAt γ α_emp τ_shift tr r.val r.isLt.le
  let gs := (tr r).1.1.1
  (tr r).1.2 - empDualMass γ (lcAllQueryPoints γ gs) (precondDataset B_r S)

/-- Extracted Access-4 symmetrized matrix noise `E = sym(W_0 - S_M)` in round `r`. -/
noncomputable def alg1RoundNoiseMatE {D n K R : ℕ} (γ α_emp τ_shift : ℝ)
    (S : Fin n → Fin D → ℝ) (tr : Fin R → RoundTranscript D K) (r : Fin R) :
    Matrix (Fin D) (Fin D) ℝ :=
  let B_r := alg1BasisAt γ α_emp τ_shift tr r.val r.isLt.le
  let gs := (tr r).1.1.1
  symmetrizeMat (unflattenMat (tr r).2 -
    empSecondMomentMat γ (lcAllQueryPoints γ gs) (precondDataset B_r S))

lemma alg1RoundNoiseMatE_isHermitian {D n K R : ℕ} (γ α_emp τ_shift : ℝ)
    (S : Fin n → Fin D → ℝ) (tr : Fin R → RoundTranscript D K) (r : Fin R) :
    (alg1RoundNoiseMatE γ α_emp τ_shift S tr r).IsHermitian :=
  symmetrizeMat_isHermitian _

lemma empSecondMomentMat_isHermitian {D n K : ℕ} (γ : ℝ) (xs : Fin K → Fin D → ℝ)
    (S_tilde : Fin n → Fin D → ℝ) :
    (empSecondMomentMat γ xs S_tilde).IsHermitian := by
  ext a b
  change empSecondMomentMat γ xs S_tilde b a = empSecondMomentMat γ xs S_tilde a b
  unfold empSecondMomentMat
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma symmetrizeMat_roundW0_eq {D n K R : ℕ} (γ α_emp τ_shift : ℝ)
    (S : Fin n → Fin D → ℝ) (tr : Fin R → RoundTranscript D K) (r : Fin R) :
    let B_r := alg1BasisAt γ α_emp τ_shift tr r.val r.isLt.le
    let gs := (tr r).1.1.1
    symmetrizeMat (unflattenMat (tr r).2) =
      empSecondMomentMat γ (lcAllQueryPoints γ gs) (precondDataset B_r S) +
        alg1RoundNoiseMatE γ α_emp τ_shift S tr r := by
  intro B_r gs
  have hS_sym := symmetrizeMat_eq_self_of_isHermitian
    (empSecondMomentMat_isHermitian γ (lcAllQueryPoints γ gs) (precondDataset B_r S))
  ext a b
  have h1 := congrFun (congrFun hS_sym a) b
  simp only [alg1RoundNoiseMatE, symmetrizeMat, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] at h1 ⊢
  linarith

/-- **Proved Deterministic `LCTrajectory` Reconstruction from Round `r` of Transcript `tr`**:
constructs a genuine `LCTrajectory D n K` matching `lcState` / `lcAllQueryPoints` and the
extracted noise `alg1RoundGradNoise`, eliminating the old `hGood_round` trajectory assumption! -/
noncomputable def alg1RoundTrajectory {D n K R : ℕ} (hn : 0 < n) (hK : 0 < K)
    {γ : ℝ} (hγ : 0 < γ) (α_emp τ_shift : ℝ)
    (S : Fin n → Fin D → ℝ) (tr : Fin R → RoundTranscript D K) (r : Fin R) :
    LCTrajectory D n K where
  hn := hn
  hK := hK
  γ := γ
  hγ := hγ
  S_tilde := precondDataset (alg1BasisAt γ α_emp τ_shift tr r.val r.isLt.le) S
  hnorm := fun i => precondDataset_norm_le_one _ S i
  ξ := alg1RoundGradNoise γ α_emp τ_shift S tr r
  y := fun i =>
    (lcState γ i.val (fun j : Fin i.val => (tr r).1.1.1 ⟨j.val, by omega⟩)).1
  z := fun i =>
    (lcState γ i.val (fun j : Fin i.val => (tr r).1.1.1 ⟨j.val, by omega⟩)).2
  x := lcAllQueryPoints γ (tr r).1.1.1
  hy0 := by simp [lcState]
  hz0 := by simp [lcState]
  hx_def := fun k => by
    unfold lcAllQueryPoints lcQueryPoint tauLC
    rfl
  hy_step := fun k => by
    have hgrad : gradEmpPsi γ (precondDataset (alg1BasisAt γ α_emp τ_shift tr r.val r.isLt.le) S)
          (lcAllQueryPoints γ (tr r).1.1.1 k) + alg1RoundGradNoise γ α_emp τ_shift S tr r k =
        (tr r).1.1.1 k := by
      unfold alg1RoundGradNoise; abel
    rw [hgrad]
    simp only [Fin.val_succ, lcState, Fin.last, lcAllQueryPoints, lcQueryPoint]
    rfl
  hz_step := fun k => by
    have hgrad : gradEmpPsi γ (precondDataset (alg1BasisAt γ α_emp τ_shift tr r.val r.isLt.le) S)
          (lcAllQueryPoints γ (tr r).1.1.1 k) + alg1RoundGradNoise γ α_emp τ_shift S tr r k =
        (tr r).1.1.1 k := by
      unfold alg1RoundGradNoise; abel
    rw [hgrad]
    simp only [Fin.val_succ, lcState, Fin.last, alphaLC, Fin.val_castSucc]
    rfl

/-! #### Explicit Five Per-Round Concentration Events `E₁(r)`–`E₅(r)` on Transcript Space -/

/-- Event `E₁(r)` (Laurent–Massart `χ²` quadratic gradient noise tail, Theorem 2 Step 2). -/
def alg1EventE1 {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) (α_emp τ_shift β₀ : ℝ)
    (S : Fin n → Fin D → ℝ) (r : Fin R) : Set (Fin R → RoundTranscript D K) :=
  { tr | ∑ k : Fin K, normSq (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) ≤
      (sp.varG : ℝ) * (2 * (K : ℝ) * (D : ℝ) + 3 * Real.log (1 / β₀)) }

/-- Event `E₂(r)` (Laurent–Massart `χ²_D` normalized linear gradient noise tail). -/
def alg1EventE2 {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) (α_emp τ_shift S₀ M₀ : ℝ)
    (S : Fin n → Fin D → ℝ) (r : Fin R) : Set (Fin R → RoundTranscript D K) :=
  { tr | l2Norm ((1 / bigALCPrev sp.γ K) •
      ∑ k : Fin K, alphaLC sp.γ k.val • alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) ≤
      (8 / (3 * S₀)) * M₀ }

/-- Event `E₃(r)` (Predictable inner-product subgaussian martingale Chernoff tail). -/
def alg1EventE3 {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) (α_emp τ_shift S₀ M₀ : ℝ)
    (S : Fin n → Fin D → ℝ) (r : Fin R) : Set (Fin R → RoundTranscript D K) :=
  { tr | |(1 / bigALCPrev sp.γ K) *
      ∑ k : Fin K, alphaLC sp.γ k.val *
        dot (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k)
          (lcState sp.γ k.val (fun j : Fin k.val =>
            (tr r).1.1.1 ⟨j.val, lt_trans j.isLt k.isLt⟩)).2| ≤
      (8 / (3 * S₀)) * M₀ }

/-- Event `E₄(r)` (Gaussian scalar tails for `ν_L` and `ν_Z`). -/
def alg1EventE4 {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) (α_emp τ_shift S₀ M₀ : ℝ)
    (S : Fin n → Fin D → ℝ) (r : Fin R) : Set (Fin R → RoundTranscript D K) :=
  { tr | |alg1RoundNoiseL sp.γ α_emp τ_shift S tr r| ≤ 4 * M₀ / S₀ ∧
      |alg1RoundNoiseZ sp.γ α_emp τ_shift S tr r| ≤ 4 * M₀ / S₀ }

/-- Event `E₅(r)` (Gordon Gaussian operator-norm tail for `E = sym(E_0)`). -/
def alg1EventE5 {D n K R : ℕ} (sp : Alg1PrivacySpec D n K R) (α_emp τ_shift S₀ M₀ : ℝ)
    (S : Fin n → Fin D → ℝ) (r : Fin R) : Set (Fin R → RoundTranscript D K) :=
  { tr | OpNormLe (alg1RoundNoiseMatE sp.γ α_emp τ_shift S tr r) (8 * M₀ / (Real.sqrt 3 * S₀)) }

/-- **Transport Lemma**: under `alg1SampleThreshold ≤ n`, the 5 per-round concentration events
`E₁(r)`–`E₅(r)` deterministically imply ALL FOUR noise bounds (i)–(iv) of Lemma 3 on the
reconstructed `alg1RoundTrajectory`! -/
lemma alg1_events_imply_lemma3_bounds {D n : ℕ} (hD : 2 ≤ D) (hn : 0 < n)
    {α β ε δ ρ₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1)
    (hn_thresh : alg1SampleThreshold D α β ε δ ρ₀ ≤ (n : ℝ))
    (S : Fin n → Fin D → ℝ)
    (tr : Fin (roundCount D ρ₀) → RoundTranscript D (alg1InnerSteps D α))
    (r : Fin (roundCount D ρ₀)) :
    let sp := alg1PrescribedSpec hD hn hα0 hε hδ0 hδ1 hρ0 hρ1
    let R := roundCount D ρ₀
    let α_emp : ℝ := α / 4
    let τ_shift : ℝ := 1 / (16 * (D : ℝ))
    let β₀ : ℝ := β / (10 * (R : ℝ))
    let M₀ : ℝ := Real.sqrt (D : ℝ) + Real.sqrt (2 * Real.log (1 / β₀))
    let S₀ : ℝ := (n : ℝ) * Real.sqrt (rhoBudget ε δ) / Real.sqrt (R : ℝ)
    tr ∈ alg1EventE1 sp α_emp τ_shift β₀ S r →
    tr ∈ alg1EventE2 sp α_emp τ_shift S₀ M₀ S r →
    tr ∈ alg1EventE3 sp α_emp τ_shift S₀ M₀ S r →
    tr ∈ alg1EventE4 sp α_emp τ_shift S₀ M₀ S r →
    tr ∈ alg1EventE5 sp α_emp τ_shift S₀ M₀ S r →
    let tr_lc := alg1RoundTrajectory hn (alg1InnerSteps_pos hD hα0)
      (one_div_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 8)
        (Nat.cast_pos.mpr (show 0 < D by omega))) : 0 < 1 / (8 * (D : ℝ))) α_emp τ_shift S tr r
    rAGD tr_lc ≤ α_emp * tr_lc.γ / 8 ∧
    |alg1RoundNoiseL sp.γ α_emp τ_shift S tr r| ≤ α_emp / 8 ∧
    |alg1RoundNoiseZ sp.γ α_emp τ_shift S tr r| ≤ 5 * α_emp / (1536 * (D : ℝ)) ∧
    OpNormLe (alg1RoundNoiseMatE sp.γ α_emp τ_shift S tr r) (5 * α_emp / (1024 * (D : ℝ))) := by
  intro sp R α_emp τ_shift β₀ M₀ S₀ h1 h2 h3 h4 h5 tr_lc
  let K := alg1InnerSteps D α
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hγ_pos : 0 < sp.γ := by show 0 < 1 / (8 * (D : ℝ)); positivity
  have hR_ge1 : 1 ≤ R := (roundCount_props (show 1 ≤ D by omega) hρ0 hρ1).1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hβ0_pos : 0 < β₀ := div_pos hβ0 (by positivity)
  have hβ0_lt1 : β₀ < 1 := by
    dsimp [β₀]
    rw [div_lt_one (by positivity)]
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
    linarith
  have hS0_ge : 1300 * (D : ℝ) * M₀ / (α / 4) ≤ S₀ :=
    alg1SampleThreshold_implies_S0 hD hα0 hε hδ0 hδ1 hρ0 hρ1 hn_thresh
  have htab := table2_constant_1300_continuous hD hα0 hα1 hβ0_pos hβ0_lt1 hS0_ge
  obtain ⟨_, hdet_lt, hE1_lt, hE23_lt, ⟨hE4a, hE4b⟩, hE5_lt, hcomb_lt⟩ := htab
  have hK_pos : 0 < K := alg1InnerSteps_pos hD hα0
  have hAK_pos : 0 < bigALCPrev sp.γ K := by
    unfold bigALCPrev
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    positivity
  -- Exact identity: (sp.varG : ℝ) = 16 K / (3 S₀²)
  have hvarG_eq : (sp.varG : ℝ) = 16 * (K : ℝ) / (3 * S₀ ^ 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hρ_pos : 0 < rhoBudget ε δ := (rhoBudget_props hε hδ0 hδ1).1
    have hS0_sq : S₀ ^ 2 = (n : ℝ) ^ 2 * rhoBudget ε δ / (R : ℝ) := by
      dsimp [S₀]
      rw [div_pow, mul_pow, Real.sq_sqrt hρ_pos.le, Real.sq_sqrt hR_pos.le]
    change 2 * (K : ℝ) / ((n : ℝ) ^ 2 * ((3 / 8 : ℝ) * (rhoBudget ε δ / (R : ℝ)))) = _
    rw [hS0_sq]
    field_simp [hn_pos.ne', hρ_pos.ne', hR_pos.ne']
    ring
  -- Bound the quadratic term in rAGD using A_k ≤ A_{K-1} and Event E₁
  have hquad_le : (sp.γ / (2 * bigALCPrev sp.γ K)) *
      ∑ k : Fin K, bigALC sp.γ k.val * normSq (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) <
      (α_emp * sp.γ / 8) / 6 := by
    have hsum_A : ∑ k : Fin K, bigALC sp.γ k.val *
          normSq (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) ≤
        bigALCPrev sp.γ K * ∑ k : Fin K, normSq (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (normSq_nonneg _)
      unfold bigALC bigALCPrev
      have hk1 : ((k.val : ℝ) + 1) ≤ (K : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt k.isLt
      have hk2 : ((k.val : ℝ) + 2) ≤ (K : ℝ) + 1 := by linarith
      have hprod : ((k.val : ℝ) + 1) * ((k.val : ℝ) + 2) ≤ (K : ℝ) * ((K : ℝ) + 1) :=
        mul_le_mul hk1 hk2 (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hγ_pos.le) (by norm_num)
    have hstep1 : (sp.γ / (2 * bigALCPrev sp.γ K)) *
        ∑ k : Fin K, bigALC sp.γ k.val * normSq (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) ≤
        (sp.γ / 2) * ∑ k : Fin K, normSq (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_A (by positivity : 0 ≤ sp.γ / (2 * bigALCPrev sp.γ K))
      have hcancel : (sp.γ / (2 * bigALCPrev sp.γ K)) *
          (bigALCPrev sp.γ K * ∑ k : Fin K, normSq (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k)) =
          (sp.γ / 2) * ∑ k : Fin K, normSq (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) := by
        field_simp [hAK_pos.ne']
      linarith
    have hstep2 : (sp.γ / 2) * ∑ k : Fin K, normSq (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) ≤
        (sp.γ / 2) * ((16 / (3 * S₀ ^ 2)) * (2 * (K : ℝ) ^ 2 * (D : ℝ) +
          3 * (K : ℝ) * Real.log (1 / β₀))) := by
      have hE1' : ∑ k : Fin K, normSq (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) ≤
          (16 * (K : ℝ) / (3 * S₀ ^ 2)) * (2 * (K : ℝ) * (D : ℝ) + 3 * Real.log (1 / β₀)) := by
        simpa [alg1EventE1, hvarG_eq] using h1
      have hrew : (16 * (K : ℝ) / (3 * S₀ ^ 2)) * (2 * (K : ℝ) * (D : ℝ) + 3 * Real.log (1 / β₀)) =
          (16 / (3 * S₀ ^ 2)) * (2 * (K : ℝ) ^ 2 * (D : ℝ) + 3 * (K : ℝ) * Real.log (1 / β₀)) := by
        ring
      rw [hrew] at hE1'
      exact mul_le_mul_of_nonneg_left hE1' (by positivity)
    exact lt_of_le_of_lt (hstep1.trans hstep2) hE1_lt
  -- Combine all 4 terms of rAGD
  have hrAGD : rAGD tr_lc ≤ α_emp * tr_lc.γ / 8 := by
    have hlin : l2Norm ((1 / bigALCPrev sp.γ K) •
        ∑ k : Fin K, alphaLC sp.γ k.val • alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) <
        (α_emp * sp.γ / 8) / 6 := lt_of_le_of_lt h2 hE23_lt
    have hmart : |(1 / bigALCPrev sp.γ K) *
        ∑ k : Fin K, alphaLC sp.γ k.val *
          dot (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k)
            (tr_lc.z k.castSucc)| < (α_emp * sp.γ / 8) / 6 := lt_of_le_of_lt h3 hE23_lt
    change 4 / (sp.γ * (K : ℝ) * ((K : ℝ) + 1)) +
        (sp.γ / (2 * bigALCPrev sp.γ K)) *
          ∑ k : Fin K, bigALC sp.γ k.val * normSq (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) +
        l2Norm ((1 / bigALCPrev sp.γ K) •
          ∑ k : Fin K, alphaLC sp.γ k.val • alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) +
        |(1 / bigALCPrev sp.γ K) *
          ∑ k : Fin K, alphaLC sp.γ k.val *
            dot (alg1RoundGradNoise sp.γ α_emp τ_shift S tr r k) (tr_lc.z k.castSucc)| ≤
      α_emp * sp.γ / 8
    have hdet_lt' : 4 / (sp.γ * (K : ℝ) * ((K : ℝ) + 1)) < (α_emp * sp.γ / 8) / 3 := by
      simpa [sp, alg1PrescribedSpec, α_emp, K, alg1InnerSteps] using hdet_lt
    have hξ_pos : 0 < α_emp * sp.γ / 8 := by dsimp [α_emp]; positivity
    linarith
  refine ⟨hrAGD, ?_, ?_, ?_⟩
  · have hL := h4.1
    dsimp [α_emp] at hE4a ⊢
    linarith
  · exact (h4.2.trans hE4b.le)
  · intro v
    exact (h5 v).trans (mul_le_mul_of_nonneg_right hE5_lt.le (l2Norm_nonneg v))

/-- Failure set on the decoded output space `Alg1Output D = Unit ⊕ (Fin D → ℝ)`:
either Algorithm 1 returned `⊥` (`Sum.inl ()`, from abort or round exhaustion), OR it returned a
vector `w` that is zero or has `empErr S w ≥ α / 4`. -/
def alg1FailureSet {D n : ℕ} (S : Fin n → Fin D → ℝ) (α : ℝ) : Set (Alg1Output D) :=
  { o | match o with
    | Sum.inl () => True
    | Sum.inr w => w = 0 ∨ α / 4 ≤ empErr S w }

lemma measurable_empErr_vec {D n : ℕ} (S : Fin n → Fin D → ℝ) :
    Measurable (fun w : Fin D → ℝ => empErr S w) := by
  unfold empErr
  refine (Finset.measurable_sum Finset.univ fun i _ => ?_).div_const _
  exact Measurable.ite (measurableSet_le (measurable_dot_left (S i)) measurable_const)
    measurable_const measurable_const

lemma measurableSet_alg1FailureSet {D n : ℕ} (S : Fin n → Fin D → ℝ) (α : ℝ) :
    MeasurableSet (alg1FailureSet S α) := by
  rw [measurableSet_sum_iff]
  constructor
  · change MeasurableSet (Set.univ : Set Unit)
    exact MeasurableSet.univ
  · change MeasurableSet { w : Fin D → ℝ | w = 0 ∨ α / 4 ≤ empErr S w }
    exact (measurableSet_eq_fun measurable_id measurable_const).union
      (measurableSet_le measurable_const (measurable_empErr_vec S))

/-- **Theorem 2, Part 1 (Connected Adaptive Algorithm 1 Privacy + Conditional Homogeneous LP Utility)**:
on the **EXACT SAME** genuine adaptive outer-round Algorithm 1 mechanism (`alg1AdaptiveTranscript`
and its first-halt decoded output `alg1AdaptiveOutput`, with `K = alg1InnerSteps D α`,
`R = roundCount D ρ₀`, `γ = 1/(8D)`, `τ = 1/(16D)`, `α_emp = α/4`, `ρ_round = rhoBudget ε δ / R`),
at the **explicit constant-`1300` sample threshold** `alg1SampleThreshold D α β ε δ ρ₀ ≤ n`:
1. **Unconditional Privacy** (holds on ALL datasets, realizable or not):
   `ProbZCDP` at `rhoBudget ε δ` AND `ProbApproxDP` at `(ε, δ)` for `alg1AdaptiveOutput`;
2. **Conditional High-Probability Utility** (conditional ONLY on the 5 explicit per-round external
   concentration tail bounds `hE1`–`hE5` — Laurent–Massart `χ²`, subgaussian martingale, Gaussian
   scalar, and Gordon operator-norm tails — evaluated on `alg1AdaptiveTranscript`):
   with failure probability at most `β / 2`, Algorithm 1 halts without aborting and returns
   `Sum.inr w` with `w ≠ 0` and `empErr S w < α / 4`!
All algorithmic invariants (basis invertibility, `LCTrajectory` matching, Hermitian `E`,
Table 2 transport into `rAGD`, union bound `5 R β₀ = β / 2`, no-abort before halt, volume
contradiction, and first-halt output identification) are **proved from first principles**. -/
theorem theorem2_part1_homogeneous_lp {D n : ℕ} (hD : 2 ≤ D) (hn : 0 < n)
    {α β ε δ ρ₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hε : 0 < ε) (_hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1)
    -- Explicit constant-1300 sample complexity threshold (Eq. (10))
    (hn_thresh : alg1SampleThreshold D α β ε δ ρ₀ ≤ (n : ℝ))
    (S : Fin n → Fin D → ℝ) (hS_nz : ∀ i, S i ≠ 0)
    -- Realizability with roundness ρ₀: K₀(S) ∩ B₂(0,1) contains a ball of radius ρ₀
    (u₀ : Fin D → ℝ) (hball : ∀ v : Fin D → ℝ, l2Norm (v - u₀) ≤ ρ₀ →
      v ∈ feasibleCone S ∩ unitBall D)
    -- Five explicit per-round external concentration tail bounds on the ACTUAL transcript law
    (hTails :
     let sp := alg1PrescribedSpec hD hn hα0 hε hδ0 (by linarith) hρ0 hρ1
     let R := roundCount D ρ₀
     let α_emp : ℝ := α / 4
     let τ_shift : ℝ := 1 / (16 * (D : ℝ))
     let β₀ : ℝ := β / (10 * (R : ℝ))
     let M₀ : ℝ := Real.sqrt (D : ℝ) + Real.sqrt (2 * Real.log (1 / β₀))
     let S₀ : ℝ := (n : ℝ) * Real.sqrt (rhoBudget ε δ) / Real.sqrt (R : ℝ)
     let μ := alg1AdaptiveTranscript sp α_emp τ_shift R S
     (∀ r : Fin R, μ (alg1EventE1 sp α_emp τ_shift β₀ S r)ᶜ ≤ ENNReal.ofReal β₀) ∧
     (∀ r : Fin R, μ (alg1EventE2 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤ ENNReal.ofReal β₀) ∧
     (∀ r : Fin R, μ (alg1EventE3 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤ ENNReal.ofReal β₀) ∧
     (∀ r : Fin R, μ (alg1EventE4 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤ ENNReal.ofReal β₀) ∧
     (∀ r : Fin R, μ (alg1EventE5 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤ ENNReal.ofReal β₀)) :
    let sp := alg1PrescribedSpec hD hn hα0 hε hδ0 (by linarith) hρ0 hρ1
    let R := roundCount D ρ₀
    let α_emp : ℝ := α / 4
    let τ_shift : ℝ := 1 / (16 * (D : ℝ))
    ProbZCDP (alg1AdaptiveOutput sp α_emp τ_shift R) HammingAdj (rhoBudget ε δ) ∧
    ProbApproxDP (alg1AdaptiveOutput sp α_emp τ_shift R) HammingAdj ε δ ∧
    alg1AdaptiveOutput sp α_emp τ_shift R S (alg1FailureSet S α) ≤ ENNReal.ofReal (β / 2) := by
  intro sp R α_emp τ_shift
  have hδ1' : δ < 1 := by linarith
  have hpriv := theorem1_alg1_adaptive_privacy (D := D) hε hδ0 hδ1' (1 / (8 * (D : ℝ))) α_emp τ_shift
    hn (alg1InnerSteps_pos hD hα0) (roundCount_props (show 1 ≤ D by omega) hρ0 hρ1).1
  refine ⟨hpriv.2.1, hpriv.2.2, ?_⟩
  -- Unpack the 5 per-round concentration tail bounds on μ = alg1AdaptiveTranscript
  set β₀ : ℝ := β / (10 * (R : ℝ))
  set M₀ : ℝ := Real.sqrt (D : ℝ) + Real.sqrt (2 * Real.log (1 / β₀))
  set S₀ : ℝ := (n : ℝ) * Real.sqrt (rhoBudget ε δ) / Real.sqrt (R : ℝ)
  set μ := alg1AdaptiveTranscript sp α_emp τ_shift R S
  obtain ⟨hE1, hE2, hE3, hE4, hE5⟩ := hTails
  have hR_ge1 : 1 ≤ R := (roundCount_props (show 1 ≤ D by omega) hρ0 hρ1).1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hβ0_pos : 0 < β₀ := div_pos hβ0 (by positivity)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hγ_pos : 0 < sp.γ := by show 0 < 1 / (8 * (D : ℝ)); positivity
  -- Define the joint good event across all R rounds
  let E_round : Fin R → Set (Fin R → RoundTranscript D (alg1InnerSteps D α)) := fun r =>
    alg1EventE1 sp α_emp τ_shift β₀ S r ∩
    alg1EventE2 sp α_emp τ_shift S₀ M₀ S r ∩
    alg1EventE3 sp α_emp τ_shift S₀ M₀ S r ∩
    alg1EventE4 sp α_emp τ_shift S₀ M₀ S r ∩
    alg1EventE5 sp α_emp τ_shift S₀ M₀ S r
  let Good : Set (Fin R → RoundTranscript D (alg1InnerSteps D α)) := ⋂ r : Fin R, E_round r
  -- Union bound: μ Goodᶜ ≤ 5 * R * β₀ = β / 2
  have hGood_prob : μ Goodᶜ ≤ ENNReal.ofReal (β / 2) := by
    have hcompl_eq : Goodᶜ = ⋃ r : Fin R, (E_round r)ᶜ := by simp [Good]
    rw [hcompl_eq]
    have hround_bad : ∀ r : Fin R, μ (E_round r)ᶜ ≤ ENNReal.ofReal (5 * β₀) := by
      intro r
      have hsub_r : (E_round r)ᶜ ⊆
          (alg1EventE1 sp α_emp τ_shift β₀ S r)ᶜ ∪
          ((alg1EventE2 sp α_emp τ_shift S₀ M₀ S r)ᶜ ∪
          ((alg1EventE3 sp α_emp τ_shift S₀ M₀ S r)ᶜ ∪
          ((alg1EventE4 sp α_emp τ_shift S₀ M₀ S r)ᶜ ∪
           (alg1EventE5 sp α_emp τ_shift S₀ M₀ S r)ᶜ))) := by
        intro tr htr
        simp only [E_round, Set.mem_compl_iff, Set.mem_inter_iff, not_and] at htr
        simp only [Set.mem_union, Set.mem_compl_iff]
        by_cases c1 : tr ∈ alg1EventE1 sp α_emp τ_shift β₀ S r
        · by_cases c2 : tr ∈ alg1EventE2 sp α_emp τ_shift S₀ M₀ S r
          · by_cases c3 : tr ∈ alg1EventE3 sp α_emp τ_shift S₀ M₀ S r
            · by_cases c4 : tr ∈ alg1EventE4 sp α_emp τ_shift S₀ M₀ S r
              · exact Or.inr (Or.inr (Or.inr (Or.inr (htr ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl c4)))
            · exact Or.inr (Or.inr (Or.inl c3))
          · exact Or.inr (Or.inl c2)
        · exact Or.inl c1
      calc μ (E_round r)ᶜ
          ≤ μ ((alg1EventE1 sp α_emp τ_shift β₀ S r)ᶜ ∪
              ((alg1EventE2 sp α_emp τ_shift S₀ M₀ S r)ᶜ ∪
              ((alg1EventE3 sp α_emp τ_shift S₀ M₀ S r)ᶜ ∪
              ((alg1EventE4 sp α_emp τ_shift S₀ M₀ S r)ᶜ ∪
               (alg1EventE5 sp α_emp τ_shift S₀ M₀ S r)ᶜ)))) := measure_mono hsub_r
        _ ≤ μ (alg1EventE1 sp α_emp τ_shift β₀ S r)ᶜ +
              (μ (alg1EventE2 sp α_emp τ_shift S₀ M₀ S r)ᶜ +
              (μ (alg1EventE3 sp α_emp τ_shift S₀ M₀ S r)ᶜ +
              (μ (alg1EventE4 sp α_emp τ_shift S₀ M₀ S r)ᶜ +
               μ (alg1EventE5 sp α_emp τ_shift S₀ M₀ S r)ᶜ))) := by
            refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
            refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
            refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
            exact measure_union_le _ _
        _ ≤ ENNReal.ofReal β₀ + (ENNReal.ofReal β₀ + (ENNReal.ofReal β₀ +
              (ENNReal.ofReal β₀ + ENNReal.ofReal β₀))) :=
            add_le_add (hE1 r) (add_le_add (hE2 r) (add_le_add (hE3 r) (add_le_add (hE4 r) (hE5 r))))
        _ = ENNReal.ofReal (5 * β₀) := by
            repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    calc μ (⋃ r : Fin R, (E_round r)ᶜ)
        ≤ ∑ r : Fin R, μ (E_round r)ᶜ := measure_iUnion_fintype_le μ _
      _ ≤ ∑ _r : Fin R, ENNReal.ofReal (5 * β₀) := Finset.sum_le_sum fun r _ => hround_bad r
      _ = (R : ℝ≥0∞) * ENNReal.ofReal (5 * β₀) := by simp
      _ = ENNReal.ofReal ((R : ℝ) * (5 * β₀)) := by
          rw [← ENNReal.ofReal_natCast R, ← ENNReal.ofReal_mul (Nat.cast_nonneg R)]
      _ = ENNReal.ofReal (β / 2) := by
          congr 1; dsimp [β₀]; field_simp [hR_pos.ne']; ring
  -- Deterministic proof: every tr ∈ Good halts without aborting and decodes to Sum.inr w with w ≠ 0 ∧ empErr S w < α/4
  have hsub : alg1DecodeOutput sp.γ α_emp τ_shift R ⁻¹' alg1FailureSet S α ⊆ Goodᶜ := by
    intro tr hbad hgood
    have hgood_r : ∀ r : Fin R,
        let tr_lc := alg1RoundTrajectory hn (alg1InnerSteps_pos hD hα0) hγ_pos α_emp τ_shift S tr r
        rAGD tr_lc ≤ α_emp * tr_lc.γ / 8 ∧
        |alg1RoundNoiseL sp.γ α_emp τ_shift S tr r| ≤ α_emp / 8 ∧
        |alg1RoundNoiseZ sp.γ α_emp τ_shift S tr r| ≤ 5 * α_emp / (1536 * (D : ℝ)) ∧
        OpNormLe (alg1RoundNoiseMatE sp.γ α_emp τ_shift S tr r) (5 * α_emp / (1024 * (D : ℝ))) := by
      intro r
      have hr := Set.mem_iInter.mp hgood r
      exact alg1_events_imply_lemma3_bounds hD hn hα0 hα1 hβ0 hβ1 hε hδ0 hδ1' hρ0 hρ1
        hn_thresh S tr r hr.1.1.1.1 hr.1.1.1.2 hr.1.1.2 hr.1.2 hr.2
    -- Invariant 1: once stopped at m ≤ R, output is always Sum.inr w with w ≠ 0 ∧ empErr S w < α/4 (NO ABORT!)
    have hvalid : ∀ (m : ℕ) (hm : m ≤ R),
        (alg1StateAt sp.γ α_emp τ_shift tr m hm).2.1 = true →
          ∃ w : Fin D → ℝ, (alg1StateAt sp.γ α_emp τ_shift tr m hm).2.2 = Sum.inr w ∧
            w ≠ 0 ∧ empErr S w < α / 4 := by
      intro m
      induction m with
      | zero =>
        intro hm hst
        simp [alg1StateAt, alg1State] at hst
      | succ m ih =>
        intro hm hst
        rw [alg1StateAt_succ sp.γ α_emp τ_shift tr m hm] at hst ⊢
        set st := alg1StateAt sp.γ α_emp τ_shift tr m (by omega)
        set r : Fin R := ⟨m, hm⟩
        by_cases hst_prev : st.2.1 = true
        · simp only [alg1StateStep, hst_prev, ↓reduceIte]
          exact ih (by omega) hst_prev
        · have hst_false : st.2.1 = false := Bool.eq_false_iff.mpr hst_prev
          simp only [alg1StateStep, hst_false, Bool.false_eq_true, ↓reduceIte] at hst ⊢
          set tr_lc := alg1RoundTrajectory hn (alg1InnerSteps_pos hD hα0) hγ_pos α_emp τ_shift S tr r
          have hB_inv : IsUnit (alg1BasisAt sp.γ α_emp τ_shift tr r.val r.isLt.le).det :=
            alg1Basis_isUnit sp.γ α_emp τ_shift r.val (trPrefix tr r.val r.isLt.le)
          obtain ⟨hi, hii, hiii, hiv⟩ := hgood_r r
          have hlem3 := lemma3_cone_volume_growth hD hn (alg1InnerSteps_pos hD hα0)
            (by dsimp [α_emp]; linarith) (by dsimp [α_emp]; linarith) S hS_nz
            (alg1BasisAt sp.γ α_emp τ_shift tr r.val r.isLt.le) hB_inv tr_lc rfl rfl
            (alg1RoundNoiseL sp.γ α_emp τ_shift S tr r)
            (alg1RoundNoiseZ sp.γ α_emp τ_shift S tr r)
            (alg1RoundNoiseMatE sp.γ α_emp τ_shift S tr r)
            (alg1RoundNoiseMatE_isHermitian sp.γ α_emp τ_shift S tr r) hi hii hiii hiv
          have hH_eq : empH tr_lc.γ tr_lc.S_tilde (tr_lc.y (Fin.last (alg1InnerSteps D α))) +
              alg1RoundNoiseL sp.γ α_emp τ_shift S tr r = (tr r).1.1.2 := by
            unfold alg1RoundNoiseL tr_lc alg1RoundTrajectory
            have hy_eq : (lcState sp.γ (alg1InnerSteps D α)
                (fun j : Fin (alg1InnerSteps D α) => (tr r).1.1.1 ⟨j.val, j.isLt⟩)).1 =
                (lcState sp.γ (alg1InnerSteps D α) (tr r).1.1.1).1 := rfl
            dsimp only [Fin.val_last]
            rw [hy_eq]; ring
          have hZ_eq : empDualMass tr_lc.γ tr_lc.x tr_lc.S_tilde +
              alg1RoundNoiseZ sp.γ α_emp τ_shift S tr r = (tr r).1.2 := by
            unfold alg1RoundNoiseZ tr_lc alg1RoundTrajectory; ring
          by_cases hH : (tr r).1.1.2 ≤ (3 / 4 : ℝ) * α_emp
          · simp only [hH, ↓reduceIte]
            rw [← hH_eq] at hH
            have ⟨hw_nz, hw_err⟩ := hlem3.1 hH
            refine ⟨(unflattenMat st.1).mulVec (lcState sp.γ (alg1InnerSteps D α) (tr r).1.1.1).1,
              rfl, ?_, ?_⟩
            · exact hw_nz
            · exact hw_err
          · push Not at hH
            have hHnot : ¬ ((tr r).1.1.2 ≤ (3 / 4 : ℝ) * α_emp) := not_le.mpr hH
            rw [← hH_eq] at hH
            have ⟨hZ_gt, _, _, _, _, _, _⟩ := hlem3.2 hH
            rw [hZ_eq] at hZ_gt
            have hZnot : ¬ ((tr r).1.2 ≤ (1 / 8 : ℝ) * α_emp) := by linarith
            simp only [hHnot, hZnot, ↓reduceIte] at hst
            exact absurd hst Bool.false_ne_true
    -- Invariant 2: stopped = true persists to round R
    have hpersist : ∀ (m : ℕ) (hm : m ≤ R),
        (alg1StateAt sp.γ α_emp τ_shift tr m hm).2.1 = true →
          (alg1StateAt sp.γ α_emp τ_shift tr R le_rfl).2.1 = true := by
      intro m hm hst
      have hgo : ∀ (k : ℕ) (hk : k ≤ R), m ≤ k →
          (alg1StateAt sp.γ α_emp τ_shift tr k hk).2.1 = true := by
        intro k
        induction k with
        | zero =>
          intro hk hmk
          have hm0 : m = 0 := by omega
          subst hm0; exact hst
        | succ k ihk =>
          intro hk hmk
          by_cases hmeq : m = k + 1
          · subst hmeq; exact hst
          · have hprev := ihk (by omega) (by omega)
            rw [alg1StateAt_succ]
            simp [alg1StateStep, hprev]
      exact hgo R le_rfl hm
    -- Termination by volume contradiction: algorithm MUST stop in some round r < R
    let Kcone : Fin (R + 1) → Set (Fin D → ℝ) := fun m =>
      { u | (alg1BasisAt sp.γ α_emp τ_shift tr m.val (Nat.le_of_lt_succ m.isLt)).mulVec u ∈
          feasibleCone S }
    let stopped_step : Fin R → Prop := fun r =>
      (alg1StateAt sp.γ α_emp τ_shift tr (r.val + 1) r.isLt).2.1 = true
    have hK0 : Kcone 0 = feasibleCone S := by
      ext u; simp [Kcone, alg1BasisAt, alg1Basis, alg1State]
    have hinit : ENNReal.ofReal (ρ₀ ^ D) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) ≤
        volume (toEuclid '' (Kcone 0 ∩ unitBall D)) := by
      rw [hK0]
      exact lemma1_roundness_volume_ratio (show 0 < D by omega) S u₀ hρ0.le (fun w hw => hball w hw)
    have hstep : ∀ r : Fin R, ¬ stopped_step r →
        ENNReal.ofReal (2 / Real.exp (3 / 8)) *
          volume (toEuclid '' (Kcone r.castSucc ∩ unitBall D)) ≤
          volume (toEuclid '' (Kcone r.succ ∩ unitBall D)) := by
      intro r hnot
      have hst_succ_false : (alg1StateAt sp.γ α_emp τ_shift tr (r.val + 1) r.isLt).2.1 = false :=
        Bool.eq_false_iff.mpr hnot
      have hst_prev_false : (alg1StateAt sp.γ α_emp τ_shift tr r.val r.isLt.le).2.1 = false := by
        by_contra hne
        have htrue : (alg1StateAt sp.γ α_emp τ_shift tr r.val r.isLt.le).2.1 = true := by
          cases hb : (alg1StateAt sp.γ α_emp τ_shift tr r.val r.isLt.le).2.1 <;> simp_all
        have hsucc := alg1StateAt_succ sp.γ α_emp τ_shift tr r.val r.isLt
        rw [hsucc] at hst_succ_false
        simp [alg1StateStep, htrue] at hst_succ_false
      have hsucc_eq := alg1StateAt_succ sp.γ α_emp τ_shift tr r.val r.isLt
      have hH_gt : (tr r).1.1.2 > (3 / 4 : ℝ) * α_emp := by
        by_contra hle; push Not at hle
        rw [hsucc_eq] at hst_succ_false
        simp [alg1StateStep, hst_prev_false, hle] at hst_succ_false
      set tr_lc := alg1RoundTrajectory hn (alg1InnerSteps_pos hD hα0) hγ_pos α_emp τ_shift S tr r
      have hB_inv : IsUnit (alg1BasisAt sp.γ α_emp τ_shift tr r.val r.isLt.le).det :=
        alg1Basis_isUnit sp.γ α_emp τ_shift r.val (trPrefix tr r.val r.isLt.le)
      obtain ⟨hi, hii, hiii, hiv⟩ := hgood_r r
      have hH_eq : empH tr_lc.γ tr_lc.S_tilde (tr_lc.y (Fin.last (alg1InnerSteps D α))) +
          alg1RoundNoiseL sp.γ α_emp τ_shift S tr r = (tr r).1.1.2 := by
        unfold alg1RoundNoiseL tr_lc alg1RoundTrajectory
        have hy_eq : (lcState sp.γ (alg1InnerSteps D α)
            (fun j : Fin (alg1InnerSteps D α) => (tr r).1.1.1 ⟨j.val, j.isLt⟩)).1 =
            (lcState sp.γ (alg1InnerSteps D α) (tr r).1.1.1).1 := rfl
        dsimp only [Fin.val_last]
        rw [hy_eq]; ring
      have hZ_eq : empDualMass tr_lc.γ tr_lc.x tr_lc.S_tilde +
          alg1RoundNoiseZ sp.γ α_emp τ_shift S tr r = (tr r).1.2 := by
        unfold alg1RoundNoiseZ tr_lc alg1RoundTrajectory; ring
      rw [← hH_eq] at hH_gt
      have ⟨hZ_gt, _, hH_herm, _, _, hvol, _⟩ := (lemma3_cone_volume_growth hD hn
        (alg1InnerSteps_pos hD hα0) (by dsimp [α_emp]; linarith) (by dsimp [α_emp]; linarith)
        S hS_nz (alg1BasisAt sp.γ α_emp τ_shift tr r.val r.isLt.le) hB_inv tr_lc rfl rfl
        (alg1RoundNoiseL sp.γ α_emp τ_shift S tr r)
        (alg1RoundNoiseZ sp.γ α_emp τ_shift S tr r)
        (alg1RoundNoiseMatE sp.γ α_emp τ_shift S tr r)
        (alg1RoundNoiseMatE_isHermitian sp.γ α_emp τ_shift S tr r) hi hii hiii hiv).2 hH_gt
      have hHnot : ¬ ((tr r).1.1.2 ≤ (3 / 4 : ℝ) * α_emp) := by linarith
      have hZnot : ¬ ((tr r).1.2 ≤ (1 / 8 : ℝ) * α_emp) := by linarith
      -- Show B_{r+1} = B_r * specMap hH_herm rescalingFn
      have hB_next : alg1BasisAt sp.γ α_emp τ_shift tr (r.val + 1) r.isLt =
          alg1BasisAt sp.γ α_emp τ_shift tr r.val r.isLt.le *
            specMap hH_herm (fun t => (Real.sqrt (1 + 3 * clip 0 2 t))⁻¹) := by
        change unflattenMat (alg1StateAt sp.γ α_emp τ_shift tr (r.val + 1) r.isLt).1 = _
        rw [hsucc_eq]
        simp only [alg1StateStep, hst_prev_false, Bool.false_eq_true, ↓reduceIte, hHnot, hZnot,
          unflattenMat_flattenMat]
        congr 1
        have hW0_sym := symmetrizeMat_roundW0_eq sp.γ α_emp τ_shift S tr r
        have hmat_eq : (1 / (tr r).1.2) • symmetrizeMat (unflattenMat (tr r).2) +
              τ_shift • (1 : Matrix (Fin D) (Fin D) ℝ) =
            (1 / (empDualMass tr_lc.γ tr_lc.x tr_lc.S_tilde +
                alg1RoundNoiseZ sp.γ α_emp τ_shift S tr r)) •
              (empSecondMomentMat tr_lc.γ tr_lc.x tr_lc.S_tilde +
                alg1RoundNoiseMatE sp.γ α_emp τ_shift S tr r) +
              (1 / (16 * (D : ℝ))) • (1 : Matrix (Fin D) (Fin D) ℝ) := by
          rw [hZ_eq, hW0_sym]; rfl
        rw [hmat_eq, symRescalingMat_eq_specMap hH_herm]
        rfl
      have hKnext : Kcone r.succ =
          { u | (alg1BasisAt sp.γ α_emp τ_shift tr r.val r.isLt.le *
            specMap hH_herm (fun t => (Real.sqrt (1 + 3 * clip 0 2 t))⁻¹)).mulVec u ∈
              feasibleCone S } := by
        ext u; dsimp only [Kcone, Fin.val_succ]; rw [hB_next]
      rw [hKnext]
      exact hvol
    have hc_gt : (1.35 : ℝ) < 2 / Real.exp (3 / 8) := by
      have ⟨_, h1, h2⟩ := volume_growth_constant_bounds (show 1 ≤ D by omega)
      linarith
    obtain ⟨r, hr_stop⟩ := theorem2_volume_contradiction_termination (show 1 ≤ D by omega)
      hρ0 hρ1 hc_gt Kcone stopped_step hinit hstep
    have hstopR : (alg1StateAt sp.γ α_emp τ_shift tr R le_rfl).2.1 = true :=
      hpersist (r.val + 1) r.isLt hr_stop
    obtain ⟨w, hw_eq, hw_nz, hw_err⟩ := hvalid R le_rfl hstopR
    have hdec_eq : alg1DecodeOutput sp.γ α_emp τ_shift R tr = Sum.inr w := by
      have hpref : trPrefix tr R le_rfl = tr := by funext j; rfl
      simpa [alg1DecodeOutput, alg1StateAt, hpref] using hw_eq
    simp only [Set.mem_preimage, alg1FailureSet, Set.mem_ofPred_eq, hdec_eq] at hbad
    rcases hbad with h0 | herr
    · exact hw_nz h0
    · linarith
  -- Push the bound through alg1AdaptiveOutput = μ.map alg1DecodeOutput
  rw [alg1AdaptiveOutput_eq_map,
      Measure.map_apply (measurable_alg1DecodeOutput sp.γ α_emp τ_shift R)
        (measurableSet_alg1FailureSet S α)]
  exact (measure_mono hsub).trans hGood_prob

/-- **Theorem 2, Part 1 (Deterministic Absolute-Violation-Count Reduction)**:
for any `n ≥ 1`, `N_viol > 0`, and unit fallback vector `w_small` (`‖w_small‖₂ = 1`),
returning `w_small` when `n ≤ 2 N_viol` and otherwise setting `α := N_viol / n ∈ (0, 1/2)` and
using `w_large` guarantees `w ≠ 0` and `(n : ℝ) * empErr S w ≤ 2 * N_viol`! -/
theorem theorem2_part1_absolute_violations {D n : ℕ} (hn : 0 < n) {N_viol : ℝ} (hNv : 0 < N_viol)
    (S : Fin n → Fin D → ℝ) (w_small w_large : Fin D → ℝ)
    (hw_small : l2Norm w_small = 1)
    (hlarge : (2 * N_viol < (n : ℝ)) → w_large ≠ 0 ∧ empErr S w_large < (N_viol / (n : ℝ)) / 4) :
    let w := if (n : ℝ) ≤ 2 * N_viol then w_small else w_large
    w ≠ 0 ∧ (n : ℝ) * empErr S w ≤ 2 * N_viol := by
  intro w
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hle : (n : ℝ) ≤ 2 * N_viol
  · simp only [w, hle, ↓reduceIte]
    have hnz : w_small ≠ 0 := by
      intro h0; rw [h0] at hw_small; simp [l2Norm, normSq] at hw_small
    have herr_le1 : empErr S w_small ≤ 1 := by
      unfold empErr
      rw [div_le_one hn_pos]
      calc ∑ i : Fin n, (if dot w_small (S i) ≤ 0 then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
        _ = (n : ℝ) := by simp
    exact ⟨hnz, by nlinarith⟩
  · simp only [w, hle, ↓reduceIte]
    push Not at hle
    have ⟨hnz, hlt⟩ := hlarge hle
    have hmul := mul_lt_mul_of_pos_left hlt hn_pos
    have hrhs : (n : ℝ) * ((N_viol / (n : ℝ)) / 4) = N_viol / 4 := by
      field_simp [hn_pos.ne']
    exact ⟨hnz, by linarith⟩

/-! #### Theorem 2, Part 2: Labeled Data, Distributional Error, Joint Law, and Proper PAC Learning -/

/-- Labeled example `(x, y) ∈ ℝ^d × {-1, +1}`, with `y` encoded by `Bool` (`true ↦ +1`, `false ↦ -1`). -/
abbrev LabeledEx (d : ℕ) := (Fin d → ℝ) × Bool

/-- Sign map `Bool → {-1, +1}`: `true ↦ 1`, `false ↦ -1`. -/
def signBool (b : Bool) : ℝ := if b then 1 else -1

/-- Signed homogeneous lifting `(x, y) ↦ y · (x, 1) ∈ ℝ^{d+1}` (Section 2.1 of `prob06_book.tex`). -/
def liftLabeled {d : ℕ} (ex : LabeledEx d) : Fin (d + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (signBool ex.2 • ex.1) (signBool ex.2)

lemma measurable_signBool : Measurable signBool := Measurable.of_discrete

lemma measurable_liftLabeled {d : ℕ} : Measurable (liftLabeled (d := d)) := by
  have h1 : Measurable (fun ex : LabeledEx d => signBool ex.2 • ex.1) := by
    rw [measurable_pi_iff]
    intro j
    exact (measurable_signBool.comp measurable_snd).mul
      ((measurable_pi_apply j).comp measurable_fst)
  exact measurable_finSnoc.comp (h1.prodMk (measurable_signBool.comp measurable_snd))

/-- Every signed homogeneous lifted vector `y(x, 1)` is unconditionally nonzero! -/
lemma liftLabeled_ne_zero {d : ℕ} (ex : LabeledEx d) : liftLabeled ex ≠ 0 := by
  intro h0
  have hlast := congrFun h0 (Fin.last d)
  simp only [liftLabeled, Fin.snoc_last, Pi.zero_apply, signBool] at hlast
  cases hb : ex.2 <;> simp [hb] at hlast

/-- Grid norm bound: if `∀ j, |x_j| ≤ U` (`U ≥ 1`), then `‖y(x, 1)‖₂ ≤ U √(d + 1)`. -/
lemma l2Norm_liftLabeled_le {d : ℕ} {U : ℝ} (hU : 1 ≤ U) (ex : LabeledEx d)
    (hx : ∀ j : Fin d, |ex.1 j| ≤ U) :
    l2Norm (liftLabeled ex) ≤ U * Real.sqrt ((d + 1 : ℕ) : ℝ) := by
  have hsq : normSq (liftLabeled ex) ≤ (U * Real.sqrt ((d + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    unfold normSq liftLabeled
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
    have hsign_sq : (signBool ex.2) ^ 2 = 1 := by cases ex.2 <;> norm_num [signBool]
    have hsum : ∑ i : Fin d, (signBool ex.2 * ex.1 i) ^ 2 ≤ (d : ℝ) * U ^ 2 := by
      calc ∑ i : Fin d, (signBool ex.2 * ex.1 i) ^ 2
          ≤ ∑ _i : Fin d, U ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [mul_pow, hsign_sq, one_mul]
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
            rwa [sq_abs] at h1
        _ = (d : ℝ) * U ^ 2 := by simp
    have hU2 : 1 ≤ U ^ 2 := by nlinarith
    push_cast
    linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity)] at h1

/-- Lift an `n`-sample `Z : Fin n → LabeledEx d` to homogeneous constraints `Fin n → Fin (d+1) → ℝ`. -/
def liftSample {d n : ℕ} (Z : Fin n → LabeledEx d) : Fin n → Fin (d + 1) → ℝ :=
  fun i => liftLabeled (Z i)

lemma measurable_liftSample {d n : ℕ} : Measurable (liftSample (d := d) (n := n)) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_liftLabeled.comp (measurable_pi_apply i)

/-- Coordinatewise signed homogeneous lifting cannot increase Hamming distance, so replacement-adjacent
labeled datasets map to replacement-adjacent homogeneous constraint datasets. -/
lemma hammingAdj_liftSample {d n : ℕ} {X Y : Fin n → LabeledEx d}
    (h : HammingAdj X Y) : HammingAdj (liftSample X) (liftSample Y) := by
  unfold HammingAdj HammingDist hammingDist at *
  refine le_trans (Finset.card_le_card ?_) h
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact fun heq => hi (congrArg liftLabeled heq)

/-- Any `ProbZCDP` mechanism on homogeneous rows transfers unconditionally to labeled inputs
composed with `liftSample`. -/
lemma probZCDP_comp_liftSample {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {M : (Fin n → Fin (d + 1) → ℝ) → Measure Ω} {ρ : ℝ}
    (h : ProbZCDP M HammingAdj ρ) :
    ProbZCDP (fun Z : Fin n → LabeledEx d => M (liftSample Z)) HammingAdj ρ :=
  ⟨fun Z => h.1 (liftSample Z), h.2.1, fun _ _ hXY => h.2.2 _ _ (hammingAdj_liftSample hXY)⟩

/-- Any `ProbApproxDP` mechanism on homogeneous rows transfers unconditionally to labeled inputs
composed with `liftSample`. -/
lemma probApproxDP_comp_liftSample {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {M : (Fin n → Fin (d + 1) → ℝ) → Measure Ω} {ε δ : ℝ}
    (h : ProbApproxDP M HammingAdj ε δ) :
    ProbApproxDP (fun Z : Fin n → LabeledEx d => M (liftSample Z)) HammingAdj ε δ :=
  ⟨fun Z => h.1 (liftSample Z), h.2.1, h.2.2.1,
    fun _ _ hXY => h.2.2.2 _ _ (hammingAdj_liftSample hXY)⟩

/-- Classification error event (tie-as-error convention `⟨w, y(x, 1)⟩ ≤ 0`) for halfspace `w`. -/
def misclassSet {d : ℕ} (w : Fin (d + 1) → ℝ) : Set (LabeledEx d) :=
  { ex | dot w (liftLabeled ex) ≤ 0 }

lemma measurableSet_misclassSet {d : ℕ} (w : Fin (d + 1) → ℝ) :
    MeasurableSet (misclassSet w) :=
  measurableSet_le (measurable_dot_pair.comp (measurable_const.prodMk measurable_liftLabeled))
    measurable_const

/-- **True Distributional Classification Error** of a proper halfspace `w ∈ ℝ^{d+1}` under labeled
distribution `𝒟`: `err_𝒟(w) = Pr_{(x,y) ~ 𝒟}[⟨w, y(x, 1)⟩ ≤ 0] ∈ [0, 1]`. -/
noncomputable def popErr {d : ℕ} (𝒟 : Measure (LabeledEx d)) (w : Fin (d + 1) → ℝ) : ℝ :=
  (𝒟 (misclassSet w)).toReal

lemma measurable_popErr {d : ℕ} (𝒟 : Measure (LabeledEx d)) [IsProbabilityMeasure 𝒟] :
    Measurable (popErr 𝒟) := by
  let S : Set ((Fin (d + 1) → ℝ) × LabeledEx d) := { p | dot p.1 (liftLabeled p.2) ≤ 0 }
  have hS : MeasurableSet S :=
    measurableSet_le
      (measurable_dot_pair.comp (measurable_fst.prodMk (measurable_liftLabeled.comp measurable_snd)))
      measurable_const
  have hind : Measurable (S.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS
  have hmeas : Measurable (fun w : Fin (d + 1) → ℝ =>
      ∫⁻ ex, S.indicator (fun _ => (1 : ℝ≥0∞)) (w, ex) ∂𝒟) :=
    hind.lintegral_prod_right'
  have heq : popErr 𝒟 = fun w : Fin (d + 1) → ℝ =>
      (∫⁻ ex, S.indicator (fun _ => (1 : ℝ≥0∞)) (w, ex) ∂𝒟).toReal := by
    ext w
    unfold popErr
    congr 1
    rw [← lintegral_indicator_one (measurableSet_misclassSet w)]
    refine lintegral_congr fun ex => ?_
    by_cases h : dot w (liftLabeled ex) ≤ 0 <;> simp [S, misclassSet, h]
  rw [heq]
  exact hmeas.ennreal_toReal

lemma popErr_nonneg {d : ℕ} (𝒟 : Measure (LabeledEx d)) (w : Fin (d + 1) → ℝ) :
    0 ≤ popErr 𝒟 w :=
  ENNReal.toReal_nonneg

lemma popErr_le_one {d : ℕ} (𝒟 : Measure (LabeledEx d)) [IsProbabilityMeasure 𝒟]
    (w : Fin (d + 1) → ℝ) : popErr 𝒟 w ≤ 1 := by
  unfold popErr
  have hle : 𝒟 (misclassSet w) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  exact (ENNReal.toReal_le_toReal (measure_ne_top 𝒟 _) ENNReal.one_ne_top).mpr hle

lemma popErr_zero {d : ℕ} (𝒟 : Measure (LabeledEx d)) [IsProbabilityMeasure 𝒟] :
    popErr 𝒟 0 = 1 := by
  unfold popErr misclassSet
  have huniv : { ex : LabeledEx d | dot 0 (liftLabeled ex) ≤ 0 } = Set.univ := by
    ext ex; simp [dot_zero_left]
  rw [huniv, measure_univ, ENNReal.toReal_one]

/-- Failure-aware population error of an Algorithm 1 output `o : Alg1Output (d + 1)`:
returns `1` on abort/exhaustion `Sum.inl ()` (`⊥`) and `popErr 𝒟 w` on `Sum.inr w`. -/
noncomputable def outputPopErr {d : ℕ} (𝒟 : Measure (LabeledEx d)) : Alg1Output (d + 1) → ℝ
  | Sum.inl () => 1
  | Sum.inr w => popErr 𝒟 w

lemma measurable_outputPopErr {d : ℕ} (𝒟 : Measure (LabeledEx d)) [IsProbabilityMeasure 𝒟] :
    Measurable (outputPopErr 𝒟) := by
  have heq : outputPopErr 𝒟 = Sum.elim (fun _ : Unit => (1 : ℝ)) (popErr 𝒟) := by
    ext o
    cases o with
    | inl u => cases u; rfl
    | inr w => rfl
  rw [heq]
  exact Measurable.sumElim measurable_const (measurable_popErr 𝒟)

lemma measurableSet_outputPopErr_gt {d n : ℕ} (𝒟 : Measure (LabeledEx d))
    [IsProbabilityMeasure 𝒟] (α : ℝ) :
    MeasurableSet { p : (Fin n → LabeledEx d) × Alg1Output (d + 1) | outputPopErr 𝒟 p.2 > α } :=
  measurableSet_lt measurable_const ((measurable_outputPopErr 𝒟).comp measurable_snd)

/-- IID `n`-sample distribution `𝒟^{⊗ n}` over `(LabeledEx d)^n`. -/
noncomputable def iidSampleLaw {d : ℕ} (𝒟 : Measure (LabeledEx d)) (n : ℕ) :
    Measure (Fin n → LabeledEx d) :=
  Measure.pi (fun _ : Fin n => 𝒟)

instance instIsProbabilityMeasureIidSample {d : ℕ} (𝒟 : Measure (LabeledEx d))
    [IsProbabilityMeasure 𝒟] (n : ℕ) : IsProbabilityMeasure (iidSampleLaw 𝒟 n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => 𝒟)))

/-- **Joint Sample-and-Learner Probability Law `(Z, o)`** for Algorithm 1:
draws `Z ~ 𝒟^{⊗ n}` IID and runs `alg1AdaptiveOutputKernel` on `liftSample Z`! -/
noncomputable def alg1PACJointLaw {d n K R : ℕ} (𝒟 : Measure (LabeledEx d))
    (sp : Alg1PrivacySpec (d + 1) n K R) (α_emp τ_shift : ℝ) :
    Measure ((Fin n → LabeledEx d) × Alg1Output (d + 1)) :=
  (iidSampleLaw 𝒟 n).compProd
    ((alg1AdaptiveOutputKernel sp α_emp τ_shift R).comap liftSample measurable_liftSample)

instance instIsProbabilityMeasureAlg1PACJoint {d n K R : ℕ} (𝒟 : Measure (LabeledEx d))
    [IsProbabilityMeasure 𝒟] (sp : Alg1PrivacySpec (d + 1) n K R) (α_emp τ_shift : ℝ) :
    IsProbabilityMeasure (alg1PACJointLaw 𝒟 sp α_emp τ_shift) := by
  unfold alg1PACJointLaw
  infer_instance

/-- Grid roundness parameter `ρ₀(d, U) = 1 / (2 U (d+1) (U √(d+1))^{d+1})` from Lemma 1
(`lem:roundness`, with `U = 1` covering the Boolean cube `{0, 1}^d`). -/
noncomputable def gridRoundness (d : ℕ) (U : ℝ) : ℝ :=
  1 / (2 * U * ((d + 1 : ℕ) : ℝ) * (U * Real.sqrt ((d + 1 : ℕ) : ℝ)) ^ (d + 1))

lemma gridRoundness_pos {d : ℕ} {U : ℝ} (hU : 1 ≤ U) : 0 < gridRoundness d U := by
  unfold gridRoundness
  have hD_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  positivity

lemma gridRoundness_lt_one {d : ℕ} (hd : 1 ≤ d) {U : ℝ} (hU : 1 ≤ U) :
    gridRoundness d U < 1 := by
  unfold gridRoundness
  have hD_ge2 : (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d + 1 by omega)
  have hsq_ge1 : 1 ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hpow_ge1 : 1 ≤ (U * Real.sqrt ((d + 1 : ℕ) : ℝ)) ^ (d + 1) :=
    one_le_pow₀ (by nlinarith)
  rw [div_lt_one (by positivity)]
  have h2U : (2 : ℝ) ≤ 2 * U := by linarith
  have h2UD : (4 : ℝ) ≤ 2 * U * ((d + 1 : ℕ) : ℝ) := by nlinarith
  nlinarith

/-- Probability-guarded generic union-bound transfer helper (requires `[IsProbabilityMeasure μ]`
and `0 < β < 1/2`, eliminating zero-measure vacuity). -/
theorem pac_union_bound_transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d n : ℕ} {α β : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1 / 2)
    (hβ0 : 0 < β) (_hβ1 : β < 1 / 2)
    (𝒟 : Measure (LabeledEx d)) [IsProbabilityMeasure 𝒟]
    (Z : Ω → Fin n → LabeledEx d)
    (o : Ω → Alg1Output (d + 1))
    (hPart1 : μ { ω | match o ω with
        | Sum.inl () => True
        | Sum.inr w => ¬ (w ≠ 0 ∧ empErr (liftSample (Z ω)) w < α / 4) } ≤
      ENNReal.ofReal (β / 2))
    (hVC : μ { ω | ∃ w : Fin (d + 1) → ℝ, empErr (liftSample (Z ω)) w ≤ α / 4 ∧ popErr 𝒟 w > α } ≤
      ENNReal.ofReal (β / 2)) :
    μ { ω | outputPopErr 𝒟 (o ω) > α } ≤ ENNReal.ofReal β := by
  have hsub : { ω | outputPopErr 𝒟 (o ω) > α } ⊆
      { ω | match o ω with
        | Sum.inl () => True
        | Sum.inr w => ¬ (w ≠ 0 ∧ empErr (liftSample (Z ω)) w < α / 4) } ∪
      { ω | ∃ w : Fin (d + 1) → ℝ, empErr (liftSample (Z ω)) w ≤ α / 4 ∧ popErr 𝒟 w > α } := by
    intro ω hpop
    change outputPopErr 𝒟 (o ω) > α at hpop
    cases ho : o ω with
    | inl u =>
      cases u
      exact Or.inl (by change match o ω with | Sum.inl () => True | Sum.inr _ => _; simp [ho])
    | inr w =>
      rw [ho] at hpop
      dsimp only [outputPopErr] at hpop
      by_cases hgood : w ≠ 0 ∧ empErr (liftSample (Z ω)) w < α / 4
      · exact Or.inr ⟨w, hgood.2.le, hpop⟩
      · exact Or.inl (by
          change match o ω with | Sum.inl () => True | Sum.inr w => ¬(w ≠ 0 ∧ empErr (liftSample (Z ω)) w < α / 4)
          rw [ho]; exact hgood)
  calc μ { ω | outputPopErr 𝒟 (o ω) > α }
      ≤ μ ({ ω | match o ω with
            | Sum.inl () => True
            | Sum.inr w => ¬ (w ≠ 0 ∧ empErr (liftSample (Z ω)) w < α / 4) } ∪
          { ω | ∃ w : Fin (d + 1) → ℝ, empErr (liftSample (Z ω)) w ≤ α / 4 ∧ popErr 𝒟 w > α }) :=
        measure_mono hsub
    _ ≤ μ { ω | match o ω with
            | Sum.inl () => True
            | Sum.inr w => ¬ (w ≠ 0 ∧ empErr (liftSample (Z ω)) w < α / 4) } +
        μ { ω | ∃ w : Fin (d + 1) → ℝ, empErr (liftSample (Z ω)) w ≤ α / 4 ∧ popErr 𝒟 w > α } :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (β / 2) + ENNReal.ofReal (β / 2) := add_le_add hPart1 hVC
    _ = ENNReal.ofReal β := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

lemma measurableEmbedding_sum_inl {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (Sum.inl : α → α ⊕ β) :=
  ⟨Sum.inl_injective, measurable_inl, fun {_s} hs => by
    rw [measurableSet_sum_iff]
    refine ⟨by simpa [Set.preimage_image_eq _ Sum.inl_injective] using hs, ?_⟩
    have hemp : (Sum.inr ⁻¹' (Sum.inl '' _s) : Set β) = ∅ := by ext b; simp
    rw [hemp]; exact MeasurableSet.empty⟩

lemma measurableEmbedding_sum_inr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (Sum.inr : β → α ⊕ β) :=
  ⟨Sum.inr_injective, measurable_inr, fun {_s} hs => by
    rw [measurableSet_sum_iff]
    refine ⟨?_, by simpa [Set.preimage_image_eq _ Sum.inr_injective] using hs⟩
    have hemp : (Sum.inl ⁻¹' (Sum.inr '' _s) : Set α) = ∅ := by ext a; simp
    rw [hemp]; exact MeasurableSet.empty⟩

lemma measurableSet_jointFailure {d n : ℕ} (α : ℝ) :
    MeasurableSet { p : (Fin n → LabeledEx d) × Alg1Output (d + 1) |
      match p.2 with
      | Sum.inl () => True
      | Sum.inr w => w = 0 ∨ α / 4 ≤ empErr (liftSample p.1) w } := by
  have h1 : MeasurableSet (Set.univ ×ˢ (Sum.inl '' (Set.univ : Set Unit)) :
      Set ((Fin n → LabeledEx d) × Alg1Output (d + 1))) :=
    MeasurableSet.univ.prod (measurableEmbedding_sum_inl.measurableSet_image.mpr MeasurableSet.univ)
  have h_emp_m : Measurable (fun q : (Fin n → LabeledEx d) × (Fin (d + 1) → ℝ) =>
      empErr (liftSample q.1) q.2) := by
    unfold empErr
    refine (Finset.measurable_sum Finset.univ fun i _ => ?_).div_const _
    have hdot : Measurable (fun q : (Fin n → LabeledEx d) × (Fin (d + 1) → ℝ) =>
        dot q.2 (liftLabeled (q.1 i))) :=
      measurable_dot_pair.comp
        (measurable_snd.prodMk (measurable_liftLabeled.comp ((measurable_pi_apply i).comp measurable_fst)))
    exact Measurable.ite (measurableSet_le hdot measurable_const) measurable_const measurable_const
  let Bbad : Set ((Fin n → LabeledEx d) × (Fin (d + 1) → ℝ)) :=
    { q | q.2 = 0 ∨ α / 4 ≤ empErr (liftSample q.1) q.2 }
  have hBbad_m : MeasurableSet Bbad :=
    (measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_le measurable_const h_emp_m)
  have h2 : MeasurableSet ((fun q : (Fin n → LabeledEx d) × (Fin (d + 1) → ℝ) =>
      (q.1, (Sum.inr q.2 : Alg1Output (d + 1)))) '' Bbad) := by
    have hemb : MeasurableEmbedding (fun q : (Fin n → LabeledEx d) × (Fin (d + 1) → ℝ) =>
        (q.1, (Sum.inr q.2 : Alg1Output (d + 1)))) :=
      MeasurableEmbedding.id.prodMap measurableEmbedding_sum_inr
    exact hemb.measurableSet_image.mpr hBbad_m
  have heq : { p : (Fin n → LabeledEx d) × Alg1Output (d + 1) |
      match p.2 with
      | Sum.inl () => True
      | Sum.inr w => w = 0 ∨ α / 4 ≤ empErr (liftSample p.1) w } =
      (Set.univ ×ˢ (Sum.inl '' (Set.univ : Set Unit))) ∪
      ((fun q : (Fin n → LabeledEx d) × (Fin (d + 1) → ℝ) =>
        (q.1, (Sum.inr q.2 : Alg1Output (d + 1)))) '' Bbad) := by
    ext ⟨Z, o⟩
    cases o with
    | inl u => cases u; simp
    | inr w =>
      constructor
      · intro h
        exact Or.inr ⟨(Z, w), h, rfl⟩
      · rintro (⟨_, ⟨u, _, hu⟩⟩ | ⟨⟨Z', w'⟩, h, heq'⟩)
        · exact absurd hu (by simp)
        · cases heq'
          exact h
  rw [heq]
  exact h1.union h2

/-- Relative-deviation VC sample-size threshold for `(d + 1)`-dimensional homogeneous halfspaces
with universal constant `C_VC > 0`, accuracy `α`, and failure probability `β`. -/
noncomputable def vcSampleThreshold (C_VC : ℝ) (d : ℕ) (α β : ℝ) : ℝ :=
  C_VC * (((d + 1 : ℕ) : ℝ) * Real.log (1 / α) + Real.log (1 / β)) / α

/-- **External Relative-Deviation VC Uniform Convergence Property** (Shalev-Shwartz & Ben-David,
Theorem 28.3) for a single fixed positive universal constant `C_VC > 0`: for every dimension
`d ≥ 1`, every sample size `m > 0`, every accuracy `α ∈ (0, 1 / 2)` and failure probability
`β ∈ (0, 1 / 2)`, and every probability distribution `𝒟` over `LabeledEx d`, whenever
`vcSampleThreshold C_VC d α β ≤ m`, the IID sample law `iidSampleLaw 𝒟 m` satisfies the
`(α / 4 → α)` relative-deviation uniform convergence bound with failure probability at most
`β / 2`. Because `C_VC > 0` is fixed uniformly across all `(d, m, α, β, 𝒟)`, `C_VC` cannot be set
to `0` or tailored to a single `n` (see `halfspaceRelativeVCBound_const_gt`). -/
def HalfspaceRelativeVCBound (C_VC : ℝ) : Prop :=
  0 < C_VC ∧
  ∀ (d m : ℕ), 1 ≤ d → 0 < m →
    ∀ {α β : ℝ}, 0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
      ∀ (𝒟 : Measure (LabeledEx d)) [IsProbabilityMeasure 𝒟],
        vcSampleThreshold C_VC d α β ≤ (m : ℝ) →
        (iidSampleLaw 𝒟 m)
          { Z : Fin m → LabeledEx d | ∃ w : Fin (d + 1) → ℝ,
              empErr (liftSample Z) w ≤ α / 4 ∧ popErr 𝒟 w > α } ≤
          ENNReal.ofReal (β / 2)

/-- **Theorem 2, Part 2 (Proper Margin-Free DP PAC Learning over `[-U, U]^d`, covering `{-U, …, U}^d`)**:
for any probability distribution `𝒟` supported on the real box `[-U, U]^d × {-1, +1}` (covering
the integer grid `{-U, …, U}^d × {-1, +1}`) with a supplied real separator `w*` satisfying
`‖w*‖₂ ≥ 1`, `|w*_j| ≤ (U √(d+1))^{d+1}`, and `⟨w*, y(x,1)⟩ ≥ 1` on the support of `𝒟`, setting
`ρ₀ := gridRoundness d U` and sample size `n` above BOTH the private constant-`1300` threshold
(`alg1SampleThreshold`) and the VC sample threshold (`vcSampleThreshold C_VC d α β`):
1. Algorithm 1's adaptive output kernel `alg1AdaptiveOutput` is **unconditionally**
   `rhoBudget ε δ`-`ProbZCDP` and `(ε, δ)`-`ProbApproxDP` on ALL homogeneous datasets AND on ALL
   labeled datasets via `liftSample`;
2. Under the 5 explicit per-round concentration tail bounds on `alg1AdaptiveTranscript` (for
   realizable samples) and the uniform external relative-deviation VC bound
   `HalfspaceRelativeVCBound C_VC` (applied directly to `hn_vc`), the **actual joint law**
   `alg1PACJointLaw 𝒟 sp` of `(Z, o)` (integrating Part 1 over `Z ~ 𝒟^{⊗ n}` via
   `Measure.compProd_apply`) satisfies the measurable population-error bound
   `Pr_{(Z, o)}[outputPopErr 𝒟 o > α] ≤ β`! -/
theorem theorem2_part2_pac_halfspaces {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    {U α β ε δ C_VC : ℝ} (hU : 1 ≤ U)
    (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    -- Labeled probability distribution 𝒟 on [-U, U]^d × {-1, +1} with supplied margin-1 separator w*
    (𝒟 : Measure (LabeledEx d)) [IsProbabilityMeasure 𝒟]
    (wstar : Fin (d + 1) → ℝ) (hw_ge : 1 ≤ l2Norm wstar)
    (hw_coord : ∀ j : Fin (d + 1), |wstar j| ≤ (U * Real.sqrt ((d + 1 : ℕ) : ℝ)) ^ (d + 1))
    (h𝒟_supp : 𝒟 { ex : LabeledEx d | (∀ j : Fin d, |ex.1 j| ≤ U) ∧
        1 ≤ dot wstar (liftLabeled ex) } = 1)
    -- Explicit private sample complexity threshold (Eq. (10)) AND explicit VC threshold
    (hn_priv : alg1SampleThreshold (d + 1) α β ε δ (gridRoundness d U) ≤ (n : ℝ))
    (hn_vc : vcSampleThreshold C_VC d α β ≤ (n : ℝ))
    -- Explicit external per-round concentration tails on alg1AdaptiveTranscript for realizable samples
    (hTails_all :
     let sp := alg1PrescribedSpec (show 2 ≤ d + 1 by omega) hn hα0 hε hδ0 (by linarith)
       (gridRoundness_pos hU) (gridRoundness_lt_one hd hU)
     let R := roundCount (d + 1) (gridRoundness d U)
     let α_emp : ℝ := α / 4
     let τ_shift : ℝ := 1 / (16 * ((d + 1 : ℕ) : ℝ))
     let β₀ : ℝ := β / (10 * (R : ℝ))
     let M₀ : ℝ := Real.sqrt ((d + 1 : ℕ) : ℝ) + Real.sqrt (2 * Real.log (1 / β₀))
     let S₀ : ℝ := (n : ℝ) * Real.sqrt (rhoBudget ε δ) / Real.sqrt (R : ℝ)
     ∀ Z : Fin n → LabeledEx d,
       (∀ i : Fin n, (∀ j : Fin d, |(Z i).1 j| ≤ U) ∧ 1 ≤ dot wstar (liftLabeled (Z i))) →
       let S := liftSample Z
       let μ := alg1AdaptiveTranscript sp α_emp τ_shift R S
       (∀ r : Fin R, μ (alg1EventE1 sp α_emp τ_shift β₀ S r)ᶜ ≤ ENNReal.ofReal β₀) ∧
       (∀ r : Fin R, μ (alg1EventE2 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤ ENNReal.ofReal β₀) ∧
       (∀ r : Fin R, μ (alg1EventE3 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤ ENNReal.ofReal β₀) ∧
       (∀ r : Fin R, μ (alg1EventE4 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤ ENNReal.ofReal β₀) ∧
       (∀ r : Fin R, μ (alg1EventE5 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤ ENNReal.ofReal β₀))
    -- Explicit external uniform relative-deviation VC convergence property for constant C_VC > 0
    (hVC_unif : HalfspaceRelativeVCBound C_VC) :
    let sp := alg1PrescribedSpec (show 2 ≤ d + 1 by omega) hn hα0 hε hδ0 (by linarith)
      (gridRoundness_pos hU) (gridRoundness_lt_one hd hU)
    let R := roundCount (d + 1) (gridRoundness d U)
    let α_emp : ℝ := α / 4
    let τ_shift : ℝ := 1 / (16 * ((d + 1 : ℕ) : ℝ))
    ProbZCDP (alg1AdaptiveOutput sp α_emp τ_shift R) HammingAdj (rhoBudget ε δ) ∧
    ProbApproxDP (alg1AdaptiveOutput sp α_emp τ_shift R) HammingAdj ε δ ∧
    ProbZCDP (fun Z : Fin n → LabeledEx d => alg1AdaptiveOutput sp α_emp τ_shift R (liftSample Z))
      HammingAdj (rhoBudget ε δ) ∧
    ProbApproxDP (fun Z : Fin n → LabeledEx d => alg1AdaptiveOutput sp α_emp τ_shift R (liftSample Z))
      HammingAdj ε δ ∧
    (alg1PACJointLaw 𝒟 sp α_emp τ_shift)
      { p | outputPopErr 𝒟 p.2 > α } ≤ ENNReal.ofReal β := by
  intro sp R α_emp τ_shift
  have hD : 2 ≤ d + 1 := by omega
  have hρ0 : 0 < gridRoundness d U := gridRoundness_pos hU
  have hρ1 : gridRoundness d U < 1 := gridRoundness_lt_one hd hU
  have hpriv := theorem1_alg1_adaptive_privacy (D := d + 1) hε hδ0 (by linarith)
    (1 / (8 * ((d + 1 : ℕ) : ℝ))) α_emp τ_shift hn (alg1InnerSteps_pos hD hα0)
    (roundCount_props (show 1 ≤ d + 1 by omega) hρ0 hρ1).1
  refine ⟨hpriv.2.1, hpriv.2.2,
    probZCDP_comp_liftSample hpriv.2.1, probApproxDP_comp_liftSample hpriv.2.2, ?_⟩
  -- Step 1: Realizable samples have full probability 1 under iidSampleLaw 𝒟 n
  let Supp : Set (LabeledEx d) :=
    { ex | (∀ j : Fin d, |ex.1 j| ≤ U) ∧ 1 ≤ dot wstar (liftLabeled ex) }
  let RealizZ : Set (Fin n → LabeledEx d) := { Z | ∀ i : Fin n, Z i ∈ Supp }
  have hSupp_m : MeasurableSet Supp := by
    have h1 : MeasurableSet { ex : LabeledEx d | ∀ j : Fin d, |ex.1 j| ≤ U } := by
      rw [show { ex : LabeledEx d | ∀ j : Fin d, |ex.1 j| ≤ U } =
          ⋂ j : Fin d, { ex : LabeledEx d | |ex.1 j| ≤ U } by ext ex; simp]
      exact MeasurableSet.iInter fun j =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply j).comp measurable_fst))
          measurable_const
    have h2 : MeasurableSet { ex : LabeledEx d | 1 ≤ dot wstar (liftLabeled ex) } :=
      measurableSet_le measurable_const
        (measurable_dot_pair.comp (measurable_const.prodMk measurable_liftLabeled))
    exact h1.inter h2
  have hSupp_compl0 : 𝒟 Suppᶜ = 0 := by
    have h1 := measure_compl hSupp_m (measure_ne_top 𝒟 Supp)
    rw [measure_univ, h𝒟_supp, tsub_self] at h1
    exact h1
  have hRealizZ_compl0 : (iidSampleLaw 𝒟 n) RealizZᶜ = 0 := by
    have hsub : RealizZᶜ ⊆ ⋃ i : Fin n, (fun Z : Fin n → LabeledEx d => Z i) ⁻¹' Suppᶜ := by
      intro Z hZ
      simp only [RealizZ, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hZ
      obtain ⟨i, hi⟩ := hZ
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    have hle : (iidSampleLaw 𝒟 n) RealizZᶜ ≤
        ∑ i : Fin n, (iidSampleLaw 𝒟 n) ((fun Z : Fin n → LabeledEx d => Z i) ⁻¹' Suppᶜ) :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    have hterm0 : ∀ i : Fin n,
        (iidSampleLaw 𝒟 n) ((fun Z : Fin n → LabeledEx d => Z i) ⁻¹' Suppᶜ) = 0 := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin n => 𝒟) i
      unfold iidSampleLaw
      rw [← Measure.map_apply (measurable_pi_apply i) hSupp_m.compl]
      change (Measure.map (Function.eval i) (Measure.pi fun _ : Fin n => 𝒟)) Suppᶜ = 0
      rw [hmp.map_eq, hSupp_compl0]
    simp_rw [hterm0, Finset.sum_const_zero] at hle
    exact le_antisymm hle bot_le
  -- Step 2: Derive hPart1 on alg1PACJointLaw by integrating Part 1 over Z ~ iidSampleLaw 𝒟 n
  let E_emp : Set ((Fin n → LabeledEx d) × Alg1Output (d + 1)) :=
    { p | match p.2 with
      | Sum.inl () => True
      | Sum.inr w => w = 0 ∨ α / 4 ≤ empErr (liftSample p.1) w }
  have hPart1_joint : (alg1PACJointLaw 𝒟 sp α_emp τ_shift) E_emp ≤ ENNReal.ofReal (β / 2) := by
    unfold alg1PACJointLaw
    rw [Measure.compProd_apply (measurableSet_jointFailure α)]
    have hae : ∀ᵐ Z ∂(iidSampleLaw 𝒟 n),
        ((alg1AdaptiveOutputKernel sp α_emp τ_shift R).comap liftSample measurable_liftSample Z)
          (Prod.mk Z ⁻¹' E_emp) ≤ ENNReal.ofReal (β / 2) := by
      have hmem : ∀ᵐ Z ∂(iidSampleLaw 𝒟 n), Z ∈ RealizZ := by
        rw [ae_iff]; exact hRealizZ_compl0
      filter_upwards [hmem] with Z hZ
      -- Construct the Lemma 1 ball of radius gridRoundness d U around what
      have ha_norm : ∀ i : Fin n, l2Norm (liftSample Z i) ≤ U * Real.sqrt ((d + 1 : ℕ) : ℝ) :=
        fun i => l2Norm_liftLabeled_le hU (Z i) (hZ i).1
      have hw_feas : ∀ i : Fin n, 1 ≤ dot wstar (liftSample Z i) := fun i => (hZ i).2
      have hlem1 := lemma1_roundness_ball_inscribed hD hU (liftSample Z) ha_norm wstar hw_ge hw_feas
      have hhad := lemma1_hadamard_norm_to_roundness hD hU wstar hw_ge hw_coord
      set ρ_w := 1 / (2 * U * Real.sqrt ((d + 1 : ℕ) : ℝ) * l2Norm wstar)
      set what := ((1 - ρ_w) / l2Norm wstar) • wstar
      have hρ_le : gridRoundness d U ≤ ρ_w := hhad.2
      have hball : ∀ v : Fin (d + 1) → ℝ, l2Norm (v - what) ≤ gridRoundness d U →
          v ∈ feasibleCone (liftSample Z) ∩ unitBall (d + 1) := by
        intro v hv
        exact hlem1.2.2 v (hv.trans hρ_le)
      have hp1 := theorem2_part1_homogeneous_lp hD hn hα0 hα1 hβ0 hβ1 hε hε1 hδ0 hδ1 hρ0 hρ1
        hn_priv (liftSample Z) (fun i => liftLabeled_ne_zero (Z i)) what hball (hTails_all Z hZ)
      have hpre_eq : Prod.mk Z ⁻¹' E_emp = alg1FailureSet (liftSample Z) α := by
        ext o; cases o <;> rfl
      rw [ProbabilityTheory.Kernel.comap_apply, hpre_eq]
      exact hp1.2.2
    calc ∫⁻ Z, ((alg1AdaptiveOutputKernel sp α_emp τ_shift R).comap liftSample measurable_liftSample Z)
            (Prod.mk Z ⁻¹' E_emp) ∂(iidSampleLaw 𝒟 n)
        ≤ ∫⁻ _Z, ENNReal.ofReal (β / 2) ∂(iidSampleLaw 𝒟 n) := lintegral_mono_ae hae
      _ = ENNReal.ofReal (β / 2) := by simp
  -- Step 3: Instantiate uniform VC bound at (d, n, α, β, 𝒟) using hn_vc and pull back to alg1PACJointLaw
  have hVC : (iidSampleLaw 𝒟 n)
      { Z : Fin n → LabeledEx d | ∃ w : Fin (d + 1) → ℝ,
          empErr (liftSample Z) w ≤ α / 4 ∧ popErr 𝒟 w > α } ≤
      ENNReal.ofReal (β / 2) :=
    hVC_unif.2 d n hd hn hα0 hα1 hβ0 hβ1 𝒟 hn_vc
  have hVC_joint : (alg1PACJointLaw 𝒟 sp α_emp τ_shift)
      { p | ∃ w : Fin (d + 1) → ℝ, empErr (liftSample p.1) w ≤ α / 4 ∧ popErr 𝒟 w > α } ≤
      ENNReal.ofReal (β / 2) := by
    let Bvc : Set (Fin n → LabeledEx d) :=
      { Z | ∃ w : Fin (d + 1) → ℝ, empErr (liftSample Z) w ≤ α / 4 ∧ popErr 𝒟 w > α }
    have hf_fst : (alg1PACJointLaw 𝒟 sp α_emp τ_shift).map Prod.fst = iidSampleLaw 𝒟 n := by
      unfold alg1PACJointLaw
      exact Measure.fst_compProd (iidSampleLaw 𝒟 n) _
    have hle_map : (alg1PACJointLaw 𝒟 sp α_emp τ_shift) (Prod.fst ⁻¹' Bvc) ≤
        ((alg1PACJointLaw 𝒟 sp α_emp τ_shift).map Prod.fst) Bvc :=
      Measure.le_map_apply measurable_fst.aemeasurable Bvc
    rw [hf_fst] at hle_map
    exact hle_map.trans hVC
  -- Step 4: Combine via probability-guarded PAC union-bound transfer
  have hPart1_equiv : (alg1PACJointLaw 𝒟 sp α_emp τ_shift)
      { p | match p.2 with
        | Sum.inl () => True
        | Sum.inr w => ¬ (w ≠ 0 ∧ empErr (liftSample p.1) w < α / 4) } ≤ ENNReal.ofReal (β / 2) := by
    have heq : { p : (Fin n → LabeledEx d) × Alg1Output (d + 1) | match p.2 with
        | Sum.inl () => True
        | Sum.inr w => ¬ (w ≠ 0 ∧ empErr (liftSample p.1) w < α / 4) } = E_emp := by
      ext ⟨Z, o⟩
      cases o with
      | inl u => cases u; simp [E_emp]
      | inr w => simp only [E_emp, Set.mem_ofPred_eq, not_and, not_lt]; tauto
    rwa [heq]
  exact pac_union_bound_transfer (alg1PACJointLaw 𝒟 sp α_emp τ_shift) hα0 hα1 hβ0 hβ1
    𝒟 Prod.fst Prod.snd hPart1_equiv hVC_joint

/-- **Unit-Box / Boolean Cube `{0, 1}^d` Specialization (`U = 1`) of Theorem 2, Part 2**:
specializes `theorem2_part2_pac_halfspaces` to `U = 1` (support on `[-1, 1]^d × {-1, +1}` with a
supplied real separator `w*`, covering `{0, 1}^d × {-1, +1}` without enforcing Boolean coordinates)
and combines with `lemma1_roundness_bool_log` to give BOTH the exact log identity
`ln(1 / ρ₀) = ((d+3)/2) ln(d+1) + ln 2` AND the simultaneous homogeneous/labeled privacy +
conditional PAC utility guarantee! -/
theorem theorem2_part2_pac_boolean_cube {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    {α β ε δ C_VC : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (𝒟 : Measure (LabeledEx d)) [IsProbabilityMeasure 𝒟]
    (wstar : Fin (d + 1) → ℝ) (hw_ge : 1 ≤ l2Norm wstar)
    (hw_coord : ∀ j : Fin (d + 1), |wstar j| ≤ ((1 : ℝ) * Real.sqrt ((d + 1 : ℕ) : ℝ)) ^ (d + 1))
    (h𝒟_supp : 𝒟 { ex : LabeledEx d | (∀ j : Fin d, |ex.1 j| ≤ 1) ∧
        1 ≤ dot wstar (liftLabeled ex) } = 1)
    (hn_priv : alg1SampleThreshold (d + 1) α β ε δ (gridRoundness d 1) ≤ (n : ℝ))
    (hn_vc : vcSampleThreshold C_VC d α β ≤ (n : ℝ))
    (hTails_all :
      let sp := alg1PrescribedSpec (show 2 ≤ d + 1 by omega) hn hα0 hε hδ0 (by linarith)
        (gridRoundness_pos le_rfl) (gridRoundness_lt_one hd le_rfl)
      let R := roundCount (d + 1) (gridRoundness d 1)
      let α_emp : ℝ := α / 4
      let τ_shift : ℝ := 1 / (16 * ((d + 1 : ℕ) : ℝ))
      let β₀ : ℝ := β / (10 * (R : ℝ))
      let M₀ : ℝ := Real.sqrt ((d + 1 : ℕ) : ℝ) + Real.sqrt (2 * Real.log (1 / β₀))
      let S₀ : ℝ := (n : ℝ) * Real.sqrt (rhoBudget ε δ) / Real.sqrt (R : ℝ)
      ∀ Z : Fin n → LabeledEx d,
        (∀ i : Fin n, (∀ j : Fin d, |(Z i).1 j| ≤ 1) ∧ 1 ≤ dot wstar (liftLabeled (Z i))) →
        let S := liftSample Z
        let μ := alg1AdaptiveTranscript sp α_emp τ_shift R S
        (∀ r : Fin R, μ (alg1EventE1 sp α_emp τ_shift β₀ S r)ᶜ ≤ ENNReal.ofReal β₀) ∧
        (∀ r : Fin R, μ (alg1EventE2 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤ ENNReal.ofReal β₀) ∧
        (∀ r : Fin R, μ (alg1EventE3 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤ ENNReal.ofReal β₀) ∧
        (∀ r : Fin R, μ (alg1EventE4 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤ ENNReal.ofReal β₀) ∧
        (∀ r : Fin R, μ (alg1EventE5 sp α_emp τ_shift S₀ M₀ S r)ᶜ ≤ ENNReal.ofReal β₀))
    (hVC_unif : HalfspaceRelativeVCBound C_VC) :
    let sp := alg1PrescribedSpec (show 2 ≤ d + 1 by omega) hn hα0 hε hδ0 (by linarith)
      (gridRoundness_pos le_rfl) (gridRoundness_lt_one hd le_rfl)
    let R := roundCount (d + 1) (gridRoundness d 1)
    let α_emp : ℝ := α / 4
    let τ_shift : ℝ := 1 / (16 * ((d + 1 : ℕ) : ℝ))
    Real.log (1 / gridRoundness d 1) =
      (((d + 1 : ℕ) : ℝ) + 2) / 2 * Real.log ((d + 1 : ℕ) : ℝ) + Real.log 2 ∧
    ProbZCDP (alg1AdaptiveOutput sp α_emp τ_shift R) HammingAdj (rhoBudget ε δ) ∧
    ProbApproxDP (alg1AdaptiveOutput sp α_emp τ_shift R) HammingAdj ε δ ∧
    ProbZCDP (fun Z : Fin n → LabeledEx d => alg1AdaptiveOutput sp α_emp τ_shift R (liftSample Z))
      HammingAdj (rhoBudget ε δ) ∧
    ProbApproxDP (fun Z : Fin n → LabeledEx d => alg1AdaptiveOutput sp α_emp τ_shift R (liftSample Z))
      HammingAdj ε δ ∧
    (alg1PACJointLaw 𝒟 sp α_emp τ_shift)
      { p | outputPopErr 𝒟 p.2 > α } ≤ ENNReal.ofReal β := by
  have hlog : Real.log (1 / gridRoundness d 1) =
      (((d + 1 : ℕ) : ℝ) + 2) / 2 * Real.log ((d + 1 : ℕ) : ℝ) + Real.log 2 := by
    have h := (lemma1_roundness_bool_log (D := d + 1) (by omega)).2
    simpa [gridRoundness, one_mul, mul_one] using h
  have hpac := theorem2_part2_pac_halfspaces hd hn le_rfl hα0 hα1 hβ0 hβ1 hε hε1 hδ0 hδ1
    𝒟 wstar hw_ge hw_coord h𝒟_supp hn_priv hn_vc hTails_all hVC_unif
  exact ⟨hlog, hpac⟩

/-- **Theorem 2 Arithmetic Complexity Dominance (`O(R K n D)`)**:
when `D ≤ K` and `D ≤ n`, the per-round preconditioning/Accesses 2–4 cost `n D²` and
eigendecomposition cost `D³` are both dominated by the `K n D` linear-coupling cost,
so total arithmetic operations satisfy `R * (K * n * D + n * D² + D³) ≤ 3 * R * K * n * D`. -/
theorem theorem2_arithmetic_complexity {R K n D : ℕ} (hDK : D ≤ K) (hDn : D ≤ n) :
    R * (K * n * D + n * D ^ 2 + D ^ 3) ≤ 3 * R * K * n * D := by
  have h1 : n * D ^ 2 ≤ K * n * D := by
    have : n * D ^ 2 = D * n * D := by ring
    rw [this]; exact Nat.mul_le_mul_right D (Nat.mul_le_mul_right n hDK)
  have h2 : D ^ 3 ≤ K * n * D := by
    have : D ^ 3 = D * D * D := by ring
    rw [this]; exact Nat.mul_le_mul_right D (Nat.mul_le_mul hDK hDn)
  calc R * (K * n * D + n * D ^ 2 + D ^ 3)
      ≤ R * (K * n * D + K * n * D + K * n * D) := Nat.mul_le_mul_left R (by omega)
    _ = 3 * R * K * n * D := by ring

/-! ### 4.4 Appendix A — Hybrid Finite-Precision Analysis (Lemma 4, `lem:fp`) -/

/-- Elementary integer growth bound `D² ≤ 2^(2D - 1)` for every `D ≥ 1`. -/
lemma sq_le_two_pow_two_mul_sub_one {D : ℕ} (hD : 1 ≤ D) : D ^ 2 ≤ 2 ^ (2 * D - 1) := by
  induction D with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      have hih := ih hk
      have hpow : 2 ^ (2 * (k + 2) - 1) = 4 * 2 ^ (2 * (k + 1) - 1) := by
        have heq : 2 * (k + 2) - 1 = (2 * (k + 1) - 1) + 2 := by omega
        rw [heq, pow_add]; ring
      rw [hpow]
      nlinarith

/-- **Lemma 4, Part 1 (Unconditional `P`-Bit Condition-Number Induction, Eq. (12) of `prob06_book.tex`)**:
for `D ≥ 2`, `R ≥ 1`, and fixed-point precision `P = 8 R + 20 D`:
1. Unconditional singular-value bounds from `‖L̂_r⁻¹ - Q₀ f(Λ̂) Q₀ᵀ‖_op ≤ 1/100`:
   `1/3 < 1/√7 - 1/100`, `1 + 1/100 = 1.01`, and `1.01 / (1/√7 - 1/100) < 3.03`;
2. Exact `P`-bit rounding error (Eq. (12)):
   `2^(2R + 1) · D · 2^(-P) = D · 2^(-(6R + 20D - 1)) ≤ 2^(-42) / D`;
3. Rounding condition-number factor `(1 + 2^(-42)) / (1 - 2^(-42)) < 1.0001`;
4. Full unconditional induction: any sequence `κ : ℕ → ℝ` with `κ 0 = 1` and
   `κ (r + 1) ≤ 3.03 * 1.0001 * κ r` satisfies `κ r ≤ 3.2 ^ r < 2 ^ (2 R)` for ALL `r ≤ R`! -/
theorem lemma4_part1_unconditional_conditioning {D R : ℕ} (hD : 2 ≤ D) (hR : 1 ≤ R) :
    let P : ℕ := 8 * R + 20 * D
    ((1 / 3 : ℝ) < 1 / Real.sqrt 7 - 1 / 100) ∧
    ((1.01 : ℝ) / (1 / Real.sqrt 7 - 1 / 100) < 3.03) ∧
    ((2 : ℝ) ^ (2 * R + 1) * (D : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) ≤ (2 : ℝ) ^ (-42 : ℤ) / (D : ℝ)) ∧
    ((1 + (2 : ℝ) ^ (-42 : ℤ)) / (1 - (2 : ℝ) ^ (-42 : ℤ)) < 1.0001) ∧
    (∀ κ : ℕ → ℝ, κ 0 = 1 → (∀ r, 0 ≤ κ r) → (∀ r, κ (r + 1) ≤ 3.03 * 1.0001 * κ r) →
      ∀ r ≤ R, κ r ≤ (3.2 : ℝ) ^ r ∧ (3.2 : ℝ) ^ r < (2 : ℝ) ^ (2 * R)) := by
  intro P
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hsq7_lt : Real.sqrt 7 < 2.646 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hinv7_gt : (1 / 2.646 : ℝ) < 1 / Real.sqrt 7 :=
    one_div_lt_one_div_of_lt hsq7_pos hsq7_lt
  have h1 : (1 / 3 : ℝ) < 1 / Real.sqrt 7 - 1 / 100 := by linarith
  have h2 : (1.01 : ℝ) / (1 / Real.sqrt 7 - 1 / 100) < 3.03 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  -- Eq. (12): 2^(2R + 1) * D * 2^(-P) ≤ 2^(-42) / D
  have h3 : (2 : ℝ) ^ (2 * R + 1) * (D : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) ≤
      (2 : ℝ) ^ (-42 : ℤ) / (D : ℝ) := by
    rw [le_div_iff₀ hD_pos]
    have hD2 : ((D : ℝ) ^ 2) ≤ (2 : ℝ) ^ (2 * D - 1) := by
      exact_mod_cast sq_le_two_pow_two_mul_sub_one (show 1 ≤ D by omega)
    have hpow_le : (2 : ℝ) ^ (2 * R + 1) * (2 : ℝ) ^ (2 * D - 1) * (2 : ℝ) ^ (-(P : ℤ)) ≤
        (2 : ℝ) ^ (-42 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) (2 * R + 1), ← zpow_natCast (2 : ℝ) (2 * D - 1),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : (((2 * R + 1 : ℕ) : ℤ) + ((2 * D - 1 : ℕ) : ℤ) + -(P : ℤ)) ≤ (-42 : ℤ) := by
        dsimp [P]; omega
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
    have hlhs : (2 : ℝ) ^ (2 * R + 1) * (D : ℝ) * (2 : ℝ) ^ (-(P : ℤ)) * (D : ℝ) =
        (2 : ℝ) ^ (2 * R + 1) * (D : ℝ) ^ 2 * (2 : ℝ) ^ (-(P : ℤ)) := by ring
    rw [hlhs]
    refine le_trans ?_ hpow_le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD2 (by positivity)) (by positivity)
  have h4 : (1 + (2 : ℝ) ^ (-42 : ℤ)) / (1 - (2 : ℝ) ^ (-42 : ℤ)) < 1.0001 := by
    have hle : (2 : ℝ) ^ (-42 : ℤ) ≤ (2 : ℝ) ^ (-17 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-42 : ℤ) ≤ -17)
    have h17 : (2 : ℝ) ^ (-17 : ℤ) < 1 / 100000 := by norm_num
    have h2m42 : (2 : ℝ) ^ (-42 : ℤ) < 1 / 100000 := lt_of_le_of_lt hle h17
    have hpos : 0 < 1 - (2 : ℝ) ^ (-42 : ℤ) := by
      have : (2 : ℝ) ^ (-42 : ℤ) < 1 := lt_trans h2m42 (by norm_num)
      exact sub_pos.mpr this
    rw [div_lt_iff₀ hpos]
    have hstep : 1 + (2 : ℝ) ^ (-42 : ℤ) < 1 + 1 / 100000 := add_lt_add_of_le_of_lt le_rfl h2m42
    have hstep2 : 1.0001 * (1 - 1 / 100000) < 1.0001 * (1 - (2 : ℝ) ^ (-42 : ℤ)) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_left h2m42 1) (by norm_num)
    have hnum : (1 + 1 / 100000 : ℝ) < 1.0001 * (1 - 1 / 100000) := by norm_num
    exact lt_trans hstep (lt_trans hnum hstep2)
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro κ hκ0 hκ_nn hκ_step r hr
  have hind : ∀ m, κ m ≤ (3.2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp [hκ0]
    | succ m ih =>
      calc κ (m + 1) ≤ 3.03 * 1.0001 * κ m := hκ_step m
        _ ≤ 3.2 * (3.2 : ℝ) ^ m := by
            have h303 : (3.03 : ℝ) * 1.0001 ≤ 3.2 := by norm_num
            nlinarith [hκ_nn m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3.2) m]
        _ = (3.2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hlt : (3.2 : ℝ) ^ r < (2 : ℝ) ^ (2 * R) := by
    have hpow2 : (2 : ℝ) ^ (2 * R) = (4 : ℝ) ^ R := by
      rw [pow_mul]; norm_num
    rw [hpow2]
    calc (3.2 : ℝ) ^ r ≤ (3.2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hr
      _ < (4 : ℝ) ^ R := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  exact ⟨hind r, hlt⟩

/-- **Lemma 4, Step (b) (Perturbed Quadratic Inequality, Trace Lower Bound, and Halting Sandwich Eq. (13))**:
given exact unit rows `a_ex i` (`‖a_ex i‖₂ = 1`), finite-precision rows `a_hat i` with
`‖a_hat i‖₂ ≤ 1` and `‖a_hat i - a_ex i‖₂ ≤ ε_a` (`0 ≤ ε_a ≤ γ / 32`, `γ > 0`), and nonnegative
weights `qbar i` with `Z = (∑ qbar i)/n > 0`:
1. **Perturbed quadratic inequality**: for every `u ∈ unitSphere D` with `∀ i, 0 < ⟨u, a_ex i⟩`,
   `uᵀ M̂ u ≤ ⟨u, p̂ / Z⟩ + 2 ε_a ≤ ‖p̂ / Z‖₂ + 2 ε_a`;
2. **Trace lower bound**: `1 - 2 ε_a ≤ tr(M̂)`;
3. **Perturbed halting sandwich (Eq. (13))**: for every `u ∈ unitBall D`,
   `empErr a_ex u ≤ (16 / 15) * empH γ a_hat u`! -/
theorem lemma4_perturbed_bounds_and_halting_sandwich {D n : ℕ} (hn : 0 < n)
    {γ ε_a : ℝ} (hγ : 0 < γ) (hε0 : 0 ≤ ε_a) (hε_le : ε_a ≤ γ / 32)
    (a_ex a_hat : Fin n → Fin D → ℝ)
    (ha_ex : ∀ i, l2Norm (a_ex i) = 1)
    (ha_hat : ∀ i, l2Norm (a_hat i) ≤ 1)
    (hdiff : ∀ i, l2Norm (a_hat i - a_ex i) ≤ ε_a)
    (qbar : Fin n → ℝ) (hq : ∀ i, 0 ≤ qbar i)
    (hZ_pos : 0 < (∑ i : Fin n, qbar i) / (n : ℝ)) :
    let Z : ℝ := (∑ i : Fin n, qbar i) / (n : ℝ)
    let p_hat : Fin D → ℝ := (1 / (n : ℝ)) • ∑ i : Fin n, qbar i • a_hat i
    let M_hat : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun a b =>
      (∑ i : Fin n, qbar i * a_hat i a * a_hat i b) / ((n : ℝ) * Z)
    -- (1) Perturbed quadratic inequality
    (∀ u ∈ unitSphere D, (∀ i : Fin n, 0 < dot u (a_ex i)) →
      dot u (M_hat.mulVec u) ≤ dot u p_hat / Z + 2 * ε_a ∧
      dot u p_hat / Z + 2 * ε_a ≤ l2Norm p_hat / Z + 2 * ε_a) ∧
    -- (2) Trace lower bound
    (1 - 2 * ε_a ≤ M_hat.trace) ∧
    -- (3) Perturbed halting sandwich Eq. (13)
    (∀ u ∈ unitBall D, empErr a_ex u ≤ (16 / 15 : ℝ) * empH γ a_hat u) := by
  intro Z p_hat M_hat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_q : ∑ i : Fin n, qbar i = (n : ℝ) * Z := by
    dsimp [Z]; field_simp [hn_pos.ne']
  -- Quadratic form of M_hat
  have hM_quad : ∀ v : Fin D → ℝ, dot v (M_hat.mulVec v) =
      (∑ i : Fin n, qbar i * (dot v (a_hat i)) ^ 2) / ((n : ℝ) * Z) := by
    intro v
    dsimp [M_hat, dot, Matrix.mulVec, dotProduct]
    have hstep1 : ∀ a : Fin D, v a * ∑ b : Fin D,
        ((∑ i : Fin n, qbar i * a_hat i a * a_hat i b) / ((n : ℝ) * Z)) * v b =
        (∑ i : Fin n, qbar i * (v a * a_hat i a) * (∑ b : Fin D, v b * a_hat i b)) /
          ((n : ℝ) * Z) := by
      intro a
      rw [Finset.mul_sum, Finset.sum_div]
      have hpull : ∑ b : Fin D, v a * (((∑ i : Fin n, qbar i * a_hat i a * a_hat i b) /
          ((n : ℝ) * Z)) * v b) =
          ∑ b : Fin D, ∑ i : Fin n, qbar i * (v a * a_hat i a) * (v b * a_hat i b) /
            ((n : ℝ) * Z) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
    simp_rw [hstep1]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hleft : ∑ a : Fin D, qbar i * (v a * a_hat i a) * ∑ b : Fin D, v b * a_hat i b =
        ∑ a : Fin D, ∑ b : Fin D, qbar i * (v a * a_hat i a) * (v b * a_hat i b) := by
      refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
    have hright : qbar i * (∑ a : Fin D, v a * a_hat i a) ^ 2 =
        ∑ a : Fin D, ∑ b : Fin D, qbar i * (v a * a_hat i a) * (v b * a_hat i b) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
    rw [hleft, hright]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Perturbed quadratic inequality
    intro u hu_sph hu_pos
    have hu1 : l2Norm u = 1 := hu_sph
    have hterm : ∀ i : Fin n, (dot u (a_hat i)) ^ 2 ≤ dot u (a_hat i) + 2 * ε_a := by
      intro i
      have ht_le1 : dot u (a_hat i) ≤ 1 := by
        calc dot u (a_hat i) ≤ l2Norm u * l2Norm (a_hat i) := dot_le_l2Norm_mul _ _
          _ ≤ 1 * 1 := by rw [hu1]; linarith [ha_hat i]
          _ = 1 := mul_one 1
      have ht_ge : -ε_a < dot u (a_hat i) := by
        have hdiff_dot : |dot u (a_hat i - a_ex i)| ≤ ε_a := by
          calc |dot u (a_hat i - a_ex i)| ≤ l2Norm u * l2Norm (a_hat i - a_ex i) :=
                abs_dot_le_l2Norm_mul _ _
            _ = l2Norm (a_hat i - a_ex i) := by rw [hu1, one_mul]
            _ ≤ ε_a := hdiff i
        rw [dot_sub_right] at hdiff_dot
        have h1 := (abs_le.mp hdiff_dot).1
        linarith [hu_pos i]
      by_cases ht0 : 0 ≤ dot u (a_hat i)
      · nlinarith
      · -- t ∈ (-ε_a, 0): t² - t = (-t)(1 + (-t)) ≤ ε_a (1 + ε_a) ≤ 2 ε_a (since ε_a ≤ 1? Wait: if ε_a > 1 then t² ≤ 1 and -t ≤ 1 so t² - t ≤ 2 ≤ 2 ε_a!)
        have ht_ge_neg1 : -1 ≤ dot u (a_hat i) := by
          have habs : |dot u (a_hat i)| ≤ 1 := by
            calc |dot u (a_hat i)| ≤ l2Norm u * l2Norm (a_hat i) := abs_dot_le_l2Norm_mul _ _
              _ ≤ 1 * 1 := by rw [hu1]; linarith [ha_hat i]
              _ = 1 := mul_one 1
          exact (abs_le.mp habs).1
        nlinarith
    have hsum_le : ∑ i : Fin n, qbar i * (dot u (a_hat i)) ^ 2 ≤
        (∑ i : Fin n, qbar i * dot u (a_hat i)) + (∑ i : Fin n, qbar i) * (2 * ε_a) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (hterm i) (hq i)
      linarith
    have hdot_pZ : (∑ i : Fin n, qbar i * dot u (a_hat i)) / ((n : ℝ) * Z) = dot u p_hat / Z := by
      dsimp [p_hat]
      rw [dot_smul_right, dot_sum_right]
      simp_rw [dot_smul_right]
      ring
    have hpart1 : dot u (M_hat.mulVec u) ≤ dot u p_hat / Z + 2 * ε_a := by
      rw [hM_quad u]
      calc (∑ i : Fin n, qbar i * (dot u (a_hat i)) ^ 2) / ((n : ℝ) * Z)
          ≤ ((∑ i : Fin n, qbar i * dot u (a_hat i)) + (∑ i : Fin n, qbar i) * (2 * ε_a)) /
              ((n : ℝ) * Z) := div_le_div_of_nonneg_right hsum_le (by positivity)
        _ = (∑ i : Fin n, qbar i * dot u (a_hat i)) / ((n : ℝ) * Z) +
              (∑ i : Fin n, qbar i) * (2 * ε_a) / ((n : ℝ) * Z) := add_div _ _ _
        _ = dot u p_hat / Z + 2 * ε_a := by
            rw [hdot_pZ, hsum_q, mul_div_cancel_left₀ _ (by positivity)]
    have hpart2 : dot u p_hat / Z + 2 * ε_a ≤ l2Norm p_hat / Z + 2 * ε_a := by
      change 0 < Z at hZ_pos
      have hcs : dot u p_hat ≤ l2Norm p_hat := by
        simpa [hu1] using dot_le_l2Norm_mul u p_hat
      have := div_le_div_of_nonneg_right hcs hZ_pos.le
      linarith
    exact ⟨hpart1, hpart2⟩
  · -- (2) Trace lower bound: tr(M̂) ≥ 1 - 2 ε_a
    have htr_eq : M_hat.trace = (∑ i : Fin n, qbar i * normSq (a_hat i)) / ((n : ℝ) * Z) := by
      dsimp [M_hat, Matrix.trace, Matrix.diag]
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold normSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hns_ge : ∀ i : Fin n, 1 - 2 * ε_a ≤ normSq (a_hat i) := by
      intro i
      have htri : 1 - ε_a ≤ l2Norm (a_hat i) := by
        have h1 : l2Norm (a_ex i) ≤ l2Norm (a_hat i) + l2Norm (a_ex i - a_hat i) := by
          have := l2Norm_add_le (a_hat i) (a_ex i - a_hat i)
          simpa using this
        have hsym : l2Norm (a_ex i - a_hat i) = l2Norm (a_hat i - a_ex i) := by
          have : a_ex i - a_hat i = -(a_hat i - a_ex i) := by ext j; simp
          rw [this, l2Norm_neg]
        rw [ha_ex i, hsym] at h1
        linarith [hdiff i]
      by_cases h1 : 1 - ε_a ≤ 0
      · have := normSq_nonneg (a_hat i)
        linarith
      · push Not at h1
        have hsq := pow_le_pow_left₀ h1.le htri 2
        rw [l2Norm_sq] at hsq
        nlinarith [sq_nonneg ε_a]
    rw [htr_eq]
    calc 1 - 2 * ε_a
        = ((∑ i : Fin n, qbar i) * (1 - 2 * ε_a)) / ((n : ℝ) * Z) := by
          rw [hsum_q, mul_div_cancel_left₀ _ (by positivity)]
      _ ≤ (∑ i : Fin n, qbar i * normSq (a_hat i)) / ((n : ℝ) * Z) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hns_ge i) (hq i)
  · -- (3) Perturbed halting sandwich Eq. (13)
    intro u hu_ball
    unfold empErr empH
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hn_pos, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hmis : dot u (a_ex i) ≤ 0
    · simp only [hmis, ↓reduceIte]
      have hdot_le : dot u (a_hat i) ≤ ε_a := by
        have h1 : dot u (a_hat i - a_ex i) ≤ ε_a := by
          calc dot u (a_hat i - a_ex i) ≤ l2Norm u * l2Norm (a_hat i - a_ex i) := dot_le_l2Norm_mul _ _
            _ ≤ 1 * ε_a := mul_le_mul hu_ball (hdiff i) (l2Norm_nonneg _) zero_le_one
            _ = ε_a := one_mul ε_a
        rw [dot_sub_right] at h1
        linarith
      have hratio : 15 / 16 ≤ 1 - ε_a / γ := by
        have : ε_a / γ ≤ 1 / 32 := by rw [div_le_iff₀ hγ]; linarith
        linarith
      have hh_ge : (15 / 16 : ℝ) ≤ hGamma γ (dot u (a_hat i)) := by
        -- h_γ(t) = min(1, (2/γ) ψ_γ(t)) = q_γ(t)^2 for t ≥ 0 and 1 for t ≤ 0
        rw [hGamma_eq_min hγ]
        refine le_min (by norm_num) ?_
        by_cases ht0 : dot u (a_hat i) ≤ 0
        · unfold psiGamma
          simp only [ht0, ↓reduceIte]
          have hval : 2 / γ * (γ / 2 - dot u (a_hat i)) = 1 - 2 * dot u (a_hat i) / γ := by
            field_simp [hγ.ne']
          rw [hval]
          have hpos_term : 0 ≤ -(2 * dot u (a_hat i)) / γ := div_nonneg (by linarith) hγ.le
          have hneg : -(2 * dot u (a_hat i)) / γ = -(2 * dot u (a_hat i) / γ) := neg_div _ _
          linarith
        · push Not at ht0
          have ht_lt : dot u (a_hat i) < γ := by linarith
          unfold psiGamma
          have hnot0 : ¬ (dot u (a_hat i) ≤ 0) := by linarith
          simp only [hnot0, ↓reduceIte, ht_lt, ↓reduceIte]
          have heq : 2 / γ * ((γ - dot u (a_hat i)) ^ 2 / (2 * γ)) =
              ((γ - dot u (a_hat i)) / γ) ^ 2 := by field_simp [hγ.ne']
          rw [heq]
          have hbase : 1 - ε_a / γ ≤ (γ - dot u (a_hat i)) / γ := by
            rw [sub_div, div_self hγ.ne']
            have : dot u (a_hat i) / γ ≤ ε_a / γ := div_le_div_of_nonneg_right hdot_le hγ.le
            linarith
          have hsq : (1 - ε_a / γ) ^ 2 ≤ ((γ - dot u (a_hat i)) / γ) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hbase 2
          have h1516 : (15 / 16 : ℝ) ≤ (1 - ε_a / γ) ^ 2 := by
            have : ε_a / γ ≤ 1 / 32 := by rw [div_le_iff₀ hγ]; linarith
            nlinarith
          linarith
      linarith
    · simp only [hmis, ↓reduceIte]
      have h0 : 0 ≤ hGamma γ (dot u (a_hat i)) := by unfold hGamma; exact sq_nonneg _
      linarith

/-- **Lemma 4, Part 3 (Finite-Precision Volume-Growth Numerical Factors)**:
verifies all four numerical factors in Lemma 4, Part 3 for `D ≥ 2` and `0 ≤ δ_eig ≤ 1 / (1000 D)`:
1. Determinant factor: `1.9970 < √(4 - 3 / (128 D))`;
2. Cone-wide distortion: `(1 + 99 / (128 D))^(D/2) ≤ exp(99/256) < 1.47216` and
   `1.3565 < 1.9970 / 1.47216` (note source erratum in `prob06_book.tex` T1083: the printed
   intermediate quotient `1.9970 / 1.4722 ≈ 1.3564733` is strictly below `1.3565`; keeping one more
   digit `exp(99/256) ≈ 1.472141 < 1.47216` preserves `1.9970 / 1.47216 > 1.3565` honestly);
3. Eigensolver perturbation: `0.9970 < exp(-0.003) ≤ ((1 - δ_eig) / (1 + δ_eig)) ^ D`;
4. Combined finite-precision growth: `1.35 < 1.352 < 1.3565 * 0.9970 * (1 - 3 * 2^(-42))`! -/
theorem lemma4_fp_volume_growth_factor {D : ℕ} (hD : 2 ≤ D)
    {δ_eig : ℝ} (hδ0 : 0 ≤ δ_eig) (hδ_le : δ_eig ≤ 1 / (1000 * (D : ℝ))) :
    ((1.9970 : ℝ) < Real.sqrt (4 - 3 / (128 * (D : ℝ)))) ∧
    ((1 + 99 / (128 * (D : ℝ))) ^ ((D : ℝ) / 2) ≤ Real.exp (99 / 256)) ∧
    (Real.exp (99 / 256) < 1.47216) ∧
    ((1.3565 : ℝ) < 1.9970 / 1.47216) ∧
    ((0.9970 : ℝ) < Real.exp (-0.003) ∧
      Real.exp (-0.003) ≤ ((1 - δ_eig) / (1 + δ_eig)) ^ D) ∧
    ((1.35 : ℝ) < 1.352 ∧
      (1.352 : ℝ) < 1.3565 * 0.9970 * (1 - 3 * (2 : ℝ) ^ (-42 : ℤ))) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h1 : (1.9970 : ℝ) < Real.sqrt (4 - 3 / (128 * (D : ℝ))) := by
    rw [Real.lt_sqrt (by norm_num)]
    have hle : 3 / (128 * (D : ℝ)) ≤ 3 / 256 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h2 : (1 + 99 / (128 * (D : ℝ))) ^ ((D : ℝ) / 2) ≤ Real.exp (99 / 256) := by
    have hstep := Real.rpow_le_rpow (by positivity)
      (show 1 + 99 / (128 * (D : ℝ)) ≤ Real.exp (99 / (128 * (D : ℝ))) by
        linarith [Real.add_one_le_exp (99 / (128 * (D : ℝ)))])
      (by positivity : (0 : ℝ) ≤ (D : ℝ) / 2)
    rw [← Real.exp_mul] at hstep
    have heq : 99 / (128 * (D : ℝ)) * ((D : ℝ) / 2) = 99 / 256 := by
      field_simp [hD_pos.ne']; ring
    rwa [heq] at hstep
  have h3 : Real.exp (99 / 256 : ℝ) < 1.47216 := by
    have hq_le : Real.exp (99 / 1024 : ℝ) < 1.10151 := by
      have hmono : Real.exp (99 / 1024 : ℝ) ≤ Real.exp (0.09668 : ℝ) :=
        Real.exp_le_exp.mpr (by norm_num)
      have hb := Real.exp_bound (x := (0.09668 : ℝ)) (n := 4)
        (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      norm_num at hb
      linarith [(abs_le.mp hb).2]
    have hsq1 : (Real.exp (99 / 1024 : ℝ)) ^ 2 < 1.213325 := by
      have hpow := pow_lt_pow_left₀ hq_le (Real.exp_pos _).le (by norm_num : 2 ≠ 0)
      have hnum : (1.10151 : ℝ) ^ 2 < 1.213325 := by norm_num
      exact lt_trans hpow hnum
    have hsq2 : ((Real.exp (99 / 1024 : ℝ)) ^ 2) ^ 2 < 1.47216 := by
      have hpow := pow_lt_pow_left₀ hsq1 (by positivity) (by norm_num : 2 ≠ 0)
      have hnum : (1.213325 : ℝ) ^ 2 < 1.47216 := by norm_num
      exact lt_trans hpow hnum
    have heq : ((Real.exp (99 / 1024 : ℝ)) ^ 2) ^ 2 = Real.exp (99 / 256 : ℝ) := by
      rw [← pow_mul, ← Real.exp_natCast_mul]
      congr 1; norm_num
    rwa [heq] at hsq2
  have h4 : (1.3565 : ℝ) < 1.9970 / 1.47216 := by norm_num
  have h5a : (0.9970 : ℝ) < Real.exp (-0.003 : ℝ) := by
    have h := Real.add_one_lt_exp (show (-0.003 : ℝ) ≠ 0 by norm_num)
    linarith
  have h5b : Real.exp (-0.003 : ℝ) ≤ ((1 - δ_eig) / (1 + δ_eig)) ^ D := by
    have hδ_small : δ_eig ≤ 1 / 2000 := by
      have : 1 / (1000 * (D : ℝ)) ≤ 1 / 2000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hsingle : Real.exp (-3 * δ_eig) ≤ (1 - δ_eig) / (1 + δ_eig) := by
      rw [show (-3 : ℝ) * δ_eig = -(3 * δ_eig) by ring, Real.exp_neg,
          le_div_iff₀ (by linarith), inv_mul_le_iff₀ (Real.exp_pos _)]
      have hexp := Real.add_one_le_exp (3 * δ_eig)
      have hprod : 1 + δ_eig ≤ (1 - δ_eig) * (1 + 3 * δ_eig) := by nlinarith only [hδ0, hδ_small]
      have hmul := mul_le_mul_of_nonneg_left hexp (by linarith : (0 : ℝ) ≤ 1 - δ_eig)
      linarith
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hsingle D
    rw [← Real.exp_natCast_mul] at hpow
    refine le_trans ?_ hpow
    apply Real.exp_le_exp.mpr
    have hmul : (D : ℝ) * δ_eig ≤ 1 / 1000 := by
      have := mul_le_mul_of_nonneg_left hδ_le hD_pos.le
      have heq : (D : ℝ) * (1 / (1000 * (D : ℝ))) = 1 / 1000 := by field_simp [hD_pos.ne']
      linarith
    linarith
  have h6 : (1.35 : ℝ) < 1.352 ∧
      (1.352 : ℝ) < 1.3565 * 0.9970 * (1 - 3 * (2 : ℝ) ^ (-42 : ℤ)) := by
    have h2m42 : (2 : ℝ) ^ (-42 : ℤ) ≤ (2 : ℝ) ^ (-17 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-42 : ℤ) ≤ -17)
    have h17 : (2 : ℝ) ^ (-17 : ℤ) < 1 / 100000 := by norm_num
    constructor
    · norm_num
    · linarith
  exact ⟨h1, h2, h3, h4, ⟨h5a, h5b⟩, h6⟩

/-! #### Matrix-Level Lemma 4: Singular-Value Conditioning, Halting Output, and Perturbed Cone Volume Growth -/

/-- Two-sided singular-value bounds `0 < smin ≤ σ_min(A) ≤ σ_max(A) ≤ smax` expressed directly
in Euclidean operator norm. -/
def SingValBounds {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) (smin smax : ℝ) : Prop :=
  0 < smin ∧ smin ≤ smax ∧
  (∀ v : Fin D → ℝ, smin * l2Norm v ≤ l2Norm (A.mulVec v)) ∧
  (∀ v : Fin D → ℝ, l2Norm (A.mulVec v) ≤ smax * l2Norm v)

/-- Spectral Gram helper: for any `A : Matrix (Fin D) (Fin D) ℝ`, `G = Aᵀ * A` is Hermitian,
has `G.det = A.det ^ 2`, and satisfies `dot v (G.mulVec v) = normSq (A.mulVec v)`. -/
private lemma gram_matrix_props {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    (A.transpose * A).IsHermitian ∧
    (A.transpose * A).det = (A.det) ^ 2 ∧
    (∀ v : Fin D → ℝ, dot v ((A.transpose * A).mulVec v) = normSq (A.mulVec v)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  · rw [Matrix.det_mul, Matrix.det_transpose, sq]
  · intro v
    rw [← Matrix.mulVec_mulVec, dot_mulVec_transpose, Matrix.transpose_transpose, dot_self]

/-- **Operator-Norm Determinant Bound**: for EVERY `D × D` real matrix `A` with `OpNormLe A c`
(`0 ≤ c`), `|A.det| ≤ c ^ D` (proved via the spectral decomposition of `Aᵀ A`). -/
theorem opNormLe_abs_det_le {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hop : OpNormLe A c) : |A.det| ≤ c ^ D := by
  obtain ⟨hG_herm, hG_det, hG_quad⟩ := gram_matrix_props A
  have heig_bounds : ∀ i : Fin D, 0 ≤ hG_herm.eigenvalues i ∧ hG_herm.eigenvalues i ≤ c ^ 2 := by
    intro i
    let U : Matrix (Fin D) (Fin D) ℝ := hG_herm.eigenvectorUnitary
    let e_i : Fin D → ℝ := Pi.single i 1
    let v : Fin D → ℝ := U.mulVec e_i
    have hv_w : (star U).mulVec v = e_i := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, Unitary.coe_star_mul_self hG_herm.eigenvectorUnitary,
          Matrix.one_mulVec]
    have hv_ns : normSq v = 1 := by
      rw [← normSq_star_eigenvectorUnitary_mulVec hG_herm v, hv_w]
      unfold normSq e_i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hv_norm : l2Norm v = 1 := by unfold l2Norm; rw [hv_ns, Real.sqrt_one]
    have hv_quad : dot v ((A.transpose * A).mulVec v) = hG_herm.eigenvalues i := by
      conv_lhs => rw [← specMap_id hG_herm]
      rw [specMap_quadForm hG_herm id v, hv_w]
      rw [Finset.sum_eq_single i]
      · simp [e_i]
      · intro j _ hj; simp [e_i, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hG_quad v] at hv_quad
    constructor
    · rw [← hv_quad]; exact normSq_nonneg _
    · rw [← hv_quad, ← l2Norm_sq]
      have h1 : l2Norm (A.mulVec v) ≤ c := by simpa [hv_norm] using hop v
      exact pow_le_pow_left₀ (l2Norm_nonneg _) h1 2
  have hprod_le : (A.det) ^ 2 ≤ (c ^ D) ^ 2 := by
    have hdet_eq : (A.transpose * A).det = ∏ i : Fin D, hG_herm.eigenvalues i := by
      conv_lhs => rw [← specMap_id hG_herm]
      exact specMap_det hG_herm id
    rw [← hG_det, hdet_eq]
    calc ∏ i : Fin D, hG_herm.eigenvalues i
        ≤ ∏ _i : Fin D, c ^ 2 := by
          gcongr with i _
          · intro i _; exact (heig_bounds i).1
          · exact (heig_bounds i).2
      _ = (c ^ 2) ^ D := by simp
      _ = (c ^ D) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hsq : |A.det| ^ 2 ≤ (c ^ D) ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg A.det, pow_nonneg hc D]

/-- Every matrix with positive lower singular-value bound `SingValBounds A smin smax` satisfies
`smin ^ D ≤ |A.det|` and is invertible (`IsUnit A.det`). -/
theorem SingValBounds.abs_det_ge_and_isUnit {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    {smin smax : ℝ} (h : SingValBounds A smin smax) :
    smin ^ D ≤ |A.det| ∧ IsUnit A.det := by
  obtain ⟨hsmin_pos, _, hlow, _⟩ := h
  obtain ⟨hG_herm, hG_det, hG_quad⟩ := gram_matrix_props A
  have heig_ge : ∀ i : Fin D, smin ^ 2 ≤ hG_herm.eigenvalues i := by
    intro i
    let U : Matrix (Fin D) (Fin D) ℝ := hG_herm.eigenvectorUnitary
    let e_i : Fin D → ℝ := Pi.single i 1
    let v : Fin D → ℝ := U.mulVec e_i
    have hv_w : (star U).mulVec v = e_i := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, Unitary.coe_star_mul_self hG_herm.eigenvectorUnitary,
          Matrix.one_mulVec]
    have hv_ns : normSq v = 1 := by
      rw [← normSq_star_eigenvectorUnitary_mulVec hG_herm v, hv_w]
      unfold normSq e_i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hv_norm : l2Norm v = 1 := by unfold l2Norm; rw [hv_ns, Real.sqrt_one]
    have hv_quad : dot v ((A.transpose * A).mulVec v) = hG_herm.eigenvalues i := by
      conv_lhs => rw [← specMap_id hG_herm]
      rw [specMap_quadForm hG_herm id v, hv_w]
      rw [Finset.sum_eq_single i]
      · simp [e_i]
      · intro j _ hj; simp [e_i, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hG_quad v] at hv_quad
    rw [← hv_quad, ← l2Norm_sq]
    have h1 : smin ≤ l2Norm (A.mulVec v) := by simpa [hv_norm] using hlow v
    exact pow_le_pow_left₀ hsmin_pos.le h1 2
  have hprod_ge : (smin ^ D) ^ 2 ≤ (A.det) ^ 2 := by
    have hdet_eq : (A.transpose * A).det = ∏ i : Fin D, hG_herm.eigenvalues i := by
      conv_lhs => rw [← specMap_id hG_herm]
      exact specMap_det hG_herm id
    rw [← hG_det, hdet_eq]
    calc (smin ^ D) ^ 2 = (smin ^ 2) ^ D := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = ∏ _i : Fin D, smin ^ 2 := by simp
      _ ≤ ∏ i : Fin D, hG_herm.eigenvalues i := by
          gcongr with i _
          exact heig_ge i
  have hge : smin ^ D ≤ |A.det| := by
    have hsq : (smin ^ D) ^ 2 ≤ |A.det| ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg A.det, pow_pos hsmin_pos D]
  have hne : A.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hge
    linarith [pow_pos hsmin_pos D]
  exact ⟨hge, isUnit_iff_ne_zero.mpr hne⟩

lemma SingValBounds.mul {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℝ} {a1 a2 b1 b2 : ℝ}
    (hA : SingValBounds A a1 a2) (hB : SingValBounds B b1 b2) :
    SingValBounds (A * B) (a1 * b1) (a2 * b2) := by
  refine ⟨mul_pos hA.1 hB.1, mul_le_mul hA.2.1 hB.2.1 hB.1.le (hA.1.le.trans hA.2.1), ?_, ?_⟩
  · intro v
    rw [← Matrix.mulVec_mulVec, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hB.2.2.1 v) hA.1.le).trans (hA.2.2.1 (B.mulVec v))
  · intro v
    rw [← Matrix.mulVec_mulVec, mul_assoc]
    exact (hA.2.2.2 (B.mulVec v)).trans
      (mul_le_mul_of_nonneg_left (hB.2.2.2 v) (hA.1.le.trans hA.2.1))

lemma SingValBounds.smul_pos {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} {a1 a2 c : ℝ}
    (hc : 0 < c) (hA : SingValBounds A a1 a2) :
    SingValBounds (c • A) (c * a1) (c * a2) := by
  refine ⟨mul_pos hc hA.1, mul_le_mul_of_nonneg_left hA.2.1 hc.le, ?_, ?_⟩
  · intro v
    rw [smul_mat_mulVec, l2Norm_smul, abs_of_pos hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.2.2.1 v) hc.le
  · intro v
    rw [smul_mat_mulVec, l2Norm_smul, abs_of_pos hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.2.2.2 v) hc.le

lemma SingValBounds.inv_opNormLe {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} {smin smax : ℝ}
    (hA : SingValBounds A smin smax) :
    OpNormLe A⁻¹ (1 / smin) := by
  have hunit : IsUnit A.det := hA.abs_det_ge_and_isUnit.2
  intro v
  have hmul : A.mulVec (A⁻¹.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hlow := hA.2.2.1 (A⁻¹.mulVec v)
  rw [hmul] at hlow
  rw [one_div_mul_eq_div, le_div_iff₀ hA.1]
  linarith

lemma SingValBounds.entry_le_smax {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} {smin smax : ℝ}
    (hA : SingValBounds A smin smax) (i j : Fin D) :
    |A i j| ≤ smax := by
  let e_j : Fin D → ℝ := Pi.single j 1
  have he_ns : normSq e_j = 1 := by
    unfold normSq e_j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  have he_norm : l2Norm e_j = 1 := by unfold l2Norm; rw [he_ns, Real.sqrt_one]
  have hcol : A.mulVec e_j i = A i j := by
    simp only [Matrix.mulVec, dotProduct, e_j]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h1 : |A i j| ≤ l2Norm (A.mulVec e_j) := by
    rw [← hcol]
    unfold l2Norm normSq
    have hsq : (A.mulVec e_j i) ^ 2 ≤ ∑ k : Fin D, (A.mulVec e_j k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    calc |A.mulVec e_j i| = Real.sqrt ((A.mulVec e_j i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑ k : Fin D, (A.mulVec e_j k) ^ 2) := Real.sqrt_le_sqrt hsq
  have h2 : l2Norm (A.mulVec e_j) ≤ smax := by simpa [he_norm] using hA.2.2.2 e_j
  exact h1.trans h2

lemma SingValBounds.of_perturbation {D : ℕ} {A E : Matrix (Fin D) (Fin D) ℝ} {smin smax δ : ℝ}
    (hA : SingValBounds A smin smax) (hδ0 : 0 ≤ δ) (hδ_lt : δ < smin) (hE : OpNormLe E δ) :
    SingValBounds (A + E) (smin - δ) (smax + δ) := by
  refine ⟨by linarith, by linarith [hA.2.1], ?_, ?_⟩
  · intro v
    have htri : l2Norm (A.mulVec v) ≤ l2Norm ((A + E).mulVec v) + l2Norm (E.mulVec v) := by
      have h1 : A.mulVec v = (A + E).mulVec v + (-(E.mulVec v)) := by
        rw [Matrix.add_mulVec]; ext j; simp
      have h2 := l2Norm_add_le ((A + E).mulVec v) (-(E.mulVec v))
      rw [← h1, l2Norm_neg] at h2
      exact h2
    have h1 := hA.2.2.1 v
    have h2 := hE v
    nlinarith
  · intro v
    rw [Matrix.add_mulVec]
    have htri := l2Norm_add_le (A.mulVec v) (E.mulVec v)
    have h1 := hA.2.2.2 v
    have h2 := hE v
    nlinarith

lemma SingValBounds.of_orthogonal_diag {D : ℕ} {Q : Matrix (Fin D) (Fin D) ℝ}
    (hQ : Q.transpose * Q = 1) {d : Fin D → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ i, a ≤ d i ∧ d i ≤ b) :
    SingValBounds (Q * Matrix.diagonal d * Q.transpose) a b := by
  have hQQ : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
  have hQ_iso : ∀ w : Fin D → ℝ, l2Norm (Q.mulVec w) = l2Norm w := fun w => by
    unfold l2Norm
    congr 1
    rw [← dot_self, dot_mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, dot_self]
  have hQT_iso : ∀ v : Fin D → ℝ, l2Norm (Q.transpose.mulVec v) = l2Norm v := fun v => by
    unfold l2Norm
    congr 1
    rw [← dot_self, dot_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hQQ,
        Matrix.one_mulVec, dot_self]
  refine ⟨ha, hab, ?_, ?_⟩
  · intro v
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hQ_iso, ← Matrix.mulVec_mulVec]
    set w := Q.transpose.mulVec v
    have hw_norm : l2Norm w = l2Norm v := hQT_iso v
    rw [← hw_norm]
    unfold l2Norm normSq
    rw [← Real.sqrt_sq ha.le, ← Real.sqrt_mul (sq_nonneg a)]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.mulVec_diagonal]
    have hsq : a ^ 2 ≤ (d i) ^ 2 := pow_le_pow_left₀ ha.le (hd i).1 2
    nlinarith [sq_nonneg (w i)]
  · intro v
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hQ_iso, ← Matrix.mulVec_mulVec]
    set w := Q.transpose.mulVec v
    have hw_norm : l2Norm w = l2Norm v := hQT_iso v
    rw [← hw_norm]
    unfold l2Norm normSq
    rw [← Real.sqrt_sq (ha.le.trans hab), ← Real.sqrt_mul (sq_nonneg b)]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.mulVec_diagonal]
    have hsq : (d i) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (ha.le.trans (hd i).1) (hd i).2 2
    nlinarith [sq_nonneg (w i)]

/-- **Perturbation of the Identity (`1 + Δ`)**: for any `OpNormLe Δ δ` with `0 ≤ δ < 1`:
1. `SingValBounds (1 + Δ) (1 - δ) (1 + δ)` and `IsUnit (1 + Δ).det`;
2. `OpNormLe (1 + Δ)⁻¹ (1 / (1 - δ))`;
3. `|(1 + Δ)⁻¹.det| ≥ (1 + δ)⁻¹ ^ D`! -/
theorem perturbation_id_singVal_and_det {D : ℕ} {Δ : Matrix (Fin D) (Fin D) ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hΔ : OpNormLe Δ δ) :
    SingValBounds (1 + Δ) (1 - δ) (1 + δ) ∧
    IsUnit (1 + Δ).det ∧
    OpNormLe (1 + Δ)⁻¹ (1 / (1 - δ)) ∧
    ((1 + δ)⁻¹) ^ D ≤ |(1 + Δ)⁻¹.det| := by
  have h1 : SingValBounds (1 : Matrix (Fin D) (Fin D) ℝ) 1 1 :=
    ⟨by norm_num, le_rfl, fun v => by simp, fun v => by simp⟩
  have hsb : SingValBounds (1 + Δ) (1 - δ) (1 + δ) :=
    h1.of_perturbation hδ0 hδ1 hΔ
  have hunit : IsUnit (1 + Δ).det := hsb.abs_det_ge_and_isUnit.2
  have hinv_op : OpNormLe (1 + Δ)⁻¹ (1 / (1 - δ)) := hsb.inv_opNormLe
  have hdet_le : |(1 + Δ).det| ≤ (1 + δ) ^ D :=
    opNormLe_abs_det_le (by linarith) hsb.2.2.2
  have hdet_pos : 0 < |(1 + Δ).det| := abs_pos.mpr (isUnit_iff_ne_zero.mp hunit)
  have hinv_det : ((1 + δ)⁻¹) ^ D ≤ |(1 + Δ)⁻¹.det| := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, inv_pow]
    exact inv_anti₀ hdet_pos hdet_le
  exact ⟨hsb, hunit, hinv_op, hinv_det⟩

/-- Reusable `D`-dimensional Lebesgue Haar cone-volume transport for any linear map `T`
mapping scale-invariant cone `K₁` into scale-invariant cone `K₂` with sphere-distortion bound `≤ c`. -/
lemma cone_volume_transport_linear {D : ℕ}
    (T : Matrix (Fin D) (Fin D) ℝ) {c : ℝ} (hc : 0 < c)
    (K₁ K₂ : Set (Fin D → ℝ))
    (hcone : ∀ u ∈ K₁, T.mulVec u ∈ K₂)
    (hcone_scale1 : ∀ (t : ℝ), 0 < t → ∀ u ∈ K₁, t • u ∈ K₁)
    (hcone_scale2 : ∀ (t : ℝ), 0 < t → ∀ v ∈ K₂, t • v ∈ K₂)
    (hnorm : ∀ u ∈ K₁ ∩ unitSphere D, l2Norm (T.mulVec u) ≤ c) :
    ENNReal.ofReal (|T.det| / c ^ D) * volume (toEuclid '' (K₁ ∩ unitBall D)) ≤
      volume (toEuclid '' (K₂ ∩ unitBall D)) := by
  let eLin : (Fin D → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
    (EuclideanSpace.equiv (Fin D) ℝ).symm.toLinearEquiv
  let T_lin : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
    eLin.toLinearMap.comp (T.mulVecLin.comp eLin.symm.toLinearMap)
  have hT_apply : ∀ u : Fin D → ℝ, T_lin (toEuclid u) = toEuclid (T.mulVec u) := fun u => by
    change eLin (T.mulVec (eLin.symm (eLin u))) = eLin (T.mulVec u)
    rw [eLin.symm_apply_apply]
  have hT_det : LinearMap.det T_lin = T.det := by
    dsimp [T_lin]
    rw [LinearMap.det_conj T.mulVecLin eLin]
    exact Matrix.det_mulVecLin T
  have hsub : T_lin '' (toEuclid '' (K₁ ∩ unitBall D)) ⊆
      (c • ·) '' (toEuclid '' (K₂ ∩ unitBall D)) := by
    rintro _ ⟨_, ⟨u, ⟨hu_cone, hu_ball⟩, rfl⟩, rfl⟩
    rw [hT_apply u]
    let v : Fin D → ℝ := c⁻¹ • (T.mulVec u)
    have hv_eq : c • toEuclid v = toEuclid (T.mulVec u) := by
      have h1 : c • v = T.mulVec u := by
        dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      change toEuclid (c • v) = toEuclid (T.mulVec u)
      rw [h1]
    refine ⟨toEuclid v, ⟨v, ⟨?_, ?_⟩, rfl⟩, hv_eq⟩
    · exact hcone_scale2 c⁻¹ (inv_pos.mpr hc) (T.mulVec u) (hcone u hu_cone)
    · change l2Norm v ≤ 1
      by_cases hu0 : l2Norm u = 0
      · have hu_eq0 : u = 0 := l2Norm_eq_zero_iff.mp hu0
        have hv0 : v = 0 := by simp [v, hu_eq0]
        rw [hv0]; simp [l2Norm, normSq]
      · have hu_pos : 0 < l2Norm u := lt_of_le_of_ne (l2Norm_nonneg u) (Ne.symm hu0)
        let uhat : Fin D → ℝ := (l2Norm u)⁻¹ • u
        have huhat_cone : uhat ∈ K₁ := hcone_scale1 (l2Norm u)⁻¹ (inv_pos.mpr hu_pos) u hu_cone
        have huhat_sph : uhat ∈ unitSphere D := by
          dsimp [unitSphere, uhat]
          rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
        have hT_uhat : l2Norm (T.mulVec uhat) ≤ c := hnorm uhat ⟨huhat_cone, huhat_sph⟩
        have hT_u : l2Norm (T.mulVec u) ≤ c * l2Norm u := by
          have hu_scale : u = l2Norm u • uhat := by
            dsimp [uhat]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
          conv_lhs => rw [hu_scale, Matrix.mulVec_smul, l2Norm_smul, abs_of_pos hu_pos]
          nlinarith
        dsimp [v]
        rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hc)]
        calc c⁻¹ * l2Norm (T.mulVec u)
            ≤ c⁻¹ * (c * l2Norm u) := mul_le_mul_of_nonneg_left hT_u (inv_pos.mpr hc).le
          _ = l2Norm u := by field_simp [hc.ne']
          _ ≤ 1 := hu_ball
  have hvol_lhs : volume (T_lin '' (toEuclid '' (K₁ ∩ unitBall D))) =
      ENNReal.ofReal |T.det| * volume (toEuclid '' (K₁ ∩ unitBall D)) := by
    rw [Measure.addHaar_image_linearMap, hT_det]
  have hvol_rhs : volume ((c • ·) '' (toEuclid '' (K₂ ∩ unitBall D))) =
      ENNReal.ofReal (c ^ D) * volume (toEuclid '' (K₂ ∩ unitBall D)) := by
    let c_lin : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) := c • LinearMap.id
    have hlin_c : (fun x : EuclideanSpace ℝ (Fin D) => c • x) = ⇑c_lin := rfl
    rw [hlin_c, Measure.addHaar_image_linearMap, LinearMap.det_smul, LinearMap.det_id,
        mul_one, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hc D)]
  have hvol_le : ENNReal.ofReal |T.det| * volume (toEuclid '' (K₁ ∩ unitBall D)) ≤
      ENNReal.ofReal (c ^ D) * volume (toEuclid '' (K₂ ∩ unitBall D)) := by
    rw [← hvol_lhs, ← hvol_rhs]
    exact measure_mono hsub
  have hc_pow_pos : 0 < c ^ D := pow_pos hc D
  have hmul := mul_le_mul_of_nonneg_left hvol_le (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (c ^ D)⁻¹)
  rw [← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pow_pos.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pow_pos.le),
      inv_mul_cancel₀ hc_pow_pos.ne', ENNReal.ofReal_one, one_mul,
      inv_mul_eq_div] at hmul
  exact hmul

/-- **Lemma 4, Part 1 — Matrix-Level Unconditional Conditioning & `P`-Bit Relative Perturbation
(Appendix A, Eq. (12) of `prob06_book.tex`)**:
for any finite stored matrix sequence `B : Fin (R + 1) → Matrix (Fin D) (Fin D) ℝ` (`D ≥ 2`, `R ≥ 1`,
`P = 8 R + 20 D`, `B 0 = 1`) produced by per-round eigensolver/fallback factors `L_hat_inv r`,
power-of-two rescaling `M r = 2^(s r) • (B r * L_hat_inv r)` with `max_{i,j} |(M r)_{ij}| ≥ 1/2`,
and `P`-bit rounding `B (r+1) = M r + E_rnd r` with `‖E_rnd r‖_op ≤ D · 2^(-P)`:
1. Every rescaling factor `L_hat_inv r` satisfies `SingValBounds (L_hat_inv r) (1/3) 1.01`;
2. Every stored basis `B r` (`r ≤ R`) is invertible with singular-value condition number
   `smax / smin ≤ 3.2 ^ r < 2 ^ (2 R)` (derived by genuine matrix induction — no scalar recurrence
   assumed!);
3. Every rounding step satisfies `IsUnit (M r).det`, `B (r+1) = M r * (1 + Δ_r)` with
   `Δ_r = (M r)⁻¹ * E_rnd r` and `OpNormLe Δ_r (2^(-42) / D)` (exact matrix-level Eq. (12))! -/
theorem lemma4_part1_matrix_conditioning {D R : ℕ} (hD : 2 ≤ D) (hR : 1 ≤ R)
    (B : Fin (R + 1) → Matrix (Fin D) (Fin D) ℝ) (hB0 : B 0 = 1)
    (L_hat_inv : Fin R → Matrix (Fin D) (Fin D) ℝ)
    -- Either fallback L_hat_inv r = I_D, or backward-stable perturbed spectral factor with d_i ∈ [1/√7, 1]
    (hL_factor : ∀ r : Fin R,
      L_hat_inv r = 1 ∨
      ∃ (Q : Matrix (Fin D) (Fin D) ℝ) (d : Fin D → ℝ),
        Q.transpose * Q = 1 ∧
        (∀ i : Fin D, 1 / Real.sqrt 7 ≤ d i ∧ d i ≤ 1) ∧
        OpNormLe (L_hat_inv r - Q * Matrix.diagonal d * Q.transpose) (1 / 100))
    -- Power-of-two normalization and P-bit entrywise rounding error (P = 8R + 20D)
    (s : Fin R → ℤ)
    (hM_max : ∀ r : Fin R, ∃ i j : Fin D,
      (1 / 2 : ℝ) ≤ |((2 : ℝ) ^ (s r) • (B r.castSucc * L_hat_inv r)) i j|)
    (E_rnd : Fin R → Matrix (Fin D) (Fin D) ℝ)
    (hB_step : ∀ r : Fin R, B r.succ = (2 : ℝ) ^ (s r) • (B r.castSucc * L_hat_inv r) + E_rnd r)
    (hE_rnd : ∀ r : Fin R,
      OpNormLe (E_rnd r) ((D : ℝ) * (2 : ℝ) ^ (-((8 * R + 20 * D : ℕ) : ℤ)))) :
    let M : Fin R → Matrix (Fin D) (Fin D) ℝ := fun r => (2 : ℝ) ^ (s r) • (B r.castSucc * L_hat_inv r)
    (∀ r : Fin R, SingValBounds (L_hat_inv r) (1 / 3) 1.01) ∧
    (∀ r : Fin (R + 1), ∃ smin smax : ℝ,
      SingValBounds (B r) smin smax ∧ smax / smin ≤ (3.2 : ℝ) ^ r.val ∧
        (3.2 : ℝ) ^ r.val < (2 : ℝ) ^ (2 * R)) ∧
    (∀ r : Fin R, IsUnit (M r).det ∧
      B r.succ = M r * (1 + (M r)⁻¹ * E_rnd r) ∧
      OpNormLe ((M r)⁻¹ * E_rnd r) ((2 : ℝ) ^ (-42 : ℤ) / (D : ℝ))) := by
  intro M
  have hsc := lemma4_part1_unconditional_conditioning hD hR
  obtain ⟨h13, h303, hEq12, h10001, _⟩ := hsc
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have h2m42_lt1 : (2 : ℝ) ^ (-42 : ℤ) < 1 := by
    have hle : (2 : ℝ) ^ (-42 : ℤ) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    exact lt_of_le_of_lt hle (by norm_num)
  -- Step 1: Singular-value bounds for every L_hat_inv r
  have hL_sb_tight : ∀ r : Fin R,
      SingValBounds (L_hat_inv r) (1 / Real.sqrt 7 - 1 / 100) 1.01 := by
    intro r
    have hsq7_gt1 : 1 < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hinv7_lt1 : 1 / Real.sqrt 7 < 1 := by
      rw [div_lt_one (by linarith)]; exact hsq7_gt1
    rcases hL_factor r with hId | ⟨Q, d, hQ, hd, hpert⟩
    · rw [hId]
      refine ⟨by linarith, by linarith, fun v => ?_, fun v => ?_⟩
      · simp only [Matrix.one_mulVec]
        nlinarith [l2Norm_nonneg v]
      · simp only [Matrix.one_mulVec]
        nlinarith [l2Norm_nonneg v]
    · set A0 := Q * Matrix.diagonal d * Q.transpose
      have hA0 : SingValBounds A0 (1 / Real.sqrt 7) 1 :=
        SingValBounds.of_orthogonal_diag hQ (by positivity) hinv7_lt1.le hd
      have hdecomp : L_hat_inv r = A0 + (L_hat_inv r - A0) := by abel
      rw [hdecomp]
      have hsb := hA0.of_perturbation (by norm_num : (0 : ℝ) ≤ 1 / 100)
        (by linarith : (1 / 100 : ℝ) < 1 / Real.sqrt 7) hpert
      have h101 : (1 : ℝ) + 1 / 100 = 1.01 := by norm_num
      rwa [h101] at hsb
  have hL_sb_13 : ∀ r : Fin R, SingValBounds (L_hat_inv r) (1 / 3) 1.01 := fun r => by
    have h := hL_sb_tight r
    refine ⟨by norm_num, by norm_num, fun v => ?_, h.2.2.2⟩
    calc (1 / 3 : ℝ) * l2Norm v ≤ (1 / Real.sqrt 7 - 1 / 100) * l2Norm v :=
          mul_le_mul_of_nonneg_right h13.le (l2Norm_nonneg v)
      _ ≤ l2Norm ((L_hat_inv r).mulVec v) := h.2.2.1 v
  -- Step 2: Finite matrix induction for m ≤ R
  have hind : ∀ (m : ℕ) (hm : m ≤ R),
      ∃ smin smax : ℝ,
        SingValBounds (B ⟨m, Nat.lt_succ_of_le hm⟩) smin smax ∧
        smax / smin ≤ (3.2 : ℝ) ^ m ∧
        (3.2 : ℝ) ^ m < (2 : ℝ) ^ (2 * R) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, 1, ?_, by norm_num, ?_⟩
      · have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le R)⟩ : Fin (R + 1)) = 0 := rfl
        rw [h0, hB0]
        exact ⟨by norm_num, le_rfl, fun v => by simp, fun v => by simp⟩
      · have h1 : (1 : ℝ) < (2 : ℝ) ^ (2 * R) := by
          have : (2 : ℝ) ^ (2 * R) = (4 : ℝ) ^ R := by rw [pow_mul]; norm_num
          rw [this]
          exact one_lt_pow₀ (by norm_num) (by omega)
        simpa using h1
    | succ m ih =>
      intro hm
      obtain ⟨smin_r, smax_r, hBr, hκ_r, _⟩ := ih (by omega)
      let r : Fin R := ⟨m, by omega⟩
      have hrcast : r.castSucc = ⟨m, Nat.lt_succ_of_le (by omega)⟩ := rfl
      have hrsucc : r.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ (s r) := zpow_pos (by norm_num) (s r)
      have hBr' : SingValBounds (B r.castSucc) smin_r smax_r := by simpa [hrcast] using hBr
      have hM_sb : SingValBounds (M r)
          ((2 : ℝ) ^ (s r) * (smin_r * (1 / Real.sqrt 7 - 1 / 100)))
          ((2 : ℝ) ^ (s r) * (smax_r * 1.01)) :=
        (hBr'.mul (hL_sb_tight r)).smul_pos h2s_pos
      set smin_M := (2 : ℝ) ^ (s r) * (smin_r * (1 / Real.sqrt 7 - 1 / 100))
      set smax_M := (2 : ℝ) ^ (s r) * (smax_r * 1.01)
      have hsmin_M_pos : 0 < smin_M := hM_sb.1
      have hsmax_M_ge : (1 / 2 : ℝ) ≤ smax_M := by
        obtain ⟨i, j, hij⟩ := hM_max r
        exact hij.trans (hM_sb.entry_le_smax i j)
      have hκ_M_eq : smax_M / smin_M =
          (1.01 / (1 / Real.sqrt 7 - 1 / 100)) * (smax_r / smin_r) := by
        dsimp [smax_M, smin_M]
        field_simp [h2s_pos.ne', hBr'.1.ne', (show 1 / Real.sqrt 7 - 1 / 100 ≠ 0 by linarith)]
      have hκ_M_le : smax_M / smin_M ≤ 3.03 * (3.2 : ℝ) ^ m := by
        rw [hκ_M_eq]
        exact mul_le_mul h303.le hκ_r (div_nonneg (hBr'.1.le.trans hBr'.2.1) hBr'.1.le) (by norm_num)
      have h32m1_lt : (3.2 : ℝ) ^ (m + 1) < (2 : ℝ) ^ (2 * R) := by
        have hpow2 : (2 : ℝ) ^ (2 * R) = (4 : ℝ) ^ R := by rw [pow_mul]; norm_num
        rw [hpow2]
        calc (3.2 : ℝ) ^ (m + 1) ≤ (3.2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hm
          _ < (4 : ℝ) ^ R := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
      have hinv_smin_M : 1 / smin_M ≤ (2 : ℝ) ^ (2 * R + 1) := by
        have h1 : 1 / smin_M = (smax_M / smin_M) / smax_M := by
          field_simp [hsmin_M_pos.ne', (by linarith : smax_M ≠ 0)]
        rw [h1]
        calc (smax_M / smin_M) / smax_M
            ≤ (3.03 * (3.2 : ℝ) ^ m) / (1 / 2) :=
              div_le_div₀ (by positivity) hκ_M_le (by norm_num) hsmax_M_ge
          _ = 2 * (3.03 * (3.2 : ℝ) ^ m) := by ring
          _ ≤ 2 * (3.2 : ℝ) ^ (m + 1) := by
              rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3.2) m]
          _ ≤ 2 * (2 : ℝ) ^ (2 * R) := by linarith
          _ = (2 : ℝ) ^ (2 * R + 1) := by rw [pow_succ]; ring
      have hM_inv_op : OpNormLe (M r)⁻¹ ((2 : ℝ) ^ (2 * R + 1)) := fun v =>
        (hM_sb.inv_opNormLe v).trans (mul_le_mul_of_nonneg_right hinv_smin_M (l2Norm_nonneg v))
      have hΔ_op_D : OpNormLe ((M r)⁻¹ * E_rnd r) ((2 : ℝ) ^ (-42 : ℤ) / (D : ℝ)) := fun v => by
        rw [← Matrix.mulVec_mulVec]
        calc l2Norm ((M r)⁻¹.mulVec ((E_rnd r).mulVec v))
            ≤ (2 : ℝ) ^ (2 * R + 1) * l2Norm ((E_rnd r).mulVec v) := hM_inv_op _
          _ ≤ (2 : ℝ) ^ (2 * R + 1) *
                ((D : ℝ) * (2 : ℝ) ^ (-((8 * R + 20 * D : ℕ) : ℤ)) * l2Norm v) :=
              mul_le_mul_of_nonneg_left (hE_rnd r v) (by positivity)
          _ = ((2 : ℝ) ^ (2 * R + 1) * (D : ℝ) *
                (2 : ℝ) ^ (-((8 * R + 20 * D : ℕ) : ℤ))) * l2Norm v := by ring
          _ ≤ ((2 : ℝ) ^ (-42 : ℤ) / (D : ℝ)) * l2Norm v :=
              mul_le_mul_of_nonneg_right hEq12 (l2Norm_nonneg v)
      have hΔ_op : OpNormLe ((M r)⁻¹ * E_rnd r) ((2 : ℝ) ^ (-42 : ℤ)) := fun v => by
        refine (hΔ_op_D v).trans (mul_le_mul_of_nonneg_right ?_ (l2Norm_nonneg v))
        exact div_le_self (by positivity) hD_ge1
      have hM_unit : IsUnit (M r).det := hM_sb.abs_det_ge_and_isUnit.2
      have hB_fact : B r.succ = M r * (1 + (M r)⁻¹ * E_rnd r) := by
        rw [hB_step r, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv (M r) hM_unit, Matrix.one_mul]
      have hIΔ_sb := (perturbation_id_singVal_and_det (by positivity) h2m42_lt1 hΔ_op).1
      have hBnext_sb : SingValBounds (B ⟨m + 1, Nat.lt_succ_of_le hm⟩)
          (smin_M * (1 - (2 : ℝ) ^ (-42 : ℤ)))
          (smax_M * (1 + (2 : ℝ) ^ (-42 : ℤ))) := by
        rw [← hrsucc, hB_fact]
        exact hM_sb.mul hIΔ_sb
      refine ⟨_, _, hBnext_sb, ?_, h32m1_lt⟩
      have hratio : (smax_M * (1 + (2 : ℝ) ^ (-42 : ℤ))) / (smin_M * (1 - (2 : ℝ) ^ (-42 : ℤ))) =
          ((1 + (2 : ℝ) ^ (-42 : ℤ)) / (1 - (2 : ℝ) ^ (-42 : ℤ))) * (smax_M / smin_M) := by
        field_simp [hsmin_M_pos.ne', (show 1 - (2 : ℝ) ^ (-42 : ℤ) ≠ 0 by linarith)]
      rw [hratio]
      calc ((1 + (2 : ℝ) ^ (-42 : ℤ)) / (1 - (2 : ℝ) ^ (-42 : ℤ))) * (smax_M / smin_M)
          ≤ 1.0001 * (3.03 * (3.2 : ℝ) ^ m) :=
            mul_le_mul h10001.le hκ_M_le (div_nonneg (hM_sb.1.le.trans hM_sb.2.1) hsmin_M_pos.le)
              (by norm_num)
        _ ≤ 3.2 * (3.2 : ℝ) ^ m := by
            have : (1.0001 : ℝ) * 3.03 ≤ 3.2 := by norm_num
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3.2) m]
        _ = (3.2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  -- Step 3: Extract the per-round Eq. (12) relative perturbation for every r : Fin R
  refine ⟨hL_sb_13, fun r => hind r.val (Nat.le_of_lt_succ r.isLt), fun r => ?_⟩
  obtain ⟨smin_r, smax_r, hBr, hκ_r, _⟩ := hind r.val (Nat.le_of_lt r.isLt)
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ (s r) := zpow_pos (by norm_num) (s r)
  have hM_sb : SingValBounds (M r)
      ((2 : ℝ) ^ (s r) * (smin_r * (1 / Real.sqrt 7 - 1 / 100)))
      ((2 : ℝ) ^ (s r) * (smax_r * 1.01)) :=
    (hBr.mul (hL_sb_tight r)).smul_pos h2s_pos
  set smin_M := (2 : ℝ) ^ (s r) * (smin_r * (1 / Real.sqrt 7 - 1 / 100))
  set smax_M := (2 : ℝ) ^ (s r) * (smax_r * 1.01)
  have hsmin_M_pos : 0 < smin_M := hM_sb.1
  have hsmax_M_ge : (1 / 2 : ℝ) ≤ smax_M := by
    obtain ⟨i, j, hij⟩ := hM_max r
    exact hij.trans (hM_sb.entry_le_smax i j)
  have hκ_M_le : smax_M / smin_M ≤ 3.03 * (3.2 : ℝ) ^ r.val := by
    have hκ_M_eq : smax_M / smin_M =
        (1.01 / (1 / Real.sqrt 7 - 1 / 100)) * (smax_r / smin_r) := by
      dsimp [smax_M, smin_M]
      field_simp [h2s_pos.ne', hBr.1.ne', (show 1 / Real.sqrt 7 - 1 / 100 ≠ 0 by linarith)]
    rw [hκ_M_eq]
    exact mul_le_mul h303.le hκ_r (div_nonneg (hBr.1.le.trans hBr.2.1) hBr.1.le) (by norm_num)
  have h32m1_lt : (3.2 : ℝ) ^ (r.val + 1) < (2 : ℝ) ^ (2 * R) := by
    have hpow2 : (2 : ℝ) ^ (2 * R) = (4 : ℝ) ^ R := by rw [pow_mul]; norm_num
    rw [hpow2]
    calc (3.2 : ℝ) ^ (r.val + 1) ≤ (3.2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) r.isLt
      _ < (4 : ℝ) ^ R := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have hinv_smin_M : 1 / smin_M ≤ (2 : ℝ) ^ (2 * R + 1) := by
    have h1 : 1 / smin_M = (smax_M / smin_M) / smax_M := by
      field_simp [hsmin_M_pos.ne', (by linarith : smax_M ≠ 0)]
    rw [h1]
    calc (smax_M / smin_M) / smax_M
        ≤ (3.03 * (3.2 : ℝ) ^ r.val) / (1 / 2) :=
          div_le_div₀ (by positivity) hκ_M_le (by norm_num) hsmax_M_ge
      _ = 2 * (3.03 * (3.2 : ℝ) ^ r.val) := by ring
      _ ≤ 2 * (3.2 : ℝ) ^ (r.val + 1) := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3.2) r.val]
      _ ≤ 2 * (2 : ℝ) ^ (2 * R) := by linarith
      _ = (2 : ℝ) ^ (2 * R + 1) := by rw [pow_succ]; ring
  have hM_inv_op : OpNormLe (M r)⁻¹ ((2 : ℝ) ^ (2 * R + 1)) := fun v =>
    (hM_sb.inv_opNormLe v).trans (mul_le_mul_of_nonneg_right hinv_smin_M (l2Norm_nonneg v))
  have hΔ_op_D : OpNormLe ((M r)⁻¹ * E_rnd r) ((2 : ℝ) ^ (-42 : ℤ) / (D : ℝ)) := fun v => by
    rw [← Matrix.mulVec_mulVec]
    calc l2Norm ((M r)⁻¹.mulVec ((E_rnd r).mulVec v))
        ≤ (2 : ℝ) ^ (2 * R + 1) * l2Norm ((E_rnd r).mulVec v) := hM_inv_op _
      _ ≤ (2 : ℝ) ^ (2 * R + 1) *
            ((D : ℝ) * (2 : ℝ) ^ (-((8 * R + 20 * D : ℕ) : ℤ)) * l2Norm v) :=
          mul_le_mul_of_nonneg_left (hE_rnd r v) (by positivity)
      _ = ((2 : ℝ) ^ (2 * R + 1) * (D : ℝ) *
            (2 : ℝ) ^ (-((8 * R + 20 * D : ℕ) : ℤ))) * l2Norm v := by ring
      _ ≤ ((2 : ℝ) ^ (-42 : ℤ) / (D : ℝ)) * l2Norm v :=
          mul_le_mul_of_nonneg_right hEq12 (l2Norm_nonneg v)
  have hM_unit : IsUnit (M r).det := hM_sb.abs_det_ge_and_isUnit.2
  have hB_fact : B r.succ = M r * (1 + (M r)⁻¹ * E_rnd r) := by
    rw [hB_step r, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (M r) hM_unit, Matrix.one_mul]
  exact ⟨hM_unit, hB_fact, hΔ_op_D⟩

/-- **Lemma 4, Part 2 — Halting Returned-Output Guarantee (Appendix A, Step (c))**:
under invertible stored basis `B_r`, row-perturbation `‖a_hat i - a_ex i‖₂ ≤ ε_a ≤ γ / 32`,
and Access-2 error `|H̃ - H(ū; Ŝ)| ≤ α_emp / 8`, whenever the noisy halting check triggers
(`H̃ ≤ (3/4) α_emp`), the returned vector `w = B_r ū` is guaranteed nonzero and achieves
`empErr S (B_r ū) ≤ (14/15) α_emp < α_emp`! -/
theorem lemma4_part2_halting_returned_output {D n : ℕ} (hn : 0 < n)
    {γ ε_a α_emp : ℝ} (hγ : 0 < γ) (hε0 : 0 ≤ ε_a) (hε_le : ε_a ≤ γ / 32)
    (hα0 : 0 < α_emp) (hα1 : α_emp < 1 / 2)
    (S : Fin n → Fin D → ℝ) (hS_nz : ∀ i, S i ≠ 0)
    (B_r : Matrix (Fin D) (Fin D) ℝ) (hBr_unit : IsUnit B_r.det)
    (a_hat : Fin n → Fin D → ℝ)
    (ha_hat : ∀ i, l2Norm (a_hat i) ≤ 1)
    (hdiff : ∀ i, l2Norm (a_hat i - precondDataset B_r S i) ≤ ε_a)
    (u_bar : Fin D → ℝ) (hu_ball : u_bar ∈ unitBall D)
    (H_tilde : ℝ) (hH_err : |H_tilde - empH γ a_hat u_bar| ≤ α_emp / 8)
    (hHalt : H_tilde ≤ (3 / 4 : ℝ) * α_emp) :
    u_bar ≠ 0 ∧
    B_r.mulVec u_bar ≠ 0 ∧
    empErr S (B_r.mulVec u_bar) ≤ (14 / 15 : ℝ) * α_emp ∧
    empErr S (B_r.mulVec u_bar) < α_emp := by
  let a_ex := precondDataset B_r S
  have ha_ex_unit : ∀ i : Fin n, l2Norm (a_ex i) = 1 := fun i => by
    have hBT_nz : B_r.transpose.mulVec (S i) ≠ 0 := by
      intro h0
      have h1 : (B_r.transpose)⁻¹.mulVec (B_r.transpose.mulVec (S i)) = 0 := by rw [h0, Matrix.mulVec_zero]
      have hBT_unit : IsUnit B_r.transpose.det := by simpa [Matrix.det_transpose] using hBr_unit
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBT_unit, Matrix.one_mulVec] at h1
      exact hS_nz i h1
    have hpos : 0 < l2Norm (B_r.transpose.mulVec (S i)) :=
      lt_of_le_of_ne (l2Norm_nonneg _) (fun h => hBT_nz (l2Norm_eq_zero_iff.mp h.symm))
    dsimp [a_ex, precondDataset, normalizeVec]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hpos.ne'), l2Norm_smul,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hH_le : empH γ a_hat u_bar ≤ (7 / 8 : ℝ) * α_emp := by
    have h1 := (abs_le.mp hH_err).1
    linarith
  have hu_nz : u_bar ≠ 0 := by
    intro h0
    rw [h0, empH_zero hn hγ] at hH_le
    linarith
  have hBu_nz : B_r.mulVec u_bar ≠ 0 := by
    intro h0
    have h1 : B_r⁻¹.mulVec (B_r.mulVec u_bar) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B_r hBr_unit, Matrix.one_mulVec] at h1
    exact hu_nz h1
  -- Positive normalization preserves the sign of every inner product ⟨B_r ū, S i⟩
  have herr_eq : empErr S (B_r.mulVec u_bar) = empErr a_ex u_bar := by
    unfold empErr
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hBT_nz : B_r.transpose.mulVec (S i) ≠ 0 := by
      intro h0
      have h1 : (B_r.transpose)⁻¹.mulVec (B_r.transpose.mulVec (S i)) = 0 := by rw [h0, Matrix.mulVec_zero]
      have hBT_unit : IsUnit B_r.transpose.det := by simpa [Matrix.det_transpose] using hBr_unit
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBT_unit, Matrix.one_mulVec] at h1
      exact hS_nz i h1
    have hpos : 0 < l2Norm (B_r.transpose.mulVec (S i)) :=
      lt_of_le_of_ne (l2Norm_nonneg _) (fun h => hBT_nz (l2Norm_eq_zero_iff.mp h.symm))
    have hdot : dot u_bar (a_ex i) =
        (l2Norm (B_r.transpose.mulVec (S i)))⁻¹ * dot (B_r.mulVec u_bar) (S i) := by
      dsimp [a_ex, precondDataset, normalizeVec]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hpos.ne'), dot_smul_right, dot_comm u_bar,
          ← dot_mulVec_transpose, dot_comm]
    have hiff : dot (B_r.mulVec u_bar) (S i) ≤ 0 ↔ dot u_bar (a_ex i) ≤ 0 := by
      rw [hdot]
      exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hpos).le h,
             fun h => nonpos_of_mul_nonpos_right h (inv_pos.mpr hpos)⟩
    by_cases hc : dot (B_r.mulVec u_bar) (S i) ≤ 0
    · simp [hc, hiff.mp hc]
    · have hc' : ¬ dot u_bar (a_ex i) ≤ 0 := fun h => hc (hiff.mpr h)
      simp [hc, hc']
  -- Apply Lemma 4 Step (b) Eq. (13) with qbar = 1
  have hsand := (lemma4_perturbed_bounds_and_halting_sandwich hn hγ hε0 hε_le
    a_ex a_hat ha_ex_unit ha_hat hdiff (fun _ => 1) (fun _ => zero_le_one)
    (by simp; positivity)).2.2 u_bar hu_ball
  have herr_le : empErr S (B_r.mulVec u_bar) ≤ (14 / 15 : ℝ) * α_emp := by
    rw [herr_eq]
    calc empErr a_ex u_bar ≤ (16 / 15 : ℝ) * empH γ a_hat u_bar := hsand
      _ ≤ (16 / 15 : ℝ) * ((7 / 8 : ℝ) * α_emp) := by linarith
      _ = (14 / 15 : ℝ) * α_emp := by ring
  exact ⟨hu_nz, hBu_nz, herr_le, by linarith⟩

/-- **Lemma 4, Part 3 — Matrix-Level Perturbed Cone Volume Growth (Appendix A, Step (d))**:
under invertible stored basis `B_r`, row-perturbation `ε_a ≤ 1 / (256 D)` (`γ = 1/(8D)`),
positive mass `Z > 0`, perturbed dual certificate `‖p̂ / Z‖₂ < γ`, Loewner sandwich
`M̂ ⪯ Ĥ ⪯ M̂ + 2τ I_D` (`τ = 1/(16D)`), eigensolver perturbation `L̂_r⁻¹ = L_r⁻¹ (I + Δ_eig)` with
`‖Δ_eig‖_op ≤ δ_eig ≤ 1/(1000 D)`, and `P`-bit basis rounding
`B_{r+1} = (2^{s_r} B_r L̂_r⁻¹)(I + Δ_r)` with `‖Δ_r‖_op ≤ δ_rnd ≤ 2^(-42)/D`:
transports **actual `D`-dimensional Lebesgue volume** on `EuclideanSpace ℝ (Fin D)` through exact
`L_r`, eigensolver inverse `(I + Δ_eig)⁻¹`, AND `P`-bit rounding inverse `(I + Δ_r)⁻¹` to prove
1. `det(L_r) > 1.9970`;
2. `∀ u ∈ K_r ∩ 𝕊^{D-1}, ‖L_r u‖₂² < 1 + 99 / (128 D)`;
3. `volume (K_{r+1} ∩ B₂(0,1)) ≥ 1.352 · volume (K_r ∩ B₂(0,1)) ≥ 1.35 · volume (K_r ∩ B₂(0,1))`.

Scope note relative to `sources/prob06_book.tex` (Appendix A, Lemma 4): this matrix-level theorem
takes `Z > 0`, `‖p̂/Z‖₂ < γ`, the Loewner sandwich, and the operator-norm perturbation bounds as
explicit inputs (without a noisy mass guard, nonhalting hypothesis, fallback flag, bit-model
arithmetic, or discrete privacy proof), and states a non-strict multiplicative volume inequality
(which holds even when `K_r` is empty; positive cone volume follows separately from realizability
with a positive-radius inscribed ball). -/
theorem lemma4_part3_perturbed_cone_volume_growth {D n : ℕ} (hD : 2 ≤ D) (hn : 0 < n)
    {γ ε_a δ_eig δ_rnd : ℝ} (hγ : 0 < γ) (hγ_eq : γ = 1 / (8 * (D : ℝ)))
    (hε0 : 0 ≤ ε_a) (hε_le : ε_a ≤ 1 / (256 * (D : ℝ)))
    (hδ_eig0 : 0 ≤ δ_eig) (hδ_eig_le : δ_eig ≤ 1 / (1000 * (D : ℝ)))
    (hδ_rnd0 : 0 ≤ δ_rnd) (hδ_rnd_le : δ_rnd ≤ (2 : ℝ) ^ (-42 : ℤ) / (D : ℝ))
    (S : Fin n → Fin D → ℝ) (hS_nz : ∀ i, S i ≠ 0)
    (B_r : Matrix (Fin D) (Fin D) ℝ) (hBr_unit : IsUnit B_r.det)
    (a_hat : Fin n → Fin D → ℝ)
    (ha_hat : ∀ i, l2Norm (a_hat i) ≤ 1)
    (hdiff : ∀ i, l2Norm (a_hat i - precondDataset B_r S i) ≤ ε_a)
    (qbar : Fin n → ℝ) (hq : ∀ i, 0 ≤ qbar i)
    (hZ_pos : 0 < (∑ i : Fin n, qbar i) / (n : ℝ))
    (hp_over_Z : l2Norm ((1 / (n : ℝ)) • ∑ i : Fin n, qbar i • a_hat i) /
      ((∑ i : Fin n, qbar i) / (n : ℝ)) < γ)
    (H_hat : Matrix (Fin D) (Fin D) ℝ) (hH_herm : H_hat.IsHermitian)
    (hM_le_H : MatLe
      (Matrix.of fun a b =>
        (∑ i : Fin n, qbar i * a_hat i a * a_hat i b) /
          ((n : ℝ) * ((∑ i : Fin n, qbar i) / (n : ℝ))))
      H_hat)
    (hH_le_M2τ : MatLe H_hat
      ((Matrix.of fun a b =>
        (∑ i : Fin n, qbar i * a_hat i a * a_hat i b) /
          ((n : ℝ) * ((∑ i : Fin n, qbar i) / (n : ℝ)))) +
        (2 * (1 / (16 * (D : ℝ)))) • (1 : Matrix (Fin D) (Fin D) ℝ)))
    (Δ_eig Δ_r : Matrix (Fin D) (Fin D) ℝ)
    (hΔ_eig : OpNormLe Δ_eig δ_eig) (hΔ_r : OpNormLe Δ_r δ_rnd)
    (s_r : ℤ) :
    let L_r : Matrix (Fin D) (Fin D) ℝ :=
      specMap hH_herm (fun t => Real.sqrt (1 + 3 * clip 0 2 t))
    let L_inv : Matrix (Fin D) (Fin D) ℝ :=
      specMap hH_herm (fun t => (Real.sqrt (1 + 3 * clip 0 2 t))⁻¹)
    let L_hat_inv : Matrix (Fin D) (Fin D) ℝ := L_inv * (1 + Δ_eig)
    let B_next : Matrix (Fin D) (Fin D) ℝ :=
      ((2 : ℝ) ^ s_r • (B_r * L_hat_inv)) * (1 + Δ_r)
    let K_r : Set (Fin D → ℝ) := { u | B_r.mulVec u ∈ feasibleCone S }
    let K_next : Set (Fin D → ℝ) := { u | B_next.mulVec u ∈ feasibleCone S }
    ((1.9970 : ℝ) < L_r.det) ∧
    (∀ u ∈ K_r ∩ unitSphere D, normSq (L_r.mulVec u) < 1 + 99 / (128 * (D : ℝ))) ∧
    (ENNReal.ofReal 1.352 * volume (toEuclid '' (K_r ∩ unitBall D)) ≤
      volume (toEuclid '' (K_next ∩ unitBall D))) ∧
    (ENNReal.ofReal 1.35 * volume (toEuclid '' (K_r ∩ unitBall D)) ≤
      volume (toEuclid '' (K_next ∩ unitBall D))) := by
  intro L_r L_inv L_hat_inv B_next K_r K_next
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hε_le_γ : ε_a ≤ γ / 32 := by
    rw [hγ_eq]
    have heq : 1 / (8 * (D : ℝ)) / 32 = 1 / (256 * (D : ℝ)) := by ring
    linarith
  let a_ex := precondDataset B_r S
  let Z : ℝ := (∑ i : Fin n, qbar i) / (n : ℝ)
  let M_hat : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun a b =>
    (∑ i : Fin n, qbar i * a_hat i a * a_hat i b) / ((n : ℝ) * Z)
  have ha_ex_unit : ∀ i : Fin n, l2Norm (a_ex i) = 1 := fun i => by
    have hBT_nz : B_r.transpose.mulVec (S i) ≠ 0 := by
      intro h0
      have h1 : (B_r.transpose)⁻¹.mulVec (B_r.transpose.mulVec (S i)) = 0 := by rw [h0, Matrix.mulVec_zero]
      have hBT_unit : IsUnit B_r.transpose.det := by simpa [Matrix.det_transpose] using hBr_unit
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBT_unit, Matrix.one_mulVec] at h1
      exact hS_nz i h1
    have hpos : 0 < l2Norm (B_r.transpose.mulVec (S i)) :=
      lt_of_le_of_ne (l2Norm_nonneg _) (fun h => hBT_nz (l2Norm_eq_zero_iff.mp h.symm))
    dsimp [a_ex, precondDataset, normalizeVec]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hpos.ne'), l2Norm_smul,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hstep_b := lemma4_perturbed_bounds_and_halting_sandwich hn hγ hε0 hε_le_γ
    a_ex a_hat ha_ex_unit ha_hat hdiff qbar hq hZ_pos
  have hM_herm : M_hat.IsHermitian := by
    unfold Matrix.IsHermitian
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, M_hat, Matrix.of_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  have hsum_q : ∑ i : Fin n, qbar i = (n : ℝ) * Z := by
    dsimp [Z]; field_simp [hn_pos.ne']
  have hM_quad : ∀ v : Fin D → ℝ, dot v (M_hat.mulVec v) =
      (∑ i : Fin n, qbar i * (dot v (a_hat i)) ^ 2) / ((n : ℝ) * Z) := by
    intro v
    dsimp [M_hat, dot, Matrix.mulVec, dotProduct]
    have hstep1 : ∀ a : Fin D, v a * ∑ b : Fin D,
        ((∑ i : Fin n, qbar i * a_hat i a * a_hat i b) / ((n : ℝ) * Z)) * v b =
        (∑ i : Fin n, qbar i * (v a * a_hat i a) * (∑ b : Fin D, v b * a_hat i b)) /
          ((n : ℝ) * Z) := by
      intro a
      rw [Finset.mul_sum, Finset.sum_div]
      have hpull : ∑ b : Fin D, v a * (((∑ i : Fin n, qbar i * a_hat i a * a_hat i b) /
          ((n : ℝ) * Z)) * v b) =
          ∑ b : Fin D, ∑ i : Fin n, qbar i * (v a * a_hat i a) * (v b * a_hat i b) /
            ((n : ℝ) * Z) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
    simp_rw [hstep1]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hleft : ∑ a : Fin D, qbar i * (v a * a_hat i a) * ∑ b : Fin D, v b * a_hat i b =
        ∑ a : Fin D, ∑ b : Fin D, qbar i * (v a * a_hat i a) * (v b * a_hat i b) := by
      refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
    have hright : qbar i * (∑ a : Fin D, v a * a_hat i a) ^ 2 =
        ∑ a : Fin D, ∑ b : Fin D, qbar i * (v a * a_hat i a) * (v b * a_hat i b) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
    rw [hleft, hright]
  have hM_psd : MatLe 0 M_hat := fun v => by
    rw [Matrix.zero_mulVec, dot_zero_right, hM_quad v]
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (sq_nonneg _)) (by positivity)
  have hM_le_one : MatLe M_hat 1 := fun v => by
    rw [Matrix.one_mulVec, dot_self, hM_quad v]
    have hsum_le : ∑ i : Fin n, qbar i * (dot v (a_hat i)) ^ 2 ≤
        (∑ i : Fin n, qbar i) * normSq v := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcs : (dot v (a_hat i)) ^ 2 ≤ normSq v := by
        have h1 : |dot v (a_hat i)| ≤ l2Norm v * 1 :=
          (abs_dot_le_l2Norm_mul v (a_hat i)).trans
            (mul_le_mul_of_nonneg_left (ha_hat i) (l2Norm_nonneg v))
        rw [mul_one] at h1
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs, l2Norm_sq] at h2
      exact mul_le_mul_of_nonneg_left hcs (hq i)
    calc (∑ i : Fin n, qbar i * (dot v (a_hat i)) ^ 2) / ((n : ℝ) * Z)
        ≤ ((∑ i : Fin n, qbar i) * normSq v) / ((n : ℝ) * Z) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = normSq v := by rw [hsum_q, mul_div_cancel_left₀ _ (by positivity)]
  -- Eigenvalues of H_hat lie in [0, 2], so clipping is inactive!
  have hH_eig_02 : ∀ i : Fin D, 0 ≤ hH_herm.eigenvalues i ∧ hH_herm.eigenvalues i ≤ 2 := by
    intro i
    constructor
    · refine specMap_eigenvalue_ge_of_loewner hH_herm (fun v => ?_) i
      have h0 := hM_psd v
      rw [Matrix.zero_mulVec, dot_zero_right] at h0
      linarith [hM_le_H v]
    · let U : Matrix (Fin D) (Fin D) ℝ := hH_herm.eigenvectorUnitary
      let e_i : Fin D → ℝ := Pi.single i 1
      let v : Fin D → ℝ := U.mulVec e_i
      have hv_w : (star U).mulVec v = e_i := by
        dsimp [v]
        rw [Matrix.mulVec_mulVec, Unitary.coe_star_mul_self hH_herm.eigenvectorUnitary,
            Matrix.one_mulVec]
      have hv_ns : normSq v = 1 := by
        rw [← normSq_star_eigenvectorUnitary_mulVec hH_herm v, hv_w]
        unfold normSq e_i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hv_quad : dot v (H_hat.mulVec v) = hH_herm.eigenvalues i := by
        conv_lhs => rw [← specMap_id hH_herm]
        rw [specMap_quadForm hH_herm id v, hv_w]
        rw [Finset.sum_eq_single i]
        · simp [e_i]
        · intro j _ hj; simp [e_i, Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hle := hH_le_M2τ v
      rw [hv_quad, Matrix.add_mulVec, dot_add_right, smul_one_mulVec,
          dot_smul_right, dot_self, hv_ns] at hle
      have hM1 : dot v (M_hat.mulVec v) ≤ 1 := by
        have := hM_le_one v; rwa [Matrix.one_mulVec, dot_self, hv_ns] at this
      have h2τ : 2 * (1 / (16 * (D : ℝ))) ≤ 1 := by
        rw [show 2 * (1 / (16 * (D : ℝ))) = 1 / (8 * (D : ℝ)) by ring, div_le_one (by positivity)]
        linarith
      linarith
  have hLr_unclipped : L_r = specMap hH_herm (fun t => Real.sqrt (1 + 3 * t)) := by
    dsimp [L_r]; unfold specMap; congr 2; congr 1; funext i; dsimp only
    rw [clip_eq_self (hH_eig_02 i).1 (hH_eig_02 i).2]
  have hLr_sq : L_r * L_r = (1 : Matrix (Fin D) (Fin D) ℝ) + (3 : ℝ) • H_hat := by
    rw [hLr_unclipped, specMap_mul]
    have h1 : specMap hH_herm (fun t => Real.sqrt (1 + 3 * t) * Real.sqrt (1 + 3 * t)) =
        specMap hH_herm (fun t => 1 + 3 * t) := by
      unfold specMap; congr 2; congr 1; funext i
      exact Real.mul_self_sqrt (by linarith [(hH_eig_02 i).1])
    rw [h1]
    have hlin : specMap hH_herm (fun t => 1 + 3 * t) =
        specMap hH_herm (fun _ => 1) + (3 : ℝ) • specMap hH_herm id := by
      unfold specMap
      rw [show Matrix.diagonal (fun i => (1 : ℝ) + 3 * hH_herm.eigenvalues i) =
          Matrix.diagonal (fun _ => (1 : ℝ)) +
          (3 : ℝ) • Matrix.diagonal (fun i => id (hH_herm.eigenvalues i)) by
        ext a b; by_cases hab : a = b <;> simp [hab]]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hlin, specMap_one, specMap_id]
  have hfp := lemma4_fp_volume_growth_factor hD hδ_eig0 hδ_eig_le
  obtain ⟨hfp1, hfp2, hfp3, hfp4, ⟨hfp5a, hfp5b⟩, ⟨hfp6a, hfp6b⟩⟩ := hfp
  -- Factor 1: Determinant lower bound det(L_r) > 1.9970
  have hdet_gt : (1.9970 : ℝ) < L_r.det := by
    let A := (1 : Matrix (Fin D) (Fin D) ℝ) + (3 : ℝ) • M_hat
    let B := (1 : Matrix (Fin D) (Fin D) ℝ) + (3 : ℝ) • H_hat
    have hA_herm : A.IsHermitian := by
      dsimp [A]; unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hM_herm.eq]; simp
    have hB_herm : B.IsHermitian := by
      dsimp [B]; unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH_herm.eq]; simp
    have hA_eig_pos : ∀ i : Fin D, 0 < hA_herm.eigenvalues i := fun i => by
      have hge : 1 ≤ hA_herm.eigenvalues i :=
        specMap_eigenvalue_ge_of_loewner hA_herm (fun v => by
          dsimp [A]
          rw [Matrix.add_mulVec, dot_add_right, Matrix.one_mulVec, dot_self,
              smul_mat_mulVec, dot_smul_right]
          have h0 := hM_psd v; rw [Matrix.zero_mulVec, dot_zero_right] at h0
          linarith) i
      linarith
    have hAB : MatLe A B := fun v => by
      dsimp [A, B]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, dot_add_right, dot_add_right,
          smul_mat_mulVec 3 M_hat v, smul_mat_mulVec 3 H_hat v, dot_smul_right, dot_smul_right]
      linarith [hM_le_H v]
    have hdet_AB : A.det ≤ B.det := det_le_det_of_loewner hA_herm hB_herm hA_eig_pos hAB
    have hA_det_ge : 4 - 3 / (128 * (D : ℝ)) ≤ A.det := by
      have hA_eq : A = specMap hM_herm (fun t => 1 + 3 * t) := by
        dsimp [A]
        have hlin : specMap hM_herm (fun t => 1 + 3 * t) =
            specMap hM_herm (fun _ => 1) + (3 : ℝ) • specMap hM_herm id := by
          unfold specMap
          rw [show Matrix.diagonal (fun i => (1 : ℝ) + 3 * hM_herm.eigenvalues i) =
              Matrix.diagonal (fun _ => (1 : ℝ)) +
              (3 : ℝ) • Matrix.diagonal (fun i => id (hM_herm.eigenvalues i)) by
            ext a b; by_cases hab : a = b <;> simp [hab]]
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [hlin, specMap_one, specMap_id]
      rw [hA_eq, specMap_det]
      have hM_eig_nn : ∀ i : Fin D, 0 ≤ 3 * hM_herm.eigenvalues i := fun i => by
        have h0 : 0 ≤ hM_herm.eigenvalues i :=
          specMap_eigenvalue_ge_of_loewner hM_herm (fun v => by
            have := hM_psd v; rw [Matrix.zero_mulVec, dot_zero_right] at this; linarith) i
        linarith
      have hprod := one_add_sum_le_prod_one_add Finset.univ
        (fun i : Fin D => 3 * hM_herm.eigenvalues i) (fun i _ => hM_eig_nn i)
      have htr : 3 * (1 - 2 * ε_a) ≤ ∑ i : Fin D, 3 * hM_herm.eigenvalues i := by
        rw [← Finset.mul_sum]
        have htrM : ∑ i : Fin D, hM_herm.eigenvalues i = M_hat.trace :=
          hM_herm.trace_eq_sum_eigenvalues.symm
        rw [htrM]
        linarith [hstep_b.2.1]
      have h6ε : 6 * ε_a ≤ 3 / (128 * (D : ℝ)) := by
        have : 6 * (1 / (256 * (D : ℝ))) = 3 / (128 * (D : ℝ)) := by ring
        linarith
      linarith
    have hB_eq_sq : B.det = (L_r.det) ^ 2 := by
      have h := congrArg Matrix.det hLr_sq
      rw [Matrix.det_mul, ← sq] at h
      exact h.symm
    have hLr_det_nn : 0 ≤ L_r.det := by
      have := (unconditional_rescaling_conditioning hH_herm).2.2.1
      linarith
    have h1997_sq : (1.9970 : ℝ) ^ 2 < 4 - 3 / (128 * (D : ℝ)) := by
      rwa [Real.lt_sqrt (by norm_num)] at hfp1
    nlinarith
  -- Factor 2: Cone-wide distortion ∀ u ∈ K_r ∩ 𝕊^{D-1}, ‖L_r u‖₂² < 1 + 99 / (128 D)
  have hdistort : ∀ u ∈ K_r ∩ unitSphere D,
      normSq (L_r.mulVec u) < 1 + 99 / (128 * (D : ℝ)) := by
    intro u ⟨hu_cone, hu_sph⟩
    have hu_pos_ex : ∀ i : Fin n, 0 < dot u (a_ex i) := fun i => by
      have hBT_nz : B_r.transpose.mulVec (S i) ≠ 0 := by
        intro h0
        have h1 : (B_r.transpose)⁻¹.mulVec (B_r.transpose.mulVec (S i)) = 0 := by rw [h0, Matrix.mulVec_zero]
        have hBT_unit : IsUnit B_r.transpose.det := by simpa [Matrix.det_transpose] using hBr_unit
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBT_unit, Matrix.one_mulVec] at h1
        exact hS_nz i h1
      have hpos : 0 < l2Norm (B_r.transpose.mulVec (S i)) :=
        lt_of_le_of_ne (l2Norm_nonneg _) (fun h => hBT_nz (l2Norm_eq_zero_iff.mp h.symm))
      dsimp [a_ex, precondDataset, normalizeVec]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hpos.ne'), dot_smul_right, dot_comm u,
          ← dot_mulVec_transpose, dot_comm]
      exact mul_pos (inv_pos.mpr hpos) (hu_cone i)
    have huMu := hstep_b.1 u hu_sph hu_pos_ex
    have hu_ns1 : normSq u = 1 := by rw [← l2Norm_sq, hu_sph]; ring
    have huHu_le : dot u (H_hat.mulVec u) ≤ dot u (M_hat.mulVec u) + 2 * (1 / (16 * (D : ℝ))) := by
      have hle := hH_le_M2τ u
      rw [Matrix.add_mulVec, dot_add_right, smul_one_mulVec, dot_smul_right, dot_self,
          hu_ns1, mul_one] at hle
      exact hle
    have hLr_T : L_r.transpose = L_r := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        specMap_isHermitian hH_herm (fun t => Real.sqrt (1 + 3 * clip 0 2 t))
    have hnorm_Lr : normSq (L_r.mulVec u) = 1 + 3 * dot u (H_hat.mulVec u) := by
      rw [← dot_self, dot_mulVec_transpose, hLr_T, Matrix.mulVec_mulVec, hLr_sq, dot_comm,
          Matrix.add_mulVec, dot_add_right, Matrix.one_mulVec, dot_self, hu_ns1,
          smul_mat_mulVec, dot_smul_right]
    rw [hnorm_Lr]
    have h33 : 1 / (8 * (D : ℝ)) + 2 * (1 / (256 * (D : ℝ))) + 2 * (1 / (16 * (D : ℝ))) =
        33 / (128 * (D : ℝ)) := by field_simp [hD_pos.ne']; ring
    have h99 : 3 * (33 / (128 * (D : ℝ))) = 99 / (128 * (D : ℝ)) := by ring
    have huMu_lt : dot u (M_hat.mulVec u) < 1 / (8 * (D : ℝ)) + 2 * (1 / (256 * (D : ℝ))) := by
      rw [hγ_eq] at hp_over_Z
      linarith [huMu.1, huMu.2]
    linarith
  -- Step 3: Three-stage Haar Lebesgue cone volume transport!
  let K_mid1 : Set (Fin D → ℝ) := { u | (B_r * L_inv).mulVec u ∈ feasibleCone S }
  let K_mid2 : Set (Fin D → ℝ) := { u | (B_r * L_hat_inv).mulVec u ∈ feasibleCone S }
  have hcone_scale : ∀ (A : Matrix (Fin D) (Fin D) ℝ) (t : ℝ), 0 < t →
      ∀ v, A.mulVec v ∈ feasibleCone S → A.mulVec (t • v) ∈ feasibleCone S := fun A t ht v hv i => by
    rw [Matrix.mulVec_smul, dot_smul_left]
    exact mul_pos ht (hv i)
  -- Stage 3a: Exact L_r : K_r → K_mid1
  set cD : ℝ := Real.sqrt (1 + 99 / (128 * (D : ℝ)))
  have hcD_pos : 0 < cD := Real.sqrt_pos.mpr (by positivity)
  have hLinv_Lr : L_inv * L_r = 1 := (unconditional_rescaling_conditioning hH_herm).2.1
  have hvol_1 : ENNReal.ofReal 1.3565 * volume (toEuclid '' (K_r ∩ unitBall D)) ≤
      volume (toEuclid '' (K_mid1 ∩ unitBall D)) := by
    have htr := cone_volume_transport_linear L_r hcD_pos K_r K_mid1
      (fun u hu i => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hLinv_Lr, Matrix.mul_one]
        exact hu i)
      (fun t ht u hu => hcone_scale B_r t ht u hu)
      (fun t ht v hv => hcone_scale (B_r * L_inv) t ht v hv)
      (fun u hu => by unfold l2Norm; exact Real.sqrt_le_sqrt (hdistort u hu).le)
    refine le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le) htr
    have hcD_pow_le : cD ^ D ≤ 1.47216 := by
      have heq : cD ^ D = (1 + 99 / (128 * (D : ℝ))) ^ ((D : ℝ) / 2) := by
        dsimp [cD]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [heq]; exact hfp2.trans hfp3.le
    calc (1.3565 : ℝ) ≤ 1.9970 / 1.47216 := hfp4.le
      _ ≤ |L_r.det| / cD ^ D := by
          rw [abs_of_pos (by linarith)]
          exact div_le_div₀ (by linarith) hdet_gt.le (pow_pos hcD_pos D) hcD_pow_le
  -- Stage 3b: Eigensolver perturbation T_eig = (1 + Δ_eig)⁻¹ : K_mid1 → K_mid2
  have hδ_eig_lt1 : δ_eig < 1 := by
    have : 1 / (1000 * (D : ℝ)) ≤ 1 / 2000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hEig := perturbation_id_singVal_and_det hδ_eig0 hδ_eig_lt1 hΔ_eig
  have hvol_2 : ENNReal.ofReal 0.9970 * volume (toEuclid '' (K_mid1 ∩ unitBall D)) ≤
      volume (toEuclid '' (K_mid2 ∩ unitBall D)) := by
    set T_eig := (1 + Δ_eig)⁻¹
    have hc_pos : 0 < 1 / (1 - δ_eig) := one_div_pos.mpr (by linarith)
    have htr := cone_volume_transport_linear T_eig hc_pos K_mid1 K_mid2
      (fun u hu i => by
        dsimp [K_mid2, L_hat_inv, T_eig]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv (1 + Δ_eig) hEig.2.1, Matrix.mul_one]
        exact hu i)
      (fun t ht u hu => hcone_scale (B_r * L_inv) t ht u hu)
      (fun t ht v hv => hcone_scale (B_r * L_hat_inv) t ht v hv)
      (fun u hu => by
        have hu1 : l2Norm u = 1 := hu.2
        simpa [hu1] using hEig.2.2.1 u)
    refine le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le) htr
    have hdiv_eq : ((1 + δ_eig)⁻¹) ^ D / (1 / (1 - δ_eig)) ^ D =
        ((1 - δ_eig) / (1 + δ_eig)) ^ D := by
      rw [← div_pow]; congr 1; field_simp [(by linarith : 1 - δ_eig ≠ 0), (by linarith : 1 + δ_eig ≠ 0)]
    calc (0.9970 : ℝ) ≤ ((1 - δ_eig) / (1 + δ_eig)) ^ D := (hfp5a.trans_le hfp5b).le
      _ = ((1 + δ_eig)⁻¹) ^ D / (1 / (1 - δ_eig)) ^ D := hdiv_eq.symm
      _ ≤ |T_eig.det| / (1 / (1 - δ_eig)) ^ D :=
          div_le_div_of_nonneg_right hEig.2.2.2 (pow_nonneg hc_pos.le D)
  -- Stage 3c: P-bit basis rounding T_rnd = (1 + Δ_r)⁻¹ : K_mid2 → K_next
  have h2m42_small : (2 : ℝ) ^ (-42 : ℤ) ≤ 1 / 100000 := by
    have h1 : (2 : ℝ) ^ (-42 : ℤ) ≤ (2 : ℝ) ^ (-17 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    have h2 : (2 : ℝ) ^ (-17 : ℤ) < 1 / 100000 := by norm_num
    linarith
  have hδ_rnd_small : δ_rnd ≤ 1 / 2000 := by
    have : (2 : ℝ) ^ (-42 : ℤ) / (D : ℝ) ≤ (2 : ℝ) ^ (-42 : ℤ) :=
      div_le_self (by positivity) (by linarith)
    linarith
  have hRnd := perturbation_id_singVal_and_det hδ_rnd0 (by linarith) hΔ_r
  have hvol_3 : ENNReal.ofReal (1 - 3 * (2 : ℝ) ^ (-42 : ℤ)) *
      volume (toEuclid '' (K_mid2 ∩ unitBall D)) ≤
      volume (toEuclid '' (K_next ∩ unitBall D)) := by
    set T_rnd := (1 + Δ_r)⁻¹
    have hc_pos : 0 < 1 / (1 - δ_rnd) := one_div_pos.mpr (by linarith)
    have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s_r := zpow_pos (by norm_num) s_r
    have htr := cone_volume_transport_linear T_rnd hc_pos K_mid2 K_next
      (fun u hu i => by
        dsimp [K_next, B_next, T_rnd]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv (1 + Δ_r) hRnd.2.1, Matrix.mul_one,
            smul_mat_mulVec, dot_smul_left]
        exact mul_pos h2s_pos (hu i))
      (fun t ht u hu => hcone_scale (B_r * L_hat_inv) t ht u hu)
      (fun t ht v hv => hcone_scale B_next t ht v hv)
      (fun u hu => by
        have hu1 : l2Norm u = 1 := hu.2
        simpa [hu1] using hRnd.2.2.1 u)
    refine le_trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le) htr
    have hsingle : Real.exp (-3 * δ_rnd) ≤ (1 - δ_rnd) / (1 + δ_rnd) := by
      rw [show (-3 : ℝ) * δ_rnd = -(3 * δ_rnd) by ring, Real.exp_neg,
          le_div_iff₀ (by linarith), inv_mul_le_iff₀ (Real.exp_pos _)]
      have hexp := Real.add_one_le_exp (3 * δ_rnd)
      have hprod : 1 + δ_rnd ≤ (1 - δ_rnd) * (1 + 3 * δ_rnd) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hexp (by linarith : (0 : ℝ) ≤ 1 - δ_rnd)
      linarith
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hsingle D
    rw [← Real.exp_natCast_mul] at hpow
    have hDδ : (D : ℝ) * δ_rnd ≤ (2 : ℝ) ^ (-42 : ℤ) := by
      have := mul_le_mul_of_nonneg_left hδ_rnd_le hD_pos.le
      rwa [mul_div_cancel₀ _ hD_pos.ne'] at this
    have h1m : 1 - 3 * (2 : ℝ) ^ (-42 : ℤ) ≤ Real.exp (-3 * (2 : ℝ) ^ (-42 : ℤ)) := by
      linarith [Real.add_one_le_exp (-3 * (2 : ℝ) ^ (-42 : ℤ))]
    have hexp_mono : Real.exp (-3 * (2 : ℝ) ^ (-42 : ℤ)) ≤ Real.exp ((D : ℝ) * (-3 * δ_rnd)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hdiv_eq : ((1 + δ_rnd)⁻¹) ^ D / (1 / (1 - δ_rnd)) ^ D =
        ((1 - δ_rnd) / (1 + δ_rnd)) ^ D := by
      rw [← div_pow]; congr 1; field_simp [(by linarith : 1 - δ_rnd ≠ 0), (by linarith : 1 + δ_rnd ≠ 0)]
    calc 1 - 3 * (2 : ℝ) ^ (-42 : ℤ)
        ≤ ((1 - δ_rnd) / (1 + δ_rnd)) ^ D := (h1m.trans hexp_mono).trans hpow
      _ = ((1 + δ_rnd)⁻¹) ^ D / (1 / (1 - δ_rnd)) ^ D := hdiv_eq.symm
      _ ≤ |T_rnd.det| / (1 / (1 - δ_rnd)) ^ D :=
          div_le_div_of_nonneg_right hRnd.2.2.2 (pow_nonneg hc_pos.le D)
  -- Combine all three volume-transport stages!
  have hvol_1352 : ENNReal.ofReal 1.352 * volume (toEuclid '' (K_r ∩ unitBall D)) ≤
      volume (toEuclid '' (K_next ∩ unitBall D)) := by
    have hcomb : ENNReal.ofReal (1.3565 * 0.9970 * (1 - 3 * (2 : ℝ) ^ (-42 : ℤ))) *
        volume (toEuclid '' (K_r ∩ unitBall D)) ≤
        volume (toEuclid '' (K_next ∩ unitBall D)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      calc (ENNReal.ofReal 1.3565 * ENNReal.ofReal 0.9970) *
              ENNReal.ofReal (1 - 3 * (2 : ℝ) ^ (-42 : ℤ)) *
              volume (toEuclid '' (K_r ∩ unitBall D))
          = ENNReal.ofReal (1 - 3 * (2 : ℝ) ^ (-42 : ℤ)) *
              (ENNReal.ofReal 0.9970 * (ENNReal.ofReal 1.3565 *
                volume (toEuclid '' (K_r ∩ unitBall D)))) := by ring
        _ ≤ ENNReal.ofReal (1 - 3 * (2 : ℝ) ^ (-42 : ℤ)) *
              (ENNReal.ofReal 0.9970 * volume (toEuclid '' (K_mid1 ∩ unitBall D))) := by
            gcongr
        _ ≤ ENNReal.ofReal (1 - 3 * (2 : ℝ) ^ (-42 : ℤ)) *
              volume (toEuclid '' (K_mid2 ∩ unitBall D)) := by
            gcongr
        _ ≤ volume (toEuclid '' (K_next ∩ unitBall D)) := hvol_3
    exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfp6b.le) bot_le).trans hcomb
  have hvol_135 : ENNReal.ofReal 1.35 * volume (toEuclid '' (K_r ∩ unitBall D)) ≤
      volume (toEuclid '' (K_next ∩ unitBall D)) :=
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfp6a.le) bot_le).trans hvol_1352
  exact ⟨hdet_gt, hdistort, hvol_1352, hvol_135⟩

/-! ### 4.5 Appendix B — Sharp `1/4`-Net Eigen-Quadratic Lower Bound (Remark 2, `rem:bit-privacy`) -/

/-- **Remark 2, Item 4 (Sharp `1/4`-Net Symmetric Operator-Norm Lower Bound, `rem:bit-privacy`)**:
for ANY real symmetric matrix `E`, unit eigenvector `u ∈ 𝕊^{D-1}` (`E u = λ u`, `‖E‖_op ≤ |λ|`),
and ANY `v ∈ 𝕊^{D-1}` with `‖v - u‖₂ ≤ 1 / 4`, decomposing `v = c u + w` (`c = ⟨v, u⟩`, `w ⊥ u`):
1. `‖w‖₂² ≤ 1 / 16` and `15 / 16 ≤ c²`;
2. The cross term `uᵀ E w` vanishes identically;
3. `|vᵀ E v| ≥ (7 / 8) |λ|`! -/
theorem remark2_quarter_net_eigen_bound {D : ℕ} {E : Matrix (Fin D) (Fin D) ℝ}
    (hE : E.IsHermitian) {u v : Fin D → ℝ} (hu : u ∈ unitSphere D) (hv : v ∈ unitSphere D)
    {lam : ℝ} (heig : E.mulVec u = lam • u) (hop : OpNormLe E |lam|)
    (hnet : l2Norm (v - u) ≤ 1 / 4) :
    let c : ℝ := dot v u
    let w : Fin D → ℝ := v - c • u
    dot w u = 0 ∧
    normSq w ≤ 1 / 16 ∧
    15 / 16 ≤ c ^ 2 ∧
    dot u (E.mulVec w) = 0 ∧
    (7 / 8 : ℝ) * |lam| ≤ |dot v (E.mulVec v)| := by
  intro c w
  have hu1 : normSq u = 1 := by rw [← l2Norm_sq, hu]; ring
  have hv1 : normSq v = 1 := by rw [← l2Norm_sq, hv]; ring
  have hwu : dot w u = 0 := by
    dsimp [w, c]
    rw [dot_sub_left, dot_smul_left, dot_self, hu1, mul_one, sub_self]
  have hv_decomp : v = c • u + w := by
    dsimp [w]; ext j; simp
  have hpyth : c ^ 2 + normSq w = 1 := by
    have h1 : normSq v = normSq (c • u + w) := by rw [← hv_decomp]
    rw [hv1, normSq_add, normSq_smul, hu1, mul_one, dot_smul_left, dot_comm u w, hwu] at h1
    linarith
  have hdiff_pyth : (1 - c) ^ 2 + normSq w = normSq (v - u) := by
    have hvu : v - u = (c - 1) • u + w := by
      dsimp [w]; ext j; simp; ring
    rw [hvu, normSq_add, normSq_smul, hu1, mul_one, dot_smul_left, dot_comm u w, hwu]
    ring
  have hdist_sq : normSq (v - u) ≤ 1 / 16 := by
    have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) hnet 2
    rw [l2Norm_sq] at hsq
    linarith
  have hw_le : normSq w ≤ 1 / 16 := by nlinarith [sq_nonneg (1 - c)]
  have hc_ge : 15 / 16 ≤ c ^ 2 := by linarith
  have hE_T : E.transpose = E := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hE
  have hcross : dot u (E.mulVec w) = 0 := by
    rw [dot_mulVec_transpose, hE_T, heig, dot_smul_left, dot_comm u w, hwu, mul_zero]
  have hquad : dot v (E.mulVec v) = c ^ 2 * lam + dot w (E.mulVec w) := by
    conv_lhs => rw [hv_decomp]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, heig, dot_add_left, dot_add_right, dot_add_right,
        dot_smul_left, dot_smul_right, dot_smul_right, dot_smul_left, dot_self, hu1,
        dot_smul_right, dot_smul_right, hwu, hcross]
    ring
  have hwEw : |dot w (E.mulVec w)| ≤ |lam| * normSq w := opNormLe_abs_quad hop w
  have hfinal : (7 / 8 : ℝ) * |lam| ≤ |dot v (E.mulVec v)| := by
    rw [hquad]
    have hrev : |c ^ 2 * lam| - |dot w (E.mulVec w)| ≤ |c ^ 2 * lam + dot w (E.mulVec w)| := by
      have h := abs_add_le (c ^ 2 * lam + dot w (E.mulVec w)) (-dot w (E.mulVec w))
      rw [add_neg_cancel_right, abs_neg] at h
      linarith
    have hc2_abs : |c ^ 2 * lam| = c ^ 2 * |lam| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
    rw [hc2_abs] at hrev
    have hcoeff : (7 / 8 : ℝ) ≤ c ^ 2 - normSq w := by linarith
    have hmul : (7 / 8 : ℝ) * |lam| ≤ (c ^ 2 - normSq w) * |lam| :=
      mul_le_mul_of_nonneg_right hcoeff (abs_nonneg lam)
    linarith
  exact ⟨hwu, hw_le, hc_ge, hcross, hfinal⟩

/-- **Remark 2 Sharp One-Net Numerical Constant**:
`(8 / 7) √(2 ln 9 + ln 2) < 2.58` (used in `E₅` of Table 2 for Discrete Gaussians). -/
theorem remark2_quarter_net_constant :
    (8 / 7 : ℝ) * Real.sqrt (2 * Real.log 9 + Real.log 2) < 2.58 := by
  have hlog_eq : 2 * Real.log 9 + Real.log 2 = Real.log 162 := by
    have h1 : (2 : ℝ) * Real.log 9 = Real.log (9 ^ 2) := by rw [Real.log_pow]; norm_num
    rw [h1, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog_lt : Real.log 162 < 5.096 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hstep : (1.8906 : ℝ) ≤ Real.exp (0.637 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (x := (0.637 : ℝ)) (by norm_num) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      linarith
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.8906) hstep 8
    rw [← Real.exp_natCast_mul] at hpow
    have hmul : (8 : ℕ) * (0.637 : ℝ) = 5.096 := by norm_num
    rw [hmul] at hpow
    have hsq1 : (3.574 : ℝ) ≤ (1.8906 : ℝ) ^ 2 := by norm_num
    have hsq2 : (12.77 : ℝ) ≤ (3.574 : ℝ) ^ 2 := by norm_num
    have hsq3 : (163 : ℝ) ≤ (12.77 : ℝ) ^ 2 := by norm_num
    have hnum : (162 : ℝ) < (1.8906 : ℝ) ^ 8 := by
      have h4 : (12.77 : ℝ) ≤ ((1.8906 : ℝ) ^ 2) ^ 2 :=
        hsq2.trans (pow_le_pow_left₀ (by norm_num) hsq1 2)
      have h8 : (163 : ℝ) ≤ (((1.8906 : ℝ) ^ 2) ^ 2) ^ 2 :=
        hsq3.trans (pow_le_pow_left₀ (by norm_num) h4 2)
      have heq8 : (((1.8906 : ℝ) ^ 2) ^ 2) ^ 2 = (1.8906 : ℝ) ^ 8 := by ring
      linarith
    linarith
  rw [hlog_eq]
  have hsq : Real.sqrt (Real.log 162) < 2.2575 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith

end MainTheoremAndFinitePrecision

/-! ## Section 5: Non-Vacuity Witnesses and Negative Controls -/

section NonVacuityAndAudit

open MeasureTheory

/-- **Negative Control 1a**: the zero measure fails `ProbZCDP` for EVERY `ρ : ℝ`, proving that
probability-guarded `ProbZCDP` cannot be satisfied vacuously by zero-measure outputs. -/
theorem zero_measure_not_probZCDP (ρ : ℝ) :
    ¬ ProbZCDP (fun (_ : Bool) => (0 : Measure Bool)) (fun x y => x ≠ y) ρ := by
  intro h
  have hprob : IsProbabilityMeasure (0 : Measure Bool) := h.1 true
  have huniv : (0 : Measure Bool) Set.univ = 1 := hprob.measure_univ
  simp at huniv

/-- **Negative Control 1b**: the zero measure fails `ProbApproxDP` for EVERY `ε, δ : ℝ`. -/
theorem zero_measure_not_probApproxDP (ε δ : ℝ) :
    ¬ ProbApproxDP (fun (_ : Bool) => (0 : Measure Bool)) (fun x y => x ≠ y) ε δ := by
  intro h
  have hprob : IsProbabilityMeasure (0 : Measure Bool) := h.1 true
  have huniv : (0 : Measure Bool) Set.univ = 1 := hprob.measure_univ
  simp at huniv

/-- **Negative Control 2**: a deterministic non-constant mechanism (`Measure.dirac`) fails
`ProbZCDP` for EVERY `ρ : ℝ` (confirming `ProbZCDP` genuinely rules out deterministic learners
such as noiseless ERM). -/
theorem deterministic_nonconstant_not_probZCDP (ρ : ℝ) :
    ¬ ProbZCDP (fun (x : Bool) => Measure.dirac x) (fun x y => x ≠ y) ρ := by
  intro h
  have hdiv : renyiDiv 2 (Measure.dirac true) (Measure.dirac false) ≤ ENNReal.ofReal (2 * ρ) :=
    h.2.2 true false (by decide) 2 (by norm_num)
  have ⟨hac, _⟩ := renyiDiv_extract_moment (by norm_num : (1 : ℝ) < 2)
    (Measure.dirac true) (Measure.dirac false) (mul_nonneg (by norm_num) h.2.1) hdiv
  have hzero : Measure.dirac (false : Bool) ({true} : Set Bool) = 0 := by simp
  have hone : Measure.dirac (true : Bool) ({true} : Set Bool) = 0 := hac hzero
  simp at hone

/-- **Negative Control 3a**: the zero measure fails `IsProbabilityMeasure`, blocking zero-measure
vacuity in all probability-guarded utility theorems. -/
theorem zero_measure_not_probMeasure : ¬ IsProbabilityMeasure (0 : Measure Unit) := by
  intro h
  have huniv : (0 : Measure Unit) Set.univ = 1 := h.measure_univ
  simp at huniv

/-- **Negative Control 3b**: under ANY probability measure (`[IsProbabilityMeasure μ]`) and paper
parameter ranges `α, β ∈ (0, 1 / 2)`, a never-halting learner (`Sum.inl ()`) or constant-zero
output (`Sum.inr 0`) ALWAYS fails with probability `1 > ENNReal.ofReal (β / 2)` (and `outputPopErr`
fails with probability `1 > ENNReal.ofReal β`), strictly rejecting the vacuous failure modes. -/
theorem never_halting_fails_prob_utility {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d D n : ℕ} {α β : ℝ} (_hα0 : 0 < α) (hα1 : α < 1 / 2)
    (_hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (S : Fin n → Fin D → ℝ) (𝒟 : Measure (LabeledEx d)) [IsProbabilityMeasure 𝒟] :
    (¬ μ ((fun _ : Ω => (Sum.inl () : Alg1Output D)) ⁻¹' alg1FailureSet S α) ≤
      ENNReal.ofReal (β / 2)) ∧
    (¬ μ ((fun _ : Ω => (Sum.inr (0 : Fin D → ℝ) : Alg1Output D)) ⁻¹' alg1FailureSet S α) ≤
      ENNReal.ofReal (β / 2)) ∧
    (¬ μ { _ω : Ω | outputPopErr 𝒟 (Sum.inl () : Alg1Output (d + 1)) > α } ≤
      ENNReal.ofReal β) := by
  have hβ2_lt1 : ENNReal.ofReal (β / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)
  have hβ_lt1 : ENNReal.ofReal β < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hpre : (fun _ : Ω => (Sum.inl () : Alg1Output D)) ⁻¹' alg1FailureSet S α = Set.univ := by
      ext ω; simp [alg1FailureSet]
    rw [hpre, measure_univ]
    exact not_le.mpr hβ2_lt1
  · have hpre : (fun _ : Ω => (Sum.inr (0 : Fin D → ℝ) : Alg1Output D)) ⁻¹' alg1FailureSet S α =
        Set.univ := by
      ext ω; simp [alg1FailureSet]
    rw [hpre, measure_univ]
    exact not_le.mpr hβ2_lt1
  · have hset : { _ω : Ω | outputPopErr 𝒟 (Sum.inl () : Alg1Output (d + 1)) > α } = Set.univ := by
      ext ω; simp [outputPopErr]; linarith
    rw [hset, measure_univ]
    exact not_le.mpr hβ_lt1

/-- **Negative Control 4**: the uniform external VC property `HalfspaceRelativeVCBound C_VC`
cannot be satisfied by `C_VC = 0` or by an arbitrarily small constant tailored to `n`: evaluating
it on the `1`-sample fair-coin distribution on `((0, true), (0, false))` at `d = 1, α = β = 1/4`
forces the explicit universal lower bound `1 / (12 * Real.log 4) < C_VC` (hence `0 < C_VC`). -/
theorem halfspaceRelativeVCBound_const_gt {C_VC : ℝ} (hVC : HalfspaceRelativeVCBound C_VC) :
    1 / (12 * Real.log 4) < C_VC := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  by_contra hlt
  have hle : C_VC ≤ 1 / (12 * Real.log 4) := le_of_not_gt hlt
  have hthresh : vcSampleThreshold C_VC 1 (1 / 4) (1 / 4) ≤ ((1 : ℕ) : ℝ) := by
    unfold vcSampleThreshold
    have hcalc : C_VC * (((1 + 1 : ℕ) : ℝ) * Real.log (1 / (1 / 4 : ℝ)) +
        Real.log (1 / (1 / 4 : ℝ))) / (1 / 4 : ℝ) = C_VC * (12 * Real.log 4) := by
      norm_num; ring
    rw [hcalc]
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 12 * Real.log 4)
    have hcancel : 1 / (12 * Real.log 4) * (12 * Real.log 4) = 1 := by
      field_simp [hlog4_pos.ne']
    rw [hcancel] at hmul
    simpa using hmul
  let p₁ : LabeledEx 1 := (0, true)
  let p₂ : LabeledEx 1 := (0, false)
  let 𝒟 : Measure (LabeledEx 1) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac p₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₂
  have h𝒟_prob : IsProbabilityMeasure 𝒟 := ⟨by
    simp only [𝒟, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.add_halves 1⟩
  have hbound := hVC.2 1 1 le_rfl Nat.one_pos (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) 𝒟 hthresh
  let S2 : Set (LabeledEx 1) := {p₁, p₂}
  have hS2_m : MeasurableSet S2 :=
    (measurableSet_singleton p₁).union (measurableSet_singleton p₂)
  have hS2_compl : 𝒟 S2ᶜ = 0 := by
    simp [𝒟, S2, Measure.dirac_apply', Set.indicator]
  let A : Set (Fin 1 → LabeledEx 1) := { Z | Z 0 ∈ S2 }
  have hA_compl : (iidSampleLaw 𝒟 1) Aᶜ = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin 1 => 𝒟) (0 : Fin 1)
    have hpre : Aᶜ = (Function.eval (0 : Fin 1)) ⁻¹' S2ᶜ := by ext Z; rfl
    rw [hpre]
    unfold iidSampleLaw
    rw [← Measure.map_apply (measurable_pi_apply (0 : Fin 1)) hS2_m.compl]
    change (Measure.map (Function.eval (0 : Fin 1)) (Measure.pi fun _ : Fin 1 => 𝒟)) S2ᶜ = 0
    rw [hmp.map_eq, hS2_compl]
  have hA_one : (iidSampleLaw 𝒟 1) A = 1 := by
    have hA_m : MeasurableSet A := hS2_m.preimage (measurable_pi_apply (0 : Fin 1))
    have h1 := measure_compl hA_m (measure_ne_top (iidSampleLaw 𝒟 1) A)
    rw [measure_univ, hA_compl] at h1
    have hle1 : (iidSampleLaw 𝒟 1) A ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    exact le_antisymm hle1 (tsub_eq_zero_iff_le.mp h1.symm)
  have hsnoc1 : (Fin.snoc (α := fun _ => ℝ) (0 : Fin 1 → ℝ) (1 : ℝ)) (1 : Fin 2) = 1 := by
    exact Fin.snoc_last (α := fun _ => ℝ) (1 : ℝ) (0 : Fin 1 → ℝ)
  have hsnocm1 : (Fin.snoc (α := fun _ => ℝ) (0 : Fin 1 → ℝ) (-1 : ℝ)) (1 : Fin 2) = -1 := by
    exact Fin.snoc_last (α := fun _ => ℝ) (-1 : ℝ) (0 : Fin 1 → ℝ)
  have hsub : A ⊆ { Z : Fin 1 → LabeledEx 1 | ∃ w : Fin (1 + 1) → ℝ,
      empErr (liftSample Z) w ≤ (1 / 4 : ℝ) / 4 ∧ popErr 𝒟 w > 1 / 4 } := by
    intro Z hZ
    rcases hZ with hZ1 | hZ2
    · refine ⟨![0, 1], ?_, ?_⟩
      · have hd1 : dot (![0, 1] : Fin 2 → ℝ) (liftLabeled p₁) = 1 := by
          simp only [dot, Fin.sum_univ_two, liftLabeled, p₁, signBool, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero, zero_mul,
            one_mul, zero_add, hsnoc1]
        have herr0 : empErr (liftSample Z) (![0, 1] : Fin 2 → ℝ) = 0 := by
          simp [empErr, liftSample, hZ1, hd1]
        linarith
      · have hd2 : dot (![0, 1] : Fin 2 → ℝ) (liftLabeled p₂) = -1 := by
          simp only [dot, Fin.sum_univ_two, liftLabeled, p₂, signBool, Bool.false_eq_true,
            ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero,
            zero_mul, one_mul, zero_add, hsnocm1]
        have hmem : p₂ ∈ misclassSet (![0, 1] : Fin 2 → ℝ) := by
          change dot (![0, 1] : Fin 2 → ℝ) (liftLabeled p₂) ≤ 0; linarith
        have hge : (1 / 2 : ℝ≥0∞) ≤ 𝒟 (misclassSet (![0, 1] : Fin 2 → ℝ)) := by
          calc (1 / 2 : ℝ≥0∞)
              = (1 / 2 : ℝ≥0∞) * Measure.dirac p₂ (misclassSet (![0, 1] : Fin 2 → ℝ)) := by
                rw [Measure.dirac_apply_of_mem hmem, mul_one]
            _ ≤ 𝒟 (misclassSet (![0, 1] : Fin 2 → ℝ)) := by
                simp only [𝒟, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
                  smul_eq_mul]
                exact le_add_self
        have hto : (1 / 2 : ℝ) ≤ popErr 𝒟 (![0, 1] : Fin 2 → ℝ) := by
          unfold popErr
          have h1 := (ENNReal.toReal_le_toReal (by simp) (measure_ne_top 𝒟 _)).mpr hge
          simpa using h1
        linarith
    · rw [Set.mem_singleton_iff] at hZ2
      refine ⟨![0, -1], ?_, ?_⟩
      · have hd2 : dot (![0, -1] : Fin 2 → ℝ) (liftLabeled p₂) = 1 := by
          simp only [dot, Fin.sum_univ_two, liftLabeled, p₂, signBool, Bool.false_eq_true,
            ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero,
            zero_mul, zero_add, hsnocm1]
          norm_num
        have herr0 : empErr (liftSample Z) (![0, -1] : Fin 2 → ℝ) = 0 := by
          simp [empErr, liftSample, hZ2, hd2]
        linarith
      · have hd1 : dot (![0, -1] : Fin 2 → ℝ) (liftLabeled p₁) = -1 := by
          simp only [dot, Fin.sum_univ_two, liftLabeled, p₁, signBool, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero, zero_mul,
            zero_add, hsnoc1]
          norm_num
        have hmem : p₁ ∈ misclassSet (![0, -1] : Fin 2 → ℝ) := by
          change dot (![0, -1] : Fin 2 → ℝ) (liftLabeled p₁) ≤ 0; linarith
        have hge : (1 / 2 : ℝ≥0∞) ≤ 𝒟 (misclassSet (![0, -1] : Fin 2 → ℝ)) := by
          calc (1 / 2 : ℝ≥0∞)
              = (1 / 2 : ℝ≥0∞) * Measure.dirac p₁ (misclassSet (![0, -1] : Fin 2 → ℝ)) := by
                rw [Measure.dirac_apply_of_mem hmem, mul_one]
            _ ≤ 𝒟 (misclassSet (![0, -1] : Fin 2 → ℝ)) := by
                simp only [𝒟, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
                  smul_eq_mul]
                exact le_self_add
        have hto : (1 / 2 : ℝ) ≤ popErr 𝒟 (![0, -1] : Fin 2 → ℝ) := by
          unfold popErr
          have h1 := (ENNReal.toReal_le_toReal (by simp) (measure_ne_top 𝒟 _)).mpr hge
          simpa using h1
        linarith
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 / 4 : ℝ) / 2) := by
    calc (1 : ℝ≥0∞) = (iidSampleLaw 𝒟 1) A := hA_one.symm
      _ ≤ (iidSampleLaw 𝒟 1) { Z : Fin 1 → LabeledEx 1 | ∃ w : Fin (1 + 1) → ℝ,
            empErr (liftSample Z) w ≤ (1 / 4 : ℝ) / 4 ∧ popErr 𝒟 w > 1 / 4 } :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) / 2) := hbound
  have hlt1 : ENNReal.ofReal ((1 / 4 : ℝ) / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact not_lt_of_ge h1le hlt1

/-- Exact evaluation of `symRescalingMat` on any real diagonal matrix:
`symRescalingMat (diagonal d) = diagonal (rescalingFn ∘ d)`. -/
lemma symRescalingMat_diagonal {D : ℕ} (d : Fin D → ℝ) :
    symRescalingMat (Matrix.diagonal d) = Matrix.diagonal (fun i => rescalingFn (d i)) := by
  have hH : (Matrix.diagonal d).IsHermitian := by
    unfold Matrix.IsHermitian
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  rw [symRescalingMat_eq_specMap hH]
  let U : Matrix (Fin D) (Fin D) ℝ := hH.eigenvectorUnitary
  let lam : Fin D → ℝ := hH.eigenvalues
  have hspec : Matrix.diagonal d = U * Matrix.diagonal lam * star U := by
    simpa [specMap, U, lam] using (specMap_id hH).symm
  have hHU : Matrix.diagonal d * U = U * Matrix.diagonal lam := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, Matrix.mul_assoc,
        Unitary.coe_star_mul_self hH.eigenvectorUnitary, Matrix.mul_one]
  have hcomm : Matrix.diagonal (fun i => rescalingFn (d i)) * U =
      U * Matrix.diagonal (fun j => rescalingFn (lam j)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hU0 : U i j = 0
    · simp [hU0]
    · have hij := congrFun (congrFun hHU i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have hdeq : d i = lam j := mul_right_cancel₀ hU0 (by linarith)
      rw [hdeq, mul_comm]
  unfold specMap
  change U * Matrix.diagonal (fun j => rescalingFn (lam j)) * star U = _
  rw [← hcomm, Matrix.mul_assoc]
  have hUU : U * star U = 1 := by simp [U]
  rw [hUU, Matrix.mul_one]

/-- **Non-Vacuity Witness 1 (Concrete 2-Round Adaptive Algorithm 1 Privacy)**:
directly names the concrete adaptive outer-round Algorithm 1 mechanism (`alg1AdaptiveTranscript`
and `alg1AdaptiveOutput`, with NO existential hiding!) at `D = 2`, `n = 10`, `K = 2`, `R = 2`,
`ε = 1`, `δ = 1 / 4`, certifying simultaneously:
1. `ProbZCDP` of the 2-round adaptive transcript at `rhoBudget 1 (1 / 4)`;
2. `ProbZCDP` of the decoded first-halt output at `rhoBudget 1 (1 / 4)`;
3. `ProbApproxDP` of the decoded first-halt output at `(1, 1 / 4)` under `HammingAdj`! -/
theorem witness_theorem1_alg1_concrete :
    let sp : Alg1PrivacySpec 2 10 2 2 :=
      { γ := 1 / 16
        ρ_round := rhoBudget 1 (1 / 4) / 2
        hn := by norm_num
        hK := by norm_num
        hR := by norm_num
        hρ_pos := div_pos (rhoBudget_props (by norm_num) (by norm_num) (by norm_num)).1
          (by norm_num) }
    ProbZCDP (alg1AdaptiveTranscript sp (1 / 16) (1 / 32) 2) HammingAdj (rhoBudget 1 (1 / 4)) ∧
    ProbZCDP (alg1AdaptiveOutput sp (1 / 16) (1 / 32) 2) HammingAdj (rhoBudget 1 (1 / 4)) ∧
    ProbApproxDP (alg1AdaptiveOutput sp (1 / 16) (1 / 32) 2) HammingAdj 1 (1 / 4) := by
  exact theorem1_alg1_adaptive_privacy (D := 2) (n := 10) (K := 2) (R := 2)
    (ε := 1) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (1 / 16) (1 / 16) (1 / 32) (by norm_num) (by norm_num) (by norm_num)

/-- **Non-Vacuity Witness 1b (2-Round Genuine Adaptive Basis Feedback)**:
on `D = 2`, `B₀ = I`, row `S 0 = ![1, 1]`, and two explicit continuing round-0 transcripts
(`t₁` with scalar noisy matrix `0` vs `t₂` with unequal diagonal noisy matrix `diag(1, 0)`):
1. Round-1 bases strictly differ: `alg1Basis ... 1 (fun _ => t₁) ≠ alg1Basis ... 1 (fun _ => t₂)`;
2. Round-1 first-gradient means at `x = 0` strictly differ:
   `gradEmpPsi (1/16) (precondDataset B₁ S) 0 ≠ gradEmpPsi (1/16) (precondDataset B₂ S) 0`!
Directly verifies that the adaptive outer-round mechanism exhibits genuine history-dependent basis
feedback (closing the Finding 1 fixed-schedule counterexample). -/
theorem witness_adaptive_basis_feedback_2round :
    let S : Fin 1 → Fin 2 → ℝ := fun _ => ![(1 : ℝ), 1]
    let t₁ : RoundTranscript 2 1 := (((fun _ => 0, 1), 1), flattenMat (0 : Matrix (Fin 2) (Fin 2) ℝ))
    let t₂ : RoundTranscript 2 1 :=
      (((fun _ => 0, 1), 1), flattenMat (Matrix.diagonal ![(1 : ℝ), 0]))
    let B₁ := alg1Basis (1 / 16) (1 / 16) (1 / 32) 1 (fun _ => t₁)
    let B₂ := alg1Basis (1 / 16) (1 / 16) (1 / 32) 1 (fun _ => t₂)
    B₁ ≠ B₂ ∧
    gradEmpPsi (1 / 16) (precondDataset B₁ S) 0 ≠ gradEmpPsi (1 / 16) (precondDataset B₂ S) 0 := by
  intro S t₁ t₂ B₁ B₂
  have hH_not : ¬ ((1 : ℝ) ≤ (3 / 4 : ℝ) * (1 / 16)) := by norm_num
  have hZ_not : ¬ ((1 : ℝ) ≤ (1 / 8 : ℝ) * (1 / 16)) := by norm_num
  have hsym1 : symmetrizeMat (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 :=
    symmetrizeMat_eq_self_of_isHermitian (by unfold Matrix.IsHermitian; ext a b; simp)
  have hsym2 : symmetrizeMat (Matrix.diagonal ![(1 : ℝ), 0]) = Matrix.diagonal ![(1 : ℝ), 0] := by
    refine symmetrizeMat_eq_self_of_isHermitian ?_
    unfold Matrix.IsHermitian
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hH1_eq : (1 / (1 : ℝ)) • symmetrizeMat (0 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 / 32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![(1 / 32 : ℝ), 1 / 32] := by
    rw [hsym1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hH2_eq : (1 / (1 : ℝ)) • symmetrizeMat (Matrix.diagonal ![(1 : ℝ), 0]) +
      (1 / 32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![(33 / 32 : ℝ), 1 / 32] := by
    rw [hsym2]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hB1_eq : B₁ = Matrix.diagonal ![rescalingFn (1 / 32), rescalingFn (1 / 32)] := by
    dsimp [B₁, alg1Basis, alg1State, alg1StateStep, t₁]
    simp only [hH_not, hZ_not, ↓reduceIte, unflattenMat_flattenMat, Matrix.one_mul]
    rw [hH1_eq, symRescalingMat_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB2_eq : B₂ = Matrix.diagonal ![rescalingFn (33 / 32), rescalingFn (1 / 32)] := by
    dsimp [B₂, alg1Basis, alg1State, alg1StateStep, t₂]
    simp only [hH_not, hZ_not, ↓reduceIte, unflattenMat_flattenMat, Matrix.one_mul]
    rw [hH2_eq, symRescalingMat_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  set c₁ := rescalingFn (33 / 32)
  set c₂ := rescalingFn (1 / 32)
  have hc1_pos : 0 < c₁ := by
    dsimp [c₁, rescalingFn]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by rw [clip_eq_self (by norm_num) (by norm_num)]; norm_num))
  have hc2_pos : 0 < c₂ := by
    dsimp [c₂, rescalingFn]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by rw [clip_eq_self (by norm_num) (by norm_num)]; norm_num))
  have hc_lt : c₁ < c₂ := by
    dsimp [c₁, c₂, rescalingFn]
    rw [clip_eq_self (by norm_num) (by norm_num), clip_eq_self (by norm_num) (by norm_num)]
    apply inv_strictAnti₀ (Real.sqrt_pos.mpr (by norm_num))
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    rw [hB1_eq, hB2_eq] at h00
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
    exact hc_lt.ne h00.symm
  · intro hGradEq
    -- At x = 0, gradEmpPsi γ A 0 = -(A 0) for any 1-row dataset A
    have hgrad_at0 : ∀ (A : Fin 1 → Fin 2 → ℝ), gradEmpPsi (1 / 16) A 0 = -(A 0) := fun A => by
      ext j
      unfold gradEmpPsi qGamma clip
      simp [dot]
    rw [hgrad_at0, hgrad_at0] at hGradEq
    have hAeq : precondDataset B₁ S 0 = precondDataset B₂ S 0 := neg_injective hGradEq
    -- Compute B₁ᵀ (1,1) = (c₂, c₂) and B₂ᵀ (1,1) = (c₁, c₂)
    have hmul1 : B₁.transpose.mulVec (S 0) = ![c₂, c₂] := by
      rw [hB1_eq, Matrix.diagonal_transpose]
      ext j; fin_cases j <;> simp [S, Matrix.mulVec_diagonal, c₂]
    have hmul2 : B₂.transpose.mulVec (S 0) = ![c₁, c₂] := by
      rw [hB2_eq, Matrix.diagonal_transpose]
      ext j; fin_cases j <;> simp [S, Matrix.mulVec_diagonal, c₁, c₂]
    have hn1_pos : 0 < l2Norm (![c₂, c₂] : Fin 2 → ℝ) := by
      unfold l2Norm normSq; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Real.sqrt_pos.mpr (by positivity)
    have hn2_pos : 0 < l2Norm (![c₁, c₂] : Fin 2 → ℝ) := by
      unfold l2Norm normSq; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Real.sqrt_pos.mpr (by positivity)
    have hpre1 : precondDataset B₁ S 0 = (l2Norm (![c₂, c₂] : Fin 2 → ℝ))⁻¹ • ![c₂, c₂] := by
      dsimp [precondDataset, normalizeVec]
      rw [hmul1, ite_eq_right_iff.mpr (fun h => absurd h hn1_pos.ne')]
    have hpre2 : precondDataset B₂ S 0 = (l2Norm (![c₁, c₂] : Fin 2 → ℝ))⁻¹ • ![c₁, c₂] := by
      dsimp [precondDataset, normalizeVec]
      rw [hmul2, ite_eq_right_iff.mpr (fun h => absurd h hn2_pos.ne')]
    rw [hpre1, hpre2] at hAeq
    -- Preconditioned row 1 has equal coordinates; row 2 has coord 0 < coord 1!
    have h0 := congrFun hAeq 0
    have h1 := congrFun hAeq 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hcoord_eq : (l2Norm (![c₁, c₂] : Fin 2 → ℝ))⁻¹ * c₁ =
        (l2Norm (![c₁, c₂] : Fin 2 → ℝ))⁻¹ * c₂ := by linarith
    have hc_eq : c₁ = c₂ := mul_left_cancel₀ (inv_pos.mpr hn2_pos).ne' hcoord_eq
    exact hc_lt.ne hc_eq

/-- **Non-Vacuity Witness 2 (Adversarial / Non-Realizable Spectral Conditioning)**:
even on an adversarial `2 × 2` symmetric matrix `H = diag(-100, 1000)` with a negative eigenvalue
and a huge eigenvalue (impossible on clean realizable data), eigenvalue-clipped rescaling
`unconditional_rescaling_conditioning` STILL guarantees invertibility, `det(L) ≥ 1`, and
`(1/7) ‖v‖² ≤ ‖L⁻¹ v‖² ≤ ‖v‖²` for every `v ∈ ℝ²`! -/
theorem witness_unconditional_rescaling_adversarial :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-100 : ℝ), 1000]
    ∃ hH : H.IsHermitian,
      let L := specMap hH (fun t => Real.sqrt (1 + 3 * clip 0 2 t))
      let Linv := specMap hH (fun t => (Real.sqrt (1 + 3 * clip 0 2 t))⁻¹)
      L * Linv = 1 ∧ Linv * L = 1 ∧ 1 ≤ L.det ∧
        ∀ v : Fin 2 → ℝ, (1 / 7 : ℝ) * normSq v ≤ normSq (Linv.mulVec v) ∧
          normSq (Linv.mulVec v) ≤ normSq v := by
  intro H
  have hH : H.IsHermitian := by
    unfold Matrix.IsHermitian
    ext a b
    dsimp [H]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  exact ⟨hH, unconditional_rescaling_conditioning hH⟩

/-- **Non-Vacuity Witness 3 (Lemma 1 Roundness on `{0,1}`-scaled `D = 2` Instance)**:
concrete instantiation of `lemma1_roundness_ball_inscribed` for `D = 2, n = 1, S 0 = ![1, 1],
w* = ![1, 1]`. -/
theorem witness_lemma1_bool_d2 :
    let S : Fin 1 → Fin 2 → ℝ := fun _ => ![(1 : ℝ), 1]
    let wstar : Fin 2 → ℝ := ![(1 : ℝ), 1]
    let ρ₀ := 1 / (2 * (1 : ℝ) * Real.sqrt 2 * l2Norm wstar)
    let what := ((1 - ρ₀) / l2Norm wstar) • wstar
    0 < ρ₀ ∧ ρ₀ < 1 / 2 ∧
      ∀ w : Fin 2 → ℝ, l2Norm (w - what) ≤ ρ₀ → w ∈ feasibleCone S ∧ l2Norm w ≤ 1 := by
  intro S wstar
  have hnorm_w : l2Norm wstar = Real.sqrt 2 := by
    unfold l2Norm normSq
    simp [wstar, Fin.sum_univ_two]
    norm_num
  have hw_ge : 1 ≤ l2Norm wstar := by
    rw [hnorm_w]; exact Real.one_le_sqrt.mpr (by norm_num)
  have ha_norm : ∀ i : Fin 1, l2Norm (S i) ≤ (1 : ℝ) * Real.sqrt 2 := fun i => by
    rw [one_mul]; exact le_of_eq hnorm_w
  have hw_feas : ∀ i : Fin 1, 1 ≤ dot wstar (S i) := fun i => by
    unfold dot; simp [wstar, S, Fin.sum_univ_two]
  exact lemma1_roundness_ball_inscribed (by omega : 2 ≤ 2) le_rfl S ha_norm wstar hw_ge hw_feas

/-- **Non-Vacuity Witness 4 (Lemma 2 Accelerated Primal-Dual Certificate)**:
constructs a concrete `LCTrajectory 2 1 1` (proving the structure is non-empty and all step
recurrences are satisfiable) and applies `lemma2_accelerated_primal_dual`. -/
theorem witness_lemma2_primal_dual_concrete :
    ∃ tr : LCTrajectory 2 1 1,
      tr.γ * empDualMass tr.γ tr.x tr.S_tilde - l2Norm (empDualVec tr.γ tr.x tr.S_tilde) ≥
        empPsi tr.γ tr.S_tilde (tr.y (Fin.last 1)) - rAGD tr := by
  let S : Fin 1 → Fin 2 → ℝ := fun _ => ![(1 : ℝ), 0]
  let γ : ℝ := 1 / 16
  let g0 : Fin 2 → ℝ := gradEmpPsi γ S 0
  let y1 : Fin 2 → ℝ := projBall (0 - (γ / 2) • g0)
  let z1 : Fin 2 → ℝ := projBall (0 - alphaLC γ 0 • g0)
  let tr : LCTrajectory 2 1 1 :=
    { hn := by norm_num
      hK := by norm_num
      γ := γ
      hγ := by norm_num
      S_tilde := S
      hnorm := fun _ => by
        unfold l2Norm normSq
        simp [S, Fin.sum_univ_two]
      ξ := fun _ => 0
      y := fun i => if i = 0 then 0 else y1
      z := fun i => if i = 0 then 0 else z1
      x := fun _ => 0
      hy0 := by simp
      hz0 := by simp
      hx_def := fun k => by
        have hk : k.castSucc = (0 : Fin 2) := by fin_cases k; rfl
        simp [hk]
      hy_step := fun k => by
        have hk0 : k = 0 := Fin.eq_zero k
        subst hk0
        simp [y1, g0]
      hz_step := fun k => by
        have hk0 : k = 0 := Fin.eq_zero k
        subst hk0
        have hcast : (0 : Fin 1).castSucc = 0 := rfl
        simp [hcast, z1, g0] }
  exact ⟨tr, lemma2_accelerated_primal_dual tr⟩

end NonVacuityAndAudit

end Paper06
end DPTheory

/-! ## Section 6: Key-Theorem `#print axioms` and Automated Full-Module Axiom Allowlist Gate -/

#print axioms DPTheory.Paper06.hGamma_eq_min
#print axioms DPTheory.Paper06.psiGamma_convex_and_smooth
#print axioms DPTheory.Paper06.halting_sandwich
#print axioms DPTheory.Paper06.empPsi_convex_and_smooth
#print axioms DPTheory.Paper06.lemma1_roundness_ball_inscribed
#print axioms DPTheory.Paper06.lemma1_roundness_volume_ratio
#print axioms DPTheory.Paper06.lemma1_roundness_bool_log
#print axioms DPTheory.Paper06.lemma1_hadamard_norm_to_roundness
#print axioms DPTheory.Paper06.probZCDP_toProbApproxDP
#print axioms DPTheory.Paper06.rhoBudget_props
#print axioms DPTheory.Paper06.rhoBudget_ge_standard
#print axioms DPTheory.Paper06.probZCDP_toProbApproxDP_calibrated
#print axioms DPTheory.Paper06.renyiDiv_map_le
#print axioms DPTheory.Paper06.probZCDP_postprocess_map
#print axioms DPTheory.Paper06.renyiDiv_compProd_of_density
#print axioms DPTheory.Paper06.probZCDP_adaptive_compProd_gaussianVec
#print axioms DPTheory.Paper06.access1_grad_sensitivity
#print axioms DPTheory.Paper06.access2_empH_sensitivity
#print axioms DPTheory.Paper06.access3_dualMass_sensitivity
#print axioms DPTheory.Paper06.access4_secondMoment_sensitivity
#print axioms DPTheory.Paper06.theorem1_privacy_adaptive_probZCDP
#print axioms DPTheory.Paper06.theorem1_privacy_adaptive_probApproxDP
#print axioms DPTheory.Paper06.theorem1_alg1_schedule_probZCDP_and_probApproxDP
#print axioms DPTheory.Paper06.frobNormSq_specMap_sub_le
#print axioms DPTheory.Paper06.continuous_symRescalingFlat
#print axioms DPTheory.Paper06.alg1Basis_isUnit
#print axioms DPTheory.Paper06.theorem1_alg1_adaptive_privacy
#print axioms DPTheory.Paper06.lemma2_accelerated_primal_dual
#print axioms DPTheory.Paper06.remark1_momentum_noise_cancellation
#print axioms DPTheory.Paper06.det_le_det_of_loewner
#print axioms DPTheory.Paper06.unconditional_rescaling_conditioning
#print axioms DPTheory.Paper06.lemma3_cone_volume_growth
#print axioms DPTheory.Paper06.theorem2_volume_contradiction_termination
#print axioms DPTheory.Paper06.table2_constant_1300_continuous
#print axioms DPTheory.Paper06.table2_constant_1300_discrete
#print axioms DPTheory.Paper06.alg1_events_imply_lemma3_bounds
#print axioms DPTheory.Paper06.theorem2_part1_homogeneous_lp
#print axioms DPTheory.Paper06.theorem2_part1_absolute_violations
#print axioms DPTheory.Paper06.pac_union_bound_transfer
#print axioms DPTheory.Paper06.probZCDP_comp_liftSample
#print axioms DPTheory.Paper06.probApproxDP_comp_liftSample
#print axioms DPTheory.Paper06.measurable_popErr
#print axioms DPTheory.Paper06.measurable_outputPopErr
#print axioms DPTheory.Paper06.theorem2_part2_pac_halfspaces
#print axioms DPTheory.Paper06.theorem2_part2_pac_boolean_cube
#print axioms DPTheory.Paper06.theorem2_arithmetic_complexity
#print axioms DPTheory.Paper06.lemma4_part1_unconditional_conditioning
#print axioms DPTheory.Paper06.lemma4_perturbed_bounds_and_halting_sandwich
#print axioms DPTheory.Paper06.lemma4_fp_volume_growth_factor
#print axioms DPTheory.Paper06.opNormLe_abs_det_le
#print axioms DPTheory.Paper06.perturbation_id_singVal_and_det
#print axioms DPTheory.Paper06.lemma4_part1_matrix_conditioning
#print axioms DPTheory.Paper06.lemma4_part2_halting_returned_output
#print axioms DPTheory.Paper06.lemma4_part3_perturbed_cone_volume_growth
#print axioms DPTheory.Paper06.remark2_quarter_net_eigen_bound
#print axioms DPTheory.Paper06.remark2_quarter_net_constant
#print axioms DPTheory.Paper06.zero_measure_not_probZCDP
#print axioms DPTheory.Paper06.zero_measure_not_probApproxDP
#print axioms DPTheory.Paper06.deterministic_nonconstant_not_probZCDP
#print axioms DPTheory.Paper06.zero_measure_not_probMeasure
#print axioms DPTheory.Paper06.never_halting_fails_prob_utility
#print axioms DPTheory.Paper06.halfspaceRelativeVCBound_const_gt
#print axioms DPTheory.Paper06.witness_theorem1_alg1_concrete
#print axioms DPTheory.Paper06.witness_adaptive_basis_feedback_2round
#print axioms DPTheory.Paper06.witness_unconditional_rescaling_adversarial
#print axioms DPTheory.Paper06.witness_lemma1_bool_d2
#print axioms DPTheory.Paper06.witness_lemma2_primal_dual_concrete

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
  logInfo m!"Paper06_Halfspaces automated axiom gate PASSED: {checked} declarations axiom-checked ({unsafeExempted} compiler-generated ctorIdx._impl unsafe {unsafeNoun} and {partialExempted} compiler-generated _unsafe_rec partial {partialNoun} verified and still axiom-checked); 0 custom axioms, 0 opaque declarations, 0 user partial definitions, 0 user unsafe/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
