/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.CharFun
meta import Lean.Util.CollectAxioms

/-!
# Paper 9: Space-Bounded Streaming Matrix Factorizations for Continual Observation (`DPTheory.Papers.Paper09_MatrixFact`)

This module formalizes the core linear-algebraic, streaming, spectral, and privacy results of
*Space-Bounded Streaming Matrix Factorizations for Continual Observation* (`prob11_book.tex`,
DP Open Problem #11) on top of `DPTheory`. All theorem numbers match the global theorem counter
of `prob11_book.tex`:

1. **Matrix Norms, DP-MF Error Metrics, Factorization Optima, & Workload Families**:
   * Frobenius inner product / norm, `‖L‖_{2→∞}`, `‖R‖_{1→2}`, `‖Δ‖_{∞→∞}`, operator norm bound
     `OpNormLe`, DP-MF costs `ℰ_∞(L, R)` and `ℰ_F(L, R)`, unconstrained optima `γ₂(A)` (`gamma2`)
     and `γ_F(A)` (`gammaF`), Mode-II `s`-state optima `γ₂^{(s)}(A)` (`gamma2State`) and
     `γ_F^{(s)}(A)` (`gammaFState`), and workloads `prefixSum`, `slidingWindow`,
     `interleavedPrefixSum`, `lowerToeplitz`, `blockLowerTri`.
2. **Theorem 1 (`thm:realization` — Causal MIMO Minimal Realization Equivalence)**:
   * Exact causal MIMO state-space realizations `CausalRealization M C_out C_in s`, past-to-future
     Hankel blocks `hankelBlock` and quasiseparable rank `qrank`, and exact equality
     `minStateDim M C_out C_in = qrank M C_out C_in` for causal `M` (with explicit non-causal
     junk-value caution on `minStateDim`), plus Mode-I subadditivity (`mode1_qrank_le_add`,
     `mode1_minStateDim_le_add`) and causal-inverse rank preservation (`qrank_inv_eq`,
     `minStateDim_inv_eq`).
3. **Theorem 2 (`thm:block-hankel`) & Theorem 3 (`thm:separation-toeplitz`)**:
   * Singular values via `Matrix.IsHermitian.eigenvalues`, orthogonal-projection tail bounds
     (`projection_tail_bounds`, `eckart_young_frob`), full Block-Hankel state-accuracy tradeoff
     lower bounds (`theorem2_block_hankel_inf`, `theorem2_block_hankel_frob`, plus `minStateDim`
     formulation `theorem2_block_hankel_minStateDim` and "Moreover" / `{0,1}`-stream bias bounds
     `theorem2_block_hankel_moreover`).
   * **Theorem 3 quantitative streaming-vs-unconstrained separation**: central binomial convolution
     `∑ c_k c_{n-k} = 1` (`centralBinomCoeff_conv`), explicit square-root factors `prefixSumSqrt`
     and `interleavedSqrt`, Part (1) finite unconstrained upper bound
     `γ_F(A_T^{(r)}) ≤ γ_2(A_T^{(r)}) ≤ ℰ_∞((A_T^{(r)})^{1/2}, (A_T^{(r)})^{1/2}) ≤ 1 + (1/2) log (⌊(T-1)/r⌋ + 1)`
     (`theorem3_interleaved_unconstrained_upper`), Parts (2)–(3) finite Mode-II lower bounds
     (`theorem3_interleaved_toeplitz`, `theorem3_interleaved_toeplitz_minStateDim`), combined
     finite separation (`theorem3_full_separation`), and both finite Part (3) corollaries
     (`r = 2s` for `1 ≤ s`, `8s ≤ T` in `theorem3_corollary_r_eq_2s`, and fixed-matrix
     `r = ⌊2^{√(log₂ T)}⌋` under `1 ≤ r`, `4r ≤ T`, quantified over `2s ≤ r` in
     `theorem3_corollary_single_matrix`; see Scope for omitted exact equalities and asymptotics).
4. **Theorem 6 Part (1) (`thm:univ`), Lemma C.1 (`lem:window-qrank`), & Theorem 7 (`thm:hierarchy`)**:
   * Theorem 6 Part (1) (`theorem6_part1_block_exact_and_lower`): exact `γ₂(A_{\mathrm{block}}^{(r)}) = 1`,
     `γ_F(A_{\mathrm{block}}^{(r)}) = 1 / √2`, and Mode-II lower bounds `γ₂^{(s)} ≥ (1 - s/r)_+ √B`,
     `γ_F^{(s)} ≥ (1/√2)(1 - s/r)_+ √B`.
   * Lemma C.1: exact cut-by-cut sliding-window rank formula
     `rank(W^{(w)}_{[k+1:T, 1:k]}) = min(k, T - k, w - 1, T - w + 1)` and
     `qrank(W^{(w)}) = min(w - 1, T - w + 1)` (with `T = w = 8 ⇒ 1` and `T = 8, w = 5 ⇒ 4`).
   * Theorem 7 (`thm:hierarchy`): inclusions and strict separations (banded ⊊ Mode-II, Mode-I ⊊
     Mode-II exact feasibility & causal classes, Mode-II 0-state ⊊ unconstrained `γ₂` on `P_T`,
     MIMO & SISO operator-class strictness), Item (2) banded non-inclusions
     (`theorem7_banded_non_inclusion`), Item (3) conditional Mode-I embeddings for both banded `L`
     and banded `R`, Part A(1) & A(2) unconditional banded lower bounds on `P_T` for both `b`-banded
     `L` and `b`-banded `R`, and Part B(1) quantitative Mode-I bias barrier on `W^{(w)}`
     (with Part B(2) / Theorem 9 proved in Section 5).
5. **Theorem 4 (`thm:cm-blt`), Theorem 5 (`thm:spectral`), & Theorem 9 (`thm:sliding`)**:
   * **Lower bound (Theorem 4, Step 1)**: skew-symmetric Hilbert witness `Z = I + W` with
     `‖Z‖_op ≤ √(1 + π²)` and Abel summation lower bound `H_a / √(1 + π²) ≤ ℰ_F(L, R) ≤ ℰ_∞(L, R)`
     for all non-increasing nonnegative Toeplitz workloads (including all completely monotone
     workloads via `isCompletelyMonotone_nonneg_antitone`).
   * **Explicit BLTs & Real-Coefficient Analytic Theorem 5 (`thm:spectral`)**: explicit `s`-term
     BLT filters `bltImpulse` / `bltSymbol` (at most `s` active poles; zero weights and repeated
     locations are permitted) with explicit diagonal `CausalRealization` of dimension `s`
     (`blt_causalRealization`, `blt_minStateDim_le`), analytic Bessel inequality
     (`bessel_ineq_absConv_powerSeries`), and the **real-coefficient analytic Asymmetric Spectral
     Envelope Principle** (`theorem5_asymmetric_spectral_envelope`) on holomorphic minimum-phase
     `L(z)` constructing exact real `R_T = L_T⁻¹ A_T` with the relative Mode-I state bound
     `minStateDim R_T ≤ minStateDim L_T + minStateDim A_T` (each BLT application separately proves
     the state bound on `L_T`; complex matrices, McMillan degree, and rational-continuation clauses
     are listed in Scope).
   * **Positive half of Theorem 4 (`thm:cm-blt`)**:
     - For **all** completely monotone workloads (`IsCompletelyMonotone T a`, arbitrary finite
       positive Borel measure `μ` on `[0, 1]`, `T ≥ 2`): `theorem4_cm_blt_positive` constructs an
       explicit positive-pole BLT with `K = ⌈log₂ T⌉ ≤ 2⌈log₂ T⌉` terms (at most `⌈log₂ T⌉` active
       poles, since weights `v_j ≥ 0` may vanish) and locations in `(0, 1 - 1/T)`,
       `minStateDim L_T ≤ ⌈log₂ T⌉`, Mode-I bound `minStateDim R_T ≤ minStateDim L_T + minStateDim A_T`,
       and universal `O(1)`-optimal bounds `ℰ_∞(L_T, R_T) ≤ 70000 · H_a` and
       `ℰ_∞(L_T, R_T) ≤ (70000 · √(1 + π²)) · γ_F(A_T)` (whereas `prob11_book.tex` proves universal
       constants `< 12` and `< 39` for all completely monotone workloads via Nevanlinna–Herglotz).
     - For prefix sums `P_T` and single-pole EMAs `β^k` (`β ∈ (0, 1]`): `theorem4_single_pole_blt_sharp`
       and `theorem4_prefixSum_blt_sharp` use clipped geometric-dyadic arcsin-Beta quadrature
       (`arcsin_beta_dyadic_blt`, `dyadic_pole_error_bound`) with `s = 2⌈log₂ T⌉` terms (at most
       `2⌈log₂ T⌉` active poles; clipping allows zero weights and repeated locations) in
       `(0, 1 - 1/T)` to prove the two explicit non-asymptotic bounds `ℰ_∞(L_T, R_T) ≤ 11 · H_a`
       (`< 12 · H_a`) and `ℰ_∞(L_T, R_T) ≤ (374 / 10) · γ_F(A_T)` (`< 39 · γ_F(A_T)`).
   * **Theorem 9 (`thm:sliding`) / Theorem 7 Part B(2)**: `theorem9_slidingWindow_blt` constructs
     an explicit BLT noise correlator for `W^{(w)}` (`2 ≤ w ≤ T`) with `s = 2⌈log₂ w⌉` terms
     (at most `2⌈log₂ w⌉` active poles, state `≤ 2⌈log₂ w⌉` independent of `T`) attaining
     `ℰ_∞(L_T, R_T) ≤ 11 · H_w` (`< 12 · H_w`; the paper's tightened constant `< 8` and explicit
     comparison to `γ₂(W^{(w)})` are omitted, see Scope).
6. **Connection to `DPTheory.ZCDP` Released Mechanism `L(R x + z)` & Exact MSE Bridge**:
   * Explicit released mechanism `dpMFReleaseMech L R v x = Law(L(R x + z))`, exact per-coordinate
     variance (`dpMFReleaseMech_coord_variance`), per-coordinate and total covariance-trace MSE
     (`dpMFReleaseMech_coord_mse`, `dpMFReleaseMech_total_mse`), and exact identities tying
     `calibratedInfRMSE` / `calibratedFrobRMSE` to released-mechanism MSE
     (`calibratedRMSE_sq_eq_release_mse`).
   * Measure-theoretic Rényi divergence data processing (`renyiDiv_map_le`, `zcdp_postprocess_map`),
     encoder-to-release `ProbZCDP` sufficiency (`dpMFReleaseMech_probZCDP_of_encoder`), orthogonal
     row-space projection equivalence (`dpMFReleaseMech_zcdp_exists_projected_encoder`), zero-variance
     degeneracy (`dpMFEncoderMech_zcdp_zero_var`, `dpMFReleaseMech_zcdp_zero_var`), and end-to-end
     `ρ`-zCDP lower bounds directly on `dpMFReleaseMech L R v` (all `v ≥ 0`, both `ℓ_∞` and
     Frobenius) in `dpMF_zcdp_monotone_lower_bound` and `dpMF_zcdp_interleaved_toeplitz_lower_bound`.

## Formalization Scope & Not Formalized

The following secondary / appendix results from `prob11_book.tex` are intentionally out of scope
and are **NOT** formalized in this module:
* **Proposition A.1 (`prop:tight-constants`), Theorem 4 general `< 12` / `< 39` constants, and
  Theorem 9 `< 8` / `γ₂(W^{(w)})` comparison**: `prob11_book.tex` proves universal constants
  `C'' < 12`, `C' < 39` for all completely monotone workloads via the Nevanlinna–Herglotz integral
  representation, tightens them to `C'' < 8`, `C' < 24` in Proposition A.1, and uses the `< 8`
  constant together with an explicit comparison to `γ₂(W^{(w)})` in Theorem 9. This module proves
  `≤ 11 · H_a` and `≤ (374 / 10) · γ_F(A_T)` for single-pole EMAs / prefix sums, `≤ 70000 · H_a`
  and `≤ (70000 · √(1 + π²)) · γ_F(A_T)` for general completely monotone workloads via an elementary
  telescoping construction, and `≤ 11 · H_w` (without explicit `γ₂(W^{(w)})` comparison) for
  sliding windows in `theorem9_slidingWindow_blt`.
* **Theorem 5 (`thm:spectral`) complex, McMillan-degree, and rational-continuation clauses**:
  `theorem5_asymmetric_spectral_envelope` formalizes the real-coefficient analytic version and
  proves the relative Mode-I state bound `minStateDim R_T ≤ minStateDim L_T + minStateDim A_T`
  (with each BLT theorem separately proving `minStateDim L_T ≤ s`). Complex matrices, McMillan
  degree, the general implication from McMillan degree to finite state dimension for arbitrary
  rational filters, and the rational-continuation clause for the workload symbol are not formalized.
* **Theorem 6 (`thm:univ`) Schur–Horn upper bound and Part (2)**: the matching Schur–Horn
  `s`-state upper bound in Theorem 6(1) and the universal all-`s` block-diagonal matrix `A_univ`
  in Theorem 6(2) (Theorem 6(1)'s exact `γ₂ = 1`, `γ_F = 1 / √2`, and Mode-II lower bounds are
  formalized in `theorem6_part1_block_exact_and_lower`).
* **Theorem 8 (`thm:kfreq`, Appendix D)**: `K`-frequency modulated completely monotone workloads
  (Fejér–Riesz rational spectral factorization).
* **Lemma E.1 (`lem:john`) and Theorem 10 (`thm:hodlr`, Appendix E)**: John-ellipsoid block
  factorization and Mode-I HODLR upper bound for arbitrary low-state non-Toeplitz workloads.
* **Appendix F (Proposition F.1)**: continuous-state nonlinear online lower bound via Borsuk–Ulam.
* **Theorem 3 (`thm:separation-toeplitz`) exact prefix-block equalities, matching bounds, and
  asymptotic corollaries**: `theorem3_interleaved_unconstrained_upper`, `theorem3_full_separation`,
  `theorem3_corollary_r_eq_2s`, and `theorem3_corollary_single_matrix` formalize the finite
  non-asymptotic quantitative separation. The following secondary clauses of Theorem 3 are not
  formalized: (i) exact prefix-block norm equalities `γ₂(A_T^{(r)}) = γ₂(P_{T/r})` and
  `γ_F(A_T^{(r)}) = γ_F(P_{T/r})` and the matching `Ω(log(T/r))` unconstrained lower bound for
  general `r` (for `r = 1`, `P_T` is covered by `theorem4_prefixSum_lower_bound`), (ii) the
  additive-`O(1)` asymptotic expansion `(1/π) ln(T/r) + O(1)` for the square-root factorization,
  (iii) a matching `s`-state upper bound `O(√(T/s))`, and (iv) formal asymptotic limits showing
  `r = ⌊2^{√(log₂ T)}⌋` eventually dominates every `polylog T` and yields `T^{1/2 - o(1)}` growth
  (`theorem3_corollary_single_matrix` proves the finite inequality under `1 ≤ r`, `4r ≤ T`,
  quantified over `2s ≤ r`).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators Matrix ComplexOrder

namespace DPTheory.Paper09

/-! ### Section 1: Matrix Norms, DP-MF Error Metrics, & Core Workload Families -/

section MatrixMetrics

/-- Frobenius inner product `⟨A, B⟩_F = ∑ i j, A i j * B i j`. -/
def frobInner {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, A i j * B i j

/-- Squared Frobenius norm `‖A‖_F² = ∑ i j, (A i j)²`. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (A i j) ^ 2

/-- Frobenius norm `‖A‖_F = √(‖A‖_F²)`. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

/-- Squared Euclidean norm of row `i` of `A`. -/
def rowNormSq {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) : ℝ :=
  ∑ j : n, (A i j) ^ 2

/-- Squared Euclidean norm of column `j` of `A`. -/
def colNormSq {m n : Type*} [Fintype m] (A : Matrix m n ℝ) (j : n) : ℝ :=
  ∑ i : m, (A i j) ^ 2

/-- Maximum row `ℓ₂` norm `‖L‖_{2→∞} = max_i ‖L_{i,:}‖₂` (0 if `m` is empty). -/
noncomputable def normTwoToInf {m n : Type*} [Fintype m] [Fintype n]
    (L : Matrix m n ℝ) : ℝ :=
  Real.sqrt (Finset.univ.fold max (0 : ℝ) (fun i : m => rowNormSq L i))

/-- Maximum column `ℓ₂` norm `‖R‖_{1→2} = max_j ‖R_{:,j}‖₂` (0 if `n` is empty). -/
noncomputable def normOneToTwo {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m n ℝ) : ℝ :=
  Real.sqrt (Finset.univ.fold max (0 : ℝ) (fun j : n => colNormSq R j))

/-- Row `ℓ₁` norm `∑ j, |A i j|`. -/
def rowL1Norm {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) : ℝ :=
  ∑ j : n, |A i j|

/-- `ℓ_∞ → ℓ_∞` operator norm `‖A‖_{∞→∞} = max_i ∑_j |A i j|`. -/
def normInfToInf {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  Finset.univ.fold max (0 : ℝ) (fun i : m => rowL1Norm A i)

/-- Spectral (Euclidean operator) norm bound: `‖Z‖_op ≤ c`. -/
def OpNormLe {m n : Type*} [Fintype m] [Fintype n]
    (Z : Matrix m n ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ (y : m → ℝ) (x : n → ℝ),
    |∑ i : m, ∑ j : n, y i * Z i j * x j| ≤
      c * Real.sqrt (∑ i : m, (y i) ^ 2) * Real.sqrt (∑ j : n, (x j) ^ 2)

/-- Worst-case (`ℓ_∞`) DP-MF factorization cost `ℰ_∞(L, R) = ‖L‖_{2→∞} · ‖R‖_{1→2}`. -/
noncomputable def costInf {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) : ℝ :=
  normTwoToInf L * normOneToTwo R

/-- Root-mean-square (Frobenius) DP-MF factorization cost
`ℰ_F(L, R) = (1 / √T) · ‖L‖_F · ‖R‖_{1→2}`. -/
noncomputable def costFrob {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) : ℝ :=
  (1 / Real.sqrt (T : ℝ)) * frobNorm L * normOneToTwo R

/-- Unconstrained `γ₂(A) := inf_{L R = A} ℰ_∞(L, R)` over all finite-channel exact factorizations. -/
noncomputable def gamma2 {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  sInf {c : ℝ | ∃ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
    L * R = A ∧ c = costInf L R}

/-- Unconstrained Frobenius factorization norm `γ_F(A) := inf_{L R = A} ℰ_F(L, R)`. -/
noncomputable def gammaF {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  sInf {c : ℝ | ∃ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
    L * R = A ∧ c = costFrob L R}

lemma fold_max_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

lemma le_fold_max {α : Type*} {s : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ s) :
    f a ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at ha
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact le_trans (ih has) (le_max_right _ _)

lemma fold_max_le {α : Type*} {s : Finset α} {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ a ∈ s, f a ≤ c) :
    s.fold max (0 : ℝ) f ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (frobNorm A) ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

lemma frobInner_self {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobInner A A = frobNormSq A := by
  simp [frobInner, frobNormSq, sq]

lemma frobInner_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner, mul_comm]

lemma frobInner_add_left {m n : Type*} [Fintype m] [Fintype n] (A B C : Matrix m n ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp [frobInner, add_mul, Finset.sum_add_distrib]

lemma frobInner_sub_left {m n : Type*} [Fintype m] [Fintype n] (A B C : Matrix m n ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp [frobInner, sub_mul, Finset.sum_sub_distrib]

lemma frobInner_le_mul {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  have hcs : (frobInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
    have h1 : (∑ p : m × n, A p.1 p.2 * B p.1 p.2) ^ 2 ≤
        (∑ p : m × n, (A p.1 p.2) ^ 2) * (∑ p : m × n, (B p.1 p.2) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : m × n => A p.1 p.2)
        (fun p : m × n => B p.1 p.2)
    simpa [frobInner, frobNormSq, Fintype.sum_prod_type] using h1
  have hsq : |frobInner A B| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [sq_abs, mul_pow, frobNorm_sq, frobNorm_sq]
    exact hcs
  nlinarith [abs_nonneg (frobInner A B), mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

lemma rowNormSq_nonneg {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    0 ≤ rowNormSq A i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma colNormSq_nonneg {m n : Type*} [Fintype m] (A : Matrix m n ℝ) (j : n) :
    0 ≤ colNormSq A j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma rowNormSq_le_normTwoToInf_sq {m n : Type*} [Fintype m] [Fintype n]
    (L : Matrix m n ℝ) (i : m) :
    rowNormSq L i ≤ (normTwoToInf L) ^ 2 := by
  unfold normTwoToInf
  rw [Real.sq_sqrt (fold_max_nonneg _ _)]
  exact le_fold_max (Finset.mem_univ i)

lemma colNormSq_le_normOneToTwo_sq {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m n ℝ) (j : n) :
    colNormSq R j ≤ (normOneToTwo R) ^ 2 := by
  unfold normOneToTwo
  rw [Real.sq_sqrt (fold_max_nonneg _ _)]
  exact le_fold_max (Finset.mem_univ j)

lemma normTwoToInf_nonneg {m n : Type*} [Fintype m] [Fintype n] (L : Matrix m n ℝ) :
    0 ≤ normTwoToInf L :=
  Real.sqrt_nonneg _

lemma normOneToTwo_nonneg {m n : Type*} [Fintype m] [Fintype n] (R : Matrix m n ℝ) :
    0 ≤ normOneToTwo R :=
  Real.sqrt_nonneg _

lemma normInfToInf_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ normInfToInf A :=
  fold_max_nonneg _ _

lemma costInf_nonneg {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) :
    0 ≤ costInf L R :=
  mul_nonneg (normTwoToInf_nonneg L) (normOneToTwo_nonneg R)

lemma costFrob_nonneg {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) :
    0 ≤ costFrob L R :=
  mul_nonneg (mul_nonneg (by positivity) (frobNorm_nonneg L)) (normOneToTwo_nonneg R)

lemma frobNormSq_le_card_mul_normTwoToInf_sq {m n : Type*} [Fintype m] [Fintype n]
    (L : Matrix m n ℝ) :
    frobNormSq L ≤ (Fintype.card m : ℝ) * (normTwoToInf L) ^ 2 := by
  calc
    frobNormSq L = ∑ i : m, rowNormSq L i := rfl
    _ ≤ ∑ _i : m, (normTwoToInf L) ^ 2 :=
      Finset.sum_le_sum fun i _ => rowNormSq_le_normTwoToInf_sq L i
    _ = (Fintype.card m : ℝ) * (normTwoToInf L) ^ 2 := by simp

lemma frobNormSq_le_card_mul_normOneToTwo_sq {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m n ℝ) :
    frobNormSq R ≤ (Fintype.card n : ℝ) * (normOneToTwo R) ^ 2 := by
  calc
    frobNormSq R = ∑ j : n, colNormSq R j := by
      rw [frobNormSq, Finset.sum_comm]; rfl
    _ ≤ ∑ _j : n, (normOneToTwo R) ^ 2 :=
      Finset.sum_le_sum fun j _ => colNormSq_le_normOneToTwo_sq R j
    _ = (Fintype.card n : ℝ) * (normOneToTwo R) ^ 2 := by simp

lemma frobNorm_le_sqrt_card_mul_normTwoToInf {m n : Type*} [Fintype m] [Fintype n]
    (L : Matrix m n ℝ) :
    frobNorm L ≤ Real.sqrt (Fintype.card m : ℝ) * normTwoToInf L := by
  have h := frobNormSq_le_card_mul_normTwoToInf_sq L
  have h1 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (normTwoToInf_nonneg L)] at h1
  exact h1

lemma frobNorm_le_sqrt_card_mul_normOneToTwo {m n : Type*} [Fintype m] [Fintype n]
    (R : Matrix m n ℝ) :
    frobNorm R ≤ Real.sqrt (Fintype.card n : ℝ) * normOneToTwo R := by
  have h := frobNormSq_le_card_mul_normOneToTwo_sq R
  have h1 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (normOneToTwo_nonneg R)] at h1
  exact h1

/-- Root-mean-square cost never exceeds worst-case (`ℓ_∞`) cost: `ℰ_F(L, R) ≤ ℰ_∞(L, R)`. -/
theorem costFrob_le_costInf {T m : ℕ} (hT : 0 < T)
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) :
    costFrob L R ≤ costInf L R := by
  unfold costFrob costInf
  have hsqT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hL : frobNorm L ≤ Real.sqrt (T : ℝ) * normTwoToInf L := by
    simpa using frobNorm_le_sqrt_card_mul_normTwoToInf L
  have h1 : (1 / Real.sqrt (T : ℝ)) * frobNorm L ≤ normTwoToInf L := by
    rw [one_div, inv_mul_le_iff₀ hsqT]
    exact hL
  exact mul_le_mul_of_nonneg_right h1 (normOneToTwo_nonneg R)

lemma gamma2_bddBelow {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) :
    BddBelow {c : ℝ | ∃ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
      L * R = A ∧ c = costInf L R} :=
  ⟨0, by rintro _ ⟨_, L, R, _, rfl⟩; exact costInf_nonneg L R⟩

lemma gamma2_nonempty {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) :
    {c : ℝ | ∃ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
      L * R = A ∧ c = costInf L R}.Nonempty :=
  ⟨costInf (1 : Matrix (Fin T) (Fin T) ℝ) A, T, 1, A, Matrix.one_mul A, rfl⟩

lemma gammaF_bddBelow {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) :
    BddBelow {c : ℝ | ∃ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
      L * R = A ∧ c = costFrob L R} :=
  ⟨0, by rintro _ ⟨_, L, R, _, rfl⟩; exact costFrob_nonneg L R⟩

lemma gammaF_nonempty {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) :
    {c : ℝ | ∃ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
      L * R = A ∧ c = costFrob L R}.Nonempty :=
  ⟨costFrob (1 : Matrix (Fin T) (Fin T) ℝ) A, T, 1, A, Matrix.one_mul A, rfl⟩

lemma gamma2_le_costInf {T m : ℕ} {A : Matrix (Fin T) (Fin T) ℝ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (hLR : L * R = A) :
    gamma2 A ≤ costInf L R :=
  csInf_le (gamma2_bddBelow A) ⟨m, L, R, hLR, rfl⟩

lemma le_gamma2 {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} {c : ℝ}
    (h : ∀ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
      L * R = A → c ≤ costInf L R) :
    c ≤ gamma2 A :=
  le_csInf (gamma2_nonempty A) (by rintro _ ⟨m, L, R, hLR, rfl⟩; exact h m L R hLR)

lemma gamma2_nonneg {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) : 0 ≤ gamma2 A :=
  le_gamma2 fun _ L R _ => costInf_nonneg L R

lemma gammaF_le_costFrob {T m : ℕ} {A : Matrix (Fin T) (Fin T) ℝ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (hLR : L * R = A) :
    gammaF A ≤ costFrob L R :=
  csInf_le (gammaF_bddBelow A) ⟨m, L, R, hLR, rfl⟩

lemma le_gammaF {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} {c : ℝ}
    (h : ∀ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ),
      L * R = A → c ≤ costFrob L R) :
    c ≤ gammaF A :=
  le_csInf (gammaF_nonempty A) (by rintro _ ⟨m, L, R, hLR, rfl⟩; exact h m L R hLR)

lemma gammaF_nonneg {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) : 0 ≤ gammaF A :=
  le_gammaF fun _ L R _ => costFrob_nonneg L R

lemma gammaF_le_gamma2 {T : ℕ} (hT : 0 < T) (A : Matrix (Fin T) (Fin T) ℝ) :
    gammaF A ≤ gamma2 A :=
  le_gamma2 fun _ L R hLR => (gammaF_le_costFrob L R hLR).trans (costFrob_le_costInf hT L R)

/-- Frobenius norm of a submatrix is bounded by `√|J| · ‖Δ‖_{1→2}`. -/
lemma frobNorm_submatrix_le_sqrt_col_mul_normOneToTwo {m n : Type*} [Fintype m] [Fintype n]
    (Δ : Matrix m n ℝ) (I : Finset m) (J : Finset n) :
    frobNorm (Δ.submatrix (Subtype.val : I → m) (Subtype.val : J → n)) ≤
      Real.sqrt (J.card : ℝ) * normOneToTwo Δ := by
  have hsq : frobNormSq (Δ.submatrix (Subtype.val : I → m) (Subtype.val : J → n)) ≤
      (J.card : ℝ) * (normOneToTwo Δ) ^ 2 := by
    calc
      frobNormSq (Δ.submatrix (Subtype.val : I → m) (Subtype.val : J → n))
        = ∑ j : J, ∑ i : I, (Δ i.1 j.1) ^ 2 := by
            unfold frobNormSq; rw [Finset.sum_comm]; rfl
      _ ≤ ∑ j : J, colNormSq Δ j.1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [colNormSq, Finset.sum_coe_sort I (fun i => (Δ i j.1) ^ 2)]
          exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
      _ ≤ ∑ _j : J, (normOneToTwo Δ) ^ 2 :=
          Finset.sum_le_sum fun j _ => colNormSq_le_normOneToTwo_sq Δ j.1
      _ = (J.card : ℝ) * (normOneToTwo Δ) ^ 2 := by simp
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (normOneToTwo_nonneg Δ)] at h1
  exact h1

/-- Frobenius norm of a submatrix is bounded by `√|I| · ‖Δ‖_{∞→∞}`. -/
lemma frobNorm_submatrix_le_sqrt_row_mul_normInfToInf {m n : Type*} [Fintype m] [Fintype n]
    (Δ : Matrix m n ℝ) (I : Finset m) (J : Finset n) :
    frobNorm (Δ.submatrix (Subtype.val : I → m) (Subtype.val : J → n)) ≤
      Real.sqrt (I.card : ℝ) * normInfToInf Δ := by
  have hsq : frobNormSq (Δ.submatrix (Subtype.val : I → m) (Subtype.val : J → n)) ≤
      (I.card : ℝ) * (normInfToInf Δ) ^ 2 := by
    calc
      frobNormSq (Δ.submatrix (Subtype.val : I → m) (Subtype.val : J → n))
        = ∑ i : I, ∑ j : J, (Δ i.1 j.1) ^ 2 := rfl
      _ ≤ ∑ i : I, (∑ j : J, |Δ i.1 j.1|) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hsq' : ∀ j : J, (Δ i.1 j.1) ^ 2 = |Δ i.1 j.1| ^ 2 := fun j => (sq_abs _).symm
          simp_rw [hsq']
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _
      _ ≤ ∑ i : I, (rowL1Norm Δ i.1) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hle : ∑ j : J, |Δ i.1 j.1| ≤ rowL1Norm Δ i.1 := by
            rw [rowL1Norm, Finset.sum_coe_sort J (fun j => |Δ i.1 j|)]
            exact Finset.sum_le_univ_sum_of_nonneg fun j => abs_nonneg _
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hle 2
      _ ≤ ∑ _i : I, (normInfToInf Δ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hle : rowL1Norm Δ i.1 ≤ normInfToInf Δ := le_fold_max (Finset.mem_univ i.1)
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hle 2
      _ = (I.card : ℝ) * (normInfToInf Δ) ^ 2 := by simp
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (normInfToInf_nonneg Δ)] at h1
  exact h1

/-- Binary-stream residual estimate (Theorem 2, Step 4):
`‖Δ‖_{∞→∞} ≤ 2 · max_{x ∈ {0,1}ⁿ} ‖Δ x‖_∞`, stated uniformly over binary vectors. -/
lemma normInfToInf_le_two_mul_of_binary {m n : Type*} [Fintype m] [Fintype n]
    (Δ : Matrix m n ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hbin : ∀ (x : n → ℝ), (∀ j, x j = 0 ∨ x j = 1) → ∀ i : m, |(Δ *ᵥ x) i| ≤ B) :
    normInfToInf Δ ≤ 2 * B := by
  refine fold_max_le (by linarith) fun i _ => ?_
  let xpos : n → ℝ := fun j => if 0 ≤ Δ i j then 1 else 0
  let xneg : n → ℝ := fun j => if 0 ≤ Δ i j then 0 else 1
  have hpos_bin : ∀ j, xpos j = 0 ∨ xpos j = 1 := fun j => by
    dsimp [xpos]; split_ifs <;> simp
  have hneg_bin : ∀ j, xneg j = 0 ∨ xneg j = 1 := fun j => by
    dsimp [xneg]; split_ifs <;> simp
  have hsplit : rowL1Norm Δ i = (Δ *ᵥ xpos) i - (Δ *ᵥ xneg) i := by
    simp only [rowL1Norm, mulVec, dotProduct, xpos, xneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hp := hbin xpos hpos_bin i
  have hn := hbin xneg hneg_bin i
  have h1 : (Δ *ᵥ xpos) i ≤ B := (abs_le.mp hp).2
  have h2 : -(Δ *ᵥ xneg) i ≤ B := by linarith [(abs_le.mp hn).1]
  linarith

/-- Trace duality with Frobenius norms for products: if `‖W‖_op ≤ c`, then
`|⟨U * V, W⟩_F| ≤ c · ‖U‖_F · ‖V‖_F`. -/
lemma abs_frobInner_mul_le_of_opNormLe {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    (U : Matrix m r ℝ) (V : Matrix r n ℝ) (W : Matrix m n ℝ) {c : ℝ}
    (hW : OpNormLe W c) :
    |frobInner (U * V) W| ≤ c * frobNorm U * frobNorm V := by
  have hsum : frobInner (U * V) W =
      ∑ k : r, ∑ i : m, ∑ j : n, U i k * W i j * V k j := by
    unfold frobInner
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      ∑ j : n, ∑ i : m, ∑ k : r, U i k * V k j * W i j
        = ∑ j : n, ∑ k : r, ∑ i : m, U i k * W i j * V k j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k : r, ∑ j : n, ∑ i : m, U i k * W i j * V k j := Finset.sum_comm
      _ = ∑ k : r, ∑ i : m, ∑ j : n, U i k * W i j * V k j := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hsum]
  calc
    |∑ k : r, ∑ i : m, ∑ j : n, U i k * W i j * V k j|
      ≤ ∑ k : r, |∑ i : m, ∑ j : n, U i k * W i j * V k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : r, c * Real.sqrt (∑ i : m, (U i k) ^ 2) * Real.sqrt (∑ j : n, (V k j) ^ 2) :=
        Finset.sum_le_sum fun k _ => hW.2 (fun i => U i k) (fun j => V k j)
    _ = c * ∑ k : r, Real.sqrt (∑ i : m, (U i k) ^ 2) * Real.sqrt (∑ j : n, (V k j) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ c * (frobNorm U * frobNorm V) := by
        refine mul_le_mul_of_nonneg_left ?_ hW.1
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun k : r => Real.sqrt (∑ i : m, (U i k) ^ 2))
          (fun k : r => Real.sqrt (∑ j : n, (V k j) ^ 2))
        have hU : ∑ k : r, (Real.sqrt (∑ i : m, (U i k) ^ 2)) ^ 2 = frobNormSq U := by
          have : ∀ k : r, (Real.sqrt (∑ i : m, (U i k) ^ 2)) ^ 2 = ∑ i : m, (U i k) ^ 2 :=
            fun k => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          simp_rw [this]
          rw [frobNormSq, Finset.sum_comm]
        have hV : ∑ k : r, (Real.sqrt (∑ j : n, (V k j) ^ 2)) ^ 2 = frobNormSq V := by
          have : ∀ k : r, (Real.sqrt (∑ j : n, (V k j) ^ 2)) ^ 2 = ∑ j : n, (V k j) ^ 2 :=
            fun k => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          simp_rw [this]; rfl
        rw [hU, hV] at hcs
        have hlhs : 0 ≤ ∑ k : r, Real.sqrt (∑ i : m, (U i k) ^ 2) *
            Real.sqrt (∑ j : n, (V k j) ^ 2) :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hsq : (∑ k : r, Real.sqrt (∑ i : m, (U i k) ^ 2) *
            Real.sqrt (∑ j : n, (V k j) ^ 2)) ^ 2 ≤ (frobNorm U * frobNorm V) ^ 2 := by
          rw [mul_pow, frobNorm_sq, frobNorm_sq]; exact hcs
        nlinarith [mul_nonneg (frobNorm_nonneg U) (frobNorm_nonneg V)]
    _ = c * frobNorm U * frobNorm V := by ring

/-- If `‖W‖_op ≤ c` on `m × n`, then `‖W‖_F ≤ c · √|m|`. -/
lemma frobNorm_le_of_opNormLe {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (W : Matrix m n ℝ) {c : ℝ} (hW : OpNormLe W c) :
    frobNorm W ≤ c * Real.sqrt (Fintype.card m : ℝ) := by
  have hrow : ∀ i : m, rowNormSq W i ≤ c ^ 2 := by
    intro i
    let e : m → ℝ := fun i' => if i' = i then 1 else 0
    have h1 := hW.2 e (fun j => W i j)
    have hlhs : ∑ i' : m, ∑ j : n, e i' * W i' j * W i j = rowNormSq W i := by
      simp [e, rowNormSq, sq]
    have he : ∑ i' : m, (e i') ^ 2 = 1 := by simp [e]
    rw [hlhs, he, Real.sqrt_one, mul_one, abs_of_nonneg (rowNormSq_nonneg W i)] at h1
    change rowNormSq W i ≤ c * Real.sqrt (rowNormSq W i) at h1
    have hsqrt : Real.sqrt (rowNormSq W i) ≤ c := by
      by_cases h0 : rowNormSq W i = 0
      · rw [h0, Real.sqrt_zero]; exact hW.1
      · have hpos : 0 < Real.sqrt (rowNormSq W i) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (rowNormSq_nonneg W i) (Ne.symm h0))
        have hsq : rowNormSq W i = Real.sqrt (rowNormSq W i) * Real.sqrt (rowNormSq W i) :=
          (Real.mul_self_sqrt (rowNormSq_nonneg W i)).symm
        nlinarith
    calc
      rowNormSq W i = (Real.sqrt (rowNormSq W i)) ^ 2 := (Real.sq_sqrt (rowNormSq_nonneg W i)).symm
      _ ≤ c ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hsq : frobNormSq W ≤ (c * Real.sqrt (Fintype.card m : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      frobNormSq W = ∑ i : m, rowNormSq W i := rfl
      _ ≤ ∑ _i : m, c ^ 2 := Finset.sum_le_sum fun i _ => hrow i
      _ = c ^ 2 * (Fintype.card m : ℝ) := by simp [mul_comm]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (mul_nonneg hW.1 (Real.sqrt_nonneg _))] at h1

/-! #### Core Workload Matrices -/

/-- The `T × T` lower-triangular prefix-sum matrix `(P_T)_{i,j} = 1[j ≤ i]`. -/
def prefixSum (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  fun i j => if (j : ℕ) ≤ (i : ℕ) then 1 else 0

/-- The `T × T` `w`-sliding-window matrix `(W^{(w)})_{i,j} = 1[0 ≤ i - j < w]`. -/
def slidingWindow (T w : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  fun i j => if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) < w then 1 else 0

/-- The `T × T` `r`-interleaved prefix-sum `0/1` lower-triangular Toeplitz matrix
`(A_T^{(r)})_{i,j} = 1[j ≤ i ∧ i ≡ j (mod r)]`. -/
def interleavedPrefixSum (T r : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  fun i j => if (j : ℕ) ≤ (i : ℕ) ∧ ((i : ℕ) - (j : ℕ)) % r = 0 then 1 else 0

/-- Lower-triangular Toeplitz matrix with first-column coefficients `a : ℕ → ℝ`. -/
def lowerToeplitz (T : ℕ) (a : ℕ → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  fun i j => if (j : ℕ) ≤ (i : ℕ) then a ((i : ℕ) - (j : ℕ)) else 0

/-- A matrix `M : Matrix (Fin T) (Fin T) ℝ` is causal `b`-banded lower-triangular if
`M i j ≠ 0 → j ≤ i ∧ i - j < b`. -/
def IsBandedLower {T : ℕ} (b : ℕ) (M : Matrix (Fin T) (Fin T) ℝ) : Prop :=
  ∀ i j : Fin T, M i j ≠ 0 → (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) < b

end MatrixMetrics

/-! ### Section 2: Theorem 1 — Causal MIMO State-Space Realization & Minimal Realization -/

section Theorem1

/-- A MIMO matrix `M ∈ ℝ^{m_out × m_in}` with output time partition `C_out : Fin m_out → Fin T`
and input time partition `C_in : Fin m_in → Fin T` is **causal** if `M r c = 0` whenever
`C_out r < C_in c`. -/
def IsCausal {T m_out m_in : ℕ}
    (M : Matrix (Fin m_out) (Fin m_in) ℝ)
    (C_out : Fin m_out → Fin T) (C_in : Fin m_in → Fin T) : Prop :=
  ∀ r c, C_out r < C_in c → M r c = 0

/-- The past-to-future Hankel submatrix `B_k` at cut `k ∈ {0, ..., T}`:
rows `r` with `k ≤ C_out r` and columns `c` with `C_in c < k`. -/
def hankelBlock {T m_out m_in : ℕ}
    (M : Matrix (Fin m_out) (Fin m_in) ℝ)
    (C_out : Fin m_out → Fin T) (C_in : Fin m_in → Fin T)
    (k : Fin (T + 1)) :
    Matrix {r : Fin m_out // (k : ℕ) ≤ (C_out r : ℕ)}
           {c : Fin m_in // (C_in c : ℕ) < (k : ℕ)} ℝ :=
  fun r c => M r.1 c.1

/-- Hankel cut rank `r_k = rank(B_k)` at cut `k`. -/
noncomputable def hankelRank {T m_out m_in : ℕ}
    (M : Matrix (Fin m_out) (Fin m_in) ℝ)
    (C_out : Fin m_out → Fin T) (C_in : Fin m_in → Fin T)
    (k : Fin (T + 1)) : ℕ :=
  (hankelBlock M C_out C_in k).rank

/-- Hankel quasiseparable rank `qrank(M) = max_k rank(B_k)`. -/
noncomputable def qrank {T m_out m_in : ℕ}
    (M : Matrix (Fin m_out) (Fin m_in) ℝ)
    (C_out : Fin m_out → Fin T) (C_in : Fin m_in → Fin T) : ℕ :=
  Finset.univ.sup (fun k : Fin (T + 1) => hankelRank M C_out C_in k)

lemma hankelRank_le_qrank {T m_out m_in : ℕ}
    (M : Matrix (Fin m_out) (Fin m_in) ℝ)
    (C_out : Fin m_out → Fin T) (C_in : Fin m_in → Fin T) (k : Fin (T + 1)) :
    hankelRank M C_out C_in k ≤ qrank M C_out C_in :=
  Finset.le_sup (f := fun k => hankelRank M C_out C_in k) (Finset.mem_univ k)

lemma qrank_le_iff {T m_out m_in : ℕ}
    (M : Matrix (Fin m_out) (Fin m_in) ℝ)
    (C_out : Fin m_out → Fin T) (C_in : Fin m_in → Fin T) (s : ℕ) :
    qrank M C_out C_in ≤ s ↔ ∀ k : Fin (T + 1), hankelRank M C_out C_in k ≤ s := by
  simp [qrank]

lemma hankelRank_zero {T m_out m_in : ℕ}
    (M : Matrix (Fin m_out) (Fin m_in) ℝ)
    (C_out : Fin m_out → Fin T) (C_in : Fin m_in → Fin T) :
    hankelRank M C_out C_in 0 = 0 := by
  have hle : (hankelBlock M C_out C_in 0).rank ≤
      Fintype.card {c : Fin m_in // (C_in c : ℕ) < 0} :=
    Matrix.rank_le_card_width _
  have hempty : IsEmpty {c : Fin m_in // (C_in c : ℕ) < 0} := ⟨fun ⟨_, h⟩ => Nat.not_lt_zero _ h⟩
  rw [Fintype.card_eq_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

lemma hankelRank_last {T m_out m_in : ℕ}
    (M : Matrix (Fin m_out) (Fin m_in) ℝ)
    (C_out : Fin m_out → Fin T) (C_in : Fin m_in → Fin T) :
    hankelRank M C_out C_in (Fin.last T) = 0 := by
  have hle : (hankelBlock M C_out C_in (Fin.last T)).rank ≤
      Fintype.card {r : Fin m_out // T ≤ (C_out r : ℕ)} :=
    Matrix.rank_le_card_height _
  have hempty : IsEmpty {r : Fin m_out // T ≤ (C_out r : ℕ)} :=
    ⟨fun ⟨r, h⟩ => not_le_of_gt (C_out r).isLt h⟩
  rw [Fintype.card_eq_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Online state recursion `h_0 = 0`, `h_{t+1} = F_t h_t + G_t u_t` for a causal MIMO
state-space realization. -/
def stateRecursion {T m_in : ℕ}
    (dim : Fin (T + 1) → ℕ)
    (C_in : Fin m_in → Fin T)
    (F : ∀ t : Fin T, Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ)
    (G : ∀ t : Fin T, Matrix (Fin (dim t.succ)) {c : Fin m_in // C_in c = t} ℝ)
    (u : Fin m_in → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ T), Fin (dim ⟨k, Nat.lt_succ_of_le hk⟩) → ℝ
  | 0, _ => fun _ => 0
  | k + 1, hk =>
      F ⟨k, hk⟩ *ᵥ stateRecursion dim C_in F G u k (Nat.le_of_succ_le hk) +
      G ⟨k, hk⟩ *ᵥ (fun c => u c.1)

/-- Linear map version of `stateRecursion` as a function of the input stream `u`. -/
def stateRecursionLin {T m_in : ℕ}
    (dim : Fin (T + 1) → ℕ)
    (C_in : Fin m_in → Fin T)
    (F : ∀ t : Fin T, Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ)
    (G : ∀ t : Fin T, Matrix (Fin (dim t.succ)) {c : Fin m_in // C_in c = t} ℝ) :
    ∀ (k : ℕ) (hk : k ≤ T), (Fin m_in → ℝ) →ₗ[ℝ] (Fin (dim ⟨k, Nat.lt_succ_of_le hk⟩) → ℝ)
  | 0, _ => 0
  | k + 1, hk =>
      (F ⟨k, hk⟩).mulVecLin.comp (stateRecursionLin dim C_in F G k (Nat.le_of_succ_le hk)) +
      (G ⟨k, hk⟩).mulVecLin.comp
        ({ toFun := fun u c => u c.1
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : (Fin m_in → ℝ) →ₗ[ℝ] ({c : Fin m_in // C_in c = ⟨k, hk⟩} → ℝ))

lemma stateRecursionLin_apply {T m_in : ℕ}
    (dim : Fin (T + 1) → ℕ)
    (C_in : Fin m_in → Fin T)
    (F : ∀ t : Fin T, Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ)
    (G : ∀ t : Fin T, Matrix (Fin (dim t.succ)) {c : Fin m_in // C_in c = t} ℝ)
    (u : Fin m_in → ℝ) (k : ℕ) (hk : k ≤ T) :
    stateRecursionLin dim C_in F G k hk u = stateRecursion dim C_in F G u k hk := by
  induction k with
  | zero =>
      simp [stateRecursionLin, stateRecursion]; rfl
  | succ k ih =>
      simp only [stateRecursionLin, stateRecursion, LinearMap.add_apply, LinearMap.comp_apply,
        Matrix.mulVecLin_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ih (Nat.le_of_succ_le hk)]

/-- Homogeneous state-transition propagation `F_{t-1} ⋯ F_k` from step `k` to step `t ≥ k`. -/
def statePropagateLin {T : ℕ}
    (dim : Fin (T + 1) → ℕ)
    (F : ∀ t : Fin T, Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ)
    (k : ℕ) (hk : k ≤ T) :
    ∀ (t : ℕ) (_hkt : k ≤ t) (ht : t ≤ T),
      (Fin (dim ⟨k, Nat.lt_succ_of_le hk⟩) → ℝ) →ₗ[ℝ]
      (Fin (dim ⟨t, Nat.lt_succ_of_le ht⟩) → ℝ)
  | 0, hkt, _ =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkt
      hk0 ▸ LinearMap.id
  | t + 1, hkt, ht =>
      if h : k = t + 1 then
        h ▸ LinearMap.id
      else
        (F ⟨t, ht⟩).mulVecLin.comp
          (statePropagateLin dim F k hk t (Nat.le_of_lt_succ (lt_of_le_of_ne hkt h))
            (Nat.le_of_succ_le ht))

/-- Helper: rewrite a filtered sum over `Finset.univ` as a sum over the corresponding subtype. -/
lemma sum_filter_eq_sum_subtype {α β : Type*} [Fintype α] [AddCommMonoid β]
    (p : α → Prop) [DecidablePred p] (f : α → β) :
    ∑ x ∈ Finset.univ.filter p, f x = ∑ x : {a : α // p a}, f x.1 :=
  Finset.sum_subtype (Finset.univ.filter p) (p := p) (fun x => by simp) f

lemma stateRecursion_eq_propagate_of_future_zero {T m_in : ℕ}
    (dim : Fin (T + 1) → ℕ)
    (C_in : Fin m_in → Fin T)
    (F : ∀ t : Fin T, Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ)
    (G : ∀ t : Fin T, Matrix (Fin (dim t.succ)) {c : Fin m_in // C_in c = t} ℝ)
    (u : Fin m_in → ℝ) (k : ℕ) (hk : k ≤ T)
    (hfut : ∀ c : Fin m_in, k ≤ (C_in c : ℕ) → u c = 0) :
    ∀ (t : ℕ) (hkt : k ≤ t) (ht : t ≤ T),
      stateRecursion dim C_in F G u t ht =
        statePropagateLin dim F k hk t hkt ht (stateRecursion dim C_in F G u k hk) := by
  intro t
  induction t with
  | zero =>
      intro hkt ht
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkt
      subst hk0
      rfl
  | succ t ih =>
      intro hkt ht
      by_cases h : k = t + 1
      · subst h
        simp [statePropagateLin]
      · have hkt' : k ≤ t := Nat.le_of_lt_succ (lt_of_le_of_ne hkt h)
        have ht' : t ≤ T := Nat.le_of_succ_le ht
        have hu0 : (fun c : {c : Fin m_in // C_in c = ⟨t, ht⟩} => u c.1) = 0 := by
          funext c
          exact hfut c.1 (by simpa [c.2] using hkt')
        simp only [stateRecursion, statePropagateLin]
        rw [dite_eq_right_of_eq_false (eq_false h)]
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
        rw [hu0, Matrix.mulVec_zero, add_zero, ih hkt' ht']

/-- **Definition 2.1 (`def:mimo`)**: A causal MIMO linear state-space realization of
`M ∈ ℝ^{m_out × m_in}` with state dimension at most `s`. -/
structure CausalRealization {T m_out m_in : ℕ}
    (M : Matrix (Fin m_out) (Fin m_in) ℝ)
    (C_out : Fin m_out → Fin T) (C_in : Fin m_in → Fin T) (s : ℕ) where
  dim : Fin (T + 1) → ℕ
  dim_zero : dim 0 = 0
  dim_last : dim (Fin.last T) = 0
  dim_le : ∀ k : Fin (T + 1), dim k ≤ s
  F : ∀ t : Fin T, Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ
  G : ∀ t : Fin T, Matrix (Fin (dim t.succ)) {c : Fin m_in // C_in c = t} ℝ
  H : ∀ t : Fin T, Matrix {r : Fin m_out // C_out r = t} (Fin (dim t.castSucc)) ℝ
  D : ∀ t : Fin T, Matrix {r : Fin m_out // C_out r = t} {c : Fin m_in // C_in c = t} ℝ
  eval_eq : ∀ (u : Fin m_in → ℝ) (r : Fin m_out),
    (M *ᵥ u) r =
      (H (C_out r) *ᵥ stateRecursion dim C_in F G u (C_out r : ℕ) (Nat.le_of_lt (C_out r).isLt) +
       D (C_out r) *ᵥ (fun c => u c.1)) ⟨r, rfl⟩

/-- Minimal causal linear state dimension `s(M)` of a MIMO matrix `M`.

**Caution**: For a non-causal matrix `M`, no `CausalRealization` exists, so the underlying set is
empty and `Nat.sInf ∅ = 0` is a junk value. Always pair `minStateDim` with `IsCausal M C_out C_in`
(under which `theorem1_minimal_realization` proves `minStateDim M C_out C_in = qrank M C_out C_in`). -/
noncomputable def minStateDim {T m_out m_in : ℕ}
    (M : Matrix (Fin m_out) (Fin m_in) ℝ)
    (C_out : Fin m_out → Fin T) (C_in : Fin m_in → Fin T) : ℕ :=
  sInf {s : ℕ | Nonempty (CausalRealization M C_out C_in s)}

/-- **Theorem 1 (Lower Bound)**: Every causal state-space realization of dimension `s` satisfies
`qrank(M) ≤ s`. -/
theorem theorem1_lower_bound {T m_out m_in s : ℕ}
    {M : Matrix (Fin m_out) (Fin m_in) ℝ}
    {C_out : Fin m_out → Fin T} {C_in : Fin m_in → Fin T}
    (R : CausalRealization M C_out C_in s) :
    qrank M C_out C_in ≤ s := by
  rw [qrank_le_iff]
  intro k
  have hk : (k : ℕ) ≤ T := Nat.le_of_lt_succ k.isLt
  -- Embed past inputs `{c // C_in c < k}` into `Fin m_in → ℝ` by zero-padding future inputs.
  let embedPast : ({c : Fin m_in // (C_in c : ℕ) < (k : ℕ)} → ℝ) →ₗ[ℝ] (Fin m_in → ℝ) :=
    { toFun := fun v c => if h : (C_in c : ℕ) < (k : ℕ) then v ⟨c, h⟩ else 0
      map_add' := fun v w => by
        funext c; by_cases h : (C_in c : ℕ) < (k : ℕ) <;> simp [h]
      map_smul' := fun a v => by
        funext c; by_cases h : (C_in c : ℕ) < (k : ℕ) <;> simp [h] }
  -- Readout from state `h_k` to future outputs `{r // k ≤ C_out r}` when future inputs vanish.
  let readoutFuture : (Fin (R.dim k) → ℝ) →ₗ[ℝ]
      ({r : Fin m_out // (k : ℕ) ≤ (C_out r : ℕ)} → ℝ) :=
    { toFun := fun h r =>
        (R.H (C_out r.1) *ᵥ
          statePropagateLin R.dim R.F (k : ℕ) hk (C_out r.1 : ℕ) r.2
            (Nat.le_of_lt (C_out r.1).isLt) h) ⟨r.1, rfl⟩
      map_add' := fun h₁ h₂ => by
        funext r
        simp [map_add, Matrix.mulVec_add]
      map_smul' := fun a h => by
        funext r
        simp [map_smul, Matrix.mulVec_smul] }
  let stateMap : ({c : Fin m_in // (C_in c : ℕ) < (k : ℕ)} → ℝ) →ₗ[ℝ] (Fin (R.dim k) → ℝ) :=
    (stateRecursionLin R.dim C_in R.F R.G (k : ℕ) hk).comp embedPast
  -- Verify `hankelBlock.mulVecLin = readoutFuture ∘ stateMap`.
  have hfac : (hankelBlock M C_out C_in k).mulVecLin = readoutFuture.comp stateMap := by
    apply LinearMap.ext
    intro v
    funext r
    simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, readoutFuture, stateMap,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hfut : ∀ c : Fin m_in, (k : ℕ) ≤ (C_in c : ℕ) → embedPast v c = 0 := by
      intro c hc
      simp [embedPast, not_lt.mpr hc]
    have hD0 : (fun c : {c : Fin m_in // C_in c = C_out r.1} => embedPast v c.1) = 0 := by
      funext c
      exact hfut c.1 (by simpa [c.2] using r.2)
    have heval := R.eval_eq (embedPast v) r.1
    rw [hD0, Matrix.mulVec_zero, add_zero] at heval
    have hprop := stateRecursion_eq_propagate_of_future_zero R.dim C_in R.F R.G (embedPast v)
      (k : ℕ) hk hfut (C_out r.1 : ℕ) r.2 (Nat.le_of_lt (C_out r.1).isLt)
    rw [hprop] at heval
    have hlhs : (hankelBlock M C_out C_in k *ᵥ v) r = (M *ᵥ embedPast v) r.1 := by
      simp only [Matrix.mulVec, dotProduct, hankelBlock, embedPast, LinearMap.coe_mk, AddHom.coe_mk]
      symm
      calc
        ∑ c : Fin m_in, M r.1 c * (if h : (C_in c : ℕ) < (k : ℕ) then v ⟨c, h⟩ else 0)
          = ∑ c ∈ Finset.univ.filter (fun c : Fin m_in => (C_in c : ℕ) < (k : ℕ)),
              M r.1 c * (if h : (C_in c : ℕ) < (k : ℕ) then v ⟨c, h⟩ else 0) := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                simp [hc]
        _ = ∑ c : {c : Fin m_in // (C_in c : ℕ) < (k : ℕ)}, M r.1 c.1 * v c := by
              rw [sum_filter_eq_sum_subtype (fun c : Fin m_in => (C_in c : ℕ) < (k : ℕ))
                (fun c => M r.1 c * if h : (C_in c : ℕ) < (k : ℕ) then v ⟨c, h⟩ else 0)]
              refine Finset.sum_congr rfl fun c _ => by simp [c.2]
    rw [hlhs, heval, stateRecursionLin_apply]
  -- Rank bound: `rank(B_k) = finrank(range(readoutFuture ∘ stateMap)) ≤ finrank(Fin (R.dim k) → ℝ) = R.dim k ≤ s`.
  have hrank : hankelRank M C_out C_in k ≤ R.dim k := by
    unfold hankelRank
    rw [← Matrix.finrank_range_mulVecLin, hfac, LinearMap.range_comp]
    calc
      Module.finrank ℝ (Submodule.map readoutFuture (LinearMap.range stateMap))
        ≤ Module.finrank ℝ (LinearMap.range stateMap) := Submodule.finrank_map_le _ _
      _ ≤ Module.finrank ℝ (Fin (R.dim k) → ℝ) := Submodule.finrank_le _
      _ = R.dim k := by simp
  exact le_trans hrank (R.dim_le k)

/-- Full-column-rank factorization over `ℝ`: every finite real matrix `B` factors as `B = U * V`
with inner dimension `B.rank` such that `U` admits an explicit left inverse `U⁺ * U = 1`. -/
lemma exists_fullColRank_factorization {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) :
    ∃ (U : Matrix m (Fin B.rank) ℝ) (V : Matrix (Fin B.rank) n ℝ)
      (U_pinv : Matrix (Fin B.rank) m ℝ),
      U * V = B ∧ U_pinv * U = 1 := by
  let W := LinearMap.range B.mulVecLin
  have hdim : Module.finrank ℝ W = B.rank := Matrix.finrank_range_mulVecLin B
  let b : Module.Basis (Fin B.rank) ℝ W := Module.finBasisOfFinrankEq ℝ W hdim
  let U : Matrix m (Fin B.rank) ℝ := fun i j => (b j : m → ℝ) i
  let V : Matrix (Fin B.rank) n ℝ := fun j c =>
    b.repr ⟨B.mulVecLin (Pi.single c 1), ⟨Pi.single c 1, rfl⟩⟩ j
  have hUV : U * V = B := by
    ext i c
    have hrep := b.sum_repr ⟨B.mulVecLin (Pi.single c 1), ⟨Pi.single c 1, rfl⟩⟩
    have hcoe := congrArg (fun (w : W) => (w : m → ℝ) i) hrep
    have hlhs : ((∑ j : Fin B.rank, (V j c) • b j : W) : m → ℝ) i =
        ∑ j : Fin B.rank, U i j * V j c := by
      simp [U, Finset.sum_apply, mul_comm]
    have hrhs : (B.mulVecLin (Pi.single c 1)) i = B i c := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Matrix.mul_apply, ← hlhs]
    exact hcoe.trans hrhs
  have hU_inj : Function.Injective U.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hlin : ∑ j : Fin B.rank, x j • b j = 0 := by
      apply Subtype.ext
      funext i
      have hxi : (U *ᵥ x) i = 0 := congrFun hx i
      have hsum : ((∑ j : Fin B.rank, x j • b j : W) : m → ℝ) i = (U *ᵥ x) i := by
        simp [U, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      exact hsum.trans hxi
    exact funext fun j => Fintype.linearIndependent_iff.mp b.linearIndependent x hlin j
  have hGram_inj : Function.Injective (Uᵀ * U).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hdot : (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = 0 := by
      have h1 : (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ ((Uᵀ * U) *ᵥ x) := by
        calc
          (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = (U *ᵥ x) ᵥ* U ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
          _ = (Uᵀ *ᵥ (U *ᵥ x)) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
          _ = x ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ x)) := dotProduct_comm _ _
          _ = x ⬝ᵥ ((Uᵀ * U) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      rw [h1, show (Uᵀ * U) *ᵥ x = 0 from hx, dotProduct_zero]
    have hUx0 : U *ᵥ x = 0 := by
      funext i
      have hsum : ∑ i' : m, (U *ᵥ x) i' ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      have hi : (U *ᵥ x) i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    exact hU_inj (by simpa [Matrix.mulVecLin_apply] using hUx0)
  -- Since `(Uᵀ * U).mulVecLin` is an injective endomorphism on a finite-dimensional space,
  -- it is invertible, yielding `U_pinv = (Uᵀ * U)⁻¹ * Uᵀ`.
  have hGram_bij : Function.Bijective (Uᵀ * U).mulVecLin :=
    ⟨hGram_inj, LinearMap.injective_iff_surjective.mp hGram_inj⟩
  let eGram := LinearEquiv.ofBijective (Uᵀ * U).mulVecLin hGram_bij
  let GramInv : Matrix (Fin B.rank) (Fin B.rank) ℝ := LinearMap.toMatrix' eGram.symm.toLinearMap
  have hGramInv : GramInv * (Uᵀ * U) = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (GramInv * (Uᵀ * U)).mulVecLin x = (1 : Matrix (Fin B.rank) (Fin B.rank) ℝ).mulVecLin x
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.mulVecLin_toMatrix']
    exact eGram.symm_apply_apply x
  refine ⟨U, V, GramInv * Uᵀ, hUV, ?_⟩
  rw [Matrix.mul_assoc, hGramInv]

/-- **Theorem 1 (Upper Bound)**: Every causal MIMO matrix `M` admits a causal state-space
realization of state dimension `qrank(M)`. -/
theorem theorem1_upper_bound {T m_out m_in : ℕ}
    {M : Matrix (Fin m_out) (Fin m_in) ℝ}
    {C_out : Fin m_out → Fin T} {C_in : Fin m_in → Fin T}
    (hcausal : IsCausal M C_out C_in) :
    Nonempty (CausalRealization M C_out C_in (qrank M C_out C_in)) := by
  classical
  -- Choose a rank-revealing factorization `B_k = U_k * V_k` with `U_k⁺ * U_k = 1` for every cut `k`.
  have hfac : ∀ k : Fin (T + 1),
      ∃ (U : Matrix {r : Fin m_out // (k : ℕ) ≤ (C_out r : ℕ)} (Fin (hankelRank M C_out C_in k)) ℝ)
        (V : Matrix (Fin (hankelRank M C_out C_in k)) {c : Fin m_in // (C_in c : ℕ) < (k : ℕ)} ℝ)
        (U_pinv : Matrix (Fin (hankelRank M C_out C_in k)) {r : Fin m_out // (k : ℕ) ≤ (C_out r : ℕ)} ℝ),
        U * V = hankelBlock M C_out C_in k ∧ U_pinv * U = 1 :=
    fun k => exists_fullColRank_factorization (hankelBlock M C_out C_in k)
  choose U V U_pinv hUV hU_pinv using hfac
  let dim : Fin (T + 1) → ℕ := fun k => hankelRank M C_out C_in k
  let U_tail : ∀ t : Fin T,
      Matrix {r : Fin m_out // (t.succ : ℕ) ≤ (C_out r : ℕ)} (Fin (dim t.castSucc)) ℝ :=
    fun t r j => U t.castSucc ⟨r.1, Nat.le_of_succ_le r.2⟩ j
  let F : ∀ t : Fin T, Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ :=
    fun t => U_pinv t.succ * U_tail t
  let G : ∀ t : Fin T, Matrix (Fin (dim t.succ)) {c : Fin m_in // C_in c = t} ℝ :=
    fun t j c => V t.succ j ⟨c.1, by simp [c.2]⟩
  let H : ∀ t : Fin T, Matrix {r : Fin m_out // C_out r = t} (Fin (dim t.castSucc)) ℝ :=
    fun t r j => U t.castSucc ⟨r.1, by simp [r.2]⟩ j
  let D : ∀ t : Fin T, Matrix {r : Fin m_out // C_out r = t} {c : Fin m_in // C_in c = t} ℝ :=
    fun _ r c => M r.1 c.1
  -- Key state invariant: `stateRecursion ... u k hk = V ⟨k, _⟩ *ᵥ u_{<k}`.
  have hinv : ∀ (u : Fin m_in → ℝ) (k : ℕ) (hk : k ≤ T),
      stateRecursion dim C_in F G u k hk =
        V ⟨k, Nat.lt_succ_of_le hk⟩ *ᵥ (fun c => u c.1) := by
    intro u k
    induction k with
    | zero =>
        intro hk
        funext j
        have hj := j.isLt
        have h0 : dim ⟨0, Nat.lt_succ_of_le hk⟩ = 0 := hankelRank_zero M C_out C_in
        omega
    | succ k ih =>
        intro hk
        let t : Fin T := ⟨k, hk⟩
        have hk' : k ≤ T := Nat.le_of_succ_le hk
        -- Define past columns of `V t.succ`.
        let V_past : Matrix (Fin (dim t.succ)) {c : Fin m_in // (C_in c : ℕ) < (t.castSucc : ℕ)} ℝ :=
          fun j c => V t.succ j ⟨c.1, Nat.lt_succ_of_lt c.2⟩
        -- Show `U t.succ * V_past = U_tail t * V t.castSucc`.
        have hcompat : U t.succ * V_past = U_tail t * V t.castSucc := by
          ext r c
          have h1 := congrFun (congrFun (hUV t.succ) r) ⟨c.1, Nat.lt_succ_of_lt c.2⟩
          have h2 := congrFun (congrFun (hUV t.castSucc) ⟨r.1, Nat.le_of_succ_le r.2⟩) c
          simp only [Matrix.mul_apply, V_past, U_tail, hankelBlock] at h1 h2 ⊢
          exact h1.trans h2.symm
        -- Multiply on the left by `U_pinv t.succ`: `V_past = F t * V t.castSucc`.
        have hVpast : V_past = F t * V t.castSucc := by
          calc
            V_past = 1 * V_past := (Matrix.one_mul _).symm
            _ = (U_pinv t.succ * U t.succ) * V_past := by rw [hU_pinv t.succ]
            _ = U_pinv t.succ * (U t.succ * V_past) := Matrix.mul_assoc _ _ _
            _ = U_pinv t.succ * (U_tail t * V t.castSucc) := by rw [hcompat]
            _ = (U_pinv t.succ * U_tail t) * V t.castSucc := (Matrix.mul_assoc _ _ _).symm
            _ = F t * V t.castSucc := rfl
        -- Advance the state invariant.
        change F t *ᵥ stateRecursion dim C_in F G u k hk' + G t *ᵥ (fun c => u c.1) =
          V t.succ *ᵥ (fun c => u c.1)
        have hih : stateRecursion dim C_in F G u k hk' = V t.castSucc *ᵥ (fun c => u c.1) :=
          ih hk'
        rw [hih, Matrix.mulVec_mulVec, ← hVpast]
        funext j
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, V_past, G]
        -- Partition `{c // C_in c < k + 1}` into `{c // C_in c < k}` and `{c // C_in c = t}`.
        let S_all := Finset.univ.filter (fun c : Fin m_in => (C_in c : ℕ) < k + 1)
        let S_lt := Finset.univ.filter (fun c : Fin m_in => (C_in c : ℕ) < k)
        let S_eq := Finset.univ.filter (fun c : Fin m_in => C_in c = t)
        have hdisj : Disjoint S_lt S_eq := by
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          simp only [S_lt, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
          have : (C_in c : ℕ) = k := congrArg Fin.val hc2
          omega
        have hunion : S_lt ∪ S_eq = S_all := by
          ext c
          simp only [S_lt, S_eq, S_all, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.ext_iff, t]
          omega
        have hsum_eq :
            ∑ c : {c : Fin m_in // (C_in c : ℕ) < (t.succ : ℕ)}, V t.succ j c * u c.1 =
            ∑ c ∈ S_all, (if h : (C_in c : ℕ) < (t.succ : ℕ) then V t.succ j ⟨c, h⟩ * u c else 0) := by
          have hSall : S_all = Finset.univ.filter (fun c : Fin m_in => (C_in c : ℕ) < (t.succ : ℕ)) := rfl
          rw [hSall, sum_filter_eq_sum_subtype (fun c : Fin m_in => (C_in c : ℕ) < (t.succ : ℕ))]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs with h'
          · rfl
          · exact absurd c.2 h'
        have hsum_lt :
            ∑ c : {c : Fin m_in // (C_in c : ℕ) < (t.castSucc : ℕ)},
              V t.succ j ⟨c.1, Nat.lt_succ_of_lt c.2⟩ * u c.1 =
            ∑ c ∈ S_lt, (if h : (C_in c : ℕ) < (t.succ : ℕ) then V t.succ j ⟨c, h⟩ * u c else 0) := by
          have hSlt : S_lt = Finset.univ.filter (fun c : Fin m_in => (C_in c : ℕ) < (t.castSucc : ℕ)) := rfl
          rw [hSlt, sum_filter_eq_sum_subtype (fun c : Fin m_in => (C_in c : ℕ) < (t.castSucc : ℕ))]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs with h'
          · rfl
          · exact absurd (Nat.lt_succ_of_lt c.2) h'
        have hsum_t :
            ∑ c : {c : Fin m_in // C_in c = t},
              V t.succ j ⟨c.1, by simp [c.2]⟩ * u c.1 =
            ∑ c ∈ S_eq, (if h : (C_in c : ℕ) < (t.succ : ℕ) then V t.succ j ⟨c, h⟩ * u c else 0) := by
          rw [sum_filter_eq_sum_subtype (fun c : Fin m_in => C_in c = t)]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hlt : (C_in c.1 : ℕ) < (t.succ : ℕ) := by simp [c.2]
          split_ifs
          · rfl
        rw [hsum_eq, ← hunion, Finset.sum_union hdisj, ← hsum_lt, ← hsum_t]
  refine ⟨{
    dim := dim
    dim_zero := hankelRank_zero M C_out C_in
    dim_last := hankelRank_last M C_out C_in
    dim_le := fun k => hankelRank_le_qrank M C_out C_in k
    F := F
    G := G
    H := H
    D := D
    eval_eq := ?_
  }⟩
  intro u r
  let t : Fin T := C_out r
  have hinv_t : stateRecursion dim C_in F G u (t : ℕ) (Nat.le_of_lt t.isLt) =
      V t.castSucc *ᵥ (fun c => u c.1) := hinv u (t : ℕ) (Nat.le_of_lt t.isLt)
  rw [hinv_t]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, H, D]
  -- Rewrite the `H` term using `U t.castSucc * V t.castSucc = B_t`.
  have hH_term :
      ∑ j : Fin (dim t.castSucc),
        U t.castSucc ⟨r, le_rfl⟩ j *
          ∑ c : {c : Fin m_in // (C_in c : ℕ) < (t.castSucc : ℕ)}, V t.castSucc j c * u c.1 =
      ∑ c : {c : Fin m_in // (C_in c : ℕ) < (t : ℕ)}, M r c.1 * u c.1 := by
    calc
      ∑ j : Fin (dim t.castSucc),
          U t.castSucc ⟨r, le_rfl⟩ j *
            ∑ c : {c : Fin m_in // (C_in c : ℕ) < (t.castSucc : ℕ)}, V t.castSucc j c * u c.1
        = ∑ j : Fin (dim t.castSucc),
            ∑ c : {c : Fin m_in // (C_in c : ℕ) < (t.castSucc : ℕ)},
              U t.castSucc ⟨r, le_rfl⟩ j * V t.castSucc j c * u c.1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ c : {c : Fin m_in // (C_in c : ℕ) < (t.castSucc : ℕ)},
            (∑ j : Fin (dim t.castSucc), U t.castSucc ⟨r, le_rfl⟩ j * V t.castSucc j c) * u c.1 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ c : {c : Fin m_in // (C_in c : ℕ) < (t : ℕ)}, M r c.1 * u c.1 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            have h1 := congrFun (congrFun (hUV t.castSucc) ⟨r, le_rfl⟩) c
            simp only [Matrix.mul_apply, hankelBlock] at h1
            rw [h1]
  change ∑ c : Fin m_in, M r c * u c =
    (∑ j : Fin (dim t.castSucc), U t.castSucc ⟨r, le_rfl⟩ j *
      ∑ c : {c : Fin m_in // (C_in c : ℕ) < (t.castSucc : ℕ)}, V t.castSucc j c * u c.1) +
    ∑ c : {c : Fin m_in // C_in c = t}, M r c.1 * u c.1
  rw [hH_term]
  -- Partition `Fin m_in` into `C_in c < t`, `C_in c = t`, and `t < C_in c` (which vanishes by causality).
  let S_le := Finset.univ.filter (fun c : Fin m_in => (C_in c : ℕ) ≤ (t : ℕ))
  let S_lt := Finset.univ.filter (fun c : Fin m_in => (C_in c : ℕ) < (t : ℕ))
  let S_eq := Finset.univ.filter (fun c : Fin m_in => C_in c = t)
  have hdisj : Disjoint S_lt S_eq := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [S_lt, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
    have : (C_in c : ℕ) = (t : ℕ) := congrArg Fin.val hc2
    omega
  have hunion : S_lt ∪ S_eq = S_le := by
    ext c
    simp only [S_lt, S_eq, S_le, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff]
    omega
  have htop : ∑ c : Fin m_in, M r c * u c = ∑ c ∈ S_le, M r c * u c := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
    simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hc
    rw [hcausal r c hc, zero_mul]
  rw [htop, ← hunion, Finset.sum_union hdisj]
  congr 1
  · exact sum_filter_eq_sum_subtype (fun c : Fin m_in => (C_in c : ℕ) < (t : ℕ)) (fun c => M r c * u c)
  · exact sum_filter_eq_sum_subtype (fun c : Fin m_in => C_in c = t) (fun c => M r c * u c)

/-- **Theorem 1 (`thm:realization` — Minimal Realization Equivalence)**:
For every causal MIMO matrix `M`, the minimal causal state-space dimension `s(M)` equals
its Hankel quasiseparable rank `qrank(M)`. -/
theorem theorem1_minimal_realization {T m_out m_in : ℕ}
    {M : Matrix (Fin m_out) (Fin m_in) ℝ}
    {C_out : Fin m_out → Fin T} {C_in : Fin m_in → Fin T}
    (hcausal : IsCausal M C_out C_in) :
    minStateDim M C_out C_in = qrank M C_out C_in := by
  unfold minStateDim
  apply le_antisymm
  · exact Nat.sInf_le (theorem1_upper_bound hcausal)
  · refine le_csInf ⟨qrank M C_out C_in, theorem1_upper_bound hcausal⟩ ?_
    rintro s ⟨R⟩
    exact theorem1_lower_bound R

/-- Rank subadditivity for real matrices: `(A + B).rank ≤ A.rank + B.rank`. -/
lemma matrix_rank_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
      ← Matrix.finrank_range_mulVecLin]
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by simp
    rw [hadd]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin)
    (LinearMap.range B.mulVecLin)
  omega

/-- **Mode-I Rank Subadditivity** (`qrank(L * R) ≤ qrank(L) + qrank(R)`):
splitting the intermediate channels at every cut `k` into past (`C_mid c < k`) and future
(`k ≤ C_mid c`) expresses `(L * R)_{≥k, <k}` as a sum of two products bounded in rank by
`hankelRank L k` and `hankelRank R k`. -/
theorem mode1_qrank_le_add {T m_out m_mid m_in : ℕ}
    {L : Matrix (Fin m_out) (Fin m_mid) ℝ}
    {R : Matrix (Fin m_mid) (Fin m_in) ℝ}
    {C_out : Fin m_out → Fin T} {C_mid : Fin m_mid → Fin T} {C_in : Fin m_in → Fin T} :
    qrank (L * R) C_out C_in ≤ qrank L C_out C_mid + qrank R C_mid C_in := by
  rw [qrank_le_iff]
  intro k
  let L_past : Matrix {r : Fin m_out // (k : ℕ) ≤ (C_out r : ℕ)}
      {c : Fin m_mid // (C_mid c : ℕ) < (k : ℕ)} ℝ := hankelBlock L C_out C_mid k
  let R_past : Matrix {c : Fin m_mid // (C_mid c : ℕ) < (k : ℕ)}
      {j : Fin m_in // (C_in j : ℕ) < (k : ℕ)} ℝ := fun c j => R c.1 j.1
  let L_fut : Matrix {r : Fin m_out // (k : ℕ) ≤ (C_out r : ℕ)}
      {c : Fin m_mid // (k : ℕ) ≤ (C_mid c : ℕ)} ℝ := fun r c => L r.1 c.1
  let R_fut : Matrix {c : Fin m_mid // (k : ℕ) ≤ (C_mid c : ℕ)}
      {j : Fin m_in // (C_in j : ℕ) < (k : ℕ)} ℝ := hankelBlock R C_mid C_in k
  have hsplit : hankelBlock (L * R) C_out C_in k = L_past * R_past + L_fut * R_fut := by
    ext r j
    change (L * R) r.1 j.1 = (L_past * R_past) r j + (L_fut * R_fut) r j
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    let S_lt := Finset.univ.filter (fun c : Fin m_mid => (C_mid c : ℕ) < (k : ℕ))
    let S_ge := Finset.univ.filter (fun c : Fin m_mid => (k : ℕ) ≤ (C_mid c : ℕ))
    have hdisj : Disjoint S_lt S_ge := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [S_lt, S_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      omega
    have hunion : S_lt ∪ S_ge = Finset.univ := by
      ext c
      simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact lt_or_ge _ _
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · exact sum_filter_eq_sum_subtype (fun c : Fin m_mid => (C_mid c : ℕ) < (k : ℕ))
        (fun c => L r.1 c * R c j.1)
    · exact sum_filter_eq_sum_subtype (fun c : Fin m_mid => (k : ℕ) ≤ (C_mid c : ℕ))
        (fun c => L r.1 c * R c j.1)
  have hrank : hankelRank (L * R) C_out C_in k ≤
      hankelRank L C_out C_mid k + hankelRank R C_mid C_in k := by
    unfold hankelRank
    rw [hsplit]
    calc
      (L_past * R_past + L_fut * R_fut).rank
        ≤ (L_past * R_past).rank + (L_fut * R_fut).rank := matrix_rank_add_le _ _
      _ ≤ L_past.rank + R_fut.rank :=
          Nat.add_le_add (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  exact le_trans hrank (Nat.add_le_add (hankelRank_le_qrank _ _ _ k) (hankelRank_le_qrank _ _ _ k))

/-- Product of two causal MIMO matrices is causal. -/
lemma isCausal_mul {T m_out m_mid m_in : ℕ}
    {L : Matrix (Fin m_out) (Fin m_mid) ℝ}
    {R : Matrix (Fin m_mid) (Fin m_in) ℝ}
    {C_out : Fin m_out → Fin T} {C_mid : Fin m_mid → Fin T} {C_in : Fin m_in → Fin T}
    (hL : IsCausal L C_out C_mid) (hR : IsCausal R C_mid C_in) :
    IsCausal (L * R) C_out C_in := by
  intro r j hrj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge (C_out r) (C_mid c) with hlt | hge
  · rw [hL r c hlt, zero_mul]
  · rw [hR c j (lt_of_le_of_lt hge hrj), mul_zero]

/-- The inverse of a causal (lower-triangular) square matrix is automatically causal
(lower-triangular). -/
lemma isCausal_inv_of_isCausal {T : ℕ} {M N : Matrix (Fin T) (Fin T) ℝ}
    (hM : IsCausal M id id) (hMN : M * N = 1) :
    IsCausal N id id := by
  have hstrong : ∀ (i : ℕ) (hi : i < T), ∀ j : Fin T, i < (j : ℕ) → N ⟨i, hi⟩ j = 0 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have hprod_ge : ∀ j : Fin T, i ≤ (j : ℕ) →
          (M * N) ⟨i, hi⟩ j = M ⟨i, hi⟩ ⟨i, hi⟩ * N ⟨i, hi⟩ j := by
        intro j hij
        rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i, hi⟩]
        · intro k _ hki
          rcases lt_or_gt_of_ne (fun h => hki (Fin.ext h)) with hlt | hgt
          · rw [ih k.1 hlt k.isLt j (lt_of_lt_of_le hlt hij), mul_zero]
          · rw [hM ⟨i, hi⟩ k hgt, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hdiag_ne : M ⟨i, hi⟩ ⟨i, hi⟩ ≠ 0 := by
        have h1 : (M * N) ⟨i, hi⟩ ⟨i, hi⟩ = 1 := by simp [hMN]
        rw [hprod_ge ⟨i, hi⟩ le_rfl] at h1
        intro h0
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      intro j hij
      have h0 : (M * N) ⟨i, hi⟩ j = 0 := by
        rw [hMN, Matrix.one_apply_ne]
        intro heq
        have : i = (j : ℕ) := congrArg Fin.val heq
        omega
      rw [hprod_ge j (Nat.le_of_lt hij)] at h0
      exact (mul_eq_zero.mp h0).resolve_left hdiag_ne
  intro i j hij
  exact hstrong i.1 i.isLt j hij

/-- **Causal Inverse Rank Preservation (Theorem 7, Part (3))**:
If a square causal (lower-triangular) matrix `M` has inverse `N` (`M * N = 1` and `N * M = 1`),
then `qrank N id id = qrank M id id`. -/
theorem qrank_inv_eq {T : ℕ} {M N : Matrix (Fin T) (Fin T) ℝ}
    (hM : IsCausal M id id) (hMN : M * N = 1) (hNM : N * M = 1) :
    qrank N id id = qrank M id id := by
  have hN : IsCausal N id id := isCausal_inv_of_isCausal hM hMN
  have hle : ∀ (A B : Matrix (Fin T) (Fin T) ℝ),
      IsCausal A id id → IsCausal B id id → A * B = 1 → B * A = 1 →
      qrank B id id ≤ qrank A id id := by
    intro A B hA hB hAB hBA
    rw [qrank_le_iff]
    intro k
    -- Partition at cut `k`: `B_22 * A_21 + B_21 * A_11 = 0` and `B_22 * A_22 = 1`, `A_11 * B_11 = 1`
    -- imply `B_21 = -(B_22 * A_21 * B_11)`.
    let B22 : Matrix {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)}
        {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)} ℝ :=
      fun r s => B r.1 s.1
    let B11 : Matrix {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)}
        {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)} ℝ :=
      fun r s => B r.1 s.1
    have hblock : hankelBlock B id id k = -(B22 * hankelBlock A id id k * B11) := by
      ext r c
      have hB22A22 : ∀ x y : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
          (∑ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)}, B x.1 s.1 * A s.1 y.1) =
            if x = y then 1 else 0 := by
        intro x y
        have h1 : (B * A) x.1 y.1 = if x.1 = y.1 then 1 else 0 := by rw [hBA, Matrix.one_apply]
        have h2 : (B * A) x.1 y.1 =
            ∑ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)}, B x.1 s.1 * A s.1 y.1 := by
          rw [Matrix.mul_apply]
          let S_ge := Finset.univ.filter (fun s : Fin T => (k : ℕ) ≤ ((id : Fin T → Fin T) s : ℕ))
          calc
            ∑ s : Fin T, B x.1 s * A s y.1 = ∑ s ∈ S_ge, B x.1 s * A s y.1 := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
              simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hs
              have hlt : s < y.1 := Fin.lt_def.mpr (lt_of_lt_of_le (by simpa using hs) (by simpa using y.2))
              rw [hA s y.1 hlt, mul_zero]
            _ = ∑ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)}, B x.1 s.1 * A s.1 y.1 :=
              sum_filter_eq_sum_subtype _ _
        rw [← h2, h1]
        by_cases hxy : x = y
        · simp [hxy]
        · have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
          simp [hxy, hne]
      have hA_off : ∀ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
          (∑ t : {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)}, A s.1 t.1 * B t.1 c.1) +
          (∑ t : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)}, A s.1 t.1 * B t.1 c.1) = 0 := by
        intro s
        have h0 : (A * B) s.1 c.1 = 0 := by
          rw [hAB, Matrix.one_apply_ne]
          intro heq
          have h1 : (s.1 : ℕ) = (c.1 : ℕ) := congrArg Fin.val heq
          have hs := s.2
          have hc := c.2
          dsimp at hs hc
          omega
        rw [← h0, Matrix.mul_apply]
        let S_lt := Finset.univ.filter (fun t : Fin T => ((id : Fin T → Fin T) t : ℕ) < (k : ℕ))
        let S_ge := Finset.univ.filter (fun t : Fin T => (k : ℕ) ≤ ((id : Fin T → Fin T) t : ℕ))
        have hdisj : Disjoint S_lt S_ge := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          simp only [S_lt, S_ge, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
          dsimp at ht1 ht2
          omega
        have hunion : S_lt ∪ S_ge = Finset.univ := by
          ext t
          simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact lt_or_ge _ _
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · exact (sum_filter_eq_sum_subtype
            (fun t : Fin T => ((id : Fin T → Fin T) t : ℕ) < (k : ℕ))
            (fun t => A s.1 t * B t c.1)).symm
        · exact (sum_filter_eq_sum_subtype
            (fun t : Fin T => (k : ℕ) ≤ ((id : Fin T → Fin T) t : ℕ))
            (fun t => A s.1 t * B t c.1)).symm
      have hsum0 :
          ∑ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)}, B r.1 s.1 *
            ((∑ t : {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)}, A s.1 t.1 * B t.1 c.1) +
             (∑ t : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)}, A s.1 t.1 * B t.1 c.1)) = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [hA_off s, mul_zero]
      simp_rw [mul_add, Finset.sum_add_distrib] at hsum0
      have hterm2 :
          ∑ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
            B r.1 s.1 * ∑ t : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)}, A s.1 t.1 * B t.1 c.1 =
          B r.1 c.1 := by
        calc
          ∑ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
              B r.1 s.1 * ∑ t : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)}, A s.1 t.1 * B t.1 c.1
            = ∑ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
              ∑ t : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
                B r.1 s.1 * A s.1 t.1 * B t.1 c.1 := by
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by ring
          _ = ∑ t : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
              (∑ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
                B r.1 s.1 * A s.1 t.1) * B t.1 c.1 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ t : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
              (if r = t then (1 : ℝ) else 0) * B t.1 c.1 := by
                refine Finset.sum_congr rfl fun t _ => by rw [hB22A22 r t]
          _ = B r.1 c.1 := by simp
      have hterm1 :
          ∑ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
            B r.1 s.1 * ∑ t : {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)}, A s.1 t.1 * B t.1 c.1 =
          (B22 * hankelBlock A id id k * B11) r c := by
        calc
          ∑ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
              B r.1 s.1 * ∑ t : {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)}, A s.1 t.1 * B t.1 c.1
            = ∑ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
              ∑ t : {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)},
                B r.1 s.1 * A s.1 t.1 * B t.1 c.1 := by
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by ring
          _ = ∑ t : {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)},
              (∑ s : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
                B r.1 s.1 * A s.1 t.1) * B t.1 c.1 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
          _ = (B22 * hankelBlock A id id k * B11) r c := by
                rw [Matrix.mul_apply]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Matrix.mul_apply]
                rfl
      rw [hterm1, hterm2] at hsum0
      simp only [hankelBlock, Matrix.neg_apply]
      linarith
    have hrank : hankelRank B id id k ≤ hankelRank A id id k := by
      unfold hankelRank
      rw [hblock]
      have hneg : (-(B22 * hankelBlock A id id k * B11)).rank ≤
          (B22 * hankelBlock A id id k * B11).rank := by
        rw [show -(B22 * hankelBlock A id id k * B11) =
            (-1 : Matrix _ _ ℝ) * (B22 * hankelBlock A id id k * B11) by simp]
        exact Matrix.rank_mul_le_right _ _
      calc
        (-(B22 * hankelBlock A id id k * B11)).rank
          ≤ (B22 * hankelBlock A id id k * B11).rank := hneg
        _ ≤ (B22 * hankelBlock A id id k).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (hankelBlock A id id k).rank := Matrix.rank_mul_le_right _ _
    exact le_trans hrank (hankelRank_le_qrank A id id k)
  exact le_antisymm (hle M N hM hN hMN hNM) (hle N M hN hM hNM hMN)

/-- **Mode-I Minimal-State Subadditivity**: for causal MIMO matrices `L` and `R`,
`s(L * R) ≤ s(L) + s(R)`. -/
theorem mode1_minStateDim_le_add {T m_out m_mid m_in : ℕ}
    {L : Matrix (Fin m_out) (Fin m_mid) ℝ}
    {R : Matrix (Fin m_mid) (Fin m_in) ℝ}
    {C_out : Fin m_out → Fin T} {C_mid : Fin m_mid → Fin T} {C_in : Fin m_in → Fin T}
    (hL : IsCausal L C_out C_mid) (hR : IsCausal R C_mid C_in) :
    minStateDim (L * R) C_out C_in ≤ minStateDim L C_out C_mid + minStateDim R C_mid C_in := by
  rw [theorem1_minimal_realization (isCausal_mul hL hR),
      theorem1_minimal_realization hL, theorem1_minimal_realization hR]
  exact mode1_qrank_le_add

/-- **Causal Inverse Minimal-State Preservation**: for a square invertible causal matrix `M`,
`s(M⁻¹) = s(M)`. -/
theorem minStateDim_inv_eq {T : ℕ} {M N : Matrix (Fin T) (Fin T) ℝ}
    (hM : IsCausal M id id) (hMN : M * N = 1) (hNM : N * M = 1) :
    minStateDim N id id = minStateDim M id id := by
  rw [theorem1_minimal_realization (isCausal_inv_of_isCausal hM hMN),
      theorem1_minimal_realization hM]
  exact qrank_inv_eq hM hMN hNM

/-- Mode-II `s`-state `ℓ_∞` factorization optimum:
`γ₂^{(s)}(A) := inf { ℰ_∞(L, R) | L * R = A, L causal, s(L) ≤ s }`. -/
noncomputable def gamma2State {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  sInf {c : ℝ | ∃ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (C_in : Fin m → Fin T), L * R = A ∧ IsCausal L id C_in ∧ minStateDim L id C_in ≤ s ∧
    c = costInf L R}

/-- Mode-II `s`-state Frobenius factorization optimum:
`γ_F^{(s)}(A) := inf { ℰ_F(L, R) | L * R = A, L causal, s(L) ≤ s }`. -/
noncomputable def gammaFState {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  sInf {c : ℝ | ∃ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (C_in : Fin m → Fin T), L * R = A ∧ IsCausal L id C_in ∧ minStateDim L id C_in ≤ s ∧
    c = costFrob L R}

lemma isCausal_one {T : ℕ} : IsCausal (1 : Matrix (Fin T) (Fin T) ℝ) id id :=
  fun _ _ hij => Matrix.one_apply_ne (ne_of_lt hij)

lemma qrank_one {T : ℕ} : qrank (1 : Matrix (Fin T) (Fin T) ℝ) id id = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [qrank_le_iff]
  intro k
  unfold hankelRank
  have hzero : hankelBlock (1 : Matrix (Fin T) (Fin T) ℝ) id id k = 0 := by
    ext r c
    have hr : (k : ℕ) ≤ (r.1 : ℕ) := r.2
    have hc : (c.1 : ℕ) < (k : ℕ) := c.2
    simp only [hankelBlock, Matrix.zero_apply]
    exact Matrix.one_apply_ne (fun h => by have := congrArg Fin.val h; omega)
  rw [hzero, Matrix.rank_zero]

lemma minStateDim_one {T : ℕ} : minStateDim (1 : Matrix (Fin T) (Fin T) ℝ) id id = 0 := by
  rw [theorem1_minimal_realization isCausal_one, qrank_one]

lemma gamma2State_bddBelow {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ) :
    BddBelow {c : ℝ | ∃ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
      (C_in : Fin m → Fin T), L * R = A ∧ IsCausal L id C_in ∧ minStateDim L id C_in ≤ s ∧
      c = costInf L R} :=
  ⟨0, by rintro _ ⟨_, L, R, _, _, _, _, rfl⟩; exact costInf_nonneg L R⟩

lemma gamma2State_nonempty {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ) :
    {c : ℝ | ∃ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
      (C_in : Fin m → Fin T), L * R = A ∧ IsCausal L id C_in ∧ minStateDim L id C_in ≤ s ∧
      c = costInf L R}.Nonempty :=
  ⟨costInf (1 : Matrix (Fin T) (Fin T) ℝ) A, T, 1, A, id, Matrix.one_mul A, isCausal_one,
    by rw [minStateDim_one]; exact Nat.zero_le s, rfl⟩

lemma gammaFState_bddBelow {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ) :
    BddBelow {c : ℝ | ∃ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
      (C_in : Fin m → Fin T), L * R = A ∧ IsCausal L id C_in ∧ minStateDim L id C_in ≤ s ∧
      c = costFrob L R} :=
  ⟨0, by rintro _ ⟨_, L, R, _, _, _, _, rfl⟩; exact costFrob_nonneg L R⟩

lemma gammaFState_nonempty {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ) :
    {c : ℝ | ∃ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
      (C_in : Fin m → Fin T), L * R = A ∧ IsCausal L id C_in ∧ minStateDim L id C_in ≤ s ∧
      c = costFrob L R}.Nonempty :=
  ⟨costFrob (1 : Matrix (Fin T) (Fin T) ℝ) A, T, 1, A, id, Matrix.one_mul A, isCausal_one,
    by rw [minStateDim_one]; exact Nat.zero_le s, rfl⟩

lemma gamma2State_le_costInf {T m : ℕ} {s : ℕ} {A : Matrix (Fin T) (Fin T) ℝ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (C_in : Fin m → Fin T)
    (hLR : L * R = A) (hL : IsCausal L id C_in) (hs : minStateDim L id C_in ≤ s) :
    gamma2State s A ≤ costInf L R :=
  csInf_le (gamma2State_bddBelow s A) ⟨m, L, R, C_in, hLR, hL, hs, rfl⟩

lemma le_gamma2State {T : ℕ} {s : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} {c : ℝ}
    (h : ∀ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
      (C_in : Fin m → Fin T), L * R = A → IsCausal L id C_in → qrank L id C_in ≤ s →
      c ≤ costInf L R) :
    c ≤ gamma2State s A :=
  le_csInf (gamma2State_nonempty s A) (by
    rintro _ ⟨m, L, R, C_in, hLR, hL, hs, rfl⟩
    rw [theorem1_minimal_realization hL] at hs
    exact h m L R C_in hLR hL hs)

lemma gammaFState_le_costFrob {T m : ℕ} {s : ℕ} {A : Matrix (Fin T) (Fin T) ℝ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (C_in : Fin m → Fin T)
    (hLR : L * R = A) (hL : IsCausal L id C_in) (hs : minStateDim L id C_in ≤ s) :
    gammaFState s A ≤ costFrob L R :=
  csInf_le (gammaFState_bddBelow s A) ⟨m, L, R, C_in, hLR, hL, hs, rfl⟩

lemma le_gammaFState {T : ℕ} {s : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} {c : ℝ}
    (h : ∀ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
      (C_in : Fin m → Fin T), L * R = A → IsCausal L id C_in → qrank L id C_in ≤ s →
      c ≤ costFrob L R) :
    c ≤ gammaFState s A :=
  le_csInf (gammaFState_nonempty s A) (by
    rintro _ ⟨m, L, R, C_in, hLR, hL, hs, rfl⟩
    rw [theorem1_minimal_realization hL] at hs
    exact h m L R C_in hLR hL hs)

lemma gamma2_le_gamma2State {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ) :
    gamma2 A ≤ gamma2State s A :=
  le_gamma2State fun _ L R _ hLR _ _ => gamma2_le_costInf L R hLR

lemma gammaF_le_gammaFState {T : ℕ} (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ) :
    gammaF A ≤ gammaFState s A :=
  le_gammaFState fun _ L R _ hLR _ _ => gammaF_le_costFrob L R hLR

lemma gammaFState_le_gamma2State {T : ℕ} (hT : 0 < T) (s : ℕ) (A : Matrix (Fin T) (Fin T) ℝ) :
    gammaFState s A ≤ gamma2State s A :=
  le_gamma2State fun _ L R C_in hLR hL hs => by
    rw [← theorem1_minimal_realization hL] at hs
    exact (gammaFState_le_costFrob L R C_in hLR hL hs).trans (costFrob_le_costInf hT L R)

end Theorem1

/-! ### Section 3: Singular Values, Projection Tail Bounds, Theorem 2 (`thm:block-hankel`), & Theorem 3 (`thm:separation-toeplitz`) -/

section Theorem2And3

/-- Singular values of a real matrix `M : Matrix m n ℝ`, indexed in non-increasing order
by `Fin (Fintype.card m)`, defined as `σ_k(M) = √(λ_k(M Mᵀ))` via Mathlib's spectral theorem. -/
noncomputable def singularValues {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℝ) (k : Fin (Fintype.card m)) : ℝ :=
  Real.sqrt ((Matrix.posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues₀ k)

/-- Tail sum of singular values `∑_{k ≥ s} σ_k(M)`. -/
noncomputable def tailSingularSum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℝ) (s : ℕ) : ℝ :=
  ∑ k : Fin (Fintype.card m), if s ≤ (k : ℕ) then singularValues M k else 0

/-- Tail sum of squared singular values `∑_{k ≥ s} σ_k(M)²`. -/
noncomputable def tailSingularSqSum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℝ) (s : ℕ) : ℝ :=
  ∑ k : Fin (Fintype.card m), if s ≤ (k : ℕ) then (singularValues M k) ^ 2 else 0

lemma singularValues_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℝ) (k : Fin (Fintype.card m)) :
    0 ≤ singularValues M k :=
  Real.sqrt_nonneg _

lemma singularValues_antitone {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℝ) :
    Antitone (singularValues M) :=
  fun _ _ h => Real.sqrt_le_sqrt
    ((Matrix.posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues₀_antitone h)

lemma singularValues_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℝ) (k : Fin (Fintype.card m)) :
    (singularValues M k) ^ 2 =
      (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues₀ k := by
  unfold singularValues
  have hpsd := Matrix.posSemidef_self_mul_conjTranspose M
  have hnn : 0 ≤ hpsd.isHermitian.eigenvalues₀ k := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
    have h1 := hpsd.eigenvalues_nonneg (e k)
    simpa [Matrix.IsHermitian.eigenvalues, e] using h1
  exact Real.sq_sqrt hnn

/-- Elementary Ky Fan / Abel majorization lemma: if `α : Fin N → ℝ` is antitone and nonnegative,
and weights `d : Fin N → ℝ` satisfy `0 ≤ d k ≤ 1` with `∑ k, (1 - d k) ≤ s`, then
`∑_{k ≥ s} α k ≤ ∑ k, α k * d k`. -/
lemma sum_antitone_weighted_ge_tail {N : ℕ} (α d : Fin N → ℝ) (s : ℕ)
    (hα_anti : Antitone α) (hα_nn : ∀ k, 0 ≤ α k)
    (hd0 : ∀ k, 0 ≤ d k) (hd1 : ∀ k, d k ≤ 1)
    (hsum : ∑ k : Fin N, (1 - d k) ≤ (s : ℝ)) :
    (∑ k : Fin N, if s ≤ (k : ℕ) then α k else 0) ≤ ∑ k : Fin N, α k * d k := by
  by_cases hs : s < N
  · let ks : Fin N := ⟨s, hs⟩
    have hdiff :
        (∑ k : Fin N, α k * (1 - d k)) - (∑ k : Fin N, if (k : ℕ) < s then α k else 0) ≤ 0 := by
      have hrewrite :
          (∑ k : Fin N, α k * (1 - d k)) - (∑ k : Fin N, if (k : ℕ) < s then α k else 0) =
            ∑ k : Fin N, (if (k : ℕ) < s then -α k * d k else α k * (1 - d k)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      rw [hrewrite]
      calc
        ∑ k : Fin N, (if (k : ℕ) < s then -α k * d k else α k * (1 - d k))
          ≤ ∑ k : Fin N, (if (k : ℕ) < s then -α ks * d k else α ks * (1 - d k)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            split_ifs with hlt
            · have hge : α ks ≤ α k := hα_anti (Fin.le_def.mpr (Nat.le_of_lt hlt))
              nlinarith [hd0 k]
            · have hle : α k ≤ α ks := hα_anti (Fin.le_def.mpr (not_lt.mp hlt))
              nlinarith [hd1 k]
        _ = α ks * ((∑ k : Fin N, (1 - d k)) - (∑ k : Fin N, if (k : ℕ) < s then (1 : ℝ) else 0)) := by
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> ring
        _ = α ks * ((∑ k : Fin N, (1 - d k)) - (s : ℝ)) := by
            congr 2
            have hcard : (Finset.univ.filter (fun k : Fin N => (k : ℕ) < s)).card = s := by
              rw [show Finset.univ.filter (fun k : Fin N => (k : ℕ) < s) =
                  Finset.image (fun j : Fin s => Fin.castLE (Nat.le_of_lt hs) j) Finset.univ by
                ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro hk; exact ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
                · rintro ⟨j, rfl⟩; exact j.isLt]
              rw [Finset.card_image_of_injective _ (Fin.castLE_injective _)]
              simp
            rw [Finset.sum_boole, hcard]
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hα_nn ks) (by linarith)
    have htot :
        (∑ k : Fin N, if s ≤ (k : ℕ) then α k else 0) +
        (∑ k : Fin N, if (k : ℕ) < s then α k else 0) = ∑ k : Fin N, α k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : (k : ℕ) < s
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    have hsplit : (∑ k : Fin N, α k * d k) + (∑ k : Fin N, α k * (1 - d k)) = ∑ k : Fin N, α k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  · have hzero : (∑ k : Fin N, if s ≤ (k : ℕ) then α k else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ¬ s ≤ (k : ℕ) := by omega
      simp [this]
    rw [hzero]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hα_nn k) (hd0 k)

/-- Existence of an orthogonal projection matrix `P = 1 - Q Qᵀ` annihilating `E` (`P * E = 0`)
with `Q` having `E.rank` orthonormal columns (`Qᵀ * Q = 1`). -/
lemma exists_orthProj_annihilator {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (E : Matrix m n ℝ) :
    ∃ (Q : Matrix m (Fin E.rank) ℝ),
      Qᵀ * Q = 1 ∧ (1 - Q * Qᵀ) * E = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ m) :=
    Submodule.map (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap (LinearMap.range E.mulVecLin)
  have hdim : Module.finrank ℝ W = E.rank := by
    rw [LinearEquiv.finrank_map_eq, Matrix.finrank_range_mulVecLin]
  let bW : OrthonormalBasis (Fin E.rank) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (Fintype.equivOfCardEq (by simp [hdim]))
  let Q : Matrix m (Fin E.rank) ℝ := fun i a => (bW a : EuclideanSpace ℝ m) i
  have hQTQ : Qᵀ * Q = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have horth := bW.orthonormal
    have hinner : @inner ℝ (EuclideanSpace ℝ m) _ (bW a : EuclideanSpace ℝ m) (bW b : EuclideanSpace ℝ m) =
        if a = b then 1 else 0 := by
      simpa [Submodule.coe_inner] using (orthonormal_iff_ite.mp horth a b)
    have hsum : @inner ℝ (EuclideanSpace ℝ m) _ (bW a : EuclideanSpace ℝ m) (bW b : EuclideanSpace ℝ m) =
        ∑ i : m, Qᵀ a i * Q i b := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Q]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact hsum.symm.trans hinner
  have hPE : (1 - Q * Qᵀ) * E = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero]
    ext i j
    -- Column `j` of `E` belongs to `W`.
    let colE : EuclideanSpace ℝ m := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm (fun i' => E i' j)
    have hmem : colE ∈ W := by
      refine ⟨fun i' => E i' j, ?_, rfl⟩
      classical
      refine ⟨Pi.single j 1, ?_⟩
      funext i'
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hrep := bW.sum_repr' ⟨colE, hmem⟩
    have hcoe := congrArg (fun (w : W) => (w : EuclideanSpace ℝ m) i) hrep
    -- Compute the `i`-th coordinate of `∑ a, ⟪bW a, colE⟫ • bW a`.
    have hlhs : ((∑ a : Fin E.rank, @inner ℝ W _ (bW a) ⟨colE, hmem⟩ • bW a : W) :
        EuclideanSpace ℝ m) i = ((Q * Qᵀ) * E) i j := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have h1 : ((∑ a : Fin E.rank, @inner ℝ W _ (bW a) ⟨colE, hmem⟩ • bW a : W) :
          EuclideanSpace ℝ m) i =
          ∑ a : Fin E.rank, (@inner ℝ W _ (bW a) ⟨colE, hmem⟩) * Q i a := by
        rw [Submodule.coe_sum]
        have hsum_apply : ∀ (f : Fin E.rank → EuclideanSpace ℝ m),
            (∑ a : Fin E.rank, f a) i = ∑ a : Fin E.rank, f a i := by
          intro f
          induction (Finset.univ : Finset (Fin E.rank)) using Finset.cons_induction with
          | empty => simp
          | cons a s ha _ => simp
        rw [hsum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rfl
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner : @inner ℝ W _ (bW a) ⟨colE, hmem⟩ = (Qᵀ * E) a j := by
        rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
        simp only [dotProduct, star_trivial, Q, colE]
        refine Finset.sum_congr rfl fun i' _ => mul_comm _ _
      rw [hinner, mul_comm]
    exact (hlhs.symm.trans hcoe).symm
  exact ⟨Q, hQTQ, hPE⟩

/-- **Core Projection Tail Theorem (Eckart–Young Frobenius + Nuclear-Norm Dual Witness)**:
For any `M, E : Matrix m n ℝ` with `E.rank ≤ s`:
1. `tailSingularSqSum M s ≤ frobNormSq (M - E)` (Eckart–Young Frobenius lower bound),
2. There exists `W : Matrix m n ℝ` with `OpNormLe W 1`, `frobInner E W = 0`, and
   `tailSingularSum M s ≤ frobInner M W`. -/
theorem projection_tail_bounds {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M E : Matrix m n ℝ) {s : ℕ} (hE : E.rank ≤ s) :
    tailSingularSqSum M s ≤ frobNormSq (M - E) ∧
    ∃ W : Matrix m n ℝ, OpNormLe W 1 ∧ frobInner E W = 0 ∧ tailSingularSum M s ≤ frobInner M W := by
  classical
  -- Step 1: Spectral basis of `M * Mᵀ` in non-increasing order of singular values.
  have hpsd := Matrix.posSemidef_self_mul_conjTranspose M
  have hH : (M * Mᵀ).IsHermitian := hpsd.isHermitian
  let N := Fintype.card m
  let eCard : Fin N ≃ m := Fintype.equivOfCardEq (Fintype.card_fin N)
  let u : Fin N → (m → ℝ) := fun k => ⇑(hH.eigenvectorBasis (eCard k))
  let σ : Fin N → ℝ := singularValues M
  have hσ_nn : ∀ k, 0 ≤ σ k := singularValues_nonneg M
  have hσ_anti : Antitone σ := singularValues_antitone M
  have hu_eig : ∀ k, (M * Mᵀ) *ᵥ u k = (σ k ^ 2) • u k := by
    intro k
    have h1 := hH.mulVec_eigenvectorBasis (eCard k)
    have hval : hH.eigenvalues (eCard k) = σ k ^ 2 := by
      rw [singularValues_sq M k]
      simp [Matrix.IsHermitian.eigenvalues, eCard]
    simpa [u, hval] using h1
  have hu_orth : ∀ k l : Fin N, u k ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k l
    have h1 : @inner ℝ (EuclideanSpace ℝ m) _ (hH.eigenvectorBasis (eCard k))
        (hH.eigenvectorBasis (eCard l)) = if eCard k = eCard l then 1 else 0 :=
      orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal _ _
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    have h2 : (if eCard k = eCard l then (1 : ℝ) else 0) = if k = l then 1 else 0 := by
      by_cases hkl : k = l <;> simp [hkl]
    simpa [u, dotProduct, mul_comm, h2] using h1
  have hu_parseval : ∀ z : m → ℝ, ∑ k : Fin N, (z ⬝ᵥ u k) ^ 2 = ∑ i : m, (z i) ^ 2 := by
    intro z
    let zE : EuclideanSpace ℝ m := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm z
    have hnorm := hH.eigenvectorBasis.sum_sq_norm_inner_right zE
    have hrhs : ‖zE‖ ^ 2 = ∑ i : m, (z i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [zE]
    have hlhs : ∑ x : m, ‖@inner ℝ (EuclideanSpace ℝ m) _ (hH.eigenvectorBasis x) zE‖ ^ 2 =
        ∑ k : Fin N, (z ⬝ᵥ u k) ^ 2 := by
      symm
      refine Fintype.sum_equiv eCard (fun k => (z ⬝ᵥ u k) ^ 2)
        (fun x => ‖@inner ℝ (EuclideanSpace ℝ m) _ (hH.eigenvectorBasis x) zE‖ ^ 2) fun k => ?_
      rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [u, zE, dotProduct, star_trivial]
      congr 1
    linarith
  -- Right singular vectors `v k = σ_k⁻¹ • (Mᵀ *ᵥ u k)` (or 0 if `σ_k = 0`).
  let v : Fin N → (n → ℝ) := fun k => if σ k = 0 then 0 else (σ k)⁻¹ • (Mᵀ *ᵥ u k)
  have hMTu_norm : ∀ k, (Mᵀ *ᵥ u k) ⬝ᵥ (Mᵀ *ᵥ u k) = σ k ^ 2 := by
    intro k
    calc
      (Mᵀ *ᵥ u k) ⬝ᵥ (Mᵀ *ᵥ u k) = (Mᵀ *ᵥ u k) ᵥ* Mᵀ ⬝ᵥ u k := Matrix.dotProduct_mulVec _ _ _
      _ = (M *ᵥ (Mᵀ *ᵥ u k)) ⬝ᵥ u k := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = u k ⬝ᵥ ((M * Mᵀ) *ᵥ u k) := by rw [dotProduct_comm, Matrix.mulVec_mulVec]
      _ = u k ⬝ᵥ ((σ k ^ 2) • u k) := by rw [hu_eig k]
      _ = σ k ^ 2 * (u k ⬝ᵥ u k) := by simp [dotProduct_smul]
      _ = σ k ^ 2 := by simp [hu_orth k k]
  have hMTu_eq : ∀ k, Mᵀ *ᵥ u k = σ k • v k := by
    intro k
    by_cases h0 : σ k = 0
    · simp only [v, h0, ↓reduceIte, zero_smul]
      funext j
      have hsum : ∑ j' : n, (Mᵀ *ᵥ u k) j' ^ 2 = 0 := by
        simpa [dotProduct, sq, h0] using hMTu_norm k
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum j
        (Finset.mem_univ j))
    · simp [v, h0, smul_smul]
  have hMv_eq : ∀ k, M *ᵥ v k = σ k • u k := by
    intro k
    by_cases h0 : σ k = 0
    · simp [v, h0]
    · simp only [v, h0, ↓reduceIte, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hu_eig k, smul_smul]
      congr 1
      field_simp [h0]
  have hv_orth : ∀ k l : Fin N, v k ⬝ᵥ v l = if k = l ∧ σ k ≠ 0 then 1 else 0 := by
    intro k l
    by_cases hk : σ k = 0
    · simp [v, hk]
    · by_cases hl : σ l = 0
      · by_cases hkl : k = l
        · subst hkl; exact absurd hl hk
        · simp [v, hl, hkl]
      · simp only [v, hk, hl, ↓reduceIte, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hdot : (Mᵀ *ᵥ u k) ⬝ᵥ (Mᵀ *ᵥ u l) = σ l ^ 2 * (u k ⬝ᵥ u l) := by
          calc
            (Mᵀ *ᵥ u k) ⬝ᵥ (Mᵀ *ᵥ u l) = (Mᵀ *ᵥ u k) ᵥ* Mᵀ ⬝ᵥ u l := Matrix.dotProduct_mulVec _ _ _
            _ = (M *ᵥ (Mᵀ *ᵥ u k)) ⬝ᵥ u l := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
            _ = ((M * Mᵀ) *ᵥ u k) ⬝ᵥ u l := by rw [Matrix.mulVec_mulVec]
            _ = ((σ k ^ 2) • u k) ⬝ᵥ u l := by rw [hu_eig k]
            _ = σ k ^ 2 * (u k ⬝ᵥ u l) := by simp [smul_dotProduct]
            _ = σ l ^ 2 * (u k ⬝ᵥ u l) := by
                rw [hu_orth k l]; split_ifs with hkl
                · subst hkl; rfl
                · simp
        rw [hdot, hu_orth k l]
        by_cases hkl : k = l
        · subst hkl; simp only [↓reduceIte, hk, ne_eq, not_false_eq_true, and_self, mul_one]
          field_simp [hk]
        · simp [hkl]
  have hv_bessel : ∀ x : n → ℝ, ∑ k : Fin N, (v k ⬝ᵥ x) ^ 2 ≤ ∑ j : n, (x j) ^ 2 := by
    intro x
    let proj : n → ℝ := fun j => ∑ k : Fin N, (v k ⬝ᵥ x) * v k j
    have hnn : 0 ≤ ∑ j : n, (x j - proj j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hproj_sq : ∑ j : n, (proj j) ^ 2 = ∑ k : Fin N, (v k ⬝ᵥ x) ^ 2 := by
      calc
        ∑ j : n, (proj j) ^ 2 = ∑ j : n, (∑ k : Fin N, (v k ⬝ᵥ x) * v k j) *
            (∑ l : Fin N, (v l ⬝ᵥ x) * v l j) := by simp [proj, sq]
        _ = ∑ k : Fin N, ∑ l : Fin N, (v k ⬝ᵥ x) * (v l ⬝ᵥ x) * (v k ⬝ᵥ v l) := by
            have h1 : ∀ j : n, (∑ k : Fin N, (v k ⬝ᵥ x) * v k j) *
                (∑ l : Fin N, (v l ⬝ᵥ x) * v l j) =
                ∑ k : Fin N, ∑ l : Fin N, ((v k ⬝ᵥ x) * (v l ⬝ᵥ x)) * (v k j * v l j) := by
              intro j
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.mul_sum]
            rfl
        _ = ∑ k : Fin N, (v k ⬝ᵥ x) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · rw [hv_orth k k]
              by_cases h0 : σ k = 0
              · simp [v, h0]
              · simp [h0, sq]
            · intro l _ hlk; rw [hv_orth k l, ite_eq_right_iff.mpr (fun h => absurd h.1.symm hlk), mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ k) hmem
    have hcross : ∑ j : n, x j * proj j = ∑ k : Fin N, (v k ⬝ᵥ x) ^ 2 := by
      calc
        ∑ j : n, x j * proj j = ∑ j : n, ∑ k : Fin N, (v k ⬝ᵥ x) * (v k j * x j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [proj, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin N, (v k ⬝ᵥ x) * (v k ⬝ᵥ x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by simp [dotProduct, Finset.mul_sum]
        _ = ∑ k : Fin N, (v k ⬝ᵥ x) ^ 2 := by simp [sq]
    have hexpand : ∑ j : n, (x j - proj j) ^ 2 =
        (∑ j : n, (x j) ^ 2) - 2 * (∑ j : n, x j * proj j) + ∑ j : n, (proj j) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- Step 2: Orthogonal projection `P = 1 - Q Qᵀ` annihilating `E`.
  obtain ⟨Q, hQTQ, hPE⟩ := exists_orthProj_annihilator E
  let P : Matrix m m ℝ := 1 - Q * Qᵀ
  have hPsym : Pᵀ = P := by
    simp [P, Matrix.transpose_sub, Matrix.transpose_mul]
  have hPidem : P * P = P := by
    calc
      P * P = (1 - Q * Qᵀ) * (1 - Q * Qᵀ) := rfl
      _ = 1 - Q * Qᵀ - Q * Qᵀ + (Q * Qᵀ) * (Q * Qᵀ) := by noncomm_ring
      _ = 1 - Q * Qᵀ - Q * Qᵀ + Q * (Qᵀ * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 - Q * Qᵀ := by rw [hQTQ, Matrix.mul_one]; abel
  have hP_norm : ∀ z : m → ℝ, ∑ i : m, (P *ᵥ z) i ^ 2 =
      (∑ i : m, (z i) ^ 2) - ∑ a : Fin E.rank, (Qᵀ *ᵥ z) a ^ 2 := by
    intro z
    have h1 : (P *ᵥ z) ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (P *ᵥ z) := by
      calc
        (P *ᵥ z) ⬝ᵥ (P *ᵥ z) = (P *ᵥ z) ᵥ* P ⬝ᵥ z := Matrix.dotProduct_mulVec _ _ _
        _ = (Pᵀ *ᵥ (P *ᵥ z)) ⬝ᵥ z := by rw [← Matrix.mulVec_transpose]
        _ = z ⬝ᵥ ((P * P) *ᵥ z) := by rw [hPsym, dotProduct_comm, Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ (P *ᵥ z) := by rw [hPidem]
    have h2 : z ⬝ᵥ (P *ᵥ z) = (z ⬝ᵥ z) - (Qᵀ *ᵥ z) ⬝ᵥ (Qᵀ *ᵥ z) := by
      calc
        z ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (z - (Q * Qᵀ) *ᵥ z) := by simp [P, Matrix.sub_mulVec]
        _ = z ⬝ᵥ z - z ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ z)) := by rw [dotProduct_sub, Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ z - (Qᵀ *ᵥ z) ⬝ᵥ (Qᵀ *ᵥ z) := by
            congr 1
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simpa [dotProduct, sq] using h1.trans h2
  have hP_contr : ∀ z : m → ℝ, ∑ i : m, (P *ᵥ z) i ^ 2 ≤ ∑ i : m, (z i) ^ 2 := by
    intro z
    rw [hP_norm z]
    linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg ((Qᵀ *ᵥ z) a)]
  -- Projection weights `d k = ‖P *ᵥ u k‖₂²`.
  let d : Fin N → ℝ := fun k => ∑ i : m, (P *ᵥ u k) i ^ 2
  have hd0 : ∀ k, 0 ≤ d k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd1 : ∀ k, d k ≤ 1 := by
    intro k
    have hle := hP_contr (u k)
    have hu1 : ∑ i : m, (u k i) ^ 2 = 1 := by simpa [dotProduct, sq] using hu_orth k k
    linarith
  have hd_sum : ∑ k : Fin N, (1 - d k) ≤ (s : ℝ) := by
    have heq : ∑ k : Fin N, (1 - d k) = (E.rank : ℝ) := by
      have hterm : ∀ k : Fin N, 1 - d k = ∑ a : Fin E.rank, (Qᵀ *ᵥ u k) a ^ 2 := by
        intro k
        have hu1 : ∑ i : m, (u k i) ^ 2 = 1 := by simpa [dotProduct, sq] using hu_orth k k
        have hpn := hP_norm (u k)
        dsimp [d]
        linarith
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hcol : ∀ a : Fin E.rank, ∑ k : Fin N, (Qᵀ *ᵥ u k) a ^ 2 = 1 := by
        intro a
        have h1 : ∀ k, (Qᵀ *ᵥ u k) a = (fun i => Q i a) ⬝ᵥ u k := by
          intro k; simp [Matrix.mulVec, dotProduct]
        simp_rw [h1]
        rw [hu_parseval (fun i => Q i a)]
        have hqa := congrFun (congrFun hQTQ a) a
        simpa [Matrix.mul_apply, sq] using hqa
      simp [hcol]
    rw [heq]
    exact Nat.cast_le.mpr hE
  -- Step 3: Eckart–Young Frobenius lower bound.
  have hEY : tailSingularSqSum M s ≤ frobNormSq (M - E) := by
    have h1 : tailSingularSqSum M s ≤ ∑ k : Fin N, (σ k ^ 2) * d k :=
      sum_antitone_weighted_ge_tail (fun k => σ k ^ 2) d s
        (fun a b hab => pow_le_pow_left₀ (hσ_nn b) (hσ_anti hab) 2)
        (fun k => sq_nonneg _) hd0 hd1 hd_sum
    have h2 : ∑ k : Fin N, (σ k ^ 2) * d k = frobNormSq (P * M) := by
      -- For each row `i`, let `p_i` be row `i` of `P`. Expand `p_i` in the eigenbasis `u k`.
      have hrow : ∀ i : m, ∑ j : n, ((P * M) i j) ^ 2 =
          ∑ k : Fin N, (σ k ^ 2) * ((P *ᵥ u k) i) ^ 2 := by
        intro i
        let p : m → ℝ := fun i' => P i i'
        let pE : EuclideanSpace ℝ m := (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm p
        have hp_repr : p = ∑ k : Fin N, (p ⬝ᵥ u k) • u k := by
          have hrep := hH.eigenvectorBasis.sum_repr' pE
          funext i'
          have hcoe := congrArg (fun (z : EuclideanSpace ℝ m) => z i') hrep
          have hsum_apply : ∀ (f : m → EuclideanSpace ℝ m),
              (∑ x : m, f x) i' = ∑ x : m, f x i' := by
            intro f
            induction (Finset.univ : Finset m) using Finset.cons_induction with
            | empty => simp
            | cons a s ha _ => simp
          have hsum : (∑ x : m, @inner ℝ (EuclideanSpace ℝ m) _ (hH.eigenvectorBasis x) pE •
              hH.eigenvectorBasis x : EuclideanSpace ℝ m) i' =
              (∑ k : Fin N, (p ⬝ᵥ u k) • u k) i' := by
            rw [hsum_apply]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            symm
            refine Fintype.sum_equiv eCard (fun k => (p ⬝ᵥ u k) * u k i')
              (fun x => (@inner ℝ (EuclideanSpace ℝ m) _ (hH.eigenvectorBasis x) pE •
                hH.eigenvectorBasis x : EuclideanSpace ℝ m) i') fun k => ?_
            change (p ⬝ᵥ u k) * u k i' =
              (@inner ℝ (EuclideanSpace ℝ m) _ (hH.eigenvectorBasis (eCard k)) pE) * u k i'
            congr 1
          exact hcoe.symm.trans hsum
        have hMTp : (Mᵀ *ᵥ p) ⬝ᵥ (Mᵀ *ᵥ p) = ∑ j : n, ((P * M) i j) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, p, sq]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1 <;> refine Finset.sum_congr rfl fun i' _ => mul_comm _ _
        have hquad : (Mᵀ *ᵥ p) ⬝ᵥ (Mᵀ *ᵥ p) = p ⬝ᵥ ((M * Mᵀ) *ᵥ p) := by
          calc
            (Mᵀ *ᵥ p) ⬝ᵥ (Mᵀ *ᵥ p) = (Mᵀ *ᵥ p) ᵥ* Mᵀ ⬝ᵥ p := Matrix.dotProduct_mulVec _ _ _
            _ = (M *ᵥ (Mᵀ *ᵥ p)) ⬝ᵥ p := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
            _ = p ⬝ᵥ ((M * Mᵀ) *ᵥ p) := by rw [dotProduct_comm, Matrix.mulVec_mulVec]
        have hMMTp : (M * Mᵀ) *ᵥ p = ∑ k : Fin N, ((p ⬝ᵥ u k) * (σ k ^ 2)) • u k := by
          conv_lhs => rw [hp_repr]
          have hlin : (M * Mᵀ) *ᵥ (∑ k : Fin N, (p ⬝ᵥ u k) • u k) =
              ∑ k : Fin N, (p ⬝ᵥ u k) • ((M * Mᵀ) *ᵥ u k) := by
            have h1 := map_sum (M * Mᵀ).mulVecLin (fun k : Fin N => (p ⬝ᵥ u k) • u k) Finset.univ
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul] at h1
            exact h1
          rw [hlin]
          refine Finset.sum_congr rfl fun k _ => by rw [hu_eig k, smul_smul]
        have heval : p ⬝ᵥ ((M * Mᵀ) *ᵥ p) = ∑ k : Fin N, (σ k ^ 2) * (p ⬝ᵥ u k) ^ 2 := by
          rw [hMMTp, dotProduct_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [dotProduct_smul, smul_eq_mul]
          ring
        have hpu : ∀ k : Fin N, p ⬝ᵥ u k = (P *ᵥ u k) i := fun k => rfl
        rw [← hMTp, hquad, heval]
        simp_rw [hpu]
      rw [frobNormSq]
      simp_rw [hrow]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    have h3 : frobNormSq (P * M) ≤ frobNormSq (M - E) := by
      have hPM : P * M = P * (M - E) := by rw [Matrix.mul_sub, hPE, sub_zero]
      rw [hPM]
      conv_lhs => rw [frobNormSq, Finset.sum_comm]
      conv_rhs => rw [frobNormSq, Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      have hcol : ∀ i, (P * (M - E)) i j = (P *ᵥ (fun i' => (M - E) i' j)) i := by
        intro i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp_rw [hcol]
      exact hP_contr (fun i' => (M - E) i' j)
    linarith
  -- Step 4: Dual witness `W i j = ∑ k, (P *ᵥ u k) i * v k j`.
  let W : Matrix m n ℝ := fun i j => ∑ k : Fin N, (P *ᵥ u k) i * v k j
  have hW_op : OpNormLe W 1 := by
    refine ⟨by norm_num, fun y x => ?_⟩
    have hbilin : ∑ i : m, ∑ j : n, y i * W i j * x j =
        ∑ k : Fin N, ((P *ᵥ y) ⬝ᵥ u k) * (v k ⬝ᵥ x) := by
      calc
        ∑ i : m, ∑ j : n, y i * W i j * x j
          = ∑ k : Fin N, (∑ i : m, y i * (P *ᵥ u k) i) * (∑ j : n, v k j * x j) := by
              have hinner_ij : ∀ i : m, ∀ j : n,
                  y i * W i j * x j = ∑ k : Fin N, (y i * (P *ᵥ u k) i) * (v k j * x j) := by
                intro i j
                simp only [W, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by ring
              simp_rw [hinner_ij]
              rw [Finset.sum_comm]
              calc
                ∑ j : n, ∑ i : m, ∑ k : Fin N, (y i * (P *ᵥ u k) i) * (v k j * x j)
                  = ∑ j : n, ∑ k : Fin N, ∑ i : m, (y i * (P *ᵥ u k) i) * (v k j * x j) :=
                      Finset.sum_congr rfl fun j _ => Finset.sum_comm
                _ = ∑ k : Fin N, ∑ j : n, ∑ i : m, (y i * (P *ᵥ u k) i) * (v k j * x j) :=
                      Finset.sum_comm
                _ = ∑ k : Fin N, (∑ i : m, y i * (P *ᵥ u k) i) * (∑ j : n, v k j * x j) := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [Finset.sum_comm]
                      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = ∑ k : Fin N, ((P *ᵥ y) ⬝ᵥ u k) * (v k ⬝ᵥ x) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              change y ⬝ᵥ (P *ᵥ u k) = (P *ᵥ y) ⬝ᵥ u k
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsym]
    rw [hbilin, one_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : Fin N => (P *ᵥ y) ⬝ᵥ u k) (fun k : Fin N => v k ⬝ᵥ x)
    have h1 : ∑ k : Fin N, ((P *ᵥ y) ⬝ᵥ u k) ^ 2 ≤ ∑ i : m, (y i) ^ 2 := by
      rw [hu_parseval (P *ᵥ y)]
      exact hP_contr y
    have h2 : ∑ k : Fin N, (v k ⬝ᵥ x) ^ 2 ≤ ∑ j : n, (x j) ^ 2 := hv_bessel x
    have hsq : |∑ k : Fin N, ((P *ᵥ y) ⬝ᵥ u k) * (v k ⬝ᵥ x)| ^ 2 ≤
        (Real.sqrt (∑ i : m, (y i) ^ 2) * Real.sqrt (∑ j : n, (x j) ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact le_trans hcs (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    nlinarith [abs_nonneg (∑ k : Fin N, ((P *ᵥ y) ⬝ᵥ u k) * (v k ⬝ᵥ x)),
      mul_nonneg (Real.sqrt_nonneg (∑ i : m, (y i) ^ 2)) (Real.sqrt_nonneg (∑ j : n, (x j) ^ 2))]
  have hEW : frobInner E W = 0 := by
    unfold frobInner
    have hPE_T : (P * E)ᵀ = 0 := by rw [hPE, Matrix.transpose_zero]
    calc
      ∑ i : m, ∑ j : n, E i j * W i j
        = ∑ k : Fin N, ∑ j : n, ((P * E)ᵀ *ᵥ u k) j * v k j := by
            simp only [W, Finset.mul_sum]
            rw [Finset.sum_comm]
            calc
              ∑ j : n, ∑ i : m, ∑ k : Fin N, E i j * ((P *ᵥ u k) i * v k j)
                = ∑ j : n, ∑ k : Fin N, (∑ i : m, E i j * (P *ᵥ u k) i) * v k j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ k : Fin N, ∑ j : n, (∑ i : m, E i j * (P *ᵥ u k) i) * v k j := Finset.sum_comm
              _ = ∑ k : Fin N, ∑ j : n, ((P * E)ᵀ *ᵥ u k) j * v k j := by
                    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
                    congr 1
                    have h1 : (fun i => E i j) ⬝ᵥ (P *ᵥ u k) =
                        (P *ᵥ (fun i => E i j)) ⬝ᵥ u k := by
                      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsym]
                    simpa [dotProduct, Matrix.mulVec, Matrix.mul_apply, mul_comm] using h1
      _ = 0 := by simp [hPE_T]
  have hMW : tailSingularSum M s ≤ frobInner M W := by
    have h1 : tailSingularSum M s ≤ ∑ k : Fin N, σ k * d k :=
      sum_antitone_weighted_ge_tail σ d s hσ_anti hσ_nn hd0 hd1 hd_sum
    have h2 : frobInner M W = ∑ k : Fin N, σ k * d k := by
      unfold frobInner
      calc
        ∑ i : m, ∑ j : n, M i j * W i j
          = ∑ k : Fin N, (P *ᵥ u k) ⬝ᵥ (M *ᵥ v k) := by
              simp only [W, Finset.mul_sum]
              rw [Finset.sum_comm]
              calc
                ∑ j : n, ∑ i : m, ∑ k : Fin N, M i j * ((P *ᵥ u k) i * v k j)
                  = ∑ k : Fin N, ∑ i : m, (P *ᵥ u k) i * (∑ j : n, M i j * v k j) := by
                      rw [Finset.sum_comm]
                      calc
                        ∑ i : m, ∑ j : n, ∑ k : Fin N, M i j * ((P *ᵥ u k) i * v k j)
                          = ∑ i : m, ∑ k : Fin N, ∑ j : n, (P *ᵥ u k) i * (M i j * v k j) := by
                              refine Finset.sum_congr rfl fun i _ => ?_
                              rw [Finset.sum_comm]
                              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
                        _ = ∑ k : Fin N, ∑ i : m, ∑ j : n, (P *ᵥ u k) i * (M i j * v k j) := Finset.sum_comm
                        _ = ∑ k : Fin N, ∑ i : m, (P *ᵥ u k) i * ∑ j : n, M i j * v k j := by
                              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
                                (Finset.mul_sum _ _ _).symm
                _ = ∑ k : Fin N, (P *ᵥ u k) ⬝ᵥ (M *ᵥ v k) := rfl
        _ = ∑ k : Fin N, σ k * d k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hMv_eq k, dotProduct_smul, smul_eq_mul]
              congr 1
              have hdu : (P *ᵥ u k) ⬝ᵥ u k = (P *ᵥ u k) ⬝ᵥ (P *ᵥ u k) := by
                calc
                  (P *ᵥ u k) ⬝ᵥ u k = u k ⬝ᵥ (P *ᵥ u k) := dotProduct_comm _ _
                  _ = u k ⬝ᵥ ((P * P) *ᵥ u k) := by rw [hPidem]
                  _ = u k ⬝ᵥ (P *ᵥ (P *ᵥ u k)) := by rw [Matrix.mulVec_mulVec]
                  _ = (P *ᵥ u k) ⬝ᵥ (P *ᵥ u k) := by
                      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsym]
              simpa [d, dotProduct, sq] using hdu
    linarith
  exact ⟨hEY, W, hW_op, hEW, hMW⟩

/-- **Eckart–Young Frobenius Lower Bound**: for every `M, E : Matrix m n ℝ` with `E.rank ≤ s`,
`∑_{k ≥ s} σ_k(M)² ≤ ‖M - E‖_F²`. -/
theorem eckart_young_frob {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M E : Matrix m n ℝ) {s : ℕ} (hE : E.rank ≤ s) :
    tailSingularSqSum M s ≤ frobNormSq (M - E) :=
  (projection_tail_bounds M E hE).1

/-- **Per-Block Tail-Nuclear-Norm Bound** (Theorem 2, Step 2):
if `M = E + U * V + Δ` with `E.rank ≤ s`, then
`∑_{k ≥ s} σ_k(M) ≤ ‖U‖_F · ‖V‖_F + √|m| · ‖Δ‖_F`. -/
theorem per_block_tail_nuclear_bound {m r n : Type*}
    [Fintype m] [Fintype r] [Fintype n] [DecidableEq m]
    (M E Δ : Matrix m n ℝ) (U : Matrix m r ℝ) (V : Matrix r n ℝ)
    {s : ℕ} (hE : E.rank ≤ s) (hdecomp : M = E + U * V + Δ) :
    tailSingularSum M s ≤
      frobNorm U * frobNorm V + Real.sqrt (Fintype.card m : ℝ) * frobNorm Δ := by
  obtain ⟨_, W, hW_op, hEW, hMW⟩ := projection_tail_bounds M E hE
  have hinner : frobInner M W = frobInner (U * V) W + frobInner Δ W := by
    rw [hdecomp, frobInner_add_left, frobInner_add_left, hEW, zero_add]
  have hUV : frobInner (U * V) W ≤ frobNorm U * frobNorm V := by
    have h1 := abs_frobInner_mul_le_of_opNormLe U V W hW_op
    rw [one_mul] at h1
    exact le_trans (le_abs_self _) h1
  have hΔ : frobInner Δ W ≤ Real.sqrt (Fintype.card m : ℝ) * frobNorm Δ := by
    have h1 := frobInner_le_mul Δ W
    have hW_frob := frobNorm_le_of_opNormLe W hW_op
    rw [one_mul] at hW_frob
    calc
      frobInner Δ W ≤ |frobInner Δ W| := le_abs_self _
      _ ≤ frobNorm Δ * frobNorm W := h1
      _ ≤ frobNorm Δ * Real.sqrt (Fintype.card m : ℝ) :=
          mul_le_mul_of_nonneg_left hW_frob (frobNorm_nonneg Δ)
      _ = Real.sqrt (Fintype.card m : ℝ) * frobNorm Δ := mul_comm _ _
  linarith

/-- Core Block-Hankel sum inequality (Theorem 2, Step 3):
under strictly ordered row blocks `I_1 < ⋯ < I_B` and column set `J`, for every causal
multi-channel `L` with `qrank L id C_in ≤ s` and arbitrary `R`, writing `Δ = A - L * R`,
`∑_b ∑_{k ≥ s} σ_k(A_{I_b, J}) ≤ ‖L_{∪ I_b, :}‖_F · ‖R_{:, J}‖_F + √N_row · ‖Δ_{∪ I_b, J}‖_F`. -/
lemma block_hankel_master_bound {T m B s : ℕ}
    (A : Matrix (Fin T) (Fin T) ℝ)
    (I : Fin B → Finset (Fin T))
    (hI_ne : ∀ b : Fin B, (I b).Nonempty)
    (hI_ord : ∀ b₁ b₂ : Fin B, b₁ < b₂ → ∀ i₁ ∈ I b₁, ∀ i₂ ∈ I b₂, i₁ < i₂)
    (J : Finset (Fin T))
    (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T)
    (hL_causal : IsCausal L id C_in) (hL_qrank : qrank L id C_in ≤ s)
    (R : Matrix (Fin m) (Fin T) ℝ) :
    let Δ := A - L * R
    let I_all := Finset.univ.biUnion I
    (∑ b : Fin B, tailSingularSum (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) s) ≤
      frobNorm (L.submatrix (Subtype.val : I_all → Fin T) id) *
        frobNorm (R.submatrix id (Subtype.val : J → Fin T)) +
      Real.sqrt ((I_all.card : ℝ)) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
  classical
  intro Δ I_all
  -- Define block min/max boundaries and window channels `W b`.
  let tmin : Fin B → Fin T := fun b => (I b).min' (hI_ne b)
  let tmax : Fin B → Fin T := fun b => (I b).max' (hI_ne b)
  let Wset : Fin B → Finset (Fin m) := fun b =>
    Finset.univ.filter (fun c : Fin m => tmin b ≤ C_in c ∧ C_in c ≤ tmax b)
  -- Pairwise disjointness of `I b` and of `Wset b`.
  have hI_disj : Pairwise (fun b₁ b₂ => Disjoint (I b₁) (I b₂)) := by
    intro b₁ b₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl i (hI_ord b₁ b₂ hlt i hi₁ i hi₂)
    · exact lt_irrefl i (hI_ord b₂ b₁ hgt i hi₂ i hi₁)
  have hW_disj : Pairwise (fun b₁ b₂ => Disjoint (Wset b₁) (Wset b₂)) := by
    intro b₁ b₂ hne
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmax_lt : tmax b₁ < tmin b₂ :=
        hI_ord b₁ b₂ hlt (tmax b₁) (Finset.max'_mem _ _) (tmin b₂) (Finset.min'_mem _ _)
      have : C_in c < C_in c := lt_of_le_of_lt hc₁.2 (lt_of_lt_of_le hmax_lt hc₂.1)
      exact lt_irrefl _ this
    · have hmax_lt : tmax b₂ < tmin b₁ :=
        hI_ord b₂ b₁ hgt (tmax b₂) (Finset.max'_mem _ _) (tmin b₁) (Finset.min'_mem _ _)
      have : C_in c < C_in c := lt_of_le_of_lt hc₂.2 (lt_of_lt_of_le hmax_lt hc₁.1)
      exact lt_irrefl _ this
  -- Per-block bound using Step 1 (causal decomposition) and Step 2 (per_block_tail_nuclear_bound).
  have hblock : ∀ b : Fin B,
      tailSingularSum (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) s ≤
        frobNorm (L.submatrix (Subtype.val : I b → Fin T) (Subtype.val : Wset b → Fin m)) *
          frobNorm (R.submatrix (Subtype.val : Wset b → Fin m) (Subtype.val : J → Fin T)) +
        Real.sqrt ((I b).card : ℝ) *
          frobNorm (Δ.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) := by
    intro b
    let k : Fin (T + 1) := (tmin b).castSucc
    let Pset : Finset (Fin m) := Finset.univ.filter (fun c : Fin m => (C_in c : ℕ) < (k : ℕ))
    let LP : Matrix (I b) Pset ℝ := fun i c => L i.1 c.1
    let RP : Matrix Pset J ℝ := fun c j => R c.1 j.1
    let LW : Matrix (I b) (Wset b) ℝ := L.submatrix (Subtype.val : I b → Fin T) (Subtype.val : Wset b → Fin m)
    let RW : Matrix (Wset b) J ℝ := R.submatrix (Subtype.val : Wset b → Fin m) (Subtype.val : J → Fin T)
    let Eb : Matrix (I b) J ℝ := LP * RP
    let Δb : Matrix (I b) J ℝ := Δ.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)
    -- Rank of `Eb` is at most `hankelRank L id C_in k ≤ qrank L id C_in ≤ s`.
    have hEb_rank : Eb.rank ≤ s := by
      -- `LP` is a row-submatrix of `hankelBlock L id C_in k`.
      let fRow : I b → {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)} :=
        fun i => ⟨i.1, Finset.min'_le (I b) i.1 i.2⟩
      let fCol : Pset → {c : Fin m // (C_in c : ℕ) < (k : ℕ)} :=
        fun c => ⟨c.1, (Finset.mem_filter.mp c.2).2⟩
      have hLP_sub : LP = (hankelBlock L id C_in k).submatrix fRow fCol := rfl
      calc
        Eb.rank ≤ LP.rank := Matrix.rank_mul_le_left _ _
        _ ≤ (hankelBlock L id C_in k).rank := by
            rw [hLP_sub]
            exact Matrix.rank_submatrix_le _ _ _
        _ = hankelRank L id C_in k := rfl
        _ ≤ qrank L id C_in := hankelRank_le_qrank _ _ _ k
        _ ≤ s := hL_qrank
    -- Causal decomposition: `A_{I_b, J} = Eb + LW * RW + Δb`.
    have hdecomp : A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T) =
        Eb + LW * RW + Δb := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Δb, Δ]
      have hLR : (L * R) i.1 j.1 = Eb i j + (LW * RW) i j := by
        rw [Matrix.mul_apply]
        have hdisjPW : Disjoint Pset (Wset b) := by
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          simp only [Pset, Wset, Finset.mem_filter, Finset.mem_univ, true_and, k,
            Fin.val_castSucc] at hc1 hc2
          have hle : (tmin b : ℕ) ≤ (C_in c : ℕ) := hc2.1
          omega
        have hsub : ∑ c : Fin m, L i.1 c * R c j.1 =
            ∑ c ∈ Pset ∪ Wset b, L i.1 c * R c j.1 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
          simp only [Finset.mem_union, Pset, Wset, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or, not_lt, not_and_or, k] at hc
          have hgt : tmax b < C_in c := by
            rcases hc.2 with h1 | h2
            · exact absurd hc.1 (not_le_of_gt (Fin.lt_def.mpr (lt_of_not_ge h1)))
            · exact lt_of_not_ge h2
          have hi_le : i.1 ≤ tmax b := Finset.le_max' (I b) i.1 i.2
          rw [hL_causal i.1 c (lt_of_le_of_lt hi_le hgt), zero_mul]
        rw [hsub, Finset.sum_union hdisjPW]
        congr 1
        · change ∑ c ∈ Pset, L i.1 c * R c j.1 = ∑ c : Pset, L i.1 c.1 * R c.1 j.1
          exact (Finset.sum_coe_sort Pset (fun c => L i.1 c * R c j.1)).symm
        · change ∑ c ∈ Wset b, L i.1 c * R c j.1 = ∑ c : Wset b, L i.1 c.1 * R c.1 j.1
          exact (Finset.sum_coe_sort (Wset b) (fun c => L i.1 c * R c j.1)).symm
      linarith
    have hpb := per_block_tail_nuclear_bound
      (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T))
      Eb Δb LW RW hEb_rank hdecomp
    simpa [Fintype.card_coe] using hpb
  -- Sum over `b : Fin B` and apply Cauchy–Schwarz twice!
  have hsum_le :
      (∑ b : Fin B, tailSingularSum (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) s) ≤
      (∑ b : Fin B,
        frobNorm (L.submatrix (Subtype.val : I b → Fin T) (Subtype.val : Wset b → Fin m)) *
          frobNorm (R.submatrix (Subtype.val : Wset b → Fin m) (Subtype.val : J → Fin T))) +
      (∑ b : Fin B,
        Real.sqrt ((I b).card : ℝ) *
          frobNorm (Δ.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => hblock b
  -- First Cauchy–Schwarz term: `∑_b ‖L_{I_b, W_b}‖_F · ‖R_{W_b, J}‖_F ≤ ‖L_{I_all, :}‖_F · ‖R_{:, J}‖_F`.
  have hL_sum :
      ∑ b : Fin B, frobNormSq (L.submatrix (Subtype.val : I b → Fin T) (Subtype.val : Wset b → Fin m)) ≤
      frobNormSq (L.submatrix (Subtype.val : I_all → Fin T) id) := by
    have hstep : ∀ b : Fin B,
        frobNormSq (L.submatrix (Subtype.val : I b → Fin T) (Subtype.val : Wset b → Fin m)) ≤
        ∑ i ∈ I b, rowNormSq L i := by
      intro b
      unfold frobNormSq
      simp only [Matrix.submatrix_apply]
      rw [Finset.sum_coe_sort (I b) (fun i => ∑ c : Wset b, (L i c.1) ^ 2)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [rowNormSq, Finset.sum_coe_sort (Wset b) (fun c => (L i c) ^ 2)]
      exact Finset.sum_le_univ_sum_of_nonneg fun c => sq_nonneg _
    calc
      ∑ b : Fin B, frobNormSq (L.submatrix (Subtype.val : I b → Fin T) (Subtype.val : Wset b → Fin m))
        ≤ ∑ b : Fin B, ∑ i ∈ I b, rowNormSq L i := Finset.sum_le_sum fun b _ => hstep b
      _ = ∑ i ∈ I_all, rowNormSq L i := by
          rw [Finset.sum_biUnion (fun b₁ _ b₂ _ hne => hI_disj hne)]
      _ = frobNormSq (L.submatrix (Subtype.val : I_all → Fin T) id) := by
          unfold frobNormSq rowNormSq
          exact (Finset.sum_coe_sort I_all (fun i => ∑ c : Fin m, (L i c) ^ 2)).symm
  have hR_sum :
      ∑ b : Fin B, frobNormSq (R.submatrix (Subtype.val : Wset b → Fin m) (Subtype.val : J → Fin T)) ≤
      frobNormSq (R.submatrix id (Subtype.val : J → Fin T)) := by
    let W_all := Finset.univ.biUnion Wset
    calc
      ∑ b : Fin B, frobNormSq (R.submatrix (Subtype.val : Wset b → Fin m) (Subtype.val : J → Fin T))
        = ∑ b : Fin B, ∑ c ∈ Wset b, ∑ j : J, (R c j.1) ^ 2 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            unfold frobNormSq
            exact Finset.sum_coe_sort (Wset b) (fun c => ∑ j : J, (R c j.1) ^ 2)
      _ = ∑ c ∈ W_all, ∑ j : J, (R c j.1) ^ 2 := by
            rw [Finset.sum_biUnion (fun b₁ _ b₂ _ hne => hW_disj hne)]
      _ ≤ ∑ c : Fin m, ∑ j : J, (R c j.1) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun c => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = frobNormSq (R.submatrix id (Subtype.val : J → Fin T)) := rfl
  have hterm1 :
      ∑ b : Fin B,
        frobNorm (L.submatrix (Subtype.val : I b → Fin T) (Subtype.val : Wset b → Fin m)) *
          frobNorm (R.submatrix (Subtype.val : Wset b → Fin m) (Subtype.val : J → Fin T)) ≤
      frobNorm (L.submatrix (Subtype.val : I_all → Fin T) id) *
        frobNorm (R.submatrix id (Subtype.val : J → Fin T)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun b : Fin B => frobNorm (L.submatrix (Subtype.val : I b → Fin T) (Subtype.val : Wset b → Fin m)))
      (fun b : Fin B => frobNorm (R.submatrix (Subtype.val : Wset b → Fin m) (Subtype.val : J → Fin T)))
    simp_rw [frobNorm_sq] at hcs
    have hsq :
        (∑ b : Fin B,
          frobNorm (L.submatrix (Subtype.val : I b → Fin T) (Subtype.val : Wset b → Fin m)) *
            frobNorm (R.submatrix (Subtype.val : Wset b → Fin m) (Subtype.val : J → Fin T))) ^ 2 ≤
        (frobNorm (L.submatrix (Subtype.val : I_all → Fin T) id) *
          frobNorm (R.submatrix id (Subtype.val : J → Fin T))) ^ 2 := by
      rw [mul_pow, frobNorm_sq, frobNorm_sq]
      exact le_trans hcs (mul_le_mul hL_sum hR_sum
        (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) (frobNormSq_nonneg _))
    have hnn1 : 0 ≤ ∑ b : Fin B,
        frobNorm (L.submatrix (Subtype.val : I b → Fin T) (Subtype.val : Wset b → Fin m)) *
          frobNorm (R.submatrix (Subtype.val : Wset b → Fin m) (Subtype.val : J → Fin T)) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
    nlinarith [mul_nonneg (frobNorm_nonneg (L.submatrix (Subtype.val : I_all → Fin T) id))
      (frobNorm_nonneg (R.submatrix id (Subtype.val : J → Fin T)))]
  -- Second Cauchy–Schwarz term: `∑_b √|I_b| · ‖Δ_{I_b, J}‖_F ≤ √|I_all| · ‖Δ_{I_all, J}‖_F`.
  have hcard_sum : ∑ b : Fin B, ((I b).card : ℝ) = (I_all.card : ℝ) := by
    have hnat : ∑ b : Fin B, (I b).card = I_all.card := by
      rw [Finset.card_biUnion (fun b₁ _ b₂ _ hne => hI_disj hne)]
    exact_mod_cast hnat
  have hΔ_sum :
      ∑ b : Fin B, frobNormSq (Δ.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) =
      frobNormSq (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
    calc
      ∑ b : Fin B, frobNormSq (Δ.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T))
        = ∑ b : Fin B, ∑ i ∈ I b, ∑ j : J, (Δ i j.1) ^ 2 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            unfold frobNormSq
            exact Finset.sum_coe_sort (I b) (fun i => ∑ j : J, (Δ i j.1) ^ 2)
      _ = ∑ i ∈ I_all, ∑ j : J, (Δ i j.1) ^ 2 := by
            rw [Finset.sum_biUnion (fun b₁ _ b₂ _ hne => hI_disj hne)]
      _ = frobNormSq (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
            unfold frobNormSq
            exact (Finset.sum_coe_sort I_all (fun i => ∑ j : J, (Δ i j.1) ^ 2)).symm
  have hterm2 :
      ∑ b : Fin B,
        Real.sqrt ((I b).card : ℝ) *
          frobNorm (Δ.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) ≤
      Real.sqrt (I_all.card : ℝ) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun b : Fin B => Real.sqrt ((I b).card : ℝ))
      (fun b : Fin B => frobNorm (Δ.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)))
    simp_rw [Real.sq_sqrt (Nat.cast_nonneg _), frobNorm_sq] at hcs
    rw [hcard_sum, hΔ_sum] at hcs
    have hsq :
        (∑ b : Fin B,
          Real.sqrt ((I b).card : ℝ) *
            frobNorm (Δ.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T))) ^ 2 ≤
        (Real.sqrt (I_all.card : ℝ) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), frobNorm_sq]
      exact hcs
    have hnn2 : 0 ≤ ∑ b : Fin B,
        Real.sqrt ((I b).card : ℝ) *
          frobNorm (Δ.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (I_all.card : ℝ))
      (frobNorm_nonneg (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)))]
  linarith

/-- **Theorem 2 (`thm:block-hankel`, `ℓ_∞` Bound)**:
For any workload `A`, strictly ordered row blocks `I_1 < ⋯ < I_B` (with `B > 0`), nonempty column
set `J`, causal multi-channel `L` with `qrank L id C_in ≤ s`, arbitrary `R`, and `σ > 0`, writing
`Δ := A - L * R`, `I_all := ⋃_b I_b`, `N_row := |I_all|`, `N_col := |J|`:
`σ · ℰ_∞(L, R) + (1 / √N_col) · ‖Δ_{I_all, J}‖_F ≥ min(1, σ) · Σ_{>s} / √(N_row · N_col)`. -/
theorem theorem2_block_hankel_inf {T m B s : ℕ} (hB : 0 < B)
    (A : Matrix (Fin T) (Fin T) ℝ)
    (I : Fin B → Finset (Fin T))
    (hI_ne : ∀ b : Fin B, (I b).Nonempty)
    (hI_ord : ∀ b₁ b₂ : Fin B, b₁ < b₂ → ∀ i₁ ∈ I b₁, ∀ i₂ ∈ I b₂, i₁ < i₂)
    (J : Finset (Fin T)) (hJ_ne : J.Nonempty)
    (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T)
    (hL_causal : IsCausal L id C_in) (hL_qrank : qrank L id C_in ≤ s)
    (R : Matrix (Fin m) (Fin T) ℝ) {σ_priv : ℝ} (hσ : 0 < σ_priv) :
    let Δ := A - L * R
    let I_all := Finset.univ.biUnion I
    let tailSum := ∑ b : Fin B,
      tailSingularSum (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) s
    min 1 σ_priv * (tailSum / Real.sqrt ((I_all.card : ℝ) * (J.card : ℝ))) ≤
      σ_priv * costInf L R +
        (1 / Real.sqrt (J.card : ℝ)) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
  intro Δ I_all tailSum
  have hIall_ne : I_all.Nonempty := by
    obtain ⟨i, hi⟩ := hI_ne ⟨0, hB⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨⟨0, hB⟩, Finset.mem_univ _, hi⟩⟩
  have hNrow_pos : (0 : ℝ) < (I_all.card : ℝ) := Nat.cast_pos.mpr hIall_ne.card_pos
  have hNcol_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ_ne.card_pos
  have hsqRow : 0 < Real.sqrt (I_all.card : ℝ) := Real.sqrt_pos.mpr hNrow_pos
  have hsqCol : 0 < Real.sqrt (J.card : ℝ) := Real.sqrt_pos.mpr hNcol_pos
  have hmaster := block_hankel_master_bound A I hI_ne hI_ord J L C_in hL_causal hL_qrank R
  -- Bound `‖L_{I_all, :}‖_F ≤ √N_row · ‖L‖_{2→∞}` and `‖R_{:, J}‖_F ≤ √N_col · ‖R‖_{1→2}`.
  have hL_frob : frobNorm (L.submatrix (Subtype.val : I_all → Fin T) id) ≤
      Real.sqrt (I_all.card : ℝ) * normTwoToInf L := by
    have hsq : frobNormSq (L.submatrix (Subtype.val : I_all → Fin T) id) ≤
        (I_all.card : ℝ) * (normTwoToInf L) ^ 2 := by
      calc
        frobNormSq (L.submatrix (Subtype.val : I_all → Fin T) id)
          = ∑ i : I_all, rowNormSq L i.1 := rfl
        _ ≤ ∑ _i : I_all, (normTwoToInf L) ^ 2 :=
            Finset.sum_le_sum fun i _ => rowNormSq_le_normTwoToInf_sq L i.1
        _ = (I_all.card : ℝ) * (normTwoToInf L) ^ 2 := by simp
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (normTwoToInf_nonneg L)] at h1
  have hR_frob : frobNorm (R.submatrix id (Subtype.val : J → Fin T)) ≤
      Real.sqrt (J.card : ℝ) * normOneToTwo R := by
    have hsq : frobNormSq (R.submatrix id (Subtype.val : J → Fin T)) ≤
        (J.card : ℝ) * (normOneToTwo R) ^ 2 := by
      calc
        frobNormSq (R.submatrix id (Subtype.val : J → Fin T))
          = ∑ j : J, colNormSq R j.1 := by unfold frobNormSq colNormSq; rw [Finset.sum_comm]; rfl
        _ ≤ ∑ _j : J, (normOneToTwo R) ^ 2 :=
            Finset.sum_le_sum fun j _ => colNormSq_le_normOneToTwo_sq R j.1
        _ = (J.card : ℝ) * (normOneToTwo R) ^ 2 := by simp
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (normOneToTwo_nonneg R)] at h1
  have hbound : tailSum ≤
      Real.sqrt (I_all.card : ℝ) * Real.sqrt (J.card : ℝ) * costInf L R +
      Real.sqrt (I_all.card : ℝ) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
    have hprod :
        frobNorm (L.submatrix (Subtype.val : I_all → Fin T) id) *
          frobNorm (R.submatrix id (Subtype.val : J → Fin T)) ≤
        Real.sqrt (I_all.card : ℝ) * Real.sqrt (J.card : ℝ) * costInf L R := by
      calc
        frobNorm (L.submatrix (Subtype.val : I_all → Fin T) id) *
            frobNorm (R.submatrix id (Subtype.val : J → Fin T))
          ≤ (Real.sqrt (I_all.card : ℝ) * normTwoToInf L) *
              (Real.sqrt (J.card : ℝ) * normOneToTwo R) :=
            mul_le_mul hL_frob hR_frob (frobNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (normTwoToInf_nonneg L))
        _ = Real.sqrt (I_all.card : ℝ) * Real.sqrt (J.card : ℝ) * costInf L R := by
            unfold costInf; ring
    linarith
  have hdiv : tailSum / Real.sqrt ((I_all.card : ℝ) * (J.card : ℝ)) ≤
      costInf L R +
        (1 / Real.sqrt (J.card : ℝ)) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
    rw [Real.sqrt_mul hNrow_pos.le, div_le_iff₀ (mul_pos hsqRow hsqCol)]
    have hrhs :
        (costInf L R + (1 / Real.sqrt (J.card : ℝ)) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T))) *
        (Real.sqrt (I_all.card : ℝ) * Real.sqrt (J.card : ℝ)) =
        Real.sqrt (I_all.card : ℝ) * Real.sqrt (J.card : ℝ) * costInf L R +
        Real.sqrt (I_all.card : ℝ) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
      field_simp [hsqCol.ne']
    rw [hrhs]
    exact hbound
  have hm_nn : 0 ≤ min 1 σ_priv := le_min zero_le_one hσ.le
  have h1 : min 1 σ_priv * (tailSum / Real.sqrt ((I_all.card : ℝ) * (J.card : ℝ))) ≤
      min 1 σ_priv * costInf L R +
        min 1 σ_priv * ((1 / Real.sqrt (J.card : ℝ)) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T))) := by
    have := mul_le_mul_of_nonneg_left hdiv hm_nn
    linarith
  have h2 : min 1 σ_priv * costInf L R ≤ σ_priv * costInf L R :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (costInf_nonneg L R)
  have h3 : min 1 σ_priv * ((1 / Real.sqrt (J.card : ℝ)) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T))) ≤
      (1 / Real.sqrt (J.card : ℝ)) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
    have hnn : 0 ≤ (1 / Real.sqrt (J.card : ℝ)) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) :=
      mul_nonneg (by positivity) (frobNorm_nonneg _)
    calc
      min 1 σ_priv * ((1 / Real.sqrt (J.card : ℝ)) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)))
        ≤ 1 * ((1 / Real.sqrt (J.card : ℝ)) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T))) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hnn
      _ = _ := one_mul _
  linarith

/-- **Theorem 2 (`thm:block-hankel`, Frobenius Bound)**:
Under the same hypotheses with `T > 0`:
`σ · ℰ_F(L, R) + √(N_row / (T · N_col)) · ‖Δ_{I_all, J}‖_F ≥ min(1, σ) · Σ_{>s} / √(T · N_col)`. -/
theorem theorem2_block_hankel_frob {T m B s : ℕ} (hT : 0 < T)
    (A : Matrix (Fin T) (Fin T) ℝ)
    (I : Fin B → Finset (Fin T))
    (hI_ne : ∀ b : Fin B, (I b).Nonempty)
    (hI_ord : ∀ b₁ b₂ : Fin B, b₁ < b₂ → ∀ i₁ ∈ I b₁, ∀ i₂ ∈ I b₂, i₁ < i₂)
    (J : Finset (Fin T)) (hJ_ne : J.Nonempty)
    (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T)
    (hL_causal : IsCausal L id C_in) (hL_qrank : qrank L id C_in ≤ s)
    (R : Matrix (Fin m) (Fin T) ℝ) {σ_priv : ℝ} (hσ : 0 < σ_priv) :
    let Δ := A - L * R
    let I_all := Finset.univ.biUnion I
    let tailSum := ∑ b : Fin B,
      tailSingularSum (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) s
    min 1 σ_priv * (tailSum / Real.sqrt ((T : ℝ) * (J.card : ℝ))) ≤
      σ_priv * costFrob L R +
        Real.sqrt ((I_all.card : ℝ) / ((T : ℝ) * (J.card : ℝ))) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
  intro Δ I_all tailSum
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hNcol_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ_ne.card_pos
  have hsqT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsqCol : 0 < Real.sqrt (J.card : ℝ) := Real.sqrt_pos.mpr hNcol_pos
  have hmaster := block_hankel_master_bound A I hI_ne hI_ord J L C_in hL_causal hL_qrank R
  have hL_frob : frobNorm (L.submatrix (Subtype.val : I_all → Fin T) id) ≤ frobNorm L := by
    apply Real.sqrt_le_sqrt
    unfold frobNormSq
    simp only [Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_coe_sort I_all (fun i => ∑ c : Fin m, (L i c) ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR_frob : frobNorm (R.submatrix id (Subtype.val : J → Fin T)) ≤
      Real.sqrt (J.card : ℝ) * normOneToTwo R := by
    have hsq : frobNormSq (R.submatrix id (Subtype.val : J → Fin T)) ≤
        (J.card : ℝ) * (normOneToTwo R) ^ 2 := by
      calc
        frobNormSq (R.submatrix id (Subtype.val : J → Fin T))
          = ∑ j : J, colNormSq R j.1 := by unfold frobNormSq colNormSq; rw [Finset.sum_comm]; rfl
        _ ≤ ∑ _j : J, (normOneToTwo R) ^ 2 :=
            Finset.sum_le_sum fun j _ => colNormSq_le_normOneToTwo_sq R j.1
        _ = (J.card : ℝ) * (normOneToTwo R) ^ 2 := by simp
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (normOneToTwo_nonneg R)] at h1
  have hbound : tailSum ≤
      Real.sqrt (T : ℝ) * Real.sqrt (J.card : ℝ) * costFrob L R +
      Real.sqrt (I_all.card : ℝ) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
    have hprod :
        frobNorm (L.submatrix (Subtype.val : I_all → Fin T) id) *
          frobNorm (R.submatrix id (Subtype.val : J → Fin T)) ≤
        Real.sqrt (T : ℝ) * Real.sqrt (J.card : ℝ) * costFrob L R := by
      calc
        frobNorm (L.submatrix (Subtype.val : I_all → Fin T) id) *
            frobNorm (R.submatrix id (Subtype.val : J → Fin T))
          ≤ frobNorm L * (Real.sqrt (J.card : ℝ) * normOneToTwo R) :=
            mul_le_mul hL_frob hR_frob (frobNorm_nonneg _) (frobNorm_nonneg L)
        _ = Real.sqrt (T : ℝ) * Real.sqrt (J.card : ℝ) * costFrob L R := by
            unfold costFrob
            field_simp [hsqT.ne']
    linarith
  have hdiv : tailSum / Real.sqrt ((T : ℝ) * (J.card : ℝ)) ≤
      costFrob L R +
        Real.sqrt ((I_all.card : ℝ) / ((T : ℝ) * (J.card : ℝ))) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
    rw [Real.sqrt_mul hT_pos.le, div_le_iff₀ (mul_pos hsqT hsqCol)]
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul hT_pos.le]
    have hrhs :
        (costFrob L R + Real.sqrt (I_all.card : ℝ) / (Real.sqrt (T : ℝ) * Real.sqrt (J.card : ℝ)) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T))) *
        (Real.sqrt (T : ℝ) * Real.sqrt (J.card : ℝ)) =
        Real.sqrt (T : ℝ) * Real.sqrt (J.card : ℝ) * costFrob L R +
        Real.sqrt (I_all.card : ℝ) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
      field_simp [hsqT.ne', hsqCol.ne']
    rw [hrhs]
    exact hbound
  have hm_nn : 0 ≤ min 1 σ_priv := le_min zero_le_one hσ.le
  have h1 : min 1 σ_priv * (tailSum / Real.sqrt ((T : ℝ) * (J.card : ℝ))) ≤
      min 1 σ_priv * costFrob L R +
        min 1 σ_priv * (Real.sqrt ((I_all.card : ℝ) / ((T : ℝ) * (J.card : ℝ))) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T))) := by
    have := mul_le_mul_of_nonneg_left hdiv hm_nn
    linarith
  have h2 : min 1 σ_priv * costFrob L R ≤ σ_priv * costFrob L R :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (costFrob_nonneg L R)
  have h3 : min 1 σ_priv * (Real.sqrt ((I_all.card : ℝ) / ((T : ℝ) * (J.card : ℝ))) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T))) ≤
      Real.sqrt ((I_all.card : ℝ) / ((T : ℝ) * (J.card : ℝ))) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
    have hnn : 0 ≤ Real.sqrt ((I_all.card : ℝ) / ((T : ℝ) * (J.card : ℝ))) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) :=
      mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _)
    calc
      min 1 σ_priv * (Real.sqrt ((I_all.card : ℝ) / ((T : ℝ) * (J.card : ℝ))) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)))
        ≤ 1 * (Real.sqrt ((I_all.card : ℝ) / ((T : ℝ) * (J.card : ℝ))) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T))) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hnn
      _ = _ := one_mul _
  linarith

/-- **Theorem 2 (`thm:block-hankel`, "Moreover" Residual Bounds & Binary-Stream Form)**:
For any residual `Δ ∈ ℝ^{T × T}`, row set `I_all`, nonempty column set `J`:
1. `(1 / √|J|) · ‖Δ_{I_all, J}‖_F ≤ ‖Δ‖_{1→2}`;
2. Whenever `|I_all| ≤ |J|`, `(1 / √|J|) · ‖Δ_{I_all, J}‖_F ≤ ‖Δ‖_{∞→∞}`;
3. Whenever `|I_all| ≤ |J|` and `∀ x ∈ {0,1}^T, ‖Δ x‖_∞ ≤ B_bin` (`0 ≤ B_bin`),
   `(1 / √|J|) · ‖Δ_{I_all, J}‖_F ≤ ‖Δ‖_{∞→∞} ≤ 2 · B_bin`. -/
theorem theorem2_block_hankel_moreover {T : ℕ}
    (Δ : Matrix (Fin T) (Fin T) ℝ) (I_all J : Finset (Fin T)) (hJ_ne : J.Nonempty) :
    (1 / Real.sqrt (J.card : ℝ)) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) ≤
      normOneToTwo Δ ∧
    (I_all.card ≤ J.card →
      (1 / Real.sqrt (J.card : ℝ)) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) ≤
        normInfToInf Δ) ∧
    (I_all.card ≤ J.card → ∀ B_bin : ℝ, 0 ≤ B_bin →
      (∀ (x : Fin T → ℝ), (∀ j, x j = 0 ∨ x j = 1) → ∀ i : Fin T, |(Δ *ᵥ x) i| ≤ B_bin) →
      (1 / Real.sqrt (J.card : ℝ)) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) ≤
        2 * B_bin) := by
  have hsqCol : 0 < Real.sqrt (J.card : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hJ_ne.card_pos)
  have h1 : (1 / Real.sqrt (J.card : ℝ)) *
      frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) ≤
      normOneToTwo Δ := by
    rw [one_div, inv_mul_le_iff₀ hsqCol]
    exact frobNorm_submatrix_le_sqrt_col_mul_normOneToTwo Δ I_all J
  have h2 : I_all.card ≤ J.card →
      (1 / Real.sqrt (J.card : ℝ)) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) ≤
        normInfToInf Δ := by
    intro hle
    rw [one_div, inv_mul_le_iff₀ hsqCol]
    have hrow := frobNorm_submatrix_le_sqrt_row_mul_normInfToInf Δ I_all J
    have hsq_le : Real.sqrt (I_all.card : ℝ) ≤ Real.sqrt (J.card : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hle)
    exact hrow.trans (mul_le_mul_of_nonneg_right hsq_le (normInfToInf_nonneg Δ))
  refine ⟨h1, h2, fun hle B_bin hB hbin => ?_⟩
  exact (h2 hle).trans (normInfToInf_le_two_mul_of_binary Δ B_bin hB hbin)

/-- **Theorem 2 (`thm:block-hankel`, `minStateDim` Formulation — `ℓ_∞` and Frobenius)**:
Restates `theorem2_block_hankel_inf` and `theorem2_block_hankel_frob` directly in terms of the
minimal causal state dimension `minStateDim L id C_in ≤ s` via Theorem 1. -/
theorem theorem2_block_hankel_minStateDim {T m B s : ℕ} (hT : 0 < T) (hB : 0 < B)
    (A : Matrix (Fin T) (Fin T) ℝ)
    (I : Fin B → Finset (Fin T))
    (hI_ne : ∀ b : Fin B, (I b).Nonempty)
    (hI_ord : ∀ b₁ b₂ : Fin B, b₁ < b₂ → ∀ i₁ ∈ I b₁, ∀ i₂ ∈ I b₂, i₁ < i₂)
    (J : Finset (Fin T)) (hJ_ne : J.Nonempty)
    (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T)
    (hL_causal : IsCausal L id C_in) (hL_state : minStateDim L id C_in ≤ s)
    (R : Matrix (Fin m) (Fin T) ℝ) {σ_priv : ℝ} (hσ : 0 < σ_priv) :
    let Δ := A - L * R
    let I_all := Finset.univ.biUnion I
    let tailSum := ∑ b : Fin B,
      tailSingularSum (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) s
    min 1 σ_priv * (tailSum / Real.sqrt ((I_all.card : ℝ) * (J.card : ℝ))) ≤
      σ_priv * costInf L R +
        (1 / Real.sqrt (J.card : ℝ)) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) ∧
    min 1 σ_priv * (tailSum / Real.sqrt ((T : ℝ) * (J.card : ℝ))) ≤
      σ_priv * costFrob L R +
        Real.sqrt ((I_all.card : ℝ) / ((T : ℝ) * (J.card : ℝ))) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) := by
  rw [theorem1_minimal_realization hL_causal] at hL_state
  exact ⟨theorem2_block_hankel_inf hB A I hI_ne hI_ord J hJ_ne L C_in hL_causal hL_state R hσ,
         theorem2_block_hankel_frob hT A I hI_ne hI_ord J hJ_ne L C_in hL_causal hL_state R hσ⟩

/-- For any matrix `M` with `M * Mᵀ = c • I` (`c ≥ 0`), all singular values equal `√c`, so
`tailSingularSum M s = ((Fintype.card m - s : ℕ) : ℝ) * √c`. -/
lemma tailSingularSum_of_mul_transpose_eq_smul_one {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℝ) {c : ℝ} (_hc : 0 ≤ c) (hMM : M * Mᵀ = c • (1 : Matrix m m ℝ)) (s : ℕ) :
    tailSingularSum M s = ((Fintype.card m - s : ℕ) : ℝ) * Real.sqrt c := by
  have hval : ∀ k : Fin (Fintype.card m), singularValues M k = Real.sqrt c := by
    intro k
    unfold singularValues
    congr 1
    have hH := (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
    have h1 := hH.eigenvalues_eq (e k)
    have heig : hH.eigenvalues (e k) = hH.eigenvalues₀ k := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [← heig, h1]
    have hMM' : M * Mᴴ = c • (1 : Matrix m m ℝ) := by simpa using hMM
    let uk : m → ℝ := ⇑(hH.eigenvectorBasis (e k))
    have hmul : (M * Mᴴ) *ᵥ uk = c • uk := by
      rw [hMM', Matrix.smul_mulVec, Matrix.one_mulVec]
    have hnorm : uk ⬝ᵥ uk = 1 := by
      have horth := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal (e k) (e k)
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      simpa [uk] using horth
    change RCLike.re (star uk ⬝ᵥ (M * Mᴴ) *ᵥ uk) = c
    rw [hmul, dotProduct_smul]
    simp [hnorm]
  unfold tailSingularSum
  simp_rw [hval]
  have hcard : (Finset.univ.filter (fun k : Fin (Fintype.card m) => s ≤ (k : ℕ))).card =
      Fintype.card m - s := by
    by_cases hs : s ≤ Fintype.card m
    · let g : Fin (Fintype.card m - s) → Fin (Fintype.card m) := fun j => ⟨s + (j : ℕ), by omega⟩
      have hg_inj : Function.Injective g := fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [g] at this; omega)
      rw [show Finset.univ.filter (fun k : Fin (Fintype.card m) => s ≤ (k : ℕ)) =
          Finset.image g Finset.univ by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
        constructor
        · intro hk; exact ⟨⟨(k : ℕ) - s, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨j, rfl⟩; dsimp; omega]
      rw [Finset.card_image_of_injective _ hg_inj]
      simp
    · have hempty : Finset.univ.filter (fun k : Fin (Fintype.card m) => s ≤ (k : ℕ)) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hempty, Finset.card_empty]
      omega
  calc
    ∑ k : Fin (Fintype.card m), (if s ≤ (k : ℕ) then Real.sqrt c else 0)
      = ∑ _k ∈ Finset.univ.filter (fun k : Fin (Fintype.card m) => s ≤ (k : ℕ)), Real.sqrt c := by
          rw [Finset.sum_filter]
    _ = ((Fintype.card m - s : ℕ) : ℝ) * Real.sqrt c := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- **Theorem 3 (`thm:separation-toeplitz`, Parts (2)–(3) — `0/1` Interleaved Toeplitz Lower Bounds)**:
For the `0/1` lower-triangular Toeplitz matrix `A_T^{(r)}`, setting `B := T / (2r)` (`B > 0`),
`T₀ := 2 B r`, every `s`-state causal noise correlator `L` (`qrank L id C_in ≤ s`), every
(possibly non-causal) `R`, and every `σ > 0`, writing `Δ := A_T^{(r)} - L * R` and
`ℬ(Δ) := min(‖Δ‖_{1→2}, ‖Δ‖_{∞→∞})`:
1. `σ · ℰ_∞(L, R) + ℬ(Δ) ≥ min(1, σ) · max(0, 1 - s/r) · √(T₀ / (2r))`,
2. `σ · ℰ_F(L, R) + √(T₀ / (2T)) · ℬ(Δ) ≥ √(T₀ / T) · (min(1, σ) / √2) · max(0, 1 - s/r) · √(T₀ / (2r))`. -/
theorem theorem3_interleaved_toeplitz {T m r s : ℕ} (hr : 0 < r)
    (hB_pos : 0 < T / (2 * r))
    (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T)
    (hL_causal : IsCausal L id C_in) (hL_qrank : qrank L id C_in ≤ s)
    (R : Matrix (Fin m) (Fin T) ℝ) {σ_priv : ℝ} (hσ : 0 < σ_priv) :
    let A := interleavedPrefixSum T r
    let Δ := A - L * R
    let B := T / (2 * r)
    let T₀ := 2 * B * r
    let bias := min (normOneToTwo Δ) (normInfToInf Δ)
    min 1 σ_priv * max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt ((T₀ : ℝ) / (2 * (r : ℝ))) ≤
      σ_priv * costInf L R + bias ∧
    Real.sqrt ((T₀ : ℝ) / (T : ℝ)) * (min 1 σ_priv / Real.sqrt 2) *
        max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt ((T₀ : ℝ) / (2 * (r : ℝ))) ≤
      σ_priv * costFrob L R + Real.sqrt ((T₀ : ℝ) / (2 * (T : ℝ))) * bias := by
  intro A Δ B T₀ bias
  have hT₀_le : T₀ ≤ T := by
    dsimp [T₀, B]
    have h1 := Nat.div_mul_le_self T (2 * r)
    linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT₀_le
  let k : ℕ := B * r
  have hk_pos : 0 < k := Nat.mul_pos hB_pos hr
  have h2k_eq : 2 * k = T₀ := by dsimp [k, T₀]; ring
  have h2k_le : 2 * k ≤ T := by omega
  -- Define column set `J = {0, ..., k - 1}` and `B` consecutive row blocks `I_b = [k + b*r, k + (b+1)*r)`.
  let J : Finset (Fin T) := Finset.univ.filter (fun j : Fin T => (j : ℕ) < k)
  let I : Fin B → Finset (Fin T) := fun b =>
    Finset.univ.filter (fun i : Fin T => k + (b : ℕ) * r ≤ (i : ℕ) ∧ (i : ℕ) < k + ((b : ℕ) + 1) * r)
  have hJ_card : J.card = k := by
    rw [show J = Finset.image (fun j : Fin k => Fin.castLE (by omega : k ≤ T) j) Finset.univ by
      ext j
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
      · rintro ⟨x, rfl⟩; exact x.isLt]
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective _)]
    simp
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by rw [hJ_card]; exact hk_pos)
  have hI_card : ∀ b : Fin B, (I b).card = r := by
    intro b
    have hbound : k + ((b : ℕ) + 1) * r ≤ T := by
      have hb : (b : ℕ) + 1 ≤ B := b.isLt
      have h1 : ((b : ℕ) + 1) * r ≤ B * r := Nat.mul_le_mul_right r hb
      dsimp [k] at h2k_le ⊢
      omega
    let f : Fin r → Fin T := fun t => ⟨k + (b : ℕ) * r + (t : ℕ), by
      have ht := t.isLt
      have : (b : ℕ) * r + r = ((b : ℕ) + 1) * r := by ring
      omega⟩
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ h
      have hval := congrArg Fin.val h
      dsimp [f] at hval
      exact Fin.ext (by omega)
    rw [show I b = Finset.image f Finset.univ by
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      constructor
      · intro ⟨h1, h2⟩
        have hlt : (i : ℕ) - (k + (b : ℕ) * r) < r := by
          have : (b : ℕ) * r + r = ((b : ℕ) + 1) * r := by ring
          omega
        refine ⟨⟨(i : ℕ) - (k + (b : ℕ) * r), hlt⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨t, rfl⟩
        have : (b : ℕ) * r + r = ((b : ℕ) + 1) * r := by ring
        have ht := t.isLt
        dsimp; omega]
    rw [Finset.card_image_of_injective _ hf_inj]
    simp
  have hI_ne : ∀ b : Fin B, (I b).Nonempty := fun b =>
    Finset.card_pos.mp (by rw [hI_card b]; exact hr)
  have hI_ord : ∀ b₁ b₂ : Fin B, b₁ < b₂ → ∀ i₁ ∈ I b₁, ∀ i₂ ∈ I b₂, i₁ < i₂ := by
    intro b₁ b₂ hlt i₁ hi₁ i₂ hi₂
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hb : ((b₁ : ℕ) + 1) * r ≤ (b₂ : ℕ) * r := Nat.mul_le_mul_right r hlt
    exact Fin.lt_def.mpr (by omega)
  -- Each block `M_b = A_{I_b, J}` satisfies `M_b * M_bᵀ = B • 1`!
  have hMb_tail : ∀ b : Fin B,
      tailSingularSum (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) s =
        ((r - s : ℕ) : ℝ) * Real.sqrt (B : ℝ) := by
    intro b
    let Mb := A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)
    have hMM : Mb * Mbᵀ = (B : ℝ) • (1 : Matrix (I b) (I b) ℝ) := by
      ext i₁ i₂
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hi₁ := (Finset.mem_filter.mp i₁.2).2
      have hi₂ := (Finset.mem_filter.mp i₂.2).2
      by_cases heq : i₁ = i₂
      · subst heq
        simp only [↓reduceIte, mul_one]
        -- Count `j ∈ J` (i.e. `0 ≤ j < B * r`) with `(i₁ - j) % r = 0`, which is `j % r = i₁ % r`: exactly `B`!
        let r₀ : ℕ := (i₁.1 : ℕ) % r
        have hr₀ : r₀ < r := Nat.mod_lt _ hr
        let g : Fin B → J := fun q =>
          ⟨⟨(q : ℕ) * r + r₀, by
            have hq : (q : ℕ) + 1 ≤ B := q.isLt
            have h1 : (q : ℕ) * r + r ≤ B * r := by
              have : (q : ℕ) * r + r = ((q : ℕ) + 1) * r := by ring
              rw [this]; exact Nat.mul_le_mul_right r hq
            dsimp [k] at h2k_le ⊢
            omega⟩, by
            simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
            have hq : (q : ℕ) + 1 ≤ B := q.isLt
            have h1 : (q : ℕ) * r + r ≤ B * r := by
              have : (q : ℕ) * r + r = ((q : ℕ) + 1) * r := by ring
              rw [this]; exact Nat.mul_le_mul_right r hq
            dsimp [k]; omega⟩
        have hg_inj : Function.Injective g := by
          intro q₁ q₂ h
          have hval : (q₁ : ℕ) * r + r₀ = (q₂ : ℕ) * r + r₀ := congrArg (fun x => (x.1 : ℕ)) h
          have hqeq : (q₁ : ℕ) * r = (q₂ : ℕ) * r := by omega
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hr hqeq)
        have hterm : ∀ j : J, Mb i₁ j * Mbᵀ j i₁ = if j ∈ Finset.image g Finset.univ then (1 : ℝ) else 0 := by
          intro j
          have hj : (j.1 : ℕ) < k := (Finset.mem_filter.mp j.2).2
          have hji : (j.1 : ℕ) ≤ (i₁.1 : ℕ) := by omega
          simp only [Mb, Matrix.transpose_apply, Matrix.submatrix_apply, A, interleavedPrefixSum,
            hji, true_and]
          have hiff : ((i₁.1 : ℕ) - (j.1 : ℕ)) % r = 0 ↔ j ∈ Finset.image g Finset.univ := by
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · intro hmod
              have hmod_eq : (j.1 : ℕ) % r = r₀ := by
                have hsub := Nat.sub_add_cancel hji
                have h1 : ((i₁.1 : ℕ) - (j.1 : ℕ) + (j.1 : ℕ)) % r = (i₁.1 : ℕ) % r := by rw [hsub]
                rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod] at h1
                exact h1
              have hqlt : (j.1 : ℕ) / r < B := by
                exact (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [k] using hj)
              refine ⟨⟨(j.1 : ℕ) / r, hqlt⟩, Subtype.ext (Fin.ext ?_)⟩
              change (j.1 : ℕ) / r * r + r₀ = (j.1 : ℕ)
              rw [← hmod_eq, mul_comm, Nat.div_add_mod]
            · rintro ⟨q, hq⟩
              have hjval : (j.1 : ℕ) = (q : ℕ) * r + r₀ := (congrArg (fun x => (x.1 : ℕ)) hq).symm
              have hdiv : (i₁.1 : ℕ) = r * ((i₁.1 : ℕ) / r) + r₀ := (Nat.div_add_mod _ _).symm
              have hsub : (i₁.1 : ℕ) - (j.1 : ℕ) = ((i₁.1 : ℕ) / r - (q : ℕ)) * r := by
                have hle_q : (q : ℕ) ≤ (i₁.1 : ℕ) / r := by
                  have h1 : (q : ℕ) * r ≤ r * ((i₁.1 : ℕ) / r) := by omega
                  rw [mul_comm r] at h1
                  exact Nat.le_of_mul_le_mul_right h1 hr
                rw [Nat.sub_mul]
                have : r * ((i₁.1 : ℕ) / r) = ((i₁.1 : ℕ) / r) * r := mul_comm _ _
                omega
              rw [hsub, Nat.mul_mod_left]
          by_cases hmod : ((i₁.1 : ℕ) - (j.1 : ℕ)) % r = 0
          · simp [hmod, hiff.mp hmod]
          · simp [hmod, mt hiff.mpr hmod]
        simp_rw [hterm]
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
      · simp only [heq, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : (j.1 : ℕ) < k := (Finset.mem_filter.mp j.2).2
        have hji₁ : (j.1 : ℕ) ≤ (i₁.1 : ℕ) := by omega
        have hji₂ : (j.1 : ℕ) ≤ (i₂.1 : ℕ) := by omega
        simp only [Mb, Matrix.transpose_apply, Matrix.submatrix_apply, A, interleavedPrefixSum,
          hji₁, hji₂, true_and]
        -- Since `i₁ ≠ i₂` both lie in a block of width `r`, they cannot be congruent mod `r`!
        by_cases h1 : ((i₁.1 : ℕ) - (j.1 : ℕ)) % r = 0
        · have h2 : ((i₂.1 : ℕ) - (j.1 : ℕ)) % r ≠ 0 := by
            intro h2
            have hm1 : (i₁.1 : ℕ) % r = (j.1 : ℕ) % r := by
              have hsub := Nat.sub_add_cancel hji₁
              have := congrArg (· % r) hsub
              rw [Nat.add_mod, h1, zero_add, Nat.mod_mod] at this
              exact this.symm
            have hm2 : (i₂.1 : ℕ) % r = (j.1 : ℕ) % r := by
              have hsub := Nat.sub_add_cancel hji₂
              have := congrArg (· % r) hsub
              rw [Nat.add_mod, h2, zero_add, Nat.mod_mod] at this
              exact this.symm
            have hne_val : (i₁.1 : ℕ) ≠ (i₂.1 : ℕ) := fun h => heq (Subtype.ext (Fin.ext h))
            have hbase : k + (b : ℕ) * r + r = k + ((b : ℕ) + 1) * r := by ring
            have hdiff_lt : (i₁.1 : ℕ) - (i₂.1 : ℕ) < r ∧ (i₂.1 : ℕ) - (i₁.1 : ℕ) < r := by omega
            have hm12 : (i₁.1 : ℕ) % r = (i₂.1 : ℕ) % r := hm1.trans hm2.symm
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · have hsub_mod : ((i₂.1 : ℕ) - (i₁.1 : ℕ)) % r = 0 := by
                have hsub := Nat.sub_add_cancel (Nat.le_of_lt hlt)
                have hdiv1 := Nat.div_add_mod (i₁.1 : ℕ) r
                have hdiv2 := Nat.div_add_mod (i₂.1 : ℕ) r
                have hqle : (i₁.1 : ℕ) / r ≤ (i₂.1 : ℕ) / r := Nat.div_le_div_right (Nat.le_of_lt hlt)
                have hdiff : (i₂.1 : ℕ) - (i₁.1 : ℕ) = r * ((i₂.1 : ℕ) / r - (i₁.1 : ℕ) / r) := by
                  rw [Nat.mul_sub]; omega
                rw [hdiff, Nat.mul_mod_right]
              have : (i₂.1 : ℕ) - (i₁.1 : ℕ) = 0 := by
                rw [Nat.mod_eq_of_lt hdiff_lt.2] at hsub_mod; exact hsub_mod
              omega
            · have hsub_mod : ((i₁.1 : ℕ) - (i₂.1 : ℕ)) % r = 0 := by
                have hdiv1 := Nat.div_add_mod (i₁.1 : ℕ) r
                have hdiv2 := Nat.div_add_mod (i₂.1 : ℕ) r
                have hqle : (i₂.1 : ℕ) / r ≤ (i₁.1 : ℕ) / r := Nat.div_le_div_right (Nat.le_of_lt hgt)
                have hdiff : (i₁.1 : ℕ) - (i₂.1 : ℕ) = r * ((i₁.1 : ℕ) / r - (i₂.1 : ℕ) / r) := by
                  rw [Nat.mul_sub]; omega
                rw [hdiff, Nat.mul_mod_right]
              have : (i₁.1 : ℕ) - (i₂.1 : ℕ) = 0 := by
                rw [Nat.mod_eq_of_lt hdiff_lt.1] at hsub_mod; exact hsub_mod
              omega
          simp [h2]
        · simp [h1]
    rw [tailSingularSum_of_mul_transpose_eq_smul_one Mb (Nat.cast_nonneg B) hMM s]
    simp [Fintype.card_coe, hI_card b]
  -- Evaluate `I_all.card = k` and `tailSum = B * (r - s) * √B`.
  let I_all := Finset.univ.biUnion I
  have hI_disj : Pairwise (fun b₁ b₂ => Disjoint (I b₁) (I b₂)) := by
    intro b₁ b₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl i (hI_ord b₁ b₂ hlt i hi₁ i hi₂)
    · exact lt_irrefl i (hI_ord b₂ b₁ hgt i hi₂ i hi₁)
  have hIall_card : I_all.card = k := by
    rw [Finset.card_biUnion (fun b₁ _ b₂ _ hne => hI_disj hne)]
    simp [hI_card, k]
  have htailSum : (∑ b : Fin B,
      tailSingularSum (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) s) =
      (B : ℝ) * ((r - s : ℕ) : ℝ) * Real.sqrt (B : ℝ) := by
    simp_rw [hMb_tail]
    simp [mul_assoc]
  have hbias_frob :
      (1 / Real.sqrt (J.card : ℝ)) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) ≤ bias := by
    have hsqJ : 0 < Real.sqrt (J.card : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hJ_ne.card_pos)
    refine le_min ?_ ?_
    · have h1 := frobNorm_submatrix_le_sqrt_col_mul_normOneToTwo Δ I_all J
      rw [one_div, inv_mul_le_iff₀ hsqJ]
      exact h1
    · have h2 := frobNorm_submatrix_le_sqrt_row_mul_normInfToInf Δ I_all J
      rw [hIall_card, ← hJ_card] at h2
      rw [one_div, inv_mul_le_iff₀ hsqJ]
      exact h2
  have hfrac_rs : max (0 : ℝ) (1 - (s : ℝ) / (r : ℝ)) = ((r - s : ℕ) : ℝ) / (r : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    by_cases hsr : s ≤ r
    · rw [Nat.cast_sub hsr, sub_div, div_self hr_pos.ne']
      exact max_eq_right (by
        have : (s : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (Nat.cast_le.mpr hsr)
        linarith)
    · have h0 : r - s = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt (not_le.mp hsr))
      rw [h0, Nat.cast_zero, zero_div]
      exact max_eq_left (by
        have : 1 ≤ (s : ℝ) / (r : ℝ) := (one_le_div hr_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt (not_le.mp hsr)))
        linarith)
  have hT₀_div : (T₀ : ℝ) / (2 * (r : ℝ)) = (B : ℝ) := by
    have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    dsimp [T₀]
    push_cast
    field_simp [hr_ne]
  -- Part 1: `ℓ_∞` bound from Theorem 2.
  have hinf := theorem2_block_hankel_inf hB_pos A I hI_ne hI_ord J hJ_ne L C_in hL_causal hL_qrank R hσ
  have hinf_lhs :
      (∑ b : Fin B,
        tailSingularSum (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) s) /
      Real.sqrt ((I_all.card : ℝ) * (J.card : ℝ)) =
      max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt ((T₀ : ℝ) / (2 * (r : ℝ))) := by
    rw [htailSum, hIall_card, hJ_card, hfrac_rs, hT₀_div]
    have hk_cast : (k : ℝ) = (B : ℝ) * (r : ℝ) := by dsimp [k]; push_cast; rfl
    have hB_ne : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB_pos).ne'
    have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
    rw [Real.sqrt_mul_self (Nat.cast_nonneg k), hk_cast]
    field_simp [hB_ne, hr_ne]
  have hpart1 :
      min 1 σ_priv * max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt ((T₀ : ℝ) / (2 * (r : ℝ))) ≤
      σ_priv * costInf L R + bias := by
    dsimp only at hinf
    rw [hinf_lhs] at hinf
    linarith
  -- Part 2: Frobenius bound from Theorem 2.
  have hfrob := theorem2_block_hankel_frob hT_pos A I hI_ne hI_ord J hJ_ne L C_in hL_causal hL_qrank R hσ
  have hfrob_lhs :
      min 1 σ_priv * ((∑ b : Fin B,
        tailSingularSum (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) s) /
        Real.sqrt ((T : ℝ) * (J.card : ℝ))) =
      Real.sqrt ((T₀ : ℝ) / (T : ℝ)) * (min 1 σ_priv / Real.sqrt 2) *
        max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt ((T₀ : ℝ) / (2 * (r : ℝ))) := by
    rw [htailSum, hJ_card, hfrac_rs, hT₀_div]
    have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hB_posR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
    have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hk_cast : (k : ℝ) = (B : ℝ) * (r : ℝ) := by dsimp [k]; push_cast; rfl
    have hT₀_cast : (T₀ : ℝ) = 2 * ((B : ℝ) * (r : ℝ)) := by dsimp [T₀]; push_cast; ring
    rw [hk_cast, hT₀_cast, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul hT_posR.le]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqT : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_posR).ne'
    have hsqBr : Real.sqrt ((B : ℝ) * (r : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hB_posR hr_posR)).ne'
    have hsqBr_sq : Real.sqrt ((B : ℝ) * (r : ℝ)) * Real.sqrt ((B : ℝ) * (r : ℝ)) = (B : ℝ) * (r : ℝ) :=
      Real.mul_self_sqrt (mul_pos hB_posR hr_posR).le
    field_simp [hsq2, hsqT, hsqBr, hr_posR.ne']
    nlinarith [hsqBr_sq]
  have hfrob_bias :
      Real.sqrt ((I_all.card : ℝ) / ((T : ℝ) * (J.card : ℝ))) *
        frobNorm (Δ.submatrix (Subtype.val : I_all → Fin T) (Subtype.val : J → Fin T)) ≤
      Real.sqrt ((T₀ : ℝ) / (2 * (T : ℝ))) * bias := by
    have hcoeff :
        Real.sqrt ((I_all.card : ℝ) / ((T : ℝ) * (J.card : ℝ))) =
        Real.sqrt ((T₀ : ℝ) / (2 * (T : ℝ))) * (1 / Real.sqrt (J.card : ℝ)) := by
      have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
      have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hT₀_2k : (T₀ : ℝ) = 2 * (k : ℝ) := by dsimp [T₀, k]; push_cast; ring
      rw [hIall_card, hJ_card, hT₀_2k]
      rw [Real.sqrt_div hk_posR.le, Real.sqrt_mul hT_posR.le,
          Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsqT : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_posR).ne'
      have hsqk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_posR).ne'
      field_simp [hsq2, hsqT, hsqk]
    rw [hcoeff, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbias_frob (Real.sqrt_nonneg _)
  have hpart2 :
      Real.sqrt ((T₀ : ℝ) / (T : ℝ)) * (min 1 σ_priv / Real.sqrt 2) *
        max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt ((T₀ : ℝ) / (2 * (r : ℝ))) ≤
      σ_priv * costFrob L R + Real.sqrt ((T₀ : ℝ) / (2 * (T : ℝ))) * bias := by
    dsimp only at hfrob
    rw [hfrob_lhs] at hfrob
    linarith
  exact ⟨hpart1, hpart2⟩

/-! #### Theorem 3, Part (1) & Quantitative Streaming-vs-Unconstrained Separation -/

/-- Central binomial coefficients `c_k = (2k - 1)!! / (2k)!!` in `(1 - z)^{-1/2} = ∑ c_k z^k`. -/
noncomputable def centralBinomCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 => centralBinomCoeff k * ((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 2 : ℕ) : ℝ)

lemma centralBinomCoeff_nonneg (k : ℕ) : 0 ≤ centralBinomCoeff k := by
  induction k with
  | zero => simp [centralBinomCoeff]
  | succ k ih =>
    simp only [centralBinomCoeff]
    positivity

/-- **Tightened Central Binomial Bound** (Proposition A.1, Step 2 & Theorem 4, Step 2):
`c_k² ≤ 1 / (3k + 1) ≤ 1 / (2k + 1)` for every `k ≥ 0`. -/
theorem centralBinomCoeff_sq_le (k : ℕ) :
    (centralBinomCoeff k) ^ 2 ≤ 1 / ((3 * k + 1 : ℕ) : ℝ) ∧
    (centralBinomCoeff k) ^ 2 ≤ 1 / ((2 * k + 1 : ℕ) : ℝ) := by
  have htight : ∀ m : ℕ, (centralBinomCoeff m) ^ 2 ≤ 1 / ((3 * m + 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp [centralBinomCoeff]
    | succ m ih =>
      simp only [centralBinomCoeff]
      have hden1 : (0 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) := by positivity
      have hden2 : (0 : ℝ) < ((3 * m + 1 : ℕ) : ℝ) := by positivity
      have hden3 : (0 : ℝ) < ((3 * (m + 1) + 1 : ℕ) : ℝ) := by positivity
      have hratio : (((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)) ^ 2 ≤
          ((3 * m + 1 : ℕ) : ℝ) / ((3 * (m + 1) + 1 : ℕ) : ℝ) := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hden1) hden3]
        push_cast
        have hdiff : ((2 * (m : ℝ) + 2) ^ 2 * (3 * (m : ℝ) + 1)) -
            ((2 * (m : ℝ) + 1) ^ 2 * (3 * ((m : ℝ) + 1) + 1)) = (m : ℝ) := by ring
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc
        (centralBinomCoeff m * ((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)) ^ 2
          = (centralBinomCoeff m) ^ 2 * (((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)) ^ 2 := by ring
        _ ≤ (1 / ((3 * m + 1 : ℕ) : ℝ)) * (((3 * m + 1 : ℕ) : ℝ) / ((3 * (m + 1) + 1 : ℕ) : ℝ)) :=
            mul_le_mul ih hratio (sq_nonneg _) (by positivity)
        _ = 1 / ((3 * (m + 1) + 1 : ℕ) : ℝ) := by field_simp [hden2.ne']
  have h1 := htight k
  refine ⟨h1, le_trans h1 ?_⟩
  refine one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ)) ?_
  exact_mod_cast (show 2 * k + 1 ≤ 3 * k + 1 by omega)

/-- **Central Binomial Convolution Identity**: `∑_{k=0}^n c_k c_{n-k} = 1` for every `n : ℕ`.
Proved by applying Leibniz's rule (`iteratedDeriv_mul`) at `x = 0` to
`(1 - x)^{-1/2} · (1 - x)^{-1/2} = (1 - x)^{-1}`. -/
theorem centralBinomCoeff_conv (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), centralBinomCoeff k * centralBinomCoeff (n - k) = 1 := by
  let f : ℝ → ℝ := fun t => (1 - t) ^ (-(1 / 2 : ℝ))
  let g : ℝ → ℝ := fun t => (1 - t)⁻¹
  have hderiv_f : ∀ (k : ℕ) (x : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
      iteratedDeriv k f x =
        (k.factorial : ℝ) * centralBinomCoeff k * (1 - x) ^ (-(k : ℝ) - 1 / 2) := by
    intro k
    induction k with
    | zero =>
      intro x _
      simp [f, centralBinomCoeff]
    | succ k ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k f =ᶠ[nhds x]
          fun t : ℝ => (k.factorial : ℝ) * centralBinomCoeff k * (1 - t) ^ (-(k : ℝ) - 1 / 2) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        exact ih t ht
      rw [hev.deriv_eq]
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (-(k : ℝ) - 1 / 2))
          ((-(k : ℝ) - 1 / 2) * (1 - x) ^ (-(k : ℝ) - 1 / 2 - 1) * (-1)) x := by
        convert hd1.rpow_const (p := -(k : ℝ) - 1 / 2) (Or.inl h1x) using 1
        ring
      have hd3 := hd2.const_mul ((k.factorial : ℝ) * centralBinomCoeff k)
      rw [hd3.deriv]
      have hexp : -(k : ℝ) - 1 / 2 - 1 = -(((k + 1 : ℕ) : ℝ)) - 1 / 2 := by push_cast; ring
      rw [hexp, Nat.factorial_succ, centralBinomCoeff]
      have hden : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hden]
      ring
  have hderiv_g : ∀ (k : ℕ) (x : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
      iteratedDeriv k g x = (k.factorial : ℝ) * (1 - x) ^ (-(k : ℝ) - 1) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hpos : 0 < 1 - x := by linarith [hx.2]
      simp [g, Real.rpow_neg_one]
    | succ k ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k g =ᶠ[nhds x]
          fun t : ℝ => (k.factorial : ℝ) * (1 - t) ^ (-(k : ℝ) - 1) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        exact ih t ht
      rw [hev.deriv_eq]
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (-(k : ℝ) - 1))
          ((-(k : ℝ) - 1) * (1 - x) ^ (-(k : ℝ) - 1 - 1) * (-1)) x := by
        convert hd1.rpow_const (p := -(k : ℝ) - 1) (Or.inl h1x) using 1
        ring
      have hd3 := hd2.const_mul (k.factorial : ℝ)
      rw [hd3.deriv]
      have hexp : -(k : ℝ) - 1 - 1 = -(((k + 1 : ℕ) : ℝ)) - 1 := by push_cast; ring
      rw [hexp, Nat.factorial_succ]
      push_cast; ring
  have hfg : f * f =ᶠ[nhds (0 : ℝ)] g := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
    have hpos : 0 < 1 - t := by linarith [ht.2]
    change (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) = (1 - t)⁻¹
    rw [← Real.rpow_add hpos]
    norm_num [Real.rpow_neg_one]
  have hcont : ContDiffAt ℝ n f 0 := by
    have hsub : ContDiffAt ℝ n (fun t : ℝ => 1 - t) 0 :=
      contDiffAt_const.sub contDiffAt_id
    exact hsub.rpow_const_of_ne (by norm_num)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmul : iteratedDeriv n (f * f) 0 = iteratedDeriv n g 0 := hfg.iteratedDeriv_eq n
  rw [iteratedDeriv_mul hcont hcont, hderiv_g n 0 h0_mem] at hmul
  simp only [sub_zero, Real.one_rpow, mul_one] at hmul
  have hsum_eq :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * iteratedDeriv k f 0 * iteratedDeriv (n - k) f 0 =
      (n.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1), centralBinomCoeff k * centralBinomCoeff (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hderiv_f k 0 h0_mem, hderiv_f (n - k) 0 h0_mem]
    simp only [sub_zero, Real.one_rpow, mul_one]
    have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    calc
      (n.choose k : ℝ) * ((k.factorial : ℝ) * centralBinomCoeff k) *
          (((n - k).factorial : ℝ) * centralBinomCoeff (n - k))
        = ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) *
            (centralBinomCoeff k * centralBinomCoeff (n - k)) := by ring
      _ = (n.factorial : ℝ) * (centralBinomCoeff k * centralBinomCoeff (n - k)) := by rw [hch]
  rw [hsum_eq] at hmul
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ hfac_ne (by linarith)

/-- Logarithmic upper bound on the partial sum of squared central binomial coefficients:
for every `n ≥ 1`, `∑_{k=0}^{n-1} c_k² ≤ 1 + (1 / 2) · log n`. -/
lemma sum_centralBinomCoeff_sq_le_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2 ≤ 1 + (1 / 2) * Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp [centralBinomCoeff]
    · rw [Finset.sum_range_succ]
      have ihm := ih (by omega)
      have hck : (centralBinomCoeff (m + 1)) ^ 2 ≤ 1 / ((3 * (m + 1) + 1 : ℕ) : ℝ) :=
        (centralBinomCoeff_sq_le (m + 1)).1
      have hden : (0 : ℝ) < (m + 2 : ℝ) := by positivity
      have hstep1 : 1 / ((3 * (m + 1) + 1 : ℕ) : ℝ) ≤ (1 / 2) * (1 / (m + 2 : ℝ)) := by
        rw [show (1 / 2 : ℝ) * (1 / (m + 2 : ℝ)) = 1 / (2 * (m + 2 : ℝ)) by field_simp [hden.ne']]
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast; linarith
      have hlog_step : 1 / (m + 2 : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
        rw [Real.log_div hm1.ne' hm2.ne'] at h1
        have h2 : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -(1 / (m + 2 : ℝ)) := by
          push_cast; field_simp [hden.ne']; ring
        linarith
      have hpush : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hpush]
      linarith

/-- Explicit lower-triangular Toeplitz square-root factor `P_T^{1/2}` of the prefix-sum matrix:
`(P_T^{1/2})_{i,j} = c_{i - j}` for `j ≤ i`, else `0`. -/
noncomputable def prefixSumSqrt (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  lowerToeplitz T centralBinomCoeff

/-- Exact factorization `P_T^{1/2} * P_T^{1/2} = P_T`. -/
theorem prefixSumSqrt_mul_self (T : ℕ) :
    prefixSumSqrt T * prefixSumSqrt T = prefixSum T := by
  ext i j
  rw [Matrix.mul_apply]
  unfold prefixSumSqrt lowerToeplitz prefixSum
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · simp only [hji, ↓reduceIte]
    let d : ℕ := (i : ℕ) - (j : ℕ)
    have hsum :
        ∑ l : Fin T,
          (if (l : ℕ) ≤ (i : ℕ) then centralBinomCoeff ((i : ℕ) - (l : ℕ)) else 0) *
          (if (j : ℕ) ≤ (l : ℕ) then centralBinomCoeff ((l : ℕ) - (j : ℕ)) else 0) =
        ∑ k ∈ Finset.range (d + 1), centralBinomCoeff (d - k) * centralBinomCoeff k := by
      let S := Finset.univ.filter (fun l : Fin T => (j : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) ≤ (i : ℕ))
      have h1 :
          ∑ l : Fin T,
            (if (l : ℕ) ≤ (i : ℕ) then centralBinomCoeff ((i : ℕ) - (l : ℕ)) else 0) *
            (if (j : ℕ) ≤ (l : ℕ) then centralBinomCoeff ((l : ℕ) - (j : ℕ)) else 0) =
          ∑ l ∈ S, centralBinomCoeff ((i : ℕ) - (l : ℕ)) * centralBinomCoeff ((l : ℕ) - (j : ℕ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h1 : (j : ℕ) ≤ (l : ℕ) <;> by_cases h2 : (l : ℕ) ≤ (i : ℕ) <;> simp [h1, h2]
      rw [h1]
      refine Finset.sum_bij (fun l _ => (l : ℕ) - (j : ℕ)) ?_ ?_ ?_ ?_
      · intro l hl
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        simp only [Finset.mem_range, d]; omega
      · intro l₁ hl₁ l₂ hl₂ heq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_range, d] at hk
        refine ⟨⟨(j : ℕ) + k, by have := i.isLt; omega⟩, ?_, by simp⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro l hl
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hsub : (i : ℕ) - (l : ℕ) = d - ((l : ℕ) - (j : ℕ)) := by dsimp [d]; omega
        rw [hsub]
    rw [hsum]
    have hcomm : ∑ k ∈ Finset.range (d + 1), centralBinomCoeff (d - k) * centralBinomCoeff k =
        ∑ k ∈ Finset.range (d + 1), centralBinomCoeff k * centralBinomCoeff (d - k) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hcomm, centralBinomCoeff_conv d]
  · simp only [hji, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hli : (l : ℕ) ≤ (i : ℕ)
    · have hnot : ¬ (j : ℕ) ≤ (l : ℕ) := by omega
      simp [hli, hnot]
    · simp [hli]

/-- Explicit square-root factor `(A_T^{(r)})^{1/2}` of the `r`-interleaved prefix-sum matrix:
`((A_T^{(r)})^{1/2})_{i,j} = c_{(i - j) / r}` if `j ≤ i` and `(i - j) % r = 0`, else `0`. -/
noncomputable def interleavedSqrt (T r : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  fun i j => if (j : ℕ) ≤ (i : ℕ) ∧ ((i : ℕ) - (j : ℕ)) % r = 0 then
    centralBinomCoeff (((i : ℕ) - (j : ℕ)) / r) else 0

/-- Exact factorization `(A_T^{(r)})^{1/2} * (A_T^{(r)})^{1/2} = A_T^{(r)}` for `r > 0`. -/
theorem interleavedSqrt_mul_self {T r : ℕ} (hr : 0 < r) :
    interleavedSqrt T r * interleavedSqrt T r = interleavedPrefixSum T r := by
  ext i j
  rw [Matrix.mul_apply]
  unfold interleavedSqrt interleavedPrefixSum
  by_cases hij : (j : ℕ) ≤ (i : ℕ) ∧ ((i : ℕ) - (j : ℕ)) % r = 0
  · simp only [hij, and_self, ↓reduceIte]
    let d : ℕ := ((i : ℕ) - (j : ℕ)) / r
    have hd_eq : (i : ℕ) - (j : ℕ) = d * r := by
      dsimp [d]
      have h := Nat.div_add_mod ((i : ℕ) - (j : ℕ)) r
      rw [hij.2, add_zero, mul_comm] at h
      exact h.symm
    let S := Finset.univ.filter (fun l : Fin T =>
      (j : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) ≤ (i : ℕ) ∧ ((l : ℕ) - (j : ℕ)) % r = 0)
    have h1 :
        ∑ l : Fin T,
          (if (l : ℕ) ≤ (i : ℕ) ∧ ((i : ℕ) - (l : ℕ)) % r = 0
            then centralBinomCoeff (((i : ℕ) - (l : ℕ)) / r) else 0) *
          (if (j : ℕ) ≤ (l : ℕ) ∧ ((l : ℕ) - (j : ℕ)) % r = 0
            then centralBinomCoeff (((l : ℕ) - (j : ℕ)) / r) else 0) =
        ∑ l ∈ S, centralBinomCoeff (((i : ℕ) - (l : ℕ)) / r) *
          centralBinomCoeff (((l : ℕ) - (j : ℕ)) / r) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : (j : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) ≤ (i : ℕ) ∧ ((l : ℕ) - (j : ℕ)) % r = 0
      · have hmod_il : ((i : ℕ) - (l : ℕ)) % r = 0 := by
          have hadd : ((i : ℕ) - (l : ℕ)) + ((l : ℕ) - (j : ℕ)) = (i : ℕ) - (j : ℕ) := by omega
          have h2 : (((i : ℕ) - (l : ℕ)) + ((l : ℕ) - (j : ℕ))) % r = 0 := by
            rw [hadd]; exact hij.2
          rw [Nat.add_mod, hl.2.2, add_zero, Nat.mod_mod] at h2
          exact h2
        simp [hl, hmod_il]
      · simp only [hl, ↓reduceIte]
        by_cases hA : (l : ℕ) ≤ (i : ℕ) ∧ ((i : ℕ) - (l : ℕ)) % r = 0
        · by_cases hB : (j : ℕ) ≤ (l : ℕ) ∧ ((l : ℕ) - (j : ℕ)) % r = 0
          · exact absurd ⟨hB.1, hA.1, hB.2⟩ hl
          · simp only [hA, hB, ↓reduceIte, mul_zero]
        · simp only [hA, ↓reduceIte, zero_mul]
    rw [h1]
    have hsum :
        ∑ l ∈ S, centralBinomCoeff (((i : ℕ) - (l : ℕ)) / r) *
          centralBinomCoeff (((l : ℕ) - (j : ℕ)) / r) =
        ∑ k ∈ Finset.range (d + 1), centralBinomCoeff (d - k) * centralBinomCoeff k := by
      refine Finset.sum_bij (fun l _ => ((l : ℕ) - (j : ℕ)) / r) ?_ ?_ ?_ ?_
      · intro l hl
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        simp only [Finset.mem_range, d]
        have hle : ((l : ℕ) - (j : ℕ)) / r ≤ ((i : ℕ) - (j : ℕ)) / r :=
          Nat.div_le_div_right (by omega)
        omega
      · intro l₁ hl₁ l₂ hl₂ heq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
        have h1' := Nat.div_add_mod ((l₁ : ℕ) - (j : ℕ)) r
        have h2' := Nat.div_add_mod ((l₂ : ℕ) - (j : ℕ)) r
        rw [hl₁.2.2, add_zero] at h1'
        rw [hl₂.2.2, add_zero] at h2'
        have hsub : (l₁ : ℕ) - (j : ℕ) = (l₂ : ℕ) - (j : ℕ) := by rw [← h1', ← h2', heq]
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_range] at hk
        have hkr : k * r ≤ d * r := Nat.mul_le_mul_right r (Nat.lt_succ_iff.mp hk)
        refine ⟨⟨(j : ℕ) + k * r, by have := i.isLt; omega⟩, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by omega, by omega, ?_⟩
          rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]
        · dsimp only
          rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel k hr]
      · intro l hl
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        have hq : ((l : ℕ) - (j : ℕ)) = (((l : ℕ) - (j : ℕ)) / r) * r := by
          have h' := Nat.div_add_mod ((l : ℕ) - (j : ℕ)) r
          rw [hl.2.2, add_zero, mul_comm] at h'
          exact h'.symm
        have hsub : (i : ℕ) - (l : ℕ) = (d - ((l : ℕ) - (j : ℕ)) / r) * r := by
          rw [Nat.sub_mul]; omega
        rw [hsub, Nat.mul_div_cancel _ hr]
    rw [hsum]
    have hcomm : ∑ k ∈ Finset.range (d + 1), centralBinomCoeff (d - k) * centralBinomCoeff k =
        ∑ k ∈ Finset.range (d + 1), centralBinomCoeff k * centralBinomCoeff (d - k) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hcomm, centralBinomCoeff_conv d]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hA : (l : ℕ) ≤ (i : ℕ) ∧ ((i : ℕ) - (l : ℕ)) % r = 0
    · by_cases hB : (j : ℕ) ≤ (l : ℕ) ∧ ((l : ℕ) - (j : ℕ)) % r = 0
      · exfalso
        have hji : (j : ℕ) ≤ (i : ℕ) := le_trans hB.1 hA.1
        have hmod : ((i : ℕ) - (j : ℕ)) % r = 0 := by
          have hadd : ((i : ℕ) - (l : ℕ)) + ((l : ℕ) - (j : ℕ)) = (i : ℕ) - (j : ℕ) := by omega
          rw [← hadd, Nat.add_mod, hA.2, hB.2]; simp
        exact hij ⟨hji, hmod⟩
      · simp only [hA, hB, ↓reduceIte, mul_zero]
    · simp only [hA, ↓reduceIte, zero_mul]

/-- **Theorem 3, Part (1) (Finite Unconstrained Factorization Upper Bound on `A_T^{(r)}`)**:
For any `T ≥ 1` and `r ≥ 1`, the explicit square-root factor `(A_T^{(r)})^{1/2}` achieves the
finite non-asymptotic upper bound
`γ_F(A_T^{(r)}) ≤ γ_2(A_T^{(r)}) ≤ ℰ_∞((A_T^{(r)})^{1/2}, (A_T^{(r)})^{1/2}) ≤ 1 + (1/2) log (⌊(T - 1)/r⌋ + 1)`.
(This formalizes the finite upper bound needed for the streaming separation; it does not formalize
the exact prefix-block equalities `γ₂(A_T^{(r)}) = γ₂(P_{T/r})`, the matching unconstrained lower
bound, or the additive-`O(1)` asymptotic expansion `(1/π) ln(T/r) + O(1)`.) -/
theorem theorem3_interleaved_unconstrained_upper {T r : ℕ} (hT : 0 < T) (hr : 0 < r) :
    let n := (T - 1) / r + 1
    gammaF (interleavedPrefixSum T r) ≤ gamma2 (interleavedPrefixSum T r) ∧
    gamma2 (interleavedPrefixSum T r) ≤ costInf (interleavedSqrt T r) (interleavedSqrt T r) ∧
    costInf (interleavedSqrt T r) (interleavedSqrt T r) ≤ 1 + (1 / 2) * Real.log (n : ℝ) := by
  intro n
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hsum_le : ∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2 ≤ 1 + (1 / 2) * Real.log (n : ℝ) :=
    sum_centralBinomCoeff_sq_le_log hn1
  have hrow_le : ∀ i : Fin T, rowNormSq (interleavedSqrt T r) i ≤
      ∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2 := by
    intro i
    unfold rowNormSq interleavedSqrt
    let S := Finset.univ.filter (fun j : Fin T => (j : ℕ) ≤ (i : ℕ) ∧ ((i : ℕ) - (j : ℕ)) % r = 0)
    have h1 :
        ∑ j : Fin T,
          (if (j : ℕ) ≤ (i : ℕ) ∧ ((i : ℕ) - (j : ℕ)) % r = 0
            then centralBinomCoeff (((i : ℕ) - (j : ℕ)) / r) else 0) ^ 2 =
        ∑ j ∈ S, (centralBinomCoeff (((i : ℕ) - (j : ℕ)) / r)) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [h1]
    let f : Fin T → ℕ := fun j => ((i : ℕ) - (j : ℕ)) / r
    have hf_inj : Set.InjOn f (S : Set (Fin T)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      dsimp [f] at heq
      have h1' := Nat.div_add_mod ((i : ℕ) - (j₁ : ℕ)) r
      have h2' := Nat.div_add_mod ((i : ℕ) - (j₂ : ℕ)) r
      rw [hj₁.2, add_zero] at h1'
      rw [hj₂.2, add_zero] at h2'
      have hsub : (i : ℕ) - (j₁ : ℕ) = (i : ℕ) - (j₂ : ℕ) := by rw [← h1', ← h2', heq]
      exact Fin.ext (by omega)
    have hf_sub : Finset.image f S ⊆ Finset.range n := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_range, f, n]
      have hle : ((i : ℕ) - (j : ℕ)) / r ≤ (T - 1) / r :=
        Nat.div_le_div_right (by have := i.isLt; omega)
      omega
    calc
      ∑ j ∈ S, (centralBinomCoeff (((i : ℕ) - (j : ℕ)) / r)) ^ 2
        = ∑ k ∈ Finset.image f S, (centralBinomCoeff k) ^ 2 :=
          (Finset.sum_image (f := fun k => (centralBinomCoeff k) ^ 2) hf_inj).symm
      _ ≤ ∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ => sq_nonneg _
  have hcol_le : ∀ j : Fin T, colNormSq (interleavedSqrt T r) j ≤
      ∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2 := by
    intro j
    unfold colNormSq interleavedSqrt
    let S := Finset.univ.filter (fun i : Fin T => (j : ℕ) ≤ (i : ℕ) ∧ ((i : ℕ) - (j : ℕ)) % r = 0)
    have h1 :
        ∑ i : Fin T,
          (if (j : ℕ) ≤ (i : ℕ) ∧ ((i : ℕ) - (j : ℕ)) % r = 0
            then centralBinomCoeff (((i : ℕ) - (j : ℕ)) / r) else 0) ^ 2 =
        ∑ i ∈ S, (centralBinomCoeff (((i : ℕ) - (j : ℕ)) / r)) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h1]
    let f : Fin T → ℕ := fun i => ((i : ℕ) - (j : ℕ)) / r
    have hf_inj : Set.InjOn f (S : Set (Fin T)) := by
      intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      dsimp [f] at heq
      have h1' := Nat.div_add_mod ((i₁ : ℕ) - (j : ℕ)) r
      have h2' := Nat.div_add_mod ((i₂ : ℕ) - (j : ℕ)) r
      rw [hi₁.2, add_zero] at h1'
      rw [hi₂.2, add_zero] at h2'
      have hsub : (i₁ : ℕ) - (j : ℕ) = (i₂ : ℕ) - (j : ℕ) := by rw [← h1', ← h2', heq]
      exact Fin.ext (by omega)
    have hf_sub : Finset.image f S ⊆ Finset.range n := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range, f, n]
      have hle : ((i : ℕ) - (j : ℕ)) / r ≤ (T - 1) / r :=
        Nat.div_le_div_right (by have := i.isLt; omega)
      omega
    calc
      ∑ i ∈ S, (centralBinomCoeff (((i : ℕ) - (j : ℕ)) / r)) ^ 2
        = ∑ k ∈ Finset.image f S, (centralBinomCoeff k) ^ 2 :=
          (Finset.sum_image (f := fun k => (centralBinomCoeff k) ^ 2) hf_inj).symm
      _ ≤ ∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ => sq_nonneg _
  have hS_nn : 0 ≤ ∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL : normTwoToInf (interleavedSqrt T r) ≤
      Real.sqrt (∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2) := by
    unfold normTwoToInf
    exact Real.sqrt_le_sqrt (fold_max_le hS_nn fun i _ => hrow_le i)
  have hR : normOneToTwo (interleavedSqrt T r) ≤
      Real.sqrt (∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2) := by
    unfold normOneToTwo
    exact Real.sqrt_le_sqrt (fold_max_le hS_nn fun j _ => hcol_le j)
  have hcost : costInf (interleavedSqrt T r) (interleavedSqrt T r) ≤
      1 + (1 / 2) * Real.log (n : ℝ) := by
    calc
      costInf (interleavedSqrt T r) (interleavedSqrt T r)
        = normTwoToInf (interleavedSqrt T r) * normOneToTwo (interleavedSqrt T r) := rfl
      _ ≤ Real.sqrt (∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2) *
            Real.sqrt (∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2) :=
          mul_le_mul hL hR (normOneToTwo_nonneg _) (Real.sqrt_nonneg _)
      _ = ∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2 := Real.mul_self_sqrt hS_nn
      _ ≤ 1 + (1 / 2) * Real.log (n : ℝ) := hsum_le
  exact ⟨gammaF_le_gamma2 hT _,
         gamma2_le_costInf _ _ (interleavedSqrt_mul_self hr),
         hcost⟩

/-- **Theorem 3 (`thm:separation-toeplitz`, Quantitative Streaming-vs-Unconstrained Separation — Finite Bounds)**:
Combines Part (1)'s finite logarithmic unconstrained upper bound with Parts (2)–(3)'s finite
polynomial Mode-II lower bounds on `A_T^{(r)}` (for any `r > 0` with `⌊T/(2r)⌋ > 0` and any `s`):
1. Unconstrained: `γ_F(A_T^{(r)}) ≤ γ_2(A_T^{(r)}) ≤ 1 + (1/2) log (⌊(T-1)/r⌋ + 1)`;
2. Mode-II `s`-state (`T₀ = 2 · ⌊T/(2r)⌋ · r`):
   `max(0, 1 - s/r) · √(T₀/(2r)) ≤ γ_2^{(s)}(A_T^{(r)})` and
   `√(T₀/T) · (1/√2) · max(0, 1 - s/r) · √(T₀/(2r)) ≤ γ_F^{(s)}(A_T^{(r)})`. -/
theorem theorem3_full_separation {T r s : ℕ} (hr : 0 < r) (hB_pos : 0 < T / (2 * r)) :
    let A := interleavedPrefixSum T r
    let T₀ := 2 * (T / (2 * r)) * r
    gammaF A ≤ gamma2 A ∧
    gamma2 A ≤ 1 + (1 / 2) * Real.log ((((T - 1) / r + 1 : ℕ) : ℝ)) ∧
    max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt ((T₀ : ℝ) / (2 * (r : ℝ))) ≤ gamma2State s A ∧
    Real.sqrt ((T₀ : ℝ) / (T : ℝ)) * (1 / Real.sqrt 2) *
        max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt ((T₀ : ℝ) / (2 * (r : ℝ))) ≤ gammaFState s A := by
  intro A T₀
  have hT₀_le : T₀ ≤ T := by
    dsimp [T₀]; have := Nat.div_mul_le_self T (2 * r); linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT₀_le
  have hup := theorem3_interleaved_unconstrained_upper hT_pos hr
  refine ⟨hup.1, hup.2.1.trans hup.2.2, ?_, ?_⟩
  · refine le_gamma2State fun m L R C_in hLR hL hq => ?_
    have h1 := (theorem3_interleaved_toeplitz hr hB_pos L C_in hL hq R one_pos).1
    have hΔ : A - L * R = 0 := by rw [hLR, sub_self]
    have hbias : min (normOneToTwo (A - L * R)) (normInfToInf (A - L * R)) = 0 := by
      rw [hΔ]
      have h10 : normOneToTwo (0 : Matrix (Fin T) (Fin T) ℝ) = 0 := by
        unfold normOneToTwo
        have hle : Finset.univ.fold max (0 : ℝ) (fun j : Fin T => colNormSq (0 : Matrix (Fin T) (Fin T) ℝ) j) ≤ 0 :=
          fold_max_le le_rfl fun j _ => by simp [colNormSq]
        have hge := fold_max_nonneg (Finset.univ : Finset (Fin T)) (fun j => colNormSq (0 : Matrix (Fin T) (Fin T) ℝ) j)
        rw [le_antisymm hle hge, Real.sqrt_zero]
      have h20 : normInfToInf (0 : Matrix (Fin T) (Fin T) ℝ) = 0 := by
        unfold normInfToInf
        have hle : Finset.univ.fold max (0 : ℝ) (fun i : Fin T => rowL1Norm (0 : Matrix (Fin T) (Fin T) ℝ) i) ≤ 0 :=
          fold_max_le le_rfl fun i _ => by simp [rowL1Norm]
        have hge := fold_max_nonneg (Finset.univ : Finset (Fin T)) (fun i => rowL1Norm (0 : Matrix (Fin T) (Fin T) ℝ) i)
        exact le_antisymm hle hge
      rw [h10, h20, min_self]
    simpa [A, T₀, hbias] using h1
  · refine le_gammaFState fun m L R C_in hLR hL hq => ?_
    have h2 := (theorem3_interleaved_toeplitz hr hB_pos L C_in hL hq R one_pos).2
    have hΔ : A - L * R = 0 := by rw [hLR, sub_self]
    have hbias : min (normOneToTwo (A - L * R)) (normInfToInf (A - L * R)) = 0 := by
      rw [hΔ]
      have h10 : normOneToTwo (0 : Matrix (Fin T) (Fin T) ℝ) = 0 := by
        unfold normOneToTwo
        have hle : Finset.univ.fold max (0 : ℝ) (fun j : Fin T => colNormSq (0 : Matrix (Fin T) (Fin T) ℝ) j) ≤ 0 :=
          fold_max_le le_rfl fun j _ => by simp [colNormSq]
        have hge := fold_max_nonneg (Finset.univ : Finset (Fin T)) (fun j => colNormSq (0 : Matrix (Fin T) (Fin T) ℝ) j)
        rw [le_antisymm hle hge, Real.sqrt_zero]
      have h20 : normInfToInf (0 : Matrix (Fin T) (Fin T) ℝ) = 0 := by
        unfold normInfToInf
        have hle : Finset.univ.fold max (0 : ℝ) (fun i : Fin T => rowL1Norm (0 : Matrix (Fin T) (Fin T) ℝ) i) ≤ 0 :=
          fold_max_le le_rfl fun i _ => by simp [rowL1Norm]
        have hge := fold_max_nonneg (Finset.univ : Finset (Fin T)) (fun i => rowL1Norm (0 : Matrix (Fin T) (Fin T) ℝ) i)
        exact le_antisymm hle hge
      rw [h10, h20, min_self]
    simpa [A, T₀, hbias] using h2

/-- **Theorem 3, Part (3) Finite Corollary 1 (`r = 2s`, `1 ≤ s`, `8 * s ≤ T`)**:
For every `1 ≤ s` with `8 * s ≤ T`, on `A_T^{(2s)}`, proves the finite quantitative separation:
* Unconstrained upper bound: `γ₂(A_T^{(2s)}) ≤ 1 + (1/2) log (⌊(T-1)/(2s)⌋ + 1)`,
* Mode-II `s`-state lower bounds: `(1 / (4 √2)) √(T/s) ≤ γ₂^{(s)}(A_T^{(2s)})` and
  `(1 / (8 √2)) √(T/s) ≤ γ_F^{(s)}(A_T^{(2s)})`.
(Does not formalize a matching `s`-state upper bound or asymptotic `O(·)` statements.) -/
theorem theorem3_corollary_r_eq_2s {T s : ℕ} (hs : 1 ≤ s) (hTs : 8 * s ≤ T) :
    let A := interleavedPrefixSum T (2 * s)
    gamma2 A ≤ 1 + (1 / 2) * Real.log ((((T - 1) / (2 * s) + 1 : ℕ) : ℝ)) ∧
    (1 / (4 * Real.sqrt 2)) * Real.sqrt ((T : ℝ) / (s : ℝ)) ≤ gamma2State s A ∧
    (1 / (8 * Real.sqrt 2)) * Real.sqrt ((T : ℝ) / (s : ℝ)) ≤ gammaFState s A := by
  intro A
  have hr : 0 < 2 * s := by omega
  have hB : 2 ≤ T / (2 * (2 * s)) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hB_pos : 0 < T / (2 * (2 * s)) := by omega
  have hsep := theorem3_full_separation (T := T) (r := 2 * s) (s := s) hr hB_pos
  have hT₀_ge : (T : ℝ) / 2 ≤ ((2 * (T / (2 * (2 * s))) * (2 * s) : ℕ) : ℝ) := by
    have hmod : T < 2 * (T / (2 * (2 * s))) * (2 * s) + 4 * s := by
      have h1 := Nat.div_add_mod T (4 * s)
      have h2 := Nat.mod_lt T (by omega : 0 < 4 * s)
      have h3 : 2 * (2 * s) = 4 * s := by ring
      rw [h3]
      linarith
    have h4s_le : 4 * s ≤ 2 * (T / (2 * (2 * s))) * (2 * s) := by
      have : 1 * (4 * s) ≤ (T / (2 * (2 * s))) * (4 * s) := Nat.mul_le_mul_right _ (by omega)
      linarith
    have hnat : T ≤ 2 * (2 * (T / (2 * (2 * s))) * (2 * s)) := by omega
    have hR : (T : ℝ) ≤ 2 * ((2 * (T / (2 * (2 * s))) * (2 * s) : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1s : max 0 (1 - (s : ℝ) / ((2 * s : ℕ) : ℝ)) = 1 / 2 := by
    have h2s : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
    rw [h2s]
    have hdiv : (s : ℝ) / (2 * (s : ℝ)) = 1 / 2 := by field_simp [hs_pos.ne']
    rw [hdiv]; norm_num
  have hroot_ge : Real.sqrt ((T : ℝ) / (s : ℝ)) / (2 * Real.sqrt 2) ≤
      Real.sqrt (((2 * (T / (2 * (2 * s))) * (2 * s) : ℕ) : ℝ) / (2 * ((2 * s : ℕ) : ℝ))) := by
    have harg : ((T : ℝ) / (s : ℝ)) / 8 ≤
        ((2 * (T / (2 * (2 * s))) * (2 * s) : ℕ) : ℝ) / (2 * ((2 * s : ℕ) : ℝ)) := by
      have h2s : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
      rw [h2s]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlhs : (T : ℝ) / (s : ℝ) * (2 * (2 * (s : ℝ))) = 4 * (T : ℝ) := by
        field_simp [hs_pos.ne']; ring
      rw [hlhs]
      linarith
    have h1 := Real.sqrt_le_sqrt harg
    rw [Real.sqrt_div (by positivity), show (8 : ℝ) = 4 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    exact h1
  have h2_lb : (1 / (4 * Real.sqrt 2)) * Real.sqrt ((T : ℝ) / (s : ℝ)) ≤ gamma2State s A := by
    have h := hsep.2.2.1
    rw [h1s] at h
    have hmul : (1 / (4 * Real.sqrt 2)) * Real.sqrt ((T : ℝ) / (s : ℝ)) =
        (1 / 2) * (Real.sqrt ((T : ℝ) / (s : ℝ)) / (2 * Real.sqrt 2)) := by ring
    have hmul2 : (1 / 2) * (Real.sqrt ((T : ℝ) / (s : ℝ)) / (2 * Real.sqrt 2)) ≤
        (1 / 2) * Real.sqrt (((2 * (T / (2 * (2 * s))) * (2 * s) : ℕ) : ℝ) / (2 * ((2 * s : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hroot_ge (by norm_num)
    rw [hmul]
    exact hmul2.trans h
  have hF_lb : (1 / (8 * Real.sqrt 2)) * Real.sqrt ((T : ℝ) / (s : ℝ)) ≤ gammaFState s A := by
    have h := hsep.2.2.2
    rw [h1s] at h
    have hratio : 1 / Real.sqrt 2 ≤
        Real.sqrt (((2 * (T / (2 * (2 * s))) * (2 * s) : ℕ) : ℝ) / (T : ℝ)) := by
      have harg : (1 / 2 : ℝ) ≤ ((2 * (T / (2 * (2 * s))) * (2 * s) : ℕ) : ℝ) / (T : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hT_pos]; linarith
      have hrt := Real.sqrt_le_sqrt harg
      rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at hrt
    have hsq2_sq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
    have hstep1 :
        (1 / Real.sqrt 2) * (1 / Real.sqrt 2) * (1 / 2) *
          (Real.sqrt ((T : ℝ) / (s : ℝ)) / (2 * Real.sqrt 2)) ≤
        Real.sqrt (((2 * (T / (2 * (2 * s))) * (2 * s) : ℕ) : ℝ) / (T : ℝ)) *
          (1 / Real.sqrt 2) * (1 / 2) *
          Real.sqrt (((2 * (T / (2 * (2 * s))) * (2 * s) : ℕ) : ℝ) / (2 * ((2 * s : ℕ) : ℝ))) := by
      refine mul_le_mul ?_ hroot_ge (by positivity) (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      refine mul_le_mul_of_nonneg_right hratio (by positivity)
    have hstep0 : (1 / (8 * Real.sqrt 2)) * Real.sqrt ((T : ℝ) / (s : ℝ)) =
        (1 / Real.sqrt 2) * (1 / Real.sqrt 2) * (1 / 2) *
          (Real.sqrt ((T : ℝ) / (s : ℝ)) / (2 * Real.sqrt 2)) := by
      rw [hsq2_sq]; ring
    rw [hstep0]
    exact hstep1.trans h
  exact ⟨hsep.2.1, h2_lb, hF_lb⟩

/-- **Theorem 3, Part (3) Finite Corollary 2 (Fixed `0/1` Toeplitz Matrix for All `2 * s ≤ r`)**:
Setting `r := ⌊2^{√(log₂ T)}⌋` and assuming `1 ≤ r` and `4 * r ≤ T`, the single fixed `0/1`
Toeplitz matrix `A_T^{(r)}` simultaneously satisfies the finite quantitative bounds:
* Unconstrained upper bound: `γ₂(A_T^{(r)}) ≤ 1 + (1/2) log T`,
* Mode-II lower bounds for every `s` with `2 * s ≤ r`:
  `(1/4) √(T/r) ≤ γ₂^{(s)}(A_T^{(r)})` and `(1/8) √(T/r) ≤ γ_F^{(s)}(A_T^{(r)})`.
(This proves the finite non-asymptotic inequality; it does not formalize eventual asymptotic growth
of `r` relative to every `polylog T`, `T^{1/2 - o(1)}` asymptotics, or a matching state upper bound.) -/
theorem theorem3_corollary_single_matrix {T : ℕ}
    (hr_pos : 1 ≤ Nat.floor ((2 : ℝ) ^ Real.sqrt (Real.log (T : ℝ) / Real.log 2)))
    (h4r : 4 * Nat.floor ((2 : ℝ) ^ Real.sqrt (Real.log (T : ℝ) / Real.log 2)) ≤ T) :
    let r := Nat.floor ((2 : ℝ) ^ Real.sqrt (Real.log (T : ℝ) / Real.log 2))
    let A := interleavedPrefixSum T r
    gamma2 A ≤ 1 + (1 / 2) * Real.log (T : ℝ) ∧
    ∀ s : ℕ, 2 * s ≤ r →
      (1 / 4) * Real.sqrt ((T : ℝ) / (r : ℝ)) ≤ gamma2State s A ∧
      (1 / 8) * Real.sqrt ((T : ℝ) / (r : ℝ)) ≤ gammaFState s A := by
  intro r A
  have hr : 0 < r := hr_pos
  have hT_pos : 0 < T := by omega
  have hB : 2 ≤ T / (2 * r) := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hB_pos : 0 < T / (2 * r) := by omega
  have hup := theorem3_interleaved_unconstrained_upper hT_pos hr
  have hn_le_T : (T - 1) / r + 1 ≤ T := by
    have : (T - 1) / r ≤ T - 1 := Nat.div_le_self _ _
    omega
  have hlog_le : Real.log ((((T - 1) / r + 1 : ℕ) : ℝ)) ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hn_le_T)
  refine ⟨by linarith [hup.2.1, hup.2.2, hlog_le], fun s hs => ?_⟩
  have hsep := theorem3_full_separation (T := T) (r := r) (s := s) hr hB_pos
  have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hT₀_ge : (T : ℝ) / 2 ≤ ((2 * (T / (2 * r)) * r : ℕ) : ℝ) := by
    have hmod : T < 2 * (T / (2 * r)) * r + 2 * r := by
      have h1 := Nat.div_add_mod T (2 * r)
      have h2 := Nat.mod_lt T (by omega : 0 < 2 * r)
      linarith
    have h2r_le : 2 * r ≤ 2 * (T / (2 * r)) * r := by
      have : 1 * (2 * r) ≤ (T / (2 * r)) * (2 * r) := Nat.mul_le_mul_right _ (by omega)
      linarith
    have hnat : T ≤ 2 * (2 * (T / (2 * r)) * r) := by omega
    have hR : (T : ℝ) ≤ 2 * ((2 * (T / (2 * r)) * r : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have h1s_ge : (1 / 2 : ℝ) ≤ max 0 (1 - (s : ℝ) / (r : ℝ)) := by
    refine le_trans ?_ (le_max_right 0 _)
    have hsR : 2 * (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs
    have hdiv : (s : ℝ) / (r : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hr_posR (by norm_num)]; linarith
    linarith
  have hroot_ge : Real.sqrt ((T : ℝ) / (r : ℝ)) / 2 ≤
      Real.sqrt (((2 * (T / (2 * r)) * r : ℕ) : ℝ) / (2 * (r : ℝ))) := by
    have harg : ((T : ℝ) / (r : ℝ)) / 4 ≤ ((2 * (T / (2 * r)) * r : ℕ) : ℝ) / (2 * (r : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlhs : (T : ℝ) / (r : ℝ) * (2 * (r : ℝ)) = 2 * (T : ℝ) := by
        field_simp [hr_posR.ne']
      rw [hlhs]
      linarith
    have h1 := Real.sqrt_le_sqrt harg
    rwa [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
  have h2_lb : (1 / 4) * Real.sqrt ((T : ℝ) / (r : ℝ)) ≤ gamma2State s A := by
    have h := hsep.2.2.1
    have hmul : (1 / 2) * (Real.sqrt ((T : ℝ) / (r : ℝ)) / 2) ≤
        max 0 (1 - (s : ℝ) / (r : ℝ)) *
          Real.sqrt (((2 * (T / (2 * r)) * r : ℕ) : ℝ) / (2 * (r : ℝ))) :=
      mul_le_mul h1s_ge hroot_ge (by positivity) (le_max_left _ _)
    linarith
  have hF_lb : (1 / 8) * Real.sqrt ((T : ℝ) / (r : ℝ)) ≤ gammaFState s A := by
    have h := hsep.2.2.2
    have hratio : 1 / Real.sqrt 2 ≤
        Real.sqrt (((2 * (T / (2 * r)) * r : ℕ) : ℝ) / (T : ℝ)) := by
      have harg : (1 / 2 : ℝ) ≤ ((2 * (T / (2 * r)) * r : ℕ) : ℝ) / (T : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hT_posR]; linarith
      have hrt := Real.sqrt_le_sqrt harg
      rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at hrt
    have hsq2_sq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
    have hmul :
        (1 / Real.sqrt 2) * (1 / Real.sqrt 2) * (1 / 2) * (Real.sqrt ((T : ℝ) / (r : ℝ)) / 2) ≤
        Real.sqrt (((2 * (T / (2 * r)) * r : ℕ) : ℝ) / (T : ℝ)) * (1 / Real.sqrt 2) *
          max 0 (1 - (s : ℝ) / (r : ℝ)) *
          Real.sqrt (((2 * (T / (2 * r)) * r : ℕ) : ℝ) / (2 * (r : ℝ))) := by
      refine mul_le_mul ?_ hroot_ge (by positivity) (by positivity)
      refine mul_le_mul ?_ h1s_ge (by norm_num) (by positivity)
      exact mul_le_mul_of_nonneg_right hratio (by positivity)
    rw [hsq2_sq] at hmul
    linarith
  exact ⟨h2_lb, hF_lb⟩

/-- **Theorem 3 (`thm:separation-toeplitz`, `minStateDim` + Binary-Stream Form)**:
Restates `theorem3_interleaved_toeplitz` directly in terms of `minStateDim L id C_in ≤ s` and
binary-stream bias `∀ x ∈ {0,1}^T, ‖Δ x‖_∞ ≤ B_bin` (using `normInfToInf_le_two_mul_of_binary`). -/
theorem theorem3_interleaved_toeplitz_minStateDim {T m r s : ℕ} (hr : 0 < r)
    (hB_pos : 0 < T / (2 * r))
    (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T)
    (hL_causal : IsCausal L id C_in) (hL_state : minStateDim L id C_in ≤ s)
    (R : Matrix (Fin m) (Fin T) ℝ) {σ_priv : ℝ} (hσ : 0 < σ_priv)
    {B_bin : ℝ} (hB_nn : 0 ≤ B_bin)
    (hbin : ∀ (x : Fin T → ℝ), (∀ j, x j = 0 ∨ x j = 1) →
      ∀ i : Fin T, |((interleavedPrefixSum T r - L * R) *ᵥ x) i| ≤ B_bin) :
    let A := interleavedPrefixSum T r
    let Δ := A - L * R
    let T₀ := 2 * (T / (2 * r)) * r
    let bias_bin := min (normOneToTwo Δ) (2 * B_bin)
    min 1 σ_priv * max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt ((T₀ : ℝ) / (2 * (r : ℝ))) ≤
      σ_priv * costInf L R + bias_bin ∧
    Real.sqrt ((T₀ : ℝ) / (T : ℝ)) * (min 1 σ_priv / Real.sqrt 2) *
        max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt ((T₀ : ℝ) / (2 * (r : ℝ))) ≤
      σ_priv * costFrob L R + Real.sqrt ((T₀ : ℝ) / (2 * (T : ℝ))) * bias_bin := by
  intro A Δ T₀ bias_bin
  rw [theorem1_minimal_realization hL_causal] at hL_state
  have hthm := theorem3_interleaved_toeplitz hr hB_pos L C_in hL_causal hL_state R hσ
  have hinf_le : normInfToInf Δ ≤ 2 * B_bin := normInfToInf_le_two_mul_of_binary Δ B_bin hB_nn hbin
  have hmin_le : min (normOneToTwo Δ) (normInfToInf Δ) ≤ bias_bin :=
    min_le_min_left _ hinf_le
  refine ⟨by linarith [hthm.1], ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hmin_le (Real.sqrt_nonneg ((T₀ : ℝ) / (2 * (T : ℝ))))
  linarith [hthm.2]

end Theorem2And3

/-! ### Section 4: Theorem 6 Part (1) (`thm:univ`), Lemma C.1 (`lem:window-qrank`), & Theorem 7 (`thm:hierarchy`) -/

section Theorem6Part1

/-- The `2 B r × 2 B r` `0/1` lower-triangular block matrix `A_{\mathrm{block}}^{(r)}` of
Theorem 6 (`thm:univ`, Part (1)): lower-left `B r × B r` block equals `1_{B×B} ⊗ I_r`, and all
other entries are `0`. -/
def blockLowerTri (B r : ℕ) : Matrix (Fin (2 * B * r)) (Fin (2 * B * r)) ℝ :=
  fun i j => if B * r ≤ (i : ℕ) ∧ (j : ℕ) < B * r ∧ ((i : ℕ) - (j : ℕ)) % r = 0 then 1 else 0

/-- **Theorem 6, Part (1) (`thm:univ` — Exact `γ₂ = 1`, `γ_F = 1 / √2`, and Mode-II Lower Bounds)**:
For `B ≥ 1, r ≥ 1` (`T = 2 B r`) and `A := A_{\mathrm{block}}^{(r)}`:
1. `γ₂(A) = 1` and `γ_F(A) = 1 / √2` (both attained by an explicit causal factorization);
2. For every `s : ℕ`, `max(0, 1 - s/r) · √B ≤ γ₂^{(s)}(A)` and
   `(1 / √2) · max(0, 1 - s/r) · √B ≤ γ_F^{(s)}(A)`.
(The Schur–Horn matching upper bound and Part (2)'s universal matrix `A_univ` are out of scope.) -/
theorem theorem6_part1_block_exact_and_lower {B r s : ℕ} (hB : 0 < B) (hr : 0 < r) :
    let A := blockLowerTri B r
    gamma2 A = 1 ∧
    gammaF A = 1 / Real.sqrt 2 ∧
    max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt (B : ℝ) ≤ gamma2State s A ∧
    (1 / Real.sqrt 2) * max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt (B : ℝ) ≤ gammaFState s A := by
  intro A
  let T := 2 * B * r
  let k := B * r
  have hk_pos : 0 < k := Nat.mul_pos hB hr
  have hTk : T = 2 * k := by dsimp [T, k]; ring
  have hT_pos : 0 < T := by omega
  -- Explicit causal factorization `L* * R* = A` with `m = r` channels arriving at step `k`.
  let Lstar : Matrix (Fin T) (Fin r) ℝ := fun i c =>
    if k ≤ (i : ℕ) ∧ (i : ℕ) % r = (c : ℕ) then 1 else 0
  let Rstar : Matrix (Fin r) (Fin T) ℝ := fun c j =>
    if (j : ℕ) < k ∧ (j : ℕ) % r = (c : ℕ) then 1 else 0
  have hLR : Lstar * Rstar = A := by
    ext i j
    rw [Matrix.mul_apply]
    unfold Lstar Rstar A blockLowerTri
    by_cases h1 : k ≤ (i : ℕ) ∧ (j : ℕ) < k
    · have hji : (j : ℕ) ≤ (i : ℕ) := by omega
      have hsum :
          ∑ c : Fin r,
            (if k ≤ (i : ℕ) ∧ (i : ℕ) % r = (c : ℕ) then (1 : ℝ) else 0) *
            (if (j : ℕ) < k ∧ (j : ℕ) % r = (c : ℕ) then (1 : ℝ) else 0) =
          if (i : ℕ) % r = (j : ℕ) % r then 1 else 0 := by
        rw [Finset.sum_eq_single (⟨(i : ℕ) % r, Nat.mod_lt _ hr⟩ : Fin r)]
        · simp [h1.1, h1.2, eq_comm]
        · intro c _ hc
          have hne : (i : ℕ) % r ≠ (c : ℕ) := fun h => hc (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum]
      have hmod_iff : ((i : ℕ) - (j : ℕ)) % r = 0 ↔ (i : ℕ) % r = (j : ℕ) % r := by
        constructor
        · intro hmod
          have hsub := Nat.sub_add_cancel hji
          have := congrArg (· % r) hsub
          rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod] at this
          exact this.symm
        · intro hmod
          have hi := Nat.div_add_mod (i : ℕ) r
          have hj := Nat.div_add_mod (j : ℕ) r
          have hq : (j : ℕ) / r ≤ (i : ℕ) / r := Nat.div_le_div_right hji
          have hsub : (i : ℕ) - (j : ℕ) = r * ((i : ℕ) / r - (j : ℕ) / r) := by
            rw [Nat.mul_sub_left_distrib]; omega
          rw [hsub, Nat.mul_mod_right]
      have h1_br : B * r ≤ (i : ℕ) ∧ (j : ℕ) < B * r := h1
      by_cases hmod : ((i : ℕ) - (j : ℕ)) % r = 0
      · simp [h1_br.1, h1_br.2, hmod, hmod_iff.mp hmod]
      · simp [h1_br.1, h1_br.2, hmod, mt hmod_iff.mpr hmod]
    · have hnot : ¬ (B * r ≤ (i : ℕ) ∧ (j : ℕ) < B * r ∧ ((i : ℕ) - (j : ℕ)) % r = 0) := by
        intro ⟨h1a, h1b, _⟩; exact h1 ⟨h1a, h1b⟩
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hi : k ≤ (i : ℕ)
      · have hj : ¬ (j : ℕ) < k := fun h => h1 ⟨hi, h⟩
        simp [hj]
      · simp [hi]
  have hLstar_row : ∀ i : Fin T, rowNormSq Lstar i = if k ≤ (i : ℕ) then 1 else 0 := by
    intro i
    unfold rowNormSq Lstar
    by_cases hi : k ≤ (i : ℕ)
    · simp only [hi, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨(i : ℕ) % r, Nat.mod_lt _ hr⟩ : Fin r)]
      · simp
      · intro c _ hc
        have hne : (i : ℕ) % r ≠ (c : ℕ) := fun h => hc (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp [hi]
  have hRstar_col : ∀ j : Fin T, colNormSq Rstar j = if (j : ℕ) < k then 1 else 0 := by
    intro j
    unfold colNormSq Rstar
    by_cases hj : (j : ℕ) < k
    · simp only [hj, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨(j : ℕ) % r, Nat.mod_lt _ hr⟩ : Fin r)]
      · simp
      · intro c _ hc
        have hne : (j : ℕ) % r ≠ (c : ℕ) := fun h => hc (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp [hj]
  have hLstar_inf : normTwoToInf Lstar ≤ 1 := by
    unfold normTwoToInf
    have hle : Finset.univ.fold max (0 : ℝ) (fun i : Fin T => rowNormSq Lstar i) ≤ 1 :=
      fold_max_le zero_le_one fun i _ => by rw [hLstar_row i]; split_ifs <;> norm_num
    have := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_one] at this
  have hRstar_12 : normOneToTwo Rstar ≤ 1 := by
    unfold normOneToTwo
    have hle : Finset.univ.fold max (0 : ℝ) (fun j : Fin T => colNormSq Rstar j) ≤ 1 :=
      fold_max_le zero_le_one fun j _ => by rw [hRstar_col j]; split_ifs <;> norm_num
    have := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_one] at this
  have hLstar_frob : frobNormSq Lstar = (k : ℝ) := by
    change ∑ i : Fin T, rowNormSq Lstar i = (k : ℝ)
    simp_rw [hLstar_row]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun i : Fin T => k ≤ (i : ℕ))).card = k := by
      let f : Fin k → Fin T := fun t => ⟨k + (t : ℕ), by have := t.isLt; omega⟩
      have hf_inj : Function.Injective f := fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [f] at this; omega)
      rw [show Finset.univ.filter (fun i : Fin T => k ≤ (i : ℕ)) = Finset.image f Finset.univ by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hi; exact ⟨⟨(i : ℕ) - k, by have := i.isLt; omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨t, rfl⟩; dsimp; omega]
      rw [Finset.card_image_of_injective _ hf_inj]; simp
    exact_mod_cast hcard
  have hgamma2_le : gamma2 A ≤ 1 := by
    calc
      gamma2 A ≤ costInf Lstar Rstar := gamma2_le_costInf Lstar Rstar hLR
      _ = normTwoToInf Lstar * normOneToTwo Rstar := rfl
      _ ≤ 1 * 1 := mul_le_mul hLstar_inf hRstar_12 (normOneToTwo_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hgammaF_le : gammaF A ≤ 1 / Real.sqrt 2 := by
    have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hT_eq : (T : ℝ) = 2 * (k : ℝ) := by dsimp [T, k]; push_cast; ring
    calc
      gammaF A ≤ costFrob Lstar Rstar := gammaF_le_costFrob Lstar Rstar hLR
      _ = (1 / Real.sqrt (T : ℝ)) * Real.sqrt (frobNormSq Lstar) * normOneToTwo Rstar := rfl
      _ ≤ (1 / Real.sqrt (T : ℝ)) * Real.sqrt (k : ℝ) * 1 := by
          rw [hLstar_frob]
          exact mul_le_mul_of_nonneg_left hRstar_12 (by positivity)
      _ = 1 / Real.sqrt 2 := by
          rw [mul_one, hT_eq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hsqk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_posR).ne'
          field_simp [hsqk]
  -- Matching lower bounds: every row `i ≥ k` has `A_{i, i - k} = 1`, forcing `‖L_i‖₂ · ‖R‖_{1→2} ≥ 1`.
  have hgamma2_ge : 1 ≤ gamma2 A := by
    refine le_gamma2 fun m L R hLR' => ?_
    let i0 : Fin T := ⟨k, by omega⟩
    let j0 : Fin T := ⟨0, hT_pos⟩
    have hA1 : A i0 j0 = 1 := by
      simp [A, blockLowerTri, i0, j0, hk_pos, k]
    have hmul1 : (L * R) i0 j0 = 1 := by rw [hLR', hA1]
    rw [Matrix.mul_apply] at hmul1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c : Fin m => L i0 c) (fun c => R c j0)
    rw [hmul1, one_pow] at hcs
    have hsq : (1 : ℝ) ≤ (costInf L R) ^ 2 := by
      unfold costInf; rw [mul_pow]
      exact hcs.trans (mul_le_mul (rowNormSq_le_normTwoToInf_sq L i0)
        (colNormSq_le_normOneToTwo_sq R j0) (colNormSq_nonneg R j0) (sq_nonneg _))
    nlinarith [costInf_nonneg L R]
  have hgammaF_ge : 1 / Real.sqrt 2 ≤ gammaF A := by
    refine le_gammaF fun m L R hLR' => ?_
    have hrow_ge : ∀ i : Fin T, k ≤ (i : ℕ) → 1 ≤ rowNormSq L i * (normOneToTwo R) ^ 2 := by
      intro i hi
      let j : Fin T := ⟨(i : ℕ) - k, by have := i.isLt; omega⟩
      have hA1 : A i j = 1 := by
        unfold A blockLowerTri
        have hjk : (j : ℕ) < B * r := by dsimp [j]; have := i.isLt; omega
        have hi_br : B * r ≤ (i : ℕ) := hi
        have hsub : (i : ℕ) - (j : ℕ) = B * r := by dsimp [j]; omega
        simp [hi_br, hjk, hsub]
      have hmul1 : (L * R) i j = 1 := by rw [hLR', hA1]
      rw [Matrix.mul_apply] at hmul1
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c : Fin m => L i c) (fun c => R c j)
      rw [hmul1, one_pow] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left (colNormSq_le_normOneToTwo_sq R j) (rowNormSq_nonneg L i))
    let S := Finset.univ.filter (fun i : Fin T => k ≤ (i : ℕ))
    have hS_card : S.card = k := by
      let f : Fin k → Fin T := fun t => ⟨k + (t : ℕ), by have := t.isLt; omega⟩
      have hf_inj : Function.Injective f := fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [f] at this; omega)
      rw [show S = Finset.image f Finset.univ by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hi; exact ⟨⟨(i : ℕ) - k, by have := i.isLt; omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨t, rfl⟩; dsimp; omega]
      rw [Finset.card_image_of_injective _ hf_inj]; simp
    have hsum : (k : ℝ) ≤ frobNormSq L * (normOneToTwo R) ^ 2 := by
      calc
        (k : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp [hS_card]
        _ ≤ ∑ i ∈ S, rowNormSq L i * (normOneToTwo R) ^ 2 :=
            Finset.sum_le_sum fun i hi => hrow_ge i (Finset.mem_filter.mp hi).2
        _ = (∑ i ∈ S, rowNormSq L i) * (normOneToTwo R) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ frobNormSq L * (normOneToTwo R) ^ 2 :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg fun i => rowNormSq_nonneg L i)
              (sq_nonneg _)
    have hT_eq : (T : ℝ) = 2 * (k : ℝ) := by dsimp [T, k]; push_cast; ring
    have hsq : (1 / Real.sqrt 2) ^ 2 ≤ (costFrob L R) ^ 2 := by
      unfold costFrob
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg T), frobNorm_sq]
      have hT_cast : ((2 * B * r : ℕ) : ℝ) = 2 * (k : ℝ) := hT_eq
      rw [hT_cast]
      have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have h1 : 1 / (2 * (k : ℝ)) * frobNormSq L * (normOneToTwo R) ^ 2 * 2 =
          (frobNormSq L * (normOneToTwo R) ^ 2) / (k : ℝ) := by field_simp [hk_posR.ne']
      rw [h1, le_div_iff₀ hk_posR, one_mul]
      exact hsum
    nlinarith [costFrob_nonneg L R, Real.sqrt_nonneg 2]
  -- Mode-II lower bounds follow identically to Theorem 3 since `A_{[k..2k-1, 0..k-1]} = (A_T^{(r)})_{[k..2k-1, 0..k-1]}`!
  have hsame_block : ∀ (i j : Fin T), k ≤ (i : ℕ) → (j : ℕ) < k →
      A i j = interleavedPrefixSum T r i j := by
    intro i j hi hj
    have hji : (j : ℕ) ≤ (i : ℕ) := by omega
    have hi_br : B * r ≤ (i : ℕ) := hi
    have hj_br : (j : ℕ) < B * r := hj
    simp [A, blockLowerTri, interleavedPrefixSum, hi_br, hj_br, hji]
  have hmode2 :
      max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt (B : ℝ) ≤ gamma2State s A ∧
      (1 / Real.sqrt 2) * max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt (B : ℝ) ≤ gammaFState s A := by
    -- Apply Theorem 2 with `J = {0..k-1}` and `I_b = [k + b*r, k + (b+1)*r)`.
    let J : Finset (Fin T) := Finset.univ.filter (fun j : Fin T => (j : ℕ) < k)
    let I : Fin B → Finset (Fin T) := fun b =>
      Finset.univ.filter (fun i : Fin T => k + (b : ℕ) * r ≤ (i : ℕ) ∧ (i : ℕ) < k + ((b : ℕ) + 1) * r)
    have hJ_card : J.card = k := by
      rw [show J = Finset.image (fun j : Fin k => Fin.castLE (by omega : k ≤ T) j) Finset.univ by
        ext j; simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.isLt⟩]
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective _)]; simp
    have hJ_ne : J.Nonempty := Finset.card_pos.mp (by rw [hJ_card]; exact hk_pos)
    have hI_card : ∀ b : Fin B, (I b).card = r := by
      intro b
      let f : Fin r → Fin T := fun t => ⟨k + (b : ℕ) * r + (t : ℕ), by
        have hb : (b : ℕ) + 1 ≤ B := b.isLt
        have h1 : ((b : ℕ) + 1) * r ≤ k := Nat.mul_le_mul_right r hb
        have : (b : ℕ) * r + r = ((b : ℕ) + 1) * r := by ring
        have ht := t.isLt
        omega⟩
      have hf_inj : Function.Injective f := fun a b' h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [f] at this; omega)
      rw [show I b = Finset.image f Finset.univ by
        ext i; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        have : (b : ℕ) * r + r = ((b : ℕ) + 1) * r := by ring
        constructor
        · intro ⟨h1, h2⟩; exact ⟨⟨(i : ℕ) - (k + (b : ℕ) * r), by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨t, rfl⟩; dsimp; omega]
      rw [Finset.card_image_of_injective _ hf_inj]; simp
    have hI_ne : ∀ b : Fin B, (I b).Nonempty := fun b =>
      Finset.card_pos.mp (by rw [hI_card b]; exact hr)
    have hI_ord : ∀ b₁ b₂ : Fin B, b₁ < b₂ → ∀ i₁ ∈ I b₁, ∀ i₂ ∈ I b₂, i₁ < i₂ := by
      intro b₁ b₂ hlt i₁ hi₁ i₂ hi₂
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hb : ((b₁ : ℕ) + 1) * r ≤ (b₂ : ℕ) * r := Nat.mul_le_mul_right r hlt
      exact Fin.lt_def.mpr (by omega)
    have hIall_card : (Finset.univ.biUnion I).card = k := by
      have hdisj : Pairwise (fun b₁ b₂ : Fin B => Disjoint (I b₁) (I b₂)) := by
        intro b₁ b₂ hne
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact lt_irrefl i (hI_ord b₁ b₂ hlt i hi₁ i hi₂)
        · exact lt_irrefl i (hI_ord b₂ b₁ hgt i hi₂ i hi₁)
      rw [Finset.card_biUnion (fun b₁ _ b₂ _ hne => hdisj hne)]
      simp [hI_card, k]
    have hMb_tail : ∀ b : Fin B,
        tailSingularSum (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) s =
          ((r - s : ℕ) : ℝ) * Real.sqrt (B : ℝ) := by
      intro b
      let Mb := A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)
      have hMM : Mb * Mbᵀ = (B : ℝ) • (1 : Matrix (I b) (I b) ℝ) := by
        ext i₁ i₂
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have hi₁ := (Finset.mem_filter.mp i₁.2).2
        have hi₂ := (Finset.mem_filter.mp i₂.2).2
        by_cases heq : i₁ = i₂
        · subst heq; simp only [↓reduceIte, mul_one]
          let r₀ : ℕ := (i₁.1 : ℕ) % r
          have hr₀ : r₀ < r := Nat.mod_lt _ hr
          let g : Fin B → J := fun q =>
            ⟨⟨(q : ℕ) * r + r₀, by
              have hq : (q : ℕ) + 1 ≤ B := q.isLt
              have h1 : (q : ℕ) * r + r ≤ k := by
                have : (q : ℕ) * r + r = ((q : ℕ) + 1) * r := by ring
                rw [this]; exact Nat.mul_le_mul_right r hq
              omega⟩, by
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
              have hq : (q : ℕ) + 1 ≤ B := q.isLt
              have h1 : (q : ℕ) * r + r ≤ k := by
                have : (q : ℕ) * r + r = ((q : ℕ) + 1) * r := by ring
                rw [this]; exact Nat.mul_le_mul_right r hq
              omega⟩
          have hg_inj : Function.Injective g := fun q₁ q₂ h => by
            have hval : (q₁ : ℕ) * r + r₀ = (q₂ : ℕ) * r + r₀ := congrArg (fun x => (x.1 : ℕ)) h
            exact Fin.ext (Nat.eq_of_mul_eq_mul_right hr (by omega))
          have hterm : ∀ j : J, Mb i₁ j * Mbᵀ j i₁ = if j ∈ Finset.image g Finset.univ then (1 : ℝ) else 0 := by
            intro j
            have hj : (j.1 : ℕ) < B * r := (Finset.mem_filter.mp j.2).2
            have hi1k : B * r ≤ (i₁.1 : ℕ) := by dsimp [k] at hi₁; omega
            have hji : (j.1 : ℕ) ≤ (i₁.1 : ℕ) := by omega
            simp only [Mb, Matrix.transpose_apply, Matrix.submatrix_apply, A, blockLowerTri,
              hi1k, hj, true_and]
            have hiff : ((i₁.1 : ℕ) - (j.1 : ℕ)) % r = 0 ↔ j ∈ Finset.image g Finset.univ := by
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · intro hmod
                have hmod_eq : (j.1 : ℕ) % r = r₀ := by
                  have hsub := Nat.sub_add_cancel hji
                  have h1 : ((i₁.1 : ℕ) - (j.1 : ℕ) + (j.1 : ℕ)) % r = (i₁.1 : ℕ) % r := by rw [hsub]
                  rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod] at h1; exact h1
                refine ⟨⟨(j.1 : ℕ) / r, (Nat.div_lt_iff_lt_mul hr).mpr hj⟩,
                  Subtype.ext (Fin.ext ?_)⟩
                change (j.1 : ℕ) / r * r + r₀ = (j.1 : ℕ)
                rw [← hmod_eq, mul_comm, Nat.div_add_mod]
              · rintro ⟨q, hq⟩
                have hjval : (j.1 : ℕ) = (q : ℕ) * r + r₀ := (congrArg (fun x => (x.1 : ℕ)) hq).symm
                have hdiv : (i₁.1 : ℕ) = r * ((i₁.1 : ℕ) / r) + r₀ := (Nat.div_add_mod _ _).symm
                have hle_q : (q : ℕ) ≤ (i₁.1 : ℕ) / r := by
                  have h1 : (q : ℕ) * r ≤ r * ((i₁.1 : ℕ) / r) := by omega
                  rw [mul_comm r] at h1; exact Nat.le_of_mul_le_mul_right h1 hr
                have hsub : (i₁.1 : ℕ) - (j.1 : ℕ) = ((i₁.1 : ℕ) / r - (q : ℕ)) * r := by
                  rw [Nat.sub_mul]; have : r * ((i₁.1 : ℕ) / r) = ((i₁.1 : ℕ) / r) * r := mul_comm _ _; omega
                rw [hsub, Nat.mul_mod_left]
            by_cases hmod : ((i₁.1 : ℕ) - (j.1 : ℕ)) % r = 0
            · simp [hmod, hiff.mp hmod]
            · simp [hmod, mt hiff.mpr hmod]
          simp_rw [hterm]
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
        · simp only [heq, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hj : (j.1 : ℕ) < B * r := (Finset.mem_filter.mp j.2).2
          have hi1k : B * r ≤ (i₁.1 : ℕ) := by dsimp [k] at hi₁; omega
          have hi2k : B * r ≤ (i₂.1 : ℕ) := by dsimp [k] at hi₂; omega
          simp only [Mb, Matrix.transpose_apply, Matrix.submatrix_apply, A, blockLowerTri,
            hi1k, hi2k, hj, true_and]
          by_cases h1 : ((i₁.1 : ℕ) - (j.1 : ℕ)) % r = 0
          · have h2 : ((i₂.1 : ℕ) - (j.1 : ℕ)) % r ≠ 0 := by
              intro h2
              have hm1 : (i₁.1 : ℕ) % r = (j.1 : ℕ) % r := by
                have hsub := Nat.sub_add_cancel (by omega : (j.1 : ℕ) ≤ (i₁.1 : ℕ))
                have := congrArg (· % r) hsub; rw [Nat.add_mod, h1, zero_add, Nat.mod_mod] at this; exact this.symm
              have hm2 : (i₂.1 : ℕ) % r = (j.1 : ℕ) % r := by
                have hsub := Nat.sub_add_cancel (by omega : (j.1 : ℕ) ≤ (i₂.1 : ℕ))
                have := congrArg (· % r) hsub; rw [Nat.add_mod, h2, zero_add, Nat.mod_mod] at this; exact this.symm
              have hne_val : (i₁.1 : ℕ) ≠ (i₂.1 : ℕ) := fun h => heq (Subtype.ext (Fin.ext h))
              have hbase : k + (b : ℕ) * r + r = k + ((b : ℕ) + 1) * r := by ring
              have hm12 : (i₁.1 : ℕ) % r = (i₂.1 : ℕ) % r := hm1.trans hm2.symm
              rcases lt_or_gt_of_ne hne_val with hlt | hgt
              · have hlt' : (i₂.1 : ℕ) - (i₁.1 : ℕ) < r := by omega
                have hpos' : 0 < (i₂.1 : ℕ) - (i₁.1 : ℕ) := by omega
                have hmod0 : ((i₂.1 : ℕ) - (i₁.1 : ℕ)) % r = 0 := by
                  have h1d := Nat.div_add_mod (i₁.1 : ℕ) r
                  have h2d := Nat.div_add_mod (i₂.1 : ℕ) r
                  have hq : (i₁.1 : ℕ) / r ≤ (i₂.1 : ℕ) / r := Nat.div_le_div_right (Nat.le_of_lt hlt)
                  have hsub : (i₂.1 : ℕ) - (i₁.1 : ℕ) = r * ((i₂.1 : ℕ) / r - (i₁.1 : ℕ) / r) := by
                    rw [Nat.mul_sub_left_distrib]; omega
                  rw [hsub, Nat.mul_mod_right]
                rw [Nat.mod_eq_of_lt hlt'] at hmod0; omega
              · have hlt' : (i₁.1 : ℕ) - (i₂.1 : ℕ) < r := by omega
                have hpos' : 0 < (i₁.1 : ℕ) - (i₂.1 : ℕ) := by omega
                have hmod0 : ((i₁.1 : ℕ) - (i₂.1 : ℕ)) % r = 0 := by
                  have h1d := Nat.div_add_mod (i₁.1 : ℕ) r
                  have h2d := Nat.div_add_mod (i₂.1 : ℕ) r
                  have hq : (i₂.1 : ℕ) / r ≤ (i₁.1 : ℕ) / r := Nat.div_le_div_right (Nat.le_of_lt hgt)
                  have hsub : (i₁.1 : ℕ) - (i₂.1 : ℕ) = r * ((i₁.1 : ℕ) / r - (i₂.1 : ℕ) / r) := by
                    rw [Nat.mul_sub_left_distrib]; omega
                  rw [hsub, Nat.mul_mod_right]
                rw [Nat.mod_eq_of_lt hlt'] at hmod0; omega
            simp [h1, h2]
          · simp [h1]
      have htail := tailSingularSum_of_mul_transpose_eq_smul_one Mb (Nat.cast_nonneg B) hMM s
      rwa [Fintype.card_coe, hI_card b] at htail
    have htailSum :
        ∑ b : Fin B, tailSingularSum (A.submatrix (Subtype.val : I b → Fin T) (Subtype.val : J → Fin T)) s =
        (B : ℝ) * ((r - s : ℕ) : ℝ) * Real.sqrt (B : ℝ) := by
      simp_rw [hMb_tail, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hfrac_rs : ((r - s : ℕ) : ℝ) / (r : ℝ) = max 0 (1 - (s : ℝ) / (r : ℝ)) := by
      have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      by_cases hsr : s ≤ r
      · rw [Nat.cast_sub hsr, sub_div, div_self hr_posR.ne', max_eq_right]
        have : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
        have : (s : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr_posR).mpr this
        linarith
      · have : r - s = 0 := by omega
        rw [this, Nat.cast_zero, zero_div, max_eq_left]
        have : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show r ≤ s by omega)
        have : 1 ≤ (s : ℝ) / (r : ℝ) := (one_le_div hr_posR).mpr this
        linarith
    refine ⟨le_gamma2State fun m L R C_in hLR' hL hq => ?_,
            le_gammaFState fun m L R C_in hLR' hL hq => ?_⟩
    · have hinf := theorem2_block_hankel_inf hB A I hI_ne hI_ord J hJ_ne L C_in hL hq R one_pos
      have hΔ0 : (A - L * R).submatrix (Subtype.val : (Finset.univ.biUnion I) → Fin T)
          (Subtype.val : J → Fin T) = 0 := by rw [hLR', sub_self]; rfl
      have hfrob0 : frobNorm (0 : Matrix (Finset.univ.biUnion I) J ℝ) = 0 := by
        simp [frobNorm, frobNormSq]
      dsimp only at hinf
      rw [htailSum, hIall_card, hJ_card, hΔ0, hfrob0, mul_zero, add_zero, min_self, one_mul, one_mul] at hinf
      have hB_ne : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
      have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
      have hk_cast : (k : ℝ) = (B : ℝ) * (r : ℝ) := by dsimp [k]; push_cast; rfl
      rw [Real.sqrt_mul_self (Nat.cast_nonneg k), hk_cast] at hinf
      have heq : (B : ℝ) * ((r - s : ℕ) : ℝ) * Real.sqrt (B : ℝ) / ((B : ℝ) * (r : ℝ)) =
          max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt (B : ℝ) := by
        rw [← hfrac_rs]; field_simp [hB_ne, hr_ne]
      rwa [heq] at hinf
    · have hfrob := theorem2_block_hankel_frob hT_pos A I hI_ne hI_ord J hJ_ne L C_in hL hq R one_pos
      have hΔ0 : (A - L * R).submatrix (Subtype.val : (Finset.univ.biUnion I) → Fin T)
          (Subtype.val : J → Fin T) = 0 := by rw [hLR', sub_self]; rfl
      have hfrob0 : frobNorm (0 : Matrix (Finset.univ.biUnion I) J ℝ) = 0 := by
        simp [frobNorm, frobNormSq]
      dsimp only at hfrob
      rw [htailSum, hJ_card, hΔ0, hfrob0, mul_zero, add_zero, min_self, one_mul, one_mul] at hfrob
      have hB_ne : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
      have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
      have hk_cast : (k : ℝ) = (B : ℝ) * (r : ℝ) := by dsimp [k]; push_cast; rfl
      have hT_cast : (T : ℝ) = 2 * ((B : ℝ) * (r : ℝ)) := by dsimp [T]; push_cast; ring
      have heq : (B : ℝ) * ((r - s : ℕ) : ℝ) * Real.sqrt (B : ℝ) / Real.sqrt ((T : ℝ) * (k : ℝ)) =
          (1 / Real.sqrt 2) * max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt (B : ℝ) := by
        rw [← hfrac_rs, hk_cast, hT_cast,
            show 2 * ((B : ℝ) * (r : ℝ)) * ((B : ℝ) * (r : ℝ)) = 2 * (((B : ℝ) * (r : ℝ)) ^ 2) by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (by positivity)]
        have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hB_ne, hr_ne, hsq2]
      rwa [heq] at hfrob
  exact ⟨le_antisymm hgamma2_le hgamma2_ge, le_antisymm hgammaF_le hgammaF_ge, hmode2.1, hmode2.2⟩

end Theorem6Part1

section LemmaC1AndTheorem7

/-- **Lemma C.1 (Cut-by-Cut Rank Formula, `w = 1`)**:
For `w = 1`, `W^{(1)} = I_T` has zero strictly lower-triangular part, so every Hankel cut has rank `0`. -/
lemma lemma_C1_slidingWindow_cut_rank_one (T : ℕ) (k : Fin (T + 1)) :
    hankelRank (slidingWindow T 1) id id k = 0 := by
  unfold hankelRank
  have hzero : hankelBlock (slidingWindow T 1) id id k = 0 := by
    ext r c
    have hr : (k : ℕ) ≤ (r.1 : ℕ) := r.2
    have hc : (c.1 : ℕ) < (k : ℕ) := c.2
    simp only [hankelBlock, slidingWindow, Matrix.zero_apply]
    split_ifs <;> first | rfl | omega
  rw [hzero, Matrix.rank_zero]

/-- **Lemma C.1 (Exact Cut-by-Cut Sliding-Window Rank Formula, `2 ≤ w ≤ T`)**:
For `T ≥ 2`, `2 ≤ w ≤ T`, and every cut `k ∈ {1, ..., T - 1}`:
`rank(W^{(w)}_{[k+1:T, 1:k]}) = min(k, T - k, w - 1, T - w + 1)`. -/
theorem lemma_C1_slidingWindow_cut_rank {T w : ℕ} (hw2 : 2 ≤ w) (hwT : w ≤ T)
    (k : Fin (T + 1)) (hk1 : 1 ≤ (k : ℕ)) (_hkT : (k : ℕ) ≤ T - 1) :
    hankelRank (slidingWindow T w) id id k =
      min (min (k : ℕ) (T - (k : ℕ))) (min (w - 1) (T - w + 1)) := by
  classical
  let B := hankelBlock (slidingWindow T w) id id k
  let eVec : ℕ → ({c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)} → ℝ) :=
    fun m c => if m ≤ (c.1 : ℕ) then 1 else 0
  let lo : ℕ := if (k : ℕ) < w then 0 else (k : ℕ) + 1 - w
  let hi : ℕ := min (T + 1 - w) (k : ℕ)
  let S : Finset ℕ := Finset.Ico lo hi
  have hlo_le_hi : lo ≤ hi := by
    dsimp [lo, hi]
    split_ifs <;> omega
  -- Step 1: Span of rows of `B` equals span of `{eVec m | m ∈ S}`.
  have hspan : Submodule.span ℝ (Set.range B.row) = Submodule.span ℝ (Set.range (fun m : S => eVec m.1)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      have hr : (k : ℕ) ≤ (r.1 : ℕ) := r.2
      have hrT : (r.1 : ℕ) < T := r.1.isLt
      by_cases hrow0 : (k : ℕ) + w - 1 ≤ (r.1 : ℕ)
      · have hzero : B.row r = 0 := by
          funext c
          have hc : (c.1 : ℕ) < (k : ℕ) := c.2
          simp only [Matrix.row, B, hankelBlock, slidingWindow, Pi.zero_apply]
          split_ifs <;> first | rfl | omega
        rw [hzero]
        exact Submodule.zero_mem _
      · let m : ℕ := if (r.1 : ℕ) < w then 0 else (r.1 : ℕ) + 1 - w
        have hm_mem : m ∈ S := by
          simp only [S, Finset.mem_Ico, m, lo, hi]
          split_ifs <;> omega
        have hrow_eq : B.row r = eVec m := by
          funext c
          have hc : (c.1 : ℕ) < (k : ℕ) := c.2
          simp only [Matrix.row, B, hankelBlock, slidingWindow, eVec, m]
          split_ifs <;> first | rfl | omega
        rw [hrow_eq]
        exact Submodule.subset_span ⟨⟨m, hm_mem⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨m, hm⟩, rfl⟩
      simp only [S, Finset.mem_Ico, lo, hi] at hm
      -- Witness row `r = max k (m + w - 1)` whose row equals `eVec m`.
      let rVal : ℕ := max (k : ℕ) (m + w - 1)
      have hr_lt : rVal < T := by
        dsimp [rVal]
        split_ifs at hm <;> omega
      have hr_ge : (k : ℕ) ≤ rVal := le_max_left _ _
      let r : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)} := ⟨⟨rVal, hr_lt⟩, hr_ge⟩
      have hrow_eq : B.row r = eVec m := by
        funext c
        have hc : (c.1 : ℕ) < (k : ℕ) := c.2
        simp only [Matrix.row, B, hankelBlock, slidingWindow, eVec, r, rVal]
        split_ifs at hm ⊢ <;> first | rfl | omega
      dsimp only
      rw [← hrow_eq]
      exact Submodule.subset_span ⟨r, rfl⟩
  -- Step 2: Echelon vectors `{eVec m | m ∈ S}` are linearly independent.
  have hli : LinearIndependent ℝ (fun m : S => eVec m.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    have hex : ∃ m : S, g m ≠ 0 := by
      by_contra hall; push Not at hall; exact hne hall
    -- Pick the minimal `m ∈ S` with `g m ≠ 0`.
    let supp : Finset S := Finset.univ.filter (fun m : S => g m ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      obtain ⟨m, hm⟩ := hex
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    let m₀ : S := supp.min' hsupp_ne
    have hm₀_ne : g m₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem supp hsupp_ne)).2
    have hm₀_lt_k : m₀.1 < (k : ℕ) := by
      have hm := Finset.mem_Ico.mp m₀.2
      dsimp [hi] at hm
      omega
    -- Evaluate `∑ m : S, g m • eVec m.1 = 0` at column `c = m₀`.
    let c₀ : {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)} :=
      ⟨⟨m₀.1, by omega⟩, hm₀_lt_k⟩
    have heval : (∑ m : S, g m • eVec m.1) c₀ = 0 := congrFun hg c₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
    have hsingle : ∑ m : S, g m * eVec m.1 c₀ = g m₀ := by
      rw [Finset.sum_eq_single m₀]
      · simp [eVec, c₀]
      · intro m _ hm_ne
        by_cases hlt : m.1 < m₀.1
        · have hm0 : g m = 0 := by
            by_contra hgn
            have hmem : m ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgn⟩
            have hle : m₀ ≤ m := Finset.min'_le supp m hmem
            have : m₀.1 ≤ m.1 := hle
            omega
          rw [hm0, zero_mul]
        · have hgt : m₀.1 < m.1 := by
            have hneq : m.1 ≠ m₀.1 := fun h => hm_ne (Subtype.ext h)
            omega
          have he0 : eVec m.1 c₀ = 0 := by
            simp only [eVec, c₀]
            have : ¬ m.1 ≤ m₀.1 := by omega
            simp [this]
          rw [he0, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ m₀) hmem
    rw [hsingle] at heval
    exact hm₀_ne heval
  -- Step 3: Compute `B.rank = finrank (span rows) = #S = hi - lo = min(k, T - k, w - 1, T - w + 1)`.
  have hrank : B.rank = S.card := by
    rw [← Matrix.finrank_span_range_row, hspan, finrank_span_eq_card hli, Fintype.card_coe]
  change B.rank = min (min (k : ℕ) (T - (k : ℕ))) (min (w - 1) (T - w + 1))
  rw [hrank]
  simp only [S, Nat.card_Ico, lo, hi]
  split_ifs <;> omega

/-- **Lemma C.1 (Exact Sliding-Window Quasiseparable Rank Formula)**:
For `T ≥ 2` and `1 ≤ w ≤ T`:
`qrank(W^{(w)}) = 0` if `w = 1`, and `qrank(W^{(w)}) = min(w - 1, T - w + 1)` if `2 ≤ w ≤ T`. -/
theorem lemma_C1_slidingWindow_qrank {T w : ℕ} (hT : 2 ≤ T) (hw1 : 1 ≤ w) (hwT : w ≤ T) :
    qrank (slidingWindow T w) id id =
      if w = 1 then 0 else min (w - 1) (T - w + 1) := by
  by_cases hw : w = 1
  · subst hw
    simp only [↓reduceIte]
    exact Nat.eq_zero_of_le_zero ((qrank_le_iff _ _ _ 0).mpr fun k => by
      rw [lemma_C1_slidingWindow_cut_rank_one])
  · simp only [hw, ↓reduceIte]
    have hw2 : 2 ≤ w := by omega
    apply le_antisymm
    · rw [qrank_le_iff]
      intro k
      by_cases hk0 : (k : ℕ) = 0
      · have hk' : k = 0 := Fin.ext hk0
        rw [hk', hankelRank_zero]
        exact Nat.zero_le _
      · by_cases hkT : (k : ℕ) = T
        · have hk' : k = Fin.last T := Fin.ext hkT
          rw [hk', hankelRank_last]
          exact Nat.zero_le _
        · have hk1 : 1 ≤ (k : ℕ) := by omega
          have hkT1 : (k : ℕ) ≤ T - 1 := by have := k.isLt; omega
          rw [lemma_C1_slidingWindow_cut_rank hw2 hwT k hk1 hkT1]
          exact min_le_right _ _
    · -- Attained at the midpoint cut `k = T / 2`!
      let kmid : Fin (T + 1) := ⟨T / 2, by omega⟩
      have hk1 : 1 ≤ (kmid : ℕ) := by dsimp [kmid]; omega
      have hkT1 : (kmid : ℕ) ≤ T - 1 := by dsimp [kmid]; omega
      have hmid := lemma_C1_slidingWindow_cut_rank hw2 hwT kmid hk1 hkT1
      have hle := hankelRank_le_qrank (slidingWindow T w) id id kmid
      rw [hmid] at hle
      have hmin_eq : min (min (kmid : ℕ) (T - (kmid : ℕ))) (min (w - 1) (T - w + 1)) =
          min (w - 1) (T - w + 1) := by
        dsimp [kmid]
        omega
      omega

/-- **Lemma C.1 (Exact `w - 1` Regime Characterization)**:
For `T ≥ 2` and `1 ≤ w ≤ T`, `qrank(W^{(w)}) = w - 1 ↔ w ≤ T / 2 + 1`. -/
theorem lemma_C1_slidingWindow_qrank_eq_pred_iff {T w : ℕ}
    (hT : 2 ≤ T) (hw1 : 1 ≤ w) (hwT : w ≤ T) :
    qrank (slidingWindow T w) id id = w - 1 ↔ w ≤ T / 2 + 1 := by
  rw [lemma_C1_slidingWindow_qrank hT hw1 hwT]
  split_ifs with hw <;> omega

/-- **Lemma C.1 Explicit Verification**: `T = w = 8 ⇒ qrank(W^{(8)}) = 1`
(confirming that full-horizon sliding window is prefix sum, NOT rank `w - 1 = 7`!). -/
theorem lemma_C1_slidingWindow_8_8 :
    qrank (slidingWindow 8 8) id id = 1 := by
  rw [lemma_C1_slidingWindow_qrank (by omega) (by omega) (by omega)]
  norm_num

/-- **Lemma C.1 Explicit Midpoint Witness**: `T = 8, w = 5 ⇒ qrank(W^{(5)}) = 4 = ⌊8/2⌋`. -/
theorem lemma_C1_slidingWindow_8_5 :
    qrank (slidingWindow 8 5) id id = 4 := by
  rw [lemma_C1_slidingWindow_qrank (by omega) (by omega) (by omega)]
  norm_num

/-- Universal upper bound for any square matrix `A ∈ ℝ^{T × T}`: `qrank(A) ≤ ⌊T / 2⌋`. -/
theorem qrank_square_le_half {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) :
    qrank A id id ≤ T / 2 := by
  rw [qrank_le_iff]
  intro k
  unfold hankelRank
  have hcol : (hankelBlock A id id k).rank ≤
      Fintype.card {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)} :=
    Matrix.rank_le_card_width _
  have hrow : (hankelBlock A id id k).rank ≤
      Fintype.card {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)} :=
    Matrix.rank_le_card_height _
  have hcard_col : Fintype.card {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)} = (k : ℕ) := by
    have hk : (k : ℕ) ≤ T := Nat.le_of_lt_succ k.isLt
    rw [Fintype.card_subtype]
    rw [show Finset.univ.filter (fun c : Fin T => ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)) =
        Finset.image (fun j : Fin (k : ℕ) => Fin.castLE hk j) Finset.univ by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq, Finset.mem_image]
      constructor
      · intro hc; exact ⟨⟨c.1, hc⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt]
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective _)]
    simp
  have hcard_row : Fintype.card {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)} = T - (k : ℕ) := by
    have hk : (k : ℕ) ≤ T := Nat.le_of_lt_succ k.isLt
    rw [Fintype.card_subtype]
    let g : Fin (T - (k : ℕ)) → Fin T := fun j => ⟨(k : ℕ) + (j : ℕ), by omega⟩
    have hg_inj : Function.Injective g := fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [g] at this; omega)
    rw [show Finset.univ.filter (fun r : Fin T => (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)) =
        Finset.image g Finset.univ by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq, Finset.mem_image, g]
      constructor
      · intro hr; exact ⟨⟨(r : ℕ) - (k : ℕ), by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩; dsimp; omega]
    rw [Finset.card_image_of_injective _ hg_inj]
    simp
  omega

/-- Exact quasiseparable rank of the prefix-sum matrix `P_T`: `qrank(P_T) = 1` for `T ≥ 2`. -/
theorem qrank_prefixSum {T : ℕ} (hT : 2 ≤ T) :
    qrank (prefixSum T) id id = 1 := by
  have heq : prefixSum T = slidingWindow T T := by
    ext i j
    simp only [prefixSum, slidingWindow]
    have hi := i.isLt
    split_ifs <;> first | rfl | omega
  rw [heq, lemma_C1_slidingWindow_qrank hT (by omega) le_rfl]
  have hne : T ≠ 1 := by omega
  simp only [hne, ↓reduceIte]
  omega

/-- **Theorem 7 (`thm:hierarchy`, Inclusion 1 — Banded ⊆ Mode-II `(b-1)`-State)**:
Every causal `b`-banded square lower-triangular matrix `L` satisfies `qrank(L) ≤ b - 1`. -/
theorem theorem7_banded_qrank_le {T b : ℕ} (hb : 1 ≤ b)
    (L : Matrix (Fin T) (Fin T) ℝ) (hband : IsBandedLower b L) :
    qrank L id id ≤ b - 1 := by
  rw [qrank_le_iff]
  intro k
  unfold hankelRank
  -- Every nonzero column `c` of `hankelBlock L id id k` has `k - (b - 1) ≤ c < k`.
  let activeCols : Finset {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)} :=
    Finset.univ.filter (fun c => (k : ℕ) ≤ (c.1 : ℕ) + (b - 1))
  have hcol_zero : ∀ c : {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)},
      c ∉ activeCols → ∀ r : {r : Fin T // (k : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)},
      hankelBlock L id id k r c = 0 := by
    intro c hc r
    simp only [activeCols, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hc
    by_contra hne
    have h1 := hband r.1 c.1 hne
    have hr := r.2
    dsimp at hr
    omega
  -- Range of `hankelBlock.mulVecLin` is contained in the span of the `activeCols` columns!
  have hsub : LinearMap.range (hankelBlock L id id k).mulVecLin ≤
      Submodule.span ℝ (Set.range (fun c : activeCols => (hankelBlock L id id k).col c.1)) := by
    rintro _ ⟨v, rfl⟩
    have hrepr : (hankelBlock L id id k).mulVecLin v =
        ∑ c ∈ activeCols, v c • (hankelBlock L id id k).col c := by
      funext r
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
      symm
      calc
        ∑ c ∈ activeCols, v c * hankelBlock L id id k r c
          = ∑ c : {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)},
              v c * hankelBlock L id id k r c := by
              refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
              rw [hcol_zero c hc r, mul_zero]
        _ = ∑ c, hankelBlock L id id k r c * v c :=
              Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hrepr]
    refine Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
  have hcard_active : activeCols.card ≤ b - 1 := by
    let f : {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (k : ℕ)} → ℕ :=
      fun c => (k : ℕ) - 1 - (c.1 : ℕ)
    have hf_inj : Set.InjOn f (activeCols : Set _) := by
      intro c₁ _ c₂ _ h
      dsimp [f] at h
      have hc₁ := c₁.2; have hc₂ := c₂.2; dsimp at hc₁ hc₂
      exact Subtype.ext (Fin.ext (by omega))
    have hf_maps : Set.MapsTo f (activeCols : Set _) (Finset.range (b - 1) : Set ℕ) := by
      intro c hc
      simp only [Finset.mem_coe, activeCols, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_coe, Finset.mem_range, f]
      have hc_lt := c.2; dsimp at hc_lt
      omega
    calc
      activeCols.card ≤ (Finset.range (b - 1)).card := Finset.card_le_card_of_injOn f hf_maps hf_inj
      _ = b - 1 := Finset.card_range _
  rw [← Matrix.finrank_range_mulVecLin]
  calc
    Module.finrank ℝ (LinearMap.range (hankelBlock L id id k).mulVecLin)
      ≤ Module.finrank ℝ (Submodule.span ℝ
          (Set.range (fun c : activeCols => (hankelBlock L id id k).col c.1))) :=
        Submodule.finrank_mono hsub
    _ ≤ (Set.range (fun c : activeCols => (hankelBlock L id id k).col c.1)).toFinset.card :=
        finrank_span_le_card _
    _ ≤ Fintype.card activeCols := by
        rw [Set.toFinset_range]; exact Finset.card_image_le
    _ = activeCols.card := Fintype.card_coe _
    _ ≤ b - 1 := hcard_active

/-- **Theorem 7 (`thm:hierarchy`, Strict Inclusion: Banded ⊊ Mode-II `(b-1)`-State for `2 ≤ b < T`)**:
Witnessed by `P_T`, which is causal with `qrank(P_T) = 1 ≤ b - 1`, yet is NOT `b`-banded. -/
theorem theorem7_banded_strict_subset_mode2 {T b : ℕ} (hb2 : 2 ≤ b) (hbT : b < T) :
    IsCausal (prefixSum T) id id ∧
    qrank (prefixSum T) id id ≤ b - 1 ∧
    ¬ IsBandedLower b (prefixSum T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [prefixSum]
    have hnot : ¬ (j : ℕ) ≤ (i : ℕ) := not_le.mpr hij
    simp [hnot]
  · rw [qrank_prefixSum (by omega)]; omega
  · intro hband
    have hne : prefixSum T ⟨T - 1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
      simp [prefixSum]
    have hlt := (hband ⟨T - 1, by omega⟩ ⟨0, by omega⟩ hne).2
    dsimp at hlt
    omega

/-- **Theorem 7 (`thm:hierarchy`, Strict Inclusion: Mode-I `s`-State ⊊ Mode-II `s`-State — Exact Feasibility)**:
For every `0 ≤ s` with `2s + 1 ≤ ⌊T / 2⌋` (i.e., `4s + 2 ≤ T`), on `W^{(2s+2)}`:
1. NO exact causal Mode-I `s`-state factorization `L * R = W^{(2s+2)}` exists (for any number of
   intermediate channels `m` and any partition `C_mid`), because `qrank(W^{(2s+2)}) = 2s + 1 > 2s`,
2. Yet `(1, W^{(2s+2)})` is an exact Mode-II `0`-state (hence `s`-state) factorization! -/
theorem theorem7_mode1_vs_mode2_feasibility {T s : ℕ} (hT : 4 * s + 2 ≤ T) :
    let W := slidingWindow T (2 * s + 2)
    (∀ (m : ℕ) (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
       (C_mid : Fin m → Fin T),
       L * R = W → qrank L id C_mid ≤ s → qrank R C_mid id ≤ s → False) ∧
    (IsCausal (1 : Matrix (Fin T) (Fin T) ℝ) id id ∧
     qrank (1 : Matrix (Fin T) (Fin T) ℝ) id id ≤ s ∧
     (1 : Matrix (Fin T) (Fin T) ℝ) * W = W) := by
  intro W
  have hqW : qrank W id id = 2 * s + 1 := by
    rw [lemma_C1_slidingWindow_qrank (by omega) (by omega) (by omega)]
    have hne : 2 * s + 2 ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    omega
  refine ⟨?_, ?_, ?_, Matrix.one_mul W⟩
  · intro m L R C_mid hLR hL hR
    have hsub := mode1_qrank_le_add (L := L) (R := R) (C_out := id) (C_mid := C_mid) (C_in := id)
    rw [hLR, hqW] at hsub
    omega
  · intro i j hij
    exact Matrix.one_apply_ne (ne_of_lt hij)
  · have hq1 : qrank (1 : Matrix (Fin T) (Fin T) ℝ) id id = 0 := by
      have heq : (1 : Matrix (Fin T) (Fin T) ℝ) = slidingWindow T 1 := by
        ext i j
        simp only [Matrix.one_apply, slidingWindow]
        split_ifs with h1 h2 h3
        · rfl
        · exfalso; subst h1; omega
        · exfalso; exact h1 (Fin.ext (by omega))
        · rfl
      rw [heq, lemma_C1_slidingWindow_qrank (by omega) le_rfl (by omega)]
      simp
    omega

/-- **Theorem 7 (`thm:hierarchy`, Strict Inclusion: Causal Square Factor Classes for `0 ≤ s < ⌊T / 2⌋`)**:
The exact causal pair `(1, W^{(s+2)})` has `qrank(1) = 0 ≤ s`, yet `qrank(W^{(s+2)}) = s + 1 > s`. -/
theorem theorem7_mode1_vs_mode2_causal_classes {T s : ℕ} (hsT : 2 * s + 2 ≤ T) :
    let W := slidingWindow T (s + 2)
    IsCausal W id id ∧
    qrank (1 : Matrix (Fin T) (Fin T) ℝ) id id = 0 ∧
    qrank W id id = s + 1 := by
  intro W
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [W, slidingWindow]
    have hij' : (i : ℕ) < (j : ℕ) := hij
    split_ifs <;> first | rfl | omega
  · have heq : (1 : Matrix (Fin T) (Fin T) ℝ) = slidingWindow T 1 := by
      ext i j
      simp only [Matrix.one_apply, slidingWindow]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; subst h1; omega
      · exfalso; exact h1 (Fin.ext (by omega))
      · rfl
    rw [heq, lemma_C1_slidingWindow_qrank (by omega) le_rfl (by omega)]
    simp
  · rw [lemma_C1_slidingWindow_qrank (by omega) (by omega) (by omega)]
    have hne : s + 2 ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    omega

/-- **Theorem 7 (`thm:hierarchy`, Item (2) — Non-Inclusion of Banded Factors for High-`qrank` Workloads)**:
For `2 ≤ w ≤ ⌊T / 2⌋ + 1`, on `W^{(w)}`:
1. `(1, W^{(w)})` has `1`-banded `L` (`qrank(1) = 0`) yet `qrank(R) = w - 1`;
2. `(W^{(w)}, 1)` has `1`-banded `R` yet `qrank(L) = w - 1`. -/
theorem theorem7_banded_non_inclusion {T w : ℕ} (hw2 : 2 ≤ w) (hw_half : w ≤ T / 2 + 1) :
    let W := slidingWindow T w
    IsBandedLower 1 (1 : Matrix (Fin T) (Fin T) ℝ) ∧
    (1 : Matrix (Fin T) (Fin T) ℝ) * W = W ∧
    W * (1 : Matrix (Fin T) (Fin T) ℝ) = W ∧
    qrank (1 : Matrix (Fin T) (Fin T) ℝ) id id = 0 ∧
    qrank W id id = w - 1 := by
  intro W
  have hT2 : 2 ≤ T := by omega
  have hwT : w ≤ T := by omega
  refine ⟨?_, Matrix.one_mul W, Matrix.mul_one W, qrank_one, ?_⟩
  · intro i j hne
    have hij : i = j := by
      by_contra h
      exact hne (Matrix.one_apply_ne h)
    subst hij
    simp
  · exact (lemma_C1_slidingWindow_qrank_eq_pred_iff hT2 (by omega) hwT).mpr hw_half

/-- **Theorem 7 (`thm:hierarchy`, Item (1) — Strict Inclusion `Mode-II 0-State ⊊ Unconstrained γ₂` on `P_T`)**:
For every `T ≥ 2`:
1. `√T ≤ γ₂^{(0)}(P_T)` (every `0`-state causal noise correlator forces error at least `√T`);
2. `γ₂(P_T) < √T` (witnessed by `P_T^{1/2}` via `∑_{k=0}^{T-1} c_k² ≤ 1 + ∑_{k=1}^{T-1} 1/(3k+1) < √T`). -/
theorem theorem7_mode2_strict_subset_unconstrained_zero {T : ℕ} (hT : 2 ≤ T) :
    Real.sqrt (T : ℝ) ≤ gamma2State 0 (prefixSum T) ∧
    gamma2 (prefixSum T) < Real.sqrt (T : ℝ) := by
  have hT_pos : 0 < T := by omega
  -- Part 1: `0`-state causal `L` has pairwise disjoint row supports across time steps `0, ..., T - 1`.
  have hlb : Real.sqrt (T : ℝ) ≤ gamma2State 0 (prefixSum T) := by
    refine le_gamma2State fun m L R C_in hLR hL hq => ?_
    have hzero_past : ∀ (i : Fin T) (c : Fin m), (C_in c : ℕ) < (i : ℕ) → L i c = 0 := by
      intro i c hci
      let ki : Fin (T + 1) := ⟨(i : ℕ), by have := i.isLt; omega⟩
      have hrk : (hankelBlock L id C_in ki).rank = 0 := by
        have h1 := (qrank_le_iff L id C_in 0).mp hq ki
        exact Nat.eq_zero_of_le_zero h1
      have hB0 : hankelBlock L id C_in ki = 0 := by
        have hrk' : Module.finrank ℝ (LinearMap.range (hankelBlock L id C_in ki).mulVecLin) = 0 := by
          rw [Matrix.finrank_range_mulVecLin]; exact hrk
        have hbot : LinearMap.range (hankelBlock L id C_in ki).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp hrk'
        ext r' c'
        have hmem : (hankelBlock L id C_in ki).mulVecLin (Pi.single c' (1 : ℝ)) ∈
            LinearMap.range (hankelBlock L id C_in ki).mulVecLin := ⟨Pi.single c' 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        have hval := congrFun hmem r'
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hval
      have h := congrFun (congrFun hB0 ⟨i, le_rfl⟩) ⟨c, hci⟩
      simpa [hankelBlock] using h
    have hzero_ne : ∀ (i : Fin T) (c : Fin m), C_in c ≠ i → L i c = 0 := by
      intro i c hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hzero_past i c hlt
      · exact hL i c hgt
    let S : Fin T → Finset (Fin m) := fun i => Finset.univ.filter (fun c : Fin m => C_in c = i)
    have hdisj : Pairwise (fun i₁ i₂ : Fin T => Disjoint (S i₁) (S i₂)) := by
      intro i₁ i₂ hne
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      exact hne (hc₁.symm.trans hc₂)
    have hrow : ∀ i : Fin T, (1 : ℝ) ≤ rowNormSq L i * ∑ c ∈ S i, (R c ⟨0, hT_pos⟩) ^ 2 := by
      intro i
      have h1 : (1 : ℝ) = ∑ c ∈ S i, L i c * R c ⟨0, hT_pos⟩ := by
        have hP : (L * R) i ⟨0, hT_pos⟩ = 1 := by simp [hLR, prefixSum]
        rw [← hP, Matrix.mul_apply]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [hzero_ne i c hc, zero_mul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S i) (fun c => L i c) (fun c => R c ⟨0, hT_pos⟩)
      rw [← h1, one_pow] at hcs
      have hL_le : ∑ c ∈ S i, (L i c) ^ 2 ≤ rowNormSq L i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      exact hcs.trans (mul_le_mul_of_nonneg_right hL_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsum_sq : (T : ℝ) ≤ (costInf L R) ^ 2 := by
      calc
        (T : ℝ) = ∑ _i : Fin T, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin T, (normTwoToInf L) ^ 2 * ∑ c ∈ S i, (R c ⟨0, hT_pos⟩) ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              (hrow i).trans (mul_le_mul_of_nonneg_right (rowNormSq_le_normTwoToInf_sq L i)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ = (normTwoToInf L) ^ 2 * ∑ i : Fin T, ∑ c ∈ S i, (R c ⟨0, hT_pos⟩) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (normTwoToInf L) ^ 2 * ∑ c ∈ Finset.univ.biUnion S, (R c ⟨0, hT_pos⟩) ^ 2 := by
            rw [Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hdisj hne)]
        _ ≤ (normTwoToInf L) ^ 2 * colNormSq R ⟨0, hT_pos⟩ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
        _ ≤ (normTwoToInf L) ^ 2 * (normOneToTwo R) ^ 2 :=
            mul_le_mul_of_nonneg_left (colNormSq_le_normOneToTwo_sq R _) (sq_nonneg _)
        _ = (costInf L R) ^ 2 := by unfold costInf; ring
    have hrt := Real.sqrt_le_sqrt hsum_sq
    rwa [Real.sqrt_sq (costInf_nonneg L R)] at hrt
  -- Part 2: `γ₂(P_T) ≤ ∑_{k=0}^{T-1} c_k² < √T` for all `T ≥ 2`.
  have hlt : gamma2 (prefixSum T) < Real.sqrt (T : ℝ) := by
    have hle_sum : gamma2 (prefixSum T) ≤ ∑ k ∈ Finset.range T, (centralBinomCoeff k) ^ 2 := by
      have hfac := prefixSumSqrt_mul_self T
      calc
        gamma2 (prefixSum T) ≤ costInf (prefixSumSqrt T) (prefixSumSqrt T) :=
          gamma2_le_costInf _ _ hfac
        _ ≤ ∑ k ∈ Finset.range T, (centralBinomCoeff k) ^ 2 := by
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
          calc
            costInf (prefixSumSqrt T) (prefixSumSqrt T)
              ≤ Real.sqrt (∑ k ∈ Finset.range T, (centralBinomCoeff k) ^ 2) *
                  Real.sqrt (∑ k ∈ Finset.range T, (centralBinomCoeff k) ^ 2) :=
                mul_le_mul hL hR (normOneToTwo_nonneg _) (Real.sqrt_nonneg _)
            _ = ∑ k ∈ Finset.range T, (centralBinomCoeff k) ^ 2 := Real.mul_self_sqrt hS_nn
    have hsum_lt : ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Finset.range n, (centralBinomCoeff k) ^ 2 < Real.sqrt (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        rcases m with _ | m
        · omega
        · rcases m with _ | m
          · -- `n = 2`: `1 + 1/4 = 5/4 < √2` since `(5/4)² = 25/16 < 2`.
            rw [Finset.sum_range_succ, Finset.sum_range_one]
            simp only [centralBinomCoeff, mul_zero, zero_add, one_mul]
            have h2 : ((1 + 1 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
            rw [h2, Nat.cast_one]
            have hsq : ((1 : ℝ) ^ 2 + (1 / (2 : ℝ)) ^ 2) ^ 2 < (Real.sqrt 2) ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]; norm_num
            nlinarith [Real.sqrt_nonneg 2]
          · rw [Finset.sum_range_succ]
            have ihm := ih (by omega)
            have hck := (centralBinomCoeff_sq_le (m + 2)).1
            have hstep : 1 / ((3 * (m + 2) + 1 : ℕ) : ℝ) <
                Real.sqrt ((m + 3 : ℕ) : ℝ) - Real.sqrt ((m + 2 : ℕ) : ℝ) := by
              have hsum_pos : 0 < Real.sqrt ((m + 3 : ℕ) : ℝ) + Real.sqrt ((m + 2 : ℕ) : ℝ) := by positivity
              have hdiff_mul :
                  (Real.sqrt ((m + 3 : ℕ) : ℝ) - Real.sqrt ((m + 2 : ℕ) : ℝ)) *
                  (Real.sqrt ((m + 3 : ℕ) : ℝ) + Real.sqrt ((m + 2 : ℕ) : ℝ)) = 1 := by
                have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) by positivity)
                have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) by positivity)
                have h3 : ((m + 3 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) = 1 := by push_cast; ring
                nlinarith
              have hden_lt : Real.sqrt ((m + 3 : ℕ) : ℝ) + Real.sqrt ((m + 2 : ℕ) : ℝ) <
                  ((3 * (m + 2) + 1 : ℕ) : ℝ) := by
                have hle : Real.sqrt ((m + 2 : ℕ) : ℝ) ≤ Real.sqrt ((m + 3 : ℕ) : ℝ) :=
                  Real.sqrt_le_sqrt (by exact_mod_cast (show m + 2 ≤ m + 3 by omega))
                have hsq : (2 * Real.sqrt ((m + 3 : ℕ) : ℝ)) ^ 2 < (((3 * (m + 2) + 1 : ℕ) : ℝ)) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (by positivity)]
                  push_cast
                  nlinarith [Nat.cast_nonneg (α := ℝ) m]
                have h2lt : 2 * Real.sqrt ((m + 3 : ℕ) : ℝ) < ((3 * (m + 2) + 1 : ℕ) : ℝ) := by
                  nlinarith [Real.sqrt_nonneg ((m + 3 : ℕ) : ℝ), Nat.cast_nonneg (α := ℝ) m]
                linarith
              have hpos_den : (0 : ℝ) < ((3 * (m + 2) + 1 : ℕ) : ℝ) := by positivity
              rw [div_lt_iff₀ hpos_den]
              have hinv : Real.sqrt ((m + 3 : ℕ) : ℝ) - Real.sqrt ((m + 2 : ℕ) : ℝ) =
                  1 / (Real.sqrt ((m + 3 : ℕ) : ℝ) + Real.sqrt ((m + 2 : ℕ) : ℝ)) := by
                rw [eq_div_iff hsum_pos.ne']; exact hdiff_mul
              rw [hinv, one_div_mul_eq_div, lt_div_iff₀ hsum_pos]
              linarith
            have hcast : ((m + 1 + 1 + 1 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) := by push_cast; ring
            rw [hcast]
            linarith
    exact lt_of_le_of_lt hle_sum (hsum_lt T hT)
  exact ⟨hlb, hlt⟩

/-- **Theorem 7 (`thm:hierarchy`, Item (1) — MIMO and SISO Operator-Class Strictness)**:
1. Among MIMO causal operators (`0 ≤ s ≤ T - 2`), placing `s + 1` channels at step `t = 0` with
   `L_{[1..s+1, 0..s]} = I_{s+1}` yields a causal `L` with `minStateDim L = qrank L = s + 1 > s`.
2. Among square SISO causal operators (`0 ≤ s < ⌊T / 2⌋`), `W^{(s+2)}` has
   `minStateDim = qrank = s + 1 > s`, while every square matrix satisfies `qrank ≤ ⌊T / 2⌋`. -/
theorem theorem7_mimo_siso_operator_strictness {T s : ℕ} (hsT : s + 2 ≤ T) :
    (∃ (L : Matrix (Fin T) (Fin (s + 1)) ℝ) (C_in : Fin (s + 1) → Fin T),
      IsCausal L id C_in ∧ minStateDim L id C_in = s + 1) ∧
    (2 * s + 2 ≤ T →
      IsCausal (slidingWindow T (s + 2)) id id ∧
      minStateDim (slidingWindow T (s + 2)) id id = s + 1) := by
  have hT_pos : 0 < T := by omega
  refine ⟨?_, fun h2s => ?_⟩
  · let C_in : Fin (s + 1) → Fin T := fun _ => ⟨0, hT_pos⟩
    let L : Matrix (Fin T) (Fin (s + 1)) ℝ := fun i c =>
      if (i : ℕ) = (c : ℕ) + 1 then 1 else 0
    have hL_causal : IsCausal L id C_in := by
      intro i c hic
      have : (i : ℕ) < 0 := hic
      omega
    have hq_le : qrank L id C_in ≤ s + 1 := by
      rw [qrank_le_iff]
      intro k
      unfold hankelRank
      calc
        (hankelBlock L id C_in k).rank ≤
            Fintype.card {c : Fin (s + 1) // (C_in c : ℕ) < (k : ℕ)} := Matrix.rank_le_card_width _
        _ ≤ Fintype.card (Fin (s + 1)) := Fintype.card_subtype_le _
        _ = s + 1 := Fintype.card_fin _
    have hq_ge : s + 1 ≤ qrank L id C_in := by
      let k1 : Fin (T + 1) := ⟨1, by omega⟩
      refine le_trans ?_ (hankelRank_le_qrank L id C_in k1)
      -- At cut `k = 1`, `hankelBlock L id C_in 1` contains `I_{s+1}` on rows `1..s+1` and all `s+1` columns.
      let fRow : Fin (s + 1) → {r : Fin T // (k1 : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)} :=
        fun j => ⟨⟨(j : ℕ) + 1, by have := j.isLt; omega⟩, by dsimp [k1]; omega⟩
      let fCol : Fin (s + 1) → {c : Fin (s + 1) // (C_in c : ℕ) < (k1 : ℕ)} :=
        fun j => ⟨j, by dsimp [C_in, k1]; omega⟩
      have hsub : (hankelBlock L id C_in k1).submatrix fRow fCol = (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) := by
        ext i j
        simp only [Matrix.submatrix_apply, hankelBlock, L, fRow, fCol, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
          simp [hij, hne]
      calc
        s + 1 = (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ).rank := by simp [Matrix.rank_one]
        _ = ((hankelBlock L id C_in k1).submatrix fRow fCol).rank := by rw [hsub]
        _ ≤ (hankelBlock L id C_in k1).rank := Matrix.rank_submatrix_le _ _ _
    refine ⟨L, C_in, hL_causal, ?_⟩
    rw [theorem1_minimal_realization hL_causal]
    omega
  · have h := theorem7_mode1_vs_mode2_causal_classes h2s
    refine ⟨h.1, ?_⟩
    rw [theorem1_minimal_realization h.1]
    exact h.2.2

/-- **Theorem 7 (`thm:hierarchy`, Part (3) — Conditional Mode-I Embedding for Banded `L`)**:
If `L` is square, invertible (`L * L_inv = 1`, `L_inv * L = 1`), causal `b`-banded, and
`L * R = A`, then `qrank(R) ≤ (b - 1) + qrank(A)`. -/
theorem theorem7_conditional_mode1_embedding {T b : ℕ} (hb : 1 ≤ b)
    {L L_inv R A : Matrix (Fin T) (Fin T) ℝ}
    (hband : IsBandedLower b L) (hLL : L * L_inv = 1) (hLL' : L_inv * L = 1) (hLR : L * R = A) :
    qrank R id id ≤ (b - 1) + qrank A id id := by
  have hLcausal : IsCausal L id id := by
    intro i j hij
    by_contra hne
    have h1 := (hband i j hne).1
    exact not_le.mpr hij h1
  have hR : R = L_inv * A := by
    rw [← hLR, ← Matrix.mul_assoc, hLL', Matrix.one_mul]
  rw [hR]
  have hsub := mode1_qrank_le_add (L := L_inv) (R := A) (C_out := id) (C_mid := id) (C_in := id)
  have hinv := qrank_inv_eq hLcausal hLL hLL'
  have hLq := theorem7_banded_qrank_le hb L hband
  omega

/-- **Theorem 7 (`thm:hierarchy`, Part (3) — Conditional Mode-I Embedding for Banded `R`)**:
If `R` is square, invertible (`R * R_inv = 1`, `R_inv * R = 1`), causal `b`-banded, and
`L * R = A`, then `qrank(L) ≤ (b - 1) + qrank(A)`. -/
theorem theorem7_conditional_mode1_embedding_R {T b : ℕ} (hb : 1 ≤ b)
    {L R R_inv A : Matrix (Fin T) (Fin T) ℝ}
    (hband : IsBandedLower b R) (hRR : R * R_inv = 1) (hRR' : R_inv * R = 1) (hLR : L * R = A) :
    qrank L id id ≤ (b - 1) + qrank A id id := by
  have hRcausal : IsCausal R id id := by
    intro i j hij
    by_contra hne
    have h1 := (hband i j hne).1
    exact not_le.mpr hij h1
  have hL : L = A * R_inv := by
    rw [← hLR, Matrix.mul_assoc, hRR, Matrix.mul_one]
  rw [hL]
  have hsub := mode1_qrank_le_add (L := A) (R := R_inv) (C_out := id) (C_mid := id) (C_in := id)
  have hinv := qrank_inv_eq hRcausal hRR hRR'
  have hRq := theorem7_banded_qrank_le hb R hband
  omega

/-- **Theorem 7 (`thm:hierarchy`, Part A(1) — Unconditional Lower Bound for `b`-Banded `L` on `P_T`)**:
For ANY exact factorization `P_T = L * R` where `L` is `b`-banded lower-triangular (`1 ≤ b ≤ T`)
and `R` is arbitrary (not even lower-triangular):
`ℰ_∞(L, R) ≥ √⌊T / b⌋` and `ℰ_F(L, R) ≥ (1 - (b - 1) / T) · √(T / b)`. -/
theorem theorem7_partA_bandedL {T b : ℕ} (hb : 1 ≤ b) (hbT : b ≤ T)
    {L R : Matrix (Fin T) (Fin T) ℝ}
    (hband : IsBandedLower b L) (hLR : L * R = prefixSum T) :
    Real.sqrt ((T / b : ℕ) : ℝ) ≤ costInf L R ∧
    (1 - ((b - 1 : ℕ) : ℝ) / (T : ℝ)) * Real.sqrt ((T : ℝ) / (b : ℝ)) ≤ costFrob L R := by
  have hT_pos : 0 < T := lt_of_lt_of_le (by omega) hbT
  -- For every row `i ≥ b - 1`, `1 = (P_T)_{i, 0} ≤ ‖L_{i,:}‖₂ · ‖R_{S_i, 0}‖₂`.
  let S : Fin T → Finset (Fin T) := fun i =>
    Finset.univ.filter (fun k : Fin T => (k : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (k : ℕ) < b)
  have hrow_cs : ∀ i : Fin T,
      1 ≤ Real.sqrt (rowNormSq L i) * Real.sqrt (∑ k ∈ S i, (R k ⟨0, hT_pos⟩) ^ 2) := by
    intro i
    have h1 : (1 : ℝ) = ∑ k ∈ S i, L i k * R k ⟨0, hT_pos⟩ := by
      have hP : (L * R) i ⟨0, hT_pos⟩ = 1 := by simp [hLR, prefixSum]
      rw [← hP, Matrix.mul_apply]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have h0 : L i k = 0 := by
        by_contra hne; exact hk (hband i k hne)
      rw [h0, zero_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S i) (fun k => L i k) (fun k => R k ⟨0, hT_pos⟩)
    have hL_le : ∑ k ∈ S i, (L i k) ^ 2 ≤ rowNormSq L i :=
      Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
    have hsq : (1 : ℝ) ^ 2 ≤
        (Real.sqrt (rowNormSq L i) * Real.sqrt (∑ k ∈ S i, (R k ⟨0, hT_pos⟩) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (rowNormSq_nonneg L i),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rw [h1]
      exact le_trans hcs (mul_le_mul_of_nonneg_right hL_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    nlinarith [mul_nonneg (Real.sqrt_nonneg (rowNormSq L i))
      (Real.sqrt_nonneg (∑ k ∈ S i, (R k ⟨0, hT_pos⟩) ^ 2))]
  -- Part 1 (`ℓ_∞`): square and sum over `m = 0, ..., T / b - 1` at rows `i_m = (m + 1) * b - 1`.
  have hinf : Real.sqrt ((T / b : ℕ) : ℝ) ≤ costInf L R := by
    let q : ℕ := T / b
    let rowIdx : Fin q → Fin T := fun m =>
      ⟨((m : ℕ) + 1) * b - 1, by
        have hm : (m : ℕ) + 1 ≤ q := m.isLt
        have h1 : ((m : ℕ) + 1) * b ≤ q * b := Nat.mul_le_mul_right b hm
        have h2 : q * b ≤ T := Nat.div_mul_le_self T b
        have h3 : 1 ≤ ((m : ℕ) + 1) * b := Nat.mul_pos (Nat.succ_pos _) hb
        omega⟩
    have hdisj : Pairwise (fun m₁ m₂ : Fin q => Disjoint (S (rowIdx m₁)) (S (rowIdx m₂))) := by
      intro m₁ m₂ hne
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [S, rowIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ((m₁ : ℕ) + 1) * b ≤ (m₂ : ℕ) * b := Nat.mul_le_mul_right b hlt
        have h2 : ((m₂ : ℕ) + 1) * b = (m₂ : ℕ) * b + b := by ring
        have h3 : 1 ≤ ((m₁ : ℕ) + 1) * b := Nat.mul_pos (Nat.succ_pos _) hb
        have h4 : 1 ≤ ((m₂ : ℕ) + 1) * b := Nat.mul_pos (Nat.succ_pos _) hb
        omega
      · have h1 : ((m₂ : ℕ) + 1) * b ≤ (m₁ : ℕ) * b := Nat.mul_le_mul_right b hgt
        have h2 : ((m₁ : ℕ) + 1) * b = (m₁ : ℕ) * b + b := by ring
        have h3 : 1 ≤ ((m₁ : ℕ) + 1) * b := Nat.mul_pos (Nat.succ_pos _) hb
        have h4 : 1 ≤ ((m₂ : ℕ) + 1) * b := Nat.mul_pos (Nat.succ_pos _) hb
        omega
    have hsum_sq : (q : ℝ) ≤ (normTwoToInf L) ^ 2 * colNormSq R ⟨0, hT_pos⟩ := by
      have hterm : ∀ m : Fin q,
          (1 : ℝ) ≤ (normTwoToInf L) ^ 2 * ∑ k ∈ S (rowIdx m), (R k ⟨0, hT_pos⟩) ^ 2 := by
        intro m
        have h1 := hrow_cs (rowIdx m)
        have hsq : (1 : ℝ) ≤ rowNormSq L (rowIdx m) * ∑ k ∈ S (rowIdx m), (R k ⟨0, hT_pos⟩) ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 2
          rwa [one_pow, mul_pow, Real.sq_sqrt (rowNormSq_nonneg _ _),
               Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
        exact le_trans hsq (mul_le_mul_of_nonneg_right (rowNormSq_le_normTwoToInf_sq L _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      calc
        (q : ℝ) = ∑ _m : Fin q, (1 : ℝ) := by simp
        _ ≤ ∑ m : Fin q, (normTwoToInf L) ^ 2 * ∑ k ∈ S (rowIdx m), (R k ⟨0, hT_pos⟩) ^ 2 :=
            Finset.sum_le_sum fun m _ => hterm m
        _ = (normTwoToInf L) ^ 2 * ∑ m : Fin q, ∑ k ∈ S (rowIdx m), (R k ⟨0, hT_pos⟩) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (normTwoToInf L) ^ 2 *
              ∑ k ∈ Finset.univ.biUnion (fun m : Fin q => S (rowIdx m)), (R k ⟨0, hT_pos⟩) ^ 2 := by
            rw [Finset.sum_biUnion (fun m₁ _ m₂ _ hne => hdisj hne)]
        _ ≤ (normTwoToInf L) ^ 2 * colNormSq R ⟨0, hT_pos⟩ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    have hsq : (q : ℝ) ≤ (costInf L R) ^ 2 := by
      unfold costInf
      rw [mul_pow]
      exact le_trans hsum_sq (mul_le_mul_of_nonneg_left (colNormSq_le_normOneToTwo_sq R _) (sq_nonneg _))
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (costInf_nonneg L R)] at h1
  -- Part 2 (Frobenius): sum `1 ≤ ‖L_{i,:}‖₂ · ‖R_{S_i, 0}‖₂` over all `i ∈ {b - 1, ..., T - 1}`.
  have hfrob : (1 - ((b - 1 : ℕ) : ℝ) / (T : ℝ)) * Real.sqrt ((T : ℝ) / (b : ℝ)) ≤ costFrob L R := by
    let rows : Finset (Fin T) := Finset.univ.filter (fun i : Fin T => b - 1 ≤ (i : ℕ))
    have hrows_card : rows.card = T - (b - 1) := by
      let g : Fin (T - (b - 1)) → Fin T := fun j => ⟨(b - 1) + (j : ℕ), by omega⟩
      have hg_inj : Function.Injective g := fun a b' h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [g] at this; omega)
      rw [show rows = Finset.image g Finset.univ by
        ext i
        simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
        constructor
        · intro hi; exact ⟨⟨(i : ℕ) - (b - 1), by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨j, rfl⟩; dsimp; omega]
      rw [Finset.card_image_of_injective _ hg_inj]
      simp
    -- Double-counting: each `k : Fin T` belongs to `S i` for at most `b` rows `i`.
    have hdouble : ∑ i ∈ rows, ∑ k ∈ S i, (R k ⟨0, hT_pos⟩) ^ 2 ≤ (b : ℝ) * colNormSq R ⟨0, hT_pos⟩ := by
      calc
        ∑ i ∈ rows, ∑ k ∈ S i, (R k ⟨0, hT_pos⟩) ^ 2
          ≤ ∑ i : Fin T, ∑ k ∈ S i, (R k ⟨0, hT_pos⟩) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
        _ = ∑ i : Fin T, ∑ k : Fin T, if k ∈ S i then (R k ⟨0, hT_pos⟩) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ k : Fin T, ∑ i : Fin T, if k ∈ S i then (R k ⟨0, hT_pos⟩) ^ 2 else 0 := Finset.sum_comm
        _ = ∑ k : Fin T, ((Finset.univ.filter (fun i : Fin T => k ∈ S i)).card : ℝ) *
              (R k ⟨0, hT_pos⟩) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k : Fin T, (b : ℝ) * (R k ⟨0, hT_pos⟩) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hcard_le : (Finset.univ.filter (fun i : Fin T => k ∈ S i)).card ≤ b := by
                let f : Fin T → ℕ := fun i => (i : ℕ) - (k : ℕ)
                have hf_inj : Set.InjOn f (Finset.univ.filter (fun i : Fin T => k ∈ S i) : Set _) := by
                  intro i₁ hi₁ i₂ hi₂ h
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hi₁ hi₂
                  dsimp [f] at h
                  exact Fin.ext (by omega)
                have hf_maps : Set.MapsTo f (Finset.univ.filter (fun i : Fin T => k ∈ S i) : Set _)
                    (Finset.range b : Set ℕ) := by
                  intro i hi
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
                  simp only [Finset.mem_coe, Finset.mem_range, f]
                  exact hi.2
                calc
                  (Finset.univ.filter (fun i : Fin T => k ∈ S i)).card
                    ≤ (Finset.range b).card := Finset.card_le_card_of_injOn f hf_maps hf_inj
                  _ = b := Finset.card_range b
              exact Nat.cast_le.mpr hcard_le
        _ = (b : ℝ) * colNormSq R ⟨0, hT_pos⟩ := (Finset.mul_sum _ _ _).symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq rows
      (fun i => Real.sqrt (rowNormSq L i))
      (fun i => Real.sqrt (∑ k ∈ S i, (R k ⟨0, hT_pos⟩) ^ 2))
    simp_rw [Real.sq_sqrt (rowNormSq_nonneg L _),
             Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hcs
    have hL_le : ∑ i ∈ rows, rowNormSq L i ≤ frobNormSq L :=
      Finset.sum_le_univ_sum_of_nonneg fun i => rowNormSq_nonneg L i
    have hsum1 : ((T - (b - 1) : ℕ) : ℝ) ≤
        ∑ i ∈ rows, Real.sqrt (rowNormSq L i) * Real.sqrt (∑ k ∈ S i, (R k ⟨0, hT_pos⟩) ^ 2) := by
      calc
        ((T - (b - 1) : ℕ) : ℝ) = ∑ _i ∈ rows, (1 : ℝ) := by simp [hrows_card]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hrow_cs i
    have hsq_main : (((T - (b - 1) : ℕ) : ℝ)) ^ 2 ≤ (b : ℝ) * (T : ℝ) * (costFrob L R) ^ 2 := by
      have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
      have hcf : (b : ℝ) * (T : ℝ) * (costFrob L R) ^ 2 =
          frobNormSq L * ((b : ℝ) * (normOneToTwo R) ^ 2) := by
        unfold costFrob
        rw [mul_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt hT_posR.le, frobNorm_sq]
        field_simp [hT_posR.ne']
      rw [hcf]
      calc
        (((T - (b - 1) : ℕ) : ℝ)) ^ 2
          ≤ (∑ i ∈ rows, Real.sqrt (rowNormSq L i) * Real.sqrt (∑ k ∈ S i, (R k ⟨0, hT_pos⟩) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hsum1 2
        _ ≤ (∑ i ∈ rows, rowNormSq L i) * (∑ i ∈ rows, ∑ k ∈ S i, (R k ⟨0, hT_pos⟩) ^ 2) := hcs
        _ ≤ frobNormSq L * ((b : ℝ) * colNormSq R ⟨0, hT_pos⟩) :=
            mul_le_mul hL_le hdouble (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (frobNormSq_nonneg L)
        _ ≤ frobNormSq L * ((b : ℝ) * (normOneToTwo R) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (colNormSq_le_normOneToTwo_sq R _)
              (Nat.cast_nonneg b)) (frobNormSq_nonneg L)
    have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hlhs_eq :
        (1 - ((b - 1 : ℕ) : ℝ) / (T : ℝ)) * Real.sqrt ((T : ℝ) / (b : ℝ)) =
        ((T - (b - 1) : ℕ) : ℝ) / Real.sqrt ((b : ℝ) * (T : ℝ)) := by
      have hsub : ((T - (b - 1) : ℕ) : ℝ) = (T : ℝ) - ((b - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hsub, Real.sqrt_div hT_posR.le, Real.sqrt_mul hb_posR.le]
      have hsqT : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_posR).ne'
      have hsqb : Real.sqrt (b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hb_posR).ne'
      have hsqT_sq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_posR.le
      field_simp [hT_posR.ne', hsqT, hsqb]
      nlinarith [hsqT_sq]
    rw [hlhs_eq, div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hb_posR hT_posR))]
    have hsq_rt := Real.sqrt_le_sqrt hsq_main
    rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (mul_nonneg hb_posR.le hT_posR.le),
        Real.sqrt_sq (costFrob_nonneg L R)] at hsq_rt
    linarith
  exact ⟨hinf, hfrob⟩

/-- **Theorem 7 (`thm:hierarchy`, Part A(2) — Unconditional Lower Bound for `b`-Banded `R` on `P_T`)**:
For ANY exact factorization `P_T = L * R` where `R` is `b`-banded lower-triangular (`1 ≤ b ≤ T`)
and `L` is arbitrary (not even lower-triangular):
`ℰ_∞(L, R) ≥ √⌊T / b⌋` and `ℰ_F(L, R) ≥ (1 / √2) · (1 - (b - 1) / T) · √(T / b)`. -/
theorem theorem7_partA_bandedR {T b : ℕ} (hb : 1 ≤ b) (hbT : b ≤ T)
    {L R : Matrix (Fin T) (Fin T) ℝ}
    (hband : IsBandedLower b R) (hLR : L * R = prefixSum T) :
    Real.sqrt ((T / b : ℕ) : ℝ) ≤ costInf L R ∧
    (1 / Real.sqrt 2) * (1 - ((b - 1 : ℕ) : ℝ) / (T : ℝ)) * Real.sqrt ((T : ℝ) / (b : ℝ)) ≤
      costFrob L R := by
  have hT_pos : 0 < T := lt_of_lt_of_le (by omega) hbT
  -- For each column `j`, `R_{k, j}` is supported in `T_j = {k | j ≤ k ∧ k - j < b}`.
  let Tset : Fin T → Finset (Fin T) := fun j =>
    Finset.univ.filter (fun k : Fin T => (j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) - (j : ℕ) < b)
  have hcell_cs : ∀ (i j : Fin T), (j : ℕ) ≤ (i : ℕ) →
      1 ≤ (∑ k ∈ Tset j, (L i k) ^ 2) * (normOneToTwo R) ^ 2 := by
    intro i j hji
    have h1 : (1 : ℝ) = ∑ k ∈ Tset j, L i k * R k j := by
      have hP : (L * R) i j = 1 := by simp [hLR, prefixSum, hji]
      rw [← hP, Matrix.mul_apply]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have h0 : R k j = 0 := by
        by_contra hne; exact hk (hband k j hne)
      rw [h0, mul_zero]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Tset j) (fun k => L i k) (fun k => R k j)
    rw [← h1, one_pow] at hcs
    have hR_le : ∑ k ∈ Tset j, (R k j) ^ 2 ≤ (normOneToTwo R) ^ 2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (colNormSq_le_normOneToTwo_sq R j)
    exact hcs.trans (mul_le_mul_of_nonneg_left hR_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  -- Part 1 (`ℓ_∞`): fix row `i = T - 1` and sum over `q = T / b` disjoint intervals `T_{m * b}`.
  have hinf : Real.sqrt ((T / b : ℕ) : ℝ) ≤ costInf L R := by
    let q : ℕ := T / b
    let iLast : Fin T := ⟨T - 1, by omega⟩
    let colIdx : Fin q → Fin T := fun m =>
      ⟨(m : ℕ) * b, by
        have hm : (m : ℕ) + 1 ≤ q := m.isLt
        have h1 : ((m : ℕ) + 1) * b ≤ q * b := Nat.mul_le_mul_right b hm
        have h2 : q * b ≤ T := Nat.div_mul_le_self T b
        have h3 : ((m : ℕ) + 1) * b = (m : ℕ) * b + b := by ring
        omega⟩
    have hdisj : Pairwise (fun m₁ m₂ : Fin q => Disjoint (Tset (colIdx m₁)) (Tset (colIdx m₂))) := by
      intro m₁ m₂ hne
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Tset, colIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ((m₁ : ℕ) + 1) * b ≤ (m₂ : ℕ) * b := Nat.mul_le_mul_right b hlt
        have h2 : ((m₁ : ℕ) + 1) * b = (m₁ : ℕ) * b + b := by ring
        omega
      · have h1 : ((m₂ : ℕ) + 1) * b ≤ (m₁ : ℕ) * b := Nat.mul_le_mul_right b hgt
        have h2 : ((m₂ : ℕ) + 1) * b = (m₂ : ℕ) * b + b := by ring
        omega
    have hsum_sq : (q : ℝ) ≤ (costInf L R) ^ 2 := by
      calc
        (q : ℝ) = ∑ _m : Fin q, (1 : ℝ) := by simp
        _ ≤ ∑ m : Fin q, (∑ k ∈ Tset (colIdx m), (L iLast k) ^ 2) * (normOneToTwo R) ^ 2 :=
            Finset.sum_le_sum fun m _ => hcell_cs iLast (colIdx m) (by
              have := (colIdx m).isLt; dsimp [iLast]; omega)
        _ = (∑ m : Fin q, ∑ k ∈ Tset (colIdx m), (L iLast k) ^ 2) * (normOneToTwo R) ^ 2 :=
            (Finset.sum_mul _ _ _).symm
        _ = (∑ k ∈ Finset.univ.biUnion (fun m : Fin q => Tset (colIdx m)), (L iLast k) ^ 2) *
              (normOneToTwo R) ^ 2 := by
            rw [Finset.sum_biUnion (fun m₁ _ m₂ _ hne => hdisj hne)]
        _ ≤ rowNormSq L iLast * (normOneToTwo R) ^ 2 :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
        _ ≤ (normTwoToInf L) ^ 2 * (normOneToTwo R) ^ 2 :=
            mul_le_mul_of_nonneg_right (rowNormSq_le_normTwoToInf_sq L iLast) (sq_nonneg _)
        _ = (costInf L R) ^ 2 := by unfold costInf; ring
    have hrt := Real.sqrt_le_sqrt hsum_sq
    rwa [Real.sqrt_sq (costInf_nonneg L R)] at hrt
  -- Part 2 (Frobenius): for each `i ≥ b - 1`, sum over `j ≤ i - (b - 1)`; each `k` lies in at most `b` sets `Tset j`.
  have hfrob : (1 / Real.sqrt 2) * (1 - ((b - 1 : ℕ) : ℝ) / (T : ℝ)) * Real.sqrt ((T : ℝ) / (b : ℝ)) ≤
      costFrob L R := by
    have hrow_sum : ∀ i : Fin T, b - 1 ≤ (i : ℕ) →
        (((i : ℕ) - (b - 1) + 1 : ℕ) : ℝ) ≤ (b : ℝ) * (normOneToTwo R) ^ 2 * rowNormSq L i := by
      intro i hi
      let Js : Finset (Fin T) := Finset.univ.filter (fun j : Fin T => (j : ℕ) ≤ (i : ℕ) - (b - 1))
      have hJs_card : Js.card = (i : ℕ) - (b - 1) + 1 := by
        let f : Fin ((i : ℕ) - (b - 1) + 1) → Fin T := fun t => ⟨(t : ℕ), by
          have := i.isLt; have := t.isLt; omega⟩
        have hf_inj : Function.Injective f := fun a b' h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [f] at this; exact this)
        rw [show Js = Finset.image f Finset.univ by
          ext j; simp only [Js, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
          constructor
          · intro hj; exact ⟨⟨(j : ℕ), by omega⟩, Fin.ext rfl⟩
          · rintro ⟨t, rfl⟩; have := t.isLt; dsimp; omega]
        rw [Finset.card_image_of_injective _ hf_inj]; simp
      have hdouble : ∑ j ∈ Js, ∑ k ∈ Tset j, (L i k) ^ 2 ≤ (b : ℝ) * rowNormSq L i := by
        calc
          ∑ j ∈ Js, ∑ k ∈ Tset j, (L i k) ^ 2
            ≤ ∑ j : Fin T, ∑ k ∈ Tset j, (L i k) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          _ = ∑ j : Fin T, ∑ k : Fin T, if k ∈ Tset j then (L i k) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ k : Fin T, ∑ j : Fin T, if k ∈ Tset j then (L i k) ^ 2 else 0 := Finset.sum_comm
          _ = ∑ k : Fin T, ((Finset.univ.filter (fun j : Fin T => k ∈ Tset j)).card : ℝ) * (L i k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k : Fin T, (b : ℝ) * (L i k) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hcard_le : (Finset.univ.filter (fun j : Fin T => k ∈ Tset j)).card ≤ b := by
                let f : Fin T → ℕ := fun j => (k : ℕ) - (j : ℕ)
                have hf_inj : Set.InjOn f (Finset.univ.filter (fun j : Fin T => k ∈ Tset j) : Set _) := by
                  intro j₁ hj₁ j₂ hj₂ h
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Tset] at hj₁ hj₂
                  dsimp [f] at h; exact Fin.ext (by omega)
                have hf_maps : Set.MapsTo f (Finset.univ.filter (fun j : Fin T => k ∈ Tset j) : Set _)
                    (Finset.range b : Set ℕ) := by
                  intro j hj
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Tset] at hj
                  simp only [Finset.mem_coe, Finset.mem_range, f]; exact hj.2
                exact (Finset.card_le_card_of_injOn f hf_maps hf_inj).trans_eq (Finset.card_range b)
              exact Nat.cast_le.mpr hcard_le
          _ = (b : ℝ) * rowNormSq L i := (Finset.mul_sum _ _ _).symm
      calc
        (((i : ℕ) - (b - 1) + 1 : ℕ) : ℝ) = ∑ _j ∈ Js, (1 : ℝ) := by simp [hJs_card]
        _ ≤ ∑ j ∈ Js, (∑ k ∈ Tset j, (L i k) ^ 2) * (normOneToTwo R) ^ 2 :=
            Finset.sum_le_sum fun j hj => hcell_cs i j (by
              have := (Finset.mem_filter.mp hj).2; omega)
        _ = (∑ j ∈ Js, ∑ k ∈ Tset j, (L i k) ^ 2) * (normOneToTwo R) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ ((b : ℝ) * rowNormSq L i) * (normOneToTwo R) ^ 2 :=
            mul_le_mul_of_nonneg_right hdouble (sq_nonneg _)
        _ = (b : ℝ) * (normOneToTwo R) ^ 2 * rowNormSq L i := by ring
    let m : ℕ := T - (b - 1)
    let fRow : Fin m → Fin T := fun t => ⟨(b - 1) + (t : ℕ), by have := t.isLt; dsimp [m]; omega⟩
    have hfRow_inj : Function.Injective fRow := fun a b' h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [fRow] at this; omega)
    have htri_nat : m * m ≤ 2 * ∑ t : Fin m, ((t : ℕ) + 1) := by
      have hsum_tri : 2 * ∑ t : Fin m, ((t : ℕ) + 1) = m * (m + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun t => t + 1)]
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          ring
      rw [hsum_tri]
      exact Nat.mul_le_mul_left m (Nat.le_succ m)
    have hsq_main : ((m : ℝ) ^ 2) / 2 ≤ (b : ℝ) * (T : ℝ) * (costFrob L R) ^ 2 := by
      have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
      have hcf : (b : ℝ) * (T : ℝ) * (costFrob L R) ^ 2 =
          (b : ℝ) * (normOneToTwo R) ^ 2 * frobNormSq L := by
        unfold costFrob
        rw [mul_pow, mul_pow, one_div, inv_pow, Real.sq_sqrt hT_posR.le, frobNorm_sq]
        field_simp [hT_posR.ne']
      rw [hcf]
      have hsum_rows : ∑ t : Fin m, ((t : ℕ) + 1 : ℝ) ≤ (b : ℝ) * (normOneToTwo R) ^ 2 * frobNormSq L := by
        calc
          ∑ t : Fin m, ((t : ℕ) + 1 : ℝ)
            = ∑ t : Fin m, ((((fRow t : ℕ) - (b - 1) + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              have : (fRow t : ℕ) - (b - 1) = (t : ℕ) := by dsimp [fRow]; omega
              rw [this]; push_cast; rfl
          _ ≤ ∑ t : Fin m, (b : ℝ) * (normOneToTwo R) ^ 2 * rowNormSq L (fRow t) :=
              Finset.sum_le_sum fun t _ => hrow_sum (fRow t) (by dsimp [fRow]; omega)
          _ = (b : ℝ) * (normOneToTwo R) ^ 2 * ∑ t : Fin m, rowNormSq L (fRow t) :=
              (Finset.mul_sum _ _ _).symm
          _ = (b : ℝ) * (normOneToTwo R) ^ 2 * ∑ i ∈ Finset.image fRow Finset.univ, rowNormSq L i := by
              rw [Finset.sum_image (fun a _ b' _ h => hfRow_inj h)]
          _ ≤ (b : ℝ) * (normOneToTwo R) ^ 2 * frobNormSq L :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_univ_sum_of_nonneg fun i => rowNormSq_nonneg L i) (by positivity)
      have htriR : (m : ℝ) ^ 2 ≤ 2 * ∑ t : Fin m, ((t : ℕ) + 1 : ℝ) := by
        have h1 : ((m * m : ℕ) : ℝ) ≤ ((2 * ∑ t : Fin m, ((t : ℕ) + 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr htri_nat
        push_cast at h1
        linarith [show (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) by ring]
      linarith
    have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hlhs_eq :
        (1 / Real.sqrt 2) * (1 - ((b - 1 : ℕ) : ℝ) / (T : ℝ)) * Real.sqrt ((T : ℝ) / (b : ℝ)) =
        (m : ℝ) / Real.sqrt (2 * ((b : ℝ) * (T : ℝ))) := by
      have hsub : (m : ℝ) = (T : ℝ) - ((b - 1 : ℕ) : ℝ) := by
        dsimp [m]; rw [Nat.cast_sub (by omega)]
      rw [hsub, Real.sqrt_div hT_posR.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.sqrt_mul hb_posR.le]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsqT : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_posR).ne'
      have hsqb : Real.sqrt (b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hb_posR).ne'
      have hsqT_sq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_posR.le
      field_simp [hT_posR.ne', hsq2, hsqT, hsqb]
      nlinarith [hsqT_sq]
    rw [hlhs_eq, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsq_main2 : (m : ℝ) ^ 2 ≤ (2 * ((b : ℝ) * (T : ℝ))) * (costFrob L R) ^ 2 := by linarith
    have hrt := Real.sqrt_le_sqrt hsq_main2
    rw [Real.sqrt_sq (Nat.cast_nonneg m), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (costFrob_nonneg L R)] at hrt
    linarith
  exact ⟨hinf, hfrob⟩
/-- Finite-dimensional square matrix left-inverse implies right-inverse (`A * B = 1 → B * A = 1`). -/
lemma matrix_mul_eq_one_comm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hAB : A * B = 1) : B * A = 1 := by
  have hB_inj : Function.Injective B.mulVecLin := by
    intro x y hxy
    have h1 := congrArg A.mulVecLin hxy
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAB] using h1
  have hB_bij : Function.Bijective B.mulVecLin :=
    ⟨hB_inj, LinearMap.injective_iff_surjective.mp hB_inj⟩
  let eB := LinearEquiv.ofBijective B.mulVecLin hB_bij
  let C : Matrix n n ℝ := LinearMap.toMatrix' eB.symm.toLinearMap
  have hBC : B * C = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (B * C).mulVecLin x = (1 : Matrix n n ℝ).mulVecLin x
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.mulVecLin_toMatrix']
    exact eB.apply_symm_apply x
  have hAC : A = C := by
    calc
      A = A * 1 := (Matrix.mul_one A).symm
      _ = A * (B * C) := by rw [hBC]
      _ = (A * B) * C := (Matrix.mul_assoc A B C).symm
      _ = C := by rw [hAB, Matrix.one_mul]
  rwa [hAC]

/-- **Theorem 7 (`thm:hierarchy`, Part B(1) — Quantitative Mode-I Bias Barrier on Sliding Windows `W^{(w)}`)**:
For `2 ≤ w ≤ T / 2`, any causal Mode-I pair `(L, R)` with combined state
`qrank L id C_mid + qrank R C_mid id ≤ s_tot` and `s_tot ≤ (w - 1) / 2`, writing
`Δ := W^{(w)} - L * R`:
`(1 / (π √2)) · √((w - 1) / (s_tot + 1)) ≤ min(‖Δ‖_{1→2}, ‖Δ‖_{∞→∞})`. -/
theorem theorem7_partB_mode1_bias_barrier {T m w s_tot : ℕ}
    (hw2 : 2 ≤ w) (hwT : 2 * w ≤ T) (hs_le : 2 * s_tot ≤ w - 1)
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (C_mid : Fin m → Fin T)
    (hstate : qrank L id C_mid + qrank R C_mid id ≤ s_tot) :
    let Δ := slidingWindow T w - L * R
    (1 / (Real.pi * Real.sqrt 2)) * Real.sqrt (((w - 1 : ℕ) : ℝ) / ((s_tot + 1 : ℕ) : ℝ)) ≤
      min (normOneToTwo Δ) (normInfToInf Δ) := by
  classical
  intro Δ
  let n : ℕ := w - 1
  have hn_pos : 0 < n := by omega
  have h2w_lt : w + n ≤ T := by dsimp [n]; omega
  -- Extract the `n × n` upper-triangular all-ones submatrix `U_n = W^{(w)}_{[w..2w-2, 1..w-1]}`.
  let fRow : Fin n → Fin T := fun i => ⟨w + (i : ℕ), by omega⟩
  let fCol : Fin n → Fin T := fun j => ⟨1 + (j : ℕ), by omega⟩
  let U : Matrix (Fin n) (Fin n) ℝ := fun i j => if (i : ℕ) ≤ (j : ℕ) then 1 else 0
  let E : Matrix (Fin n) (Fin n) ℝ := (L * R).submatrix fRow fCol
  let Δsub : Matrix (Fin n) (Fin n) ℝ := Δ.submatrix fRow fCol
  have hU_eq : (slidingWindow T w).submatrix fRow fCol = U := by
    ext i j
    simp only [Matrix.submatrix_apply, slidingWindow, U, fRow, fCol]
    have hiff : (1 + (j : ℕ) ≤ w + (i : ℕ) ∧ (w + (i : ℕ)) - (1 + (j : ℕ)) < w) ↔
        (i : ℕ) ≤ (j : ℕ) := by omega
    by_cases h : (i : ℕ) ≤ (j : ℕ)
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  have hΔsub : Δsub = U - E := by
    ext i j
    simp only [Δsub, Δ, E, Matrix.submatrix_apply, Matrix.sub_apply]
    rw [← hU_eq]; rfl
  -- Step 1: `E.rank ≤ s_tot`, since `E` is a submatrix of `hankelBlock (L * R) id id w`.
  have hE_rank : E.rank ≤ s_tot := by
    let kw : Fin (T + 1) := ⟨w, by omega⟩
    let gRow : Fin n → {r : Fin T // (kw : ℕ) ≤ ((id : Fin T → Fin T) r : ℕ)} :=
      fun i => ⟨fRow i, by dsimp [kw, fRow]; omega⟩
    let gCol : Fin n → {c : Fin T // ((id : Fin T → Fin T) c : ℕ) < (kw : ℕ)} :=
      fun j => ⟨fCol j, by dsimp [kw, fCol, n]; omega⟩
    have hE_sub : E = (hankelBlock (L * R) id id kw).submatrix gRow gCol := rfl
    calc
      E.rank ≤ (hankelBlock (L * R) id id kw).rank := by
        rw [hE_sub]; exact Matrix.rank_submatrix_le _ _ _
      _ = hankelRank (L * R) id id kw := rfl
      _ ≤ qrank (L * R) id id := hankelRank_le_qrank _ _ _ kw
      _ ≤ qrank L id C_mid + qrank R C_mid id := mode1_qrank_le_add
      _ ≤ s_tot := hstate
  -- Step 2: Explicit inverse `B` of `U` and discrete sine eigenvectors of `Bᵀ B`.
  let Bmat : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if i = j then 1 else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0
  have hBU : Bmat * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi_last : (i : ℕ) + 1 < n
    · let i1 : Fin n := ⟨(i : ℕ) + 1, hi_last⟩
      have hne : i ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i1] at this; omega
      have hsum : ∑ k : Fin n, Bmat i k * U k j = U i j - U i1 j := by
        have hsub : ∑ k : Fin n, Bmat i k * U k j =
            ∑ k ∈ ({i, i1} : Finset (Fin n)), Bmat i k * U k j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have h1 : i ≠ k := Ne.symm hk.1
          have h2 : (k : ℕ) ≠ (i : ℕ) + 1 := fun h => hk.2 (Fin.ext h)
          simp [Bmat, h1, h2]
        rw [hsub, Finset.sum_pair hne]
        have hbi : Bmat i i = 1 := by simp [Bmat]
        have hbi1 : Bmat i i1 = -1 := by simp [Bmat, hne, i1]
        rw [hbi, hbi1]; ring
      rw [hsum]
      simp only [U, i1]
      by_cases hij : i = j
      · subst hij; simp
      · have hval : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        by_cases hle : (i : ℕ) ≤ (j : ℕ)
        · have hle1 : (i : ℕ) + 1 ≤ (j : ℕ) := by omega
          simp [hij, hle, hle1]
        · have hnot1 : ¬ (i : ℕ) + 1 ≤ (j : ℕ) := by omega
          simp [hij, hle, hnot1]
    · have hsum : ∑ k : Fin n, Bmat i k * U k j = U i j := by
        rw [Finset.sum_eq_single i]
        · simp [Bmat]
        · intro k _ hki
          have hne : (k : ℕ) ≠ (i : ℕ) + 1 := by omega
          simp [Bmat, Ne.symm hki, hne]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [hsum]
      simp only [U]
      by_cases hij : i = j
      · subst hij; simp
      · have hnot : ¬ (i : ℕ) ≤ (j : ℕ) := by
          have := j.isLt; have := Fin.val_ne_of_ne hij; omega
        simp [hij, hnot]
  have hUB : U * Bmat = 1 := matrix_mul_eq_one_comm hBU
  -- Discrete sine eigenvectors: `θ m = (2m + 1) π / (2n + 1)`, `v m k = sin((n - k) θ m)`.
  let θ : Fin n → ℝ := fun m => ((2 * (m : ℕ) + 1 : ℕ) : ℝ) * Real.pi / ((2 * n + 1 : ℕ) : ℝ)
  let lam : Fin n → ℝ := fun m => 4 * (Real.sin (θ m / 2)) ^ 2
  let v : Fin n → (Fin n → ℝ) := fun m k => Real.sin (((n - (k : ℕ) : ℕ) : ℝ) * θ m)
  have hθ_pos : ∀ m : Fin n, 0 < θ m := fun m => by
    dsimp [θ]; positivity
  have hθ_lt_pi : ∀ m : Fin n, θ m < Real.pi := by
    intro m
    dsimp [θ]
    have hnum : ((2 * (m : ℕ) + 1 : ℕ) : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * (m : ℕ) + 1 < 2 * n + 1 by omega)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ))]
    nlinarith [Real.pi_pos]
  have hlam_pos : ∀ m : Fin n, 0 < lam m := by
    intro m
    have hsin : 0 < Real.sin (θ m / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_pos m]) (by linarith [hθ_lt_pi m, Real.pi_pos])
    dsimp [lam]; positivity
  have hlam_strictMono : StrictMono lam := by
    intro a b hab
    have hθlt : θ a < θ b := by
      dsimp [θ]
      have hnum : ((2 * (a : ℕ) + 1 : ℕ) : ℝ) < ((2 * (b : ℕ) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * (a : ℕ) + 1 < 2 * (b : ℕ) + 1 by omega)
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hnum Real.pi_pos) (by positivity)
    have hsin_lt : Real.sin (θ a / 2) < Real.sin (θ b / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [hθ_pos a, Real.pi_pos]) (by linarith [hθ_lt_pi b]) (by linarith)
    have hsin_nn : 0 ≤ Real.sin (θ a / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_pos a]) (by linarith [hθ_lt_pi a, Real.pi_pos])).le
    dsimp [lam]
    nlinarith
  -- Verify `(Bmatᵀ * Bmat) *ᵥ v m = lam m • v m` via the trig identity `2 sin A - sin(A+θ) - sin(A-θ) = 4 sin²(θ/2) sin A`.
  have htrig : ∀ (A t : ℝ),
      2 * Real.sin A - Real.sin (A + t) - Real.sin (A - t) = 4 * (Real.sin (t / 2)) ^ 2 * Real.sin A := by
    intro A t
    rw [Real.sin_add, Real.sin_sub]
    have hcos : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
      have h := Real.cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      linarith
    rw [hcos]; ring
  have hBmat_v : ∀ (m k : Fin n),
      (Bmat *ᵥ v m) k =
        if h : (k : ℕ) + 1 < n then v m k - v m ⟨(k : ℕ) + 1, h⟩ else v m k := by
    intro m k
    rw [Matrix.mulVec, dotProduct]
    split_ifs with hk
    · let k1 : Fin n := ⟨(k : ℕ) + 1, hk⟩
      have hne : k ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k1] at this; omega
      have hsub : ∑ j : Fin n, Bmat k j * v m j = ∑ j ∈ ({k, k1} : Finset (Fin n)), Bmat k j * v m j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have h1 : k ≠ j := Ne.symm hj.1
        have h2 : (j : ℕ) ≠ (k : ℕ) + 1 := fun h => hj.2 (Fin.ext h)
        simp [Bmat, h1, h2]
      rw [hsub, Finset.sum_pair hne]
      have hbk : Bmat k k = 1 := by simp [Bmat]
      have hbk1 : Bmat k k1 = -1 := by simp [Bmat, hne, k1]
      rw [hbk, hbk1]; ring
    · rw [Finset.sum_eq_single k]
      · simp [Bmat]
      · intro j _ hjk
        have h2 : (j : ℕ) ≠ (k : ℕ) + 1 := by omega
        simp [Bmat, Ne.symm hjk, h2]
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have hBTB_eig : ∀ m : Fin n, (Bmatᵀ * Bmat) *ᵥ v m = lam m • v m := by
    intro m
    rw [← Matrix.mulVec_mulVec]
    funext k
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    -- Compute row `k` of `Bmatᵀ`: entry `k` is `1`, entry `k - 1` (if `k > 0`) is `-1`, else `0`.
    have hrow : ∑ j : Fin n, Bmatᵀ k j * (Bmat *ᵥ v m) j =
        (Bmat *ᵥ v m) k - (if h : 0 < (k : ℕ) then (Bmat *ᵥ v m) ⟨(k : ℕ) - 1, by omega⟩ else 0) := by
      by_cases hk0 : 0 < (k : ℕ)
      · let km1 : Fin n := ⟨(k : ℕ) - 1, by omega⟩
        have hne : k ≠ km1 := fun h => by have := congrArg Fin.val h; dsimp [km1] at this; omega
        have hsub : ∑ j : Fin n, Bmatᵀ k j * (Bmat *ᵥ v m) j =
            ∑ j ∈ ({k, km1} : Finset (Fin n)), Bmatᵀ k j * (Bmat *ᵥ v m) j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h1 : j ≠ k := hj.1
          have h2 : (k : ℕ) ≠ (j : ℕ) + 1 := fun h => hj.2 (Fin.ext (by dsimp [km1]; omega))
          have h0 : Bmatᵀ k j = 0 := by
            change Bmat j k = 0; simp [Bmat, h1, h2]
          rw [h0, zero_mul]
        rw [hsub, Finset.sum_pair hne, dite_eq_left_of_eq_true (eq_true hk0)]
        have h1 : Bmatᵀ k k = 1 := by change Bmat k k = 1; simp [Bmat]
        have h2 : Bmatᵀ k km1 = -1 := by
          change Bmat km1 k = -1
          have hne' : km1 ≠ k := Ne.symm hne
          have h3 : (k : ℕ) = (km1 : ℕ) + 1 := by dsimp [km1]; omega
          simp [Bmat, hne', h3]
        rw [h1, h2]; ring
      · rw [dite_eq_right_of_eq_false (eq_false hk0), sub_zero, Finset.sum_eq_single k]
        · have h1 : Bmatᵀ k k = 1 := by change Bmat k k = 1; simp [Bmat]
          rw [h1, one_mul]
        · intro j _ hjk
          have h2 : (k : ℕ) ≠ (j : ℕ) + 1 := by omega
          have h0 : Bmatᵀ k j = 0 := by change Bmat j k = 0; simp [Bmat, hjk, h2]
          rw [h0, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ k) hmem
    rw [hrow, hBmat_v m k]
    -- Boundary reflection: `sin((n + 1) θ m) = sin(n θ m)` since `(2n + 1) θ m = (2m + 1) π`.
    have hrefl : Real.sin (((n + 1 : ℕ) : ℝ) * θ m) = Real.sin ((n : ℝ) * θ m) := by
      have hsum_ang : ((n + 1 : ℕ) : ℝ) * θ m + (n : ℝ) * θ m = ((2 * (m : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [θ]
        have hden : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hden]
        ring
      have harg : ((n + 1 : ℕ) : ℝ) * θ m =
          Real.pi - (n : ℝ) * θ m + ((m : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast at hsum_ang ⊢; linarith
      rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
    by_cases hk0 : 0 < (k : ℕ)
    · rw [dite_eq_left_of_eq_true (eq_true hk0), hBmat_v m ⟨(k : ℕ) - 1, by omega⟩]
      have hk_prev : ((k : ℕ) - 1) + 1 < n := by omega
      rw [dite_eq_left_of_eq_true (eq_true hk_prev)]
      have hmk : (⟨((k : ℕ) - 1) + 1, hk_prev⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      rw [hmk]
      by_cases hk1 : (k : ℕ) + 1 < n
      · rw [dite_eq_left_of_eq_true (eq_true hk1)]
        have hA := htrig (((n - (k : ℕ) : ℕ) : ℝ) * θ m) (θ m)
        have hplus : ((n - (k : ℕ) : ℕ) : ℝ) * θ m + θ m = ((n - ((k : ℕ) - 1) : ℕ) : ℝ) * θ m := by
          have : n - ((k : ℕ) - 1) = (n - (k : ℕ)) + 1 := by omega
          rw [this]; push_cast; ring
        have hminus : ((n - (k : ℕ) : ℕ) : ℝ) * θ m - θ m = ((n - ((k : ℕ) + 1) : ℕ) : ℝ) * θ m := by
          have : n - (k : ℕ) = (n - ((k : ℕ) + 1)) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hplus, hminus] at hA
        dsimp [v, lam] at hA ⊢
        linarith
      · rw [dite_eq_right_of_eq_false (eq_false hk1)]
        have hkn : n - (k : ℕ) = 1 := by omega
        have hkm : n - ((k : ℕ) - 1) = 2 := by omega
        have hA := htrig (θ m) (θ m)
        rw [sub_self, Real.sin_zero, sub_zero, show θ m + θ m = 2 * θ m by ring] at hA
        dsimp [v, lam]
        rw [hkn, hkm]
        push_cast
        rw [one_mul]
        linarith
    · rw [dite_eq_right_of_eq_false (eq_false hk0), sub_zero]
      have hk_eq0 : (k : ℕ) = 0 := by omega
      by_cases hk1 : (k : ℕ) + 1 < n
      · rw [dite_eq_left_of_eq_true (eq_true hk1)]
        have hA := htrig ((n : ℝ) * θ m) (θ m)
        have hplus : (n : ℝ) * θ m + θ m = ((n + 1 : ℕ) : ℝ) * θ m := by push_cast; ring
        have hminus : (n : ℝ) * θ m - θ m = ((n - 1 : ℕ) : ℝ) * θ m := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
        rw [hplus, hrefl, hminus] at hA
        dsimp [v, lam]
        rw [hk_eq0, Nat.sub_zero, zero_add]
        linarith
      · rw [dite_eq_right_of_eq_false (eq_false hk1)]
        have hn1 : n = 1 := by omega
        have hA := htrig (θ m) (θ m)
        rw [sub_self, Real.sin_zero, sub_zero, show θ m + θ m = ((1 + 1 : ℕ) : ℝ) * θ m by push_cast; ring] at hA
        have hrefl1 : Real.sin (((1 + 1 : ℕ) : ℝ) * θ m) = Real.sin (θ m) := by
          simpa [hn1] using hrefl
        rw [hrefl1] at hA
        dsimp [v, lam]
        rw [hk_eq0, hn1]; push_cast; rw [one_mul]; linarith
  -- Deduce `(U * Uᵀ) *ᵥ v m = (lam m)⁻¹ • v m` and orthogonality of `v m`.
  have hUUT_eig : ∀ m : Fin n, (U * Uᵀ) *ᵥ v m = (lam m)⁻¹ • v m := by
    intro m
    have hinv : (U * Uᵀ) * (Bmatᵀ * Bmat) = 1 := by
      calc
        (U * Uᵀ) * (Bmatᵀ * Bmat) = U * ((Uᵀ * Bmatᵀ) * Bmat) := by simp [Matrix.mul_assoc]
        _ = U * ((Bmat * U)ᵀ * Bmat) := by rw [Matrix.transpose_mul]
        _ = U * Bmat := by rw [hBU, Matrix.transpose_one, Matrix.one_mul]
        _ = 1 := hUB
    have h1 := congrArg (fun z => (U * Uᵀ) *ᵥ z) (hBTB_eig m)
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have hpos := (hlam_pos m).ne'
    have h2 := congrArg ((lam m)⁻¹ • ·) h1
    simp only [smul_smul, inv_mul_cancel₀ hpos, one_smul] at h2
    exact h2.symm
  have hv_ne0 : ∀ m : Fin n, 0 < v m ⬝ᵥ v m := by
    intro m
    have hlast : 0 < (v m ⟨n - 1, by omega⟩) ^ 2 := by
      have hval : v m ⟨n - 1, by omega⟩ = Real.sin (θ m) := by
        dsimp [v]
        have : n - (n - 1) = 1 := by omega
        rw [this]; simp
      rw [hval]
      exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (hθ_pos m) (hθ_lt_pi m))
    have hle : (v m ⟨n - 1, by omega⟩) ^ 2 ≤ ∑ k : Fin n, (v m k) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin n => (v m k) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ _)
    simpa [dotProduct, sq] using lt_of_lt_of_le hlast hle
  have hv_orth : ∀ m₁ m₂ : Fin n, m₁ ≠ m₂ → v m₁ ⬝ᵥ v m₂ = 0 := by
    intro m₁ m₂ hne
    have hsym : (Bmatᵀ * Bmat)ᵀ = Bmatᵀ * Bmat := by simp [Matrix.transpose_mul]
    have h1 : lam m₁ * (v m₁ ⬝ᵥ v m₂) = lam m₂ * (v m₁ ⬝ᵥ v m₂) := by
      calc
        lam m₁ * (v m₁ ⬝ᵥ v m₂) = (lam m₁ • v m₁) ⬝ᵥ v m₂ := by rw [smul_dotProduct, smul_eq_mul]
        _ = ((Bmatᵀ * Bmat) *ᵥ v m₁) ⬝ᵥ v m₂ := by rw [hBTB_eig m₁]
        _ = v m₁ ⬝ᵥ ((Bmatᵀ * Bmat) *ᵥ v m₂) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
        _ = v m₁ ⬝ᵥ (lam m₂ • v m₂) := by rw [hBTB_eig m₂]
        _ = lam m₂ * (v m₁ ⬝ᵥ v m₂) := by rw [dotProduct_smul, smul_eq_mul]
    have hlam_ne : lam m₁ ≠ lam m₂ := hlam_strictMono.injective.ne hne
    have hdiff : (lam m₁ - lam m₂) * (v m₁ ⬝ᵥ v m₂) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hlam_ne)
  -- Normalize `w_m = (√(v m ⬝ᵥ v m))⁻¹ • v m` to get an orthonormal eigenbasis of `U * Uᵀ`!
  let wVec : Fin n → (Fin n → ℝ) := fun m => (Real.sqrt (v m ⬝ᵥ v m))⁻¹ • v m
  have hw_orth : ∀ m₁ m₂ : Fin n, wVec m₁ ⬝ᵥ wVec m₂ = if m₁ = m₂ then 1 else 0 := by
    intro m₁ m₂
    by_cases heq : m₁ = m₂
    · subst heq
      simp only [↓reduceIte, wVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hpos := hv_ne0 m₁
      have hsq : Real.sqrt (v m₁ ⬝ᵥ v m₁) * Real.sqrt (v m₁ ⬝ᵥ v m₁) = v m₁ ⬝ᵥ v m₁ :=
        Real.mul_self_sqrt hpos.le
      have hne0 : Real.sqrt (v m₁ ⬝ᵥ v m₁) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne0]
      linarith [hsq]
    · simp only [heq, ↓reduceIte, wVec, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv_orth m₁ m₂ heq, mul_zero]
  have hw_eig : ∀ m : Fin n, (U * Uᵀ) *ᵥ wVec m = (lam m)⁻¹ • wVec m := by
    intro m
    dsimp only [wVec]
    rw [Matrix.mulVec_smul, hUUT_eig m, smul_comm]
  -- Build the orthogonal matrix `Wmat` with columns `wVec m`; `Wmatᵀ * Wmat = 1` ⇒ `Wmat * Wmatᵀ = 1`!
  let Wmat : Matrix (Fin n) (Fin n) ℝ := fun i m => wVec m i
  have hWTW : Wmatᵀ * Wmat = 1 := by
    ext m₁ m₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hw_orth m₁ m₂
  have hWWT : Wmat * Wmatᵀ = 1 := matrix_mul_eq_one_comm hWTW
  have hw_parseval : ∀ z : Fin n → ℝ, ∑ m : Fin n, (z ⬝ᵥ wVec m) ^ 2 = ∑ i : Fin n, (z i) ^ 2 := by
    intro z
    have h1 : (Wmatᵀ *ᵥ z) ⬝ᵥ (Wmatᵀ *ᵥ z) = z ⬝ᵥ z := by
      calc
        (Wmatᵀ *ᵥ z) ⬝ᵥ (Wmatᵀ *ᵥ z) = (Wmatᵀ *ᵥ z) ᵥ* Wmatᵀ ⬝ᵥ z := Matrix.dotProduct_mulVec _ _ _
        _ = (Wmat *ᵥ (Wmatᵀ *ᵥ z)) ⬝ᵥ z := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = z ⬝ᵥ ((Wmat * Wmatᵀ) *ᵥ z) := by rw [dotProduct_comm, Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ z := by rw [hWWT, Matrix.one_mulVec]
    have hlhs : (Wmatᵀ *ᵥ z) ⬝ᵥ (Wmatᵀ *ᵥ z) = ∑ m : Fin n, (z ⬝ᵥ wVec m) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Wmat, sq]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hrhs : z ⬝ᵥ z = ∑ i : Fin n, (z i) ^ 2 := by simp [dotProduct, sq]
    linarith
  -- Step 3: Apply our orthogonal-projection tail bound directly to `wVec` and `E`!
  obtain ⟨Q, hQTQ, hPE⟩ := exists_orthProj_annihilator E
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - Q * Qᵀ
  have hPsym : Pᵀ = P := by simp [P, Matrix.transpose_sub, Matrix.transpose_mul]
  have hPidem : P * P = P := by
    calc
      P * P = (1 - Q * Qᵀ) * (1 - Q * Qᵀ) := rfl
      _ = 1 - Q * Qᵀ - Q * Qᵀ + (Q * Qᵀ) * (Q * Qᵀ) := by noncomm_ring
      _ = 1 - Q * Qᵀ - Q * Qᵀ + Q * (Qᵀ * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 - Q * Qᵀ := by rw [hQTQ, Matrix.mul_one]; abel
  have hP_norm : ∀ z : Fin n → ℝ, ∑ i : Fin n, (P *ᵥ z) i ^ 2 =
      (∑ i : Fin n, (z i) ^ 2) - ∑ a : Fin E.rank, (Qᵀ *ᵥ z) a ^ 2 := by
    intro z
    have h1 : (P *ᵥ z) ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (P *ᵥ z) := by
      calc
        (P *ᵥ z) ⬝ᵥ (P *ᵥ z) = (P *ᵥ z) ᵥ* P ⬝ᵥ z := Matrix.dotProduct_mulVec _ _ _
        _ = (Pᵀ *ᵥ (P *ᵥ z)) ⬝ᵥ z := by rw [← Matrix.mulVec_transpose]
        _ = z ⬝ᵥ ((P * P) *ᵥ z) := by rw [hPsym, dotProduct_comm, Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ (P *ᵥ z) := by rw [hPidem]
    have h2 : z ⬝ᵥ (P *ᵥ z) = (z ⬝ᵥ z) - (Qᵀ *ᵥ z) ⬝ᵥ (Qᵀ *ᵥ z) := by
      calc
        z ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (z - (Q * Qᵀ) *ᵥ z) := by simp [P, Matrix.sub_mulVec]
        _ = z ⬝ᵥ z - z ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ z)) := by rw [dotProduct_sub, Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ z - (Qᵀ *ᵥ z) ⬝ᵥ (Qᵀ *ᵥ z) := by
            congr 1; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simpa [dotProduct, sq] using h1.trans h2
  have hP_contr : ∀ z : Fin n → ℝ, ∑ i : Fin n, (P *ᵥ z) i ^ 2 ≤ ∑ i : Fin n, (z i) ^ 2 := by
    intro z; rw [hP_norm z]
    linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg ((Qᵀ *ᵥ z) a)]
  let d : Fin n → ℝ := fun m => ∑ i : Fin n, (P *ᵥ wVec m) i ^ 2
  have hd0 : ∀ m, 0 ≤ d m := fun m => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd1 : ∀ m, d m ≤ 1 := by
    intro m
    have hle := hP_contr (wVec m)
    have hw1 : ∑ i : Fin n, (wVec m i) ^ 2 = 1 := by simpa [dotProduct, sq] using hw_orth m m
    linarith
  have hd_sum : ∑ m : Fin n, (1 - d m) ≤ (s_tot : ℝ) := by
    have heq : ∑ m : Fin n, (1 - d m) = (E.rank : ℝ) := by
      have hterm : ∀ m : Fin n, 1 - d m = ∑ a : Fin E.rank, (Qᵀ *ᵥ wVec m) a ^ 2 := by
        intro m
        have hw1 : ∑ i : Fin n, (wVec m i) ^ 2 = 1 := by simpa [dotProduct, sq] using hw_orth m m
        have hpn := hP_norm (wVec m)
        dsimp [d]; linarith
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hcol : ∀ a : Fin E.rank, ∑ m : Fin n, (Qᵀ *ᵥ wVec m) a ^ 2 = 1 := by
        intro a
        have h1 : ∀ m, (Qᵀ *ᵥ wVec m) a = (fun i => Q i a) ⬝ᵥ wVec m := fun m => by
          simp [Matrix.mulVec, dotProduct]
        simp_rw [h1]
        rw [hw_parseval (fun i => Q i a)]
        have hqa := congrFun (congrFun hQTQ a) a
        simpa [Matrix.mul_apply, sq] using hqa
      simp [hcol]
    rw [heq]; exact Nat.cast_le.mpr hE_rank
  have hPU_eq : ∑ m : Fin n, (lam m)⁻¹ * d m = frobNormSq (P * U) := by
    have hrow : ∀ i : Fin n, ∑ j : Fin n, ((P * U) i j) ^ 2 =
        ∑ m : Fin n, (lam m)⁻¹ * ((P *ᵥ wVec m) i) ^ 2 := by
      intro i
      let p : Fin n → ℝ := fun i' => P i i'
      have hp_repr : p = ∑ m : Fin n, (p ⬝ᵥ wVec m) • wVec m := by
        have h1 : p = Wmat *ᵥ (Wmatᵀ *ᵥ p) := by rw [Matrix.mulVec_mulVec, hWWT, Matrix.one_mulVec]
        funext i'
        conv_lhs => rw [h1]
        simp only [Matrix.mulVec, dotProduct, Wmat,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun m _ => by
          rw [mul_comm]; congr 1; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hUTp : (Uᵀ *ᵥ p) ⬝ᵥ (Uᵀ *ᵥ p) = ∑ j : Fin n, ((P * U) i j) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, p, sq]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1 <;> refine Finset.sum_congr rfl fun i' _ => mul_comm _ _
      have hquad : (Uᵀ *ᵥ p) ⬝ᵥ (Uᵀ *ᵥ p) = p ⬝ᵥ ((U * Uᵀ) *ᵥ p) := by
        calc
          (Uᵀ *ᵥ p) ⬝ᵥ (Uᵀ *ᵥ p) = (Uᵀ *ᵥ p) ᵥ* Uᵀ ⬝ᵥ p := Matrix.dotProduct_mulVec _ _ _
          _ = (U *ᵥ (Uᵀ *ᵥ p)) ⬝ᵥ p := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          _ = p ⬝ᵥ ((U * Uᵀ) *ᵥ p) := by rw [dotProduct_comm, Matrix.mulVec_mulVec]
      have hUUTp : (U * Uᵀ) *ᵥ p = ∑ m : Fin n, ((p ⬝ᵥ wVec m) * (lam m)⁻¹) • wVec m := by
        conv_lhs => rw [hp_repr]
        have hlin := map_sum (U * Uᵀ).mulVecLin (fun m : Fin n => (p ⬝ᵥ wVec m) • wVec m) Finset.univ
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul] at hlin
        rw [hlin]
        refine Finset.sum_congr rfl fun m _ => by rw [hw_eig m, smul_smul]
      have heval : p ⬝ᵥ ((U * Uᵀ) *ᵥ p) = ∑ m : Fin n, (lam m)⁻¹ * (p ⬝ᵥ wVec m) ^ 2 := by
        rw [hUUTp, dotProduct_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [dotProduct_smul, smul_eq_mul]; ring
      have hpu : ∀ m : Fin n, p ⬝ᵥ wVec m = (P *ᵥ wVec m) i := fun m => rfl
      rw [← hUTp, hquad, heval]
      simp_rw [hpu]
    rw [frobNormSq]
    simp_rw [hrow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
  have hPU_le : frobNormSq (P * U) ≤ frobNormSq Δsub := by
    rw [hΔsub]
    have hPM : P * U = P * (U - E) := by rw [Matrix.mul_sub, hPE, sub_zero]
    rw [hPM]
    conv_lhs => rw [frobNormSq, Finset.sum_comm]
    conv_rhs => rw [frobNormSq, Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcol : ∀ i, (P * (U - E)) i j = (P *ᵥ (fun i' => (U - E) i' j)) i := fun i => by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    simp_rw [hcol]
    exact hP_contr (fun i' => (U - E) i' j)
  have htail_ge : (∑ m : Fin n, if s_tot ≤ (m : ℕ) then (lam m)⁻¹ else 0) ≤ frobNormSq Δsub := by
    have h1 := sum_antitone_weighted_ge_tail (fun m => (lam m)⁻¹) d s_tot
      (fun a b hab => by
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact (inv_lt_inv₀ (hlam_pos b) (hlam_pos a)).mpr (hlam_strictMono hlt) |>.le)
      (fun m => (inv_pos.mpr (hlam_pos m)).le) hd0 hd1 hd_sum
    linarith
  -- Step 4: Telescoping lower bound on `∑_{m ≥ s_tot} (lam m)⁻¹`.
  have hlam_inv_ge : ∀ m : Fin n,
      (((2 * n + 1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2) *
        ((1 / 2 : ℝ) * (1 / ((2 * (m : ℕ) + 1 : ℕ) : ℝ) - 1 / ((2 * (m : ℕ) + 3 : ℕ) : ℝ))) ≤
      (lam m)⁻¹ := by
    intro m
    have hsin_le : Real.sin (θ m / 2) ≤ θ m / 2 := Real.sin_le (by linarith [hθ_pos m])
    have hsin_nn : 0 ≤ Real.sin (θ m / 2) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_pos m]) (by linarith [hθ_lt_pi m, Real.pi_pos])).le
    have hlam_le : lam m ≤ (θ m) ^ 2 := by
      have hsq : (Real.sin (θ m / 2)) ^ 2 ≤ (θ m / 2) ^ 2 := pow_le_pow_left₀ hsin_nn hsin_le 2
      dsimp [lam]; linarith
    have hθ_sq_pos : 0 < (θ m) ^ 2 := sq_pos_of_pos (hθ_pos m)
    have hinv1 : ((θ m) ^ 2)⁻¹ ≤ (lam m)⁻¹ := (inv_le_inv₀ hθ_sq_pos (hlam_pos m)).mpr hlam_le
    have hθ_inv : ((θ m) ^ 2)⁻¹ =
        (((2 * n + 1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2) * (1 / ((2 * (m : ℕ) + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp [θ]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h1 : ((2 * (m : ℕ) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpi, h1, h2]
    have htele : (1 / 2 : ℝ) * (1 / ((2 * (m : ℕ) + 1 : ℕ) : ℝ) - 1 / ((2 * (m : ℕ) + 3 : ℕ) : ℝ)) ≤
        1 / ((2 * (m : ℕ) + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (0 : ℝ) < ((2 * (m : ℕ) + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((2 * (m : ℕ) + 3 : ℕ) : ℝ) := by positivity
      have hdiff : (1 / 2 : ℝ) * (1 / ((2 * (m : ℕ) + 1 : ℕ) : ℝ) - 1 / ((2 * (m : ℕ) + 3 : ℕ) : ℝ)) =
          1 / (((2 * (m : ℕ) + 1 : ℕ) : ℝ) * ((2 * (m : ℕ) + 3 : ℕ) : ℝ)) := by
        have hsub : ((2 * (m : ℕ) + 3 : ℕ) : ℝ) - ((2 * (m : ℕ) + 1 : ℕ) : ℝ) = 2 := by push_cast; ring
        field_simp [h1.ne', h2.ne']
        linarith
      rw [hdiff]
      refine one_div_le_one_div_of_le (sq_pos_of_pos h1) ?_
      have hle : ((2 * (m : ℕ) + 1 : ℕ) : ℝ) ≤ ((2 * (m : ℕ) + 3 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * (m : ℕ) + 1 ≤ 2 * (m : ℕ) + 3 by omega)
      nlinarith
    have h2 : (((2 * n + 1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2) *
        ((1 / 2 : ℝ) * (1 / ((2 * (m : ℕ) + 1 : ℕ) : ℝ) - 1 / ((2 * (m : ℕ) + 3 : ℕ) : ℝ))) ≤
        ((θ m) ^ 2)⁻¹ := by
      rw [hθ_inv]
      exact mul_le_mul_of_nonneg_left htele (by positivity)
    linarith
  have htele_sum :
      (∑ m : Fin n, if s_tot ≤ (m : ℕ) then
        (1 / ((2 * (m : ℕ) + 1 : ℕ) : ℝ) - 1 / ((2 * (m : ℕ) + 3 : ℕ) : ℝ)) else 0) =
      1 / ((2 * s_tot + 1 : ℕ) : ℝ) - 1 / ((2 * n + 1 : ℕ) : ℝ) := by
    have hnat : ∑ m ∈ Finset.Ico s_tot n,
        (1 / ((2 * m + 1 : ℕ) : ℝ) - 1 / ((2 * m + 3 : ℕ) : ℝ)) =
        1 / ((2 * s_tot + 1 : ℕ) : ℝ) - 1 / ((2 * n + 1 : ℕ) : ℝ) := by
      have hs_le_n : s_tot ≤ n := by omega
      have hrec : ∀ k : ℕ, s_tot ≤ k →
          ∑ m ∈ Finset.Ico s_tot k,
            (1 / ((2 * m + 1 : ℕ) : ℝ) - 1 / ((2 * m + 3 : ℕ) : ℝ)) =
          1 / ((2 * s_tot + 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero =>
            intro h0; have : s_tot = 0 := by omega
            subst this; simp
        | succ k ih =>
            intro hsk
            by_cases heq : s_tot = k + 1
            · subst heq; simp
            · have hle : s_tot ≤ k := by omega
              rw [Finset.sum_Ico_succ_top hle, ih hle]
              have : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
              rw [this]; ring
      exact hrec n hs_le_n
    rw [← hnat, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun m hm => (⟨m, (Finset.mem_Ico.mp hm).2⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro m hm; simp [(Finset.mem_Ico.mp hm).1]
    · intro m₁ _ m₂ _ h; exact congrArg Fin.val h
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact ⟨(m : ℕ), Finset.mem_Ico.mpr ⟨hm, m.isLt⟩, Fin.ext rfl⟩
    · intro m _; rfl
  have hfrob_lb : ((n : ℝ) ^ 2) / (2 * Real.pi ^ 2 * ((s_tot + 1 : ℕ) : ℝ)) ≤ frobNormSq Δsub := by
    have hsum_lb :
        (((2 * n + 1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2) *
          ((1 / 2 : ℝ) * (1 / ((2 * s_tot + 1 : ℕ) : ℝ) - 1 / ((2 * n + 1 : ℕ) : ℝ))) ≤
        ∑ m : Fin n, if s_tot ≤ (m : ℕ) then (lam m)⁻¹ else 0 := by
      rw [← htele_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      split_ifs with hm
      · simpa [mul_assoc] using hlam_inv_ge m
      · simp
    have halg : ((n : ℝ) ^ 2) / (2 * Real.pi ^ 2 * ((s_tot + 1 : ℕ) : ℝ)) ≤
        (((2 * n + 1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2) *
          ((1 / 2 : ℝ) * (1 / ((2 * s_tot + 1 : ℕ) : ℝ) - 1 / ((2 * n + 1 : ℕ) : ℝ))) := by
      have hpi2 : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      have hs1 : (0 : ℝ) < ((s_tot + 1 : ℕ) : ℝ) := by positivity
      have h2s1 : (0 : ℝ) < ((2 * s_tot + 1 : ℕ) : ℝ) := by positivity
      have h2n1 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
      have hsimp :
          (((2 * n + 1 : ℕ) : ℝ) ^ 2 / Real.pi ^ 2) *
            ((1 / 2 : ℝ) * (1 / ((2 * s_tot + 1 : ℕ) : ℝ) - 1 / ((2 * n + 1 : ℕ) : ℝ))) =
          (((2 * n + 1 : ℕ) : ℝ) * ((n : ℝ) - (s_tot : ℝ))) /
            (Real.pi ^ 2 * ((2 * s_tot + 1 : ℕ) : ℝ)) := by
        have hdiff : ((2 * n + 1 : ℕ) : ℝ) - ((2 * s_tot + 1 : ℕ) : ℝ) =
            2 * ((n : ℝ) - (s_tot : ℝ)) := by push_cast; ring
        field_simp [hpi2.ne', h2s1.ne', h2n1.ne']
        nlinarith [hdiff]
      rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
      have hns : (n : ℝ) ≤ 2 * ((n : ℝ) - (s_tot : ℝ)) := by
        have : 2 * s_tot ≤ n := hs_le
        have : (2 : ℝ) * (s_tot : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hcross : (n : ℝ) * ((2 * s_tot + 1 : ℕ) : ℝ) ≤
          ((2 * n + 1 : ℕ) : ℝ) * ((s_tot + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith
      have hprod : (n : ℝ) ^ 2 * ((2 * s_tot + 1 : ℕ) : ℝ) ≤
          2 * ((2 * n + 1 : ℕ) : ℝ) * ((n : ℝ) - (s_tot : ℝ)) * ((s_tot + 1 : ℕ) : ℝ) := by
        have hmul := mul_le_mul hns hcross (by positivity) (by linarith)
        linarith
      calc
        (n : ℝ) ^ 2 * (Real.pi ^ 2 * ((2 * s_tot + 1 : ℕ) : ℝ))
          = Real.pi ^ 2 * ((n : ℝ) ^ 2 * ((2 * s_tot + 1 : ℕ) : ℝ)) := by ring
        _ ≤ Real.pi ^ 2 * (2 * ((2 * n + 1 : ℕ) : ℝ) * ((n : ℝ) - (s_tot : ℝ)) * ((s_tot + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod hpi2.le
        _ = ((2 * n + 1 : ℕ) : ℝ) * ((n : ℝ) - (s_tot : ℝ)) * (2 * Real.pi ^ 2 * ((s_tot + 1 : ℕ) : ℝ)) := by ring
    linarith
  -- Step 5: Relate `‖Δsub‖_F / √n` to `min(‖Δ‖_{1→2}, ‖Δ‖_{∞→∞})`.
  have hI_inj : Function.Injective fRow := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [fRow] at this; omega)
  have hJ_inj : Function.Injective fCol := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [fCol] at this; omega)
  let Iset : Finset (Fin T) := Finset.image fRow Finset.univ
  let Jset : Finset (Fin T) := Finset.image fCol Finset.univ
  have hIcard : Iset.card = n := by rw [Finset.card_image_of_injective _ hI_inj]; simp
  have hJcard : Jset.card = n := by rw [Finset.card_image_of_injective _ hJ_inj]; simp
  have hfrob_eq : frobNormSq Δsub =
      frobNormSq (Δ.submatrix (Subtype.val : Iset → Fin T) (Subtype.val : Jset → Fin T)) := by
    unfold frobNormSq
    simp only [Δsub, Matrix.submatrix_apply]
    rw [Finset.sum_coe_sort Iset (fun i => ∑ j : Jset, (Δ i j.1) ^ 2)]
    rw [Finset.sum_image (fun a _ b _ h => hI_inj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_coe_sort Jset (fun j => (Δ (fRow i) j) ^ 2)]
    rw [Finset.sum_image (fun a _ b _ h => hJ_inj h)]
  have hsub_le_min : frobNorm Δsub / Real.sqrt (n : ℝ) ≤ min (normOneToTwo Δ) (normInfToInf Δ) := by
    have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have hfrob_norm_eq : frobNorm Δsub =
        frobNorm (Δ.submatrix (Subtype.val : Iset → Fin T) (Subtype.val : Jset → Fin T)) := by
      unfold frobNorm; rw [hfrob_eq]
    rw [hfrob_norm_eq]
    refine le_min ?_ ?_
    · rw [div_le_iff₀ hsqn, mul_comm]
      simpa [hJcard] using frobNorm_submatrix_le_sqrt_col_mul_normOneToTwo Δ Iset Jset
    · rw [div_le_iff₀ hsqn, mul_comm]
      simpa [hIcard] using frobNorm_submatrix_le_sqrt_row_mul_normInfToInf Δ Iset Jset
  have hlb_div :
      (1 / (Real.pi * Real.sqrt 2)) * Real.sqrt ((n : ℝ) / ((s_tot + 1 : ℕ) : ℝ)) ≤
      frobNorm Δsub / Real.sqrt (n : ℝ) := by
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_posR
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs1 : (0 : ℝ) < ((s_tot + 1 : ℕ) : ℝ) := by positivity
    have hrt := Real.sqrt_le_sqrt hfrob_lb
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hn_posR.le,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq hpi.le] at hrt
    rw [le_div_iff₀ hsqn]
    have hlhs :
        (1 / (Real.pi * Real.sqrt 2)) * Real.sqrt ((n : ℝ) / ((s_tot + 1 : ℕ) : ℝ)) * Real.sqrt (n : ℝ) =
        (n : ℝ) / (Real.sqrt 2 * Real.pi * Real.sqrt ((s_tot + 1 : ℕ) : ℝ)) := by
      rw [Real.sqrt_div hn_posR.le]
      have hsqn_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_posR.le
      calc
        1 / (Real.pi * Real.sqrt 2) * (Real.sqrt (n : ℝ) / Real.sqrt ((s_tot + 1 : ℕ) : ℝ)) * Real.sqrt (n : ℝ)
          = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) /
              (Real.sqrt 2 * Real.pi * Real.sqrt ((s_tot + 1 : ℕ) : ℝ)) := by ring
        _ = (n : ℝ) / (Real.sqrt 2 * Real.pi * Real.sqrt ((s_tot + 1 : ℕ) : ℝ)) := by rw [hsqn_sq]
    rw [hlhs]
    exact hrt
  exact le_trans hlb_div hsub_le_min

/-- **Theorem 7 (`thm:hierarchy`, Part B(1) — `minStateDim` Formulation)**:
Restates `theorem7_partB_mode1_bias_barrier` in terms of `minStateDim L + minStateDim R ≤ s_tot`
for causal Mode-I factorizations. -/
theorem theorem7_partB_mode1_bias_barrier_minStateDim {T m w s_tot : ℕ}
    (hw2 : 2 ≤ w) (hwT : 2 * w ≤ T) (hs_le : 2 * s_tot ≤ w - 1)
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) (C_mid : Fin m → Fin T)
    (hL_causal : IsCausal L id C_mid) (hR_causal : IsCausal R C_mid id)
    (hstate : minStateDim L id C_mid + minStateDim R C_mid id ≤ s_tot) :
    let Δ := slidingWindow T w - L * R
    (1 / (Real.pi * Real.sqrt 2)) * Real.sqrt (((w - 1 : ℕ) : ℝ) / ((s_tot + 1 : ℕ) : ℝ)) ≤
      min (normOneToTwo Δ) (normInfToInf Δ) := by
  rw [theorem1_minimal_realization hL_causal, theorem1_minimal_realization hR_causal] at hstate
  exact theorem7_partB_mode1_bias_barrier hw2 hwT hs_le L R C_mid hstate

end LemmaC1AndTheorem7

/-! ### Section 5: Theorem 4 — Hilbert Dual Witness Lower Bound & Stieltjes Spectral Envelope -/

section Theorem4

/-- Harmonic weight `H_a := ∑_{k=0}^{T-1} a_k / (k + 1)` of a Toeplitz sequence `a`. -/
noncomputable def harmonicWeight (T : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k : Fin T, a (k : ℕ) / ((k : ℕ) + 1 : ℝ)

/-- Skew-symmetric Hilbert / Cauchy dual witness `Z = I_T + W`:
`Z_{r,c} = 1` if `r = c`, else `1 / (r - c)`. -/
noncomputable def hilbertWitness (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  fun r c => if r = c then 1 else 1 / ((r : ℝ) - (c : ℝ))

/-- Helper: finite sum of interval-integrable complex functions is interval-integrable. -/
lemma intervalIntegrable_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun θ : ℝ => ∑ i ∈ s, f i θ) volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: interval integral of a finite sum of integrable complex functions. -/
lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
            (intervalIntegrable_finset_sum_complex s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
          ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Complex exponential orthogonality on `[0, 2π]`:
`∫_0^{2π} exp(i k θ) dθ = 2π` if `k = 0`, else `0`. -/
lemma integral_exp_int_mul_I (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hck : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (Complex.I * (k : ℂ)) * (t : ℂ))
          (Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (k : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hck] using h2
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    dsimp only [F]
    rw [hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- Exact Fourier integral representation of the skew-symmetric Hilbert witness symbol
`φ(θ) = 1 + i (π - θ)` on `[0, 2π]` (Theorem 4, Step 1):
`(1 / (2π)) ∫_0^{2π} (1 + i(π - θ)) e^{-i k θ} dθ = 1` if `k = 0`, else `1 / k`. -/
lemma hilbertWitness_fourier (k : ℤ) :
    (1 / (2 * Real.pi : ℂ)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 + Complex.I * ((Real.pi : ℂ) - (θ : ℂ))) *
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) =
      if k = 0 then (1 : ℂ) else 1 / (k : ℂ) := by
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => (t : ℂ) + Complex.I * ((Real.pi : ℂ) * (t : ℂ) - (t : ℂ) ^ 2 / 2))
          (1 + Complex.I * ((Real.pi : ℂ) - (θ : ℂ))) θ := by
      intro θ _
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
      have hsq : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2 / 2) (θ : ℂ) θ := by
        have h1 := (ht.pow 2).div_const (2 : ℂ)
        simpa [mul_comm] using h1
      have hlin : HasDerivAt (fun t : ℝ => (Real.pi : ℂ) * (t : ℂ)) (Real.pi : ℂ) θ := by
        simpa using ht.const_mul (Real.pi : ℂ)
      exact ht.add ((hlin.sub hsq).const_mul Complex.I)
    have hint : IntervalIntegrable
        (fun θ : ℝ => (1 : ℂ) + Complex.I * ((Real.pi : ℂ) - (θ : ℂ))) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    push_cast
    field_simp [h2pi_ne]
    ring
  · simp only [hk, ↓reduceIte]
    have hck : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hnik : -Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hck
    let u : ℝ → ℂ := fun θ => 1 + Complex.I * ((Real.pi : ℂ) - (θ : ℂ))
    let v : ℝ → ℂ := fun θ => Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) / (-Complex.I * (k : ℂ))
    have hu : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt u (-Complex.I) θ := by
      intro θ _
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
      have h1 : HasDerivAt (fun t : ℝ => (Real.pi : ℂ) - (t : ℂ)) (-1 : ℂ) θ := by
        simpa using ht.const_sub (Real.pi : ℂ)
      have h2 : HasDerivAt (fun t : ℝ => Complex.I * ((Real.pi : ℂ) - (t : ℂ))) (-Complex.I) θ := by
        simpa using h1.const_mul Complex.I
      exact h2.const_add (1 : ℂ)
    have hv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt v (Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (-Complex.I * (k : ℂ)) * (t : ℂ))
          (-Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-Complex.I * (k : ℂ))
      convert h1.cexp.div_const (-Complex.I * (k : ℂ)) using 1
      field_simp [hnik]
    have hu' : IntervalIntegrable (fun _ : ℝ => -Complex.I) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable continuous_const _ _
    have hv' : IntervalIntegrable (fun θ : ℝ => Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hzero_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), (-Complex.I) * v θ) = 0 := by
      have hrew : (fun θ : ℝ => (-Complex.I) * v θ) =
          fun θ : ℝ => (1 / (k : ℂ)) * Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (θ : ℂ)) := by
        funext θ
        dsimp [v]
        have harg : -Complex.I * (k : ℂ) * (θ : ℂ) = Complex.I * ((-k : ℤ) : ℂ) * (θ : ℂ) := by
          push_cast; ring
        rw [harg]
        field_simp [hnik, hck]
      rw [hrew, intervalIntegral.integral_const_mul, integral_exp_int_mul_I (-k)]
      have hnk : (-k : ℤ) ≠ 0 := neg_ne_zero.mpr hk
      simp [hnk]
    have hexp : Complex.exp (-Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : -Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    change (1 / (2 * Real.pi : ℂ)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) =
        1 / (k : ℂ)
    rw [hibp, hzero_int, sub_zero]
    dsimp [u, v]
    rw [hexp, mul_zero, Complex.exp_zero]
    push_cast
    field_simp [h2pi_ne, hck, hnik]
    ring

/-- **Operator Norm Bound on the Skew-Symmetric Hilbert Witness** (Theorem 4, Step 1):
`‖Z‖_op ≤ √(1 + π²)`. -/
theorem hilbertWitness_opNorm_le (T : ℕ) :
    OpNormLe (hilbertWitness T) (Real.sqrt (1 + Real.pi ^ 2)) := by
  refine ⟨Real.sqrt_nonneg _, fun y x => ?_⟩
  let φ : ℝ → ℂ := fun θ => 1 + Complex.I * ((Real.pi : ℂ) - (θ : ℂ))
  let p : ℝ → ℂ := fun θ => ∑ c : Fin T, (x c : ℂ) * Complex.exp (Complex.I * ((c : ℕ) : ℂ) * (θ : ℂ))
  let q : ℝ → ℂ := fun θ => ∑ r : Fin T, (y r : ℂ) * Complex.exp (Complex.I * ((r : ℕ) : ℂ) * (θ : ℂ))
  -- Step 1: Parseval representation of `yᵀ Z x`.
  have hbilin :
      ((∑ r : Fin T, ∑ c : Fin T, y r * hilbertWitness T r c * x c : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ * starRingEnd ℂ (q θ) * p θ := by
    have hpoint : ∀ θ : ℝ,
        φ θ * starRingEnd ℂ (q θ) * p θ =
        ∑ r : Fin T, ∑ c : Fin T,
          ((y r : ℂ) * (x c : ℂ)) *
            (φ θ * Complex.exp (-Complex.I * (((r : ℕ) : ℤ) - ((c : ℕ) : ℤ) : ℂ) * (θ : ℂ))) := by
      intro θ
      have hq : starRingEnd ℂ (q θ) =
          ∑ r : Fin T, (y r : ℂ) * Complex.exp (-Complex.I * ((r : ℕ) : ℂ) * (θ : ℂ)) := by
        simp only [q, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 2
        simp [Complex.conj_I, map_natCast]
      rw [hq]
      dsimp only [p]
      calc
        φ θ * (∑ r : Fin T, (y r : ℂ) * Complex.exp (-Complex.I * ((r : ℕ) : ℂ) * (θ : ℂ))) *
            (∑ c : Fin T, (x c : ℂ) * Complex.exp (Complex.I * ((c : ℕ) : ℂ) * (θ : ℂ)))
          = (∑ r : Fin T, φ θ * ((y r : ℂ) * Complex.exp (-Complex.I * ((r : ℕ) : ℂ) * (θ : ℂ)))) *
              (∑ c : Fin T, (x c : ℂ) * Complex.exp (Complex.I * ((c : ℕ) : ℂ) * (θ : ℂ))) := by
              congr 1; rw [Finset.mul_sum]
        _ = ∑ r : Fin T, ∑ c : Fin T,
              φ θ * ((y r : ℂ) * Complex.exp (-Complex.I * ((r : ℕ) : ℂ) * (θ : ℂ))) *
                ((x c : ℂ) * Complex.exp (Complex.I * ((c : ℕ) : ℂ) * (θ : ℂ))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
        _ = ∑ r : Fin T, ∑ c : Fin T,
              ((y r : ℂ) * (x c : ℂ)) *
                (φ θ * Complex.exp (-Complex.I * (((r : ℕ) : ℤ) - ((c : ℕ) : ℤ) : ℂ) * (θ : ℂ))) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
              have hexp :
                  Complex.exp (-Complex.I * ((r : ℕ) : ℂ) * (θ : ℂ)) *
                    Complex.exp (Complex.I * ((c : ℕ) : ℂ) * (θ : ℂ)) =
                  Complex.exp (-Complex.I * (((r : ℕ) : ℤ) - ((c : ℕ) : ℤ) : ℂ) * (θ : ℂ)) := by
                rw [← Complex.exp_add]
                congr 1; push_cast; ring
              calc
                φ θ * ((y r : ℂ) * Complex.exp (-Complex.I * ((r : ℕ) : ℂ) * (θ : ℂ))) *
                    ((x c : ℂ) * Complex.exp (Complex.I * ((c : ℕ) : ℂ) * (θ : ℂ)))
                  = ((y r : ℂ) * (x c : ℂ)) * (φ θ *
                      (Complex.exp (-Complex.I * ((r : ℕ) : ℂ) * (θ : ℂ)) *
                        Complex.exp (Complex.I * ((c : ℕ) : ℂ) * (θ : ℂ)))) := by ring
                _ = _ := by rw [hexp]
    have hint_term : ∀ r c : Fin T,
        IntervalIntegrable
          (fun θ : ℝ => ((y r : ℂ) * (x c : ℂ)) *
            (φ θ * Complex.exp (-Complex.I * (((r : ℕ) : ℤ) - ((c : ℕ) : ℤ) : ℂ) * (θ : ℂ))))
          volume 0 (2 * Real.pi) :=
      fun r c => Continuous.intervalIntegrable (by fun_prop) _ _
    simp_rw [hpoint]
    rw [intervalIntegral_finset_sum_complex _ _ (fun r _ =>
      intervalIntegrable_finset_sum_complex _ _ fun c _ => hint_term r c)]
    rw [Finset.mul_sum]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [intervalIntegral_finset_sum_complex _ _ (fun c _ => hint_term r c), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [intervalIntegral.integral_const_mul]
    have hfour := hilbertWitness_fourier (((r : ℕ) : ℤ) - ((c : ℕ) : ℤ))
    have hfour' :
        (1 / (2 * Real.pi : ℂ)) *
          ((y r : ℂ) * (x c : ℂ) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              φ θ * Complex.exp (-Complex.I * (((r : ℕ) : ℤ) - ((c : ℕ) : ℤ) : ℂ) * (θ : ℂ))) =
        (y r : ℂ) * (if ((r : ℕ) : ℤ) - ((c : ℕ) : ℤ) = 0 then (1 : ℂ)
          else 1 / ((((r : ℕ) : ℤ) - ((c : ℕ) : ℤ) : ℤ) : ℂ)) * (x c : ℂ) := by
      have hmul : (1 / (2 * Real.pi : ℂ)) * ((y r : ℂ) * (x c : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            φ θ * Complex.exp (-Complex.I * (((r : ℕ) : ℤ) - ((c : ℕ) : ℤ) : ℂ) * (θ : ℂ))) =
          (y r : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              φ θ * Complex.exp (-Complex.I * (((r : ℕ) : ℤ) - ((c : ℕ) : ℤ) : ℂ) * (θ : ℂ))) *
          (x c : ℂ) := by ring
      rw [hmul, ← hfour]
      congr 2; congr 2; funext θ; push_cast; rfl
    rw [hfour']
    congr 1; congr 1
    by_cases hrc : r = c
    · subst hrc; simp [hilbertWitness]
    · have hne_int : ((r : ℕ) : ℤ) - ((c : ℕ) : ℤ) ≠ 0 := by
        intro h
        have h1 : (r : ℕ) = (c : ℕ) := by omega
        exact hrc (Fin.ext h1)
      simp only [hilbertWitness, hrc, hne_int, ↓reduceIte]
      push_cast; rfl
  -- Step 2: Parseval `L²` identities for `p` and `q`.
  have hparseval : ∀ (z : Fin T → ℝ),
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ j : Fin T, (z j : ℂ) * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))‖ ^ 2) =
      2 * Real.pi * ∑ j : Fin T, (z j) ^ 2 := by
    intro z
    have hnorm_sq : ∀ θ : ℝ,
        ((‖∑ j : Fin T, (z j : ℂ) * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin T, ∑ l : Fin T,
          ((z j : ℂ) * (z l : ℂ)) * Complex.exp (Complex.I * ((((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ)) =
          -Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ) := by
        simp [Complex.conj_I, map_natCast]
      rw [hconj]
      have hexp :
          Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ)) *
            Complex.exp (-Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * ((((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        (z j : ℂ) * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ)) *
            ((z l : ℂ) * Complex.exp (-Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ)))
          = ((z j : ℂ) * (z l : ℂ)) * (Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ))) := by ring
        _ = _ := by rw [hexp]
    have hc : ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ j : Fin T, (z j : ℂ) * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi * ∑ j : Fin T, (z j) ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [hnorm_sq]
      have hint : ∀ j l : Fin T,
          IntervalIntegrable (fun θ : ℝ => ((z j : ℂ) * (z l : ℂ)) *
            Complex.exp (Complex.I * ((((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)))
            volume 0 (2 * Real.pi) :=
        fun j l => Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral_finset_sum_complex _ _ fun j _ =>
        intervalIntegrable_finset_sum_complex _ _ fun l _ => hint j l]
      have hdiag :
          ∑ j : Fin T, (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ l : Fin T, ((z j : ℂ) * (z l : ℂ)) *
              Complex.exp (Complex.I * ((((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
          ∑ j : Fin T, (z j : ℂ) ^ 2 * (2 * Real.pi : ℂ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral_finset_sum_complex _ _ fun l _ => hint j l]
        rw [Finset.sum_eq_single j]
        · rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
          simp [sq]
        · intro l _ hlj
          rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
          have hne : ((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) ≠ 0 := by
            intro h; exact hlj (Fin.ext (by omega)).symm
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hdiag, ← Finset.sum_mul, mul_comm]
      push_cast; rfl
    exact_mod_cast hc
  -- Step 3: Pointwise `‖φ θ‖ ≤ √(1 + π²)` and AM-GM Cauchy–Schwarz integral bound.
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hφ_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖φ θ‖ ≤ Real.sqrt (1 + Real.pi ^ 2) := by
    intro θ hθ
    have hnorm : ‖φ θ‖ = Real.sqrt (1 + (Real.pi - θ) ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hre : (φ θ).re = 1 := by simp [φ]
      have him : (φ θ).im = Real.pi - θ := by simp [φ]
      rw [hre, him]; ring_nf
    rw [hnorm]
    apply Real.sqrt_le_sqrt
    have habs : |Real.pi - θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hsq : (Real.pi - θ) ^ 2 ≤ Real.pi ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at this
    linarith
  have habs_le :
      |∑ r : Fin T, ∑ c : Fin T, y r * hilbertWitness T r c * x c| ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (1 + Real.pi ^ 2) * (‖q θ‖ * ‖p θ‖) := by
    have hnorm_lhs :
        |∑ r : Fin T, ∑ c : Fin T, y r * hilbertWitness T r c * x c| =
        ‖((∑ r : Fin T, ∑ c : Fin T, y r * hilbertWitness T r c * x c : ℝ) : ℂ)‖ :=
      (Complex.norm_real _).symm
    rw [hnorm_lhs, hbilin, norm_mul]
    have hnorm_inv : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [one_div, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le, one_div]
    rw [hnorm_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le) ?_
    refine intervalIntegral.integral_mono_on h2pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ hθ => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc
      ‖φ θ‖ * ‖q θ‖ * ‖p θ‖ = ‖φ θ‖ * (‖q θ‖ * ‖p θ‖) := mul_assoc _ _ _
      _ ≤ Real.sqrt (1 + Real.pi ^ 2) * (‖q θ‖ * ‖p θ‖) :=
          mul_le_mul_of_nonneg_right (hφ_le θ hθ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  -- Apply `AM-GM` to bound `∫ ‖q θ‖ * ‖p θ‖ ≤ 2π * ‖y‖₂ * ‖x‖₂`!
  let ny : ℝ := Real.sqrt (∑ r : Fin T, (y r) ^ 2)
  let nx : ℝ := Real.sqrt (∑ c : Fin T, (x c) ^ 2)
  have hny_nn : 0 ≤ ny := Real.sqrt_nonneg _
  have hnx_nn : 0 ≤ nx := Real.sqrt_nonneg _
  have hint_qp : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖q θ‖ * ‖p θ‖) ≤ 2 * Real.pi * ny * nx := by
    by_cases hy0 : ny = 0
    · have hy_all : ∀ r : Fin T, y r = 0 := by
        have hsq : ∑ r : Fin T, (y r) ^ 2 = 0 := by
          have := Real.sq_sqrt (Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => sq_nonneg (y r))
          change ny ^ 2 = ∑ r : Fin T, (y r) ^ 2 at this
          rw [hy0] at this; linarith
        intro r
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq r
          (Finset.mem_univ r))
      have hq0 : ∀ θ, q θ = 0 := fun θ => by simp [q, hy_all]
      simp [hq0, hy0]
    · by_cases hx0 : nx = 0
      · have hx_all : ∀ c : Fin T, x c = 0 := by
          have hsq : ∑ c : Fin T, (x c) ^ 2 = 0 := by
            have := Real.sq_sqrt (Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => sq_nonneg (x c))
            change nx ^ 2 = ∑ c : Fin T, (x c) ^ 2 at this
            rw [hx0] at this; linarith
          intro c
          exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq c
            (Finset.mem_univ c))
        have hp0 : ∀ θ, p θ = 0 := fun θ => by simp [p, hx_all]
        simp [hp0, hx0]
      · have hny_pos : 0 < ny := lt_of_le_of_ne hny_nn (Ne.symm hy0)
        have hnx_pos : 0 < nx := lt_of_le_of_ne hnx_nn (Ne.symm hx0)
        have hpoint : ∀ θ : ℝ, ‖q θ‖ * ‖p θ‖ ≤
            (nx / (2 * ny)) * ‖q θ‖ ^ 2 + (ny / (2 * nx)) * ‖p θ‖ ^ 2 := by
          intro θ
          have hsq : 0 ≤ (Real.sqrt (nx / ny) * ‖q θ‖ - Real.sqrt (ny / nx) * ‖p θ‖) ^ 2 := sq_nonneg _
          have h1 : (Real.sqrt (nx / ny)) ^ 2 = nx / ny := Real.sq_sqrt (div_pos hnx_pos hny_pos).le
          have h2 : (Real.sqrt (ny / nx)) ^ 2 = ny / nx := Real.sq_sqrt (div_pos hny_pos hnx_pos).le
          have h12 : Real.sqrt (nx / ny) * Real.sqrt (ny / nx) = 1 := by
            rw [← Real.sqrt_mul (div_pos hnx_pos hny_pos).le]
            have : (nx / ny) * (ny / nx) = 1 := by field_simp [hny_pos.ne', hnx_pos.ne']
            rw [this, Real.sqrt_one]
          have hexp : (Real.sqrt (nx / ny) * ‖q θ‖ - Real.sqrt (ny / nx) * ‖p θ‖) ^ 2 =
              (nx / ny) * ‖q θ‖ ^ 2 - 2 * (‖q θ‖ * ‖p θ‖) + (ny / nx) * ‖p θ‖ ^ 2 := by
            calc
              (Real.sqrt (nx / ny) * ‖q θ‖ - Real.sqrt (ny / nx) * ‖p θ‖) ^ 2
                = (Real.sqrt (nx / ny)) ^ 2 * ‖q θ‖ ^ 2 -
                    2 * (Real.sqrt (nx / ny) * Real.sqrt (ny / nx)) * (‖q θ‖ * ‖p θ‖) +
                    (Real.sqrt (ny / nx)) ^ 2 * ‖p θ‖ ^ 2 := by ring
              _ = (nx / ny) * ‖q θ‖ ^ 2 - 2 * (‖q θ‖ * ‖p θ‖) + (ny / nx) * ‖p θ‖ ^ 2 := by
                    rw [h1, h2, h12]; ring
          have hdiv1 : nx / ny = 2 * (nx / (2 * ny)) := by ring
          have hdiv2 : ny / nx = 2 * (ny / (2 * nx)) := by ring
          rw [hexp, hdiv1, hdiv2] at hsq
          linarith
        have hmono := intervalIntegral.integral_mono_on (μ := volume) h2pi_pos.le
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) (fun θ _ => hpoint θ)
        rw [intervalIntegral.integral_add
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hparseval y, hparseval x] at hmono
        have hysq : ∑ r : Fin T, (y r) ^ 2 = ny ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
        have hxsq : ∑ c : Fin T, (x c) ^ 2 = nx ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
        rw [hysq, hxsq] at hmono
        have heq : (nx / (2 * ny)) * (2 * Real.pi * ny ^ 2) +
            (ny / (2 * nx)) * (2 * Real.pi * nx ^ 2) = 2 * Real.pi * ny * nx := by
          field_simp [hny_pos.ne', hnx_pos.ne']
          ring
        linarith
  rw [intervalIntegral.integral_const_mul] at habs_le
  have hfinal :
      (1 / (2 * Real.pi)) * (Real.sqrt (1 + Real.pi ^ 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖q θ‖ * ‖p θ‖) ≤
      Real.sqrt (1 + Real.pi ^ 2) * ny * nx := by
    have h1 := mul_le_mul_of_nonneg_left hint_qp (Real.sqrt_nonneg (1 + Real.pi ^ 2))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
    have heq : (1 / (2 * Real.pi)) * (Real.sqrt (1 + Real.pi ^ 2) * (2 * Real.pi * ny * nx)) =
        Real.sqrt (1 + Real.pi ^ 2) * ny * nx := by
      field_simp [h2pi_pos.ne']
    linarith
  exact le_trans habs_le hfinal

/-- **Abel Summation Lower Bound for Non-Increasing Toeplitz Workloads** (Theorem 4, Step 1):
For any `T ≥ 1` and non-increasing nonnegative sequence `a : ℕ → ℝ` (`a 0 ≥ a 1 ≥ ⋯ ≥ a (T-1) ≥ 0`):
`T · H_a ≤ ⟨lowerToeplitz T a, hilbertWitness T⟩_F`. -/
theorem frobInner_lowerToeplitz_hilbertWitness_ge {T : ℕ} (hT : 0 < T) (a : ℕ → ℝ)
    (ha_nn : ∀ k < T, 0 ≤ a k) (ha_anti : ∀ k, k + 1 < T → a (k + 1) ≤ a k) :
    (T : ℝ) * harmonicWeight T a ≤ frobInner (lowerToeplitz T a) (hilbertWitness T) := by
  -- Step 1: Evaluate `⟨A_T, Z⟩_F` by grouping pairs `(r, c)` by lag `k = r - c`.
  have hdiag_sum :
      frobInner (lowerToeplitz T a) (hilbertWitness T) =
      (T : ℝ) * a 0 + ∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * (a k / (k : ℝ)) := by
    unfold frobInner lowerToeplitz hilbertWitness
    have hzero_upper :
        ∑ r : Fin T, ∑ c : Fin T,
          (if (c : ℕ) ≤ (r : ℕ) then a ((r : ℕ) - (c : ℕ)) else 0) *
            (if r = c then 1 else 1 / ((r : ℝ) - (c : ℝ))) =
        ∑ r : Fin T, a 0 +
          ∑ r : Fin T, ∑ c ∈ Finset.univ.filter (fun c : Fin T => (c : ℕ) < (r : ℕ)),
            a ((r : ℕ) - (c : ℕ)) / (((r : ℕ) - (c : ℕ) : ℕ) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      let S_lt := Finset.univ.filter (fun c : Fin T => (c : ℕ) < (r : ℕ))
      have hdisj : Disjoint ({r} : Finset (Fin T)) S_lt := by
        rw [Finset.disjoint_singleton_left]
        simp [S_lt]
      have hsub : ∑ c : Fin T,
          (if (c : ℕ) ≤ (r : ℕ) then a ((r : ℕ) - (c : ℕ)) else 0) *
            (if r = c then 1 else 1 / ((r : ℝ) - (c : ℝ))) =
          ∑ c ∈ ({r} : Finset (Fin T)) ∪ S_lt,
          (if (c : ℕ) ≤ (r : ℕ) then a ((r : ℕ) - (c : ℕ)) else 0) *
            (if r = c then 1 else 1 / ((r : ℝ) - (c : ℝ))) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
        simp only [Finset.mem_union, Finset.mem_singleton, S_lt, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or] at hc
        have hnot : ¬ (c : ℕ) ≤ (r : ℕ) := by
          intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact hc.1 (Fin.ext heq)
          · exact hc.2 hlt
        simp [hnot]
      rw [hsub, Finset.sum_union hdisj, Finset.sum_singleton]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hle : (c : ℕ) ≤ (r : ℕ) := Nat.le_of_lt hc
      have hne : r ≠ c := fun h => by subst h; exact lt_irrefl _ hc
      simp only [hle, hne, ↓reduceIte, mul_one_div]
      rw [Nat.cast_sub hle]
    rw [hzero_upper]
    congr 1
    · simp
    · -- Group pairs `(r, c)` with `c < r` by `k = r - c ∈ [1, T)`.
      have hgroup :
          ∑ r : Fin T, ∑ c ∈ Finset.univ.filter (fun c : Fin T => (c : ℕ) < (r : ℕ)),
            a ((r : ℕ) - (c : ℕ)) / (((r : ℕ) - (c : ℕ) : ℕ) : ℝ) =
          ∑ k ∈ Finset.Ico 1 T, ∑ c ∈ Finset.univ.filter (fun c : Fin T => (c : ℕ) + k < T),
            a k / (k : ℝ) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij
          (fun (p : Σ _r : Fin T, Fin T) hp =>
            (⟨(p.1 : ℕ) - (p.2 : ℕ), p.2⟩ : Σ _k : ℕ, Fin T)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
          simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and]
          have hr := p.1.isLt
          omega
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
          have h1 : (p₁.1 : ℕ) - (p₁.2 : ℕ) = (p₂.1 : ℕ) - (p₂.2 : ℕ) := congrArg Sigma.fst h
          have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd h
          have h3 : p₁.1 = p₂.1 := Fin.ext (by rw [h2] at h1; omega)
          exact Sigma.ext h3 (heq_of_eq h2)
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨⟨⟨(q.2 : ℕ) + q.1, hq.2⟩, q.2⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
            omega
          · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
        · intro p _; rfl
      rw [hgroup]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun c : Fin T => (c : ℕ) + k < T)).card = T - k := by
        rw [show Finset.univ.filter (fun c : Fin T => (c : ℕ) + k < T) =
            Finset.image (fun j : Fin (T - k) => Fin.castLE (by omega : T - k ≤ T) j) Finset.univ by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hc; exact ⟨⟨(c : ℕ), by omega⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; have := j.isLt; dsimp; omega]
        rw [Finset.card_image_of_injective _ (Fin.castLE_injective _)]
        simp
      rw [hcard]
  -- Step 2: Abel summation with `d m = a_ext m - a_ext (m + 1) ≥ 0`.
  let a_ext : ℕ → ℝ := fun k => if k < T then a k else 0
  let d : ℕ → ℝ := fun m => a_ext m - a_ext (m + 1)
  let H : ℕ → ℝ := fun m => ∑ j ∈ Finset.Ico 1 (m + 1), (1 / (j : ℝ))
  have hd_nn : ∀ m < T, 0 ≤ d m := by
    intro m hm
    dsimp [d, a_ext]
    by_cases hm1 : m + 1 < T
    · simp only [hm, hm1, ↓reduceIte]; linarith [ha_anti m hm1]
    · simp only [hm, hm1, ↓reduceIte, sub_zero]; exact ha_nn m hm
  have ha_tele : ∀ k < T, a k = ∑ m ∈ Finset.Ico k T, d m := by
    intro k hk
    have hrec : ∀ j : ℕ, k ≤ j → j ≤ T → ∑ m ∈ Finset.Ico k j, d m = a_ext k - a_ext j := by
      intro j
      induction j with
      | zero =>
          intro hkj _
          have hk0 : k = 0 := by omega
          subst hk0; simp
      | succ j ih =>
          intro hkj hjT
          by_cases heq : k = j + 1
          · subst heq; simp
          · have hle : k ≤ j := by omega
            rw [Finset.sum_Ico_succ_top hle, ih hle (by omega)]
            dsimp [d]; ring
    have hT0 : a_ext T = 0 := by simp [a_ext]
    have hk_eq : a_ext k = a k := by simp [a_ext, hk]
    linarith [hrec T (Nat.le_of_lt hk) le_rfl]
  -- Rewrite LHS `T * H_a = ∑_{m < T} d m * (T * H (m + 1))`.
  have hLHS : (T : ℝ) * harmonicWeight T a = ∑ m ∈ Finset.range T, d m * ((T : ℝ) * H (m + 1)) := by
    have hHa : harmonicWeight T a = ∑ m ∈ Finset.range T, d m * H (m + 1) := by
      unfold harmonicWeight
      have hfin : ∑ k : Fin T, a (k : ℕ) / ((k : ℕ) + 1 : ℝ) =
          ∑ k ∈ Finset.range T, a k / ((k : ℝ) + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => a k / ((k : ℝ) + 1))]
      rw [hfin]
      calc
        ∑ k ∈ Finset.range T, a k / ((k : ℝ) + 1)
          = ∑ k ∈ Finset.range T, ∑ m ∈ Finset.Ico k T, d m / ((k : ℝ) + 1) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [ha_tele k (Finset.mem_range.mp hk), Finset.sum_div]
        _ = ∑ k ∈ Finset.range T, ∑ m ∈ Finset.range T, if k ≤ m then d m / ((k : ℝ) + 1) else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext m; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
        _ = ∑ m ∈ Finset.range T, ∑ k ∈ Finset.range T, if k ≤ m then d m / ((k : ℝ) + 1) else 0 :=
              Finset.sum_comm
        _ = ∑ m ∈ Finset.range T, d m * H (m + 1) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              have hmT := Finset.mem_range.mp hm
              rw [← Finset.sum_filter]
              have hfilt : Finset.filter (fun k => k ≤ m) (Finset.range T) = Finset.range (m + 1) := by
                ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [hfilt]
              dsimp [H]
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
              · intro k₁ _ k₂ _ h; omega
              · intro j hj
                simp only [Finset.mem_Ico] at hj
                exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro k _; push_cast; ring
    rw [hHa, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  -- Rewrite RHS `⟨A_T, Z⟩_F = ∑_{m < T} d m * (T + T * H m - m)`.
  have hRHS : (T : ℝ) * a 0 + ∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * (a k / (k : ℝ)) =
      ∑ m ∈ Finset.range T, d m * ((T : ℝ) + (T : ℝ) * H m - (m : ℝ)) := by
    have h0 : (T : ℝ) * a 0 = ∑ m ∈ Finset.range T, d m * (T : ℝ) := by
      rw [ha_tele 0 hT, show Finset.Ico 0 T = Finset.range T from Nat.Ico_zero_eq_range T,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => mul_comm _ _
    have htail :
        ∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * (a k / (k : ℝ)) =
        ∑ m ∈ Finset.range T, d m * ((T : ℝ) * H m - (m : ℝ)) := by
      calc
        ∑ k ∈ Finset.Ico 1 T, ((T - k : ℕ) : ℝ) * (a k / (k : ℝ))
          = ∑ k ∈ Finset.Ico 1 T, ∑ m ∈ Finset.Ico k T, d m * (((T - k : ℕ) : ℝ) / (k : ℝ)) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [ha_tele k (Finset.mem_Ico.mp hk).2, Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ k ∈ Finset.Ico 1 T, ∑ m ∈ Finset.range T,
              if k ≤ m then d m * (((T - k : ℕ) : ℝ) / (k : ℝ)) else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext m; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
        _ = ∑ m ∈ Finset.range T, ∑ k ∈ Finset.Ico 1 T,
              if k ≤ m then d m * (((T - k : ℕ) : ℝ) / (k : ℝ)) else 0 := Finset.sum_comm
        _ = ∑ m ∈ Finset.range T, d m * ((T : ℝ) * H m - (m : ℝ)) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              have hmT := Finset.mem_range.mp hm
              rw [← Finset.sum_filter]
              have hfilt : Finset.filter (fun k => k ≤ m) (Finset.Ico 1 T) = Finset.Ico 1 (m + 1) := by
                ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
              rw [hfilt, ← Finset.mul_sum]
              congr 1
              have hsplit : ∑ k ∈ Finset.Ico 1 (m + 1), ((T - k : ℕ) : ℝ) / (k : ℝ) =
                  ∑ k ∈ Finset.Ico 1 (m + 1), ((T : ℝ) * (1 / (k : ℝ)) - 1) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hk1 := (Finset.mem_Ico.mp hk).1
                have hkT : k ≤ T := by have := (Finset.mem_Ico.mp hk).2; omega
                have hk_ne : (k : ℝ) ≠ 0 := by positivity
                rw [Nat.cast_sub hkT]
                field_simp [hk_ne]
              rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
                  Nat.card_Ico, nsmul_eq_mul, mul_one]
              have : m + 1 - 1 = m := by omega
              rw [this]
    rw [h0, htail, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  -- Step 3: Termwise comparison `T * H (m + 1) ≤ T + T * H m - m` for every `0 ≤ m < T`.
  rw [hdiag_sum, hLHS, hRHS]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmT := Finset.mem_range.mp hm
  refine mul_le_mul_of_nonneg_left ?_ (hd_nn m hmT)
  have hHsucc : H (m + 1) = H m + 1 / ((m + 1 : ℕ) : ℝ) := by
    dsimp [H]
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
  rw [hHsucc]
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hdiff : ((T : ℝ) + (T : ℝ) * H m - (m : ℝ)) - (T : ℝ) * (H m + 1 / ((m + 1 : ℕ) : ℝ)) =
      ((m : ℝ) * ((T : ℝ) - 1 - (m : ℝ))) / ((m + 1 : ℕ) : ℝ) := by
    field_simp [hm1_pos.ne']
    push_cast; ring
  have hge0 : 0 ≤ ((m : ℝ) * ((T : ℝ) - 1 - (m : ℝ))) / ((m + 1 : ℕ) : ℝ) := by
    have hTm : (0 : ℝ) ≤ (T : ℝ) - 1 - (m : ℝ) := by
      have : m + 1 ≤ T := hmT
      have : (m : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast this
      linarith
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg m) hTm) hm1_pos.le
  linarith

/-- **Theorem 4, Step 1 (Monotone Toeplitz Factorization Lower Bound)**:
For ANY `T ≥ 1`, ANY non-increasing nonnegative Toeplitz workload `A_T = lowerToeplitz T a`
(including all completely monotone workloads, see `isCompletelyMonotone_nonneg_antitone`),
and ANY exact factorization `L * R = A_T`:
`H_a / √(1 + π²) ≤ ℰ_F(L, R) ≤ ℰ_∞(L, R)`.
(Note: This establishes `O(1)`-optimality, not the sharp asymptotic constant `(1/π) ln T + O(1)`.) -/
theorem theorem4_monotone_lower_bound {T m : ℕ} (hT : 0 < T) (a : ℕ → ℝ)
    (ha_nn : ∀ k < T, 0 ≤ a k) (ha_anti : ∀ k, k + 1 < T → a (k + 1) ≤ a k)
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (hLR : L * R = lowerToeplitz T a) :
    harmonicWeight T a / Real.sqrt (1 + Real.pi ^ 2) ≤ costFrob L R ∧
    harmonicWeight T a / Real.sqrt (1 + Real.pi ^ 2) ≤ costInf L R := by
  have hZ := hilbertWitness_opNorm_le T
  have hinner_ge := frobInner_lowerToeplitz_hilbertWitness_ge hT a ha_nn ha_anti
  have hinner_le := abs_frobInner_mul_le_of_opNormLe L R (hilbertWitness T) hZ
  rw [hLR] at hinner_le
  have hR_le : frobNorm R ≤ Real.sqrt (T : ℝ) * normOneToTwo R := by
    simpa using frobNorm_le_sqrt_card_mul_normOneToTwo R
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsqPi : 0 < Real.sqrt (1 + Real.pi ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hchain : (T : ℝ) * harmonicWeight T a ≤
      (T : ℝ) * Real.sqrt (1 + Real.pi ^ 2) * costFrob L R := by
    have h1 : frobInner (lowerToeplitz T a) (hilbertWitness T) ≤
        Real.sqrt (1 + Real.pi ^ 2) * frobNorm L * frobNorm R :=
      le_trans (le_abs_self _) hinner_le
    have h2 : Real.sqrt (1 + Real.pi ^ 2) * frobNorm L * frobNorm R ≤
        Real.sqrt (1 + Real.pi ^ 2) * frobNorm L * (Real.sqrt (T : ℝ) * normOneToTwo R) :=
      mul_le_mul_of_nonneg_left hR_le (mul_nonneg hsqPi.le (frobNorm_nonneg L))
    have h3 : Real.sqrt (1 + Real.pi ^ 2) * frobNorm L * (Real.sqrt (T : ℝ) * normOneToTwo R) =
        (T : ℝ) * Real.sqrt (1 + Real.pi ^ 2) * costFrob L R := by
      unfold costFrob
      have hsqT_sq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
      field_simp [hsqT.ne']
      rw [hsqT_sq]; ring
    linarith
  have hfrob : harmonicWeight T a / Real.sqrt (1 + Real.pi ^ 2) ≤ costFrob L R := by
    rw [div_le_iff₀ hsqPi]
    have h4 : (T : ℝ) * harmonicWeight T a ≤ (T : ℝ) * (costFrob L R * Real.sqrt (1 + Real.pi ^ 2)) := by
      linarith
    exact le_of_mul_le_mul_left h4 hT_pos
  exact ⟨hfrob, le_trans hfrob (costFrob_le_costInf hT L R)⟩

/-- **Theorem 4 Corollary (Prefix-Sum Harmonic Lower Bound)**:
For ANY exact factorization `L * R = P_T` (`T ≥ 1`):
`(∑_{k=0}^{T-1} 1 / (k + 1)) / √(1 + π²) ≤ ℰ_F(L, R) ≤ ℰ_∞(L, R)`. -/
theorem theorem4_prefixSum_lower_bound {T m : ℕ} (hT : 0 < T)
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (hLR : L * R = prefixSum T) :
    (∑ k : Fin T, (1 : ℝ) / ((k : ℕ) + 1 : ℝ)) / Real.sqrt (1 + Real.pi ^ 2) ≤ costFrob L R ∧
    (∑ k : Fin T, (1 : ℝ) / ((k : ℕ) + 1 : ℝ)) / Real.sqrt (1 + Real.pi ^ 2) ≤ costInf L R := by
  have hP : prefixSum T = lowerToeplitz T (fun _ => 1) := by
    ext i j; simp [prefixSum, lowerToeplitz]
  rw [hP] at hLR
  simpa [harmonicWeight] using
    theorem4_monotone_lower_bound hT (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) L R hLR

/-! #### Theorem 4, Steps 2 & 4: Six-Line Stieltjes Envelope, Central Binomials, & Dyadic Quadrature -/

/-- **Stieltjes Kernel Pointwise Bound** (Theorem 4, Step 2):
For `T ≥ 2`, `γ = 1 - 1 / T`, every `λ ∈ [0, 1]` and `θ ∈ [-π, π]`:
`‖∑_{k=0}^{T-1} λ^k e^{ikθ}‖ · ‖1 - min(λ, γ) e^{iθ}‖ ≤ 3`. -/
theorem stieltjes_kernel_bound {T : ℕ} (hT : 2 ≤ T) {lam θ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hθ : |θ| ≤ Real.pi) :
    let γ : ℝ := 1 - 1 / (T : ℝ)
    let lamTilde : ℝ := min lam γ
    ‖∑ k : Fin T, ((lam : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k : ℕ)‖ *
      ‖(1 : ℂ) - (lamTilde : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 3 := by
  intro γ lamTilde
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  let δ : ℝ := 1 / (T : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hγ_ge_half : (1 / 2 : ℝ) ≤ γ := by
    dsimp [γ]
    have : 1 / (T : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT_ge2
    linarith
  have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  -- Elementary modulus identity: `‖1 - r e^{iθ}‖² = (1 - r)² + 4 r sin²(θ / 2)`.
  have hmod_sq : ∀ r : ℝ,
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * (Real.sin (θ / 2)) ^ 2 := by
    intro r
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = 1 - r * Real.cos θ := by
      have := Complex.exp_mul_I (θ : ℂ)
      rw [mul_comm Complex.I, this]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im = -r * Real.sin θ := by
      have := Complex.exp_mul_I (θ : ℂ)
      rw [mul_comm Complex.I, this]
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [hre, him]
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination r ^ 2 * hsc - 2 * r * hcos
  -- Case 1: `lam ≤ γ`.
  by_cases hcase1 : lam ≤ γ
  · have hmin : lamTilde = lam := min_eq_left hcase1
    rw [hmin, ← norm_mul]
    let z : ℂ := (lam : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hgeom : (∑ k : Fin T, z ^ (k : ℕ)) * (1 - z) = 1 - z ^ T := by
      rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k)]
      have h := geom_sum_mul z T
      linear_combination -h
    change ‖(∑ k : Fin T, z ^ (k : ℕ)) * (1 - z)‖ ≤ 3
    rw [hgeom]
    have hz_le : ‖z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0, hexp_norm, mul_one]
      exact hlam1
    calc
      ‖(1 : ℂ) - z ^ T‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ T‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ ^ T := by rw [norm_one, norm_pow]
      _ ≤ 1 + 1 ^ T := by gcongr
      _ = 2 := by norm_num
      _ ≤ 3 := by norm_num
  · -- `lam > γ`, so `lamTilde = γ`.
    have hlam_gt : γ < lam := lt_of_not_ge hcase1
    have hmin : lamTilde = γ := min_eq_right hlam_gt.le
    rw [hmin]
    -- Case 2: `|θ| ≤ 2 δ`.
    by_cases hcase2 : |θ| ≤ 2 * δ
    · have hsum_le : ‖∑ k : Fin T, ((lam : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k : ℕ)‖ ≤ (T : ℝ) := by
        calc
          ‖∑ k : Fin T, ((lam : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k : ℕ)‖
            ≤ ∑ k : Fin T, ‖((lam : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k : ℕ)‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin T, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0, hexp_norm, mul_one]
              exact pow_le_one₀ hlam0 hlam1
          _ = (T : ℝ) := by simp
      have hfac_le : ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 3 * δ := by
        have hsin_le : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
          have := Real.abs_sin_le_abs (x := θ / 2)
          rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        have hsq : ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤ (3 * δ) ^ 2 := by
          rw [hmod_sq γ]
          have h1γ : 1 - γ = δ := by dsimp [γ, δ]; ring
          have hγ_le1 : γ ≤ 1 := by dsimp [γ]; linarith [hδ_pos]
          have hsin_sq : (Real.sin (θ / 2)) ^ 2 ≤ (|θ| / 2) ^ 2 := by
            rw [← sq_abs (Real.sin (θ / 2))]
            exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
          rw [h1γ]
          nlinarith [hsin_sq, hcase2, hγ_le1, hδ_pos, abs_nonneg θ]
        nlinarith [norm_nonneg ((1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))), hδ_pos]
      calc
        ‖∑ k : Fin T, ((lam : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k : ℕ)‖ *
            ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖
          ≤ (T : ℝ) * (3 * δ) := mul_le_mul hsum_le hfac_le (norm_nonneg _) hT_pos.le
        _ = 3 := by dsimp [δ]; field_simp [hT_pos.ne']
    · -- Case 3: `2 δ < |θ| ≤ π`.
      have hθ_gt : 2 * δ < |θ| := lt_of_not_ge hcase2
      have hsin_lb : 2 * δ / Real.pi < |Real.sin (θ / 2)| := by
        have h1 := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
        have hsin_abs : Real.sin (|θ| / 2) = |Real.sin (θ / 2)| := by
          rcases le_or_gt 0 θ with hpos | hneg
          · rw [abs_of_nonneg hpos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [abs_of_nonneg hpos]))]
          · have hsin_pos : 0 ≤ Real.sin (-(θ / 2)) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg hneg])
            have hsin_le0 : Real.sin (θ / 2) ≤ 0 := by rw [Real.sin_neg] at hsin_pos; linarith
            rw [abs_of_neg hneg, show -θ / 2 = -(θ / 2) by ring, Real.sin_neg, abs_of_nonpos hsin_le0]
        rw [hsin_abs] at h1
        have h2 : 2 * δ / Real.pi < 2 / Real.pi * (|θ| / 2) := by
          have : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
          rw [this]
          exact div_lt_div_of_pos_right hθ_gt Real.pi_pos
        linarith
      let z : ℂ := (lam : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hden_pos : 0 < ‖(1 : ℂ) - z‖ := by
        have hsq : 0 < ‖(1 : ℂ) - z‖ ^ 2 := by
          rw [hmod_sq lam]
          have hsin_pos : 0 < (Real.sin (θ / 2)) ^ 2 := by
            rw [← sq_abs]; exact sq_pos_of_pos (lt_trans (by positivity) hsin_lb)
          have hlam_pos : 0 < lam := by linarith
          positivity
        exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hsq; norm_num at hsq)
      have hgeom_le : ‖∑ k : Fin T, z ^ (k : ℕ)‖ ≤ 2 / ‖(1 : ℂ) - z‖ := by
        rw [le_div_iff₀ hden_pos, ← norm_mul]
        have hgeom : (∑ k : Fin T, z ^ (k : ℕ)) * (1 - z) = 1 - z ^ T := by
          rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k)]
          linear_combination -(geom_sum_mul z T)
        rw [hgeom]
        have hz_le : ‖z‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0, hexp_norm, mul_one]; exact hlam1
        calc
          ‖(1 : ℂ) - z ^ T‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ T‖ := norm_sub_le _ _
          _ = 1 + ‖z‖ ^ T := by rw [norm_one, norm_pow]
          _ ≤ 1 + 1 ^ T := by gcongr
          _ = 2 := by norm_num
      have hratio_le : ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ / ‖(1 : ℂ) - z‖ ≤ 3 / 2 := by
        rw [div_le_iff₀ hden_pos]
        have hsq :
            ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤
            (3 / 2 * ‖(1 : ℂ) - z‖) ^ 2 := by
          rw [mul_pow, hmod_sq γ, hmod_sq lam]
          have h1γ : 1 - γ = δ := by dsimp [γ, δ]; ring
          rw [h1γ]
          have hsin_sq : (2 * δ / Real.pi) ^ 2 < (Real.sin (θ / 2)) ^ 2 := by
            have hnn : 0 ≤ 2 * δ / Real.pi := by positivity
            rw [← sq_abs (Real.sin (θ / 2))]
            nlinarith [hsin_lb, abs_nonneg (Real.sin (θ / 2))]
          have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
          have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
          -- Show `δ² + 4 γ sin²(θ/2) ≤ (9/4) * (4 λ sin²(θ/2))`, using `δ² ≤ (π²/4) sin²(θ/2) ≤ (5/2) sin²(θ/2)`
          -- and `γ ≤ λ` with `γ ≥ 1/2` ⇒ `5/2 + 4 γ ≤ 9 λ` (since `4 γ ≤ 4 λ` and `5/2 ≤ 5/2 ≤ 5 λ` as `λ ≥ 1/2`)!
          have hδ_sq : δ ^ 2 ≤ (Real.pi ^ 2 / 4) * (Real.sin (θ / 2)) ^ 2 := by
            have hpi2 : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
            have h1 : 4 * δ ^ 2 / Real.pi ^ 2 < (Real.sin (θ / 2)) ^ 2 := by
              have : (2 * δ / Real.pi) ^ 2 = 4 * δ ^ 2 / Real.pi ^ 2 := by ring
              linarith
            have h2 := (div_lt_iff₀ hpi2).mp h1
            linarith
          have hδ_sq2 : δ ^ 2 ≤ (5 / 2 : ℝ) * (Real.sin (θ / 2)) ^ 2 := by
            nlinarith [sq_nonneg (Real.sin (θ / 2)), hpi_sq, hδ_sq]
          have hlam_ge_half : (1 / 2 : ℝ) ≤ lam := by linarith
          nlinarith [sq_nonneg (1 - lam), sq_nonneg (Real.sin (θ / 2)), hδ_sq2, hlam_gt, hlam_ge_half]
        nlinarith [norm_nonneg ((1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))), hden_pos]
      calc
        ‖∑ k : Fin T, z ^ (k : ℕ)‖ * ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖
          ≤ (2 / ‖(1 : ℂ) - z‖) * ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ :=
            mul_le_mul_of_nonneg_right hgeom_le (norm_nonneg _)
        _ = 2 * (‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ / ‖(1 : ℂ) - z‖) := by ring
        _ ≤ 2 * (3 / 2) := mul_le_mul_of_nonneg_left hratio_le (by norm_num)
        _ = 3 := by norm_num

/-- **Quadrant Inequality** (Theorem 4, Step 2):
If every `w j : ℂ` lies in the same closed right-half quadrant (`0 ≤ (w j).re` and either
`∀ j, 0 ≤ (w j).im` or `∀ j, (w j).im ≤ 0`), then `∑ j, ‖w j‖ ≤ √2 · ‖∑ j, w j‖`. -/
theorem quadrant_inequality_sum {ι : Type*} [Fintype ι] (w : ι → ℂ)
    (hre : ∀ j, 0 ≤ (w j).re)
    (him : (∀ j, 0 ≤ (w j).im) ∨ (∀ j, (w j).im ≤ 0)) :
    ∑ j : ι, ‖w j‖ ≤ Real.sqrt 2 * ‖∑ j : ι, w j‖ := by
  have h1 : ∀ j : ι, ‖w j‖ ≤ (w j).re + |(w j).im| := by
    intro j
    have hsq : ‖w j‖ ^ 2 ≤ ((w j).re + |(w j).im|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have habs : |(w j).im| ^ 2 = (w j).im * (w j).im := by rw [sq_abs, sq]
      nlinarith [hre j, abs_nonneg (w j).im, habs]
    nlinarith [norm_nonneg (w j), hre j, abs_nonneg (w j).im]
  have hsum_im : ∑ j : ι, |(w j).im| = |(∑ j : ι, w j).im| := by
    rw [Complex.im_sum]
    rcases him with hpos | hneg
    · simp_rw [abs_of_nonneg (hpos _)]
      rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hpos j)]
    · simp_rw [abs_of_nonpos (hneg _)]
      rw [Finset.sum_neg_distrib, abs_of_nonpos (Finset.sum_nonpos fun j _ => hneg j)]
  have hsum_re : ∑ j : ι, (w j).re = (∑ j : ι, w j).re := (Complex.re_sum _ _).symm
  have h2 : (∑ j : ι, w j).re + |(∑ j : ι, w j).im| ≤ Real.sqrt 2 * ‖∑ j : ι, w j‖ := by
    have hre_nn : 0 ≤ (∑ j : ι, w j).re := by
      rw [Complex.re_sum]; exact Finset.sum_nonneg fun j _ => hre j
    have hsq : ((∑ j : ι, w j).re + |(∑ j : ι, w j).im|) ^ 2 ≤ (Real.sqrt 2 * ‖∑ j : ι, w j‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
      have habs : |(∑ j : ι, w j).im| ^ 2 = (∑ j : ι, w j).im * (∑ j : ι, w j).im := by
        rw [sq_abs, sq]
      nlinarith [sq_nonneg ((∑ j : ι, w j).re - |(∑ j : ι, w j).im|), habs]
    have hprod_nn : 0 ≤ Real.sqrt 2 * ‖∑ j : ι, w j‖ :=
      mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (∑ j : ι, w j))
    nlinarith [hre_nn, abs_nonneg (∑ j : ι, w j).im, hprod_nn, hsq]
  calc
    ∑ j : ι, ‖w j‖ ≤ ∑ j : ι, ((w j).re + |(w j).im|) := Finset.sum_le_sum fun j _ => h1 j
    _ = (∑ j : ι, w j).re + |(∑ j : ι, w j).im| := by rw [Finset.sum_add_distrib, hsum_re, hsum_im]
    _ ≤ Real.sqrt 2 * ‖∑ j : ι, w j‖ := h2

/-- **Pointwise Stieltjes Envelope Domination** (Theorem 4, Step 2):
For any finite nonnegative completely monotone mixture `a_k = ∑_j c_j λ_j^k` (`c_j ≥ 0, λ_j ∈ [0,1]`),
its truncated symbol `A_T(e^{iθ})` is dominated pointwise by the clipped Stieltjes envelope
`F(e^{iθ}) = ∑_j c_j / (1 - min(λ_j, 1 - 1/T) e^{iθ})`:
`‖A_T(e^{iθ})‖ ≤ 3 √2 · ‖F(e^{iθ})‖`. -/
theorem stieltjes_envelope_domination {T M : ℕ} (hT : 2 ≤ T)
    (c lam : Fin M → ℝ) (hc : ∀ j, 0 ≤ c j) (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∀ j, lam j ≤ 1)
    {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    let γ : ℝ := 1 - 1 / (T : ℝ)
    let AT : ℂ := ∑ k : Fin T,
      ((∑ j : Fin M, c j * (lam j) ^ (k : ℕ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))
    let F : ℂ := ∑ j : Fin M, (c j : ℂ) / ((1 : ℂ) - ((min (lam j) γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    ‖AT‖ ≤ 3 * Real.sqrt 2 * ‖F‖ := by
  intro γ AT F
  have hγ_lt1 : γ < 1 := by
    have hpos : (0 : ℝ) < 1 / (T : ℝ) := by positivity
    dsimp [γ]; linarith
  have hγ_nn : 0 ≤ γ := by
    dsimp [γ]
    have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have : 1 / (T : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ (T : ℝ) := by linarith
      exact (div_le_one (by positivity)).mpr this
    linarith
  have hAT_swap : AT = ∑ j : Fin M, (c j : ℂ) *
      ∑ k : Fin T, ((lam j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k : ℕ) := by
    dsimp only [AT]
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [mul_pow, ← Complex.exp_natCast_mul]
    ring_nf
  let w : Fin M → ℂ := fun j =>
    (c j : ℂ) / ((1 : ℂ) - ((min (lam j) γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  have hden_pos : ∀ j : Fin M, 0 < ‖(1 : ℂ) - ((min (lam j) γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
    intro j
    have hmin_lt1 : min (lam j) γ < 1 := lt_of_le_of_lt (min_le_right _ _) hγ_lt1
    have hmin_nn : 0 ≤ min (lam j) γ := le_min (hlam0 j) hγ_nn
    have h2 : ‖((min (lam j) γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmin_nn, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hmin_lt1
    have hsub := norm_sub_norm_le (1 : ℂ) (((min (lam j) γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    rw [norm_one] at hsub
    linarith
  have hterm_le : ∀ j : Fin M,
      ‖(c j : ℂ) * ∑ k : Fin T, ((lam j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k : ℕ)‖ ≤
      3 * ‖w j‖ := by
    intro j
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc j)]
    have hker := stieltjes_kernel_bound hT (hlam0 j) (hlam1 j) hθ
    have hnorm_w : ‖w j‖ = c j / ‖(1 : ℂ) - ((min (lam j) γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
      dsimp [w]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hc j)]
    rw [hnorm_w, mul_div_assoc', le_div_iff₀ (hden_pos j)]
    have h1 := mul_le_mul_of_nonneg_left hker (hc j)
    linarith
  have hw_re : ∀ j : Fin M, 0 ≤ (w j).re := by
    intro j
    dsimp [w]
    rw [div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.inv_re]
    have hre : ((1 : ℂ) - ((min (lam j) γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re =
        1 - min (lam j) γ * Real.cos θ := by
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    rw [hre]
    have hmin_lt1 : min (lam j) γ < 1 := lt_of_le_of_lt (min_le_right _ _) hγ_lt1
    have hmin_nn : 0 ≤ min (lam j) γ := le_min (hlam0 j) hγ_nn
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hnum_nn : 0 ≤ 1 - min (lam j) γ * Real.cos θ := by nlinarith
    exact mul_nonneg (hc j) (div_nonneg hnum_nn (Complex.normSq_nonneg _))
  have hw_im_eq : ∀ j : Fin M,
      (w j).im = c j * (min (lam j) γ * Real.sin θ) /
        Complex.normSq ((1 : ℂ) - ((min (lam j) γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    intro j
    dsimp [w]
    rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.inv_im]
    have him : ((1 : ℂ) - ((min (lam j) γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im =
        -(min (lam j) γ * Real.sin θ) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [him]; ring
  have hw_im : (∀ j : Fin M, 0 ≤ (w j).im) ∨ (∀ j : Fin M, (w j).im ≤ 0) := by
    rcases le_or_gt 0 (Real.sin θ) with hpos | hneg
    · left; intro j; rw [hw_im_eq j]
      exact div_nonneg (mul_nonneg (hc j) (mul_nonneg (le_min (hlam0 j) hγ_nn) hpos))
        (Complex.normSq_nonneg _)
    · right; intro j; rw [hw_im_eq j]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hc j) (mul_nonpos_of_nonneg_of_nonpos (le_min (hlam0 j) hγ_nn) hneg.le))
        (Complex.normSq_nonneg _)
  have hquad := quadrant_inequality_sum w hw_re hw_im
  calc
    ‖AT‖ ≤ ∑ j : Fin M, ‖(c j : ℂ) * ∑ k : Fin T, ((lam j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k : ℕ)‖ := by
        rw [hAT_swap]; exact norm_sum_le _ _
    _ ≤ ∑ j : Fin M, 3 * ‖w j‖ := Finset.sum_le_sum fun j _ => hterm_le j
    _ = 3 * ∑ j : Fin M, ‖w j‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * (Real.sqrt 2 * ‖F‖) := mul_le_mul_of_nonneg_left hquad (by norm_num)
    _ = 3 * Real.sqrt 2 * ‖F‖ := by ring

/-- **Geometric-Dyadic Pole Discretization Error Bound** (Theorem 4, Step 4):
For an interval `(a, b] ⊆ (0, 1)` with `(1 - a) / (1 - b) ≤ √2`, midpoint pole
`λ_j = 1 - √((1 - a)(1 - b))`, any `λ ∈ [a, b]`, and any unit-circle point `‖z‖ = 1`:
`‖(1 - λ z)⁻¹ - (1 - λ_j z)⁻¹‖ ≤ (2^{1/4} - 1) / ‖1 - λ z‖`. -/
theorem dyadic_pole_error_bound {a b lam : ℝ} {z : ℂ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1)
    (hratio : (1 - a) / (1 - b) ≤ Real.sqrt 2)
    (hlam_lo : a ≤ lam) (hlam_hi : lam ≤ b) (hz : ‖z‖ = 1) :
    let lamJ : ℝ := 1 - Real.sqrt ((1 - a) * (1 - b))
    ‖((1 : ℂ) - (lam : ℂ) * z)⁻¹ - ((1 : ℂ) - (lamJ : ℂ) * z)⁻¹‖ ≤
      ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) / ‖(1 : ℂ) - (lam : ℂ) * z‖ := by
  intro lamJ
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have h1lam : 0 < 1 - lam := by linarith
  have h1lamJ : 0 < 1 - lamJ := by
    have : 1 - lamJ = Real.sqrt ((1 - a) * (1 - b)) := by dsimp [lamJ]; ring
    rw [this]; exact Real.sqrt_pos.mpr (mul_pos h1a h1b)
  have hlam_lt1 : lam < 1 := by linarith
  have hlamJ_lt1 : lamJ < 1 := by linarith
  have hlam_nn : 0 ≤ lam := by linarith
  have hlamJ_nn : 0 ≤ lamJ := by
    have hsq : Real.sqrt ((1 - a) * (1 - b)) ≤ 1 := by
      calc
        Real.sqrt ((1 - a) * (1 - b)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
    dsimp [lamJ]; linarith
  -- Denominators are nonzero and satisfy `1 - lamJ ≤ ‖1 - lamJ * z‖`.
  have hdenJ : 1 - lamJ ≤ ‖(1 : ℂ) - (lamJ : ℂ) * z‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) ((lamJ : ℂ) * z)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlamJ_nn, hz, mul_one] at h1
    exact h1
  have hden : 1 - lam ≤ ‖(1 : ℂ) - (lam : ℂ) * z‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) ((lam : ℂ) * z)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_nn, hz, mul_one] at h1
    exact h1
  have hdenJ_ne : (1 : ℂ) - (lamJ : ℂ) * z ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le h1lamJ hdenJ).ne'
  have hden_ne : (1 : ℂ) - (lam : ℂ) * z ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le h1lam hden).ne'
  -- Ratio bound: `2^{-1/4} ≤ (1 - lam) / (1 - lamJ) ≤ 2^{1/4}`.
  let r24 : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hr24_pos : 0 < r24 := by positivity
  have hr24_sq : r24 ^ 2 = Real.sqrt 2 := by
    dsimp [r24]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h1lamJ_eq : 1 - lamJ = Real.sqrt ((1 - a) * (1 - b)) := by dsimp [lamJ]; ring
  have hhi : (1 - lam) / (1 - lamJ) ≤ r24 := by
    rw [div_le_iff₀ h1lamJ]
    have hsq : (1 - lam) ^ 2 ≤ (r24 * (1 - lamJ)) ^ 2 := by
      rw [mul_pow, hr24_sq, h1lamJ_eq, Real.sq_sqrt (mul_pos h1a h1b).le]
      have h1 : 1 - lam ≤ 1 - a := by linarith
      have h2 : (1 - a) ≤ Real.sqrt 2 * (1 - b) := (div_le_iff₀ h1b).mp hratio
      have h3 : (1 - a) ^ 2 ≤ Real.sqrt 2 * ((1 - a) * (1 - b)) := by nlinarith
      nlinarith [sq_nonneg (1 - a), h1]
    nlinarith [h1lam, mul_pos hr24_pos h1lamJ]
  have hlo : r24⁻¹ ≤ (1 - lam) / (1 - lamJ) := by
    rw [le_div_iff₀ h1lamJ, inv_mul_le_iff₀ hr24_pos]
    have hsq : (1 - lamJ) ^ 2 ≤ (r24 * (1 - lam)) ^ 2 := by
      rw [mul_pow, hr24_sq, h1lamJ_eq, Real.sq_sqrt (mul_pos h1a h1b).le]
      have h1 : 1 - b ≤ 1 - lam := by linarith
      have h2 : 1 - a ≤ Real.sqrt 2 * (1 - b) := (div_le_iff₀ h1b).mp hratio
      have h3 : (1 - a) * (1 - b) ≤ Real.sqrt 2 * (1 - b) ^ 2 := by nlinarith
      have hsq1 : (1 - b) ^ 2 ≤ (1 - lam) ^ 2 := by nlinarith
      nlinarith [hsq1, Real.sqrt_nonneg 2]
    nlinarith [h1lamJ, mul_pos hr24_pos h1lam]
  -- Since `1 - 2^{-1/4} ≤ 2^{1/4} - 1`, `|lam - lamJ| / (1 - lamJ) ≤ 2^{1/4} - 1`.
  have hsym : 1 - r24⁻¹ ≤ r24 - 1 := by
    have h1 : 0 ≤ (r24 - 1) ^ 2 := sq_nonneg _
    have h2 : (r24 - 1) - (1 - r24⁻¹) = (r24 - 1) ^ 2 / r24 := by
      field_simp [hr24_pos.ne']
    have : 0 ≤ (r24 - 1) ^ 2 / r24 := div_nonneg h1 hr24_pos.le
    linarith
  have hdiff_ratio : |lam - lamJ| / (1 - lamJ) ≤ r24 - 1 := by
    have heq : |lam - lamJ| / (1 - lamJ) = |(1 - lam) / (1 - lamJ) - 1| := by
      rw [show (1 - lam) / (1 - lamJ) - 1 = (lamJ - lam) / (1 - lamJ) by field_simp [h1lamJ.ne']; ring]
      rw [abs_div, abs_of_pos h1lamJ, abs_sub_comm]
    rw [heq, abs_le]
    constructor <;> linarith
  -- Combine exact complex identity `(1 - λ z)⁻¹ - (1 - λ_j z)⁻¹ = (λ - λ_j) z / ((1 - λ z)(1 - λ_j z))`.
  have hident :
      ((1 : ℂ) - (lam : ℂ) * z)⁻¹ - ((1 : ℂ) - (lamJ : ℂ) * z)⁻¹ =
      (((lam : ℂ) - (lamJ : ℂ)) * z) / (((1 : ℂ) - (lam : ℂ) * z) * ((1 : ℂ) - (lamJ : ℂ) * z)) := by
    rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hden_ne hdenJ_ne]
    congr 1; ring
  rw [hident, norm_div, norm_mul, norm_mul, hz, mul_one,
      show (lam : ℂ) - (lamJ : ℂ) = ((lam - lamJ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  calc
    |lam - lamJ| / (‖(1 : ℂ) - (lam : ℂ) * z‖ * ‖(1 : ℂ) - (lamJ : ℂ) * z‖)
      = (|lam - lamJ| / ‖(1 : ℂ) - (lamJ : ℂ) * z‖) / ‖(1 : ℂ) - (lam : ℂ) * z‖ := by ring
    _ ≤ (|lam - lamJ| / (1 - lamJ)) / ‖(1 : ℂ) - (lam : ℂ) * z‖ := by
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
        exact div_le_div_of_nonneg_left (abs_nonneg _) h1lamJ hdenJ
    _ ≤ (r24 - 1) / ‖(1 : ℂ) - (lam : ℂ) * z‖ :=
        div_le_div_of_nonneg_right hdiff_ratio (norm_nonneg _)

/-- **Truncated-Symbol Parseval Helper**:
For any lower-triangular Toeplitz pair `L_T = lowerToeplitz T ℓ`, `R_T = lowerToeplitz T r`
whose degree-`(T - 1)` truncated Fourier polynomials satisfy `‖L_T(e^{iθ})‖² ≤ κ_up² M(θ)` and
`‖R_T(e^{iθ})‖² ≤ (C₀ / κ_lo)² M(θ)` for an integrable envelope `M : ℝ → ℝ` on `[0, 2π]`:
`ℰ_∞(L_T, R_T) ≤ C₀ · (κ_up / κ_lo) · (1 / (2π)) ∫_0^{2π} M(θ) dθ`.
(Note: This is a finite-polynomial Parseval helper, NOT Theorem 5 (`thm:spectral`), whose
real-coefficient analytic version operates on the holomorphic symbol `L(z)` and constructs
`R_T = L_T⁻¹ A_T` — see `theorem5_asymmetric_spectral_envelope` below.) -/
theorem costInf_le_of_truncated_symbol_bounds {T : ℕ}
    (ℓ r : ℕ → ℝ) (M : ℝ → ℝ) (hM_int : IntervalIntegrable M volume 0 (2 * Real.pi))
    {C₀ κ_lo κ_up : ℝ} (hC₀ : 0 ≤ C₀) (hκlo : 0 < κ_lo) (hκup : 0 ≤ κ_up)
    (hL_env : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖∑ k : Fin T, (ℓ (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))‖ ^ 2 ≤
        κ_up ^ 2 * M θ)
    (hR_env : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖∑ k : Fin T, (r (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))‖ ^ 2 ≤
        (C₀ / κ_lo) ^ 2 * M θ) :
    costInf (lowerToeplitz T ℓ) (lowerToeplitz T r) ≤
      C₀ * (κ_up / κ_lo) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), M θ) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Parseval identity for trigonometric polynomials.
  have hparseval : ∀ (a : ℕ → ℝ),
      ∑ k : Fin T, (a (k : ℕ)) ^ 2 =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ k : Fin T, (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))‖ ^ 2 := by
    intro a
    have hnorm_sq : ∀ θ : ℝ,
        ((‖∑ j : Fin T, (a (j : ℕ) : ℂ) * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin T, ∑ l : Fin T,
          ((a (j : ℕ) : ℂ) * (a (l : ℕ) : ℂ)) *
            Complex.exp (Complex.I * ((((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ)) =
          -Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ) := by
        simp [Complex.conj_I, map_natCast]
      rw [hconj]
      have hexp :
          Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ)) *
            Complex.exp (-Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * ((((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        (a (j : ℕ) : ℂ) * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ)) *
            ((a (l : ℕ) : ℂ) * Complex.exp (-Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ)))
          = ((a (j : ℕ) : ℂ) * (a (l : ℕ) : ℂ)) * (Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ))) := by ring
        _ = _ := by rw [hexp]
    have hc : ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ j : Fin T, (a (j : ℕ) : ℂ) * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi * ∑ j : Fin T, (a (j : ℕ)) ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [hnorm_sq]
      have hint : ∀ j l : Fin T,
          IntervalIntegrable (fun θ : ℝ => ((a (j : ℕ) : ℂ) * (a (l : ℕ) : ℂ)) *
            Complex.exp (Complex.I * ((((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)))
            volume 0 (2 * Real.pi) :=
        fun j l => Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral_finset_sum_complex _ _ fun j _ =>
        intervalIntegrable_finset_sum_complex _ _ fun l _ => hint j l]
      have hdiag :
          ∑ j : Fin T, (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ l : Fin T, ((a (j : ℕ) : ℂ) * (a (l : ℕ) : ℂ)) *
              Complex.exp (Complex.I * ((((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
          ∑ j : Fin T, (a (j : ℕ) : ℂ) ^ 2 * (2 * Real.pi : ℂ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral_finset_sum_complex _ _ fun l _ => hint j l, Finset.sum_eq_single j]
        · rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]; simp [sq]
        · intro l _ hlj
          rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
          have hne : ((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) ≠ 0 := by intro h; exact hlj (Fin.ext (by omega)).symm
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hdiag, ← Finset.sum_mul, mul_comm]; push_cast; rfl
    have hreal : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ j : Fin T, (a (j : ℕ) : ℂ) * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ))‖ ^ 2) =
        2 * Real.pi * ∑ j : Fin T, (a (j : ℕ)) ^ 2 := by exact_mod_cast hc
    rw [hreal]; field_simp [h2pi_pos.ne']
  -- Row/column norm bounds for lower-triangular Toeplitz matrices.
  have hL_row : (normTwoToInf (lowerToeplitz T ℓ)) ^ 2 ≤ ∑ k : Fin T, (ℓ (k : ℕ)) ^ 2 := by
    unfold normTwoToInf
    rw [Real.sq_sqrt (fold_max_nonneg _ _)]
    refine fold_max_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun i _ => ?_
    unfold rowNormSq lowerToeplitz
    have hle : ∑ j : Fin T, (if (j : ℕ) ≤ (i : ℕ) then ℓ ((i : ℕ) - (j : ℕ)) else 0) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) ≤ (i : ℕ)), (ℓ ((i : ℕ) - (j : ℕ))) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hle]
    let f : Fin T → Fin T := fun j => ⟨(i : ℕ) - (j : ℕ), by omega⟩
    have hf_inj : Set.InjOn f (Finset.univ.filter (fun j : Fin T => (j : ℕ) ≤ (i : ℕ)) : Set _) := by
      intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have hv := congrArg Fin.val h; dsimp [f] at hv
      exact Fin.ext (by omega)
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) ≤ (i : ℕ)), (ℓ ((i : ℕ) - (j : ℕ))) ^ 2
        = ∑ k ∈ Finset.image f (Finset.univ.filter (fun j : Fin T => (j : ℕ) ≤ (i : ℕ))), (ℓ (k : ℕ)) ^ 2 := by
            rw [Finset.sum_image hf_inj]
      _ ≤ ∑ k : Fin T, (ℓ (k : ℕ)) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hR_col : (normOneToTwo (lowerToeplitz T r)) ^ 2 ≤ ∑ k : Fin T, (r (k : ℕ)) ^ 2 := by
    unfold normOneToTwo
    rw [Real.sq_sqrt (fold_max_nonneg _ _)]
    refine fold_max_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun j _ => ?_
    unfold colNormSq lowerToeplitz
    have hle : ∑ i : Fin T, (if (j : ℕ) ≤ (i : ℕ) then r ((i : ℕ) - (j : ℕ)) else 0) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin T => (j : ℕ) ≤ (i : ℕ)), (r ((i : ℕ) - (j : ℕ))) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hle]
    let f : Fin T → Fin T := fun i => ⟨(i : ℕ) - (j : ℕ), by omega⟩
    have hf_inj : Set.InjOn f (Finset.univ.filter (fun i : Fin T => (j : ℕ) ≤ (i : ℕ)) : Set _) := by
      intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv := congrArg Fin.val h; dsimp [f] at hv
      exact Fin.ext (by omega)
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin T => (j : ℕ) ≤ (i : ℕ)), (r ((i : ℕ) - (j : ℕ))) ^ 2
        = ∑ k ∈ Finset.image f (Finset.univ.filter (fun i : Fin T => (j : ℕ) ≤ (i : ℕ))), (r (k : ℕ)) ^ 2 := by
            rw [Finset.sum_image hf_inj]
      _ ≤ ∑ k : Fin T, (r (k : ℕ)) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  let I_M : ℝ := (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), M θ
  have hL_sq : (normTwoToInf (lowerToeplitz T ℓ)) ^ 2 ≤ κ_up ^ 2 * I_M := by
    have h1 := intervalIntegral.integral_mono_on h2pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hM_int.const_mul (κ_up ^ 2)) hL_env
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 : ∑ k : Fin T, (ℓ (k : ℕ)) ^ 2 ≤ κ_up ^ 2 * I_M := by
      rw [hparseval ℓ]
      dsimp [I_M]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
      linarith
    linarith
  have hR_sq : (normOneToTwo (lowerToeplitz T r)) ^ 2 ≤ (C₀ / κ_lo) ^ 2 * I_M := by
    have h1 := intervalIntegral.integral_mono_on h2pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hM_int.const_mul ((C₀ / κ_lo) ^ 2)) hR_env
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 : ∑ k : Fin T, (r (k : ℕ)) ^ 2 ≤ (C₀ / κ_lo) ^ 2 * I_M := by
      rw [hparseval r]
      dsimp [I_M]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
      linarith
    linarith
  by_cases hκup0 : κ_up = 0
  · subst hκup0
    have hL0 : normTwoToInf (lowerToeplitz T ℓ) = 0 := by
      have : (normTwoToInf (lowerToeplitz T ℓ)) ^ 2 ≤ 0 := by simpa using hL_sq
      nlinarith [normTwoToInf_nonneg (lowerToeplitz T ℓ)]
    simp [costInf, hL0]
  · by_cases hC0 : C₀ = 0
    · subst hC0
      have hR0 : normOneToTwo (lowerToeplitz T r) = 0 := by
        have : (normOneToTwo (lowerToeplitz T r)) ^ 2 ≤ 0 := by simpa using hR_sq
        nlinarith [normOneToTwo_nonneg (lowerToeplitz T r)]
      simp [costInf, hR0]
    · have hIM_nn : 0 ≤ I_M := by
        have hpos : 0 < κ_up ^ 2 := sq_pos_of_pos (lt_of_le_of_ne hκup (Ne.symm hκup0))
        nlinarith [sq_nonneg (normTwoToInf (lowerToeplitz T ℓ)), hL_sq]
      have hprod_sq : (costInf (lowerToeplitz T ℓ) (lowerToeplitz T r)) ^ 2 ≤
          (C₀ * (κ_up / κ_lo) * I_M) ^ 2 := by
        unfold costInf
        rw [mul_pow]
        have h1 := mul_le_mul hL_sq hR_sq (sq_nonneg _) (mul_nonneg (sq_nonneg _) hIM_nn)
        have h2 : κ_up ^ 2 * I_M * ((C₀ / κ_lo) ^ 2 * I_M) = (C₀ * (κ_up / κ_lo) * I_M) ^ 2 := by ring
        linarith
      have hrhs_nn : 0 ≤ C₀ * (κ_up / κ_lo) * I_M :=
        mul_nonneg (mul_nonneg hC₀ (div_nonneg hκup hκlo.le)) hIM_nn
      nlinarith [costInf_nonneg (lowerToeplitz T ℓ) (lowerToeplitz T r), hrhs_nn, hprod_sq]

/-! #### Explicit `s`-Term BLT Filters (at most `s` active poles), Diagonal State-Space Realization, & Real-Coefficient Analytic Theorem 5 (`thm:spectral`) -/

/-- Impulse response (Taylor coefficients at `0`) of an `s`-term Buffered Linear Toeplitz (BLT)
filter `L(z) = c_∞ + ∑_{j=0}^{s-1} v_j / (1 - λ_j z)` (having at most `s` active poles, since
weights `v_j` may vanish or locations `λ_j` may repeat):
`ℓ_0 = c_∞ + ∑_j v_j`, and `ℓ_k = ∑_j v_j λ_j^k` for `k ≥ 1`. -/
def bltImpulse (c_inf : ℝ) {s : ℕ} (v lam : Fin s → ℝ) : ℕ → ℝ
  | 0 => c_inf + ∑ j : Fin s, v j
  | k + 1 => ∑ j : Fin s, v j * (lam j) ^ (k + 1)

/-- Complex transfer function (symbol) of an `s`-term BLT filter (at most `s` active poles):
`L(z) = c_∞ + ∑_{j=0}^{s-1} v_j / (1 - λ_j z)`. -/
noncomputable def bltSymbol (c_inf : ℝ) {s : ℕ} (v lam : Fin s → ℝ) (z : ℂ) : ℂ :=
  (c_inf : ℂ) + ∑ j : Fin s, (v j : ℂ) / ((1 : ℂ) - (lam j : ℂ) * z)

/-- Explicit diagonal causal MIMO state-space realization of dimension `s` (yielding
`minStateDim ≤ s`) for any `s`-term BLT filter `L_T = lowerToeplitz T (bltImpulse c_inf v lam)`:
state update `h_{t+1}[j] = λ_j h_t[j] + (v_j λ_j) u_t`, readout
`y_t = ∑_j h_t[j] + (c_∞ + ∑_j v_j) u_t`. -/
def blt_causalRealization (T : ℕ) (c_inf : ℝ) {s : ℕ} (v lam : Fin s → ℝ) :
    CausalRealization (lowerToeplitz T (bltImpulse c_inf v lam)) id id s := by
  let dim : Fin (T + 1) → ℕ := fun k => if (k : ℕ) = 0 ∨ (k : ℕ) = T then 0 else s
  have hdim_mid : ∀ (k : ℕ) (hk : k ≤ T), 0 < k → k < T → dim ⟨k, Nat.lt_succ_of_le hk⟩ = s := by
    intro k hk h0 hT
    simp [dim, Nat.ne_of_gt h0, Nat.ne_of_lt hT]
  let F : ∀ t : Fin T, Matrix (Fin (dim t.succ)) (Fin (dim t.castSucc)) ℝ := fun t j₁ j₂ =>
    if h1 : dim t.succ = s then
      if h2 : dim t.castSucc = s then
        if (j₁ : ℕ) = (j₂ : ℕ) then lam ⟨j₁.1, h1 ▸ j₁.isLt⟩ else 0
      else 0
    else 0
  let G : ∀ t : Fin T, Matrix (Fin (dim t.succ)) {c : Fin T // id c = t} ℝ := fun t j _ =>
    if h1 : dim t.succ = s then v ⟨j.1, h1 ▸ j.isLt⟩ * lam ⟨j.1, h1 ▸ j.isLt⟩ else 0
  let H : ∀ t : Fin T, Matrix {r : Fin T // id r = t} (Fin (dim t.castSucc)) ℝ := fun _ _ _ => 1
  let D : ∀ t : Fin T, Matrix {r : Fin T // id r = t} {c : Fin T // id c = t} ℝ :=
    fun _ _ _ => bltImpulse c_inf v lam 0
  -- State invariant: for `0 < k < T`, `h_k[j] = ∑_{i < k} v_j λ_j^{k - i} u_i`.
  have hinv : ∀ (u : Fin T → ℝ) (k : ℕ) (hk : k ≤ T) (h0 : 0 < k) (hT : k < T)
      (j : Fin (dim ⟨k, Nat.lt_succ_of_le hk⟩)),
      stateRecursion dim id F G u k hk j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin T => (i : ℕ) < k),
          v ⟨j.1, (hdim_mid k hk h0 hT) ▸ j.isLt⟩ *
            (lam ⟨j.1, (hdim_mid k hk h0 hT) ▸ j.isLt⟩) ^ (k - (i : ℕ)) * u i := by
    intro u k
    induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro hk _ hT j
      have hds : dim ⟨k + 1, Nat.lt_succ_of_le hk⟩ = s := hdim_mid (k + 1) hk (Nat.succ_pos k) hT
      let jS : Fin s := ⟨j.1, hds ▸ j.isLt⟩
      simp only [stateRecursion, Pi.add_apply, Matrix.mulVec, dotProduct]
      -- Evaluate the `G` term at step `k`: single column `⟨k, hk⟩` gives `v jS * lam jS * u ⟨k, hk⟩`.
      have hG_term :
          ∑ c : {c : Fin T // id c = ⟨k, hk⟩}, G ⟨k, hk⟩ j c * u c.1 =
          v jS * lam jS * u ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single (⟨⟨k, hk⟩, rfl⟩ : {c : Fin T // id c = ⟨k, hk⟩})]
        · simp [G, hds, jS]
        · intro c _ hc; exact absurd (Subtype.ext c.2) hc
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hG_term]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · -- `k = 0`: `dim 0 = 0`, so `F`-sum is empty and `filter (· < 1) = {⟨0, hk⟩}`.
        have hF0 : ∑ j₂ : Fin (dim (⟨0, hk⟩ : Fin T).castSucc),
            F ⟨0, hk⟩ j j₂ * stateRecursion dim id F G u 0 (Nat.le_of_succ_le hk) j₂ = 0 := by
          have hd0 : dim (⟨0, hk⟩ : Fin T).castSucc = 0 := by simp [dim]
          refine Finset.sum_eq_zero fun j₂ _ => ?_
          exact absurd j₂.isLt (by omega)
        rw [hF0, zero_add]
        have hfilt : Finset.univ.filter (fun i : Fin T => (i : ℕ) < 1) = {⟨0, hk⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]; simp [jS]
      · -- `0 < k < T`: `dim k = s`, so `F` scales each coordinate by `lam jS`.
        have hdk : dim (⟨k, hk⟩ : Fin T).castSucc = s := hdim_mid k (Nat.le_of_succ_le hk) hk_pos (by omega)
        have hdk' : dim ⟨k, by omega⟩ = s := hdk
        let jPrev : Fin (dim (⟨k, hk⟩ : Fin T).castSucc) := ⟨j.1, hdk.symm ▸ jS.isLt⟩
        have hF_term :
            ∑ j₂ : Fin (dim (⟨k, hk⟩ : Fin T).castSucc),
              F ⟨k, hk⟩ j j₂ * stateRecursion dim id F G u k (Nat.le_of_succ_le hk) j₂ =
            lam jS * stateRecursion dim id F G u k (Nat.le_of_succ_le hk) jPrev := by
          rw [Finset.sum_eq_single jPrev]
          · simp [F, hds, hdk', jPrev, jS]
          · intro j₂ _ hj₂
            have hne : (j : ℕ) ≠ (j₂ : ℕ) := fun h => hj₂ (Fin.ext h.symm)
            simp [F, hds, hdk', hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hF_term, ih (Nat.le_of_succ_le hk) hk_pos (by omega) jPrev, Finset.mul_sum]
        have hfilt :
            Finset.univ.filter (fun i : Fin T => (i : ℕ) < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin T => (i : ℕ) < k)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨k, hk⟩ : Fin T) ∉ Finset.univ.filter (fun i : Fin T => (i : ℕ) < k) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem, add_comm]
        congr 1
        · simp [jS]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hik : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
          have hexp : k + 1 - (i : ℕ) = (k - (i : ℕ)) + 1 := by omega
          rw [hexp, pow_succ]
          dsimp [jPrev, jS]; ring
  refine {
    dim := dim
    dim_zero := by simp [dim]
    dim_last := by simp [dim]
    dim_le := fun k => by dsimp [dim]; split_ifs <;> omega
    F := F
    G := G
    H := H
    D := D
    eval_eq := ?_
  }
  intro u r
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, H, D, one_mul, id_eq]
  -- Evaluate the `D` term: single element `⟨r, rfl⟩` gives `bltImpulse 0 * u r`.
  have hD_term : ∑ c : {c : Fin T // id c = r}, bltImpulse c_inf v lam 0 * u c.1 =
      bltImpulse c_inf v lam 0 * u r := by
    rw [Finset.sum_eq_single (⟨r, rfl⟩ : {c : Fin T // id c = r})]
    · intro c _ hc; exact absurd (Subtype.ext c.2) hc
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  change ∑ c : Fin T, lowerToeplitz T (bltImpulse c_inf v lam) r c * u c =
    (∑ j : Fin (dim r.castSucc), stateRecursion dim id F G u (r : ℕ) (Nat.le_of_lt r.isLt) j) +
    ∑ c : {c : Fin T // id c = r}, bltImpulse c_inf v lam 0 * u c.1
  rw [hD_term]
  -- Expand `(lowerToeplitz T ℓ *ᵥ u) r` into strictly past terms `i < r` plus diagonal `i = r`.
  have hlhs_split :
      ∑ c : Fin T, lowerToeplitz T (bltImpulse c_inf v lam) r c * u c =
      (∑ i ∈ Finset.univ.filter (fun i : Fin T => (i : ℕ) < (r : ℕ)),
        bltImpulse c_inf v lam ((r : ℕ) - (i : ℕ)) * u i) +
      bltImpulse c_inf v lam 0 * u r := by
    let Sle := Finset.univ.filter (fun i : Fin T => (i : ℕ) ≤ (r : ℕ))
    let Slt := Finset.univ.filter (fun i : Fin T => (i : ℕ) < (r : ℕ))
    have h1 : ∑ c : Fin T, lowerToeplitz T (bltImpulse c_inf v lam) r c * u c =
        ∑ c ∈ Sle, bltImpulse c_inf v lam ((r : ℕ) - (c : ℕ)) * u c := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => by unfold lowerToeplitz; split_ifs <;> simp
    have h2 : Sle = insert r Slt := by
      ext c; simp only [Sle, Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : r ∉ Slt := by simp [Slt]
    rw [h1, h2, Finset.sum_insert hnot, Nat.sub_self, add_comm]
  rw [hlhs_split]
  congr 1
  rcases Nat.eq_zero_or_pos (r : ℕ) with hr0 | hr_pos
  · have hS0 : Finset.univ.filter (fun i : Fin T => (i : ℕ) < (r : ℕ)) = ∅ := by
      ext i; simp [hr0]
    have hd0 : dim r.castSucc = 0 := by
      change (if (r.castSucc : ℕ) = 0 ∨ (r.castSucc : ℕ) = T then 0 else s) = 0
      split_ifs with h
      · rfl
      · exact absurd (Or.inl (by simp [hr0])) h
    rw [hS0, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
  · have hdr : dim r.castSucc = s := hdim_mid (r : ℕ) (Nat.le_of_lt r.isLt) hr_pos r.isLt
    have hsum_j :
        ∑ j : Fin (dim r.castSucc), stateRecursion dim id F G u (r : ℕ) (Nat.le_of_lt r.isLt) j =
        ∑ j : Fin s, ∑ i ∈ Finset.univ.filter (fun i : Fin T => (i : ℕ) < (r : ℕ)),
          v j * (lam j) ^ ((r : ℕ) - (i : ℕ)) * u i := by
      symm
      refine Finset.sum_bij (fun (j : Fin s) _ => (⟨j.1, hdr.symm ▸ j.isLt⟩ : Fin (dim r.castSucc)))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, hdr ▸ j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by simpa using (hinv u (r : ℕ) (Nat.le_of_lt r.isLt) hr_pos r.isLt ⟨j.1, hdr.symm ▸ j.isLt⟩).symm)
    rw [hsum_j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hir : (i : ℕ) < (r : ℕ) := (Finset.mem_filter.mp hi).2
    obtain ⟨d, hd⟩ : ∃ d, (r : ℕ) - (i : ℕ) = d + 1 := ⟨(r : ℕ) - (i : ℕ) - 1, by omega⟩
    rw [hd, bltImpulse, Finset.sum_mul]

/-- Any `s`-pole BLT filter `L_T = lowerToeplitz T (bltImpulse c_inf v lam)` is causal and
satisfies `s(L_T) = qrank(L_T) ≤ s`. -/
theorem blt_minStateDim_le (T : ℕ) (c_inf : ℝ) {s : ℕ} (v lam : Fin s → ℝ) :
    let L_T := lowerToeplitz T (bltImpulse c_inf v lam)
    IsCausal L_T id id ∧ minStateDim L_T id id ≤ s ∧ qrank L_T id id ≤ s := by
  intro L_T
  have hcausal : IsCausal L_T id id := by
    intro i j hij
    simp only [L_T, lowerToeplitz]
    have hnot : ¬ (j : ℕ) ≤ (i : ℕ) := not_le.mpr hij
    simp [hnot]
  have hreal : Nonempty (CausalRealization L_T id id s) := ⟨blt_causalRealization T c_inf v lam⟩
  have hq : qrank L_T id id ≤ s := theorem1_lower_bound (blt_causalRealization T c_inf v lam)
  refine ⟨hcausal, ?_, hq⟩
  rw [theorem1_minimal_realization hcausal]
  exact hq

/-- Power series expansion of an `s`-pole BLT symbol `L(z) = c_∞ + ∑_j v_j / (1 - λ_j z)`
on the closed unit disk (whenever `|λ_j| < 1` for all `j`). -/
lemma bltSymbol_hasSum_and_summable (c_inf : ℝ) {s : ℕ} (v lam : Fin s → ℝ)
    (hlam : ∀ j : Fin s, |lam j| < 1) :
    Summable (fun n : ℕ => ‖(bltImpulse c_inf v lam n : ℂ)‖) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 →
      HasSum (fun n : ℕ => (bltImpulse c_inf v lam n : ℂ) * z ^ n) (bltSymbol c_inf v lam z) := by
  have hgeom_sum : ∀ j : Fin s, Summable (fun n : ℕ => |v j| * |lam j| ^ n) := fun j =>
    (summable_geometric_of_lt_one (abs_nonneg _) (hlam j)).mul_left |v j|
  have hsumm : Summable (fun n : ℕ => ‖(bltImpulse c_inf v lam n : ℂ)‖) := by
    have hdom : Summable (fun n : ℕ => (if n = 0 then |c_inf| else 0) + ∑ j : Fin s, |v j| * |lam j| ^ n) :=
      (summable_of_ne_finset_zero (s := {0}) (fun n hn => by
        have hne : n ≠ 0 := fun h => hn (Finset.mem_singleton.mpr h)
        simp [hne])).add
        (summable_sum fun j _ => hgeom_sum j)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
    rw [Complex.norm_real, Real.norm_eq_abs]
    cases n with
    | zero =>
      simp only [bltImpulse, ↓reduceIte, pow_zero, mul_one]
      calc
        |c_inf + ∑ j : Fin s, v j| ≤ |c_inf| + |∑ j : Fin s, v j| := abs_add_le _ _
        _ ≤ |c_inf| + ∑ j : Fin s, |v j| := add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
    | succ n =>
      simp only [bltImpulse, Nat.succ_ne_zero, ↓reduceIte, zero_add]
      calc
        |∑ j : Fin s, v j * (lam j) ^ (n + 1)| ≤ ∑ j : Fin s, |v j * (lam j) ^ (n + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin s, |v j| * |lam j| ^ (n + 1) := by
          refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_pow]
  refine ⟨hsumm, fun z hz => ?_⟩
  have hterm : ∀ j : Fin s, HasSum (fun n : ℕ => (v j : ℂ) * ((lam j : ℂ) * z) ^ n)
      ((v j : ℂ) / ((1 : ℂ) - (lam j : ℂ) * z)) := by
    intro j
    have hnorm : ‖(lam j : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |lam j| * ‖z‖ ≤ |lam j| * 1 := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
        _ = |lam j| := mul_one _
        _ < 1 := hlam j
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hnorm).mul_left (v j : ℂ)
  have hsum_j : HasSum (fun n : ℕ => ∑ j : Fin s, (v j : ℂ) * ((lam j : ℂ) * z) ^ n)
      (∑ j : Fin s, (v j : ℂ) / ((1 : ℂ) - (lam j : ℂ) * z)) :=
    hasSum_sum fun j _ => hterm j
  have hc0 : HasSum (fun n : ℕ => if n = 0 then (c_inf : ℂ) else 0) (c_inf : ℂ) :=
    hasSum_ite_eq 0 (c_inf : ℂ)
  have hadd := hc0.add hsum_j
  convert hadd using 1
  · funext n
    cases n with
    | zero =>
      simp [bltImpulse]
    | succ n =>
      simp only [bltImpulse, Nat.succ_ne_zero, ↓reduceIte, zero_add, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
  · rfl

/-- Positive-pole BLT filters (`c_∞ > 0`, `v_j ≥ 0`, `λ_j ∈ [0, 1)`) are holomorphic on a closed
disk `closedBall 0 ρ` (`ρ > 1`) and strictly minimum-phase (`Re L(z) ≥ c_∞ > 0` on `‖z‖ ≤ 1`). -/
lemma bltSymbol_holomorphic_and_minPhase {c_inf : ℝ} (hc : 0 < c_inf)
    {s : ℕ} (v lam : Fin s → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hlam0 : ∀ j, 0 ≤ lam j) {γ : ℝ} (hγ : γ < 1) (hlam_le : ∀ j, lam j ≤ γ) :
    (∃ ρ : ℝ, 1 < ρ ∧ DifferentiableOn ℂ (bltSymbol c_inf v lam) (Metric.closedBall 0 ρ)) ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1, c_inf ≤ (bltSymbol c_inf v lam z).re ∧ bltSymbol c_inf v lam z ≠ 0) := by
  let γ' : ℝ := max 0 γ
  have hγ'0 : 0 ≤ γ' := le_max_left _ _
  have hγ'1 : γ' < 1 := max_lt zero_lt_one hγ
  let ρ0 : ℝ := 1 + (1 - γ') / 2
  have hρ0_gt : 1 < ρ0 := by dsimp [ρ0]; linarith
  have hγ'ρ : γ' * ρ0 < 1 := by
    dsimp [ρ0]
    nlinarith [sq_nonneg (1 - γ')]
  have hdiff : DifferentiableOn ℂ (bltSymbol c_inf v lam) (Metric.closedBall 0 ρ0) := by
    unfold bltSymbol
    refine (differentiableOn_const _).add ?_
    refine DifferentiableOn.fun_sum fun j _ => ?_
    refine (differentiableOn_const _).div ?_ fun z hz => ?_
    · exact (differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)
    · have hz_le : ‖z‖ ≤ ρ0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hprod : ‖(lam j : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam0 j)]
        have hlj : lam j ≤ γ' := (hlam_le j).trans (le_max_right _ _)
        calc
          lam j * ‖z‖ ≤ γ' * ρ0 := mul_le_mul hlj hz_le (norm_nonneg z) hγ'0
          _ < 1 := hγ'ρ
      intro h0
      have heq : (lam j : ℂ) * z = 1 := sub_eq_zero.mp h0 |>.symm
      rw [heq, norm_one] at hprod
      exact lt_irrefl 1 hprod
  refine ⟨⟨ρ0, hρ0_gt, hdiff⟩, fun z hz => ?_⟩
  have hz_le : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hre_ge : c_inf ≤ (bltSymbol c_inf v lam z).re := by
    unfold bltSymbol
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_sum]
    have hsum_nn : 0 ≤ ∑ j : Fin s, ((v j : ℂ) / ((1 : ℂ) - (lam j : ℂ) * z)).re := by
      refine Finset.sum_nonneg fun j _ => ?_
      rw [div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.inv_re]
      have hlj : lam j < 1 := lt_of_le_of_lt (hlam_le j) hγ
      have hre_z : z.re ≤ 1 := (Complex.re_le_norm z).trans hz_le
      have hnum : 0 ≤ ((1 : ℂ) - (lam j : ℂ) * z).re := by
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith [hlam0 j]
      exact mul_nonneg (hv j) (div_nonneg hnum (Complex.normSq_nonneg _))
    linarith
  refine ⟨hre_ge, fun h0 => ?_⟩
  rw [h0, Complex.zero_re] at hre_ge
  linarith

/-- **Bessel's Inequality for Absolutely Convergent Power Series on the Unit Circle**:
If `∑ ‖c_n‖ < ∞` and `f(e^{iθ}) = ∑' n, c_n e^{i n θ}` for all `θ : ℝ`, then
`∑_{k=0}^{T-1} ‖c_k‖² ≤ (1 / (2π)) ∫_0^{2π} ‖f(e^{iθ})‖² dθ`. -/
lemma bessel_ineq_absConv_powerSeries {T : ℕ} (c : ℕ → ℂ) (f : ℝ → ℂ)
    (hsumm : Summable (fun n : ℕ => ‖c n‖))
    (hsum : ∀ θ : ℝ, HasSum (fun n : ℕ => c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) (f θ)) :
    Continuous f ∧
    (∀ k : ℕ, (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) =
      c k * (2 * Real.pi : ℂ)) ∧
    ∑ k : Fin T, ‖c (k : ℕ)‖ ^ 2 ≤
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hexp_norm : ∀ (n : ℕ) (θ : ℝ), ‖Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
    intro n θ
    rw [show Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hcont : Continuous f := by
    have heq : f = fun θ : ℝ => ∑' n : ℕ, c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) :=
      funext fun θ => (hsum θ).tsum_eq.symm
    rw [heq]
    refine continuous_tsum (fun n => by fun_prop) hsumm fun n θ => ?_
    rw [norm_mul, hexp_norm, mul_one]
  -- Fourier coefficient extraction via `MeasureTheory.integral_tsum` on `Ioc 0 (2π)`.
  have hfcoeff : ∀ k : ℕ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) =
        c k * (2 * Real.pi : ℂ) := by
    intro k
    have hpt : ∀ θ : ℝ,
        f θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
        ∑' n : ℕ, c n * Complex.exp (Complex.I * (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      have h1 := (hsum θ).mul_right (Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)))
      rw [← h1.tsum_eq]
      refine tsum_congr fun n => ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_of_le h2pi_pos.le]
    let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable
        (fun θ : ℝ => c n * Complex.exp (Complex.I * (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ))) μ :=
      fun n => (by fun_prop : Continuous _).aestronglyMeasurable
    have hfin : (∑' n : ℕ, ∫⁻ θ : ℝ, ‖c n * Complex.exp (Complex.I * (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ))‖ₑ ∂μ) ≠ ⊤ := by
      have hterm : ∀ n : ℕ,
          (∫⁻ θ : ℝ, ‖c n * Complex.exp (Complex.I * (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ))‖ₑ ∂μ) =
          ENNReal.ofReal (‖c n‖ * (2 * Real.pi)) := by
        intro n
        have hnorm : ∀ θ : ℝ,
            ‖c n * Complex.exp (Complex.I * (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ))‖ₑ =
            ENNReal.ofReal ‖c n‖ := by
          intro θ
          rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_mul,
              show Complex.I * (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
                ((((((n : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        simp_rw [hnorm, lintegral_const]
        have hvol : μ Set.univ = ENNReal.ofReal (2 * Real.pi) := by
          simp [μ, Real.volume_Ioc]
        rw [hvol, ← ENNReal.ofReal_mul (norm_nonneg _)]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (norm_nonneg _) h2pi_pos.le)
            (hsumm.mul_right (2 * Real.pi))]
      exact ENNReal.ofReal_ne_top
    rw [MeasureTheory.integral_tsum hmeas hfin]
    have hterm_int : ∀ n : ℕ,
        (∫ θ : ℝ, c n * Complex.exp (Complex.I * (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) ∂μ) =
        if n = k then c k * (2 * Real.pi : ℂ) else 0 := by
      intro n
      rw [← intervalIntegral.integral_of_le h2pi_pos.le, intervalIntegral.integral_const_mul,
          integral_exp_int_mul_I ((n : ℤ) - (k : ℤ))]
      by_cases hnk : n = k
      · subst hnk; simp
      · have hne : (n : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp [hnk, hne]
    simp_rw [hterm_int]
    rw [tsum_ite_eq]
  -- Bessel's inequality: integrate `0 ≤ ‖f θ - P θ‖²` over `[0, 2π]`.
  let P : ℝ → ℂ := fun θ => ∑ k : Fin T, c (k : ℕ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))
  have hP_cont : Continuous P := by fun_prop
  have hexpand : ∀ θ : ℝ,
      ‖f θ - P θ‖ ^ 2 = ‖f θ‖ ^ 2 - 2 * (f θ * starRingEnd ℂ (P θ)).re + ‖P θ‖ ^ 2 := by
    intro θ
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
    ring
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ - P θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg h2pi_pos.le fun θ _ => sq_nonneg _
  have hP_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P θ‖ ^ 2) =
      2 * Real.pi * ∑ k : Fin T, ‖c (k : ℕ)‖ ^ 2 := by
    have hnorm_sq : ∀ θ : ℝ,
        ((‖P θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin T, ∑ l : Fin T,
          (c (j : ℕ) * starRingEnd ℂ (c (l : ℕ))) *
            Complex.exp (Complex.I * ((((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ)) =
          -Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ) := by
        simp [Complex.conj_I, map_natCast]
      rw [hconj]
      have hexp :
          Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ)) *
            Complex.exp (-Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * ((((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        c (j : ℕ) * Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ)) *
            (starRingEnd ℂ (c (l : ℕ)) * Complex.exp (-Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ)))
          = (c (j : ℕ) * starRingEnd ℂ (c (l : ℕ))) *
              (Complex.exp (Complex.I * ((j : ℕ) : ℂ) * (θ : ℂ)) *
                Complex.exp (-Complex.I * ((l : ℕ) : ℂ) * (θ : ℂ))) := by ring
        _ = _ := by rw [hexp]
    have hc : ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P θ‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi * ∑ j : Fin T, ‖c (j : ℕ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [hnorm_sq]
      have hint : ∀ j l : Fin T,
          IntervalIntegrable (fun θ : ℝ => (c (j : ℕ) * starRingEnd ℂ (c (l : ℕ))) *
            Complex.exp (Complex.I * ((((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)))
            volume 0 (2 * Real.pi) :=
        fun j l => Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral_finset_sum_complex _ _ fun j _ =>
        intervalIntegrable_finset_sum_complex _ _ fun l _ => hint j l]
      have hdiag :
          ∑ j : Fin T, (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ l : Fin T, (c (j : ℕ) * starRingEnd ℂ (c (l : ℕ))) *
              Complex.exp (Complex.I * ((((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
          ∑ j : Fin T, ((‖c (j : ℕ)‖ ^ 2 : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral_finset_sum_complex _ _ fun l _ => hint j l, Finset.sum_eq_single j]
        · rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
          simp [Complex.mul_conj', Complex.ofReal_pow]
        · intro l _ hlj
          rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
          have hne : ((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) ≠ 0 := by intro h; exact hlj (Fin.ext (by omega)).symm
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hdiag, ← Finset.sum_mul, mul_comm]; push_cast; rfl
    exact_mod_cast hc
  have hcross_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ * starRingEnd ℂ (P θ)).re) =
      2 * Real.pi * ∑ k : Fin T, ‖c (k : ℕ)‖ ^ 2 := by
    have hcomplex :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * starRingEnd ℂ (P θ)) =
        ((2 * Real.pi * ∑ k : Fin T, ‖c (k : ℕ)‖ ^ 2 : ℝ) : ℂ) := by
      have hexp : ∀ θ : ℝ, f θ * starRingEnd ℂ (P θ) =
          ∑ k : Fin T, starRingEnd ℂ (c (k : ℕ)) *
            (f θ * Complex.exp (-Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))) := by
        intro θ
        simp only [P, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, ← Complex.exp_conj]
        have hconj : starRingEnd ℂ (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ)) =
            -Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ) := by simp [Complex.conj_I, map_natCast]
        rw [hconj]; ring
      simp_rw [hexp]
      rw [intervalIntegral_finset_sum_complex _ _ fun k _ =>
        Continuous.intervalIntegrable (by fun_prop) _ _]
      calc
        ∑ k : Fin T, ∫ θ in (0 : ℝ)..(2 * Real.pi),
            starRingEnd ℂ (c (k : ℕ)) * (f θ * Complex.exp (-Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ)))
          = ∑ k : Fin T, starRingEnd ℂ (c (k : ℕ)) * (c (k : ℕ) * (2 * Real.pi : ℂ)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [intervalIntegral.integral_const_mul, hfcoeff k]
        _ = ∑ k : Fin T, ((‖c (k : ℕ)‖ ^ 2 : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj', Complex.ofReal_pow]
        _ = ((2 * Real.pi * ∑ k : Fin T, ‖c (k : ℕ)‖ ^ 2 : ℝ) : ℂ) := by
              rw [← Finset.sum_mul, mul_comm]; push_cast; rfl
    have hre_comm :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ * starRingEnd ℂ (P θ)).re) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * starRingEnd ℂ (P θ)).re :=
      Complex.reCLM.intervalIntegral_comp_comm (f := fun θ : ℝ => f θ * starRingEnd ℂ (P θ))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hre_comm, hcomplex, Complex.ofReal_re]
  have hint1 : IntervalIntegrable (fun θ : ℝ => ‖f θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ => 2 * (f θ * starRingEnd ℂ (P θ)).re) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint3 : IntervalIntegrable (fun θ : ℝ => ‖P θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [hexpand] at hnn
  rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, hcross_int, hP_int] at hnn
  refine ⟨hcont, hfcoeff, ?_⟩
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h2pi_pos]
  linarith

/-- Any function `f : ℂ → ℂ` holomorphic on a closed ball `Metric.closedBall 0 ρ` with `1 < ρ`
admits a power series `c : ℕ → ℂ` with `∑ ‖c_n‖ < ∞` and `f(z) = ∑' n, c_n z^n` on `‖z‖ ≤ 1`. -/
lemma holomorphic_closedBall_powerSeries {f : ℂ → ℂ} {ρ : ℝ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 ρ)) :
    ∃ c : ℕ → ℂ, Summable (fun n : ℕ => ‖c n‖) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun n : ℕ => c n * z ^ n) (f z) := by
  let R : ℝ≥0 := ⟨ρ, by linarith⟩
  have hR_pos : (0 : ℝ≥0) < R := by exact_mod_cast (by linarith : (0 : ℝ) < ρ)
  have hfps : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 R) 0 R :=
    hf.hasFPowerSeriesOnBall hR_pos
  let c : ℕ → ℂ := fun n => cauchyPowerSeries f 0 R n (fun _ => 1)
  have hterm : ∀ (n : ℕ) (z : ℂ), cauchyPowerSeries f 0 R n (fun _ => z) = c n * z ^ n := by
    intro n z
    have h1 := (cauchyPowerSeries f 0 R n).map_smul_univ (fun _ : Fin n => z) (fun _ : Fin n => (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    rw [h1, mul_comm]
  have h1_mem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (cauchyPowerSeries f 0 R).radius := by
    have h1R : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
      simp only [Metric.mem_eball, edist_zero_right, eNorm_one]
      have : (1 : ℝ≥0∞) < (R : ℝ≥0∞) := by exact_mod_cast hρ
      exact this
    exact Metric.eball_subset_eball hfps.r_le h1R
  have hsumm : Summable (fun n : ℕ => ‖c n‖) := by
    simpa [c] using (cauchyPowerSeries f 0 R).summable_norm_apply h1_mem
  refine ⟨c, hsumm, fun z hz => ?_⟩
  have hz_mem : z ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    simp only [Metric.mem_eball, edist_zero_right]
    have hle1 : ‖z‖ₑ ≤ 1 := by
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_one.mpr hz
    have h1R : (1 : ℝ≥0∞) < (R : ℝ≥0∞) := by exact_mod_cast hρ
    exact lt_of_le_of_lt hle1 h1R
  have hhas := hfps.hasSum hz_mem
  simp only [zero_add] at hhas
  simpa [hterm] using hhas

/-- **Theorem 5 (`thm:spectral` — Real-Coefficient Analytic Asymmetric Spectral Envelope Principle)**:
Let `A_T = lowerToeplitz T a` have finite workload symbol `A_T(z) = ∑_{k < T} a_k z^k`. Suppose:
* `M : ℝ → ℝ` is integrable on `[0, 2π]` with `C₀ ≥ 0`, `κ_lo > 0`, `κ_up ≥ 0`;
* `L : ℂ → ℂ` is holomorphic on `Metric.closedBall 0 ρ` (`1 < ρ`), minimum-phase
  (`∀ z ∈ Metric.closedBall 0 1, L z ≠ 0`), and has real Taylor coefficients `ℓ : ℕ → ℝ`
  (`∀ z, ‖z‖ ≤ 1 → HasSum (fun n => (ℓ n : ℂ) * z ^ n) (L z)` with `Summable (fun n => ‖(ℓ n : ℂ)‖)`);
* On the unit circle `θ ∈ [0, 2π]`:
  `‖A_T(e^{iθ})‖ ≤ C₀ · M(θ)` and `κ_lo · √(M(θ)) ≤ ‖L(e^{iθ})‖ ≤ κ_up · √(M(θ))` (with `0 ≤ M(θ)`).

Then there exists a real sequence `r : ℕ → ℝ` (the Taylor coefficients of `A_T(z) / L(z)`) such that
`L_T := lowerToeplitz T ℓ` and `R_T := lowerToeplitz T r` form an exact real causal factorization
`L_T * R_T = A_T` (with `L_T` invertible and `R_T = L_T⁻¹ A_T`) satisfying:
`ℰ_∞(L_T, R_T) ≤ C₀ · (κ_up / κ_lo) · ((1 / (2π)) ∫_0^{2π} M(θ) dθ)`.
Moreover, `L_T` admits a causal inverse `L_inv` (`L_T * L_inv = 1`, `L_inv * L_T = 1`, `R_T = L_inv * A_T`),
yielding the relative Mode-I state bound `minStateDim R_T id id ≤ minStateDim L_T id id + minStateDim A_T id id`.

Scope note: This formalizes the real-coefficient analytic version of Theorem 5; each BLT
application separately proves `minStateDim L_T id id ≤ s`. Complex matrices, McMillan degree,
the general implication from McMillan degree to finite state dimension for arbitrary rational
filters, and the rational-continuation clause for the workload symbol are not formalized here. -/
theorem theorem5_asymmetric_spectral_envelope {T : ℕ}
    (a ℓ : ℕ → ℝ) (L : ℂ → ℂ) {ρ : ℝ} (hρ : 1 < ρ)
    (hL_hol : DifferentiableOn ℂ L (Metric.closedBall 0 ρ))
    (hL_minPhase : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, L z ≠ 0)
    (hL_summ : Summable (fun n : ℕ => ‖(ℓ n : ℂ)‖))
    (hL_series : ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun n : ℕ => (ℓ n : ℂ) * z ^ n) (L z))
    (M : ℝ → ℝ) (hM_int : IntervalIntegrable M volume 0 (2 * Real.pi))
    (hM_nn : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ M θ)
    {C₀ κ_lo κ_up : ℝ} (hC₀ : 0 ≤ C₀) (hκlo : 0 < κ_lo) (hκup : 0 ≤ κ_up)
    (hA_env : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖∑ k : Fin T, (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))‖ ≤
        C₀ * M θ)
    (hL_lo : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      κ_lo * Real.sqrt (M θ) ≤ ‖L (Complex.exp (Complex.I * (θ : ℂ)))‖)
    (hL_up : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖L (Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ κ_up * Real.sqrt (M θ)) :
    ∃ r : ℕ → ℝ,
      let L_T := lowerToeplitz T ℓ
      let R_T := lowerToeplitz T r
      let A_T := lowerToeplitz T a
      L_T * R_T = A_T ∧
      (∃ L_inv : Matrix (Fin T) (Fin T) ℝ, L_T * L_inv = 1 ∧ L_inv * L_T = 1 ∧ R_T = L_inv * A_T) ∧
      minStateDim R_T id id ≤ minStateDim L_T id id + minStateDim A_T id id ∧
      costInf L_T R_T ≤
        C₀ * (κ_up / κ_lo) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), M θ) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Step 1: Compactness of `closedBall 0 1` yields `1 < ρ' ≤ ρ` such that `L` is nonzero on `closedBall 0 ρ'`.
  let U : Set ℂ := {z : ℂ | z ∈ Metric.ball (0 : ℂ) ρ ∧ L z ≠ 0}
  have hU_open : IsOpen U := by
    have hcont_ball : ContinuousOn L (Metric.ball 0 ρ) :=
      hL_hol.continuousOn.mono Metric.ball_subset_closedBall
    have hne : ContinuousOn L (Metric.ball 0 ρ) := hcont_ball
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hz_ball, hz_ne⟩
    have hcontAt : ContinuousAt L z := hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds hz_ball)
    have h1 : {w : ℂ | L w ≠ 0} ∈ nhds z := hcontAt.preimage_mem_nhds (isOpen_ne.mem_nhds hz_ne)
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz_ball) h1
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ U := fun z hz =>
    ⟨Metric.closedBall_subset_ball hρ hz, hL_minPhase z hz⟩
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU_open hsub
  let ρ' : ℝ := 1 + δ / 2
  have hρ'_gt : 1 < ρ' := by dsimp [ρ']; linarith
  have hcb_sub : Metric.closedBall (0 : ℂ) ρ' ⊆ U := by
    intro z hz
    apply hthick
    rw [Metric.mem_thickening_iff]
    by_cases hz1 : ‖z‖ ≤ 1
    · exact ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz1, by simpa using hδ_pos⟩
    · push Not at hz1
      have hz_le : ‖z‖ ≤ ρ' := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hz_ne : ‖z‖ ≠ 0 := by linarith
      let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
      refine ⟨w, ?_, ?_⟩
      · simp only [Metric.mem_closedBall, dist_zero_right, w, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith : 0 < ‖z‖)]
        rw [inv_mul_cancel₀ hz_ne]
      · rw [dist_eq_norm]
        have hsub_w : z - w = (((1 - ‖z‖⁻¹ : ℝ) : ℂ)) * z := by dsimp [w]; push_cast; ring
        rw [hsub_w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by have : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1.le; linarith)]
        have hmul : (1 - ‖z‖⁻¹) * ‖z‖ = ‖z‖ - 1 := by field_simp [hz_ne]
        rw [hmul]; dsimp [ρ'] at hz_le; linarith
  -- Step 2: `R(z) := A_T(z) / L(z)` is holomorphic on `closedBall 0 ρ'` (`1 < ρ'`).
  let A_sym : ℂ → ℂ := fun z => ∑ k : Fin T, (a (k : ℕ) : ℂ) * z ^ (k : ℕ)
  let R_sym : ℂ → ℂ := fun z => A_sym z / L z
  have hR_hol : DifferentiableOn ℂ R_sym (Metric.closedBall 0 ρ') := by
    refine DifferentiableOn.div ?_ ?_ (fun z hz => (hcb_sub hz).2)
    · exact DifferentiableOn.fun_sum fun k _ => (differentiableOn_const _).mul (differentiableOn_id.pow _)
    · exact hL_hol.mono fun z hz => Metric.ball_subset_closedBall (hcb_sub hz).1
  obtain ⟨rC, hrC_summ, hrC_series⟩ := holomorphic_closedBall_powerSeries hρ'_gt hR_hol
  -- Step 3: Compare Fourier coefficients of `L(e^{iθ}) * R(e^{iθ}) = A_T(e^{iθ})` to get exact convolution.
  have hconvC : ∀ n : ℕ, n < T →
      ∑ j ∈ Finset.range (n + 1), (ℓ j : ℂ) * rC (n - j) = (a n : ℂ) := by
    intro n hn
    -- By Cauchy product, `L(e^{iθ}) * R(e^{iθ}) = ∑' m, (∑_{j ≤ m} ℓ_j rC_{m-j}) e^{imθ}`.
    let cprod : ℕ → ℂ := fun m => ∑ j ∈ Finset.range (m + 1), (ℓ j : ℂ) * rC (m - j)
    have hprod_summ : Summable (fun m : ℕ => ‖cprod m‖) := by
      have hpair : Summable (fun p : ℕ × ℕ => ‖(ℓ p.1 : ℂ)‖ * ‖rC p.2‖) :=
        Summable.mul_of_nonneg hL_summ hrC_summ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hanti : Summable (fun m : ℕ => ∑ p ∈ Finset.antidiagonal m, ‖(ℓ p.1 : ℂ)‖ * ‖rC p.2‖) :=
        summable_sum_mul_antidiagonal_of_summable_mul (f := fun i => ‖(ℓ i : ℂ)‖) (g := fun j => ‖rC j‖) hpair
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hanti
      calc
        ‖cprod m‖ ≤ ∑ j ∈ Finset.range (m + 1), ‖(ℓ j : ℂ) * rC (m - j)‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range (m + 1), ‖(ℓ j : ℂ)‖ * ‖rC (m - j)‖ := by
            refine Finset.sum_congr rfl fun j _ => norm_mul _ _
        _ = ∑ p ∈ Finset.antidiagonal m, ‖(ℓ p.1 : ℂ)‖ * ‖rC p.2‖ := by
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => ‖(ℓ x : ℂ)‖ * ‖rC y‖) m]
    have hprod_sum : ∀ θ : ℝ,
        HasSum (fun m : ℕ => cprod m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
          (A_sym (Complex.exp (Complex.I * (θ : ℂ)))) := by
      intro θ
      let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hz1 : ‖z‖ = 1 := by
        dsimp [z]
        rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
        exact Complex.norm_exp_ofReal_mul_I θ
      have hLz := hL_series z (by rw [hz1])
      have hRz := hrC_series z (by rw [hz1])
      have hLz_ne : L z ≠ 0 := hL_minPhase z (by simp [Metric.mem_closedBall, dist_zero_right, hz1])
      have hLR_eq : L z * R_sym z = A_sym z := mul_div_cancel₀ _ hLz_ne
      have hL_sn : Summable (fun j : ℕ => ‖(ℓ j : ℂ) * z ^ j‖) := by
        simpa [norm_mul, norm_pow, hz1] using hL_summ
      have hR_sn : Summable (fun k : ℕ => ‖rC k * z ^ k‖) := by
        simpa [norm_mul, norm_pow, hz1] using hrC_summ
      have hsumm_cprod : Summable (fun m : ℕ => cprod m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) := by
        refine Summable.of_norm ?_
        have hnorm : (fun m : ℕ => ‖cprod m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖) =
            (fun m : ℕ => ‖cprod m‖) := by
          funext m
          rw [norm_mul, show Complex.I * (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm]; exact hprod_summ
      have htsum_eq :
          ∑' m : ℕ, cprod m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) = A_sym z := by
        rw [← hLR_eq, ← hLz.tsum_eq, ← hRz.tsum_eq,
            tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hL_sn hR_sn]
        refine tsum_congr fun m => ?_
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => ((ℓ x : ℂ) * z ^ x) * (rC y * z ^ y)) m]
        dsimp [cprod]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp : z ^ j * z ^ (m - j) = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
          rw [← pow_add, Nat.add_sub_of_le hjm]
          dsimp [z]
          rw [← Complex.exp_natCast_mul]; congr 1; ring
        calc
          ((ℓ j : ℂ) * rC (m - j)) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
            = ((ℓ j : ℂ) * rC (m - j)) * (z ^ j * z ^ (m - j)) := by rw [hexp]
          _ = ((ℓ j : ℂ) * z ^ j) * (rC (m - j) * z ^ (m - j)) := by ring
      rw [← htsum_eq]
      exact hsumm_cprod.hasSum
    have hcoeff1 := (bessel_ineq_absConv_powerSeries (T := T) cprod (fun θ => A_sym (Complex.exp (Complex.I * (θ : ℂ))))
      hprod_summ hprod_sum).2.1 n
    have hcoeff2 :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          A_sym (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) =
        (a n : ℂ) * (2 * Real.pi : ℂ) := by
      have hexp : ∀ θ : ℝ,
          A_sym (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
          ∑ k : Fin T, (a (k : ℕ) : ℂ) *
            Complex.exp (Complex.I * ((((k : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        intro θ
        simp only [A_sym, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, ← Complex.exp_natCast_mul, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [hexp]
      rw [intervalIntegral_finset_sum_complex _ _ fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _,
          Finset.sum_eq_single (⟨n, hn⟩ : Fin T)]
      · rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]; simp
      · intro k _ hkn
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
        have hne : ((k : ℕ) : ℤ) - (n : ℤ) ≠ 0 := by intro h; exact hkn (Fin.ext (by dsimp only; omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
    exact mul_right_cancel₀ h2pi_ne (hcoeff1.symm.trans hcoeff2)
  -- Step 4: `ℓ 0 = L 0 ≠ 0`, so by strong induction `(rC n).im = 0` for all `n < T`!
  have hℓ0_ne : ℓ 0 ≠ 0 := by
    have h0 := hL_series 0 (by simp)
    have hL0 : L 0 = (ℓ 0 : ℂ) := by
      have hite : HasSum (fun n : ℕ => if n = 0 then (ℓ 0 : ℂ) else 0) (ℓ 0 : ℂ) := hasSum_ite_eq 0 _
      have heq : (fun n : ℕ => (ℓ n : ℂ) * (0 : ℂ) ^ n) = fun n => if n = 0 then (ℓ 0 : ℂ) else 0 := by
        funext n; cases n <;> simp
      rw [heq] at h0
      exact h0.unique hite
    have hne : L 0 ≠ 0 := hL_minPhase 0 (by simp)
    rw [hL0] at hne
    exact_mod_cast hne
  have hrC_im : ∀ n : ℕ, n < T → (rC n).im = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      have hc := congrArg Complex.im (hconvC n hn)
      rw [Complex.ofReal_im, Complex.im_sum, Finset.sum_range_succ'] at hc
      simp only [Nat.sub_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hc
      have hrest : ∑ k ∈ Finset.range n, ℓ (k + 1) * (rC (n - (k + 1))).im = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hlt : n - (k + 1) < n := by have := Finset.mem_range.mp hk; omega
        rw [ih (n - (k + 1)) hlt (by omega), mul_zero]
      rw [hrest, zero_add] at hc
      exact (mul_eq_zero.mp hc).resolve_left hℓ0_ne
  let r : ℕ → ℝ := fun n => (rC n).re
  have hr_coe : ∀ n : ℕ, n < T → (r n : ℂ) = rC n := fun n hn =>
    Complex.ext rfl (hrC_im n hn).symm
  -- Step 5: Exact Toeplitz factorization `L_T * R_T = A_T` and invertibility of `L_T`.
  let L_T := lowerToeplitz T ℓ
  let R_T := lowerToeplitz T r
  let A_T := lowerToeplitz T a
  have hLR : L_T * R_T = A_T := by
    ext i j
    rw [Matrix.mul_apply]
    unfold L_T R_T A_T lowerToeplitz
    by_cases hji : (j : ℕ) ≤ (i : ℕ)
    · simp only [hji, ↓reduceIte]
      let d : ℕ := (i : ℕ) - (j : ℕ)
      have hdT : d < T := by have := i.isLt; dsimp [d]; omega
      let S := Finset.univ.filter (fun l : Fin T => (j : ℕ) ≤ (l : ℕ) ∧ (l : ℕ) ≤ (i : ℕ))
      have h1 :
          ∑ l : Fin T, (if (l : ℕ) ≤ (i : ℕ) then ℓ ((i : ℕ) - (l : ℕ)) else 0) *
            (if (j : ℕ) ≤ (l : ℕ) then r ((l : ℕ) - (j : ℕ)) else 0) =
          ∑ l ∈ S, ℓ ((i : ℕ) - (l : ℕ)) * r ((l : ℕ) - (j : ℕ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ => by
          by_cases hA : (j : ℕ) ≤ (l : ℕ) <;> by_cases hB : (l : ℕ) ≤ (i : ℕ) <;> simp [hA, hB]
      rw [h1]
      have hbij :
          ∑ l ∈ S, ℓ ((i : ℕ) - (l : ℕ)) * r ((l : ℕ) - (j : ℕ)) =
          ∑ k ∈ Finset.range (d + 1), ℓ k * r (d - k) := by
        refine Finset.sum_bij (fun l _ => (i : ℕ) - (l : ℕ)) ?_ ?_ ?_ ?_
        · intro l hl
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
          simp only [Finset.mem_range, d]; omega
        · intro l₁ hl₁ l₂ hl₂ heq
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
          exact Fin.ext (by omega)
        · intro k hk
          simp only [Finset.mem_range, d] at hk
          refine ⟨⟨(i : ℕ) - k, by have := i.isLt; omega⟩, ?_, by dsimp; omega⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro l hl
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
          have : (l : ℕ) - (j : ℕ) = d - ((i : ℕ) - (l : ℕ)) := by dsimp [d]; omega
          rw [this]
      rw [hbij]
      have hre := congrArg Complex.re (hconvC d hdT)
      rw [Complex.ofReal_re, Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← hr_coe (d - k) (by omega), ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp only [hji, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hli : (l : ℕ) ≤ (i : ℕ)
      · have hnot : ¬ (j : ℕ) ≤ (l : ℕ) := by omega
        simp [hli, hnot]
      · simp [hli]
  -- Invertibility of lower-triangular `L_T` with diagonal `ℓ 0 ≠ 0` (yielding `L_inv` & Mode-I bound).
  have hL_inj : Function.Injective L_T.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hstrong : ∀ (i : ℕ) (hi : i < T), x ⟨i, hi⟩ = 0 := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi
        have h0 : (L_T *ᵥ x) ⟨i, hi⟩ = 0 := congrFun hx ⟨i, hi⟩
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨i, hi⟩] at h0
        · simp only [L_T, lowerToeplitz, le_rfl, ↓reduceIte, Nat.sub_self] at h0
          exact (mul_eq_zero.mp h0).resolve_left hℓ0_ne
        · intro j _ hji
          rcases lt_or_gt_of_ne (fun h => hji (Fin.ext h)) with hlt | hgt
          · rw [ih j.1 hlt j.isLt, mul_zero]
          · simp only [L_T, lowerToeplitz, not_le.mpr hgt, ↓reduceIte, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    exact funext fun i => hstrong i.1 i.isLt
  have hL_bij : Function.Bijective L_T.mulVecLin :=
    ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let eL := LinearEquiv.ofBijective L_T.mulVecLin hL_bij
  let L_inv : Matrix (Fin T) (Fin T) ℝ := LinearMap.toMatrix' eL.symm.toLinearMap
  have hL_inv_left : L_inv * L_T = 1 := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
    change (L_inv * L_T).mulVecLin x = (1 : Matrix (Fin T) (Fin T) ℝ).mulVecLin x
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.mulVecLin_toMatrix']
    exact eL.symm_apply_apply x
  have hL_inv_right : L_T * L_inv = 1 := matrix_mul_eq_one_comm hL_inv_left
  have hR_eq : R_T = L_inv * A_T := by
    rw [← hLR, ← Matrix.mul_assoc, hL_inv_left, Matrix.one_mul]
  have hLcausal : IsCausal L_T id id := fun i j hij => by
    have hnot : ¬ (j : ℕ) ≤ (i : ℕ) := not_le.mpr hij
    simp only [L_T, lowerToeplitz, hnot, ↓reduceIte]
  have hAcausal : IsCausal A_T id id := fun i j hij => by
    have hnot : ¬ (j : ℕ) ≤ (i : ℕ) := not_le.mpr hij
    simp only [A_T, lowerToeplitz, hnot, ↓reduceIte]
  have hRcausal : IsCausal R_T id id := fun i j hij => by
    have hnot : ¬ (j : ℕ) ≤ (i : ℕ) := not_le.mpr hij
    simp only [R_T, lowerToeplitz, hnot, ↓reduceIte]
  have hmode1 : minStateDim R_T id id ≤ minStateDim L_T id id + minStateDim A_T id id := by
    rw [hR_eq]
    have hLinv_causal : IsCausal L_inv id id := isCausal_inv_of_isCausal hLcausal hL_inv_right
    calc
      minStateDim (L_inv * A_T) id id ≤ minStateDim L_inv id id + minStateDim A_T id id :=
        mode1_minStateDim_le_add hLinv_causal hAcausal
      _ = minStateDim L_T id id + minStateDim A_T id id := by
        rw [minStateDim_inv_eq hLcausal hL_inv_right hL_inv_left]
  -- Step 6: Apply Bessel's inequality to `L` and `R_sym = A_T / L` on `[0, 2π]`.
  have hL_bessel := bessel_ineq_absConv_powerSeries (T := T) (fun n => (ℓ n : ℂ))
    (fun θ => L (Complex.exp (Complex.I * (θ : ℂ)))) hL_summ (fun θ => by
      have hz1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      simpa [← Complex.exp_natCast_mul, mul_comm, mul_left_comm, mul_assoc] using
        hL_series (Complex.exp (Complex.I * (θ : ℂ))) (by rw [hz1]))
  have hR_bessel := bessel_ineq_absConv_powerSeries (T := T) rC
    (fun θ => R_sym (Complex.exp (Complex.I * (θ : ℂ)))) hrC_summ (fun θ => by
      have hz1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      simpa [← Complex.exp_natCast_mul, mul_comm, mul_left_comm, mul_assoc] using
        hrC_series (Complex.exp (Complex.I * (θ : ℂ))) (by rw [hz1]))
  -- Row/column norm bounds for lower-triangular Toeplitz matrices.
  have hL_row : (normTwoToInf L_T) ^ 2 ≤ ∑ k : Fin T, (ℓ (k : ℕ)) ^ 2 := by
    unfold normTwoToInf L_T
    rw [Real.sq_sqrt (fold_max_nonneg _ _)]
    refine fold_max_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun i _ => ?_
    unfold rowNormSq lowerToeplitz
    have hle : ∑ j : Fin T, (if (j : ℕ) ≤ (i : ℕ) then ℓ ((i : ℕ) - (j : ℕ)) else 0) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) ≤ (i : ℕ)), (ℓ ((i : ℕ) - (j : ℕ))) ^ 2 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hle]
    let f : Fin T → Fin T := fun j => ⟨(i : ℕ) - (j : ℕ), by omega⟩
    have hf_inj : Set.InjOn f (Finset.univ.filter (fun j : Fin T => (j : ℕ) ≤ (i : ℕ)) : Set _) :=
      fun j₁ hj₁ j₂ hj₂ h => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    rw [← Finset.sum_image (f := fun k : Fin T => (ℓ (k : ℕ)) ^ 2) hf_inj]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hR_col : (normOneToTwo R_T) ^ 2 ≤ ∑ k : Fin T, (r (k : ℕ)) ^ 2 := by
    unfold normOneToTwo R_T
    rw [Real.sq_sqrt (fold_max_nonneg _ _)]
    refine fold_max_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun j _ => ?_
    unfold colNormSq lowerToeplitz
    have hle : ∑ i : Fin T, (if (j : ℕ) ≤ (i : ℕ) then r ((i : ℕ) - (j : ℕ)) else 0) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin T => (j : ℕ) ≤ (i : ℕ)), (r ((i : ℕ) - (j : ℕ))) ^ 2 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hle]
    let f : Fin T → Fin T := fun i => ⟨(i : ℕ) - (j : ℕ), by omega⟩
    have hf_inj : Set.InjOn f (Finset.univ.filter (fun i : Fin T => (j : ℕ) ≤ (i : ℕ)) : Set _) :=
      fun i₁ hi₁ i₂ hi₂ h => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    rw [← Finset.sum_image (f := fun k : Fin T => (r (k : ℕ)) ^ 2) hf_inj]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  let I_M : ℝ := (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), M θ
  have hIM_nn : 0 ≤ I_M := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg h2pi_pos.le hM_nn)
  have hL_sq : (normTwoToInf L_T) ^ 2 ≤ κ_up ^ 2 * I_M := by
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖L (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 ≤ κ_up ^ 2 * M θ := by
      intro θ hθ
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hL_up θ hθ) 2
      rwa [mul_pow, Real.sq_sqrt (hM_nn θ hθ)] at h1
    have hint := intervalIntegral.integral_mono_on h2pi_pos.le
      (Continuous.intervalIntegrable (hL_bessel.1.norm.pow 2) _ _) (hM_int.const_mul (κ_up ^ 2)) hpt
    rw [intervalIntegral.integral_const_mul] at hint
    have hsum_eq : ∑ k : Fin T, (ℓ (k : ℕ)) ^ 2 = ∑ k : Fin T, ‖(ℓ (k : ℕ) : ℂ)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 : ∑ k : Fin T, (ℓ (k : ℕ)) ^ 2 ≤ κ_up ^ 2 * I_M := by
      rw [hsum_eq]
      calc
        ∑ k : Fin T, ‖(ℓ (k : ℕ) : ℂ)‖ ^ 2
          ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖L (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := hL_bessel.2.2
        _ ≤ (1 / (2 * Real.pi)) * (κ_up ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), M θ) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = κ_up ^ 2 * I_M := by dsimp [I_M]; ring
    exact hL_row.trans h2
  have hR_sq : (normOneToTwo R_T) ^ 2 ≤ (C₀ / κ_lo) ^ 2 * I_M := by
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖R_sym (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 ≤ (C₀ / κ_lo) ^ 2 * M θ := by
      intro θ hθ
      have hM0 := hM_nn θ hθ
      have hL_ne : L (Complex.exp (Complex.I * (θ : ℂ))) ≠ 0 := by
        apply hL_minPhase
        simp only [Metric.mem_closedBall, dist_zero_right]
        rw [mul_comm]; rw [Complex.norm_exp_ofReal_mul_I]
      have hL_pos : 0 < ‖L (Complex.exp (Complex.I * (θ : ℂ)))‖ := norm_pos_iff.mpr hL_ne
      have hA_eq : A_sym (Complex.exp (Complex.I * (θ : ℂ))) =
          ∑ k : Fin T, (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.exp_natCast_mul]; congr 2; ring
      have hA_le : ‖A_sym (Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ C₀ * M θ := by
        rw [hA_eq]; exact hA_env θ hθ
      by_cases hM_eq0 : M θ = 0
      · have hA0 : ‖A_sym (Complex.exp (Complex.I * (θ : ℂ)))‖ = 0 := by
          have := hA_le; rw [hM_eq0, mul_zero] at this
          exact le_antisymm this (norm_nonneg _)
        simp [R_sym, hA0, hM_eq0]
      · have hM_pos : 0 < M θ := lt_of_le_of_ne hM0 (Ne.symm hM_eq0)
        have hlo_pos : 0 < κ_lo * Real.sqrt (M θ) := mul_pos hκlo (Real.sqrt_pos.mpr hM_pos)
        have hdiv : ‖R_sym (Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ (C₀ / κ_lo) * Real.sqrt (M θ) := by
          dsimp [R_sym]
          rw [norm_div]
          calc
            ‖A_sym (Complex.exp (Complex.I * (θ : ℂ)))‖ / ‖L (Complex.exp (Complex.I * (θ : ℂ)))‖
              ≤ (C₀ * M θ) / (κ_lo * Real.sqrt (M θ)) :=
                div_le_div₀ (mul_nonneg hC₀ hM0) hA_le hlo_pos (hL_lo θ hθ)
            _ = (C₀ / κ_lo) * Real.sqrt (M θ) := by
                have hsq := Real.mul_self_sqrt hM0
                have hsq_ne : Real.sqrt (M θ) ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
                field_simp [hκlo.ne', hsq_ne]
                nlinarith [hsq]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiv 2
        rwa [mul_pow, Real.sq_sqrt hM0] at hsq
    have hint := intervalIntegral.integral_mono_on h2pi_pos.le
      (Continuous.intervalIntegrable (hR_bessel.1.norm.pow 2) _ _) (hM_int.const_mul ((C₀ / κ_lo) ^ 2)) hpt
    rw [intervalIntegral.integral_const_mul] at hint
    have hsum_eq : ∑ k : Fin T, (r (k : ℕ)) ^ 2 = ∑ k : Fin T, ‖rC (k : ℕ)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hr_coe k.1 k.isLt, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 : ∑ k : Fin T, (r (k : ℕ)) ^ 2 ≤ (C₀ / κ_lo) ^ 2 * I_M := by
      rw [hsum_eq]
      calc
        ∑ k : Fin T, ‖rC (k : ℕ)‖ ^ 2
          ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖R_sym (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := hR_bessel.2.2
        _ ≤ (1 / (2 * Real.pi)) * ((C₀ / κ_lo) ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), M θ) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = (C₀ / κ_lo) ^ 2 * I_M := by dsimp [I_M]; ring
    exact hR_col.trans h2
  have hprod_sq : (costInf L_T R_T) ^ 2 ≤ (C₀ * (κ_up / κ_lo) * I_M) ^ 2 := by
    unfold costInf; rw [mul_pow]
    have h1 := mul_le_mul hL_sq hR_sq (sq_nonneg _) (mul_nonneg (sq_nonneg _) hIM_nn)
    have h2 : κ_up ^ 2 * I_M * ((C₀ / κ_lo) ^ 2 * I_M) = (C₀ * (κ_up / κ_lo) * I_M) ^ 2 := by ring
    linarith
  have hrhs_nn : 0 ≤ C₀ * (κ_up / κ_lo) * I_M :=
    mul_nonneg (mul_nonneg hC₀ (div_nonneg hκup hκlo.le)) hIM_nn
  refine ⟨r, hLR, ⟨L_inv, hL_inv_right, hL_inv_left, hR_eq⟩, hmode1, ?_⟩
  nlinarith [costInf_nonneg L_T R_T, hrhs_nn, hprod_sq]

/-! #### Complete Monotonicity, `L¹` Stieltjes Envelope Bound, & Positive Half of Theorem 4 (`thm:cm-blt`) -/

/-- A Toeplitz coefficient sequence `a : ℕ → ℝ` is **completely monotone** on horizon `T`
(Hausdorff–Bernstein representation) if `a_k = ∫ λ in [0, 1], λ^k dμ(λ)` for a finite positive
Borel measure `μ` supported on `[0, 1]`. -/
def IsCompletelyMonotone (T : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
    ∀ k < T, a k = ∫ lam in Set.Icc (0 : ℝ) 1, lam ^ k ∂μ

/-- Every completely monotone sequence is nonnegative and non-increasing on `{0, ..., T - 1}`,
so `theorem4_monotone_lower_bound` applies directly to all completely monotone workloads. -/
lemma isCompletelyMonotone_nonneg_antitone {T : ℕ} {a : ℕ → ℝ} (hcm : IsCompletelyMonotone T a) :
    (∀ k < T, 0 ≤ a k) ∧ (∀ k, k + 1 < T → a (k + 1) ≤ a k) := by
  obtain ⟨μ, hfin, _, ha⟩ := hcm
  have : IsFiniteMeasure μ := hfin
  have hint : ∀ k : ℕ, IntegrableOn (fun lam : ℝ => lam ^ k) (Set.Icc (0 : ℝ) 1) μ := fun k =>
    (continuousOn_pow k).integrableOn_compact isCompact_Icc
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [ha k hk]
    exact setIntegral_nonneg measurableSet_Icc fun lam hlam => pow_nonneg hlam.1 k
  · rw [ha (k + 1) hk, ha k (by omega)]
    refine setIntegral_mono_on (hint (k + 1)) (hint k) measurableSet_Icc fun lam hlam => ?_
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hlam.1 k) hlam.2

/-- Exponential decay `a_k = β^k` (`0 ≤ β ≤ 1`) is completely monotone (with `μ = Measure.dirac β`). -/
lemma isCompletelyMonotone_expDecay (T : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsCompletelyMonotone T (fun k => β ^ k) := by
  have hsupp : (Measure.dirac β) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    have hmem : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ0, hβ1⟩
    simp [Set.mem_compl_iff, hmem]
  have hrestr : (Measure.dirac β).restrict (Set.Icc (0 : ℝ) 1) = Measure.dirac β :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  refine ⟨Measure.dirac β, inferInstance, hsupp, fun k _ => ?_⟩
  rw [hrestr, integral_dirac' _ β (by fun_prop)]

/-- Prefix sums `a_k = 1` are completely monotone (`β = 1`). -/
lemma isCompletelyMonotone_prefixSum (T : ℕ) : IsCompletelyMonotone T (fun _ => 1) := by
  simpa using isCompletelyMonotone_expDecay T zero_le_one le_rfl

/-- Any finite nonnegative mixture `a_k = ∑ j, c_j λ_j^k` (`c_j ≥ 0, λ_j ∈ [0, 1]`) is
completely monotone. -/
lemma isCompletelyMonotone_finite_mixture (T M : ℕ) (c lam : Fin M → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∀ j, lam j ≤ 1) :
    IsCompletelyMonotone T (fun k => ∑ j : Fin M, c j * (lam j) ^ k) := by
  have hstep : ∀ s : Finset (Fin M),
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        ∀ k : ℕ, (∫ x in Set.Icc (0 : ℝ) 1, x ^ k ∂μ) = ∑ j ∈ s, c j * (lam j) ^ k := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      refine ⟨0, inferInstance, by simp, fun k => by simp⟩
    | @insert a s ha ih =>
      obtain ⟨μs, hfin_s, hsupp_s, hint_s⟩ := ih
      have : IsFiniteMeasure μs := hfin_s
      let μa : Measure ℝ := ENNReal.ofReal (c a) • Measure.dirac (lam a)
      have hfin_a : IsFiniteMeasure μa := ⟨by
        simp [μa, smul_eq_mul, ENNReal.ofReal_lt_top]⟩
      have hsupp_dirac : (Measure.dirac (lam a)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
        have hmem : lam a ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam0 a, hlam1 a⟩
        simp [Set.mem_compl_iff, hmem]
      have hsupp_a : μa (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
        simp [μa, hsupp_dirac]
      have hrestr_a : (Measure.dirac (lam a)).restrict (Set.Icc (0 : ℝ) 1) = Measure.dirac (lam a) :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp_dirac)
      refine ⟨μa + μs, inferInstance, by simp [hsupp_a, hsupp_s], fun k => ?_⟩
      rw [Measure.restrict_add, integral_add_measure
        ((continuousOn_pow k).integrableOn_compact isCompact_Icc)
        ((continuousOn_pow k).integrableOn_compact isCompact_Icc),
        hint_s k, Finset.sum_insert ha]
      congr 1
      simp only [μa, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (hc a),
        hrestr_a, smul_eq_mul]
      rw [integral_dirac' (f := fun x : ℝ => x ^ k) (lam a) (by fun_prop)]
  obtain ⟨μ, hfin, hsupp, hint⟩ := hstep Finset.univ
  exact ⟨μ, hfin, hsupp, fun k _ => (hint k).symm⟩

/-- **Single-Pole `L¹` Parseval Identity and Bound** (Theorem 4, Step 2):
For any `r ∈ [0, 1)`:
`(1 / (2π)) ∫_0^{2π} ‖1 - r e^{iθ}‖⁻¹ dθ = ∑' k, c_k² r^{2k} ≤ ∑' m, r^m / (m + 1)`.
Furthermore, for `T ≥ 2`, `λ ∈ [0, 1]`, and `r = min λ (1 - 1/T)`:
`(1 / (2π)) ∫_0^{2π} ‖1 - r e^{iθ}‖⁻¹ dθ ≤ (e / (e - 1)) · ∑_{m < T} λ^m / (m + 1)`. -/
lemma single_pole_L1_le {T : ℕ} (hT : 2 ≤ T) {lam : ℝ} (hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1) :
    let γ : ℝ := 1 - 1 / (T : ℝ)
    let r : ℝ := min lam γ
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹ ≤
      (Real.exp 1 / (Real.exp 1 - 1)) * ∑ m : Fin T, lam ^ (m : ℕ) / ((m : ℕ) + 1 : ℝ) := by
  intro γ r
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hγ_nn : 0 ≤ γ := by
    dsimp [γ]
    have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have : 1 / (T : ℝ) ≤ 1 := (div_le_one hT_pos).mpr (by linarith)
    linarith
  have hγ_lt1 : γ < 1 := by dsimp [γ]; linarith [show (0 : ℝ) < 1 / (T : ℝ) by positivity]
  have hr0 : 0 ≤ r := le_min hlam0 hγ_nn
  have hr_le_γ : r ≤ γ := min_le_right _ _
  have hr_le_lam : r ≤ lam := min_le_left _ _
  have hr1 : r < 1 := lt_of_le_of_lt hr_le_γ hγ_lt1
  -- Step 1: Power series `g(z) = ∑' k, c_k r^k z^k` satisfies `g(z)^2 = (1 - r z)⁻¹` on `‖z‖ ≤ 1`.
  have hck_le1 : ∀ k : ℕ, centralBinomCoeff k ≤ 1 := fun k => by
    have hsq := (centralBinomCoeff_sq_le k).2
    have h1 : 1 / ((2 * k + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 2 * k + 1 by omega)
    nlinarith [centralBinomCoeff_nonneg k]
  have hsumm_c : Summable (fun k : ℕ => ‖((centralBinomCoeff k * r ^ k : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (centralBinomCoeff_nonneg k) (pow_nonneg hr0 k))]
    exact mul_le_of_le_one_left (pow_nonneg hr0 k) (hck_le1 k)
  let g : ℝ → ℂ := fun θ =>
    ∑' k : ℕ, ((centralBinomCoeff k * r ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
  have hg_sq : ∀ θ : ℝ, ‖g θ‖ ^ 2 = ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹ := by
    intro θ
    let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hz1 : ‖z‖ = 1 := by dsimp [z]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    have hsn : Summable (fun k : ℕ => ‖((centralBinomCoeff k * r ^ k : ℝ) : ℂ) * z ^ k‖) := by
      simpa [norm_mul, norm_pow, hz1] using hsumm_c
    have hg_eq : g θ = ∑' k : ℕ, ((centralBinomCoeff k * r ^ k : ℝ) : ℂ) * z ^ k := by
      refine tsum_congr fun k => ?_
      dsimp [z]; rw [← Complex.exp_natCast_mul]; congr 2; ring
    have hmul : g θ * g θ = ((1 : ℂ) - (r : ℂ) * z)⁻¹ := by
      rw [hg_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsn hsn]
      have hterm : ∀ n : ℕ,
          (∑ kl ∈ Finset.antidiagonal n,
            (((centralBinomCoeff kl.1 * r ^ kl.1 : ℝ) : ℂ) * z ^ kl.1) *
            (((centralBinomCoeff kl.2 * r ^ kl.2 : ℝ) : ℂ) * z ^ kl.2)) =
          ((r : ℂ) * z) ^ n := by
        intro n
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => (((centralBinomCoeff a * r ^ a : ℝ) : ℂ) * z ^ a) *
                      (((centralBinomCoeff b * r ^ b : ℝ) : ℂ) * z ^ b)) n]
        have hpull :
            ∑ k ∈ Finset.range (n + 1),
              (((centralBinomCoeff k * r ^ k : ℝ) : ℂ) * z ^ k) *
              (((centralBinomCoeff (n - k) * r ^ (n - k) : ℝ) : ℂ) * z ^ (n - k)) =
            (((∑ k ∈ Finset.range (n + 1), centralBinomCoeff k * centralBinomCoeff (n - k) : ℝ) : ℂ)) *
              ((r : ℂ) * z) ^ n := by
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpow_r : (r : ℂ) ^ k * (r : ℂ) ^ (n - k) = (r : ℂ) ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hkn]
          have hpow_z : z ^ k * z ^ (n - k) = z ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hkn]
          push_cast
          rw [mul_pow, ← hpow_r, ← hpow_z]; ring
        rw [hpull, centralBinomCoeff_conv n, Complex.ofReal_one, one_mul]
      simp_rw [hterm]
      have hrz : ‖(r : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hz1, mul_one]; exact hr1
      exact (hasSum_geometric_of_norm_lt_one hrz).tsum_eq
    calc
      ‖g θ‖ ^ 2 = ‖g θ * g θ‖ := by rw [norm_mul, sq]
      _ = ‖((1 : ℂ) - (r : ℂ) * z)⁻¹‖ := by rw [hmul]
      _ = ‖(1 : ℂ) - (r : ℂ) * z‖⁻¹ := norm_inv _
  -- Step 2: Uniform convergence of partial sums `S_N` to `g` gives Parseval:
  -- `(1/(2π)) ∫_0^{2π} ‖g θ‖² dθ = ∑' k, c_k² r^{2k}`.
  have hsumm_sq : Summable (fun k : ℕ => (centralBinomCoeff k) ^ 2 * r ^ (2 * k)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ r ^ 2) (by nlinarith))
    rw [pow_mul]
    exact mul_le_of_le_one_left (pow_nonneg (sq_nonneg r) k) (by nlinarith [hck_le1 k, centralBinomCoeff_nonneg k])
  have hparseval_g :
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2 =
      ∑' k : ℕ, (centralBinomCoeff k) ^ 2 * r ^ (2 * k) := by
    -- By uniform convergence of `S_N(θ) = ∑_{k < N} c_k r^k e^{ikθ}` to `g(θ)`,
    -- `‖S_N(θ)‖² → ‖g(θ)‖²` uniformly on `[0, 2π]`, and `(1/(2π)) ∫ ‖S_N‖² = ∑_{k < N} c_k² r^{2k}`.
    let S : ℕ → ℝ → ℂ := fun N θ =>
      ∑ k ∈ Finset.range N, ((centralBinomCoeff k * r ^ k : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
    have hS_int : ∀ N : ℕ,
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S N θ‖ ^ 2 =
        ∑ k ∈ Finset.range N, (centralBinomCoeff k) ^ 2 * r ^ (2 * k) := by
      intro N
      have hnorm_sq : ∀ θ : ℝ,
          ((‖S N θ‖ ^ 2 : ℝ) : ℂ) =
          ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
            (((centralBinomCoeff j * r ^ j) * (centralBinomCoeff l * r ^ l) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        intro θ
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        have hconj : starRingEnd ℂ (Complex.I * (l : ℂ) * (θ : ℂ)) =
            -Complex.I * (l : ℂ) * (θ : ℂ) := by simp [Complex.conj_I, map_natCast]
        rw [hconj]
        have hexp :
            Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ)) =
            Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hexp]; push_cast; ring
      have hc : ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S N θ‖ ^ 2 : ℝ) : ℂ) =
          ((2 * Real.pi * ∑ j ∈ Finset.range N, (centralBinomCoeff j) ^ 2 * r ^ (2 * j) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        simp_rw [hnorm_sq]
        have hint : ∀ j l : ℕ, IntervalIntegrable
            (fun θ : ℝ => (((centralBinomCoeff j * r ^ j) * (centralBinomCoeff l * r ^ l) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
          fun j l => Continuous.intervalIntegrable (by fun_prop) _ _
        rw [intervalIntegral_finset_sum_complex _ _ fun j _ =>
          intervalIntegrable_finset_sum_complex _ _ fun l _ => hint j l]
        have hdiag :
            ∑ j ∈ Finset.range N, (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∑ l ∈ Finset.range N,
                (((centralBinomCoeff j * r ^ j) * (centralBinomCoeff l * r ^ l) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
            ∑ j ∈ Finset.range N, (((centralBinomCoeff j) ^ 2 * r ^ (2 * j) : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [intervalIntegral_finset_sum_complex _ _ fun l _ => hint j l, Finset.sum_eq_single j]
          · rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
            simp only [sub_self, ↓reduceIte]
            congr 1; push_cast; rw [pow_mul]; ring
          · intro l _ hlj
            rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
            have hne : (j : ℤ) - (l : ℤ) ≠ 0 := by omega
            simp [hne]
          · intro hmem; exact absurd hj hmem
        rw [hdiag, ← Finset.sum_mul, mul_comm]; push_cast; rfl
      have hreal : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S N θ‖ ^ 2) =
          2 * Real.pi * ∑ j ∈ Finset.range N, (centralBinomCoeff j) ^ 2 * r ^ (2 * j) := by
        exact_mod_cast hc
      rw [hreal]; field_simp [h2pi_pos.ne']
    -- Dominated convergence of `‖S N θ‖² → ‖g θ‖²` on `Ioc 0 (2π)` bounded by `(∑' k, r^k)²`.
    let Mbound : ℝ := (1 - r)⁻¹
    have hMbound_nn : 0 ≤ Mbound := by dsimp [Mbound]; positivity
    have hS_bound : ∀ N θ, ‖S N θ‖ ≤ Mbound := by
      intro N θ
      calc
        ‖S N θ‖ ≤ ∑ k ∈ Finset.range N, ‖((centralBinomCoeff k * r ^ k : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, r ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (centralBinomCoeff_nonneg k) (pow_nonneg hr0 k)),
                show Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            exact mul_le_of_le_one_left (pow_nonneg hr0 k) (hck_le1 k)
        _ ≤ ∑' k : ℕ, r ^ k :=
            (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range N) (fun k _ => pow_nonneg hr0 k)
        _ = Mbound := tsum_geometric_of_lt_one hr0 hr1
    have hlim_pt : ∀ θ : ℝ, Filter.Tendsto (fun N => ‖S N θ‖ ^ 2) Filter.atTop (nhds (‖g θ‖ ^ 2)) := by
      intro θ
      have hsumm_θ : Summable (fun k : ℕ => ((centralBinomCoeff k * r ^ k : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by
        refine Summable.of_norm ?_
        have hnorm : (fun k : ℕ => ‖((centralBinomCoeff k * r ^ k : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖) =
            (fun k : ℕ => ‖((centralBinomCoeff k * r ^ k : ℝ) : ℂ)‖) := by
          funext k
          rw [norm_mul, show Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm]; exact hsumm_c
      exact ((hsumm_θ.hasSum.tendsto_sum_nat).norm).pow 2
    have hlim_int : Filter.Tendsto
        (fun N => (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S N θ‖ ^ 2)
        Filter.atTop (nhds ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2)) := by
      refine Filter.Tendsto.const_mul _ ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => Mbound ^ 2) ?_ ?_ (intervalIntegrable_const) ?_
      · exact Filter.Eventually.of_forall fun N => (by fun_prop : Continuous (fun θ => ‖S N θ‖ ^ 2)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun θ _ => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hS_bound N θ) 2
      · exact Filter.Eventually.of_forall fun θ _ => hlim_pt θ
    have hlim_rhs : Filter.Tendsto
        (fun N => (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S N θ‖ ^ 2)
        Filter.atTop (nhds (∑' k : ℕ, (centralBinomCoeff k) ^ 2 * r ^ (2 * k))) := by
      simp_rw [hS_int]
      exact hsumm_sq.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique hlim_int hlim_rhs
  -- Step 3: Bound `∑' k, c_k² r^{2k} ≤ ∑' m, r^m / (m + 1) ≤ (e/(e-1)) ∑_{m < T} λ^m / (m + 1)`.
  have hsumm_harm : Summable (fun m : ℕ => r ^ m / ((m : ℕ) + 1 : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    exact div_le_self (pow_nonneg hr0 m) (by exact_mod_cast (show 1 ≤ m + 1 by omega))
  have hle_harm : ∑' k : ℕ, (centralBinomCoeff k) ^ 2 * r ^ (2 * k) ≤
      ∑' m : ℕ, r ^ m / ((m : ℕ) + 1 : ℝ) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
    have hsumm_even : Summable (fun k : ℕ => r ^ (2 * k) / ((2 * k : ℕ) + 1 : ℝ)) :=
      hsumm_harm.comp_injective hinj
    have h1 : ∑' k : ℕ, (centralBinomCoeff k) ^ 2 * r ^ (2 * k) ≤
        ∑' k : ℕ, r ^ (2 * k) / ((2 * k : ℕ) + 1 : ℝ) := by
      refine hsumm_sq.tsum_le_tsum (fun k => ?_) hsumm_even
      have hc := (centralBinomCoeff_sq_le k).2
      calc
        (centralBinomCoeff k) ^ 2 * r ^ (2 * k)
          ≤ (1 / ((2 * k + 1 : ℕ) : ℝ)) * r ^ (2 * k) := mul_le_mul_of_nonneg_right hc (pow_nonneg hr0 _)
        _ = r ^ (2 * k) / ((2 * k : ℕ) + 1 : ℝ) := by push_cast; ring
    have h2 : ∑' k : ℕ, r ^ (2 * k) / ((2 * k : ℕ) + 1 : ℝ) ≤
        ∑' m : ℕ, r ^ m / ((m : ℕ) + 1 : ℝ) := by
      refine le_of_tendsto hsumm_even.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)
      calc
        ∑ k ∈ Finset.range N, r ^ (2 * k) / ((2 * k : ℕ) + 1 : ℝ)
          = ∑ m ∈ (Finset.range N).image (fun k : ℕ => 2 * k), r ^ m / ((m : ℕ) + 1 : ℝ) :=
            (Finset.sum_image (f := fun m : ℕ => r ^ m / ((m : ℕ) + 1 : ℝ))
              (fun a _ b _ h => hinj h)).symm
        _ ≤ ∑' m : ℕ, r ^ m / ((m : ℕ) + 1 : ℝ) :=
            hsumm_harm.sum_le_tsum _ (fun m _ => by positivity)
    exact h1.trans h2
  -- Length-`T` block grouping: `∑' m, r^m / (m + 1) ≤ (1 / (1 - r^T)) ∑_{m < T} r^m / (m + 1)`.
  have hrT_lt1 : r ^ T < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hrT_le_inv_e : r ^ T ≤ (Real.exp 1)⁻¹ := by
    have h1 : r ≤ Real.exp (-(1 / (T : ℝ))) := by
      have hle := Real.add_one_le_exp (-(1 / (T : ℝ)))
      have : γ = -(1 / (T : ℝ)) + 1 := by dsimp [γ]; ring
      linarith
    calc
      r ^ T ≤ (Real.exp (-(1 / (T : ℝ)))) ^ T := pow_le_pow_left₀ hr0 h1 T
      _ = Real.exp ((T : ℝ) * (-(1 / (T : ℝ)))) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp (-1) := by congr 1; field_simp [hT_pos.ne']
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have h1_sub_e : (1 : ℝ) - (Real.exp 1)⁻¹ ≤ 1 - r ^ T := by linarith
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hinv_le : (1 - r ^ T)⁻¹ ≤ Real.exp 1 / (Real.exp 1 - 1) := by
    have hpos1 : 0 < 1 - (Real.exp 1)⁻¹ := by
      have : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ he_gt1
      linarith
    have h1 : (1 - r ^ T)⁻¹ ≤ (1 - (Real.exp 1)⁻¹)⁻¹ := inv_anti₀ hpos1 h1_sub_e
    have heq : (1 - (Real.exp 1)⁻¹)⁻¹ = Real.exp 1 / (Real.exp 1 - 1) := by
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have he1_ne : Real.exp 1 - 1 ≠ 0 := by linarith
      field_simp [he_ne, he1_ne]
    rwa [heq] at h1
  have hblock :
      ∑' m : ℕ, r ^ m / ((m : ℕ) + 1 : ℝ) ≤
      (1 - r ^ T)⁻¹ * ∑ m : Fin T, r ^ (m : ℕ) / ((m : ℕ) + 1 : ℝ) := by
    have hpartial : ∀ Q : ℕ,
        ∑ m ∈ Finset.range (Q * T), r ^ m / ((m : ℕ) + 1 : ℝ) ≤
        (1 - r ^ T)⁻¹ * ∑ m : Fin T, r ^ (m : ℕ) / ((m : ℕ) + 1 : ℝ) := by
      intro Q
      have hsplit :
          ∑ m ∈ Finset.range (Q * T), r ^ m / ((m : ℕ) + 1 : ℝ) =
          ∑ q ∈ Finset.range Q, ∑ j : Fin T, r ^ (q * T + (j : ℕ)) / ((q * T + (j : ℕ) : ℕ) + 1 : ℝ) := by
        induction Q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun j => r ^ (q * T + j) / ((q * T + j : ℕ) + 1 : ℝ))]
      rw [hsplit]
      have hterm_q : ∀ q ∈ Finset.range Q,
          ∑ j : Fin T, r ^ (q * T + (j : ℕ)) / ((q * T + (j : ℕ) : ℕ) + 1 : ℝ) ≤
          (r ^ T) ^ q * ∑ j : Fin T, r ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) := by
        intro q _
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hpow_q : r ^ (q * T + (j : ℕ)) = (r ^ T) ^ q * r ^ (j : ℕ) := by
          rw [pow_add, mul_comm q T, pow_mul]
        rw [hpow_q, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (pow_nonneg hr0 T) q)
        refine div_le_div_of_nonneg_left (pow_nonneg hr0 _) (by positivity) ?_
        exact_mod_cast (show (j : ℕ) + 1 ≤ q * T + (j : ℕ) + 1 by omega)
      calc
        ∑ q ∈ Finset.range Q, ∑ j : Fin T, r ^ (q * T + (j : ℕ)) / ((q * T + (j : ℕ) : ℕ) + 1 : ℝ)
          ≤ ∑ q ∈ Finset.range Q, (r ^ T) ^ q * ∑ j : Fin T, r ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) :=
            Finset.sum_le_sum hterm_q
        _ = (∑ q ∈ Finset.range Q, (r ^ T) ^ q) * ∑ j : Fin T, r ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (∑' q : ℕ, (r ^ T) ^ q) * ∑ j : Fin T, r ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
            exact (summable_geometric_of_lt_one (pow_nonneg hr0 T) hrT_lt1).sum_le_tsum
              (Finset.range Q) (fun _ _ => pow_nonneg (pow_nonneg hr0 T) _)
        _ = (1 - r ^ T)⁻¹ * ∑ j : Fin T, r ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ) := by
            rw [tsum_geometric_of_lt_one (pow_nonneg hr0 T) hrT_lt1]
    have htend : Filter.Tendsto (fun Q => ∑ m ∈ Finset.range (Q * T), r ^ m / ((m : ℕ) + 1 : ℝ))
        Filter.atTop (nhds (∑' m : ℕ, r ^ m / ((m : ℕ) + 1 : ℝ))) :=
      hsumm_harm.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_atTop_of_monotone (fun a b h => Nat.mul_le_mul_right T h)
          fun b => ⟨b, Nat.le_mul_of_pos_right b (by omega)⟩)
    exact le_of_tendsto htend (Filter.Eventually.of_forall hpartial)
  have hsum_lam : ∑ m : Fin T, r ^ (m : ℕ) / ((m : ℕ) + 1 : ℝ) ≤
      ∑ m : Fin T, lam ^ (m : ℕ) / ((m : ℕ) + 1 : ℝ) :=
    Finset.sum_le_sum fun m _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hr0 hr_le_lam _) (by positivity)
  calc
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹
      = (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2 := by
        simp_rw [hg_sq]
    _ = ∑' k : ℕ, (centralBinomCoeff k) ^ 2 * r ^ (2 * k) := hparseval_g
    _ ≤ ∑' m : ℕ, r ^ m / ((m : ℕ) + 1 : ℝ) := hle_harm
    _ ≤ (1 - r ^ T)⁻¹ * ∑ m : Fin T, r ^ (m : ℕ) / ((m : ℕ) + 1 : ℝ) := hblock
    _ ≤ (Real.exp 1 / (Real.exp 1 - 1)) * ∑ m : Fin T, lam ^ (m : ℕ) / ((m : ℕ) + 1 : ℝ) :=
        mul_le_mul hinv_le hsum_lam (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

/-- Elementary two-sided comparison of `‖1 - r e^{iθ}‖` with `(1 - r) + |θ|` for `r ∈ [0, 1]`
and `|θ| ≤ π`: `(1 / 9) · ((1 - r) + |θ|) ≤ ‖1 - r e^{iθ}‖ ≤ (1 - r) + |θ|`. -/
lemma norm_one_sub_mul_exp_equiv {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hθ : |θ| ≤ Real.pi) :
    (1 / 9 : ℝ) * ((1 - r) + |θ|) ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ∧
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ (1 - r) + |θ| := by
  have hmod_sq :
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * (Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = 1 - r * Real.cos θ := by
      rw [mul_comm Complex.I, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im = -r * Real.sin θ := by
      rw [mul_comm Complex.I, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [hre, him]
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ - 2 * r * hcos
  have hup : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ (1 - r) + |θ| := by
    have hsin_le : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
      have := Real.abs_sin_le_abs (x := θ / 2)
      rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    have hsq : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤ ((1 - r) + |θ|) ^ 2 := by
      rw [hmod_sq]
      have hsin_sq : (Real.sin (θ / 2)) ^ 2 ≤ (|θ| / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (θ / 2))]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      nlinarith [abs_nonneg θ]
    nlinarith [norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))), abs_nonneg θ]
  have hlo : (1 / 9 : ℝ) * ((1 - r) + |θ|) ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
    by_cases hr_half : r ≤ 1 / 2
    · have hpi_lt : Real.pi < 3.5 := lt_trans Real.pi_lt_d2 (by norm_num)
      have h1 : 1 - r ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
        have hsub := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        have hexp_n : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hexp_n, mul_one] at hsub
        exact hsub
      linarith
    · push Not at hr_half
      have hsin_lb : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
        have h1 := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
        have hsin_abs : Real.sin (|θ| / 2) = |Real.sin (θ / 2)| := by
          rcases le_or_gt 0 θ with hpos | hneg
          · rw [abs_of_nonneg hpos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [abs_of_nonneg hpos]))]
          · have hsin_pos : 0 ≤ Real.sin (-(θ / 2)) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg hneg])
            have hsin_le0 : Real.sin (θ / 2) ≤ 0 := by rw [Real.sin_neg] at hsin_pos; linarith
            rw [abs_of_neg hneg, show -θ / 2 = -(θ / 2) by ring, Real.sin_neg, abs_of_nonpos hsin_le0]
        rw [hsin_abs] at h1
        have h2 : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
        linarith
      have hsq : ((1 / 9 : ℝ) * ((1 - r) + |θ|)) ^ 2 ≤
          ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 := by
        rw [hmod_sq]
        have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
        have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
        have hsin_sq : (|θ| / Real.pi) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 := by
          rw [← sq_abs (Real.sin (θ / 2))]
          exact pow_le_pow_left₀ (by positivity) hsin_lb 2
        have hθ_sq : |θ| ^ 2 / 10 ≤ (Real.sin (θ / 2)) ^ 2 := by
          have h1 : |θ| ^ 2 / 10 ≤ |θ| ^ 2 / Real.pi ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos Real.pi_pos) hpi_sq.le
          have h2 : (|θ| / Real.pi) ^ 2 = |θ| ^ 2 / Real.pi ^ 2 := div_pow _ _ 2
          linarith
        nlinarith [sq_nonneg (1 - r), sq_nonneg |θ|, sq_nonneg (1 - r - |θ|)]
      nlinarith [norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))), abs_nonneg θ]
  exact ⟨hlo, hup⟩

/-- Integral quadrant inequality: if `w : ℝ → ℂ` is integrable on `S` against `μ` and lies in the
same closed right-half quadrant (`0 ≤ (w x).re` and either `∀ x ∈ S, 0 ≤ (w x).im` or
`∀ x ∈ S, (w x).im ≤ 0`), then `∫ x in S, ‖w x‖ ∂μ ≤ √2 · ‖∫ x in S, w x ∂μ‖`. -/
lemma quadrant_inequality_setIntegral {S : Set ℝ} (hS : MeasurableSet S) {μ : Measure ℝ}
    {w : ℝ → ℂ} (hw : IntegrableOn w S μ)
    (hre : ∀ x ∈ S, 0 ≤ (w x).re)
    (him : (∀ x ∈ S, 0 ≤ (w x).im) ∨ (∀ x ∈ S, (w x).im ≤ 0)) :
    (∫ x in S, ‖w x‖ ∂μ) ≤ Real.sqrt 2 * ‖∫ x in S, w x ∂μ‖ := by
  have hw_re_int : IntegrableOn (fun x => (w x).re) S μ := Complex.reCLM.integrable_comp hw
  have hw_im_int : IntegrableOn (fun x => (w x).im) S μ := Complex.imCLM.integrable_comp hw
  have hpt : ∀ x ∈ S, ‖w x‖ ≤ (w x).re + |(w x).im| := by
    intro x hx
    have hsq : ‖w x‖ ^ 2 ≤ ((w x).re + |(w x).im|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have habs : |(w x).im| ^ 2 = (w x).im * (w x).im := by rw [sq_abs, sq]
      nlinarith [hre x hx, abs_nonneg (w x).im, habs]
    nlinarith [norm_nonneg (w x), hre x hx, abs_nonneg (w x).im]
  have h1 : (∫ x in S, ‖w x‖ ∂μ) ≤ (∫ x in S, (w x).re ∂μ) + (∫ x in S, |(w x).im| ∂μ) := by
    rw [← integral_add hw_re_int hw_im_int.abs]
    exact setIntegral_mono_on hw.norm (hw_re_int.add hw_im_int.abs) hS hpt
  have hre_eq : (∫ x in S, (w x).re ∂μ) = (∫ x in S, w x ∂μ).re :=
    Complex.reCLM.integral_comp_comm hw
  have him_eq : (∫ x in S, |(w x).im| ∂μ) = |(∫ x in S, w x ∂μ).im| := by
    have him_comm : (∫ x in S, (w x).im ∂μ) = (∫ x in S, w x ∂μ).im :=
      Complex.imCLM.integral_comp_comm hw
    rw [← him_comm]
    rcases him with hpos | hneg
    · rw [setIntegral_congr_fun hS fun x hx => abs_of_nonneg (hpos x hx),
          abs_of_nonneg (setIntegral_nonneg hS hpos)]
    · rw [setIntegral_congr_fun hS fun x hx => abs_of_nonpos (hneg x hx),
          integral_neg, abs_of_nonpos (setIntegral_nonpos hS hneg)]
  have hre_nn : 0 ≤ (∫ x in S, w x ∂μ).re := by
    rw [← hre_eq]; exact setIntegral_nonneg hS hre
  have h2 : (∫ x in S, w x ∂μ).re + |(∫ x in S, w x ∂μ).im| ≤ Real.sqrt 2 * ‖∫ x in S, w x ∂μ‖ := by
    have hsq : ((∫ x in S, w x ∂μ).re + |(∫ x in S, w x ∂μ).im|) ^ 2 ≤
        (Real.sqrt 2 * ‖∫ x in S, w x ∂μ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
      have habs : |(∫ x in S, w x ∂μ).im| ^ 2 = (∫ x in S, w x ∂μ).im * (∫ x in S, w x ∂μ).im := by
        rw [sq_abs, sq]
      nlinarith [sq_nonneg ((∫ x in S, w x ∂μ).re - |(∫ x in S, w x ∂μ).im|), habs]
    have hrhs_nn : 0 ≤ Real.sqrt 2 * ‖∫ x in S, w x ∂μ‖ := by positivity
    nlinarith [hre_nn, abs_nonneg (∫ x in S, w x ∂μ).im, hrhs_nn]
  linarith

/-- Elementary dyadic telescoping construction: given geometric scales `δ_0 = 1 ≥ δ_1 ≥ ⋯ ≥ δ_K > 0`
with `(1/2) δ_k ≤ δ_{k+1} ≤ 2^{-1/2} δ_k` and nonnegative masses `μ₀, m_j`, constructs positive
weights `c_inf > 0` and `v_j ≥ 0` whose partial-fraction sum `Λ(t) = c_inf + ∑ v_j / (δ_{j+1} + t)`
matches `√(Ψ(t))` up to universal constants across all `t ∈ [0, π]`. -/
private lemma cm_blt_telescoping_bounds {K : ℕ} (hK_pos : 1 ≤ K)
    (δ : ℕ → ℝ) (hδ0 : δ 0 = 1) (hδ_pos : ∀ k ≤ K, 0 < δ k)
    (hδ_ratio : ∀ k < K, (1 / 2 : ℝ) * δ k ≤ δ (k + 1) ∧ δ (k + 1) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * δ k)
    (μ₀ : ℝ) (m : Fin K → ℝ) (hμ₀_nn : 0 ≤ μ₀) (hm_nn : ∀ j : Fin K, 0 ≤ m j)
    (hmass_pos : 0 < μ₀ + ∑ j : Fin K, m j) :
    ∃ (c_inf : ℝ) (v : Fin K → ℝ),
      0 < c_inf ∧ (∀ j : Fin K, 0 ≤ v j) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi →
        (1 / (2 * Real.sqrt 2)) * Real.sqrt (μ₀ + ∑ j : Fin K, m j / (δ (j.1 + 1) + t)) ≤
          c_inf + ∑ j : Fin K, v j / (δ (j.1 + 1) + t) ∧
        c_inf + ∑ j : Fin K, v j / (δ (j.1 + 1) + t) ≤
          40 * Real.sqrt (μ₀ + ∑ j : Fin K, m j / (δ (j.1 + 1) + t)) := by
  let A_cum : ℕ → ℝ := fun k => μ₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin K => (j : ℕ) < k), m j / δ (j.1 + 1)
  let B_cum : ℕ → ℝ := fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin K => k ≤ (j : ℕ)), m j
  let Φ : ℕ → ℝ := fun k => A_cum k + B_cum k / δ k
  have hΦ0_eq : Φ 0 = μ₀ + ∑ j : Fin K, m j := by
    have hA0 : A_cum 0 = μ₀ := by simp [A_cum]
    have hB0 : B_cum 0 = ∑ j : Fin K, m j := by
      dsimp [B_cum]; rw [Finset.filter_true_of_mem fun _ _ => Nat.zero_le _]
    dsimp [Φ]; rw [hA0, hB0, hδ0, div_one]
  have hΦ_nn : ∀ k ≤ K, 0 ≤ Φ k := fun k hk => by
    dsimp [Φ, A_cum, B_cum]
    exact add_nonneg (add_nonneg hμ₀_nn (Finset.sum_nonneg fun j _ =>
      div_nonneg (hm_nn j) (hδ_pos (j.1 + 1) (by omega)).le))
      (div_nonneg (Finset.sum_nonneg fun j _ => hm_nn j) (hδ_pos k hk).le)
  have hA_step : ∀ k (hk : k < K), A_cum (k + 1) = A_cum k + m ⟨k, hk⟩ / δ (k + 1) := by
    intro k hk
    dsimp [A_cum]
    have hfilt : Finset.univ.filter (fun j : Fin K => (j : ℕ) < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin K => (j : ℕ) < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    have hnot : (⟨k, hk⟩ : Fin K) ∉ Finset.univ.filter (fun j : Fin K => (j : ℕ) < k) := by simp
    rw [hfilt, Finset.sum_insert hnot]; ring
  have hB_step : ∀ k (hk : k < K), B_cum k = m ⟨k, hk⟩ + B_cum (k + 1) := by
    intro k hk
    dsimp [B_cum]
    have hfilt : Finset.univ.filter (fun j : Fin K => k ≤ (j : ℕ)) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin K => k + 1 ≤ (j : ℕ))) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    have hnot : (⟨k, hk⟩ : Fin K) ∉ Finset.univ.filter (fun j : Fin K => k + 1 ≤ (j : ℕ)) := by simp
    rw [hfilt, Finset.sum_insert hnot]
  have hΦ_step : ∀ k (hk : k < K), Φ (k + 1) = A_cum k + B_cum k / δ (k + 1) := by
    intro k hk
    dsimp [Φ]; rw [hA_step k hk, hB_step k hk, add_div]; ring
  have hδ_le_prev : ∀ k < K, δ (k + 1) ≤ δ k := by
    intro k hk
    have h1 := (hδ_ratio k hk).2
    have hle1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      exact inv_le_one_of_one_le₀ (by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num); rwa [Real.sqrt_one] at this)
    nlinarith [hδ_pos k (by omega)]
  have hΦ_mono : ∀ k < K, Φ k ≤ Φ (k + 1) := by
    intro k hk
    rw [hΦ_step k hk]
    dsimp [Φ]
    have hB_nn : 0 ≤ B_cum k := Finset.sum_nonneg fun _ _ => hm_nn _
    have hdiv := div_le_div_of_nonneg_left hB_nn (hδ_pos (k + 1) (by omega)) (hδ_le_prev k hk)
    linarith
  have hδΦ_anti : ∀ k < K, δ (k + 1) * Φ (k + 1) ≤ δ k * Φ k := by
    intro k hk
    rw [hΦ_step k hk]
    dsimp only [Φ]
    have hδk1_ne : δ (k + 1) ≠ 0 := (hδ_pos (k + 1) (by omega)).ne'
    have hδk_ne : δ k ≠ 0 := (hδ_pos k (by omega)).ne'
    rw [mul_add (δ (k + 1)), mul_div_cancel₀ _ hδk1_ne, mul_add (δ k), mul_div_cancel₀ _ hδk_ne]
    have hA_nn : 0 ≤ A_cum k := add_nonneg hμ₀_nn
      (Finset.sum_nonneg fun j _ => div_nonneg (hm_nn j) (hδ_pos (j.1 + 1) (by omega)).le)
    have hmul := mul_le_mul_of_nonneg_right (hδ_le_prev k hk) hA_nn
    linarith
  let c_inf : ℝ := Real.sqrt (Φ 0)
  let v : Fin K → ℝ := fun j => δ (j.1 + 1) * (Real.sqrt (Φ (j.1 + 1)) - Real.sqrt (Φ j.1))
  have hc_pos : 0 < c_inf := by dsimp [c_inf]; rw [hΦ0_eq]; exact Real.sqrt_pos.mpr hmass_pos
  have hv_nn : ∀ j : Fin K, 0 ≤ v j := fun j =>
    mul_nonneg (hδ_pos (j.1 + 1) (by omega)).le
      (sub_nonneg.mpr (Real.sqrt_le_sqrt (hΦ_mono j.1 j.isLt)))
  have htelescope : ∀ k ≤ K,
      c_inf + ∑ j ∈ Finset.univ.filter (fun j : Fin K => (j : ℕ) < k), v j / δ (j.1 + 1) =
      Real.sqrt (Φ k) := by
    intro k
    induction k with
    | zero => intro _; simp [c_inf]
    | succ k ih =>
      intro hk
      have hfilt : Finset.univ.filter (fun j : Fin K => (j : ℕ) < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin K => (j : ℕ) < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnot : (⟨k, hk⟩ : Fin K) ∉ Finset.univ.filter (fun j : Fin K => (j : ℕ) < k) := by simp
      rw [hfilt, Finset.sum_insert hnot]
      have hterm : v ⟨k, hk⟩ / δ (k + 1) = Real.sqrt (Φ (k + 1)) - Real.sqrt (Φ k) := by
        dsimp [v]; exact mul_div_cancel_left₀ _ (hδ_pos (k + 1) hk).ne'
      rw [hterm]
      linarith [ih (by omega)]
  have htail_v : ∀ k ≤ K,
      ∑ j ∈ Finset.univ.filter (fun j : Fin K => k ≤ (j : ℕ)), v j ≤
      6 * δ k * Real.sqrt (Φ k) := by
    intro k hk
    have hδ_geom : ∀ j ≤ K, k ≤ j → δ j ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (j - k) * δ k := by
      intro j hj hkj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep := (hδ_ratio (k + d) (by omega)).2
        have ih' := ih (by omega) (by omega)
        have hsub : k + (d + 1) - k = (k + d - k) + 1 := by omega
        rw [hsub, pow_succ]
        calc
          δ (k + d + 1) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * δ (k + d) := hstep
          _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + d - k) * δ k) :=
              mul_le_mul_of_nonneg_left ih' (by positivity)
          _ = (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + d - k) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) * δ k := by ring
    have hδΦ_le : ∀ j ≤ K, k ≤ j → δ j * Φ j ≤ δ k * Φ k := by
      intro j hj hkj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      induction d with
      | zero => simp
      | succ d ih => exact (hδΦ_anti (k + d) (by omega)).trans (ih (by omega) (by omega))
    let q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
    have hq_pos : 0 < q := by positivity
    have hq_sq : q ^ 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hq_lt1 : q < 1 := by
      have hq4 : q ^ 4 = 1 / 2 := by
        dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hge
      push Not at hge
      have h1 : (1 : ℝ) ≤ q ^ 4 := one_le_pow₀ hge
      linarith
    have hq_le_6 : q / (1 - q) ≤ 6 := by
      have hq4 : q ^ 4 = 1 / 2 := by
        dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hq_le : q ≤ 6 / 7 := by
        have h1 : (6 / 7 : ℝ) ^ 4 > 1 / 2 := by norm_num
        by_contra hgt; push Not at hgt
        have : (6 / 7 : ℝ) ^ 4 < q ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
        linarith
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hterm_le : ∀ j ∈ Finset.univ.filter (fun j : Fin K => k ≤ (j : ℕ)),
        v j ≤ q ^ ((j : ℕ) + 1 - k) * (δ k * Real.sqrt (Φ k)) := by
      intro j hj
      have hkj : k ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
      have hv_le : v j ≤ δ (j.1 + 1) * Real.sqrt (Φ (j.1 + 1)) := by
        dsimp [v]
        have hnn : 0 ≤ Real.sqrt (Φ j.1) := Real.sqrt_nonneg _
        nlinarith [hδ_pos (j.1 + 1) (by omega)]
      have h1 : δ (j.1 + 1) * Real.sqrt (Φ (j.1 + 1)) =
          Real.sqrt (δ (j.1 + 1)) * Real.sqrt (δ (j.1 + 1) * Φ (j.1 + 1)) := by
        rw [Real.sqrt_mul (hδ_pos (j.1 + 1) (by omega)).le, ← mul_assoc,
            Real.mul_self_sqrt (hδ_pos (j.1 + 1) (by omega)).le]
      have h2 : Real.sqrt (δ (j.1 + 1) * Φ (j.1 + 1)) ≤ Real.sqrt (δ k * Φ k) :=
        Real.sqrt_le_sqrt (hδΦ_le (j.1 + 1) (by omega) (by omega))
      have h3 : Real.sqrt (δ (j.1 + 1)) ≤ q ^ (j.1 + 1 - k) * Real.sqrt (δ k) := by
        have hdg := hδ_geom (j.1 + 1) (by omega) (by omega)
        rw [← hq_sq, ← pow_mul, mul_comm 2, pow_mul] at hdg
        have hrt := Real.sqrt_le_sqrt hdg
        rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hq_pos.le _)] at hrt
      calc
        v j ≤ Real.sqrt (δ (j.1 + 1)) * Real.sqrt (δ (j.1 + 1) * Φ (j.1 + 1)) := by linarith
        _ ≤ (q ^ (j.1 + 1 - k) * Real.sqrt (δ k)) * Real.sqrt (δ k * Φ k) :=
            mul_le_mul h3 h2 (Real.sqrt_nonneg _) (by positivity)
        _ = q ^ (j.1 + 1 - k) * (δ k * Real.sqrt (Φ k)) := by
            rw [Real.sqrt_mul (hδ_pos k hk).le]
            have hsq := Real.mul_self_sqrt (hδ_pos k hk).le
            linear_combination q ^ (j.1 + 1 - k) * Real.sqrt (Φ k) * hsq
    let fIdx : Fin K → ℕ := fun j => (j : ℕ) - k
    have hf_inj : Set.InjOn fIdx (Finset.univ.filter (fun j : Fin K => k ≤ (j : ℕ)) : Set _) := by
      intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      dsimp [fIdx] at h; exact Fin.ext (by omega)
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin K => k ≤ (j : ℕ)), v j
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin K => k ≤ (j : ℕ)),
            q ^ ((j : ℕ) + 1 - k) * (δ k * Real.sqrt (Φ k)) := Finset.sum_le_sum hterm_le
      _ = (∑ j ∈ Finset.univ.filter (fun j : Fin K => k ≤ (j : ℕ)), q * q ^ ((j : ℕ) - k)) *
            (δ k * Real.sqrt (Φ k)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hkj : k ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
          have hexp : (j : ℕ) + 1 - k = ((j : ℕ) - k) + 1 := by omega
          rw [hexp, pow_succ]; ring
      _ = (q * ∑ m ∈ Finset.image fIdx (Finset.univ.filter (fun j : Fin K => k ≤ (j : ℕ))), q ^ m) *
            (δ k * Real.sqrt (Φ k)) := by
          rw [Finset.mul_sum, Finset.sum_image hf_inj]
      _ ≤ (q * ∑' m : ℕ, q ^ m) * (δ k * Real.sqrt (Φ k)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hq_pos.le)
            (mul_nonneg (hδ_pos k hk).le (Real.sqrt_nonneg _))
          exact (summable_geometric_of_lt_one hq_pos.le hq_lt1).sum_le_tsum _
            (fun _ _ => pow_nonneg hq_pos.le _)
      _ = (q / (1 - q)) * (δ k * Real.sqrt (Φ k)) := by
          rw [tsum_geometric_of_lt_one hq_pos.le hq_lt1, div_eq_mul_inv]
      _ ≤ 6 * (δ k * Real.sqrt (Φ k)) :=
          mul_le_mul_of_nonneg_right hq_le_6 (mul_nonneg (hδ_pos k hk).le (Real.sqrt_nonneg _))
      _ = 6 * δ k * Real.sqrt (Φ k) := by ring
  let Ψ : ℝ → ℝ := fun t => μ₀ + ∑ j : Fin K, m j / (δ (j.1 + 1) + t)
  let Λ : ℝ → ℝ := fun t => c_inf + ∑ j : Fin K, v j / (δ (j.1 + 1) + t)
  refine ⟨c_inf, v, hc_pos, hv_nn, fun t ht0 htpi => ?_⟩
  change (1 / (2 * Real.sqrt 2)) * Real.sqrt (Ψ t) ≤ Λ t ∧ Λ t ≤ 40 * Real.sqrt (Ψ t)
  have hδ_anti_all : ∀ a b : ℕ, a ≤ b → b ≤ K → δ b ≤ δ a := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0' : a = 0 := by omega
      subst ha0'; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (hδ_le_prev b (by omega)).trans (ih (by omega) (by omega))
  by_cases ht1 : 1 ≤ t
  · -- Case A: `1 ≤ t ≤ π`.
    have hΨ_lo : Φ 0 / (1 + Real.pi) ≤ Ψ t := by
      rw [hΦ0_eq, add_div]
      refine add_le_add ?_ ?_
      · exact div_le_self hμ₀_nn (by linarith [Real.pi_pos])
      · rw [Finset.sum_div]
        refine Finset.sum_le_sum fun j _ => ?_
        refine div_le_div_of_nonneg_left (hm_nn j) (by linarith [hδ_pos (j.1 + 1) (by omega)]) ?_
        have hle1 : δ (j.1 + 1) ≤ 1 := by
          have := hδ_anti_all 0 (j.1 + 1) (Nat.zero_le _) (by omega); simpa [hδ0] using this
        linarith
    have hΨ_hi : Ψ t ≤ Φ 0 := by
      rw [hΦ0_eq]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
      exact div_le_self (hm_nn j) (by linarith [hδ_pos (j.1 + 1) (by omega)])
    have hΛ_lo : Real.sqrt (Φ 0) ≤ Λ t := by
      dsimp [Λ, c_inf]
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        div_nonneg (hv_nn j) (by linarith [hδ_pos (j.1 + 1) (by omega)] : 0 ≤ δ (j.1 + 1) + t)]
    have hΛ_hi : Λ t ≤ 7 * Real.sqrt (Φ 0) := by
      have htail0 := htail_v 0 (Nat.zero_le K)
      have hfilt0 : Finset.univ.filter (fun j : Fin K => 0 ≤ (j : ℕ)) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ => Nat.zero_le _
      rw [hfilt0, hδ0, mul_one] at htail0
      have hsum_le : ∑ j : Fin K, v j / (δ (j.1 + 1) + t) ≤ ∑ j : Fin K, v j :=
        Finset.sum_le_sum fun j _ => div_le_self (hv_nn j) (by linarith [hδ_pos (j.1 + 1) (by omega)])
      dsimp [Λ, c_inf]; linarith
    have hrt_pi : Real.sqrt (1 + Real.pi) ≤ 3 := by
      have h1 : 1 + Real.pi ≤ 3 ^ 2 := by linarith [Real.pi_lt_four]
      have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by norm_num)] at this
    have hΦ0_le : Real.sqrt (Φ 0) ≤ 3 * Real.sqrt (Ψ t) := by
      have hrt := Real.sqrt_le_sqrt hΨ_lo
      rw [Real.sqrt_div (hΦ_nn 0 (Nat.zero_le K))] at hrt
      have hpos : 0 < Real.sqrt (1 + Real.pi) := Real.sqrt_pos.mpr (by linarith [Real.pi_pos])
      have h2 := (div_le_iff₀ hpos).mp hrt
      calc
        Real.sqrt (Φ 0) ≤ Real.sqrt (Ψ t) * Real.sqrt (1 + Real.pi) := h2
        _ ≤ Real.sqrt (Ψ t) * 3 := mul_le_mul_of_nonneg_left hrt_pi (Real.sqrt_nonneg _)
        _ = 3 * Real.sqrt (Ψ t) := mul_comm _ _
    refine ⟨?_, by linarith⟩
    have hrt := Real.sqrt_le_sqrt hΨ_hi
    have h2ge : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by
      have : 1 ≤ Real.sqrt 2 := by have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num); rwa [Real.sqrt_one] at this
      linarith
    have hinv_le1 : 1 / (2 * Real.sqrt 2) ≤ 1 := (div_le_one (by positivity)).mpr h2ge
    calc
      (1 / (2 * Real.sqrt 2)) * Real.sqrt (Ψ t)
        ≤ 1 * Real.sqrt (Φ 0) := mul_le_mul hinv_le1 hrt (Real.sqrt_nonneg _) zero_le_one
      _ = Real.sqrt (Φ 0) := one_mul _
      _ ≤ Λ t := hΛ_lo
  · push Not at ht1
    by_cases htK : t ≤ δ K
    · -- Case B: `0 ≤ t ≤ δ K`.
      have hΨ_lo : Φ K / 2 ≤ Ψ t := by
        have hBK : B_cum K = 0 := by
          dsimp [B_cum]
          refine Finset.sum_eq_zero fun j hj => ?_
          have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega
        have hAK : A_cum K = μ₀ + ∑ j : Fin K, m j / δ (j.1 + 1) := by
          dsimp [A_cum]; rw [Finset.filter_true_of_mem fun j _ => j.isLt]
        dsimp [Φ]; rw [hBK, zero_div, add_zero, hAK, add_div, Finset.sum_div]
        refine add_le_add (by linarith) (Finset.sum_le_sum fun j _ => ?_)
        rw [div_div]
        refine div_le_div_of_nonneg_left (hm_nn j) (by linarith [hδ_pos (j.1 + 1) (by omega)]) ?_
        have := hδ_anti_all (j.1 + 1) K (by omega) le_rfl
        linarith
      have hΨ_hi : Ψ t ≤ Φ K := by
        have hBK : B_cum K = 0 := by
          dsimp [B_cum]
          refine Finset.sum_eq_zero fun j hj => ?_
          have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega
        have hAK : A_cum K = μ₀ + ∑ j : Fin K, m j / δ (j.1 + 1) := by
          dsimp [A_cum]; rw [Finset.filter_true_of_mem fun j _ => j.isLt]
        dsimp [Φ]; rw [hBK, zero_div, add_zero, hAK]
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
        exact div_le_div_of_nonneg_left (hm_nn j) (hδ_pos (j.1 + 1) (by omega)) (by linarith)
      have htelK : c_inf + ∑ j : Fin K, v j / δ (j.1 + 1) = Real.sqrt (Φ K) := by
        have h := htelescope K le_rfl
        rwa [Finset.filter_true_of_mem fun j _ => j.isLt] at h
      have hΛ_lo : (1 / 2) * Real.sqrt (Φ K) ≤ Λ t := by
        rw [← htelK, mul_add, Finset.mul_sum]
        refine add_le_add (by linarith [hc_pos]) (Finset.sum_le_sum fun j _ => ?_)
        have : (1 / 2) * (v j / δ (j.1 + 1)) = v j / (2 * δ (j.1 + 1)) := by ring
        rw [this]
        refine div_le_div_of_nonneg_left (hv_nn j) (by linarith [hδ_pos (j.1 + 1) (by omega)]) ?_
        have := hδ_anti_all (j.1 + 1) K (by omega) le_rfl
        linarith
      have hΛ_hi : Λ t ≤ Real.sqrt (Φ K) := by
        rw [← htelK]
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
        exact div_le_div_of_nonneg_left (hv_nn j) (hδ_pos (j.1 + 1) (by omega)) (by linarith)
      have hrt_lo : Real.sqrt (Ψ t) ≤ Real.sqrt (Φ K) := Real.sqrt_le_sqrt hΨ_hi
      have hrt_hi : Real.sqrt (Φ K) ≤ Real.sqrt 2 * Real.sqrt (Ψ t) := by
        have hrt := Real.sqrt_le_sqrt hΨ_lo
        rw [Real.sqrt_div (hΦ_nn K le_rfl)] at hrt
        have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        exact (div_le_iff₀ hpos).mp hrt |>.trans_eq (mul_comm _ _)
      have hsq2_le : Real.sqrt 2 ≤ 2 := by
        have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num); rwa [Real.sqrt_sq (by norm_num)] at this
      have h1 : 1 / (2 * Real.sqrt 2) ≤ 1 / 2 := by
        have : (1 : ℝ) ≤ Real.sqrt 2 := by
          have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num); rwa [Real.sqrt_one] at this
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      refine ⟨?_, ?_⟩
      · calc
          (1 / (2 * Real.sqrt 2)) * Real.sqrt (Ψ t)
            ≤ (1 / 2) * Real.sqrt (Φ K) := mul_le_mul h1 hrt_lo (Real.sqrt_nonneg _) (by norm_num)
          _ ≤ Λ t := hΛ_lo
      · calc
          Λ t ≤ Real.sqrt (Φ K) := hΛ_hi
          _ ≤ Real.sqrt 2 * Real.sqrt (Ψ t) := hrt_hi
          _ ≤ 40 * Real.sqrt (Ψ t) := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    · -- Case C: `δ K < t < 1 = δ 0`, so there exists `k < K` with `δ (k + 1) < t ≤ δ k`!
      push Not at htK
      have hex_k : ∃ k : Fin K, δ (k.1 + 1) < t ∧ t ≤ δ k.1 := by
        let S := Finset.univ.filter (fun k : Fin K => t ≤ δ k.1)
        have h0_mem : (⟨0, hK_pos⟩ : Fin K) ∈ S := by simp [S, hδ0, ht1.le]
        have hS_ne : S.Nonempty := ⟨⟨0, hK_pos⟩, h0_mem⟩
        let kmax := S.max' hS_ne
        have hkmax_le : t ≤ δ kmax.1 := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
        refine ⟨kmax, ?_, hkmax_le⟩
        by_cases hk1 : kmax.1 + 1 < K
        · by_contra hle; push Not at hle
          have hmem : (⟨kmax.1 + 1, hk1⟩ : Fin K) ∈ S := by simp [S, hle]
          have := S.le_max' ⟨kmax.1 + 1, hk1⟩ hmem
          have : kmax.1 + 1 ≤ kmax.1 := this
          omega
        · have hk_eq : kmax.1 + 1 = K := by omega
          rwa [hk_eq]
      obtain ⟨⟨k, hkK⟩, ht_gt, ht_le⟩ := hex_k
      have ht_ge_half : (1 / 2 : ℝ) * δ k < t := lt_of_le_of_lt (hδ_ratio k hkK).1 ht_gt
      have ht_pos : 0 < t := lt_trans (hδ_pos (k + 1) (by omega)) ht_gt
      let Slt := Finset.univ.filter (fun j : Fin K => (j : ℕ) < k)
      let Sge := Finset.univ.filter (fun j : Fin K => k ≤ (j : ℕ))
      have hdisj : Disjoint Slt Sge := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Slt, Sge, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : Slt ∪ Sge = Finset.univ := by
        ext j; simp only [Slt, Sge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact lt_or_ge _ _
      have hΨ_split : Ψ t = μ₀ + (∑ j ∈ Slt, m j / (δ (j.1 + 1) + t)) + ∑ j ∈ Sge, m j / (δ (j.1 + 1) + t) := by
        dsimp [Ψ]; rw [← hunion, Finset.sum_union hdisj, add_assoc]
      have hΛ_split : Λ t = c_inf + (∑ j ∈ Slt, v j / (δ (j.1 + 1) + t)) + ∑ j ∈ Sge, v j / (δ (j.1 + 1) + t) := by
        dsimp [Λ]; rw [← hunion, Finset.sum_union hdisj, add_assoc]
      have hΨ_lo : Φ k / 2 ≤ Ψ t := by
        rw [hΨ_split]
        have hΦ_eq : Φ k / 2 = μ₀ / 2 + (∑ j ∈ Slt, m j / (δ (j.1 + 1) * 2)) + ∑ j ∈ Sge, m j / (δ k * 2) := by
          dsimp [Φ, A_cum, B_cum]
          rw [add_div, add_div, Finset.sum_div, div_div, Finset.sum_div]
          congr 1; congr 1
          refine Finset.sum_congr rfl fun j _ => div_div _ _ _
        rw [hΦ_eq]
        refine add_le_add (add_le_add (by linarith) ?_) ?_
        · refine Finset.sum_le_sum fun j hj => ?_
          have hjk : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
          refine div_le_div_of_nonneg_left (hm_nn j) (by linarith [hδ_pos (j.1 + 1) (by omega)]) ?_
          have := hδ_anti_all (j.1 + 1) k (by omega) (by omega)
          linarith
        · refine Finset.sum_le_sum fun j hj => ?_
          have hkj : k ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
          refine div_le_div_of_nonneg_left (hm_nn j) (by linarith [hδ_pos (j.1 + 1) (by omega)]) ?_
          have hδj : δ (j.1 + 1) ≤ δ (k + 1) := hδ_anti_all (k + 1) (j.1 + 1) (by omega) (by omega)
          have := hδ_le_prev k hkK
          linarith
      have hΨ_hi : Ψ t ≤ 2 * Φ k := by
        rw [hΨ_split]
        have hΦ_eq : Φ k = (μ₀ + ∑ j ∈ Slt, m j / δ (j.1 + 1)) + (∑ j ∈ Sge, m j) / δ k := rfl
        have h1 : ∑ j ∈ Slt, m j / (δ (j.1 + 1) + t) ≤ ∑ j ∈ Slt, m j / δ (j.1 + 1) :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left (hm_nn j) (hδ_pos (j.1 + 1) (by omega)) (by linarith)
        have h2 : ∑ j ∈ Sge, m j / (δ (j.1 + 1) + t) ≤ 2 * ((∑ j ∈ Sge, m j) / δ k) := by
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have h3 : m j / (δ (j.1 + 1) + t) ≤ m j / ((1 / 2 : ℝ) * δ k) :=
            div_le_div_of_nonneg_left (hm_nn j) (by linarith [hδ_pos k (by omega)])
              (by linarith [hδ_pos (j.1 + 1) (by omega)])
          have h4 : m j / ((1 / 2 : ℝ) * δ k) = 2 * (m j / δ k) := by ring
          linarith
        have hA_nn : 0 ≤ μ₀ + ∑ j ∈ Slt, m j / δ (j.1 + 1) :=
          add_nonneg hμ₀_nn (Finset.sum_nonneg fun j _ => div_nonneg (hm_nn j) (hδ_pos (j.1 + 1) (by omega)).le)
        linarith
      have hΛ_lo : (1 / 2) * Real.sqrt (Φ k) ≤ Λ t := by
        rw [← htelescope k (by omega), mul_add, Finset.mul_sum, hΛ_split]
        have hge_nn : 0 ≤ ∑ j ∈ Sge, v j / (δ (j.1 + 1) + t) :=
          Finset.sum_nonneg fun j _ => div_nonneg (hv_nn j) (by linarith [hδ_pos (j.1 + 1) (by omega)])
        have hlt_le : ∑ j ∈ Slt, (1 / 2) * (v j / δ (j.1 + 1)) ≤ ∑ j ∈ Slt, v j / (δ (j.1 + 1) + t) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
          have : (1 / 2) * (v j / δ (j.1 + 1)) = v j / (2 * δ (j.1 + 1)) := by ring
          rw [this]
          refine div_le_div_of_nonneg_left (hv_nn j) (by linarith [hδ_pos (j.1 + 1) (by omega)]) ?_
          have := hδ_anti_all (j.1 + 1) k (by omega) (by omega)
          linarith
        have hlt_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin K => (j : ℕ) < k), (1 / 2 : ℝ) * (v j / δ (j.1 + 1)) =
            ∑ j ∈ Slt, (1 / 2) * (v j / δ (j.1 + 1)) := rfl
        linarith [hc_pos]
      have hΛ_hi : Λ t ≤ 13 * Real.sqrt (Φ k) := by
        rw [hΛ_split]
        have h1 : c_inf + ∑ j ∈ Slt, v j / (δ (j.1 + 1) + t) ≤ Real.sqrt (Φ k) := by
          rw [← htelescope k (by omega)]
          refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
          exact div_le_div_of_nonneg_left (hv_nn j) (hδ_pos (j.1 + 1) (by omega)) (by linarith)
        have h2 : ∑ j ∈ Sge, v j / (δ (j.1 + 1) + t) ≤ 12 * Real.sqrt (Φ k) := by
          calc
            ∑ j ∈ Sge, v j / (δ (j.1 + 1) + t)
              ≤ ∑ j ∈ Sge, v j / ((1 / 2 : ℝ) * δ k) :=
                Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left (hv_nn j)
                  (by linarith [hδ_pos k (by omega)]) (by linarith [hδ_pos (j.1 + 1) (by omega)])
            _ = (∑ j ∈ Sge, v j) / ((1 / 2 : ℝ) * δ k) := (Finset.sum_div _ _ _).symm
            _ ≤ (6 * δ k * Real.sqrt (Φ k)) / ((1 / 2 : ℝ) * δ k) :=
                div_le_div_of_nonneg_right (htail_v k (by omega)) (by linarith [hδ_pos k (by omega)])
            _ = 12 * Real.sqrt (Φ k) := by
                have hne : δ k ≠ 0 := (hδ_pos k (by omega)).ne'
                field_simp [hne]; ring
        linarith
      have hrt_lo : Real.sqrt (Ψ t) ≤ Real.sqrt 2 * Real.sqrt (Φ k) := by
        have := Real.sqrt_le_sqrt hΨ_hi; rwa [Real.sqrt_mul (by norm_num)] at this
      have hrt_hi : Real.sqrt (Φ k) ≤ Real.sqrt 2 * Real.sqrt (Ψ t) := by
        have hrt := Real.sqrt_le_sqrt hΨ_lo
        rw [Real.sqrt_div (hΦ_nn k (by omega))] at hrt
        exact (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp hrt |>.trans_eq (mul_comm _ _)
      have hsq2_le : Real.sqrt 2 ≤ 2 := by
        have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num); rwa [Real.sqrt_sq (by norm_num)] at this
      refine ⟨?_, by nlinarith [Real.sqrt_nonneg (Ψ t)]⟩
      have hdiv_le : Real.sqrt (Ψ t) / (2 * Real.sqrt 2) ≤ (1 / 2) * Real.sqrt (Φ k) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg (Φ k), Real.sqrt_nonneg (Ψ t)]
      have : (1 / (2 * Real.sqrt 2)) * Real.sqrt (Ψ t) = Real.sqrt (Ψ t) / (2 * Real.sqrt 2) := by ring
      linarith

/-- Pointwise two-sided comparison of a positive-pole BLT symbol `L(e^{iθ'})` against its real
partial-fraction proxy `c_inf + ∑ v_j / ((1 - λ_j) + |θ'|)` for `|θ'| ≤ π`. -/
private lemma bltSymbol_norm_equiv_partialFraction {K : ℕ}
    (c_inf : ℝ) (v lam : Fin K → ℝ) (hc_pos : 0 < c_inf)
    (hv_nn : ∀ j : Fin K, 0 ≤ v j) (hlam_01 : ∀ j : Fin K, 0 < lam j ∧ lam j < 1)
    {θ' : ℝ} (hθ'_pi : |θ'| ≤ Real.pi) :
    (1 / Real.sqrt 2) * (c_inf + ∑ j : Fin K, v j / ((1 - lam j) + |θ'|)) ≤
      ‖bltSymbol c_inf v lam (Complex.exp (Complex.I * (θ' : ℂ)))‖ ∧
    ‖bltSymbol c_inf v lam (Complex.exp (Complex.I * (θ' : ℂ)))‖ ≤
      9 * (c_inf + ∑ j : Fin K, v j / ((1 - lam j) + |θ'|)) := by
  let w : Option (Fin K) → ℂ
    | none => (c_inf : ℂ)
    | some j => (v j : ℂ) / ((1 : ℂ) - (lam j : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))
  have hsum_w : ∑ o : Option (Fin K), w o = bltSymbol c_inf v lam (Complex.exp (Complex.I * (θ' : ℂ))) := by
    rw [Fintype.sum_option]; rfl
  have hw_re : ∀ o : Option (Fin K), 0 ≤ (w o).re := by
    rintro (_ | j)
    · simpa [w] using hc_pos.le
    · dsimp [w]
      rw [div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.inv_re]
      have h1 : ((1 : ℂ) - (lam j : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))).re = 1 - lam j * Real.cos θ' := by
        rw [mul_comm Complex.I, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      rw [h1]
      exact mul_nonneg (hv_nn j) (div_nonneg (by nlinarith [(hlam_01 j).1, (hlam_01 j).2, Real.cos_le_one θ'])
        (Complex.normSq_nonneg _))
  have hw_im : (∀ o : Option (Fin K), 0 ≤ (w o).im) ∨ (∀ o : Option (Fin K), (w o).im ≤ 0) := by
    have him_j : ∀ j : Fin K, (w (some j)).im =
        v j * (lam j * Real.sin θ') / Complex.normSq ((1 : ℂ) - (lam j : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) := by
      intro j; dsimp [w]
      rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im]
      have h1 : ((1 : ℂ) - (lam j : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))).im = -(lam j * Real.sin θ') := by
        rw [mul_comm Complex.I, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [h1]; ring
    rcases le_or_gt 0 (Real.sin θ') with hpos | hneg
    · left; rintro (_ | j)
      · simp [w]
      · rw [him_j j]; exact div_nonneg (mul_nonneg (hv_nn j) (mul_nonneg (hlam_01 j).1.le hpos)) (Complex.normSq_nonneg _)
    · right; rintro (_ | j)
      · simp [w]
      · rw [him_j j]; exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hv_nn j) (mul_nonpos_of_nonneg_of_nonpos (hlam_01 j).1.le hneg.le))
          (Complex.normSq_nonneg _)
  have hquad := quadrant_inequality_sum w hw_re hw_im
  rw [hsum_w] at hquad
  have hsum_norm : ∑ o : Option (Fin K), ‖w o‖ =
      c_inf + ∑ j : Fin K, v j / ‖(1 : ℂ) - (lam j : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖ := by
    rw [Fintype.sum_option]
    congr 1
    · simp [w, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [w, Complex.norm_real, Real.norm_of_nonneg (hv_nn j)]
  have hterm_comp : ∀ j : Fin K,
      v j / ((1 - lam j) + |θ'|) ≤ v j / ‖(1 : ℂ) - (lam j : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖ ∧
      v j / ‖(1 : ℂ) - (lam j : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖ ≤ 9 * (v j / ((1 - lam j) + |θ'|)) := by
    intro j
    have heq := norm_one_sub_mul_exp_equiv (hlam_01 j).1.le (hlam_01 j).2.le hθ'_pi
    have hpos : 0 < ‖(1 : ℂ) - (lam j : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖ :=
      lt_of_lt_of_le (by linarith [(hlam_01 j).2, abs_nonneg θ']) heq.1
    refine ⟨div_le_div_of_nonneg_left (hv_nn j) hpos heq.2, ?_⟩
    have h1 := div_le_div_of_nonneg_left (hv_nn j) (by linarith [(hlam_01 j).2, abs_nonneg θ']) heq.1
    have h2 : v j / ((1 / 9 : ℝ) * ((1 - lam j) + |θ'|)) = 9 * (v j / ((1 - lam j) + |θ'|)) := by
      rw [div_mul_eq_div_div]; ring
    linarith
  have hlo_sum : c_inf + ∑ j : Fin K, v j / ((1 - lam j) + |θ'|) ≤ ∑ o : Option (Fin K), ‖w o‖ := by
    rw [hsum_norm]; exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => (hterm_comp j).1)
  have hhi_sum : ∑ o : Option (Fin K), ‖w o‖ ≤ 9 * (c_inf + ∑ j : Fin K, v j / ((1 - lam j) + |θ'|)) := by
    rw [hsum_norm, mul_add, Finset.mul_sum]
    exact add_le_add (by linarith [hc_pos]) (Finset.sum_le_sum fun j _ => (hterm_comp j).2)
  have hL_le : ‖bltSymbol c_inf v lam (Complex.exp (Complex.I * (θ' : ℂ)))‖ ≤ ∑ o : Option (Fin K), ‖w o‖ := by
    rw [← hsum_w]; exact norm_sum_le _ _
  refine ⟨?_, hL_le.trans hhi_sum⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [one_div, inv_mul_le_iff₀ hsq2_pos]
  exact hlo_sum.trans hquad

/-- Continuity and `L¹([0, 2π])` harmonic-weight bound for the clipped Stieltjes envelope
`M_env θ = ‖∫ x ∈ [0, 1], (1 - min(x, 1 - 1/T) e^{iθ})⁻¹ dμ(x)‖`. -/
private lemma stieltjes_envelope_L1_le {T : ℕ} (hT : 2 ≤ T) (a : ℕ → ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (ha_int : ∀ k < T, a k = ∫ x in Set.Icc (0 : ℝ) 1, x ^ k ∂μ) :
    let γ : ℝ := 1 - 1 / (T : ℝ)
    let M_env : ℝ → ℝ := fun θ =>
      ‖∫ x in Set.Icc (0 : ℝ) 1, ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))⁻¹ ∂μ‖
    Continuous M_env ∧
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), M_env θ ≤
      (Real.exp 1 / (Real.exp 1 - 1)) * harmonicWeight T a := by
  intro γ M_env
  have hT_pos : 0 < T := by omega
  have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hγ_nn : 0 ≤ γ := by
    dsimp [γ]
    have : 1 / (T : ℝ) ≤ 1 := by rw [div_le_one hT_posR]; exact_mod_cast (by omega : 1 ≤ T)
    linarith
  have hden_lb : ∀ (x : ℝ) (θ : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      1 / (T : ℝ) ≤ ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
    intro x θ hx
    have hmin_nn : 0 ≤ min x γ := le_min hx.1 hγ_nn
    have hmin_le : min x γ ≤ γ := min_le_right _ _
    have hexp1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    have hsub := norm_sub_norm_le (1 : ℂ) (((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmin_nn, hexp1, mul_one] at hsub
    dsimp [γ] at hmin_le; linarith
  have hF_int_on : ∀ θ : ℝ, IntegrableOn
      (fun x : ℝ => ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))⁻¹)
      (Set.Icc (0 : ℝ) 1) μ := by
    intro θ
    refine (ContinuousOn.inv₀ ?_ fun x hx => ?_).integrableOn_compact isCompact_Icc
    · exact continuousOn_const.sub ((Complex.continuous_ofReal.comp
        (continuous_id.min continuous_const)).continuousOn.mul continuousOn_const)
    · exact norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hden_lb x θ hx)).ne'
  have hM_cont : Continuous M_env := by
    have hF_cont : Continuous (fun θ : ℝ =>
        ∫ x in Set.Icc (0 : ℝ) 1, ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))⁻¹ ∂μ) := by
      refine continuous_of_dominated (μ := μ.restrict (Set.Icc (0 : ℝ) 1))
        (bound := fun _ => (T : ℝ)) ?_ ?_ (integrableOn_const (measure_ne_top μ _)) ?_
      · intro θ; exact (hF_int_on θ).aestronglyMeasurable
      · intro θ
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [norm_inv]
        have h1 := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (T : ℝ)) (hden_lb x θ hx)
        simpa [one_div] using h1
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        have hne : ∀ θ : ℝ, (1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
          fun θ => norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hden_lb x θ hx)).ne'
        exact Continuous.inv₀ (by fun_prop) hne
    exact hF_cont.norm
  refine ⟨hM_cont, ?_⟩
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let μθ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let μx : Measure ℝ := μ.restrict (Set.Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μθ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μx := ⟨by simp [μx, measure_lt_top μ _]⟩
  let Kker : ℝ → ℝ → ℝ := fun θ x =>
    ‖(1 : ℂ) - ((max 0 (min x γ) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹
  have hKker_eq_on : ∀ θ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Kker θ x = ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹ := by
    intro θ x hx
    dsimp [Kker]
    rw [max_eq_right (le_min hx.1 hγ_nn)]
  have hK_int : Integrable (Function.uncurry Kker) (μθ.prod μx) := by
    have hmeas_K : AEStronglyMeasurable (Function.uncurry Kker) (μθ.prod μx) :=
      (Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ =>
        ‖(1 : ℂ) - ((max 0 (min p.2 γ) : ℝ) : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))‖)).inv.aestronglyMeasurable
    refine Integrable.of_bound hmeas_K (T : ℝ) (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry, Kker]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hcl_nn : 0 ≤ max 0 (min p.2 γ) := le_max_left _ _
    have hcl_le : max 0 (min p.2 γ) ≤ γ := max_le hγ_nn (min_le_right _ _)
    have hexp1 : ‖Complex.exp (Complex.I * (p.1 : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I p.1
    have hsub := norm_sub_norm_le (1 : ℂ) (((max 0 (min p.2 γ) : ℝ) : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ)))
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcl_nn, hexp1, mul_one] at hsub
    have hden : 1 / (T : ℝ) ≤ ‖(1 : ℂ) - ((max 0 (min p.2 γ) : ℝ) : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))‖ := by
      dsimp [γ] at hcl_le; linarith
    have hbound := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (T : ℝ)) hden
    simpa [one_div] using hbound
  have hM_le_fubini :
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), M_env θ ≤
      ∫ x in Set.Icc (0 : ℝ) 1,
        ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Kker θ x) ∂μ := by
    rw [intervalIntegral.integral_of_le h2pi_pos.le]
    have hpt : ∀ θ : ℝ, M_env θ ≤ ∫ x, Kker θ x ∂μx := fun θ => by
      have h1 : M_env θ ≤ ∫ x in Set.Icc (0 : ℝ) 1,
          ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹ ∂μ := by
        simpa [M_env, norm_inv] using norm_integral_le_integral_norm
          (f := fun x : ℝ => ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))⁻¹) (μ := μx)
      have h2 : ∫ x in Set.Icc (0 : ℝ) 1,
          ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹ ∂μ =
          ∫ x in Set.Icc (0 : ℝ) 1, Kker θ x ∂μ :=
        setIntegral_congr_fun measurableSet_Icc fun x hx => (hKker_eq_on θ x hx).symm
      exact h1.trans_eq h2
    have hswap := MeasureTheory.integral_integral_swap hK_int
    have h1 : ∫ θ, M_env θ ∂μθ ≤ ∫ θ, (∫ x, Kker θ x ∂μx) ∂μθ :=
      integral_mono (hM_cont.integrableOn_Ioc) hK_int.integral_prod_left hpt
    rw [hswap] at h1
    calc
      (1 / (2 * Real.pi)) * ∫ θ, M_env θ ∂μθ
        ≤ (1 / (2 * Real.pi)) * ∫ x, (∫ θ, Kker θ x ∂μθ) ∂μx :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ∫ x, ((1 / (2 * Real.pi)) * ∫ θ, Kker θ x ∂μθ) ∂μx := (integral_const_mul _ _).symm
      _ = ∫ x in Set.Icc (0 : ℝ) 1,
            ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Kker θ x) ∂μ := by
          simp_rw [intervalIntegral.integral_of_le h2pi_pos.le]; rfl
  have hH_int :
      harmonicWeight T a = ∫ x in Set.Icc (0 : ℝ) 1, (∑ k : Fin T, x ^ (k : ℕ) / ((k : ℕ) + 1 : ℝ)) ∂μ := by
    unfold harmonicWeight
    have hterm : ∀ k : Fin T, a (k : ℕ) / ((k : ℕ) + 1 : ℝ) =
        ∫ x in Set.Icc (0 : ℝ) 1, x ^ (k : ℕ) / ((k : ℕ) + 1 : ℝ) ∂μ := fun k => by
      rw [ha_int k.1 k.isLt, integral_div]
    simp_rw [hterm]
    have hsum_int : ∀ S : Finset (Fin T),
        (∑ k ∈ S, ∫ x in Set.Icc (0 : ℝ) 1, x ^ (k : ℕ) / ((k : ℕ) + 1 : ℝ) ∂μ) =
        ∫ x in Set.Icc (0 : ℝ) 1, (∑ k ∈ S, x ^ (k : ℕ) / ((k : ℕ) + 1 : ℝ)) ∂μ := by
      intro S; classical
      induction S using Finset.induction with
      | empty => simp
      | @insert k S hk ih =>
        rw [Finset.sum_insert hk, ih]
        have h1 : IntegrableOn (fun x : ℝ => x ^ (k : ℕ) / ((k : ℕ) + 1 : ℝ)) (Set.Icc (0 : ℝ) 1) μ :=
          ((continuousOn_pow k.1).div_const _).integrableOn_compact isCompact_Icc
        have h2 : IntegrableOn (fun x : ℝ => ∑ j ∈ S, x ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ)) (Set.Icc (0 : ℝ) 1) μ :=
          ((by fun_prop : Continuous fun x : ℝ => ∑ j ∈ S, x ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ))).continuousOn.integrableOn_compact isCompact_Icc
        rw [← integral_add h1 h2]
        refine setIntegral_congr_fun measurableSet_Icc fun x _ =>
          (Finset.sum_insert (f := fun j : Fin T => x ^ (j : ℕ) / ((j : ℕ) + 1 : ℝ)) hk).symm
    rw [hsum_int Finset.univ]
  calc
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), M_env θ
      ≤ ∫ x in Set.Icc (0 : ℝ) 1,
          ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Kker θ x) ∂μ := hM_le_fubini
    _ ≤ ∫ x in Set.Icc (0 : ℝ) 1,
          ((Real.exp 1 / (Real.exp 1 - 1)) * ∑ k : Fin T, x ^ (k : ℕ) / ((k : ℕ) + 1 : ℝ)) ∂μ := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun x hx => ?_
        · have hbase : IntegrableOn (fun x => (1 / (2 * Real.pi)) * ∫ θ, Kker θ x ∂μθ) (Set.Icc (0 : ℝ) 1) μ :=
            hK_int.integral_prod_right.const_mul (1 / (2 * Real.pi))
          exact hbase.congr_fun (fun x _ => by simp [μθ, intervalIntegral.integral_of_le h2pi_pos.le]) measurableSet_Icc
        · exact ((by fun_prop : Continuous fun x : ℝ =>
            (Real.exp 1 / (Real.exp 1 - 1)) * ∑ k : Fin T, x ^ (k : ℕ) / ((k : ℕ) + 1 : ℝ))).continuousOn.integrableOn_compact isCompact_Icc
        · have heq_x : (fun θ : ℝ => Kker θ x) =
              fun θ : ℝ => ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹ :=
            funext fun θ => hKker_eq_on θ x hx
          rw [heq_x]
          exact single_pole_L1_le hT hx.1 hx.2
    _ = (Real.exp 1 / (Real.exp 1 - 1)) * harmonicWeight T a := by
        rw [integral_const_mul, hH_int]

/-- Pointwise two-sided comparison of the clipped Stieltjes envelope `M_env θ'` against the
discretized dyadic partial-fraction sum `Ψ |θ'| = μ({0}) + ∑ μ(J_j) / (δ_j + |θ'|)` for `|θ'| ≤ π`. -/
private lemma cm_blt_stieltjes_equiv_psi {T K : ℕ} (hT : 2 ≤ T) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (δ_j : Fin K → ℝ) (Jset : Fin K → Set ℝ)
    (hδ_pos : ∀ j : Fin K, 0 < δ_j j)
    (hJ_meas : ∀ j : Fin K, MeasurableSet (Jset j))
    (hJ_sub : ∀ j : Fin K, Jset j ⊆ Set.Icc (0 : ℝ) 1)
    (hJ_disj : Pairwise (fun j₁ j₂ : Fin K => Disjoint (Jset j₁) (Jset j₂)))
    (hJ_disj0 : ∀ j : Fin K, Disjoint ({0} : Set ℝ) (Jset j))
    (hIcc_eq : Set.Icc (0 : ℝ) 1 = {0} ∪ ⋃ j : Fin K, Jset j)
    (hJ_comp : ∀ j : Fin K, ∀ x ∈ Jset j,
      (1 / Real.sqrt 2) * δ_j j ≤ 1 - min x (1 - 1 / (T : ℝ)) ∧
      1 - min x (1 - 1 / (T : ℝ)) ≤ Real.sqrt 2 * δ_j j)
    {θ' : ℝ} (hθ'_pi : |θ'| ≤ Real.pi) :
    let γ : ℝ := 1 - 1 / (T : ℝ)
    let F_sym : ℂ := ∫ x in Set.Icc (0 : ℝ) 1,
      ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))⁻¹ ∂μ
    let Ψ_val : ℝ := (μ {0}).toReal + ∑ j : Fin K, (μ (Jset j)).toReal / (δ_j j + |θ'|)
    (1 / 2 : ℝ) * Ψ_val ≤ ‖F_sym‖ ∧ ‖F_sym‖ ≤ (9 * Real.sqrt 2) * Ψ_val := by
  intro γ F_sym Ψ_val
  have hT_pos : 0 < T := by omega
  have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hγ_lt1 : γ < 1 := by dsimp [γ]; linarith [show (0 : ℝ) < 1 / (T : ℝ) by positivity]
  have hγ_nn : 0 ≤ γ := by
    dsimp [γ]
    have : 1 / (T : ℝ) ≤ 1 := by rw [div_le_one hT_posR]; exact_mod_cast (by omega : 1 ≤ T)
    linarith
  have hden_lb : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      1 / (T : ℝ) ≤ ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖ := by
    intro x hx
    have hmin_nn : 0 ≤ min x γ := le_min hx.1 hγ_nn
    have hmin_le : min x γ ≤ γ := min_le_right _ _
    have hexp1 : ‖Complex.exp (Complex.I * (θ' : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ'
    have hsub := norm_sub_norm_le (1 : ℂ) (((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmin_nn, hexp1, mul_one] at hsub
    dsimp [γ] at hmin_le; linarith
  have hF_int_on : IntegrableOn
      (fun x : ℝ => ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))⁻¹)
      (Set.Icc (0 : ℝ) 1) μ := by
    refine (ContinuousOn.inv₀ ?_ fun x hx => ?_).integrableOn_compact isCompact_Icc
    · exact continuousOn_const.sub ((Complex.continuous_ofReal.comp
        (continuous_id.min continuous_const)).continuousOn.mul continuousOn_const)
    · exact norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hden_lb x hx)).ne'
  have hF_quad :
      (∫ x in Set.Icc (0 : ℝ) 1, ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖⁻¹ ∂μ) ≤
      Real.sqrt 2 * ‖F_sym‖ := by
    have hre : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ (((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))⁻¹).re := by
      intro x hx
      rw [Complex.inv_re]
      have h1 : ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))).re =
          1 - min x γ * Real.cos θ' := by
        rw [mul_comm Complex.I, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      rw [h1]
      exact div_nonneg (by
        nlinarith [min_le_right x γ, le_min hx.1 hγ_nn, Real.cos_le_one θ'])
        (Complex.normSq_nonneg _)
    have him :
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))⁻¹).im) ∨
        (∀ x ∈ Set.Icc (0 : ℝ) 1, (((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))⁻¹).im ≤ 0) := by
      have him_eq : ∀ x : ℝ, (((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))⁻¹).im =
          (min x γ * Real.sin θ') / Complex.normSq ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) := by
        intro x
        rw [Complex.inv_im]
        have h1 : ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))).im =
            -(min x γ * Real.sin θ') := by
          rw [mul_comm Complex.I, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
        rw [h1, neg_neg]
      rcases le_or_gt 0 (Real.sin θ') with hpos | hneg
      · left; intro x hx; rw [him_eq x]
        exact div_nonneg (mul_nonneg (le_min hx.1 hγ_nn) hpos) (Complex.normSq_nonneg _)
      · right; intro x hx; rw [him_eq x]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (le_min hx.1 hγ_nn) hneg.le) (Complex.normSq_nonneg _)
    simpa [F_sym, norm_inv] using quadrant_inequality_setIntegral measurableSet_Icc hF_int_on hre him
  let g : ℝ → ℝ := fun x => ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖⁻¹
  have hint_norm : IntegrableOn g (Set.Icc (0 : ℝ) 1) μ := by
    simpa [g, IntegrableOn, norm_inv] using hF_int_on.norm
  have hsplit_int :
      (∫ x in Set.Icc (0 : ℝ) 1, g x ∂μ) = (μ {0}).toReal + ∑ j : Fin K, ∫ x in Jset j, g x ∂μ := by
    have hiUnion_int : ∀ S : Finset (Fin K),
        (∫ x in (⋃ j ∈ S, Jset j), g x ∂μ) = ∑ j ∈ S, ∫ x in Jset j, g x ∂μ := by
      intro S; classical
      induction S using Finset.induction with
      | empty => simp
      | @insert j S hj ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hj, ← ih]
        have hdisj_j : Disjoint (Jset j) (⋃ i ∈ S, Jset i) :=
          Set.disjoint_iUnion₂_right.mpr fun i hi => hJ_disj (fun h => hj (h ▸ hi))
        have hmeas_S : MeasurableSet (⋃ i ∈ S, Jset i) :=
          MeasurableSet.biUnion S.countable_toSet fun i _ => hJ_meas i
        have hint_j : IntegrableOn g (Jset j) μ := hint_norm.mono_set (hJ_sub j)
        have hint_S : IntegrableOn g (⋃ i ∈ S, Jset i) μ :=
          hint_norm.mono_set (Set.iUnion₂_subset fun i _ => hJ_sub i)
        exact setIntegral_union hdisj_j hmeas_S hint_j hint_S
    have hbiUnion_eq : (⋃ j : Fin K, Jset j) = (⋃ j ∈ (Finset.univ : Finset (Fin K)), Jset j) := by
      ext x; simp
    rw [hIcc_eq, setIntegral_union (Set.disjoint_iUnion_right.mpr hJ_disj0)
          (MeasurableSet.iUnion hJ_meas) (hint_norm.mono_set (by intro x hx; rw [hIcc_eq]; exact Or.inl hx))
          (hint_norm.mono_set (by intro x hx; rw [hIcc_eq]; exact Or.inr hx)),
        hbiUnion_eq, hiUnion_int Finset.univ]
    congr 1
    have h0_eq : ∫ x in ({0} : Set ℝ), g x ∂μ = ∫ _x in ({0} : Set ℝ), (1 : ℝ) ∂μ := by
      refine setIntegral_congr_fun (measurableSet_singleton 0) fun x hx => ?_
      rw [Set.mem_singleton_iff.mp hx]
      simp [g, show min (0 : ℝ) γ = 0 from min_eq_left hγ_nn]
    rw [h0_eq, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num); rwa [Real.sqrt_one] at this
  have hinv_sq2_le1 : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr hsq2_ge1
  have hJ_int_bounds : ∀ j : Fin K,
      (1 / Real.sqrt 2) * ((μ (Jset j)).toReal / (δ_j j + |θ'|)) ≤ (∫ x in Jset j, g x ∂μ) ∧
      (∫ x in Jset j, g x ∂μ) ≤ (9 * Real.sqrt 2) * ((μ (Jset j)).toReal / (δ_j j + |θ'|)) := by
    intro j
    have hint_j : IntegrableOn g (Jset j) μ := hint_norm.mono_set (hJ_sub j)
    have hconst_int : ∀ c : ℝ, IntegrableOn (fun _ : ℝ => c) (Jset j) μ :=
      fun c => integrableOn_const (measure_ne_top μ _)
    have hval_const : ∀ c : ℝ, (∫ _x in Jset j, c ∂μ) = (μ (Jset j)).toReal * c := by
      intro c; rw [setIntegral_const, smul_eq_mul, measureReal_def]
    refine ⟨?_, ?_⟩
    · have h1 : (∫ _x in Jset j, (Real.sqrt 2 * (δ_j j + |θ'|))⁻¹ ∂μ) ≤ ∫ x in Jset j, g x ∂μ := by
        refine setIntegral_mono_on (hconst_int _) hint_j (hJ_meas j) fun x hx => ?_
        have hmin0 : 0 ≤ min x γ := le_min (hJ_sub j hx).1 hγ_nn
        have hmin1 : min x γ ≤ 1 := (min_le_right _ _).trans hγ_lt1.le
        have hup := (norm_one_sub_mul_exp_equiv hmin0 hmin1 hθ'_pi).2
        have hhi := (hJ_comp j x hx).2
        have hpos : 0 < ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖ :=
          lt_of_lt_of_le (by positivity) (hden_lb x (hJ_sub j hx))
        refine inv_anti₀ hpos (hup.trans ?_)
        have hth := mul_le_mul_of_nonneg_right hsq2_ge1 (abs_nonneg θ')
        linarith
      rw [hval_const] at h1
      have heq : (1 / Real.sqrt 2) * ((μ (Jset j)).toReal / (δ_j j + |θ'|)) =
          (μ (Jset j)).toReal * (Real.sqrt 2 * (δ_j j + |θ'|))⁻¹ := by
        rw [mul_inv]; ring
      linarith
    · have h1 : (∫ x in Jset j, g x ∂μ) ≤ ∫ _x in Jset j, (9 * Real.sqrt 2) / (δ_j j + |θ'|) ∂μ := by
        refine setIntegral_mono_on hint_j (hconst_int _) (hJ_meas j) fun x hx => ?_
        have hmin0 : 0 ≤ min x γ := le_min (hJ_sub j hx).1 hγ_nn
        have hmin1 : min x γ ≤ 1 := (min_le_right _ _).trans hγ_lt1.le
        have hlo := (norm_one_sub_mul_exp_equiv hmin0 hmin1 hθ'_pi).1
        have hlo_j := (hJ_comp j x hx).1
        have hpos_rhs : 0 < (1 / (9 * Real.sqrt 2)) * (δ_j j + |θ'|) := by
          have := hδ_pos j; positivity
        have hbound : (1 / (9 * Real.sqrt 2)) * (δ_j j + |θ'|) ≤
            ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖ := by
          have h1' : (1 / Real.sqrt 2) * (δ_j j + |θ'|) ≤ (1 - min x γ) + |θ'| := by
            have hth := mul_le_mul_of_nonneg_right hinv_sq2_le1 (abs_nonneg θ')
            linarith
          have h2' : (1 / 9 : ℝ) * ((1 / Real.sqrt 2) * (δ_j j + |θ'|)) ≤
              (1 / 9 : ℝ) * ((1 - min x γ) + |θ'|) := by linarith
          have heq' : (1 / (9 * Real.sqrt 2)) * (δ_j j + |θ'|) =
              (1 / 9 : ℝ) * ((1 / Real.sqrt 2) * (δ_j j + |θ'|)) := by ring
          linarith
        have hinv := inv_anti₀ hpos_rhs hbound
        have heq_inv : ((1 / (9 * Real.sqrt 2)) * (δ_j j + |θ'|))⁻¹ =
            (9 * Real.sqrt 2) / (δ_j j + |θ'|) := by
          rw [mul_inv, one_div, inv_inv, div_eq_mul_inv]
        linarith
      rw [hval_const] at h1
      have heq : (9 * Real.sqrt 2) * ((μ (Jset j)).toReal / (δ_j j + |θ'|)) =
          (μ (Jset j)).toReal * ((9 * Real.sqrt 2) / (δ_j j + |θ'|)) := by ring
      linarith
  have hint_bounds : (1 / Real.sqrt 2) * Ψ_val ≤ (∫ x in Set.Icc (0 : ℝ) 1, g x ∂μ) ∧
      (∫ x in Set.Icc (0 : ℝ) 1, g x ∂μ) ≤ (9 * Real.sqrt 2) * Ψ_val := by
    rw [hsplit_int]
    have hμ0_nn : 0 ≤ (μ {0}).toReal := ENNReal.toReal_nonneg
    refine ⟨?_, ?_⟩
    · dsimp [Ψ_val]; rw [mul_add, Finset.mul_sum]
      have hμ := mul_le_mul_of_nonneg_right hinv_sq2_le1 hμ0_nn
      exact add_le_add (by linarith) (Finset.sum_le_sum fun j _ => (hJ_int_bounds j).1)
    · dsimp [Ψ_val]; rw [mul_add, Finset.mul_sum]
      have hμ := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 9 * Real.sqrt 2) hμ0_nn
      exact add_le_add (by linarith) (Finset.sum_le_sum fun j _ => (hJ_int_bounds j).2)
  have hF_le_int : ‖F_sym‖ ≤ ∫ x in Set.Icc (0 : ℝ) 1, g x ∂μ := by
    simpa [F_sym, g, norm_inv] using norm_integral_le_integral_norm
      (f := fun x : ℝ => ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))⁻¹)
      (μ := μ.restrict (Set.Icc (0 : ℝ) 1))
  refine ⟨?_, hF_le_int.trans hint_bounds.2⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : (1 / Real.sqrt 2) * Ψ_val ≤ Real.sqrt 2 * ‖F_sym‖ := hint_bounds.1.trans hF_quad
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)
  have hlhs : (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * Ψ_val) = (1 / 2 : ℝ) * Ψ_val := by
    rw [← mul_assoc, one_div, ← mul_inv, hsq2_mul, one_div]
  have hrhs : (1 / Real.sqrt 2) * (Real.sqrt 2 * ‖F_sym‖) = ‖F_sym‖ := by
    field_simp [hsq2_pos.ne']
  rwa [hlhs, hrhs] at h2

/-- Pointwise domination of the truncated completely monotone symbol `A_T(e^{iθ})` by `3 √2 · M_env θ`. -/
private lemma cm_blt_symbol_le_stieltjes {T : ℕ} (hT : 2 ≤ T) (a : ℕ → ℝ) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (ha_int : ∀ k < T, a k = ∫ x in Set.Icc (0 : ℝ) 1, x ^ k ∂μ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    let γ : ℝ := 1 - 1 / (T : ℝ)
    let M_env : ℝ → ℝ := fun φ =>
      ‖∫ x in Set.Icc (0 : ℝ) 1, ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))⁻¹ ∂μ‖
    ‖∑ k : Fin T, (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))‖ ≤
      (3 * Real.sqrt 2) * M_env θ := by
  intro γ M_env
  have hT_pos : 0 < T := by omega
  have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hγ_nn : 0 ≤ γ := by
    dsimp [γ]
    have : 1 / (T : ℝ) ≤ 1 := by rw [div_le_one hT_posR]; exact_mod_cast (by omega : 1 ≤ T)
    linarith
  have hden_lb : ∀ (x : ℝ) (φ : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      1 / (T : ℝ) ≤ ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ := by
    intro x φ hx
    have hmin_nn : 0 ≤ min x γ := le_min hx.1 hγ_nn
    have hmin_le : min x γ ≤ γ := min_le_right _ _
    have hexp1 : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ
    have hsub := norm_sub_norm_le (1 : ℂ) (((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmin_nn, hexp1, mul_one] at hsub
    dsimp [γ] at hmin_le; linarith
  have hF_int_on : ∀ φ : ℝ, IntegrableOn
      (fun x : ℝ => ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))⁻¹)
      (Set.Icc (0 : ℝ) 1) μ := by
    intro φ
    refine (ContinuousOn.inv₀ ?_ fun x hx => ?_).integrableOn_compact isCompact_Icc
    · exact continuousOn_const.sub ((Complex.continuous_ofReal.comp
        (continuous_id.min continuous_const)).continuousOn.mul continuousOn_const)
    · exact norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) (hden_lb x φ hx)).ne'
  have hshift_pi : ∃ θ' : ℝ, |θ'| ≤ Real.pi ∧ Complex.exp (Complex.I * (θ' : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
    by_cases hle : θ ≤ Real.pi
    · exact ⟨θ, abs_le.mpr ⟨by linarith [Real.pi_pos, hθ.1], hle⟩, rfl⟩
    · refine ⟨θ - 2 * Real.pi, abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
      have harg : Complex.I * ((θ - 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) - 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  obtain ⟨θ', hθ'_pi, hexp_eq⟩ := hshift_pi
  have hF_quad :
      (∫ x in Set.Icc (0 : ℝ) 1, ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖⁻¹ ∂μ) ≤
      Real.sqrt 2 * M_env θ' := by
    have hre : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ (((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))⁻¹).re := by
      intro x hx
      rw [Complex.inv_re]
      have h1 : ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))).re =
          1 - min x γ * Real.cos θ' := by
        rw [mul_comm Complex.I, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      rw [h1]
      exact div_nonneg (by nlinarith [min_le_left x γ, hx.2, le_min hx.1 hγ_nn, Real.cos_le_one θ'])
        (Complex.normSq_nonneg _)
    have him :
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))⁻¹).im) ∨
        (∀ x ∈ Set.Icc (0 : ℝ) 1, (((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))⁻¹).im ≤ 0) := by
      have him_eq : ∀ x : ℝ, (((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))⁻¹).im =
          (min x γ * Real.sin θ') / Complex.normSq ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) := by
        intro x
        rw [Complex.inv_im]
        have h1 : ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))).im =
            -(min x γ * Real.sin θ') := by
          rw [mul_comm Complex.I, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
        rw [h1, neg_neg]
      rcases le_or_gt 0 (Real.sin θ') with hpos | hneg
      · left; intro x hx; rw [him_eq x]
        exact div_nonneg (mul_nonneg (le_min hx.1 hγ_nn) hpos) (Complex.normSq_nonneg _)
      · right; intro x hx; rw [him_eq x]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (le_min hx.1 hγ_nn) hneg.le) (Complex.normSq_nonneg _)
    simpa [M_env, norm_inv] using quadrant_inequality_setIntegral measurableSet_Icc (hF_int_on θ') hre him
  have hM_eq : M_env θ = M_env θ' := by dsimp [M_env]; simp_rw [hexp_eq]
  have hA_eq :
      ∑ k : Fin T, (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ)) =
      ∫ x in Set.Icc (0 : ℝ) 1,
        (∑ k : Fin T, ((x : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (k : ℕ)) ∂μ := by
    have hterm : ∀ k : Fin T,
        (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ)) =
        ∫ x in Set.Icc (0 : ℝ) 1, ((x : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (k : ℕ) ∂μ := by
      intro k
      rw [ha_int k.1 k.isLt]
      change Complex.ofRealCLM (∫ lam in Set.Icc (0 : ℝ) 1, lam ^ k.1 ∂μ) *
          Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ)) = _
      rw [← Complex.ofRealCLM.integral_comp_comm
        ((continuousOn_pow k.1).integrableOn_compact isCompact_Icc),
        ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow, mul_pow]
      congr 1
      calc
        Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))
          = Complex.exp (((k : ℕ) : ℂ) * (Complex.I * (θ : ℂ))) := by congr 1; ring
        _ = (Complex.exp (Complex.I * (θ : ℂ))) ^ (k : ℕ) := Complex.exp_natCast_mul _ _
        _ = (Complex.exp (Complex.I * (θ' : ℂ))) ^ (k : ℕ) := by rw [hexp_eq]
    simp_rw [hterm]
    have hsum_int : ∀ S : Finset (Fin T),
        (∑ k ∈ S, ∫ x in Set.Icc (0 : ℝ) 1, ((x : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (k : ℕ) ∂μ) =
        ∫ x in Set.Icc (0 : ℝ) 1, (∑ k ∈ S, ((x : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (k : ℕ)) ∂μ := by
      intro S; classical
      induction S using Finset.induction with
      | empty => simp
      | @insert k S hk ih =>
        rw [Finset.sum_insert hk, ih]
        have h1 : IntegrableOn (fun x : ℝ => ((x : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (k : ℕ)) (Set.Icc (0 : ℝ) 1) μ :=
          ((Complex.continuous_ofReal.mul continuous_const).pow k.1).continuousOn.integrableOn_compact isCompact_Icc
        have h2 : IntegrableOn (fun x : ℝ => ∑ j ∈ S, ((x : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (j : ℕ)) (Set.Icc (0 : ℝ) 1) μ :=
          ((by fun_prop : Continuous fun x : ℝ => ∑ j ∈ S, ((x : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (j : ℕ))).continuousOn.integrableOn_compact isCompact_Icc
        rw [← integral_add h1 h2]
        refine setIntegral_congr_fun measurableSet_Icc fun x _ =>
          (Finset.sum_insert (f := fun j : Fin T => ((x : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (j : ℕ)) hk).symm
    rw [hsum_int Finset.univ]
  rw [hA_eq, hM_eq]
  calc
    ‖∫ x in Set.Icc (0 : ℝ) 1,
        (∑ k : Fin T, ((x : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (k : ℕ)) ∂μ‖
      ≤ ∫ x in Set.Icc (0 : ℝ) 1,
          ‖∑ k : Fin T, ((x : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (k : ℕ)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Icc (0 : ℝ) 1,
          3 * ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖⁻¹ ∂μ := by
        refine setIntegral_mono_on
          (((by fun_prop : Continuous fun x : ℝ => ‖∑ k : Fin T, ((x : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (k : ℕ)‖)).continuousOn.integrableOn_compact isCompact_Icc)
          ((hF_int_on θ').norm.const_mul 3 |> fun h => by simpa [IntegrableOn, norm_inv] using h)
          measurableSet_Icc fun x hx => ?_
        have hker := stieltjes_kernel_bound hT hx.1 hx.2 hθ'_pi
        have hpos : 0 < ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖ :=
          lt_of_lt_of_le (by positivity) (hden_lb x θ' hx)
        rw [← div_eq_mul_inv, le_div_iff₀ hpos]
        exact hker
    _ = 3 * ∫ x in Set.Icc (0 : ℝ) 1,
          ‖(1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖⁻¹ ∂μ :=
        integral_const_mul 3 _
    _ ≤ 3 * (Real.sqrt 2 * M_env θ') := mul_le_mul_of_nonneg_left hF_quad (by norm_num)
    _ = (3 * Real.sqrt 2) * M_env θ' := by ring

/-- Numerical constant bound `(3 √2) · (510 / (1/20)) · (e / (e - 1)) ≤ 70000`. -/
private lemma cm_blt_const_le :
    (3 * Real.sqrt 2) * (510 / (1 / 20 : ℝ)) * (Real.exp 1 / (Real.exp 1 - 1)) ≤ 70000 := by
  have hsq2_lt : Real.sqrt 2 ≤ 17 / 12 := by
    have : (2 : ℝ) ≤ (17 / 12 : ℝ) ^ 2 := by norm_num
    have := Real.sqrt_le_sqrt this; rwa [Real.sqrt_sq (by norm_num)] at this
  have he_ge : (267 / 100 : ℝ) ≤ Real.exp 1 := by
    have h1 : (31 / 30 : ℝ) ≤ Real.exp (1 / 30 : ℝ) := by linarith [Real.add_one_le_exp (1 / 30 : ℝ)]
    have h2 : (31 / 30 : ℝ) ^ 30 ≤ (Real.exp (1 / 30 : ℝ)) ^ 30 := pow_le_pow_left₀ (by norm_num) h1 30
    rw [← Real.exp_natCast_mul] at h2
    have h3 : ((30 : ℕ) : ℝ) * (1 / 30 : ℝ) = 1 := by norm_num
    rw [h3] at h2
    exact le_trans (by norm_num) h2
  have he_ratio : Real.exp 1 / (Real.exp 1 - 1) ≤ 16 / 10 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  calc
    (3 * Real.sqrt 2) * (510 / (1 / 20 : ℝ)) * (Real.exp 1 / (Real.exp 1 - 1))
      ≤ (3 * (17 / 12 : ℝ)) * (510 / (1 / 20 : ℝ)) * (16 / 10 : ℝ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
          he_ratio (div_nonneg (Real.exp_pos 1).le (by linarith)) (by norm_num)
    _ ≤ 70000 := by norm_num

/-- **Theorem 4 (`thm:cm-blt` — Positive Half for ALL Completely Monotone Workloads, Constant `70000`)**:
Let `T ≥ 2` and let `A_T = lowerToeplitz T a` be ANY completely monotone lower-triangular Toeplitz
workload (`IsCompletelyMonotone T a`), with harmonic weight `H_a = ∑_{k < T} a_k / (k + 1)`.
Then there exists an explicit positive-pole BLT filter
`L(z) = c_∞ + ∑_{j=0}^{K-1} v_j / (1 - λ_j z)` with:
* `K = Nat.clog 2 T ≤ 2 * Nat.clog 2 T` terms (hence at most `Nat.clog 2 T` active poles, since
  weights `v_j ≥ 0` may vanish) with pole locations strictly in `(0, 1 - 1 / T)`,
* `c_∞ ≥ 0` and `v_j ≥ 0`,
* explicit causal diagonal realization of state dimension `K`, so
  `minStateDim L_T id id ≤ Nat.clog 2 T ≤ 2 * Nat.clog 2 T`,
* exact causal complement `R_T = lowerToeplitz T r` satisfying `L_T * R_T = A_T` and the Mode-I
  state bound `minStateDim R_T id id ≤ minStateDim L_T id id + minStateDim A_T id id`, and
* universal `O(1)`-optimal cost bounds:
  `H_a / √(1 + π²) ≤ γ_F(A_T) ≤ γ_2(A_T) ≤ ℰ_∞(L_T, R_T)`,
  `ℰ_∞(L_T, R_T) ≤ 70000 · H_a`, and
  `ℰ_∞(L_T, R_T) ≤ (70000 · √(1 + π²)) · γ_F(A_T)`.
(Note: `prob11_book.tex` obtains universal constants `< 12` and `< 39` for all completely monotone
workloads via the Nevanlinna–Herglotz integral representation; here the elementary general
construction yields `70000`, while `theorem4_single_pole_blt_sharp` and
`theorem4_prefixSum_blt_sharp` below prove `≤ 11 · H_a` and `≤ (374 / 10) · γ_F(A_T)` for
single-pole EMAs and prefix sums via geometric-dyadic arcsin-Beta quadrature with at most
`2⌈log₂ T⌉` active poles.) -/
theorem theorem4_cm_blt_positive {T : ℕ} (hT : 2 ≤ T) (a : ℕ → ℝ)
    (hcm : IsCompletelyMonotone T a) :
    let K := Nat.clog 2 T
    ∃ (c_inf : ℝ) (v lam : Fin K → ℝ) (r : ℕ → ℝ),
      let L_T := lowerToeplitz T (bltImpulse c_inf v lam)
      let R_T := lowerToeplitz T r
      let A_T := lowerToeplitz T a
      0 ≤ c_inf ∧
      (∀ j : Fin K, 0 ≤ v j) ∧
      (∀ j : Fin K, 0 < lam j ∧ lam j < 1 - 1 / (T : ℝ)) ∧
      IsCausal L_T id id ∧
      minStateDim L_T id id ≤ K ∧
      minStateDim L_T id id ≤ 2 * K ∧
      L_T * R_T = A_T ∧
      minStateDim R_T id id ≤ minStateDim L_T id id + minStateDim A_T id id ∧
      harmonicWeight T a / Real.sqrt (1 + Real.pi ^ 2) ≤ gammaF A_T ∧
      gammaF A_T ≤ gamma2 A_T ∧
      gamma2 A_T ≤ costInf L_T R_T ∧
      costInf L_T R_T ≤ 70000 * harmonicWeight T a ∧
      costInf L_T R_T ≤ (70000 * Real.sqrt (1 + Real.pi ^ 2)) * gammaF A_T := by
  intro K
  have hT_pos : 0 < T := by omega
  have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have h2K_ge : T ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) T
  have hK_pos : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, pow_zero] at h2K_ge
    omega
  have h2Km1_lt : 2 ^ (K - 1) < T := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (show 1 < T by omega)
    simpa [K] using h
  -- Define the dyadic grid `0 = g_0 < g_1 < ... < g_K = γ = 1 - 1/T` and poles `lam_j ∈ (g_j, g_{j+1})`.
  let γ : ℝ := 1 - 1 / (T : ℝ)
  have hγ_lt1 : γ < 1 := by dsimp [γ]; linarith [show (0 : ℝ) < 1 / (T : ℝ) by positivity]
  have hγ_ge_half : (1 / 2 : ℝ) ≤ γ := by
    dsimp [γ]
    have : 1 / (T : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hT)
    linarith
  let grid : ℕ → ℝ := fun j => if j < K then 1 - (2 : ℝ)⁻¹ ^ j else γ
  have h1m_grid : ∀ j : ℕ, j ≤ K →
      1 - grid j = if j < K then (2 : ℝ)⁻¹ ^ j else 1 / (T : ℝ) := by
    intro j _
    dsimp [grid, γ]; split_ifs <;> ring
  have hgrid_strict : ∀ j : Fin K, grid j.1 < grid (j.1 + 1) := by
    intro j
    have hj : (j : ℕ) < K := j.isLt
    dsimp only [grid, γ]
    simp only [hj, ↓reduceIte]
    by_cases hj1 : (j : ℕ) + 1 < K
    · simp only [hj1, ↓reduceIte]
      have hpow : (2 : ℝ)⁻¹ ^ ((j : ℕ) + 1) < (2 : ℝ)⁻¹ ^ (j : ℕ) := by
        rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) (j : ℕ)]
      linarith
    · simp only [hj1, ↓reduceIte]
      have hj_eq : (j : ℕ) = K - 1 := by omega
      rw [hj_eq]
      have h2lt : ((2 ^ (K - 1) : ℕ) : ℝ) < (T : ℝ) := by exact_mod_cast h2Km1_lt
      have hinv : 1 / (T : ℝ) < (2 : ℝ)⁻¹ ^ (K - 1) := by
        rw [inv_pow, one_div]
        exact inv_strictAnti₀ (by positivity) (by simpa using h2lt)
      linarith
  have hgrid_0 : grid 0 = 0 := by simp [grid, show 0 < K by omega]
  have hgrid_K : grid K = γ := by simp [grid]
  have hgrid_nn : ∀ j : ℕ, j ≤ K → 0 ≤ grid j := by
    intro j _
    dsimp [grid]
    split_ifs
    · have : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · linarith
  have hgrid_lt1 : ∀ j : ℕ, j ≤ K → grid j < 1 := by
    intro j _
    dsimp [grid]
    split_ifs
    · linarith [pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) j]
    · exact hγ_lt1
  let lam : Fin K → ℝ := fun j => 1 - Real.sqrt ((1 - grid j.1) * (1 - grid (j.1 + 1)))
  have hlam_range : ∀ j : Fin K, grid j.1 < lam j ∧ lam j < grid (j.1 + 1) := by
    intro j
    have h1 : 0 < 1 - grid (j.1 + 1) := by linarith [hgrid_lt1 (j.1 + 1) (by omega)]
    have h2 : 1 - grid (j.1 + 1) < 1 - grid j.1 := by linarith [hgrid_strict j]
    have h3 : (1 - grid (j.1 + 1)) ^ 2 < (1 - grid j.1) * (1 - grid (j.1 + 1)) := by nlinarith
    have h4 : (1 - grid j.1) * (1 - grid (j.1 + 1)) < (1 - grid j.1) ^ 2 := by nlinarith
    have hrt1 : 1 - grid (j.1 + 1) < Real.sqrt ((1 - grid j.1) * (1 - grid (j.1 + 1))) := by
      have := Real.sqrt_lt_sqrt (sq_nonneg _) h3
      rwa [Real.sqrt_sq h1.le] at this
    have hrt2 : Real.sqrt ((1 - grid j.1) * (1 - grid (j.1 + 1))) < 1 - grid j.1 := by
      have := Real.sqrt_lt_sqrt (by nlinarith) h4
      rwa [Real.sqrt_sq (by linarith)] at this
    dsimp [lam]; constructor <;> linarith
  have hlam_strict : ∀ j : Fin K, 0 < lam j ∧ lam j < γ := by
    intro j
    have hr := hlam_range j
    have hlo : 0 ≤ grid j.1 := hgrid_nn j.1 (by omega)
    have hhi : grid (j.1 + 1) ≤ γ := by
      dsimp [grid]
      split_ifs with hlt
      · have hle : (j.1 + 1) ≤ K - 1 := by omega
        have hpow : (2 : ℝ)⁻¹ ^ (K - 1) ≤ (2 : ℝ)⁻¹ ^ (j.1 + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        have h2lt : ((2 ^ (K - 1) : ℕ) : ℝ) < (T : ℝ) := by exact_mod_cast h2Km1_lt
        have hinv : 1 / (T : ℝ) < (2 : ℝ)⁻¹ ^ (K - 1) := by
          rw [inv_pow, one_div]; exact inv_strictAnti₀ (by positivity) (by simpa using h2lt)
        dsimp [γ]; linarith
      · exact le_rfl
    exact ⟨by linarith, by linarith⟩
  -- Unpack the completely monotone measure `μ` and lower bound `H_a / √(1 + π²) ≤ γ_F(A_T)`.
  have hmono := isCompletelyMonotone_nonneg_antitone hcm
  have hlb_gammaF : harmonicWeight T a / Real.sqrt (1 + Real.pi ^ 2) ≤ gammaF (lowerToeplitz T a) :=
    le_gammaF fun _ L R hLR => (theorem4_monotone_lower_bound hT_pos a hmono.1 hmono.2 L R hLR).1
  obtain ⟨μ, hfin, hμ_supp, ha_int⟩ := hcm
  have : IsFiniteMeasure μ := hfin
  -- Handle trivial zero workload `a 0 = 0` directly!
  by_cases ha0 : a 0 = 0
  · have ha_all0 : ∀ k < T, a k = 0 := by
      have hle0 : ∀ k < T, a k ≤ a 0 := by
        intro k
        induction k with
        | zero => intro _; exact le_rfl
        | succ k ih => intro hk; exact (hmono.2 k hk).trans (ih (by omega))
      intro k hk
      linarith [hmono.1 k hk, hle0 k hk]
    have hA0 : lowerToeplitz T a = 0 := by
      ext i j; simp only [lowerToeplitz, Matrix.zero_apply]
      split_ifs with h
      · exact ha_all0 _ (by have := i.isLt; omega)
      · rfl
    have hH0 : harmonicWeight T a = 0 := by
      unfold harmonicWeight
      refine Finset.sum_eq_zero fun k _ => by rw [ha_all0 k.1 k.isLt, zero_div]
    refine ⟨0, fun _ => 0, lam, fun _ => 0, le_rfl, fun _ => le_rfl, hlam_strict, ?_, ?_, ?_, ?_, ?_,
      hlb_gammaF, gammaF_le_gamma2 hT_pos _, ?_, ?_, ?_⟩
    · exact (blt_minStateDim_le T 0 (fun _ => 0) lam).1
    · exact (blt_minStateDim_le T 0 (fun _ => 0) lam).2.1
    · exact (blt_minStateDim_le T 0 (fun _ => 0) lam).2.1.trans (by omega)
    · have hR0 : lowerToeplitz T (fun _ => (0 : ℝ)) = 0 := by ext i j; simp [lowerToeplitz]
      rw [hR0, Matrix.mul_zero, hA0]
    · have hR0 : lowerToeplitz T (fun _ => (0 : ℝ)) = 0 := by ext i j; simp [lowerToeplitz]
      have hc0 : IsCausal (0 : Matrix (Fin T) (Fin T) ℝ) id id := fun _ _ _ => rfl
      have hq0 : qrank (0 : Matrix (Fin T) (Fin T) ℝ) id id = 0 := by
        apply Nat.eq_zero_of_le_zero; rw [qrank_le_iff]; intro k
        have : hankelBlock (0 : Matrix (Fin T) (Fin T) ℝ) id id k = 0 := rfl
        simp [hankelRank, this]
      rw [hR0, theorem1_minimal_realization hc0, hq0]; exact Nat.zero_le _
    · exact gamma2_le_costInf _ _ (by
        have hR0 : lowerToeplitz T (fun _ => (0 : ℝ)) = 0 := by ext i j; simp [lowerToeplitz]
        rw [hR0, Matrix.mul_zero, hA0])
    · have hR0 : lowerToeplitz T (fun _ => (0 : ℝ)) = 0 := by ext i j; simp [lowerToeplitz]
      have hcR : normOneToTwo (0 : Matrix (Fin T) (Fin T) ℝ) = 0 := by
        unfold normOneToTwo
        have hle : Finset.univ.fold max (0 : ℝ) (fun j : Fin T => colNormSq (0 : Matrix (Fin T) (Fin T) ℝ) j) ≤ 0 :=
          fold_max_le le_rfl fun j _ => by simp [colNormSq]
        rw [le_antisymm hle (fold_max_nonneg _ _), Real.sqrt_zero]
      rw [hR0, hH0]; simp [costInf, hcR]
    · have hR0 : lowerToeplitz T (fun _ => (0 : ℝ)) = 0 := by ext i j; simp [lowerToeplitz]
      have hcR : normOneToTwo (0 : Matrix (Fin T) (Fin T) ℝ) = 0 := by
        unfold normOneToTwo
        have hle : Finset.univ.fold max (0 : ℝ) (fun j : Fin T => colNormSq (0 : Matrix (Fin T) (Fin T) ℝ) j) ≤ 0 :=
          fold_max_le le_rfl fun j _ => by simp [colNormSq]
        rw [le_antisymm hle (fold_max_nonneg _ _), Real.sqrt_zero]
      rw [hR0]; simp only [costInf, hcR, mul_zero]
      exact mul_nonneg (by positivity) (gammaF_nonneg _)
  -- Main case: `a 0 > 0`.
  have ha0_pos : 0 < a 0 := lt_of_le_of_ne (hmono.1 0 hT_pos) (Ne.symm ha0)
  -- Define scale sequence `δ : ℕ → ℝ` with `δ 0 = 1`, `δ (j + 1) = 1 - lam j` for `j < K`.
  let δ : ℕ → ℝ := fun k =>
    if h : k = 0 then 1
    else if hlt : k - 1 < K then 1 - lam ⟨k - 1, hlt⟩
    else 1 / (T : ℝ)
  have hδ_pos : ∀ k ≤ K, 0 < δ k := by
    intro k hk
    dsimp [δ]
    split_ifs with h0 hlt
    · exact zero_lt_one
    · linarith [(hlam_strict ⟨k - 1, hlt⟩).2]
    · omega
  have hδ_ratio : ∀ k < K, (1 / 2 : ℝ) * δ k ≤ δ (k + 1) ∧ δ (k + 1) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * δ k := by
    intro k hk
    have hpow_neg_half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 2 := by
      rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow, ← one_div]
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1m_eq : ∀ j : Fin K, 1 - lam j = Real.sqrt ((1 - grid j.1) * (1 - grid (j.1 + 1))) := by
      intro j; dsimp [lam]; ring
    have hδ_succ : δ (k + 1) = Real.sqrt ((1 - grid k) * (1 - grid (k + 1))) := by
      simp [δ, hk, h1m_eq]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · -- `k = 0`: `δ 0 = 1`, `δ 1 = √(1 * (1 - grid 1))`.
      have hδ0 : δ 0 = 1 := by simp [δ]
      rw [hδ0, mul_one, mul_one, hδ_succ, hgrid_0, sub_zero, one_mul, hpow_neg_half]
      have h1g1 : 1 / 2 ≤ 1 - grid 1 ∧ 1 - grid 1 ≤ 1 / 2 := by
        by_cases h1K : 1 < K
        · simp [grid, h1K]
        · have hK1 : K = 1 := by omega
          have hT2 : T = 2 := by
            have : T ≤ 2 ^ 1 := hK1 ▸ h2K_ge
            omega
          simp [grid, γ, h1K, hT2]
      have h1g1_eq : 1 - grid 1 = 1 / 2 := le_antisymm h1g1.2 h1g1.1
      rw [h1g1_eq, Real.sqrt_div (by norm_num), Real.sqrt_one]
      refine ⟨?_, le_rfl⟩
      have : Real.sqrt 2 ≤ 2 := by
        have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
        rwa [Real.sqrt_sq (by norm_num)] at this
      exact one_div_le_one_div_of_le hsq2_pos this
    · -- `1 ≤ k < K`: `δ k = √((1 - grid (k-1)) * (1 - grid k))`, `δ (k+1) = √((1 - grid k) * (1 - grid (k+1)))`.
      have hkm1 : k - 1 < K := by omega
      have hδk : δ k = Real.sqrt ((1 - grid (k - 1)) * (1 - grid k)) := by
        have hk0 : k ≠ 0 := by omega
        have hk_sub : k - 1 + 1 = k := by omega
        simp [δ, hk0, hkm1, h1m_eq, hk_sub]
      have h1g_km1 : 1 - grid (k - 1) = (2 : ℝ)⁻¹ ^ (k - 1) := by
        rw [h1m_grid (k - 1) (by omega)]; simp [hkm1]
      have h1g_k : 1 - grid k = (2 : ℝ)⁻¹ ^ k := by
        rw [h1m_grid k (by omega)]; simp [hk]
      have h1g_k1_bounds : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - grid (k + 1) ∧ 1 - grid (k + 1) ≤ (2 : ℝ)⁻¹ ^ k := by
        rw [h1m_grid (k + 1) (by omega)]
        by_cases hk1 : k + 1 < K
        · simp only [hk1, ↓reduceIte]
          exact ⟨le_rfl, pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)⟩
        · simp only [hk1, ↓reduceIte]
          have hk_eq : k = K - 1 := by omega
          have hlo : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 / (T : ℝ) := by
            have hk1K : k + 1 = K := by omega
            rw [hk1K, inv_pow, one_div]
            exact inv_anti₀ hT_posR (by exact_mod_cast h2K_ge)
          have hhi : 1 / (T : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by
            rw [hk_eq, inv_pow, one_div]
            exact inv_anti₀ (by positivity) (by exact_mod_cast h2Km1_lt.le)
          exact ⟨hlo, hhi⟩
      have hratio_km1 : (2 : ℝ)⁻¹ ^ k = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (k - 1) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        have hstep : (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ (k - 1) * (2 : ℝ)⁻¹ := by
          conv_lhs => rw [hk_eq, pow_succ]
        rw [hstep, one_div]; ring
      have hratio_k1 : (2 : ℝ)⁻¹ ^ (k + 1) = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (k - 1) := by
        rw [pow_succ, hratio_km1]; ring
      rw [hδ_succ, hδk, h1g_km1, h1g_k, hpow_neg_half]
      have hp_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k - 1) := by positivity
      have hpk_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
      have h1gk1_nn : 0 ≤ 1 - grid (k + 1) := le_trans (by positivity) h1g_k1_bounds.1
      refine ⟨?_, ?_⟩
      · have hsq : ((1 / 2 : ℝ) * Real.sqrt ((2 : ℝ)⁻¹ ^ (k - 1) * (2 : ℝ)⁻¹ ^ k)) ^ 2 ≤
            (Real.sqrt ((2 : ℝ)⁻¹ ^ k * (1 - grid (k + 1)))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (mul_nonneg hpk_pos.le h1gk1_nn)]
          nlinarith [h1g_k1_bounds.1, hratio_k1]
        nlinarith [Real.sqrt_nonneg ((2 : ℝ)⁻¹ ^ (k - 1) * (2 : ℝ)⁻¹ ^ k),
                   Real.sqrt_nonneg ((2 : ℝ)⁻¹ ^ k * (1 - grid (k + 1)))]
      · have hsq : (Real.sqrt ((2 : ℝ)⁻¹ ^ k * (1 - grid (k + 1)))) ^ 2 ≤
            ((1 / Real.sqrt 2) * Real.sqrt ((2 : ℝ)⁻¹ ^ (k - 1) * (2 : ℝ)⁻¹ ^ k)) ^ 2 := by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
              Real.sq_sqrt (mul_nonneg hpk_pos.le h1gk1_nn), Real.sq_sqrt (by positivity)]
          nlinarith [h1g_k1_bounds.2, hratio_km1]
        have hrhs_nn : 0 ≤ (1 / Real.sqrt 2) * Real.sqrt ((2 : ℝ)⁻¹ ^ (k - 1) * (2 : ℝ)⁻¹ ^ k) := by positivity
        nlinarith [Real.sqrt_nonneg ((2 : ℝ)⁻¹ ^ k * (1 - grid (k + 1))), hrhs_nn]
  -- Partition `[0, 1]` into `{0}` and `J_j` (`j : Fin K`):
  -- `J_j = Ioc (grid j) (grid (j + 1))` for `j + 1 < K`, and `J_{K-1} = Ioc (grid (K - 1)) 1`.
  let Jset : Fin K → Set ℝ := fun j =>
    if (j : ℕ) + 1 < K then Set.Ioc (grid j.1) (grid (j.1 + 1))
    else Set.Ioc (grid j.1) 1
  have hJ_meas : ∀ j : Fin K, MeasurableSet (Jset j) := fun j => by
    dsimp [Jset]; split_ifs <;> exact measurableSet_Ioc
  have hJ_sub : ∀ j : Fin K, Jset j ⊆ Set.Icc (0 : ℝ) 1 := by
    intro j x hx
    dsimp [Jset] at hx
    split_ifs at hx
    · exact ⟨le_trans (hgrid_nn j.1 (by omega)) hx.1.le, le_trans hx.2 (hgrid_lt1 (j.1 + 1) (by omega)).le⟩
    · exact ⟨le_trans (hgrid_nn j.1 (by omega)) hx.1.le, hx.2⟩
  have hJ_disj : Pairwise (fun j₁ j₂ : Fin K => Disjoint (Jset j₁) (Jset j₂)) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hgrid_mono : ∀ a b : ℕ, a ≤ b → b ≤ K → grid a ≤ grid b := by
      intro a b hab hb
      induction b with
      | zero =>
        have ha0' : a = 0 := by omega
        subst ha0'; exact le_rfl
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact (ih (by omega) (by omega)).trans (hgrid_strict ⟨b, by omega⟩).le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (j₁ : ℕ) + 1 < K := by omega
      dsimp [Jset] at hx₁ hx₂
      simp only [h1, ↓reduceIte] at hx₁
      have hge : grid (j₁.1 + 1) ≤ grid j₂.1 := hgrid_mono (j₁.1 + 1) j₂.1 (by omega) (by omega)
      split_ifs at hx₂ <;> linarith [hx₁.2, hx₂.1]
    · have h2 : (j₂ : ℕ) + 1 < K := by omega
      dsimp [Jset] at hx₁ hx₂
      simp only [h2, ↓reduceIte] at hx₂
      have hge : grid (j₂.1 + 1) ≤ grid j₁.1 := hgrid_mono (j₂.1 + 1) j₁.1 (by omega) (by omega)
      split_ifs at hx₁ <;> linarith [hx₂.2, hx₁.1]
  have hJ_disj0 : ∀ j : Fin K, Disjoint ({0} : Set ℝ) (Jset j) := by
    intro j
    rw [Set.disjoint_left]
    intro x hx0 hxJ
    rw [Set.mem_singleton_iff] at hx0; subst hx0
    dsimp [Jset] at hxJ
    have hnn := hgrid_nn j.1 (by omega)
    split_ifs at hxJ <;> linarith [hxJ.1]
  have hIcc_eq : Set.Icc (0 : ℝ) 1 = {0} ∪ ⋃ j : Fin K, Jset j := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · intro ⟨hx0, hx1⟩
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · exact Or.inl rfl
      · right
        -- Let `j` be the largest index `< K` with `grid j < x`.
        have hex : ∃ j : Fin K, grid j.1 < x := ⟨⟨0, hK_pos⟩, by rwa [hgrid_0]⟩
        let S := Finset.univ.filter (fun j : Fin K => grid j.1 < x)
        have hS_ne : S.Nonempty := by obtain ⟨j, hj⟩ := hex; exact ⟨j, by simp [S, hj]⟩
        let jmax : Fin K := S.max' hS_ne
        have hjmax_lt : grid jmax.1 < x := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
        refine ⟨jmax, ?_⟩
        dsimp [Jset]
        split_ifs with hj1
        · refine ⟨hjmax_lt, ?_⟩
          by_contra hgt
          push Not at hgt
          have hmem : (⟨jmax.1 + 1, hj1⟩ : Fin K) ∈ S := by simp [S, hgt]
          have hle := S.le_max' ⟨jmax.1 + 1, hj1⟩ hmem
          have : jmax.1 + 1 ≤ jmax.1 := hle
          omega
        · exact ⟨hjmax_lt, hx1⟩
    · rintro (rfl | ⟨j, hj⟩)
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hJ_sub j hj
  -- Masses `μ₀ = μ({0})` and `m_j = μ(J_j)`.
  let μ₀ : ℝ := (μ {0}).toReal
  let m : Fin K → ℝ := fun j => (μ (Jset j)).toReal
  have hμ₀_nn : 0 ≤ μ₀ := ENNReal.toReal_nonneg
  have hm_nn : ∀ j : Fin K, 0 ≤ m j := fun _ => ENNReal.toReal_nonneg
  have htotal_mass : μ₀ + ∑ j : Fin K, m j = a 0 := by
    rw [ha_int 0 hT_pos]
    simp only [pow_zero, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    rw [hIcc_eq, measure_union (Set.disjoint_iUnion_right.mpr hJ_disj0) (MeasurableSet.iUnion hJ_meas),
        measure_iUnion hJ_disj hJ_meas, tsum_fintype,
        ENNReal.toReal_add (measure_ne_top μ _) (ENNReal.sum_ne_top.mpr fun j _ => measure_ne_top μ _),
        ENNReal.toReal_sum (fun j _ => measure_ne_top μ _)]
  -- Obtain telescoping BLT weights `(c_inf, v)` matching `√(Ψ t)` across `t ∈ [0, π]`.
  have hδ0 : δ 0 = 1 := by simp [δ]
  obtain ⟨c_inf, v, hc_pos, hv_nn, hΛ_equiv_raw⟩ :=
    cm_blt_telescoping_bounds hK_pos δ hδ0 hδ_pos hδ_ratio μ₀ m hμ₀_nn hm_nn (by linarith [htotal_mass])
  let Ψ : ℝ → ℝ := fun t => μ₀ + ∑ j : Fin K, m j / (δ (j.1 + 1) + t)
  let Λ : ℝ → ℝ := fun t => c_inf + ∑ j : Fin K, v j / (δ (j.1 + 1) + t)
  have hΨ_nn : ∀ t ≥ 0, 0 ≤ Ψ t := fun t ht =>
    add_nonneg hμ₀_nn (Finset.sum_nonneg fun j _ => div_nonneg (hm_nn j) (by linarith [hδ_pos (j.1 + 1) (by omega)]))
  have hΛ_equiv : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi →
      (1 / (2 * Real.sqrt 2)) * Real.sqrt (Ψ t) ≤ Λ t ∧ Λ t ≤ 40 * Real.sqrt (Ψ t) :=
    hΛ_equiv_raw
  -- Step 4: Define the Stieltjes envelope `F_sym θ := ∫ λ in [0, 1], (1 - min(λ, γ) e^{iθ})⁻¹ dμ(λ)`
  -- and connect `‖A_T(e^{iθ})‖`, `‖F_sym θ‖`, and `‖bltSymbol c_inf v lam (e^{iθ})‖` via `Ψ` and `Λ`!
  let F_sym : ℝ → ℂ := fun θ =>
    ∫ x in Set.Icc (0 : ℝ) 1, ((1 : ℂ) - ((min x γ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))⁻¹ ∂μ
  let M_env : ℝ → ℝ := fun θ => ‖F_sym θ‖
  have hshift_pi : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∃ θ' : ℝ, |θ'| ≤ Real.pi ∧ Complex.exp (Complex.I * (θ' : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
    intro θ hθ
    by_cases hle : θ ≤ Real.pi
    · exact ⟨θ, abs_le.mpr ⟨by linarith [Real.pi_pos, hθ.1], hle⟩, rfl⟩
    · refine ⟨θ - 2 * Real.pi, abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
      have harg : Complex.I * ((θ - 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) - 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hA_env : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖∑ k : Fin T, (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))‖ ≤
      (3 * Real.sqrt 2) * M_env θ := fun _ hθ => cm_blt_symbol_le_stieltjes hT a μ ha_int hθ
  -- Compare `M_env θ = ‖F_sym θ‖` with `Ψ |θ'|` and `‖bltSymbol c_inf v lam (e^{iθ})‖` with `Λ |θ'|`!
  have hJ_comp : ∀ j : Fin K, ∀ x ∈ Jset j,
      (1 / Real.sqrt 2) * δ (j.1 + 1) ≤ 1 - min x γ ∧ 1 - min x γ ≤ Real.sqrt 2 * δ (j.1 + 1) := by
    intro j x hx
    have hmin_bounds : grid j.1 ≤ min x γ ∧ min x γ ≤ grid (j.1 + 1) := by
      dsimp [Jset] at hx
      split_ifs at hx with hj1
      · have hleγ : grid (j.1 + 1) ≤ γ := by
          have hle : (j.1 + 1) ≤ K - 1 := by omega
          have hpow : (2 : ℝ)⁻¹ ^ (K - 1) ≤ (2 : ℝ)⁻¹ ^ (j.1 + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
          have h2lt : ((2 ^ (K - 1) : ℕ) : ℝ) < (T : ℝ) := by exact_mod_cast h2Km1_lt
          have hinv : 1 / (T : ℝ) < (2 : ℝ)⁻¹ ^ (K - 1) := by
            rw [inv_pow, one_div]; exact inv_strictAnti₀ (by positivity) (by simpa using h2lt)
          dsimp [grid, γ]; simp only [hj1, ↓reduceIte]; linarith
        rw [min_eq_left (hx.2.trans hleγ)]
        exact ⟨hx.1.le, hx.2⟩
      · have hjK : j.1 + 1 = K := by omega
        rw [hjK, hgrid_K]
        have hgj_le : grid j.1 ≤ γ := by
          have := hgrid_strict j; rw [hjK, hgrid_K] at this; exact this.le
        exact ⟨le_min hx.1.le hgj_le, min_le_right _ _⟩
    have h1a : 1 - grid j.1 = (2 : ℝ)⁻¹ ^ j.1 := by rw [h1m_grid j.1 (by omega)]; simp [j.isLt]
    have h1b_ge : (1 / 2 : ℝ) * (1 - grid j.1) ≤ 1 - grid (j.1 + 1) := by
      rw [h1a, h1m_grid (j.1 + 1) (by omega)]
      by_cases hj1 : j.1 + 1 < K
      · simp only [hj1, ↓reduceIte]; rw [pow_succ]; ring_nf; exact le_rfl
      · simp only [hj1, ↓reduceIte]
        have hjK : j.1 + 1 = K := by omega
        have h1 : (2 : ℝ)⁻¹ ^ K ≤ 1 / (T : ℝ) := by
          rw [inv_pow, one_div]; exact inv_anti₀ hT_posR (by exact_mod_cast h2K_ge)
        have h2 : (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ j.1 = (2 : ℝ)⁻¹ ^ (j.1 + 1) := by
          rw [pow_succ]; ring
        rw [hjK] at h2
        linarith
    have hδj : δ (j.1 + 1) = Real.sqrt ((1 - grid j.1) * (1 - grid (j.1 + 1))) := by
      simp [δ, j.isLt, lam]
    have ha_pos : 0 < 1 - grid j.1 := by linarith [hgrid_lt1 j.1 (by omega)]
    have hb_pos : 0 < 1 - grid (j.1 + 1) := by linarith [hgrid_lt1 (j.1 + 1) (by omega)]
    have hlo_bound : (1 / Real.sqrt 2) * δ (j.1 + 1) ≤ 1 - grid (j.1 + 1) := by
      rw [hδj]
      have hsq : ((1 / Real.sqrt 2) * Real.sqrt ((1 - grid j.1) * (1 - grid (j.1 + 1)))) ^ 2 ≤
          (1 - grid (j.1 + 1)) ^ 2 := by
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Real.sq_sqrt (mul_pos ha_pos hb_pos).le]
        have hmul := mul_le_mul_of_nonneg_right h1b_ge hb_pos.le
        linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hb_pos.le] at hrt
    have hhi_bound : 1 - grid j.1 ≤ Real.sqrt 2 * δ (j.1 + 1) := by
      rw [hδj]
      have hsq : (1 - grid j.1) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt ((1 - grid j.1) * (1 - grid (j.1 + 1)))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (mul_pos ha_pos hb_pos).le]
        have hmul := mul_le_mul_of_nonneg_left h1b_ge ha_pos.le
        linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq ha_pos.le, Real.sqrt_sq (by positivity)] at hrt
    exact ⟨by linarith [hmin_bounds.2], by linarith [hmin_bounds.1]⟩
  have hF_Ψ : ∀ θ' : ℝ, |θ'| ≤ Real.pi →
      (1 / 2 : ℝ) * Ψ |θ'| ≤ M_env θ' ∧ M_env θ' ≤ (9 * Real.sqrt 2) * Ψ |θ'| := fun θ' hθ'_pi =>
    cm_blt_stieltjes_equiv_psi hT μ (fun j : Fin K => δ (j.1 + 1)) Jset
      (fun j => hδ_pos (j.1 + 1) (by omega)) hJ_meas hJ_sub hJ_disj hJ_disj0 hIcc_eq hJ_comp hθ'_pi
  -- Compare `‖bltSymbol c_inf v lam (e^{iθ'})‖` with `Λ |θ'|`:
  have hL_Λ : ∀ θ' : ℝ, |θ'| ≤ Real.pi →
      (1 / Real.sqrt 2) * Λ |θ'| ≤ ‖bltSymbol c_inf v lam (Complex.exp (Complex.I * (θ' : ℂ)))‖ ∧
      ‖bltSymbol c_inf v lam (Complex.exp (Complex.I * (θ' : ℂ)))‖ ≤ 9 * Λ |θ'| := by
    intro θ' hθ'_pi
    have hΛ_eq : Λ |θ'| = c_inf + ∑ j : Fin K, v j / ((1 - lam j) + |θ'|) := by
      dsimp [Λ]; congr 1
      refine Finset.sum_congr rfl fun j _ => by simp [δ, j.isLt]
    rw [hΛ_eq]
    exact bltSymbol_norm_equiv_partialFraction c_inf v lam hc_pos hv_nn
      (fun j => ⟨(hlam_strict j).1, lt_trans (hlam_strict j).2 hγ_lt1⟩) hθ'_pi
  -- Combine `hF_Ψ`, `hL_Λ`, `hΛ_equiv` into `κ_lo · √(M_env θ) ≤ ‖L(e^{iθ})‖ ≤ κ_up · √(M_env θ)`!
  have hL_env_bounds : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (1 / 20 : ℝ) * Real.sqrt (M_env θ) ≤ ‖bltSymbol c_inf v lam (Complex.exp (Complex.I * (θ : ℂ)))‖ ∧
      ‖bltSymbol c_inf v lam (Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ 510 * Real.sqrt (M_env θ) := by
    intro θ hθ
    obtain ⟨θ', hθ'_pi, hexp_eq⟩ := hshift_pi θ hθ
    have hF_eq : M_env θ = M_env θ' := by dsimp [M_env, F_sym]; simp_rw [hexp_eq]
    rw [hF_eq, ← hexp_eq]
    have hF := hF_Ψ θ' hθ'_pi
    have hL := hL_Λ θ' hθ'_pi
    have hΛ := hΛ_equiv |θ'| (abs_nonneg _) hθ'_pi
    have hΨ_nn' : 0 ≤ Ψ |θ'| := hΨ_nn |θ'| (abs_nonneg _)
    have hrt_F_hi : Real.sqrt (M_env θ') ≤ Real.sqrt (9 * Real.sqrt 2) * Real.sqrt (Ψ |θ'|) := by
      have := Real.sqrt_le_sqrt hF.2; rwa [Real.sqrt_mul (by positivity)] at this
    have hrt_F_lo : Real.sqrt (Ψ |θ'|) ≤ Real.sqrt 2 * Real.sqrt (M_env θ') := by
      have := Real.sqrt_le_sqrt hF.1
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one] at this
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h1 : Real.sqrt (Ψ |θ'|) / Real.sqrt 2 ≤ Real.sqrt (M_env θ') := by
        simpa [one_div, div_eq_mul_inv, mul_comm] using this
      exact (div_le_iff₀ hpos).mp h1 |>.trans_eq (mul_comm _ _)
    have hsq2_le : Real.sqrt 2 ≤ 2 := by
      have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num); rwa [Real.sqrt_sq (by norm_num)] at this
    have h9sq2_le : Real.sqrt (9 * Real.sqrt 2) ≤ 5 := by
      have h1 : 9 * Real.sqrt 2 ≤ 5 ^ 2 := by linarith
      have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by norm_num)] at this
    refine ⟨?_, ?_⟩
    · -- `(1/20) √M ≤ (1/20) · 5 · √Ψ = (1/4) √Ψ = (1/(√2 · 2√2)) √Ψ ≤ (1/√2) Λ ≤ ‖L‖`!
      have hsq2_mul : Real.sqrt 2 * (2 * Real.sqrt 2) = 4 := by
        have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2); linarith
      have h1 : (1 / 4 : ℝ) * Real.sqrt (Ψ |θ'|) ≤ ‖bltSymbol c_inf v lam (Complex.exp (Complex.I * (θ' : ℂ)))‖ := by
        have h2 := mul_le_mul_of_nonneg_left hΛ.1 (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)
        have h3 : (1 / Real.sqrt 2) * ((1 / (2 * Real.sqrt 2)) * Real.sqrt (Ψ |θ'|)) =
            (1 / 4 : ℝ) * Real.sqrt (Ψ |θ'|) := by
          rw [← mul_assoc, one_div_mul_one_div, hsq2_mul]
        linarith
      have h4 : (1 / 20 : ℝ) * Real.sqrt (M_env θ') ≤ (1 / 4 : ℝ) * Real.sqrt (Ψ |θ'|) := by
        have hmul := mul_le_mul_of_nonneg_right h9sq2_le (Real.sqrt_nonneg (Ψ |θ'|))
        linarith
      linarith
    · -- `‖L‖ ≤ 9 Λ ≤ 360 √Ψ ≤ 360 √2 √M < 510 √M`!
      have hsq2_lt : Real.sqrt 2 ≤ 17 / 12 := by
        have : (2 : ℝ) ≤ (17 / 12 : ℝ) ^ 2 := by norm_num
        have := Real.sqrt_le_sqrt this; rwa [Real.sqrt_sq (by norm_num)] at this
      have hmul := mul_le_mul_of_nonneg_right hsq2_lt (Real.sqrt_nonneg (M_env θ'))
      linarith
  -- Step 5: `L¹` bound `(1 / (2π)) ∫_0^{2π} M_env θ dθ ≤ (e / (e - 1)) · H_a` via `stieltjes_envelope_L1_le`!
  obtain ⟨hM_cont, hM_L1⟩ := stieltjes_envelope_L1_le hT a μ ha_int
  have hM_int : IntervalIntegrable M_env volume 0 (2 * Real.pi) :=
    hM_cont.intervalIntegrable 0 (2 * Real.pi)
  -- Step 6: Apply Theorem 5 (`theorem5_asymmetric_spectral_envelope`) to `bltSymbol c_inf v lam`!
  have hblt_hol := bltSymbol_holomorphic_and_minPhase hc_pos v lam hv_nn
    (fun j => (hlam_strict j).1.le) hγ_lt1 (fun j => (hlam_strict j).2.le)
  obtain ⟨ρ, hρ_gt, hL_hol⟩ := hblt_hol.1
  have hblt_series := bltSymbol_hasSum_and_summable c_inf v lam (fun j => by
    rw [abs_of_pos (hlam_strict j).1]; exact lt_trans (hlam_strict j).2 hγ_lt1)
  obtain ⟨r, hLR, _, hmode1, hcost⟩ := theorem5_asymmetric_spectral_envelope
    a (bltImpulse c_inf v lam) (bltSymbol c_inf v lam) hρ_gt hL_hol
    (fun z hz => (hblt_hol.2 z hz).2) hblt_series.1 hblt_series.2
    M_env hM_int (fun _ _ => norm_nonneg _)
    (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 2) (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (0 : ℝ) ≤ 510) hA_env
    (fun θ hθ => (hL_env_bounds θ hθ).1) (fun θ hθ => (hL_env_bounds θ hθ).2)
  have hstate := blt_minStateDim_le T c_inf v lam
  have hH_nn : 0 ≤ harmonicWeight T a :=
    Finset.sum_nonneg fun k _ => div_nonneg (hmono.1 k.1 k.isLt) (by positivity)
  have hconst_le : (3 * Real.sqrt 2) * (510 / (1 / 20 : ℝ)) * (Real.exp 1 / (Real.exp 1 - 1)) ≤ 70000 :=
    cm_blt_const_le
  have hcost_H : costInf (lowerToeplitz T (bltImpulse c_inf v lam)) (lowerToeplitz T r) ≤
      70000 * harmonicWeight T a := by
    calc
      costInf (lowerToeplitz T (bltImpulse c_inf v lam)) (lowerToeplitz T r)
        ≤ (3 * Real.sqrt 2) * (510 / (1 / 20 : ℝ)) *
            ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), M_env θ) := hcost
      _ ≤ (3 * Real.sqrt 2) * (510 / (1 / 20 : ℝ)) *
            ((Real.exp 1 / (Real.exp 1 - 1)) * harmonicWeight T a) :=
          mul_le_mul_of_nonneg_left hM_L1 (by positivity)
      _ = ((3 * Real.sqrt 2) * (510 / (1 / 20 : ℝ)) * (Real.exp 1 / (Real.exp 1 - 1))) *
            harmonicWeight T a := by ring
      _ ≤ 70000 * harmonicWeight T a := mul_le_mul_of_nonneg_right hconst_le hH_nn
  have hcost_gF : costInf (lowerToeplitz T (bltImpulse c_inf v lam)) (lowerToeplitz T r) ≤
      (70000 * Real.sqrt (1 + Real.pi ^ 2)) * gammaF (lowerToeplitz T a) := by
    have hsqPi : 0 < Real.sqrt (1 + Real.pi ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hH_le : harmonicWeight T a ≤ Real.sqrt (1 + Real.pi ^ 2) * gammaF (lowerToeplitz T a) := by
      have := (div_le_iff₀ hsqPi).mp hlb_gammaF; linarith
    calc
      costInf (lowerToeplitz T (bltImpulse c_inf v lam)) (lowerToeplitz T r)
        ≤ 70000 * harmonicWeight T a := hcost_H
      _ ≤ 70000 * (Real.sqrt (1 + Real.pi ^ 2) * gammaF (lowerToeplitz T a)) :=
          mul_le_mul_of_nonneg_left hH_le (by norm_num)
      _ = (70000 * Real.sqrt (1 + Real.pi ^ 2)) * gammaF (lowerToeplitz T a) := by ring
  exact ⟨c_inf, v, lam, r, hc_pos.le, hv_nn, hlam_strict, hstate.1, hstate.2.1,
    hstate.2.1.trans (by omega), hLR, hmode1, hlb_gammaF, gammaF_le_gamma2 hT_pos _,
    gamma2_le_costInf _ _ hLR, hcost_H, hcost_gF⟩

/-! #### Arcsin-Beta BLT Quadrature (`≤ 11 · H`, `≤ (374 / 10) · γ_F`) for Prefix Sums, EMAs, & Sliding Windows (Theorem 9 / Theorem 7 Part B(2)) -/

/-- Wallis even-sine integral identity:
`(2 / π) ∫_0^{π/2} sin(φ)^{2k} dφ = centralBinomCoeff k` for every `k : ℕ`. -/
lemma wallis_sin_even_integral (k : ℕ) :
    (2 / Real.pi) * (∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ (2 * k)) =
      centralBinomCoeff k := by
  induction k with
  | zero =>
    simp only [mul_zero, pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      centralBinomCoeff]
    field_simp [Real.pi_pos.ne']
  | succ k ih =>
    have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hexp, integral_sin_pow (2 * k)]
    simp only [Real.sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul, Real.cos_pi_div_two,
      mul_zero, sub_self, zero_div, zero_add]
    rw [← mul_assoc, mul_comm (2 / Real.pi), mul_assoc, ih, centralBinomCoeff]
    push_cast; ring

/-- **Explicit Arcsin-Beta Stieltjes Representation of `(1 - γ z)^{-1/2}`**:
For any `γ ∈ [0, 1)` and `z ∈ ℂ` with `‖z‖ ≤ 1`,
`G_γ(z) := (2 / π) ∫_0^{π/2} (1 - γ sin²(φ) z)⁻¹ dφ` satisfies `G_γ(z)² = (1 - γ z)⁻¹`. -/
lemma arcsin_beta_sqrt_sq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    let G : ℂ := ((2 / Real.pi : ℝ) : ℂ) *
      ∫ φ in (0 : ℝ)..(Real.pi / 2), ((1 : ℂ) - ((γ * Real.sin φ ^ 2 : ℝ) : ℂ) * z)⁻¹
    G ^ 2 = ((1 : ℂ) - (γ : ℂ) * z)⁻¹ := by
  intro G
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  -- Expand `(1 - γ sin²(φ) z)⁻¹ = ∑' k, (γ sin²(φ) z)^k` and integrate term-by-term!
  have hpt : ∀ φ : ℝ,
      ((1 : ℂ) - ((γ * Real.sin φ ^ 2 : ℝ) : ℂ) * z)⁻¹ =
      ∑' k : ℕ, ((Real.sin φ ^ (2 * k) : ℝ) : ℂ) * ((γ : ℂ) * z) ^ k := by
    intro φ
    have hsin1 : Real.sin φ ^ 2 ≤ 1 := by
      have := Real.abs_sin_le_one φ
      have hsq : |Real.sin φ| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      rwa [sq_abs, one_pow] at hsq
    have hnorm : ‖((γ * Real.sin φ ^ 2 : ℝ) : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hγ0 (sq_nonneg _))]
      calc
        γ * Real.sin φ ^ 2 * ‖z‖ ≤ γ * 1 * 1 := by
          have h1 : γ * Real.sin φ ^ 2 ≤ γ * 1 := mul_le_mul_of_nonneg_left hsin1 hγ0
          exact mul_le_mul h1 hz (norm_nonneg z) (by positivity)
        _ = γ := by ring
        _ < 1 := hγ1
    rw [← (hasSum_geometric_of_norm_lt_one hnorm).tsum_eq]
    refine tsum_congr fun k => ?_
    push_cast; rw [mul_pow, mul_pow, ← pow_mul]; ring
  have hG_eq : G = ∑' k : ℕ, (centralBinomCoeff k : ℂ) * ((γ : ℂ) * z) ^ k := by
    dsimp only [G]
    simp_rw [hpt]
    rw [intervalIntegral.integral_of_le hpi2]
    let μ := volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable
        (fun φ : ℝ => ((Real.sin φ ^ (2 * k) : ℝ) : ℂ) * ((γ : ℂ) * z) ^ k) μ :=
      fun k => (by fun_prop : Continuous _).aestronglyMeasurable
    have hfin : (∑' k : ℕ, ∫⁻ φ : ℝ, ‖((Real.sin φ ^ (2 * k) : ℝ) : ℂ) * ((γ : ℂ) * z) ^ k‖ₑ ∂μ) ≠ ⊤ := by
      have hterm : ∀ k : ℕ,
          (∫⁻ φ : ℝ, ‖((Real.sin φ ^ (2 * k) : ℝ) : ℂ) * ((γ : ℂ) * z) ^ k‖ₑ ∂μ) ≤
          ENNReal.ofReal (γ ^ k * (Real.pi / 2)) := by
        intro k
        have hle : ∀ φ : ℝ,
            ‖((Real.sin φ ^ (2 * k) : ℝ) : ℂ) * ((γ : ℂ) * z) ^ k‖ₑ ≤ ENNReal.ofReal (γ ^ k) := by
          intro φ
          rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, norm_pow, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg hγ0]
          have h1 : |Real.sin φ| ^ (2 * k) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one φ)
          have h2 : (γ * ‖z‖) ^ k ≤ γ ^ k := pow_le_pow_left₀ (by positivity)
            (mul_le_of_le_one_right hγ0 hz) k
          calc
            |Real.sin φ| ^ (2 * k) * (γ * ‖z‖) ^ k ≤ 1 * γ ^ k :=
              mul_le_mul h1 h2 (by positivity) zero_le_one
            _ = γ ^ k := one_mul _
        calc
          ∫⁻ φ : ℝ, ‖((Real.sin φ ^ (2 * k) : ℝ) : ℂ) * ((γ : ℂ) * z) ^ k‖ₑ ∂μ
            ≤ ∫⁻ _φ : ℝ, ENNReal.ofReal (γ ^ k) ∂μ := lintegral_mono hle
          _ = ENNReal.ofReal (γ ^ k) * ENNReal.ofReal (Real.pi / 2) := by
              rw [lintegral_const]; simp [μ, Real.volume_Ioc]
          _ = ENNReal.ofReal (γ ^ k * (Real.pi / 2)) :=
              (ENNReal.ofReal_mul (pow_nonneg hγ0 k)).symm
      refine ne_top_of_le_ne_top ?_ (Summable.tsum_le_tsum hterm CompleteLattice.summable CompleteLattice.summable)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (pow_nonneg hγ0 k) hpi2)
            ((summable_geometric_of_lt_one hγ0 hγ1).mul_right (Real.pi / 2))]
      exact ENNReal.ofReal_ne_top
    rw [MeasureTheory.integral_tsum hmeas hfin, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← intervalIntegral.integral_of_le hpi2, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        wallis_sin_even_integral k]
  rw [hG_eq, sq]
  have hsn : Summable (fun k : ℕ => ‖(centralBinomCoeff k : ℂ) * ((γ : ℂ) * z) ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one hγ0 hγ1)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (centralBinomCoeff_nonneg k),
        norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ0]
    have hck1 : centralBinomCoeff k ≤ 1 := by
      have hsq := (centralBinomCoeff_sq_le k).2
      have h1 : 1 / ((2 * k + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 2 * k + 1 by omega)
      nlinarith [centralBinomCoeff_nonneg k]
    have h2 : (γ * ‖z‖) ^ k ≤ γ ^ k := pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right hγ0 hz) k
    nlinarith [pow_nonneg hγ0 k, centralBinomCoeff_nonneg k]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsn hsn]
  have hterm : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n,
        ((centralBinomCoeff kl.1 : ℂ) * ((γ : ℂ) * z) ^ kl.1) *
        ((centralBinomCoeff kl.2 : ℂ) * ((γ : ℂ) * z) ^ kl.2)) =
      ((γ : ℂ) * z) ^ n := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((centralBinomCoeff a : ℂ) * ((γ : ℂ) * z) ^ a) *
                  ((centralBinomCoeff b : ℂ) * ((γ : ℂ) * z) ^ b)) n]
    have hpull :
        ∑ k ∈ Finset.range (n + 1),
          ((centralBinomCoeff k : ℂ) * ((γ : ℂ) * z) ^ k) *
          ((centralBinomCoeff (n - k) : ℂ) * ((γ : ℂ) * z) ^ (n - k)) =
        (((∑ k ∈ Finset.range (n + 1), centralBinomCoeff k * centralBinomCoeff (n - k) : ℝ) : ℂ)) *
          ((γ : ℂ) * z) ^ n := by
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : ((γ : ℂ) * z) ^ k * ((γ : ℂ) * z) ^ (n - k) = ((γ : ℂ) * z) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      push_cast; rw [← hpow]; ring
    rw [hpull, centralBinomCoeff_conv n, Complex.ofReal_one, one_mul]
  simp_rw [hterm]
  have hγz : ‖(γ : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hγ0 hz) hγ1
  exact (hasSum_geometric_of_norm_lt_one hγz).tsum_eq

/-- **Explicit Clipped Geometric-Dyadic Arcsin-Beta BLT Approximation** (Theorem 4, Step 4):
For any horizon `W ≥ 2`, `γ ∈ (0, 1 - 1 / W]` (for instance `γ = 1 - 1/W` or `γ = min β (1 - 1/W)`),
the `s := 2 * Nat.clog 2 W`-term BLT filter `L(z) = ∑_{j=0}^{s-1} v_j / (1 - λ_j z)` produced by
clipped geometric-dyadic quadrature of the arcsin-Beta integral (having at most `s` active poles,
since clipped breakpoints may repeat with zero weight `v_j = 0` and fallback location `γ / 2`)
satisfies:
* `v_j ≥ 0` and `λ_j ∈ (0, γ) ⊆ (0, 1 - 1 / W)` for every `j : Fin s`,
* `L(z)` is holomorphic past the closed unit disk and minimum-phase (`Re L(z) > 0` on `‖z‖ ≤ 1`),
* For every `θ ∈ ℝ`, writing `ε := √2 · (2^{1/4} - 1)`:
  `(1 - ε) · ‖1 - γ e^{iθ}‖^{-1/2} ≤ ‖L(e^{iθ})‖ ≤ (1 + ε) · ‖1 - γ e^{iθ}‖^{-1/2}`. -/
lemma arcsin_beta_dyadic_blt {W : ℕ} (hW : 2 ≤ W) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ_le : γ ≤ 1 - 1 / (W : ℝ)) :
    let s := 2 * Nat.clog 2 W
    let eps := Real.sqrt 2 * ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)
    ∃ (v lam : Fin s → ℝ),
      (∀ j : Fin s, 0 ≤ v j) ∧
      (∀ j : Fin s, 0 < lam j ∧ lam j < γ) ∧
      (0 < ∑ j : Fin s, v j) ∧
      (∃ ρ : ℝ, 1 < ρ ∧ DifferentiableOn ℂ (bltSymbol 0 v lam) (Metric.closedBall 0 ρ)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, bltSymbol 0 v lam z ≠ 0) ∧
      (∀ θ : ℝ,
        (1 - eps) * Real.sqrt (‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹) ≤
          ‖bltSymbol 0 v lam (Complex.exp (Complex.I * (θ : ℂ)))‖ ∧
        ‖bltSymbol 0 v lam (Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
          (1 + eps) * Real.sqrt (‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹)) := by
  intro s eps
  have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
  have hγ_lt1 : γ < 1 := lt_of_le_of_lt hγ_le (by linarith [show (0 : ℝ) < 1 / (W : ℝ) by positivity])
  have h2K_ge : W ≤ 2 ^ Nat.clog 2 W := Nat.le_pow_clog (by norm_num) W
  -- Clipped geometric-dyadic breakpoints `t_j = min (1 - 2^{-j/2}) γ` for `j = 0, ..., s`.
  let t : ℕ → ℝ := fun j => min (1 - (2 : ℝ) ^ (-(j : ℝ) / 2)) γ
  have ht0 : t 0 = 0 := by
    dsimp [t]; norm_num; exact hγ0.le
  have hts : t s = γ := by
    dsimp [t]
    refine min_eq_right ?_
    have hpow : (2 : ℝ) ^ (-(s : ℝ) / 2) ≤ 1 / (W : ℝ) := by
      have hs_eq : -(s : ℝ) / 2 = -((Nat.clog 2 W : ℕ) : ℝ) := by
        dsimp [s]; push_cast; ring
      rw [hs_eq, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      exact inv_anti₀ hW_pos (by exact_mod_cast h2K_ge)
    linarith
  have ht_mono : ∀ j : ℕ, t j ≤ t (j + 1) := by
    intro j
    dsimp [t]
    refine min_le_min ?_ le_rfl
    have hpow : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (-(j : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; linarith
    linarith
  have ht_bounds : ∀ j : ℕ, 0 ≤ t j ∧ t j ≤ γ := fun j => by
    have h0 : 0 ≤ t j := by
      induction j with
      | zero => rw [ht0]
      | succ j ih => exact ih.trans (ht_mono j)
    exact ⟨h0, min_le_right _ _⟩
  -- Mapped angles `φ j = arcsin √(t j / γ) ∈ [0, π/2]`.
  let φ : ℕ → ℝ := fun j => Real.arcsin (Real.sqrt (t j / γ))
  have hφ0 : φ 0 = 0 := by simp [φ, ht0]
  have hφs : φ s = Real.pi / 2 := by
    simp [φ, hts, div_self hγ0.ne']
  have hφ_mono : ∀ j : ℕ, φ j ≤ φ (j + 1) := fun j =>
    Real.arcsin_le_arcsin (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (ht_mono j) hγ0.le))
  have hφ_range : ∀ j : ℕ, 0 ≤ φ j ∧ φ j ≤ Real.pi / 2 := fun j => by
    have hlo : 0 ≤ φ j := by
      rw [← hφ0]
      induction j with
      | zero => exact le_rfl
      | succ j ih => exact ih.trans (hφ_mono j)
    have hhi : φ j ≤ Real.pi / 2 := by
      have h1 : Real.sqrt (t j / γ) ≤ 1 := by
        have : t j / γ ≤ 1 := (div_le_one hγ0).mpr (ht_bounds j).2
        have := Real.sqrt_le_sqrt this; rwa [Real.sqrt_one] at this
      exact (Real.arcsin_le_arcsin h1).trans (by simp)
    exact ⟨hlo, hhi⟩
  -- On `[φ j, φ (j + 1)]`, `γ sin²(x) ∈ [t j, t (j + 1)]`!
  have hsin_φ : ∀ j : ℕ, γ * Real.sin (φ j) ^ 2 = t j := by
    intro j
    dsimp [φ]
    have hnn : 0 ≤ t j / γ := div_nonneg (ht_bounds j).1 hγ0.le
    have hle1 : t j / γ ≤ 1 := (div_le_one hγ0).mpr (ht_bounds j).2
    have hrt_le1 : Real.sqrt (t j / γ) ≤ 1 := by
      have := Real.sqrt_le_sqrt hle1; rwa [Real.sqrt_one] at this
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (t j / γ)]) hrt_le1, Real.sq_sqrt hnn,
        mul_div_cancel₀ _ hγ0.ne']
  -- Term weights `v j = (2 / π) (φ (j + 1) - φ j) ≥ 0` and pole locations `lam j ∈ (0, γ)`.
  -- When clipped breakpoints coincide (`t j = t (j + 1)`), `v j = 0` and `lam j = γ / 2`, so the
  -- `s`-term sum has at most `s` active poles (valid for the paper's upper bound on state/poles).
  let v : Fin s → ℝ := fun j => (2 / Real.pi) * (φ (j.1 + 1) - φ j.1)
  let lam : Fin s → ℝ := fun j =>
    if t j.1 < t (j.1 + 1) then 1 - Real.sqrt ((1 - t j.1) * (1 - t (j.1 + 1))) else γ / 2
  have hv_nn : ∀ j : Fin s, 0 ≤ v j := fun j =>
    mul_nonneg (by positivity) (sub_nonneg.mpr (hφ_mono j.1))
  have hv_sum : ∑ j : Fin s, v j = 1 := by
    have htel : ∑ j : Fin s, (φ (j.1 + 1) - φ j.1) = φ s - φ 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => φ (j + 1) - φ j), Finset.sum_range_sub]
    dsimp [v]
    rw [← Finset.mul_sum, htel, hφs, hφ0, sub_zero]
    field_simp [Real.pi_pos.ne']
  have hlam_strict : ∀ j : Fin s, 0 < lam j ∧ lam j < γ := by
    intro j
    dsimp [lam]
    split_ifs with hlt
    · have h1 : 0 < 1 - t (j.1 + 1) := by linarith [(ht_bounds (j.1 + 1)).2]
      have h2 : 1 - t (j.1 + 1) < 1 - t j.1 := by linarith
      have hrt1 : 1 - t (j.1 + 1) < Real.sqrt ((1 - t j.1) * (1 - t (j.1 + 1))) := by
        have := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith : (1 - t (j.1 + 1)) ^ 2 < (1 - t j.1) * (1 - t (j.1 + 1)))
        rwa [Real.sqrt_sq h1.le] at this
      have hrt2 : Real.sqrt ((1 - t j.1) * (1 - t (j.1 + 1))) < 1 - t j.1 := by
        have := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith : (1 - t j.1) * (1 - t (j.1 + 1)) < (1 - t j.1) ^ 2)
        rwa [Real.sqrt_sq (by linarith)] at this
      exact ⟨by linarith [(ht_bounds j.1).1], by linarith [(ht_bounds (j.1 + 1)).2]⟩
    · exact ⟨by linarith, by linarith⟩
  -- Holomorphic past unit disk & strictly minimum-phase (`Re L(z) > 0` on `‖z‖ ≤ 1`).
  let ρ0 : ℝ := 1 + (1 - γ) / 2
  have hρ0_gt : 1 < ρ0 := by dsimp [ρ0]; linarith
  have hγρ : γ * ρ0 < 1 := by dsimp [ρ0]; nlinarith [sq_nonneg (1 - γ)]
  have hhol : DifferentiableOn ℂ (bltSymbol 0 v lam) (Metric.closedBall 0 ρ0) := by
    unfold bltSymbol
    refine (differentiableOn_const _).add (DifferentiableOn.fun_sum fun j _ => ?_)
    refine (differentiableOn_const _).div
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))
      fun z hz => ?_
    have hz_le : ‖z‖ ≤ ρ0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hprod : ‖(lam j : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_strict j).1.le]
      calc lam j * ‖z‖ ≤ γ * ρ0 := mul_le_mul (hlam_strict j).2.le hz_le (norm_nonneg z) hγ0.le
        _ < 1 := hγρ
    intro h0
    have heq : (lam j : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hprod; exact lt_irrefl 1 hprod
  have hminPhase : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, bltSymbol 0 v lam z ≠ 0 := by
    intro z hz
    have hz_le : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hre_pos : 0 < (bltSymbol 0 v lam z).re := by
      unfold bltSymbol
      rw [Complex.add_re, Complex.ofReal_zero, Complex.zero_re, zero_add, Complex.re_sum]
      have hterm_ge : ∀ j : Fin s,
          ((1 - γ) / 4) * v j ≤ ((v j : ℂ) / ((1 : ℂ) - (lam j : ℂ) * z)).re := by
        intro j
        rw [div_eq_mul_inv (v j : ℂ), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.inv_re]
        have hre_den : 1 - γ ≤ ((1 : ℂ) - (lam j : ℂ) * z).re := by
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          nlinarith [(hlam_strict j).1, (hlam_strict j).2, (Complex.re_le_norm z).trans hz_le]
        have hnsq_le : Complex.normSq ((1 : ℂ) - (lam j : ℂ) * z) ≤ 4 := by
          rw [← Complex.sq_norm]
          have hnorm : ‖(1 : ℂ) - (lam j : ℂ) * z‖ ≤ 2 := by
            calc ‖(1 : ℂ) - (lam j : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(lam j : ℂ) * z‖ := norm_sub_le _ _
              _ = 1 + lam j * ‖z‖ := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_strict j).1.le]
              _ ≤ 1 + 1 * 1 := by nlinarith [(hlam_strict j).1, (hlam_strict j).2]
              _ = 2 := by norm_num
          nlinarith [norm_nonneg ((1 : ℂ) - (lam j : ℂ) * z)]
        have hnsq_pos : 0 < Complex.normSq ((1 : ℂ) - (lam j : ℂ) * z) := by
          rw [← Complex.sq_norm]
          have hsub := norm_sub_norm_le (1 : ℂ) ((lam j : ℂ) * z)
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_strict j).1.le] at hsub
          have hpos : 0 < ‖(1 : ℂ) - (lam j : ℂ) * z‖ := by nlinarith [(hlam_strict j).1, (hlam_strict j).2]
          exact sq_pos_of_pos hpos
        have hdiv : (1 - γ) / 4 ≤ ((1 : ℂ) - (lam j : ℂ) * z).re / Complex.normSq ((1 : ℂ) - (lam j : ℂ) * z) :=
          div_le_div₀ (by linarith) hre_den hnsq_pos hnsq_le
        nlinarith [hv_nn j]
      calc
        0 < (1 - γ) / 4 := by linarith
        _ = ((1 - γ) / 4) * ∑ j : Fin s, v j := by rw [hv_sum, mul_one]
        _ = ∑ j : Fin s, ((1 - γ) / 4) * v j := Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin s, ((v j : ℂ) / ((1 : ℂ) - (lam j : ℂ) * z)).re := Finset.sum_le_sum fun j _ => hterm_ge j
    intro h0; rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  -- Quadrature error bound on the unit circle via `dyadic_pole_error_bound` + `quadrant_inequality_setIntegral`!
  have hunit_bound : ∀ θ : ℝ,
      (1 - eps) * Real.sqrt (‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹) ≤
        ‖bltSymbol 0 v lam (Complex.exp (Complex.I * (θ : ℂ)))‖ ∧
      ‖bltSymbol 0 v lam (Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
        (1 + eps) * Real.sqrt (‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹) := by
    intro θ
    let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hz1 : ‖z‖ = 1 := by dsimp [z]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    let G : ℂ := ((2 / Real.pi : ℝ) : ℂ) *
      ∫ x in (0 : ℝ)..(Real.pi / 2), ((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹
    have hG_norm : ‖G‖ = Real.sqrt (‖(1 : ℂ) - (γ : ℂ) * z‖⁻¹) := by
      have hsq := arcsin_beta_sqrt_sq hγ0.le hγ_lt1 (by rw [hz1])
      have hnsq : ‖G‖ ^ 2 = ‖(1 : ℂ) - (γ : ℂ) * z‖⁻¹ := by
        rw [← norm_pow, hsq, norm_inv]
      rw [← hnsq, Real.sqrt_sq (norm_nonneg G)]
    -- Continuity of `x ↦ (1 - γ sin²(x) z)⁻¹` on `ℝ`.
    have hkern_ne : ∀ x : ℝ, (1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z ≠ 0 := by
      intro x
      have hsin1 : Real.sin x ^ 2 ≤ 1 := by
        have := Real.abs_sin_le_one x
        have hsq : |Real.sin x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        rwa [sq_abs, one_pow] at hsq
      have hsub := norm_sub_norm_le (1 : ℂ) (((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hγ0.le (sq_nonneg _)),
          hz1, mul_one] at hsub
      exact norm_ne_zero_iff.mp (by nlinarith : 0 < ‖(1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z‖).ne'
    have hkern_cont : Continuous (fun x : ℝ => ((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹) :=
      Continuous.inv₀ (by fun_prop) hkern_ne
    -- Split `G` and `L(z)` into the `s` intervals `[φ j, φ (j + 1)]`.
    have hG_split : G = ∑ j : Fin s, ((2 / Real.pi : ℝ) : ℂ) *
        ∫ x in (φ j.1)..(φ (j.1 + 1)), ((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹ := by
      dsimp only [G]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j =>
        ∫ x in (φ j)..(φ (j + 1)), ((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹),
        intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hkern_cont.intervalIntegrable _ _),
        hφ0, hφs]
    have hL_split : bltSymbol 0 v lam z = ∑ j : Fin s, ((2 / Real.pi : ℝ) : ℂ) *
        ∫ _x in (φ j.1)..(φ (j.1 + 1)), ((1 : ℂ) - (lam j : ℂ) * z)⁻¹ := by
      unfold bltSymbol
      rw [Complex.ofReal_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const, Complex.real_smul]
      dsimp [v]; push_cast; rw [div_eq_mul_inv]; ring
    -- Apply `dyadic_pole_error_bound` on each interval `[φ j, φ (j + 1)]`!
    have hpiece_err : ∀ j : Fin s,
        ‖∫ x in (φ j.1)..(φ (j.1 + 1)),
          (((1 : ℂ) - (lam j : ℂ) * z)⁻¹ - ((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹)‖ ≤
        ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) *
          ∫ x in (φ j.1)..(φ (j.1 + 1)), ‖((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹‖ := by
      intro j
      by_cases hlt : t j.1 < t (j.1 + 1)
      · have hratio : (1 - t j.1) / (1 - t (j.1 + 1)) ≤ Real.sqrt 2 := by
          have ht_le_γ : t j.1 < γ := lt_of_lt_of_le hlt (ht_bounds (j.1 + 1)).2
          have ht_eq : t j.1 = 1 - (2 : ℝ) ^ (-(j.1 : ℝ) / 2) := by
            dsimp [t] at ht_le_γ ⊢
            exact min_eq_left (by
              by_contra h; push Not at h; rw [min_eq_right h.le] at ht_le_γ; exact lt_irrefl _ ht_le_γ)
          have h1a : 1 - t j.1 = (2 : ℝ) ^ (-(j.1 : ℝ) / 2) := by rw [ht_eq]; ring
          have h1b_ge : (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℝ) / 2) ≤ 1 - t (j.1 + 1) := by
            have : t (j.1 + 1) ≤ 1 - (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℝ) / 2) := min_le_left _ _
            linarith
          have hpos_b : 0 < 1 - t (j.1 + 1) := by linarith [(ht_bounds (j.1 + 1)).2]
          have hpos_pow : 0 < (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℝ) / 2) := by positivity
          calc
            (1 - t j.1) / (1 - t (j.1 + 1))
              ≤ (2 : ℝ) ^ (-(j.1 : ℝ) / 2) / (2 : ℝ) ^ (-((j.1 + 1 : ℕ) : ℝ) / 2) := by
                rw [h1a]; exact div_le_div_of_nonneg_left (by positivity) hpos_pow h1b_ge
            _ = (2 : ℝ) ^ (-(j.1 : ℝ) / 2 - -((j.1 + 1 : ℕ) : ℝ) / 2) := (Real.rpow_sub (by norm_num) _ _).symm
            _ = Real.sqrt 2 := by
                rw [Real.sqrt_eq_rpow]; congr 1; push_cast; ring
        have hlam_eq : lam j = 1 - Real.sqrt ((1 - t j.1) * (1 - t (j.1 + 1))) := by simp [lam, hlt]
        calc
          ‖∫ x in (φ j.1)..(φ (j.1 + 1)),
              (((1 : ℂ) - (lam j : ℂ) * z)⁻¹ - ((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹)‖
            ≤ ∫ x in (φ j.1)..(φ (j.1 + 1)),
                ‖((1 : ℂ) - (lam j : ℂ) * z)⁻¹ - ((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹‖ :=
              intervalIntegral.norm_integral_le_integral_norm (hφ_mono j.1)
          _ ≤ ∫ x in (φ j.1)..(φ (j.1 + 1)),
                ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) * ‖((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹‖ := by
              refine intervalIntegral.integral_mono_on (hφ_mono j.1)
                ((continuous_const.sub hkern_cont).norm.intervalIntegrable _ _)
                ((hkern_cont.norm.const_mul _).intervalIntegrable _ _) fun x hx => ?_
              have hx_lo : t j.1 ≤ γ * Real.sin x ^ 2 := by
                rw [← hsin_φ j.1]
                refine mul_le_mul_of_nonneg_left ?_ hγ0.le
                have hsin_nn : 0 ≤ Real.sin (φ j.1) := Real.sin_nonneg_of_nonneg_of_le_pi (hφ_range j.1).1 (by linarith [(hφ_range j.1).2, Real.pi_pos])
                have hsin_mono : Real.sin (φ j.1) ≤ Real.sin x :=
                  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [(hφ_range j.1).1, Real.pi_pos])
                    (hx.2.trans (hφ_range (j.1 + 1)).2) hx.1
                exact pow_le_pow_left₀ hsin_nn hsin_mono 2
              have hx_hi : γ * Real.sin x ^ 2 ≤ t (j.1 + 1) := by
                rw [← hsin_φ (j.1 + 1)]
                refine mul_le_mul_of_nonneg_left ?_ hγ0.le
                have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi
                  ((hφ_range j.1).1.trans hx.1) (by linarith [hx.2, (hφ_range (j.1 + 1)).2, Real.pi_pos])
                have hsin_mono : Real.sin x ≤ Real.sin (φ (j.1 + 1)) :=
                  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [(hφ_range j.1).1, hx.1, Real.pi_pos])
                    (hφ_range (j.1 + 1)).2 hx.2
                exact pow_le_pow_left₀ hsin_nn hsin_mono 2
              have hdy := dyadic_pole_error_bound (ht_bounds j.1).1 hlt
                (lt_of_le_of_lt (ht_bounds (j.1 + 1)).2 hγ_lt1) hratio hx_lo hx_hi hz1
              rw [← hlam_eq] at hdy
              rw [norm_sub_rev, norm_inv, ← div_eq_mul_inv]
              exact hdy
          _ = ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) *
                ∫ x in (φ j.1)..(φ (j.1 + 1)), ‖((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹‖ :=
              intervalIntegral.integral_const_mul _ _
      · -- Empty interval `t j = t (j + 1)`, hence `φ j = φ (j + 1)`, so both integrals are `0`!
        have heq_t : t j.1 = t (j.1 + 1) := le_antisymm (ht_mono j.1) (not_lt.mp hlt)
        have heq_φ : φ j.1 = φ (j.1 + 1) := by simp [φ, heq_t]
        rw [heq_φ, intervalIntegral.integral_same, intervalIntegral.integral_same, norm_zero, mul_zero]
    -- Sum piece errors and apply `quadrant_inequality_setIntegral` to `G`!
    have hdiff_le : ‖bltSymbol 0 v lam z - G‖ ≤ eps * ‖G‖ := by
      have hdiff_split :
          bltSymbol 0 v lam z - G = ∑ j : Fin s, ((2 / Real.pi : ℝ) : ℂ) *
            ∫ x in (φ j.1)..(φ (j.1 + 1)),
              (((1 : ℂ) - (lam j : ℂ) * z)⁻¹ - ((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹) := by
        rw [hL_split, hG_split, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_sub, intervalIntegral.integral_sub intervalIntegrable_const (hkern_cont.intervalIntegrable _ _)]
      have hquad_G :
          (2 / Real.pi) * (∫ x in (0 : ℝ)..(Real.pi / 2), ‖((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹‖) ≤
          Real.sqrt 2 * ‖G‖ := by
        have hre : ∀ x ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
            0 ≤ (((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹).re := by
          intro x _
          rw [Complex.inv_re]
          let u : ℝ := γ * Real.sin x ^ 2
          have h1 : ((1 : ℂ) - (u : ℂ) * z).re = 1 - u * Real.cos θ := by
            dsimp [z]; rw [mul_comm Complex.I, Complex.exp_mul_I]
            simp only [Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
              Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
              add_zero, mul_one]
          change 0 ≤ ((1 : ℂ) - (u : ℂ) * z).re / Complex.normSq ((1 : ℂ) - (u : ℂ) * z)
          rw [h1]
          have hsin1 : Real.sin x ^ 2 ≤ 1 := by
            have := Real.abs_sin_le_one x
            have hsq : |Real.sin x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
            rwa [sq_abs, one_pow] at hsq
          have hu_nn : 0 ≤ u := mul_nonneg hγ0.le (sq_nonneg _)
          have hu_le : u ≤ γ := mul_le_of_le_one_right hγ0.le hsin1
          exact div_nonneg (by nlinarith [Real.cos_le_one θ, hγ_lt1]) (Complex.normSq_nonneg _)
        have him :
            (∀ x ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), 0 ≤ (((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹).im) ∨
            (∀ x ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), (((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹).im ≤ 0) := by
          have him_eq : ∀ x : ℝ, (((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹).im =
              (γ * Real.sin x ^ 2 * Real.sin θ) / Complex.normSq ((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z) := by
            intro x; rw [Complex.inv_im]
            let u : ℝ := γ * Real.sin x ^ 2
            have h1 : ((1 : ℂ) - (u : ℂ) * z).im = -(u * Real.sin θ) := by
              dsimp [z]; rw [mul_comm Complex.I, Complex.exp_mul_I]
              simp only [Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
                Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
                zero_add, add_zero, mul_one, zero_sub]
            change -((1 : ℂ) - (u : ℂ) * z).im / _ = _
            rw [h1, neg_neg]
          rcases le_or_gt 0 (Real.sin θ) with hpos | hneg
          · left; intro x _; rw [him_eq x]
            exact div_nonneg (mul_nonneg (mul_nonneg hγ0.le (sq_nonneg _)) hpos) (Complex.normSq_nonneg _)
          · right; intro x _; rw [him_eq x]
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ0.le (sq_nonneg _)) hneg.le) (Complex.normSq_nonneg _)
        have hq := quadrant_inequality_setIntegral (μ := volume) measurableSet_Ioc
          (hkern_cont.integrableOn_Ioc (μ := volume)) hre him
        rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
        have hG_norm_eq : ‖G‖ = (2 / Real.pi) * ‖∫ x in Set.Ioc (0 : ℝ) (Real.pi / 2),
            ((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹‖ := by
          dsimp [G]
          rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
              norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hG_norm_eq]
        have hmul := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
        simpa [mul_left_comm] using hmul
      have h24_ge1 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
        linarith
      calc
        ‖bltSymbol 0 v lam z - G‖
          ≤ ∑ j : Fin s, ‖((2 / Real.pi : ℝ) : ℂ) *
              ∫ x in (φ j.1)..(φ (j.1 + 1)),
                (((1 : ℂ) - (lam j : ℂ) * z)⁻¹ - ((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹)‖ := by
            rw [hdiff_split]; exact norm_sum_le _ _
        _ = (2 / Real.pi) * ∑ j : Fin s,
              ‖∫ x in (φ j.1)..(φ (j.1 + 1)),
                (((1 : ℂ) - (lam j : ℂ) * z)⁻¹ - ((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹)‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ (2 / Real.pi) * ∑ j : Fin s,
              ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) *
                ∫ x in (φ j.1)..(φ (j.1 + 1)), ‖((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hpiece_err j) (by positivity)
        _ = ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) *
              ((2 / Real.pi) * ∫ x in (0 : ℝ)..(Real.pi / 2), ‖((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹‖) := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j =>
              ∫ x in (φ j)..(φ (j + 1)), ‖((1 : ℂ) - ((γ * Real.sin x ^ 2 : ℝ) : ℂ) * z)⁻¹‖),
              intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hkern_cont.norm.intervalIntegrable _ _),
              hφ0, hφs]; ring
        _ ≤ ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) * (Real.sqrt 2 * ‖G‖) :=
            mul_le_mul_of_nonneg_left hquad_G h24_ge1
        _ = eps * ‖G‖ := by dsimp [eps]; ring
    have htri1 : ‖G‖ - ‖bltSymbol 0 v lam z‖ ≤ ‖bltSymbol 0 v lam z - G‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le G (bltSymbol 0 v lam z)
    have htri2 : ‖bltSymbol 0 v lam z‖ - ‖G‖ ≤ ‖bltSymbol 0 v lam z - G‖ :=
      norm_sub_norm_le (bltSymbol 0 v lam z) G
    rw [← hG_norm]
    constructor <;> linarith
  exact ⟨v, lam, hv_nn, hlam_strict, by rw [hv_sum]; exact zero_lt_one,
    ⟨ρ0, hρ0_gt, hhol⟩, hminPhase, hunit_bound⟩

/-- **Theorem 4 (`thm:cm-blt` — Explicit `< 12` / `< 39` Constants for Single-Pole EMAs `β^k` & Prefix Sums `P_T`)**:
For any `T ≥ 2` and decay `β ∈ (0, 1]` (taking `β = 1` gives prefix sums `P_T`), the explicit
clipped geometric-dyadic arcsin-Beta BLT with `s = 2 * Nat.clog 2 T` terms (at most `s` active
poles, since clipped breakpoints may yield zero weights and repeated locations) with locations
strictly in `(0, 1 - 1 / T)` achieves:
* `minStateDim L_T id id ≤ 2 * Nat.clog 2 T`,
* Mode-I state bound `minStateDim R_T id id ≤ 2 * Nat.clog 2 T + minStateDim A_T id id`,
* Lower/comparison chain `H_a / √(1 + π²) ≤ γ_F(A_T) ≤ γ_2(A_T) ≤ ℰ_∞(L_T, R_T)`, and
* The two explicit non-asymptotic upper bounds `ℰ_∞(L_T, R_T) ≤ 11 · H_a` (`< 12 · H_a`) and
  `ℰ_∞(L_T, R_T) ≤ (374 / 10) · γ_F(A_T)` (`< 39 · γ_F(A_T)`, via `√(1 + π²) ≤ 34 / 10` so
  `11 · √(1 + π²) ≤ 374 / 10`).
(These are explicit `O(1)`-optimal constants, not asymptotically sharp constants.) -/
theorem theorem4_single_pole_blt_sharp {T : ℕ} (hT : 2 ≤ T) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let a : ℕ → ℝ := fun k => β ^ k
    let s := 2 * Nat.clog 2 T
    ∃ (v lam : Fin s → ℝ) (r : ℕ → ℝ),
      let L_T := lowerToeplitz T (bltImpulse 0 v lam)
      let R_T := lowerToeplitz T r
      let A_T := lowerToeplitz T a
      (∀ j : Fin s, 0 ≤ v j) ∧
      (∀ j : Fin s, 0 < lam j ∧ lam j < 1 - 1 / (T : ℝ)) ∧
      IsCausal L_T id id ∧
      minStateDim L_T id id ≤ s ∧
      L_T * R_T = A_T ∧
      minStateDim R_T id id ≤ s + minStateDim A_T id id ∧
      harmonicWeight T a / Real.sqrt (1 + Real.pi ^ 2) ≤ gammaF A_T ∧
      gammaF A_T ≤ gamma2 A_T ∧
      gamma2 A_T ≤ costInf L_T R_T ∧
      costInf L_T R_T ≤ 11 * harmonicWeight T a ∧
      costInf L_T R_T ≤ (374 / 10 : ℝ) * gammaF A_T := by
  intro a s
  have hT_pos : 0 < T := by omega
  let γ : ℝ := min β (1 - 1 / (T : ℝ))
  have hγ_pos : 0 < γ := lt_min hβ0 (by
    have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have : 1 / (T : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT2
    linarith)
  have hγ_le : γ ≤ 1 - 1 / (T : ℝ) := min_le_right _ _
  have hγ_lt1 : γ < 1 := lt_of_le_of_lt hγ_le (by linarith [show (0 : ℝ) < 1 / (T : ℝ) by positivity])
  obtain ⟨v, lam, hv_nn, hlam_lt, _, ⟨ρ, hρ_gt, hhol⟩, hminP, hunit⟩ :=
    arcsin_beta_dyadic_blt hT hγ_pos hγ_le
  let eps : ℝ := Real.sqrt 2 * ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)
  have heps_lt : eps < 27 / 100 := by
    have hsq2 : Real.sqrt 2 < 142 / 100 := by
      have : (2 : ℝ) < (142 / 100 : ℝ) ^ 2 := by norm_num
      have := Real.sqrt_lt_sqrt (by norm_num) this; rwa [Real.sqrt_sq (by norm_num)] at this
    have h24 : (2 : ℝ) ^ (1 / 4 : ℝ) < 119 / 100 := by
      have h1 : (2 : ℝ) < (119 / 100 : ℝ) ^ 4 := by norm_num
      by_contra hge; push Not at hge
      have h2 : (119 / 100 : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
      have h3 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have h24_gt1 : 1 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    dsimp [eps]; nlinarith [Real.sqrt_nonneg 2]
  have h1m_eps_pos : 0 < 1 - eps := by linarith
  have h1p_eps_nn : 0 ≤ 1 + eps := by
    have : 0 ≤ eps := mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by norm_num)))
    linarith
  let M : ℝ → ℝ := fun θ => ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹
  have hM_cont : Continuous M := by
    refine Continuous.inv₀ (Continuous.norm (by fun_prop)) fun θ => ?_
    have hsub := norm_sub_norm_le (1 : ℂ) ((γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    have hexp_n : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le, hexp_n, mul_one] at hsub
    exact (by linarith : 0 < ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖).ne'
  have hA_env : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖∑ k : Fin T, (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))‖ ≤ 3 * M θ := by
    intro θ hθ
    -- Shift `θ ∈ [0, 2π]` to `θ' ∈ [-π, π]`.
    obtain ⟨θ', hθ'_pi, hexp_eq⟩ :
        ∃ θ' : ℝ, |θ'| ≤ Real.pi ∧ Complex.exp (Complex.I * (θ' : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
      by_cases hle : θ ≤ Real.pi
      · exact ⟨θ, abs_le.mpr ⟨by linarith [Real.pi_pos, hθ.1], hle⟩, rfl⟩
      · refine ⟨θ - 2 * Real.pi, abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
        have harg : Complex.I * ((θ - 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) - 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have hker := stieltjes_kernel_bound hT hβ0.le hβ1 hθ'_pi
    have hsum_eq :
        ∑ k : Fin T, (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ)) =
        ∑ k : Fin T, ((β : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (k : ℕ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [a]; push_cast; rw [mul_pow, hexp_eq, ← Complex.exp_natCast_mul]; congr 2; ring
    have hden_pos : 0 < ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖ := by
      have hsub := norm_sub_norm_le (1 : ℂ) ((γ : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))
      have hexp_n : ‖Complex.exp (Complex.I * (θ' : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ'
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le, hexp_n, mul_one] at hsub
      linarith
    rw [hsum_eq]; dsimp only [M]; rw [← hexp_eq, ← div_eq_mul_inv, le_div_iff₀ hden_pos]
    exact hker
  have hblt_series := bltSymbol_hasSum_and_summable 0 v lam (fun j => by
    rw [abs_of_pos (hlam_lt j).1]; exact lt_trans (hlam_lt j).2 hγ_lt1)
  obtain ⟨r, hLR, _, hmode1, hcost⟩ := theorem5_asymmetric_spectral_envelope
    a (bltImpulse 0 v lam) (bltSymbol 0 v lam) hρ_gt hhol hminP hblt_series.1 hblt_series.2
    M (hM_cont.intervalIntegrable 0 (2 * Real.pi)) (fun _ _ => inv_nonneg.mpr (norm_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 3) h1m_eps_pos h1p_eps_nn hA_env
    (fun θ _ => (hunit θ).1) (fun θ _ => (hunit θ).2)
  have hL1 := single_pole_L1_le hT hβ0.le hβ1
  have hH_nn : 0 ≤ harmonicWeight T a :=
    Finset.sum_nonneg fun k _ => div_nonneg (pow_nonneg hβ0.le _) (by positivity)
  have hconst11 : 3 * ((1 + eps) / (1 - eps)) * (Real.exp 1 / (Real.exp 1 - 1)) ≤ 11 := by
    have hfrac : (1 + eps) / (1 - eps) ≤ (1 + 27 / 100 : ℝ) / (1 - 27 / 100) := by
      rw [div_le_div_iff₀ h1m_eps_pos (by norm_num)]; linarith
    have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he_ratio : Real.exp 1 / (Real.exp 1 - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h1 : 3 * ((1 + eps) / (1 - eps)) ≤ 3 * ((1 + 27 / 100 : ℝ) / (1 - 27 / 100)) := by linarith
    nlinarith [div_nonneg h1p_eps_nn h1m_eps_pos.le]
  have hcost11 : costInf (lowerToeplitz T (bltImpulse 0 v lam)) (lowerToeplitz T r) ≤
      11 * harmonicWeight T a := by
    calc
      costInf (lowerToeplitz T (bltImpulse 0 v lam)) (lowerToeplitz T r)
        ≤ 3 * ((1 + eps) / (1 - eps)) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), M θ) := hcost
      _ ≤ 3 * ((1 + eps) / (1 - eps)) * ((Real.exp 1 / (Real.exp 1 - 1)) * harmonicWeight T a) :=
          mul_le_mul_of_nonneg_left (by simpa [M, γ, harmonicWeight, a] using hL1) (by positivity)
      _ = (3 * ((1 + eps) / (1 - eps)) * (Real.exp 1 / (Real.exp 1 - 1))) * harmonicWeight T a := by ring
      _ ≤ 11 * harmonicWeight T a := mul_le_mul_of_nonneg_right hconst11 hH_nn
  have hmono := isCompletelyMonotone_nonneg_antitone (isCompletelyMonotone_expDecay T hβ0.le hβ1)
  have hlb_gF : harmonicWeight T a / Real.sqrt (1 + Real.pi ^ 2) ≤ gammaF (lowerToeplitz T a) :=
    le_gammaF fun _ L R hLR' => (theorem4_monotone_lower_bound hT_pos a hmono.1 hmono.2 L R hLR').1
  have hcost374 : costInf (lowerToeplitz T (bltImpulse 0 v lam)) (lowerToeplitz T r) ≤
      (374 / 10 : ℝ) * gammaF (lowerToeplitz T a) := by
    have hsqPi_pos : 0 < Real.sqrt (1 + Real.pi ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsqPi_lt : Real.sqrt (1 + Real.pi ^ 2) ≤ 34 / 10 := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hsq : 1 + Real.pi ^ 2 ≤ (34 / 10 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
      have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (by norm_num)] at this
    have hH_le : harmonicWeight T a ≤ Real.sqrt (1 + Real.pi ^ 2) * gammaF (lowerToeplitz T a) := by
      have := (div_le_iff₀ hsqPi_pos).mp hlb_gF; linarith
    nlinarith [gammaF_nonneg (lowerToeplitz T a)]
  have hstate := blt_minStateDim_le T 0 v lam
  exact ⟨v, lam, r, hv_nn, fun j => ⟨(hlam_lt j).1, lt_of_lt_of_le (hlam_lt j).2 hγ_le⟩,
    hstate.1, hstate.2.1, hLR, le_trans hmode1 (Nat.add_le_add_right hstate.2.1 _),
    hlb_gF, gammaF_le_gamma2 hT_pos _, gamma2_le_costInf _ _ hLR, hcost11, hcost374⟩

/-- **Theorem 4 (`thm:cm-blt` — Prefix-Sum `P_T` Positive BLT, Mode-I `≤ 2⌈log₂ T⌉ + 1`, `≤ 11 · H_T`, `≤ (374 / 10) · γ_F`)**:
Specialization of `theorem4_single_pole_blt_sharp` to prefix sums `P_T` (`β = 1`), giving an
`s = 2⌈log₂ T⌉`-term BLT (at most `s` active poles) with Mode-I state `minStateDim L_T ≤ 2⌈log₂ T⌉`
and `minStateDim R_T ≤ 2⌈log₂ T⌉ + 1` (since `s(P_T) = 1`), and explicit non-asymptotic bounds
`ℰ_∞(L_T, R_T) ≤ 11 · H_T` (`< 12 · H_T`) and `ℰ_∞(L_T, R_T) ≤ (374 / 10) · γ_F(P_T)`
(`< 39 · γ_F(P_T)`). -/
theorem theorem4_prefixSum_blt_sharp {T : ℕ} (hT : 2 ≤ T) :
    let s := 2 * Nat.clog 2 T
    let H_T := ∑ k : Fin T, (1 : ℝ) / ((k : ℕ) + 1 : ℝ)
    ∃ (v lam : Fin s → ℝ) (r : ℕ → ℝ),
      let L_T := lowerToeplitz T (bltImpulse 0 v lam)
      let R_T := lowerToeplitz T r
      (∀ j : Fin s, 0 ≤ v j) ∧
      (∀ j : Fin s, 0 < lam j ∧ lam j < 1 - 1 / (T : ℝ)) ∧
      IsCausal L_T id id ∧
      minStateDim L_T id id ≤ s ∧
      minStateDim R_T id id ≤ s + 1 ∧
      L_T * R_T = prefixSum T ∧
      H_T / Real.sqrt (1 + Real.pi ^ 2) ≤ gammaF (prefixSum T) ∧
      gammaF (prefixSum T) ≤ gamma2 (prefixSum T) ∧
      gamma2 (prefixSum T) ≤ costInf L_T R_T ∧
      costInf L_T R_T ≤ 11 * H_T ∧
      costInf L_T R_T ≤ (374 / 10 : ℝ) * gammaF (prefixSum T) := by
  intro s H_T
  obtain ⟨v, lam, r, hv, hlam, hL_c, hL_s, hLR, hR_s, hlb, hgFg2, hg2c, hc11, hc374⟩ :=
    theorem4_single_pole_blt_sharp hT zero_lt_one le_rfl
  have hP_eq : lowerToeplitz T (fun k => (1 : ℝ) ^ k) = prefixSum T := by
    ext i j; simp [lowerToeplitz, prefixSum]
  have hP_causal : IsCausal (prefixSum T) id id := fun i j hij => by
    have hnot : ¬ (j : ℕ) ≤ (i : ℕ) := not_le.mpr hij
    simp only [prefixSum, hnot, ↓reduceIte]
  have hP_dim : minStateDim (prefixSum T) id id = 1 := by
    rw [theorem1_minimal_realization hP_causal, qrank_prefixSum hT]
  rw [hP_eq] at hLR hR_s hlb hgFg2 hg2c hc374
  rw [hP_dim] at hR_s
  have hH_eq : harmonicWeight T (fun k => (1 : ℝ) ^ k) = H_T := by
    simp [harmonicWeight, H_T]
  rw [hH_eq] at hlb hc11
  exact ⟨v, lam, r, hv, hlam, hL_c, hL_s, hR_s, hLR, hlb, hgFg2, hg2c, hc11, hc374⟩

/-- **Theorem 9 (`thm:sliding`) & Theorem 7, Part B(2) (`O(log w)`-State Mode-II Sliding-Window BLT)**:
For any horizon `T ≥ 2` and window `2 ≤ w ≤ T`, applying the clipped geometric-dyadic arcsin-Beta
BLT with `γ = 1 - 1 / w` produces a causal BLT noise correlator `L_T` with `s = 2 * Nat.clog 2 w`
terms (at most `s` active poles, with locations strictly in `(0, 1 - 1 / w)`, completely
independent of `T`) and exact causal complement `R_T` satisfying `L_T * R_T = slidingWindow T w`,
`minStateDim L_T id id ≤ 2 * Nat.clog 2 w`, and `ℰ_∞(L_T, R_T) ≤ 11 · H_w` (`< 12 · H_w`, where
`H_w = ∑_{k < w} 1 / (k + 1)`).
(Note: This bounds the Mode-II noise correlator `L_T` alone and omits both the paper's tightened
Proposition A.1 constant `< 8` and an explicit comparison to `γ₂(W^{(w)})`.) -/
theorem theorem9_slidingWindow_blt {T w : ℕ} (hw2 : 2 ≤ w) (hwT : w ≤ T) :
    let s := 2 * Nat.clog 2 w
    let H_w := ∑ k : Fin w, (1 : ℝ) / ((k : ℕ) + 1 : ℝ)
    ∃ (v lam : Fin s → ℝ) (r : ℕ → ℝ),
      let L_T := lowerToeplitz T (bltImpulse 0 v lam)
      let R_T := lowerToeplitz T r
      (∀ j : Fin s, 0 ≤ v j) ∧
      (∀ j : Fin s, 0 < lam j ∧ lam j < 1 - 1 / (w : ℝ)) ∧
      IsCausal L_T id id ∧
      minStateDim L_T id id ≤ s ∧
      L_T * R_T = slidingWindow T w ∧
      costInf L_T R_T ≤ 11 * H_w := by
  intro s H_w
  let a : ℕ → ℝ := fun k => if k < w then 1 else 0
  have hW_eq : lowerToeplitz T a = slidingWindow T w := by
    ext i j; unfold lowerToeplitz slidingWindow a
    by_cases hji : (j : ℕ) ≤ (i : ℕ) <;> by_cases hlt : (i : ℕ) - (j : ℕ) < w <;> simp [hji, hlt]
  let γ : ℝ := 1 - 1 / (w : ℝ)
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    have hw2R : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
    have : 1 / (w : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hw2R
    linarith
  have hγ_lt1 : γ < 1 := by dsimp [γ]; linarith [show (0 : ℝ) < 1 / (w : ℝ) by positivity]
  obtain ⟨v, lam, hv_nn, hlam_lt, _, ⟨ρ, hρ_gt, hhol⟩, hminP, hunit⟩ :=
    arcsin_beta_dyadic_blt hw2 hγ_pos le_rfl
  let eps : ℝ := Real.sqrt 2 * ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)
  have heps_lt : eps < 27 / 100 := by
    have hsq2 : Real.sqrt 2 < 142 / 100 := by
      have : (2 : ℝ) < (142 / 100 : ℝ) ^ 2 := by norm_num
      have := Real.sqrt_lt_sqrt (by norm_num) this; rwa [Real.sqrt_sq (by norm_num)] at this
    have h24 : (2 : ℝ) ^ (1 / 4 : ℝ) < 119 / 100 := by
      have h1 : (2 : ℝ) < (119 / 100 : ℝ) ^ 4 := by norm_num
      by_contra hge; push Not at hge
      have h2 : (119 / 100 : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
      have h3 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have h24_gt1 : 1 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    dsimp [eps]; nlinarith [Real.sqrt_nonneg 2]
  have h1m_eps_pos : 0 < 1 - eps := by linarith
  have h1p_eps_nn : 0 ≤ 1 + eps := by
    have : 0 ≤ eps := mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by norm_num)))
    linarith
  let M : ℝ → ℝ := fun θ => ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹
  have hM_cont : Continuous M := by
    refine Continuous.inv₀ (Continuous.norm (by fun_prop)) fun θ => ?_
    have hsub := norm_sub_norm_le (1 : ℂ) ((γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    have hexp_n : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le, hexp_n, mul_one] at hsub
    exact (by linarith : 0 < ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖).ne'
  have hA_env : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖∑ k : Fin T, (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))‖ ≤ 3 * M θ := by
    intro θ hθ
    obtain ⟨θ', hθ'_pi, hexp_eq⟩ :
        ∃ θ' : ℝ, |θ'| ≤ Real.pi ∧ Complex.exp (Complex.I * (θ' : ℂ)) = Complex.exp (Complex.I * (θ : ℂ)) := by
      by_cases hle : θ ≤ Real.pi
      · exact ⟨θ, abs_le.mpr ⟨by linarith [Real.pi_pos, hθ.1], hle⟩, rfl⟩
      · refine ⟨θ - 2 * Real.pi, abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
        have harg : Complex.I * ((θ - 2 * Real.pi : ℝ) : ℂ) = Complex.I * (θ : ℂ) - 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have hsum_eq :
        ∑ k : Fin T, (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ)) =
        ∑ k : Fin w, ((1 : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))) ^ (k : ℕ) := by
      let S := Finset.univ.filter (fun k : Fin T => (k : ℕ) < w)
      have h1 :
          ∑ k : Fin T, (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ)) =
          ∑ k ∈ S, Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => by dsimp [a]; split_ifs <;> simp
      rw [h1]
      symm
      refine Finset.sum_bij (fun k _ => (Fin.castLE hwT k : Fin T)) ?_ ?_ ?_ ?_
      · intro k _; simp [S, k.isLt]
      · intro k₁ _ k₂ _ h; exact Fin.castLE_injective hwT h
      · intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro k _
        simp only [one_mul, Fin.val_castLE, hexp_eq, ← Complex.exp_natCast_mul]
        congr 1; ring
    have hker := stieltjes_kernel_bound hw2 zero_le_one le_rfl hθ'_pi
    have hmin_eq : min (1 : ℝ) (1 - 1 / (w : ℝ)) = γ := min_eq_right hγ_lt1.le
    dsimp only at hker
    rw [hmin_eq] at hker
    have hden_pos : 0 < ‖(1 : ℂ) - (γ : ℂ) * Complex.exp (Complex.I * (θ' : ℂ))‖ := by
      have hsub := norm_sub_norm_le (1 : ℂ) ((γ : ℂ) * Complex.exp (Complex.I * (θ' : ℂ)))
      have hexp_n : ‖Complex.exp (Complex.I * (θ' : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ'
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le, hexp_n, mul_one] at hsub
      linarith
    rw [hsum_eq]; dsimp only [M]; rw [← hexp_eq, ← div_eq_mul_inv, le_div_iff₀ hden_pos]
    simpa using hker
  have hblt_series := bltSymbol_hasSum_and_summable 0 v lam (fun j => by
    rw [abs_of_pos (hlam_lt j).1]; exact lt_trans (hlam_lt j).2 hγ_lt1)
  obtain ⟨r, hLR, _, _, hcost⟩ := theorem5_asymmetric_spectral_envelope
    a (bltImpulse 0 v lam) (bltSymbol 0 v lam) hρ_gt hhol hminP hblt_series.1 hblt_series.2
    M (hM_cont.intervalIntegrable 0 (2 * Real.pi)) (fun _ _ => inv_nonneg.mpr (norm_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 3) h1m_eps_pos h1p_eps_nn hA_env
    (fun θ _ => (hunit θ).1) (fun θ _ => (hunit θ).2)
  rw [hW_eq] at hLR
  have hL1 := single_pole_L1_le hw2 zero_le_one le_rfl
  have hmin1 : min (1 : ℝ) (1 - 1 / (w : ℝ)) = γ := min_eq_right hγ_lt1.le
  dsimp only at hL1
  rw [hmin1] at hL1
  have hH_nn : 0 ≤ H_w := Finset.sum_nonneg fun k _ => by positivity
  have hconst11 : 3 * ((1 + eps) / (1 - eps)) * (Real.exp 1 / (Real.exp 1 - 1)) ≤ 11 := by
    have hfrac : (1 + eps) / (1 - eps) ≤ (1 + 27 / 100 : ℝ) / (1 - 27 / 100) := by
      rw [div_le_div_iff₀ h1m_eps_pos (by norm_num)]; linarith
    have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he_ratio : Real.exp 1 / (Real.exp 1 - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h1 : 3 * ((1 + eps) / (1 - eps)) ≤ 3 * ((1 + 27 / 100 : ℝ) / (1 - 27 / 100)) := by linarith
    nlinarith [div_nonneg h1p_eps_nn h1m_eps_pos.le]
  have hcost11 : costInf (lowerToeplitz T (bltImpulse 0 v lam)) (lowerToeplitz T r) ≤ 11 * H_w := by
    calc
      costInf (lowerToeplitz T (bltImpulse 0 v lam)) (lowerToeplitz T r)
        ≤ 3 * ((1 + eps) / (1 - eps)) * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), M θ) := hcost
      _ ≤ 3 * ((1 + eps) / (1 - eps)) * ((Real.exp 1 / (Real.exp 1 - 1)) * H_w) :=
          mul_le_mul_of_nonneg_left (by simpa [M, H_w] using hL1) (by positivity)
      _ = (3 * ((1 + eps) / (1 - eps)) * (Real.exp 1 / (Real.exp 1 - 1))) * H_w := by ring
      _ ≤ 11 * H_w := mul_le_mul_of_nonneg_right hconst11 hH_nn
  have hstate := blt_minStateDim_le T 0 v lam
  exact ⟨v, lam, r, hv_nn, hlam_lt, hstate.1, hstate.2.1, hLR, hcost11⟩

end Theorem4

/-! ### Section 6: Connection to `DPTheory.ZCDP` Gaussian Mechanism Calibration -/

section ZCDPCalibration

/-- Single-entry `ℓ₁`-bounded stream adjacency for continual observation:
two streams `x, y : Fin T → ℝ` are adjacent if they differ in at most one coordinate `j`
with `|x j - y j| ≤ 1`. -/
def SingleEntryAdj {T : ℕ} (x y : Fin T → ℝ) : Prop :=
  ∃ j : Fin T, |x j - y j| ≤ 1 ∧ ∀ i : Fin T, i ≠ j → x i = y i

/-- The `m`-channel independent Gaussian DP-MF encoder mechanism `x ↦ N(R x, v I_m)`.
Note: Encoder `ρ`-zCDP is **sufficient** for released-mechanism `ρ`-zCDP (via post-processing,
`dpMFReleaseMech_probZCDP_of_encoder`), but **not necessary** when `L` has a nontrivial kernel.
The general released-mechanism privacy characterization is captured by `dpMFReleaseMech` and
`dpMFReleaseMech_zcdp_exists_projected_encoder` below. -/
noncomputable def dpMFEncoderMech {T m : ℕ}
    (R : Matrix (Fin m) (Fin T) ℝ) (v : ℝ≥0) (x : Fin T → ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun c : Fin m => gaussianReal ((R *ᵥ x) c) v)

instance instIsProbabilityMeasureDpMFEncoderMech {T m : ℕ}
    (R : Matrix (Fin m) (Fin T) ℝ) (v : ℝ≥0) (x : Fin T → ℝ) :
    IsProbabilityMeasure (dpMFEncoderMech R v x) :=
  Measure.pi.instIsProbabilityMeasure _

/-- The actual **released** DP-MF mechanism `x ↦ L (R x + z) = (L * R) x + L z`, `z ~ N(0, v I_m)`,
obtained by applying the linear noise correlator `L` to the noisy encoded vector `R x + z`. -/
noncomputable def dpMFReleaseMech {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (v : ℝ≥0) (x : Fin T → ℝ) : Measure (Fin T → ℝ) :=
  (dpMFEncoderMech R v x).map (L *ᵥ ·)

lemma measurable_mulVec {T m : ℕ} (M : Matrix (Fin T) (Fin m) ℝ) :
    Measurable (fun z : Fin m → ℝ => M *ᵥ z) := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun c _ => measurable_const.mul (measurable_pi_apply c)

instance instIsProbabilityMeasureDpMFReleaseMech {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (v : ℝ≥0) (x : Fin T → ℝ) :
    IsProbabilityMeasure (dpMFReleaseMech L R v x) :=
  ⟨by rw [dpMFReleaseMech, Measure.map_apply (measurable_mulVec L) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

/-- Shift representation of the Gaussian encoder: `N(R x, v I_m) = Law(R x + z)` for `z ~ N(0, v I_m)`. -/
lemma dpMFEncoderMech_eq_shift {T m : ℕ}
    (R : Matrix (Fin m) (Fin T) ℝ) (v : ℝ≥0) (x : Fin T → ℝ) :
    dpMFEncoderMech R v x =
      (Measure.pi fun _ : Fin m => gaussianReal 0 v).map (fun z => R *ᵥ x + z) := by
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin m => gaussianReal 0 v)
    (f := fun c (t : ℝ) => (R *ᵥ x) c + t) (fun c => (measurable_const_add _).aemeasurable)
  rw [show (fun z : Fin m → ℝ => R *ᵥ x + z) = fun z c => (R *ᵥ x) c + z c from rfl, hpi]
  unfold dpMFEncoderMech
  congr 1; funext c
  rw [gaussianReal_map_const_add, zero_add]

/-- Shift representation of the released DP-MF mechanism:
`Law(L (R x + z)) = Law((L * R) x + L z)` for `z ~ N(0, v I_m)`. -/
lemma dpMFReleaseMech_eq_shift {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (v : ℝ≥0) (x : Fin T → ℝ) :
    dpMFReleaseMech L R v x =
      (Measure.pi fun _ : Fin m => gaussianReal 0 v).map (fun z => (L * R) *ᵥ x + L *ᵥ z) := by
  unfold dpMFReleaseMech
  have hmeas_add : Measurable (fun z : Fin m → ℝ => R *ᵥ x + z) :=
    measurable_const.add measurable_id
  rw [dpMFEncoderMech_eq_shift, Measure.map_map (measurable_mulVec L) hmeas_add]
  congr 1; funext z
  simp [Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- Calibrated worst-case (`ℓ_∞`) Gaussian noise standard deviation `√v · ‖L‖_{2→∞}`. -/
noncomputable def calibratedInfRMSE {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (v : ℝ≥0) : ℝ :=
  Real.sqrt (v : ℝ) * normTwoToInf L

/-- Calibrated root-mean-square (Frobenius) Gaussian noise standard deviation
`√v · (1 / √T) · ‖L‖_F`. -/
noncomputable def calibratedFrobRMSE {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (v : ℝ≥0) : ℝ :=
  Real.sqrt (v : ℝ) * ((1 / Real.sqrt (T : ℝ)) * frobNorm L)

/-! #### Exact Variance, Covariance-Trace MSE, & RMSE Bridge for `dpMFReleaseMech` -/

/-- **Exact Per-Coordinate Variance of Correlated Noise `L z`**:
For `z ~ N(0, v I_m)` and every coordinate `i : Fin T`, `Var[(L z)_i] = v · ‖L_{i,:}‖₂²`. -/
theorem dpMFReleaseMech_coord_variance {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (v : ℝ≥0) (i : Fin T) :
    Var[fun z : Fin m → ℝ => (L *ᵥ z) i; Measure.pi fun _ : Fin m => gaussianReal 0 v] =
      (v : ℝ) * rowNormSq L i := by
  have h := variance_sum_pi (μ := fun _ : Fin m => gaussianReal 0 v)
    (X := fun c x => L i c * x) (fun c => (memLp_id_gaussianReal 2).const_mul _)
  have e : (fun z : Fin m → ℝ => (L *ᵥ z) i) = ∑ c : Fin m, fun z : Fin m → ℝ => L i c * z c := by
    funext z; simp [Matrix.mulVec, dotProduct]
  rw [e, h, rowNormSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [variance_const_mul, variance_fun_id_gaussianReal, mul_comm]

/-- **Exact Per-Coordinate MSE of Released Mechanism `L(R x + z)`**:
For every stream `x` and coordinate `i : Fin T`,
`𝔼_{y ~ dpMFReleaseMech L R v x}[(y_i - ((L * R) x)_i)²] = v · ‖L_{i,:}‖₂²`. -/
theorem dpMFReleaseMech_coord_mse {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (v : ℝ≥0) (x : Fin T → ℝ) (i : Fin T) :
    ∫ y : Fin T → ℝ, (y i - ((L * R) *ᵥ x) i) ^ 2 ∂(dpMFReleaseMech L R v x) =
      (v : ℝ) * rowNormSq L i := by
  let μz : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 v
  have hmeas_shift : Measurable (fun z : Fin m → ℝ => (L * R) *ᵥ x + L *ᵥ z) :=
    measurable_const.add (measurable_mulVec L)
  have hmeas_sq : Measurable (fun y : Fin T → ℝ => (y i - ((L * R) *ᵥ x) i) ^ 2) :=
    ((measurable_pi_apply i).sub measurable_const).pow_const 2
  rw [dpMFReleaseMech_eq_shift, integral_map hmeas_shift.aemeasurable hmeas_sq.aestronglyMeasurable]
  have hsimp : (fun z : Fin m → ℝ => (((L * R) *ᵥ x + L *ᵥ z) i - ((L * R) *ᵥ x) i) ^ 2) =
      fun z : Fin m → ℝ => ((L *ᵥ z) i) ^ 2 := by
    funext z; simp
  rw [hsimp]
  -- Since `𝔼[(L z)_i] = 0`, `𝔼[((L z)_i)²] = Var[(L z)_i] = v · ‖L_{i,:}‖₂²`!
  have hmem2 : MemLp (fun z : Fin m → ℝ => (L *ᵥ z) i) 2 μz := by
    have hsum : ∀ S : Finset (Fin m), MemLp (fun z : Fin m → ℝ => ∑ c ∈ S, L i c * z c) 2 μz := by
      intro S; classical
      induction S using Finset.induction with
      | empty => simp
      | @insert c S hc ih =>
        have hmp : MeasurePreserving (Function.eval c) μz (gaussianReal 0 v) :=
          measurePreserving_eval (fun _ : Fin m => gaussianReal 0 v) c
        have h1 : MemLp (fun z : Fin m → ℝ => L i c * z c) 2 μz :=
          ((memLp_id_gaussianReal 2).comp_measurePreserving hmp).const_mul (L i c)
        convert h1.add ih using 1
        funext z; simp [Finset.sum_insert hc]
    simpa [Matrix.mulVec, dotProduct] using hsum Finset.univ
  have hmean0 : ∫ z : Fin m → ℝ, (L *ᵥ z) i ∂μz = 0 := by
    have h1 : ∀ c : Fin m, Integrable (fun z : Fin m → ℝ => L i c * z c) μz := fun c => by
      have hmp : MeasurePreserving (Function.eval c) μz (gaussianReal 0 v) :=
        measurePreserving_eval (fun _ : Fin m => gaussianReal 0 v) c
      exact ((memLp_id_gaussianReal 1).comp_measurePreserving hmp).integrable le_rfl |>.const_mul (L i c)
    have hsum : ∀ S : Finset (Fin m),
        (∫ z : Fin m → ℝ, ∑ c ∈ S, L i c * z c ∂μz) = ∑ c ∈ S, ∫ z : Fin m → ℝ, L i c * z c ∂μz := by
      intro S; classical
      induction S using Finset.induction with
      | empty => simp
      | @insert c S hc ih =>
        have hS_int : Integrable (fun z : Fin m → ℝ => ∑ c' ∈ S, L i c' * z c') μz := by
          clear ih hc
          induction S using Finset.induction with
          | empty => simp
          | @insert a T ha ihT =>
            convert (h1 a).add ihT using 1
            funext z; simp [Finset.sum_insert ha]
        simpa [Finset.sum_insert hc] using (integral_add (h1 c) hS_int).trans (by rw [ih])
    have e : (fun z : Fin m → ℝ => (L *ᵥ z) i) = fun z => ∑ c : Fin m, L i c * z c := by
      funext z; simp [Matrix.mulVec, dotProduct]
    rw [e, hsum Finset.univ]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hmp : MeasurePreserving (Function.eval c) μz (gaussianReal 0 v) :=
      measurePreserving_eval (fun _ : Fin m => gaussianReal 0 v) c
    have heval : ∫ z : Fin m → ℝ, z c ∂μz = ∫ t : ℝ, t ∂(gaussianReal 0 v) := by
      rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [integral_const_mul, heval, integral_id_gaussianReal, mul_zero]
  have hvar := variance_eq_sub hmem2
  rw [hmean0, zero_pow two_ne_zero, sub_zero] at hvar
  change (∫ z : Fin m → ℝ, ((fun z => (L *ᵥ z) i) ^ 2) z ∂μz) = (v : ℝ) * rowNormSq L i
  rw [← hvar]
  exact dpMFReleaseMech_coord_variance L v i

/-- **Exact Total Covariance-Trace MSE of Released Mechanism `L(R x + z)`**:
`𝔼_{y ~ dpMFReleaseMech L R v x}[‖y - (L * R) x‖₂²] = v · ‖L‖_F²`. -/
theorem dpMFReleaseMech_total_mse {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (v : ℝ≥0) (x : Fin T → ℝ) :
    ∫ y : Fin T → ℝ, (∑ i : Fin T, (y i - ((L * R) *ᵥ x) i) ^ 2) ∂(dpMFReleaseMech L R v x) =
      (v : ℝ) * frobNormSq L := by
  have hint : ∀ i : Fin T,
      Integrable (fun y : Fin T → ℝ => (y i - ((L * R) *ᵥ x) i) ^ 2) (dpMFReleaseMech L R v x) := by
    intro i
    let μz : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 v
    have hmeas_shift : Measurable (fun z : Fin m → ℝ => (L * R) *ᵥ x + L *ᵥ z) :=
      measurable_const.add (measurable_mulVec L)
    rw [dpMFReleaseMech_eq_shift]
    refine (integrable_map_measure
      (((measurable_pi_apply i).sub measurable_const).pow_const 2).aestronglyMeasurable
      hmeas_shift.aemeasurable).mpr ?_
    have hmem2 : MemLp (fun z : Fin m → ℝ => (L *ᵥ z) i) 2 μz := by
      have hsum : ∀ S : Finset (Fin m), MemLp (fun z : Fin m → ℝ => ∑ c ∈ S, L i c * z c) 2 μz := by
        intro S; classical
        induction S using Finset.induction with
        | empty => simp
        | @insert c S hc ih =>
          have hmp : MeasurePreserving (Function.eval c) μz (gaussianReal 0 v) :=
            measurePreserving_eval (fun _ : Fin m => gaussianReal 0 v) c
          have h1 : MemLp (fun z : Fin m → ℝ => L i c * z c) 2 μz :=
            ((memLp_id_gaussianReal 2).comp_measurePreserving hmp).const_mul (L i c)
          convert h1.add ih using 1
          funext z; simp [Finset.sum_insert hc]
      simpa [Matrix.mulVec, dotProduct] using hsum Finset.univ
    simpa [Function.comp_def] using hmem2.integrable_sq
  have hsum_int : ∀ S : Finset (Fin T),
      (∫ y : Fin T → ℝ, (∑ i ∈ S, (y i - ((L * R) *ᵥ x) i) ^ 2) ∂(dpMFReleaseMech L R v x)) =
      ∑ i ∈ S, ∫ y : Fin T → ℝ, (y i - ((L * R) *ᵥ x) i) ^ 2 ∂(dpMFReleaseMech L R v x) := by
    intro S; classical
    induction S using Finset.induction with
    | empty => simp
    | @insert i S hi ih =>
      have hS_int : Integrable (fun y : Fin T → ℝ => ∑ j ∈ S, (y j - ((L * R) *ᵥ x) j) ^ 2)
          (dpMFReleaseMech L R v x) := by
        clear ih hi
        induction S using Finset.induction with
        | empty => simp
        | @insert a U ha ihU =>
          convert (hint a).add ihU using 1
          funext y; simp [Finset.sum_insert ha]
      simpa [Finset.sum_insert hi] using (integral_add (hint i) hS_int).trans (by rw [ih])
  rw [hsum_int Finset.univ]
  simp_rw [dpMFReleaseMech_coord_mse L R v x]
  rw [← Finset.mul_sum]; rfl

/-- **Exact Bridge Between `calibratedInfRMSE` / `calibratedFrobRMSE` and Released-Mechanism MSE**:
1. `(calibratedInfRMSE L v)² = max_i 𝔼[(y_i - ((L * R) x)_i)²]`;
2. For `T > 0`, `(calibratedFrobRMSE L v)² = (1 / T) · 𝔼[‖y - (L * R) x‖₂²]`. -/
theorem calibratedRMSE_sq_eq_release_mse {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (v : ℝ≥0) (x : Fin T → ℝ) :
    (calibratedInfRMSE L v) ^ 2 =
      Finset.univ.fold max (0 : ℝ)
        (fun i : Fin T => ∫ y : Fin T → ℝ, (y i - ((L * R) *ᵥ x) i) ^ 2 ∂(dpMFReleaseMech L R v x)) ∧
    (0 < T →
      (calibratedFrobRMSE L v) ^ 2 =
        (1 / (T : ℝ)) *
          ∫ y : Fin T → ℝ, (∑ i : Fin T, (y i - ((L * R) *ᵥ x) i) ^ 2) ∂(dpMFReleaseMech L R v x)) := by
  refine ⟨?_, fun hT => ?_⟩
  · unfold calibratedInfRMSE normTwoToInf
    rw [mul_pow, Real.sq_sqrt v.coe_nonneg, Real.sq_sqrt (fold_max_nonneg _ _)]
    simp_rw [dpMFReleaseMech_coord_mse L R v x]
    have hpull : ∀ (s : Finset (Fin T)),
        (v : ℝ) * s.fold max (0 : ℝ) (fun i => rowNormSq L i) =
        s.fold max (0 : ℝ) (fun i => (v : ℝ) * rowNormSq L i) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha, Finset.fold_insert ha, mul_max_of_nonneg _ _ v.coe_nonneg, ih]
    exact hpull Finset.univ
  · unfold calibratedFrobRMSE
    rw [dpMFReleaseMech_total_mse L R v x, mul_pow, mul_pow, one_div, inv_pow,
        Real.sq_sqrt v.coe_nonneg, Real.sq_sqrt (Nat.cast_nonneg T), frobNorm_sq, one_div]
    ring

/-! #### Data Processing for `DPTheory.renyiDiv` / `ZCDP` & Orthogonal Row-Space Equivalence -/

/-- Product factorization of Lebesgue integrals on finite product measures `Measure.pi`. -/
lemma lintegral_pi_prod {m : ℕ} (μ : Fin m → Measure ℝ) [∀ c, SigmaFinite (μ c)]
    (f : Fin m → ℝ → ℝ≥0∞) (hf : ∀ c, Measurable (f c)) :
    ∫⁻ z : Fin m → ℝ, (∏ c : Fin m, f c (z c)) ∂(Measure.pi μ) =
      ∏ c : Fin m, ∫⁻ x : ℝ, f c x ∂(μ c) := by
  induction m with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      have h1 : Measure.pi μ Set.univ = 1 := by
        rw [Measure.pi_univ]; simp
      exact h1
  | succ m ih =>
      let μ' : Fin m → Measure ℝ := fun j => μ (Fin.succAbove 0 j)
      let f' : Fin m → ℝ → ℝ≥0∞ := fun j => f (Fin.succAbove 0 j)
      have hmp := measurePreserving_piFinSuccAbove μ 0
      have hmap : Measure.pi μ =
          ((μ 0).prod (Measure.pi μ')).map (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm := by
        rw [← hmp.map_eq, Measure.map_map
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm.measurable
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).measurable,
          MeasurableEquiv.symm_comp_self, Measure.map_id]
      have hmeas : Measurable (fun z : Fin (m + 1) → ℝ => ∏ c : Fin (m + 1), f c (z c)) :=
        Finset.measurable_prod _ fun c _ => (hf c).comp (measurable_pi_apply c)
      rw [hmap, lintegral_map hmeas
            (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm.measurable]
      have hsplit : ∀ p : ℝ × (Fin m → ℝ),
          ∏ c : Fin (m + 1), f c ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p c) =
          f 0 p.1 * ∏ j : Fin m, f' j (p.2 j) := by
        intro p
        rw [Fin.prod_univ_succ]
        refine congrArg₂ (· * ·) (by simp [MeasurableEquiv.piFinSuccAbove_symm_apply]) ?_
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [f', MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp_rw [hsplit]
      have hmeas' : Measurable (fun q : Fin m → ℝ => ∏ j : Fin m, f' j (q j)) :=
        Finset.measurable_prod _ fun j _ => (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
      rw [lintegral_prod_mul (hf 0).aemeasurable hmeas'.aemeasurable,
          ih μ' f' (fun j => hf (Fin.succAbove 0 j)), Fin.prod_univ_succ]
      simp [f', μ']

/-- Product of `withDensity` measures on `Fin m → ℝ` equals `withDensity` of the product density. -/
lemma pi_withDensity_eq {m : ℕ} (ν : Fin m → Measure ℝ) [∀ c, SigmaFinite (ν c)]
    (f : Fin m → ℝ → ℝ≥0∞) (hf : ∀ c, Measurable (f c))
    [∀ c, SigmaFinite ((ν c).withDensity (f c))] :
    Measure.pi (fun c : Fin m => (ν c).withDensity (f c)) =
      (Measure.pi ν).withDensity (fun z => ∏ c : Fin m, f c (z c)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ z : Fin m → ℝ,
      (Set.univ.pi s).indicator (fun z => ∏ c : Fin m, f c (z c)) z =
      ∏ c : Fin m, (s c).indicator (f c) (z c) := by
    intro z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [Set.indicator_of_mem (hz c (Set.mem_univ c))]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hz
      obtain ⟨c₀, hc₀⟩ := hz
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
      rw [Set.indicator_of_notMem hc₀]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  rw [lintegral_pi_prod ν (fun c => (s c).indicator (f c))
        (fun c => (hf c).indicator (hs c))]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [lintegral_indicator (hs c), withDensity_apply _ (hs c)]

/-- **Exact Multivariate Gaussian Rényi Divergence (`r > 1`, `v ≠ 0`)**:
`D_r(N(μ, v I_m) ‖ N(ν, v I_m)) = ENNReal.ofReal (r · ‖μ - ν‖₂² / (2 v))`. -/
theorem renyiDiv_pi_gaussianReal {m : ℕ} {r : ℝ} (hr : 1 < r)
    (μ ν : Fin m → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    DPTheory.renyiDiv r (Measure.pi fun c : Fin m => gaussianReal (μ c) v)
        (Measure.pi fun c : Fin m => gaussianReal (ν c) v) =
      ENNReal.ofReal (r * (∑ c : Fin m, (μ c - ν c) ^ 2) / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2v_ne : (2 : ℝ) * (v : ℝ) ≠ 0 := by positivity
  have hr1_pos : 0 < r - 1 := by linarith
  let ρc : Fin m → ℝ → ℝ≥0∞ := fun c x => gaussianPDF (μ c) v x / gaussianPDF (ν c) v x
  have hρc_meas : ∀ c : Fin m, Measurable (ρc c) := fun c =>
    (measurable_gaussianPDF (μ c) v).div (measurable_gaussianPDF (ν c) v)
  have hcoord_wd : ∀ c : Fin m, gaussianReal (μ c) v = (gaussianReal (ν c) v).withDensity (ρc c) := by
    intro c
    rw [gaussianReal_of_var_ne_zero (μ c) hv, gaussianReal_of_var_ne_zero (ν c) hv,
        ← withDensity_mul volume (measurable_gaussianPDF (ν c) v) (hρc_meas c)]
    congr 1
    funext x
    have hpos : gaussianPDF (ν c) v x ≠ 0 := (gaussianPDF_pos (ν c) hv x).ne'
    exact (ENNReal.mul_div_cancel hpos gaussianPDF_ne_top).symm
  have hpi_wd :
      (Measure.pi fun c : Fin m => gaussianReal (μ c) v) =
      (Measure.pi fun c : Fin m => gaussianReal (ν c) v).withDensity
        (fun z => ∏ c : Fin m, ρc c (z c)) := by
    have hsf : ∀ c : Fin m, SigmaFinite ((gaussianReal (ν c) v).withDensity (ρc c)) := fun c => by
      rw [← hcoord_wd c]; infer_instance
    have hfun : (fun c : Fin m => gaussianReal (μ c) v) =
        fun c : Fin m => (gaussianReal (ν c) v).withDensity (ρc c) := funext hcoord_wd
    rw [hfun]
    exact pi_withDensity_eq (fun c => gaussianReal (ν c) v) ρc hρc_meas
  have hac : (Measure.pi fun c : Fin m => gaussianReal (μ c) v) ≪
      (Measure.pi fun c : Fin m => gaussianReal (ν c) v) := by
    rw [hpi_wd]; exact withDensity_absolutelyContinuous _ _
  have hrn :
      (Measure.pi fun c : Fin m => gaussianReal (μ c) v).rnDeriv
        (Measure.pi fun c : Fin m => gaussianReal (ν c) v) =ᵐ[
          Measure.pi fun c : Fin m => gaussianReal (ν c) v]
      fun z => ∏ c : Fin m, ρc c (z c) := by
    conv_lhs => rw [hpi_wd]
    exact Measure.rnDeriv_withDensity _
      (Finset.measurable_prod _ fun c _ => (hρc_meas c).comp (measurable_pi_apply c))
  have h1d : ∀ c : Fin m,
      ∫⁻ x : ℝ, (ρc c x) ^ r ∂(gaussianReal (ν c) v) =
      ENNReal.ofReal (Real.exp (r * (r - 1) * (μ c - ν c) ^ 2 / (2 * (v : ℝ)))) := by
    intro c
    let μr : ℝ := r * μ c + (1 - r) * ν c
    let C : ℝ := Real.exp (r * (r - 1) * (μ c - ν c) ^ 2 / (2 * (v : ℝ)))
    have hpoint : ∀ x : ℝ, (ρc c x) ^ r * gaussianPDF (ν c) v x =
        ENNReal.ofReal C * gaussianPDF μr v x := by
      intro x
      have hp1 : 0 < gaussianPDFReal (μ c) v x := gaussianPDFReal_pos (μ c) v x hv
      have hp2 : 0 < gaussianPDFReal (ν c) v x := gaussianPDFReal_pos (ν c) v x hv
      simp only [ρc, gaussianPDF]
      rw [← ENNReal.ofReal_div_of_pos hp2,
          ENNReal.ofReal_rpow_of_pos (div_pos hp1 hp2),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hp1 hp2).le r),
          ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      simp only [gaussianPDFReal]
      have hsqrt_ne : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := by positivity
      rw [mul_div_mul_left _ _ hsqrt_ne, ← Real.exp_sub, ← Real.exp_mul]
      have h1 :
          Real.exp ((-(x - μ c) ^ 2 / (2 * ↑v) - -(x - ν c) ^ 2 / (2 * ↑v)) * r) *
            ((Real.sqrt (2 * Real.pi * ↑v))⁻¹ * Real.exp (-(x - ν c) ^ 2 / (2 * ↑v))) =
          (Real.sqrt (2 * Real.pi * ↑v))⁻¹ *
            (Real.exp ((-(x - μ c) ^ 2 / (2 * ↑v) - -(x - ν c) ^ 2 / (2 * ↑v)) * r) *
              Real.exp (-(x - ν c) ^ 2 / (2 * ↑v))) := by ring
      have h2 :
          C * ((Real.sqrt (2 * Real.pi * ↑v))⁻¹ * Real.exp (-(x - μr) ^ 2 / (2 * ↑v))) =
          (Real.sqrt (2 * Real.pi * ↑v))⁻¹ * (C * Real.exp (-(x - μr) ^ 2 / (2 * ↑v))) := by ring
      rw [h1, h2]
      congr 1
      dsimp only [C, μr]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [h2v_ne]
      ring
    calc
      ∫⁻ x : ℝ, (ρc c x) ^ r ∂(gaussianReal (ν c) v)
        = ∫⁻ x : ℝ, (ρc c x) ^ r * gaussianPDF (ν c) v x := by
            rw [gaussianReal_of_var_ne_zero (ν c) hv,
                lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF (ν c) v).aemeasurable
                  ((hρc_meas c).pow_const r).aemeasurable]
            exact lintegral_congr fun x => mul_comm _ _
      _ = ∫⁻ x : ℝ, ENNReal.ofReal C * gaussianPDF μr v x := lintegral_congr hpoint
      _ = ENNReal.ofReal C * ∫⁻ x : ℝ, gaussianPDF μr v x :=
            lintegral_const_mul _ (measurable_gaussianPDF μr v)
      _ = ENNReal.ofReal C := by rw [lintegral_gaussianPDF_eq_one μr hv, mul_one]
  let Ctot : ℝ := Real.exp (r * (r - 1) * (∑ c : Fin m, (μ c - ν c) ^ 2) / (2 * (v : ℝ)))
  have hI :
      ∫⁻ z, ((Measure.pi fun c : Fin m => gaussianReal (μ c) v).rnDeriv
          (Measure.pi fun c : Fin m => gaussianReal (ν c) v) z) ^ r
        ∂(Measure.pi fun c : Fin m => gaussianReal (ν c) v) =
      ENNReal.ofReal Ctot := by
    have hpow_prod : ∀ z : Fin m → ℝ, (∏ c : Fin m, ρc c (z c)) ^ r = ∏ c : Fin m, (ρc c (z c)) ^ r := by
      intro z
      have hr0 : (0 : ℝ) ≤ r := by linarith
      have hgen : ∀ s : Finset (Fin m), (∏ c ∈ s, ρc c (z c)) ^ r = ∏ c ∈ s, (ρc c (z c)) ^ r := by
        intro s
        induction s using Finset.induction with
        | empty => simp [ENNReal.one_rpow]
        | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hr0, ih]
      exact hgen Finset.univ
    calc
      ∫⁻ z, ((Measure.pi fun c : Fin m => gaussianReal (μ c) v).rnDeriv
          (Measure.pi fun c : Fin m => gaussianReal (ν c) v) z) ^ r
        ∂(Measure.pi fun c : Fin m => gaussianReal (ν c) v)
        = ∫⁻ z, (∏ c : Fin m, ρc c (z c)) ^ r ∂(Measure.pi fun c : Fin m => gaussianReal (ν c) v) :=
            lintegral_congr_ae (hrn.mono fun z hz => by simp [hz])
      _ = ∫⁻ z, (∏ c : Fin m, (ρc c (z c)) ^ r) ∂(Measure.pi fun c : Fin m => gaussianReal (ν c) v) :=
            lintegral_congr hpow_prod
      _ = ∏ c : Fin m, ∫⁻ x : ℝ, (ρc c x) ^ r ∂(gaussianReal (ν c) v) :=
            lintegral_pi_prod (fun c => gaussianReal (ν c) v) (fun c x => (ρc c x) ^ r)
              (fun c => (hρc_meas c).pow_const r)
      _ = ∏ c : Fin m, ENNReal.ofReal (Real.exp (r * (r - 1) * (μ c - ν c) ^ 2 / (2 * (v : ℝ)))) :=
            Finset.prod_congr rfl fun c _ => h1d c
      _ = ENNReal.ofReal (∏ c : Fin m, Real.exp (r * (r - 1) * (μ c - ν c) ^ 2 / (2 * (v : ℝ)))) :=
            (ENNReal.ofReal_prod_of_nonneg fun c _ => Real.exp_nonneg _).symm
      _ = ENNReal.ofReal Ctot := by
            congr 1; rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum, Finset.sum_div]
  rw [DPTheory.renyiDiv_of_ac hr hac (by rw [hI]; exact ENNReal.ofReal_ne_top), hI,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp]
  congr 1; field_simp [hr1_pos.ne', h2v_ne]

/-- **DP-MF Encoder `DPTheory.ProbZCDP` Sufficiency**:
For any encoder `R ∈ ℝ^{m × T}`, `ρ > 0`, and variance `v ≠ 0` satisfying
`‖R‖_{1→2}² / (2 ρ) ≤ v`, the multivariate Gaussian encoder `dpMFEncoderMech R v` satisfies
`DPTheory.ProbZCDP (dpMFEncoderMech R v) SingleEntryAdj ρ`. -/
theorem dpMFEncoderMech_probZCDP {T m : ℕ}
    (R : Matrix (Fin m) (Fin T) ℝ) {v : ℝ≥0} (hv : v ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hvar : (normOneToTwo R) ^ 2 / (2 * ρ) ≤ (v : ℝ)) :
    DPTheory.ProbZCDP (dpMFEncoderMech R v) SingleEntryAdj ρ := by
  refine ⟨fun x => inferInstance, hρ.le, fun x y ⟨j, hj, hrest⟩ r hr => ?_⟩
  unfold dpMFEncoderMech
  rw [renyiDiv_pi_gaussianReal hr (R *ᵥ x) (R *ᵥ y) hv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hdiff : ∀ c : Fin m, (R *ᵥ x) c - (R *ᵥ y) c = R c j * (x j - y j) := by
    intro c
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · ring
    · intro i _ hij; rw [hrest i hij]; ring
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hsens : ∑ c : Fin m, ((R *ᵥ x) c - (R *ᵥ y) c) ^ 2 ≤ (normOneToTwo R) ^ 2 := by
    simp_rw [hdiff, mul_pow]
    rw [← Finset.sum_mul]
    have hx_sq : (x j - y j) ^ 2 ≤ 1 := by
      have h1 : |x j - y j| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hj 2
      simpa [sq_abs] using h1
    calc
      colNormSq R j * (x j - y j) ^ 2 ≤ colNormSq R j * 1 :=
        mul_le_mul_of_nonneg_left hx_sq (colNormSq_nonneg R j)
      _ = colNormSq R j := mul_one _
      _ ≤ (normOneToTwo R) ^ 2 := colNormSq_le_normOneToTwo_sq R j
  have h2ρv : (normOneToTwo R) ^ 2 ≤ 2 * ρ * (v : ℝ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)).mp hvar
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (v : ℝ))]
  have hr_pos : 0 < r := by linarith
  nlinarith

/-- **DP-MF Encoder `DPTheory.ZCDP` Tightness (Necessity for the Encoder)**:
If `dpMFEncoderMech R v` (`v ≠ 0`) satisfies `ρ`-zCDP (`0 < ρ`) under single-entry adjacency,
then necessarily `‖R‖_{1→2}² / (2 ρ) ≤ v`. (For the released mechanism `dpMFReleaseMech L R v`,
see `dpMFReleaseMech_zcdp_exists_projected_encoder`.) -/
theorem dpMFEncoderMech_zcdp_tight {T m : ℕ}
    (R : Matrix (Fin m) (Fin T) ℝ) {v : ℝ≥0} (hv : v ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hzcdp : DPTheory.ZCDP (dpMFEncoderMech R v) SingleEntryAdj ρ) :
    (normOneToTwo R) ^ 2 / (2 * ρ) ≤ (v : ℝ) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)]
  unfold normOneToTwo
  rw [Real.sq_sqrt (fold_max_nonneg _ _)]
  refine fold_max_le (by positivity) fun j _ => ?_
  classical
  let x : Fin T → ℝ := Pi.single j 1
  let y : Fin T → ℝ := 0
  have hadj : SingleEntryAdj x y := ⟨j, by simp [x, y], fun i hij => by simp [x, y, hij]⟩
  have h2 := hzcdp x y hadj 2 (by norm_num)
  unfold dpMFEncoderMech at h2
  rw [renyiDiv_pi_gaussianReal (by norm_num) (R *ᵥ x) (R *ᵥ y) hv,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have hsum : ∑ c : Fin m, ((R *ᵥ x) c - (R *ᵥ y) c) ^ 2 = colNormSq R j := by
    unfold colNormSq
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [x, y, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hsum, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (v : ℝ))] at h2
  linarith

/-- **Data-Processing Inequality for Measure-Theoretic Rényi Divergence (`1 < r`)**:
For any probability measures `μ, ν` and any measurable map `f : β → γ`,
`DPTheory.renyiDiv r (μ.map f) (ν.map f) ≤ DPTheory.renyiDiv r μ ν`. -/
theorem renyiDiv_map_le {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {r : ℝ} (hr : 1 < r) (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : β → γ} (hf : Measurable f) :
    DPTheory.renyiDiv r (μ.map f) (ν.map f) ≤ DPTheory.renyiDiv r μ ν := by
  by_cases hac : μ ≪ ν
  · have hac_map : μ.map f ≪ ν.map f := hac.map hf
    by_cases hI_top : ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν = ⊤
    · simp [DPTheory.renyiDiv, hr, hac, hI_top]
    · -- Key Hölder bound: `∫⁻ y, ((μ.map f).rnDeriv (ν.map f) y)^r ∂(ν.map f) ≤ ∫⁻ x, (μ.rnDeriv ν x)^r ∂ν`.
      let g : γ → ℝ≥0∞ := (μ.map f).rnDeriv (ν.map f)
      let h : β → ℝ≥0∞ := μ.rnDeriv ν
      have hg_meas : Measurable g := Measure.measurable_rnDeriv _ _
      have hh_meas : Measurable h := Measure.measurable_rnDeriv _ _
      have : IsProbabilityMeasure (μ.map f) :=
        ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (ν.map f) :=
        ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hr0 : 0 < r := by linarith
      have hr1 : 0 < r - 1 := by linarith
      have hconj : r.HolderConjugate (r / (r - 1)) := by
        refine Real.holderConjugate_iff.mpr ⟨hr, ?_⟩
        field_simp [hr0.ne', hr1.ne']; ring
      have htrunc_le : ∀ n : ℕ,
          ∫⁻ y, (min (g y) (n : ℝ≥0∞)) ^ r ∂(ν.map f) ≤ ∫⁻ x, (h x) ^ r ∂ν := by
        intro n
        let gn : γ → ℝ≥0∞ := fun y => min (g y) (n : ℝ≥0∞)
        have hgn_meas : Measurable gn := hg_meas.min measurable_const
        let In : ℝ≥0∞ := ∫⁻ y, (gn y) ^ r ∂(ν.map f)
        have hIn_ne_top : In ≠ ⊤ := by
          have hle : In ≤ ∫⁻ _y, ((n : ℝ≥0∞) ^ r) ∂(ν.map f) :=
            lintegral_mono fun y => ENNReal.rpow_le_rpow (min_le_right _ _) hr0.le
          rw [lintegral_const, measure_univ, mul_one] at hle
          exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le (ENNReal.natCast_ne_top n)) hle
        -- Step 1: `In ≤ ∫⁻ y, (gn y)^(r - 1) * g y ∂(ν.map f) = ∫⁻ x, (gn (f x))^(r - 1) * h x ∂ν`.
        have hstep1 : In ≤ ∫⁻ x, (gn (f x)) ^ (r - 1) * h x ∂ν := by
          have hle1 : In ≤ ∫⁻ y, (gn y) ^ (r - 1) * g y ∂(ν.map f) := by
            refine lintegral_mono fun y => ?_
            calc
              (gn y) ^ r = (gn y) ^ ((r - 1) + 1) := by ring_nf
              _ = (gn y) ^ (r - 1) * (gn y) ^ (1 : ℝ) :=
                  ENNReal.rpow_add_of_nonneg (x := gn y) (r - 1) 1 hr1.le zero_le_one
              _ = (gn y) ^ (r - 1) * gn y := by rw [ENNReal.rpow_one]
              _ ≤ (gn y) ^ (r - 1) * g y := mul_le_mul' le_rfl (min_le_left _ _)
          have heq1 : ∫⁻ y, (gn y) ^ (r - 1) * g y ∂(ν.map f) = ∫⁻ y, (gn y) ^ (r - 1) ∂(μ.map f) := by
            have hwd : (ν.map f).withDensity g = μ.map f := Measure.withDensity_rnDeriv_eq _ _ hac_map
            conv_rhs => rw [← hwd]
            rw [lintegral_withDensity_eq_lintegral_mul _ hg_meas (hgn_meas.pow_const (r - 1))]
            exact lintegral_congr fun y => mul_comm _ _
          have heq2 : ∫⁻ y, (gn y) ^ (r - 1) ∂(μ.map f) = ∫⁻ x, (gn (f x)) ^ (r - 1) ∂μ :=
            lintegral_map (hgn_meas.pow_const (r - 1)) hf
          have heq3 : ∫⁻ x, (gn (f x)) ^ (r - 1) ∂μ = ∫⁻ x, (gn (f x)) ^ (r - 1) * h x ∂ν := by
            have hwd : ν.withDensity h = μ := Measure.withDensity_rnDeriv_eq _ _ hac
            have hmeas_comp : Measurable (fun x : β => (gn (f x)) ^ (r - 1)) :=
              (hgn_meas.comp hf).pow_const (r - 1)
            conv_lhs => rw [← hwd]
            rw [lintegral_withDensity_eq_lintegral_mul _ hh_meas hmeas_comp]
            exact lintegral_congr fun x => mul_comm _ _
          rw [heq1, heq2, heq3] at hle1
          exact hle1
        -- Step 2: Hölder with `p = r`, `q = r / (r - 1)`:
        -- `∫⁻ (gn (f x))^(r-1) * h x ∂ν ≤ (∫⁻ h^r ∂ν)^(1/r) * In^((r-1)/r)`.
        have hholder :
            ∫⁻ x, (gn (f x)) ^ (r - 1) * h x ∂ν ≤
            (∫⁻ x, (h x) ^ r ∂ν) ^ (1 / r) * In ^ ((r - 1) / r) := by
          have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hh_meas.aemeasurable
            ((hgn_meas.comp hf).pow_const (r - 1)).aemeasurable
          have hcomm : (∫⁻ x, (gn (f x)) ^ (r - 1) * h x ∂ν) =
              ∫⁻ x, (h * fun x => (gn (f x)) ^ (r - 1)) x ∂ν :=
            lintegral_congr fun x => mul_comm _ _
          rw [hcomm]
          refine h1.trans_eq ?_
          congr 1
          have hexp1 : 1 / (r / (r - 1)) = (r - 1) / r := by field_simp [hr0.ne', hr1.ne']
          rw [hexp1]
          congr 1
          have hpow_eq : ∀ x, (((gn ∘ f) x) ^ (r - 1)) ^ (r / (r - 1)) = (gn (f x)) ^ r := by
            intro x
            change ((gn (f x)) ^ (r - 1)) ^ (r / (r - 1)) = (gn (f x)) ^ r
            rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr1.ne']
          exact (lintegral_congr hpow_eq).trans (lintegral_map (hgn_meas.pow_const r) hf).symm
        have hcomb : In ≤ (∫⁻ x, (h x) ^ r ∂ν) ^ (1 / r) * In ^ ((r - 1) / r) := hstep1.trans hholder
        change In ≤ ∫⁻ x, (h x) ^ r ∂ν
        by_cases hIn0 : In = 0
        · rw [hIn0]; exact bot_le
        · have hsplit : In = In ^ (1 / r) * In ^ ((r - 1) / r) := by
            rw [← ENNReal.rpow_add_of_nonneg (x := In) (1 / r) ((r - 1) / r) (by positivity) (by positivity)]
            have : 1 / r + (r - 1) / r = 1 := by field_simp [hr0.ne']; ring
            rw [this, ENNReal.rpow_one]
          have hpos_pow : In ^ ((r - 1) / r) ≠ 0 := by
            intro h0
            exact (ENNReal.rpow_eq_zero_iff.mp h0).elim (fun a => hIn0 a.1) (fun a => hIn_ne_top a.1)
          have htop_pow : In ^ ((r - 1) / r) ≠ ⊤ :=
            ENNReal.rpow_ne_top_of_nonneg (by positivity) hIn_ne_top
          conv_lhs at hcomb => rw [hsplit]
          have h1r : In ^ (1 / r) ≤ (∫⁻ x, (h x) ^ r ∂ν) ^ (1 / r) := by
            have hA_ne : In ^ (1 / r) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hIn_ne_top
            have hB_ne : (∫⁻ x, (h x) ^ r ∂ν) ^ (1 / r) ≠ ⊤ :=
              ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_top
            have hC_pos : 0 < (In ^ ((r - 1) / r)).toReal := ENNReal.toReal_pos hpos_pow htop_pow
            have hreal : (In ^ (1 / r)).toReal * (In ^ ((r - 1) / r)).toReal ≤
                ((∫⁻ x, (h x) ^ r ∂ν) ^ (1 / r)).toReal * (In ^ ((r - 1) / r)).toReal := by
              rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
              exact ENNReal.toReal_mono (ENNReal.mul_ne_top hB_ne htop_pow) hcomb
            exact (ENNReal.toReal_le_toReal hA_ne hB_ne).mp (le_of_mul_le_mul_right hreal hC_pos)
          have hpow := ENNReal.rpow_le_rpow h1r hr0.le
          rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
              ENNReal.rpow_one, ENNReal.rpow_one] at hpow
      have hsup : ∫⁻ y, (g y) ^ r ∂(ν.map f) ≤ ∫⁻ x, (h x) ^ r ∂ν := by
        have hmono : Monotone (fun (n : ℕ) (y : γ) => (min (g y) (n : ℝ≥0∞)) ^ r) := fun a b hab y =>
          ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.mpr hab)) hr0.le
        have hpt_sup : ∀ y : γ, (⨆ n : ℕ, (min (g y) (n : ℝ≥0∞)) ^ r) = (g y) ^ r := by
          intro y
          apply le_antisymm
          · exact iSup_le fun n => ENNReal.rpow_le_rpow (min_le_left _ _) hr0.le
          · by_cases hgy : g y = ⊤
            · rw [hgy, ENNReal.top_rpow_of_pos hr0]
              refine le_iSup_iff.mpr fun b hb => ?_
              by_contra hlt
              have hb_ne : b ≠ ⊤ := ne_top_of_lt (lt_of_not_ge hlt)
              obtain ⟨n, hn⟩ := exists_nat_gt (b.toReal ^ (1 / r))
              have hbn := hb n
              simp only [min_top_left] at hbn
              have h1 : ((n : ℝ) ^ r) ≤ b.toReal := by
                have h2 := ENNReal.toReal_mono hb_ne hbn
                rwa [← ENNReal.toReal_rpow, ENNReal.toReal_natCast] at h2
              have h3 : (n : ℝ) ≤ b.toReal ^ (1 / r) := by
                have h4 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / r)
                rwa [← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hr0.ne', Real.rpow_one] at h4
              linarith
            · obtain ⟨n, hn⟩ := exists_nat_gt (g y).toReal
              have hle_n : g y ≤ (n : ℝ≥0∞) := by
                rw [← ENNReal.ofReal_toReal hgy, ← ENNReal.ofReal_natCast]
                exact ENNReal.ofReal_le_ofReal hn.le
              calc
                (g y) ^ r = (min (g y) (n : ℝ≥0∞)) ^ r := by rw [min_eq_left hle_n]
                _ ≤ ⨆ m : ℕ, (min (g y) (m : ℝ≥0∞)) ^ r :=
                    le_iSup (fun m : ℕ => (min (g y) (m : ℝ≥0∞)) ^ r) n
        have hlint_sup : ∫⁻ y, (g y) ^ r ∂(ν.map f) = ⨆ n : ℕ, ∫⁻ y, (min (g y) (n : ℝ≥0∞)) ^ r ∂(ν.map f) := by
          rw [← lintegral_iSup (fun n => (hg_meas.min measurable_const).pow_const r) hmono]
          exact lintegral_congr fun y => (hpt_sup y).symm
        rw [hlint_sup]
        exact iSup_le htrunc_le
      have hI_map_ne_top : ∫⁻ y, (g y) ^ r ∂(ν.map f) ≠ ⊤ := ne_top_of_le_ne_top hI_top hsup
      rw [DPTheory.renyiDiv_of_ac hr hac_map hI_map_ne_top, DPTheory.renyiDiv_of_ac hr hac hI_top]
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr1.le)
      -- Both moment integrals are `≥ 1` (by Jensen / Hölder since `∫ g = 1`), or simply handle `= 0` cleanly:
      have hI_ge1 : (1 : ℝ≥0∞) ≤ ∫⁻ y, (g y) ^ r ∂(ν.map f) := by
        have h1 : (1 : ℝ≥0∞) = ∫⁻ y, g y ∂(ν.map f) := by
          have hwd : (ν.map f).withDensity g = μ.map f := Measure.withDensity_rnDeriv_eq _ _ hac_map
          rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd, measure_univ]
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.map f) hconj hg_meas.aemeasurable
          (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
        simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ, ← h1] at hhold
        have hpow := ENNReal.rpow_le_rpow hhold hr0.le
        rwa [ENNReal.one_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at hpow
      have hpos_map : 0 < (∫⁻ y, (g y) ^ r ∂(ν.map f)).toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hI_ge1)) hI_map_ne_top
      exact Real.log_le_log hpos_map (ENNReal.toReal_mono hI_top hsup)
  · simp [DPTheory.renyiDiv, hr, hac]

/-- Deterministic post-processing for `DPTheory.ZCDP` on probability-measure mechanisms. -/
theorem zcdp_postprocess_map {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {ρ : ℝ} (hM : DPTheory.ZCDP M Adj ρ)
    {f : β → γ} (hf : Measurable f) :
    DPTheory.ZCDP (fun x => (M x).map f) Adj ρ :=
  fun x y hxy r hr => (renyiDiv_map_le hr (M x) (M y) hf).trans (hM x y hxy r hr)

/-- **DP-MF Released Mechanism `ProbZCDP` Sufficiency (Post-Processing)**:
If the encoder satisfies `‖R‖_{1→2}² / (2 ρ) ≤ v` (`v ≠ 0`, `ρ > 0`), then the released mechanism
`dpMFReleaseMech L R v` (`x ↦ L(R x + z)`) satisfies `DPTheory.ProbZCDP` under single-entry adjacency. -/
theorem dpMFReleaseMech_probZCDP_of_encoder {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hvar : (normOneToTwo R) ^ 2 / (2 * ρ) ≤ (v : ℝ)) :
    DPTheory.ProbZCDP (dpMFReleaseMech L R v) SingleEntryAdj ρ := by
  have henc := dpMFEncoderMech_probZCDP R hv hρ hvar
  exact ⟨fun x => inferInstance, hρ.le, zcdp_postprocess_map henc.2.2 (measurable_mulVec L)⟩

/-- **Orthogonal Invariance of Isotropic Gaussian `N(0, v I_m)`**:
If `Q : Matrix (Fin m) (Fin d) ℝ` has orthonormal columns (`Qᵀ * Q = 1`), then the pushforward of
`N(0, v I_m)` under `z ↦ Qᵀ *ᵥ z` equals `N(0, v I_d)`. Proved via characteristic functions
(`Measure.ext_of_charFun` on `EuclideanSpace ℝ (Fin d)`). -/
lemma pi_gaussianReal_map_isometry {m d : ℕ} (Q : Matrix (Fin m) (Fin d) ℝ)
    (hQTQ : Qᵀ * Q = 1) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin m => gaussianReal 0 v).map (Qᵀ *ᵥ ·) =
      Measure.pi fun _ : Fin d => gaussianReal 0 v := by
  -- Transport to `EuclideanSpace ℝ (Fin d)` where `Measure.ext_of_charFun` applies.
  let e := WithLp.equiv 2 (Fin d → ℝ)
  have he_meas : Measurable e.symm := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable
  have he_fwd : Measurable e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.continuous.measurable
  let μ₁ : Measure (Fin d → ℝ) := (Measure.pi fun _ : Fin m => gaussianReal 0 v).map (Qᵀ *ᵥ ·)
  let μ₂ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => gaussianReal 0 v
  have : IsProbabilityMeasure μ₁ :=
    ⟨by rw [show μ₁ = (Measure.pi fun _ : Fin m => gaussianReal 0 v).map (Qᵀ *ᵥ ·) from rfl,
          Measure.map_apply (measurable_mulVec Qᵀ) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ₂ := Measure.pi.instIsProbabilityMeasure _
  have hchar_pi : ∀ (k : ℕ) (a : Fin k → ℝ),
      ∫ z : Fin k → ℝ, Complex.exp (((∑ c : Fin k, z c * a c : ℝ) : ℂ) * Complex.I)
        ∂(Measure.pi fun _ : Fin k => gaussianReal 0 v) =
      Complex.exp (-((v : ℝ) : ℂ) * ((∑ c : Fin k, (a c) ^ 2 : ℝ) : ℂ) / 2) := by
    intro k a
    have hprod : ∀ z : Fin k → ℝ,
        Complex.exp (((∑ c : Fin k, z c * a c : ℝ) : ℂ) * Complex.I) =
        ∏ c : Fin k, Complex.exp (((a c : ℂ) * (z c : ℂ)) * Complex.I) := by
      intro z
      rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun c _ => by push_cast; ring
    simp_rw [hprod]
    rw [integral_fintype_prod_eq_prod (f := fun c (x : ℝ) => Complex.exp (((a c : ℂ) * (x : ℂ)) * Complex.I))]
    have h1d : ∀ c : Fin k,
        ∫ x : ℝ, Complex.exp (((a c : ℂ) * (x : ℂ)) * Complex.I) ∂(gaussianReal 0 v) =
        Complex.exp (-((v : ℝ) : ℂ) * (a c : ℂ) ^ 2 / 2) := by
      intro c
      have hcf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := v) (a c)
      rw [MeasureTheory.charFun_apply_real] at hcf
      simp only [Complex.ofReal_zero] at hcf
      rw [hcf]; congr 1; ring
    simp_rw [h1d, ← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_sum, ← Finset.sum_div, ← Finset.mul_sum]
    congr 2; refine Finset.sum_congr rfl fun c _ => by push_cast; ring
  have hmap_eq : μ₁.map e.symm = μ₂.map e.symm := by
    have : IsProbabilityMeasure (μ₁.map e.symm) :=
      ⟨by rw [Measure.map_apply he_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure (μ₂.map e.symm) :=
      ⟨by rw [Measure.map_apply he_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    apply Measure.ext_of_charFun
    funext t
    rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply]
    have hmeas_exp : Measurable (fun y : EuclideanSpace ℝ (Fin d) => Complex.exp ((@inner ℝ _ _ y t : ℂ) * Complex.I)) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (continuous_id.inner continuous_const).measurable).mul measurable_const)
    rw [integral_map he_meas.aemeasurable hmeas_exp.aestronglyMeasurable,
        integral_map he_meas.aemeasurable hmeas_exp.aestronglyMeasurable]
    have hinner_eq : ∀ y : Fin d → ℝ, @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (e.symm y) t = ∑ j : Fin d, y j * t j := by
      intro y
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, e, WithLp.equiv_symm_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp_rw [hinner_eq]
    rw [hchar_pi d (fun j => t j)]
    dsimp only [μ₁]
    have hmeas_dot : Measurable (fun y : Fin d → ℝ => Complex.exp (((∑ j : Fin d, y j * t j : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (Finset.measurable_sum _ fun j _ =>
          (measurable_pi_apply j).mul measurable_const)).mul measurable_const)
    rw [integral_map (measurable_mulVec Qᵀ).aemeasurable hmeas_dot.aestronglyMeasurable]
    have hdot_Q : ∀ z : Fin m → ℝ, ∑ j : Fin d, (Qᵀ *ᵥ z) j * t j = ∑ c : Fin m, z c * (Q *ᵥ t) c := by
      intro z
      calc
        ∑ j : Fin d, (Qᵀ *ᵥ z) j * t j = (Qᵀ *ᵥ z) ⬝ᵥ t := rfl
        _ = z ⬝ᵥ (Q *ᵥ t) := by
            symm; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ∑ c : Fin m, z c * (Q *ᵥ t) c := rfl
    simp_rw [hdot_Q]
    rw [hchar_pi m (fun c => (Q *ᵥ t) c)]
    congr 3
    have hnorm_Q : ∑ c : Fin m, ((Q *ᵥ t) c) ^ 2 = ∑ j : Fin d, (t j) ^ 2 := by
      calc
        ∑ c : Fin m, ((Q *ᵥ t) c) ^ 2 = (Q *ᵥ t) ⬝ᵥ (Q *ᵥ t) := by simp [dotProduct, sq]
        _ = (Q *ᵥ t) ᵥ* Q ⬝ᵥ t := Matrix.dotProduct_mulVec _ _ _
        _ = (Qᵀ *ᵥ (Q *ᵥ t)) ⬝ᵥ t := by rw [← Matrix.mulVec_transpose]
        _ = ((Qᵀ * Q) *ᵥ t) ⬝ᵥ t := by rw [Matrix.mulVec_mulVec]
        _ = t ⬝ᵥ t := by rw [hQTQ, Matrix.one_mulVec]
        _ = ∑ j : Fin d, (t j) ^ 2 := by simp [dotProduct, sq]
    rw [hnorm_Q]
  have h1 : (μ₁.map e.symm).map e = μ₁ := by
    rw [Measure.map_map he_fwd he_meas, show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, Measure.map_id]
  have h2 : (μ₂.map e.symm).map e = μ₂ := by
    rw [Measure.map_map he_fwd he_meas, show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, Measure.map_id]
  change μ₁ = μ₂
  rw [← h1, hmap_eq, h2]

/-- **Row-Space Projection Equivalence for Released DP-MF Privacy**:
For ANY `(L, R)` and `v ≠ 0`, `ρ > 0`, if the **released** mechanism `dpMFReleaseMech L R v`
satisfies `ρ`-zCDP under single-entry adjacency, then there exists a projected encoder
`R' : Matrix (Fin m) (Fin T) ℝ` such that:
1. `L * R' = L * R` (identical workload / residual!),
2. `(normOneToTwo R') ^ 2 / (2 * ρ) ≤ (v : ℝ)` (and `dpMFEncoderMech R' v` is `ρ`-zCDP).
This closes the encoder-vs-release gap when `L` has a nontrivial kernel. -/
theorem dpMFReleaseMech_zcdp_exists_projected_encoder {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hzcdp : DPTheory.ZCDP (dpMFReleaseMech L R v) SingleEntryAdj ρ) :
    ∃ R' : Matrix (Fin m) (Fin T) ℝ,
      L * R' = L * R ∧ (normOneToTwo R') ^ 2 / (2 * ρ) ≤ (v : ℝ) := by
  classical
  -- Step 1: Orthonormal basis `Q : Matrix (Fin m) (Fin d) ℝ` of `row(L) = range(Lᵀ)`.
  obtain ⟨Q, hQTQ, hP_LT⟩ := exists_orthProj_annihilator Lᵀ
  let d := Lᵀ.rank
  have hLQQ : L * (Q * Qᵀ) = L := by
    have h1 := congrArg Matrix.transpose hP_LT
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose, Matrix.transpose_zero, Matrix.mul_sub, Matrix.mul_one,
      sub_eq_zero] at h1
    exact h1.symm
  -- Step 2: `L̃ := L * Q : Matrix (Fin T) (Fin d) ℝ` has full column rank, hence a left inverse `L̃⁺`.
  let Ltilde : Matrix (Fin T) (Fin d) ℝ := L * Q
  have hLtilde_inj : Function.Injective Ltilde.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    -- `L (Q u) = 0`, while `Q u ∈ range(Lᵀ)` since `(1 - Q Qᵀ) Lᵀ = 0` and `L Q Qᵀ = L`!
    -- Wait: `Q u = (Q Qᵀ) (Q u)`, and `uᵀ Qᵀ Lᵀ = (L Q u)ᵀ = 0`, wait: why is `Q u ∈ range Lᵀ`?
    -- Because `Q`'s columns span `range Lᵀ`, and `Q u` is a linear combination of `Q`'s columns!
    -- Directly: `L̃.rank = (L * Q).rank`: actually `(L * Q)ᵀ * (L * Q)` might be checked via rank!
    -- Wait: `L * Q * Qᵀ = L` ⇒ `L.rank ≤ (L * Q).rank ≤ d = Lᵀ.rank = L.rank`!
    -- So `(L * Q).rank = d = Fintype.card (Fin d)` ⇒ `Ltilde.mulVecLin` is injective!
    have hrank_eq : Ltilde.rank = d := by
      apply le_antisymm (Matrix.rank_le_card_width Ltilde |>.trans_eq (Fintype.card_fin d))
      have h1 : L.rank ≤ Ltilde.rank := by
        calc
          L.rank = (L * (Q * Qᵀ)).rank := by rw [hLQQ]
          _ = (Ltilde * Qᵀ).rank := by rw [Matrix.mul_assoc]
          _ ≤ Ltilde.rank := Matrix.rank_mul_le_left _ _
      rwa [← Matrix.rank_transpose L] at h1
    have hker : Module.finrank ℝ (LinearMap.ker Ltilde.mulVecLin) = 0 := by
      have hnull := LinearMap.finrank_range_add_finrank_ker Ltilde.mulVecLin
      rw [Matrix.finrank_range_mulVecLin, hrank_eq, Module.finrank_fin_fun] at hnull
      omega
    have hker_bot : LinearMap.ker Ltilde.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hker
    have hu_mem : u ∈ LinearMap.ker Ltilde.mulVecLin := hu
    rwa [hker_bot, Submodule.mem_bot] at hu_mem
  have hGram_inj : Function.Injective (Ltildeᵀ * Ltilde).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hdot : (Ltilde *ᵥ u) ⬝ᵥ (Ltilde *ᵥ u) = 0 := by
      calc
        (Ltilde *ᵥ u) ⬝ᵥ (Ltilde *ᵥ u) = (Ltilde *ᵥ u) ᵥ* Ltilde ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
        _ = (Ltildeᵀ *ᵥ (Ltilde *ᵥ u)) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose]
        _ = u ⬝ᵥ ((Ltildeᵀ * Ltilde) *ᵥ u) := by rw [dotProduct_comm, Matrix.mulVec_mulVec]
        _ = 0 := by rw [show (Ltildeᵀ * Ltilde) *ᵥ u = 0 from hu, dotProduct_zero]
    have hLu0 : Ltilde *ᵥ u = 0 := funext fun i => by
      have hsum : ∑ i' : Fin T, (Ltilde *ᵥ u) i' ^ 2 = 0 := by simpa [dotProduct, sq] using hdot
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum i (Finset.mem_univ i))
    exact hLtilde_inj (by simpa [Matrix.mulVecLin_apply] using hLu0)
  have hGram_bij : Function.Bijective (Ltildeᵀ * Ltilde).mulVecLin :=
    ⟨hGram_inj, LinearMap.injective_iff_surjective.mp hGram_inj⟩
  let eGram := LinearEquiv.ofBijective (Ltildeᵀ * Ltilde).mulVecLin hGram_bij
  let Ltilde_pinv : Matrix (Fin d) (Fin T) ℝ := LinearMap.toMatrix' eGram.symm.toLinearMap * Ltildeᵀ
  have hLpinv : Ltilde_pinv * Ltilde = 1 := by
    rw [Matrix.mul_assoc]
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro u
    change (LinearMap.toMatrix' eGram.symm.toLinearMap * (Ltildeᵀ * Ltilde)).mulVecLin u =
      (1 : Matrix (Fin d) (Fin d) ℝ).mulVecLin u
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.mulVecLin_toMatrix']
    exact eGram.symm_apply_apply u
  -- Step 3: Post-processing `dpMFReleaseMech L R v` by `Ltilde_pinv` recovers `dpMFEncoderMech (Qᵀ * R) v`!
  have hpost_eq : ∀ x : Fin T → ℝ,
      (dpMFReleaseMech L R v x).map (Ltilde_pinv *ᵥ ·) = dpMFEncoderMech (Qᵀ * R) v x := by
    intro x
    have hmeas_shift : Measurable (fun z : Fin m → ℝ => (L * R) *ᵥ x + L *ᵥ z) :=
      measurable_const.add (measurable_mulVec L)
    rw [dpMFReleaseMech_eq_shift, Measure.map_map (measurable_mulVec Ltilde_pinv) hmeas_shift,
        dpMFEncoderMech_eq_shift]
    have hfun : (fun z : Fin m → ℝ => Ltilde_pinv *ᵥ ((L * R) *ᵥ x + L *ᵥ z)) =
        (fun w : Fin d → ℝ => (Qᵀ * R) *ᵥ x + w) ∘ (Qᵀ *ᵥ ·) := by
      funext z
      have h1 : Ltilde_pinv *ᵥ ((L * R) *ᵥ x) = (Qᵀ * R) *ᵥ x := by
        calc
          Ltilde_pinv *ᵥ ((L * R) *ᵥ x)
            = (Ltilde_pinv * L * R) *ᵥ x := by rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
          _ = (Ltilde_pinv * (L * (Q * Qᵀ)) * R) *ᵥ x := by rw [hLQQ]
          _ = ((Ltilde_pinv * Ltilde) * (Qᵀ * R)) *ᵥ x := by simp only [Ltilde, Matrix.mul_assoc]
          _ = (Qᵀ * R) *ᵥ x := by rw [hLpinv, Matrix.one_mul]
      have h2 : Ltilde_pinv *ᵥ (L *ᵥ z) = Qᵀ *ᵥ z := by
        calc
          Ltilde_pinv *ᵥ (L *ᵥ z)
            = (Ltilde_pinv * L) *ᵥ z := by rw [Matrix.mulVec_mulVec]
          _ = (Ltilde_pinv * (L * (Q * Qᵀ))) *ᵥ z := by rw [hLQQ]
          _ = ((Ltilde_pinv * Ltilde) * Qᵀ) *ᵥ z := by simp only [Ltilde, Matrix.mul_assoc]
          _ = Qᵀ *ᵥ z := by rw [hLpinv, Matrix.one_mul]
      simp [Matrix.mulVec_add, h1, h2]
    have hmeas_add : Measurable (fun w : Fin d → ℝ => (Qᵀ * R) *ᵥ x + w) :=
      measurable_const.add measurable_id
    change Measure.map (fun z : Fin m → ℝ => Ltilde_pinv *ᵥ ((L * R) *ᵥ x + L *ᵥ z)) _ = _
    rw [hfun, ← Measure.map_map hmeas_add (measurable_mulVec Qᵀ),
        pi_gaussianReal_map_isometry Q hQTQ v]
  have hzcdp_proj : DPTheory.ZCDP (dpMFEncoderMech (Qᵀ * R) v) SingleEntryAdj ρ := by
    have h := zcdp_postprocess_map hzcdp (measurable_mulVec Ltilde_pinv)
    simpa [hpost_eq] using h
  have htight := dpMFEncoderMech_zcdp_tight (Qᵀ * R) hv hρ hzcdp_proj
  -- Step 4: Set `R' := Q * (Qᵀ * R)` — satisfies `L * R' = L * R` and `‖R'‖_{1→2} = ‖Qᵀ * R‖_{1→2}`!
  let R' : Matrix (Fin m) (Fin T) ℝ := Q * (Qᵀ * R)
  have hLR' : L * R' = L * R := by
    dsimp [R']
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc L Q Qᵀ, hLQQ]
  have hnorm_eq : normOneToTwo R' = normOneToTwo (Qᵀ * R) := by
    unfold normOneToTwo
    congr 2; funext j
    unfold colNormSq
    have hcol_eq : ∑ i : Fin m, (R' i j) ^ 2 = ∑ c : Fin d, ((Qᵀ * R) c j) ^ 2 := by
      let u : Fin d → ℝ := fun c => (Qᵀ * R) c j
      have hQu : ∀ i : Fin m, R' i j = (Q *ᵥ u) i := fun i => by
        simp [R', u, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp_rw [hQu]
      calc
        ∑ i : Fin m, ((Q *ᵥ u) i) ^ 2 = (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) := by simp [dotProduct, sq]
        _ = (Q *ᵥ u) ᵥ* Q ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
        _ = (Qᵀ *ᵥ (Q *ᵥ u)) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose]
        _ = ((Qᵀ * Q) *ᵥ u) ⬝ᵥ u := by rw [Matrix.mulVec_mulVec]
        _ = u ⬝ᵥ u := by rw [hQTQ, Matrix.one_mulVec]
        _ = ∑ c : Fin d, (u c) ^ 2 := by simp [dotProduct, sq]
    exact hcol_eq
  exact ⟨R', hLR', by rwa [hnorm_eq]⟩

/-! #### Zero-Variance (`v = 0`) Degeneracy Characterization -/

private lemma pi_dirac_eq {m : ℕ} (a : Fin m → ℝ) :
    (Measure.pi fun c : Fin m => Measure.dirac (a c)) = Measure.dirac a := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases ha : a ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem ha, Pi.one_apply]
    symm
    refine Finset.prod_eq_one fun c _ => ?_
    rw [Measure.dirac_apply' _ (hs c), Set.indicator_of_mem (ha c (Set.mem_univ c)), Pi.one_apply]
  · rw [Set.indicator_of_notMem ha]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at ha
    obtain ⟨c, hc⟩ := ha
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
    rw [Measure.dirac_apply' _ (hs c), Set.indicator_of_notMem hc]

/-- **Zero-Variance `ZCDP` Degeneracy (Encoder)**:
If `dpMFEncoderMech R 0` satisfies `ρ`-zCDP under single-entry adjacency, then `R = 0`
(a noiseless deterministic Gaussian encoder leaks any nonzero column with `D_r = ⊤`). -/
theorem dpMFEncoderMech_zcdp_zero_var {T m : ℕ}
    (R : Matrix (Fin m) (Fin T) ℝ) {ρ : ℝ}
    (hzcdp : DPTheory.ZCDP (dpMFEncoderMech R 0) SingleEntryAdj ρ) :
    R = 0 := by
  classical
  ext c j
  simp only [Matrix.zero_apply]
  by_contra hne
  let x : Fin T → ℝ := Pi.single j 1
  let y : Fin T → ℝ := 0
  have hadj : SingleEntryAdj x y := ⟨j, by simp [x, y], fun i hij => by simp [x, y, hij]⟩
  have h2 := hzcdp x y hadj 2 (by norm_num)
  have hdirac : ∀ u : Fin T → ℝ, dpMFEncoderMech R 0 u = Measure.dirac (R *ᵥ u) := by
    intro u
    unfold dpMFEncoderMech
    simp only [gaussianReal_zero_var]
    exact pi_dirac_eq (R *ᵥ u)
  rw [hdirac x, hdirac y] at h2
  have hneq : R *ᵥ x ≠ R *ᵥ y := by
    intro heq
    have hc := congrFun heq c
    simp [x, y, Matrix.mulVec, dotProduct, Pi.single_apply] at hc
    exact hne hc
  have hnot_ac : ¬ Measure.dirac (R *ᵥ x) ≪ Measure.dirac (R *ᵥ y) := by
    intro hac
    have h0 : Measure.dirac (R *ᵥ y) {R *ᵥ x} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [Set.mem_singleton_iff, hneq.symm]
    have h1 := hac h0
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at h1
    simp at h1
  rw [DPTheory.renyiDiv_of_not_ac (by norm_num) hnot_ac] at h2
  exact ENNReal.top_ne_ofReal (top_le_iff.mp h2).symm

/-- **Zero-Variance `ZCDP` Degeneracy (Released Mechanism)**:
If `dpMFReleaseMech L R 0` satisfies `ρ`-zCDP under single-entry adjacency, then `L * R = 0`. -/
theorem dpMFReleaseMech_zcdp_zero_var {T m : ℕ}
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ) {ρ : ℝ}
    (hzcdp : DPTheory.ZCDP (dpMFReleaseMech L R 0) SingleEntryAdj ρ) :
    L * R = 0 := by
  classical
  ext i j
  simp only [Matrix.zero_apply]
  by_contra hne
  let x : Fin T → ℝ := Pi.single j 1
  let y : Fin T → ℝ := 0
  have hadj : SingleEntryAdj x y := ⟨j, by simp [x, y], fun i' hi' => by simp [x, y, hi']⟩
  have h2 := hzcdp x y hadj 2 (by norm_num)
  have hdirac : ∀ u : Fin T → ℝ, dpMFReleaseMech L R 0 u = Measure.dirac ((L * R) *ᵥ u) := by
    intro u
    unfold dpMFReleaseMech dpMFEncoderMech
    simp only [gaussianReal_zero_var, pi_dirac_eq,
      Measure.map_dirac' (measurable_mulVec L), Matrix.mulVec_mulVec]
  rw [hdirac x, hdirac y] at h2
  have hneq : (L * R) *ᵥ x ≠ (L * R) *ᵥ y := by
    intro heq
    have hi := congrFun heq i
    simp [x, y, Matrix.mulVec, dotProduct, Pi.single_apply] at hi
    exact hne hi
  have hnot_ac : ¬ Measure.dirac ((L * R) *ᵥ x) ≪ Measure.dirac ((L * R) *ᵥ y) := by
    intro hac
    have h0 : Measure.dirac ((L * R) *ᵥ y) {(L * R) *ᵥ x} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [Set.mem_singleton_iff, hneq.symm]
    have h1 := hac h0
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at h1
    simp at h1
  rw [DPTheory.renyiDiv_of_not_ac (by norm_num) hnot_ac] at h2
  exact ENNReal.top_ne_ofReal (top_le_iff.mp h2).symm

/-! #### End-to-End Released-Mechanism `DPTheory.ZCDP` Lower Bounds (All `v ≥ 0`, Both `ℓ_∞` and Frobenius) -/

/-- **End-to-End `DPTheory.ZCDP` Calibrated Monotone / Prefix-Sum Lower Bound (Released Mechanism)**:
For ANY `ρ`-zCDP released Gaussian DP-MF mechanism `dpMFReleaseMech L R v` (`x ↦ L(R x + z)`,
for ANY variance `v : ℝ≥0`, including `v = 0`, and WITHOUT requiring encoder-only privacy)
implementing an exact factorization `L * R = lowerToeplitz T a` of a non-increasing nonnegative
Toeplitz workload (including all completely monotone workloads and `P_T`), its calibrated RMS and
worst-case Gaussian RMSE (bridged to exact MSE in `calibratedRMSE_sq_eq_release_mse`) satisfy:
`H_a / √(2 ρ (1 + π²)) ≤ calibratedFrobRMSE L v` and
`H_a / √(2 ρ (1 + π²)) ≤ calibratedInfRMSE L v`. -/
theorem dpMF_zcdp_monotone_lower_bound {T m : ℕ} (hT : 0 < T) (a : ℕ → ℝ)
    (ha_nn : ∀ k < T, 0 ≤ a k) (ha_anti : ∀ k, k + 1 < T → a (k + 1) ≤ a k)
    (L : Matrix (Fin T) (Fin m) ℝ) (R : Matrix (Fin m) (Fin T) ℝ)
    (hLR : L * R = lowerToeplitz T a)
    {v : ℝ≥0} {ρ : ℝ} (hρ : 0 < ρ)
    (hzcdp : DPTheory.ZCDP (dpMFReleaseMech L R v) SingleEntryAdj ρ) :
    harmonicWeight T a / Real.sqrt (2 * ρ * (1 + Real.pi ^ 2)) ≤ calibratedFrobRMSE L v ∧
    harmonicWeight T a / Real.sqrt (2 * ρ * (1 + Real.pi ^ 2)) ≤ calibratedInfRMSE L v := by
  by_cases hv : v = 0
  · subst hv
    have hLR0 : L * R = 0 := dpMFReleaseMech_zcdp_zero_var L R hzcdp
    have ha0 : ∀ k : Fin T, a (k : ℕ) = 0 := fun k => by
      have h := congrFun (congrFun (hLR.symm.trans hLR0) k) ⟨0, hT⟩
      simpa [lowerToeplitz] using h
    have hH0 : harmonicWeight T a = 0 := by
      unfold harmonicWeight; refine Finset.sum_eq_zero fun k _ => by rw [ha0 k, zero_div]
    simp [hH0, calibratedFrobRMSE, calibratedInfRMSE]
  · obtain ⟨R', hLR', htight⟩ := dpMFReleaseMech_zcdp_exists_projected_encoder L R hv hρ hzcdp
    have hsqrt_v : normOneToTwo R' / Real.sqrt (2 * ρ) ≤ Real.sqrt (v : ℝ) := by
      have h1 := Real.sqrt_le_sqrt htight
      rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (normOneToTwo_nonneg R')] at h1
    have hlb := theorem4_monotone_lower_bound hT a ha_nn ha_anti L R' (hLR'.trans hLR)
    have h2ρ_pos : 0 < 2 * ρ := by positivity
    have hsq2ρ : 0 < Real.sqrt (2 * ρ) := Real.sqrt_pos.mpr h2ρ_pos
    have hsq_split : Real.sqrt (2 * ρ * (1 + Real.pi ^ 2)) =
        Real.sqrt (2 * ρ) * Real.sqrt (1 + Real.pi ^ 2) :=
      Real.sqrt_mul h2ρ_pos.le (1 + Real.pi ^ 2)
    have hfrob : harmonicWeight T a / Real.sqrt (2 * ρ * (1 + Real.pi ^ 2)) ≤ calibratedFrobRMSE L v := by
      calc
        harmonicWeight T a / Real.sqrt (2 * ρ * (1 + Real.pi ^ 2))
          = (harmonicWeight T a / Real.sqrt (1 + Real.pi ^ 2)) / Real.sqrt (2 * ρ) := by
              rw [hsq_split, div_div, mul_comm]
        _ ≤ costFrob L R' / Real.sqrt (2 * ρ) := div_le_div_of_nonneg_right hlb.1 hsq2ρ.le
        _ = (normOneToTwo R' / Real.sqrt (2 * ρ)) * ((1 / Real.sqrt (T : ℝ)) * frobNorm L) := by
              unfold costFrob; ring
        _ ≤ Real.sqrt (v : ℝ) * ((1 / Real.sqrt (T : ℝ)) * frobNorm L) :=
              mul_le_mul_of_nonneg_right hsqrt_v (mul_nonneg (by positivity) (frobNorm_nonneg L))
        _ = calibratedFrobRMSE L v := rfl
    have hinf : harmonicWeight T a / Real.sqrt (2 * ρ * (1 + Real.pi ^ 2)) ≤ calibratedInfRMSE L v := by
      calc
        harmonicWeight T a / Real.sqrt (2 * ρ * (1 + Real.pi ^ 2))
          = (harmonicWeight T a / Real.sqrt (1 + Real.pi ^ 2)) / Real.sqrt (2 * ρ) := by
              rw [hsq_split, div_div, mul_comm]
        _ ≤ costInf L R' / Real.sqrt (2 * ρ) := div_le_div_of_nonneg_right hlb.2 hsq2ρ.le
        _ = (normOneToTwo R' / Real.sqrt (2 * ρ)) * normTwoToInf L := by unfold costInf; ring
        _ ≤ Real.sqrt (v : ℝ) * normTwoToInf L :=
              mul_le_mul_of_nonneg_right hsqrt_v (normTwoToInf_nonneg L)
        _ = calibratedInfRMSE L v := rfl
    exact ⟨hfrob, hinf⟩

/-- **End-to-End `DPTheory.ZCDP` Calibrated Streaming State-Accuracy Tradeoff on `A_T^{(r)}` (Released Mechanism, Both `ℓ_∞` and Frobenius)**:
For ANY `ρ`-zCDP released Gaussian DP-MF mechanism `dpMFReleaseMech L R v` (`x ↦ L(R x + z)`,
for ANY `v : ℝ≥0`, including `v = 0`, and WITHOUT requiring encoder-only privacy) paired with an
`s`-state causal noise correlator `L` (`minStateDim L id C_in ≤ s`, arbitrary `R`, arbitrary bias
`Δ = A_T^{(r)} - L * R`):
1. `min(1, 1/√(2ρ)) · max(0, 1 - s/r) · √(T₀/(2r)) ≤ calibratedInfRMSE L v + ℬ(Δ)`,
2. `√(T₀/T) · (min(1, 1/√(2ρ))/√2) · max(0, 1 - s/r) · √(T₀/(2r)) ≤ calibratedFrobRMSE L v + √(T₀/(2T)) · ℬ(Δ)`. -/
theorem dpMF_zcdp_interleaved_toeplitz_lower_bound {T m r s : ℕ} (hr : 0 < r)
    (hB_pos : 0 < T / (2 * r))
    (L : Matrix (Fin T) (Fin m) ℝ) (C_in : Fin m → Fin T)
    (hL_causal : IsCausal L id C_in) (hL_state : minStateDim L id C_in ≤ s)
    (R : Matrix (Fin m) (Fin T) ℝ) {v : ℝ≥0} {ρ : ℝ} (hρ : 0 < ρ)
    (hzcdp : DPTheory.ZCDP (dpMFReleaseMech L R v) SingleEntryAdj ρ) :
    let A := interleavedPrefixSum T r
    let Δ := A - L * R
    let T₀ := 2 * (T / (2 * r)) * r
    let bias := min (normOneToTwo Δ) (normInfToInf Δ)
    min 1 (1 / Real.sqrt (2 * ρ)) * max 0 (1 - (s : ℝ) / (r : ℝ)) *
        Real.sqrt ((T₀ : ℝ) / (2 * (r : ℝ))) ≤
      calibratedInfRMSE L v + bias ∧
    Real.sqrt ((T₀ : ℝ) / (T : ℝ)) * (min 1 (1 / Real.sqrt (2 * ρ)) / Real.sqrt 2) *
        max 0 (1 - (s : ℝ) / (r : ℝ)) * Real.sqrt ((T₀ : ℝ) / (2 * (r : ℝ))) ≤
      calibratedFrobRMSE L v + Real.sqrt ((T₀ : ℝ) / (2 * (T : ℝ))) * bias := by
  intro A Δ T₀ bias
  rw [theorem1_minimal_realization hL_causal] at hL_state
  have hσ_pos : 0 < 1 / Real.sqrt (2 * ρ) := by positivity
  by_cases hv : v = 0
  · subst hv
    have hLR0 : L * R = 0 := dpMFReleaseMech_zcdp_zero_var L R hzcdp
    have hthm3 := theorem3_interleaved_toeplitz hr hB_pos L C_in hL_causal hL_state (0 : Matrix (Fin m) (Fin T) ℝ) hσ_pos
    have hA_eq_Δ : interleavedPrefixSum T r = Δ := by simp [Δ, A, hLR0]
    have hR0_12 : normOneToTwo (0 : Matrix (Fin m) (Fin T) ℝ) = 0 := by
      unfold normOneToTwo
      have hle : Finset.univ.fold max (0 : ℝ) (fun j : Fin T => colNormSq (0 : Matrix (Fin m) (Fin T) ℝ) j) ≤ 0 :=
        fold_max_le le_rfl fun j _ => by simp [colNormSq]
      rw [le_antisymm hle (fold_max_nonneg _ _), Real.sqrt_zero]
    have hc1 : costInf L (0 : Matrix (Fin m) (Fin T) ℝ) = 0 := by simp [costInf, hR0_12]
    have hc2 : costFrob L (0 : Matrix (Fin m) (Fin T) ℝ) = 0 := by simp [costFrob, hR0_12]
    simpa [T₀, bias, hA_eq_Δ, hc1, hc2, calibratedInfRMSE, calibratedFrobRMSE] using hthm3
  · obtain ⟨R', hLR', htight⟩ := dpMFReleaseMech_zcdp_exists_projected_encoder L R hv hρ hzcdp
    have hsqrt_v : normOneToTwo R' / Real.sqrt (2 * ρ) ≤ Real.sqrt (v : ℝ) := by
      have h1 := Real.sqrt_le_sqrt htight
      rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (normOneToTwo_nonneg R')] at h1
    have hthm3 := theorem3_interleaved_toeplitz hr hB_pos L C_in hL_causal hL_state R' hσ_pos
    have hΔ_eq : A - L * R' = Δ := by simp [Δ, hLR']
    have hcal_inf : (1 / Real.sqrt (2 * ρ)) * costInf L R' ≤ calibratedInfRMSE L v := by
      calc
        (1 / Real.sqrt (2 * ρ)) * costInf L R'
          = (normOneToTwo R' / Real.sqrt (2 * ρ)) * normTwoToInf L := by unfold costInf; ring
        _ ≤ Real.sqrt (v : ℝ) * normTwoToInf L :=
            mul_le_mul_of_nonneg_right hsqrt_v (normTwoToInf_nonneg L)
        _ = calibratedInfRMSE L v := rfl
    have hcal_frob : (1 / Real.sqrt (2 * ρ)) * costFrob L R' ≤ calibratedFrobRMSE L v := by
      calc
        (1 / Real.sqrt (2 * ρ)) * costFrob L R'
          = (normOneToTwo R' / Real.sqrt (2 * ρ)) * ((1 / Real.sqrt (T : ℝ)) * frobNorm L) := by
              unfold costFrob; ring
        _ ≤ Real.sqrt (v : ℝ) * ((1 / Real.sqrt (T : ℝ)) * frobNorm L) :=
            mul_le_mul_of_nonneg_right hsqrt_v (mul_nonneg (by positivity) (frobNorm_nonneg L))
        _ = calibratedFrobRMSE L v := rfl
    dsimp only at hthm3
    rw [hΔ_eq] at hthm3
    exact ⟨by linarith [hthm3.1], by linarith [hthm3.2]⟩

end ZCDPCalibration

/-! ### Section 6.5: SpecAudit Non-Vacuity Witnesses & Anti-Gaming Negative Controls -/

section SpecAuditWitnesses

/-- **Non-Vacuity Witness for Theorem 1 (`theorem1_minimal_realization`)**:
Concrete causal workloads `prefixSum 4` and `slidingWindow 8 5` satisfy exact minimal-realization
equivalence with `minStateDim (prefixSum 4) id id = 1` and `minStateDim (slidingWindow 8 5) id id = 4`. -/
theorem witness_theorem1_minimal_realization :
    IsCausal (prefixSum 4) id id ∧
    minStateDim (prefixSum 4) id id = qrank (prefixSum 4) id id ∧
    minStateDim (prefixSum 4) id id = 1 ∧
    IsCausal (slidingWindow 8 5) id id ∧
    minStateDim (slidingWindow 8 5) id id = qrank (slidingWindow 8 5) id id ∧
    minStateDim (slidingWindow 8 5) id id = 4 := by
  have hcP : IsCausal (prefixSum 4) id id := fun i j hij => by
    have hnot : ¬ (j : ℕ) ≤ (i : ℕ) := not_le.mpr hij
    simp only [prefixSum, hnot, ↓reduceIte]
  have hcW : IsCausal (slidingWindow 8 5) id id := fun i j hij => by
    have hnot : ¬ (j : ℕ) ≤ (i : ℕ) := not_le.mpr hij
    simp only [slidingWindow, hnot, false_and, ↓reduceIte]
  have h1 := theorem1_minimal_realization hcP
  have h2 := theorem1_minimal_realization hcW
  refine ⟨hcP, h1, h1.trans (qrank_prefixSum (by omega)), hcW, h2, h2.trans lemma_C1_slidingWindow_8_5⟩

/-- **Non-Vacuity Witness for Theorem 2 (`theorem2_block_hankel_minStateDim`)**:
Concrete instantiation on `A = prefixSum 4` (`T = 4`), `B = 2` ordered row blocks `I 0 = {2}`,
`I 1 = {3}`, past column block `J = {0, 1}`, and `0`-state causal identity noise correlator
`L = 1`, `R = 1`, `σ_priv = 1`, verifying `minStateDim 1 id id = 0` and both `ℓ_∞` and Frobenius
block-Hankel bounds with zero existential hiding. -/
theorem witness_theorem2_block_hankel :
    let A : Matrix (Fin 4) (Fin 4) ℝ := prefixSum 4
    let I : Fin 2 → Finset (Fin 4) := fun b => if b.val = 0 then {2} else {3}
    let J : Finset (Fin 4) := {0, 1}
    let L : Matrix (Fin 4) (Fin 4) ℝ := 1
    let R : Matrix (Fin 4) (Fin 4) ℝ := 1
    let Δ := A - L * R
    let I_all := Finset.univ.biUnion I
    let tailSum := ∑ b : Fin 2,
      tailSingularSum (A.submatrix (Subtype.val : I b → Fin 4) (Subtype.val : J → Fin 4)) 0
    IsCausal L id id ∧
    minStateDim L id id = 0 ∧
    min 1 (1 : ℝ) * (tailSum / Real.sqrt ((I_all.card : ℝ) * (J.card : ℝ))) ≤
      (1 : ℝ) * costInf L R +
        (1 / Real.sqrt (J.card : ℝ)) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin 4) (Subtype.val : J → Fin 4)) ∧
    min 1 (1 : ℝ) * (tailSum / Real.sqrt ((4 : ℝ) * (J.card : ℝ))) ≤
      (1 : ℝ) * costFrob L R +
        Real.sqrt ((I_all.card : ℝ) / ((4 : ℝ) * (J.card : ℝ))) *
          frobNorm (Δ.submatrix (Subtype.val : I_all → Fin 4) (Subtype.val : J → Fin 4)) := by
  intro A I J L R Δ I_all tailSum
  have hcL : IsCausal L id id := fun i j hij => by
    have hne : i ≠ j := ne_of_lt hij
    simp [L, hne]
  have hqL : qrank L id id = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [qrank_le_iff]
    intro k
    have hzero : hankelBlock L id id k = 0 := by
      ext r c
      have hne : r.1 ≠ c.1 := fun h => by
        have hr := r.2; have hc := c.2; rw [h] at hr; omega
      simp [hankelBlock, L, hne]
    simp [hankelRank, hzero]
  have hdimL : minStateDim L id id = 0 :=
    (theorem1_minimal_realization hcL).trans hqL
  have hI_ne : ∀ b : Fin 2, (I b).Nonempty := fun b => by
    fin_cases b <;> simp [I]
  have hI_ord : ∀ b₁ b₂ : Fin 2, b₁ < b₂ → ∀ i₁ ∈ I b₁, ∀ i₂ ∈ I b₂, i₁ < i₂ := by
    intro b₁ b₂ hlt i₁ hi₁ i₂ hi₂
    fin_cases b₁ <;> fin_cases b₂ <;> simp_all [I]
  have hJ_ne : J.Nonempty := ⟨0, by simp [J]⟩
  have hthm2 := theorem2_block_hankel_minStateDim (T := 4) (m := 4) (B := 2) (s := 0)
    (by omega) (by omega) A I hI_ne hI_ord J hJ_ne L id hcL (by omega) R one_pos
  exact ⟨hcL, hdimL, hthm2.1, hthm2.2⟩

/-- **Non-Vacuity Witness for Theorem 3 (`theorem3_full_separation` & `theorem3_corollary_r_eq_2s`)**:
Concrete instantiation at `T = 8`, `r = 2`, `s = 1` on `interleavedPrefixSum 8 2`, certifying
both the unconstrained logarithmic upper bound and Mode-II `1`-state lower bounds. -/
theorem witness_theorem3_separation :
    let A := interleavedPrefixSum 8 2
    gammaF A ≤ gamma2 A ∧
    gamma2 A ≤ 1 + (1 / 2) * Real.log ((((8 - 1) / 2 + 1 : ℕ) : ℝ)) ∧
    (1 / (4 * Real.sqrt 2)) * Real.sqrt ((8 : ℝ) / (1 : ℝ)) ≤ gamma2State 1 A ∧
    (1 / (8 * Real.sqrt 2)) * Real.sqrt ((8 : ℝ) / (1 : ℝ)) ≤ gammaFState 1 A := by
  intro A
  have hsep := theorem3_full_separation (T := 8) (r := 2) (s := 1) (by omega) (by omega)
  have hcor := theorem3_corollary_r_eq_2s (T := 8) (s := 1) (by omega) (by omega)
  exact ⟨hsep.1, hsep.2.1, by simpa [A] using hcor.2.1, by simpa [A] using hcor.2.2⟩

/-- **Non-Vacuity Witness for Theorem 4 (`theorem4_prefixSum_lower_bound`, `theorem4_cm_blt_positive`, `theorem4_prefixSum_blt_sharp`)**:
Concrete `T = 4` instantiation certifying:
1. `IsCompletelyMonotone 4 (fun _ => 1)` (prefix sums),
2. Concrete lower bound on the exact factorization `prefixSum 4 * 1 = prefixSum 4`,
3. Positive-pole BLT construction for `prefixSum 4` from `theorem4_prefixSum_blt_sharp` and
   `theorem4_cm_blt_positive`. -/
theorem witness_theorem4_cm_and_prefixSum_blt :
    IsCompletelyMonotone 4 (fun _ => 1) ∧
    ((∑ k : Fin 4, (1 : ℝ) / ((k : ℕ) + 1 : ℝ)) / Real.sqrt (1 + Real.pi ^ 2) ≤
        costFrob (prefixSum 4) 1 ∧
      costFrob (prefixSum 4) 1 ≤ costInf (prefixSum 4) 1) ∧
    (∃ (v lam : Fin 4 → ℝ) (r : ℕ → ℝ),
      let L_T := lowerToeplitz 4 (bltImpulse 0 v lam)
      let R_T := lowerToeplitz 4 r
      (∀ j : Fin 4, 0 ≤ v j) ∧
      (∀ j : Fin 4, 0 < lam j ∧ lam j < 1 - 1 / (4 : ℝ)) ∧
      IsCausal L_T id id ∧
      minStateDim L_T id id ≤ 4 ∧
      minStateDim R_T id id ≤ 5 ∧
      L_T * R_T = prefixSum 4 ∧
      costInf L_T R_T ≤ 11 * (∑ k : Fin 4, (1 : ℝ) / ((k : ℕ) + 1 : ℝ)) ∧
      costInf L_T R_T ≤ (374 / 10 : ℝ) * gammaF (prefixSum 4)) ∧
    (∃ (c_inf : ℝ) (v lam : Fin 2 → ℝ) (r : ℕ → ℝ),
      let L_T := lowerToeplitz 4 (bltImpulse c_inf v lam)
      let R_T := lowerToeplitz 4 r
      0 ≤ c_inf ∧
      minStateDim L_T id id ≤ 2 ∧
      L_T * R_T = lowerToeplitz 4 (fun _ => 1) ∧
      costInf L_T R_T ≤ 70000 * harmonicWeight 4 (fun _ => 1)) := by
  have hcm : IsCompletelyMonotone 4 (fun _ => 1) := by
    refine ⟨Measure.dirac 1, inferInstance, ?_, fun k _ => ?_⟩
    · rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
      simp
    · rw [← integral_indicator measurableSet_Icc, integral_dirac,
          Set.indicator_of_mem (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num), one_pow]
  have hlb := theorem4_prefixSum_lower_bound (T := 4) (by omega) (prefixSum 4) 1 (Matrix.mul_one _)
  have hsharp := theorem4_prefixSum_blt_sharp (T := 4) (by omega)
  have hclog4 : Nat.clog 2 4 = 2 := by decide
  rw [hclog4] at hsharp
  have hpos := theorem4_cm_blt_positive (T := 4) (by omega) (fun _ => 1) hcm
  rw [hclog4] at hpos
  refine ⟨hcm, ⟨hlb.1, costFrob_le_costInf (by omega) (prefixSum 4) 1⟩, ?_, ?_⟩
  · obtain ⟨v, lam, r, hv, hlam, hc, hL, hR, hLR, _, _, _, hc11, hc374⟩ := hsharp
    exact ⟨v, lam, r, hv, hlam, hc, hL, hR, hLR, hc11, hc374⟩
  · obtain ⟨c_inf, v, lam, r, hc0, _, _, _, hL, _, hLR, _, _, _, _, hc70k, _⟩ := hpos
    exact ⟨c_inf, v, lam, r, hc0, hL, hLR, hc70k⟩

/-- **Non-Vacuity Witness for Theorem 5 (`theorem5_asymmetric_spectral_envelope`)**:
Concrete instantiation on the EMA workload `a_k = (1 / 2)^k` (`T = 4`) with constant minimum-phase
filter `L(z) = 1` (`ℓ_0 = 1`, `ℓ_k = 0` for `k ≥ 1`), radius `ρ = 2`, spectral envelope `M(θ) = 2`,
producing exact causal factorization `L_T * R_T = A_T`, invertible `L_T`, relative Mode-I state
bound `minStateDim R_T ≤ minStateDim L_T + minStateDim A_T`, and `costInf L_T R_T ≤ 2`. -/
theorem witness_theorem5_asymmetric_spectral_envelope :
    let a : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k
    let ℓ : ℕ → ℝ := fun k => if k = 0 then 1 else 0
    ∃ r : ℕ → ℝ,
      let L_T := lowerToeplitz 4 ℓ
      let R_T := lowerToeplitz 4 r
      let A_T := lowerToeplitz 4 a
      L_T * R_T = A_T ∧
      (∃ L_inv : Matrix (Fin 4) (Fin 4) ℝ, L_T * L_inv = 1 ∧ L_inv * L_T = 1 ∧ R_T = L_inv * A_T) ∧
      minStateDim R_T id id ≤ minStateDim L_T id id + minStateDim A_T id id ∧
      costInf L_T R_T ≤ 2 := by
  intro a ℓ
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h5 := theorem5_asymmetric_spectral_envelope (T := 4) a ℓ (fun _ : ℂ => (1 : ℂ))
    (ρ := 2) (by norm_num)
    (differentiableOn_const 1)
    (fun _ _ => one_ne_zero)
    (summable_of_ne_finset_zero (s := {0}) fun n hn => by
      simp only [Finset.mem_singleton] at hn; simp [ℓ, hn])
    (fun z _ => by
      have hfn : (fun n : ℕ => (ℓ n : ℂ) * z ^ n) = fun n => if n = 0 then (1 : ℂ) else 0 := by
        funext n; dsimp only [ℓ]; split_ifs with h <;> simp [h]
      rw [hfn]
      exact hasSum_ite_eq 0 (1 : ℂ))
    (fun _ => (2 : ℝ))
    intervalIntegrable_const
    (fun _ _ => by norm_num)
    (C₀ := 1) (κ_lo := 1 / Real.sqrt 2) (κ_up := 1 / Real.sqrt 2)
    zero_le_one (by positivity) (by positivity)
    (fun θ _ => by
      calc
        ‖∑ k : Fin 4, (a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))‖
          ≤ ∑ k : Fin 4, ‖(a (k : ℕ) : ℂ) * Complex.exp (Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ k : Fin 4, (1 / 2 : ℝ) ^ (k : ℕ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp [a]; positivity)]
            have hmul : Complex.I * ((k : ℕ) : ℂ) * (θ : ℂ) = (((k : ℕ) : ℝ) * θ : ℝ) * Complex.I := by
              push_cast; ring
            rw [hmul, Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ 1 * 2 := by simp [Fin.sum_univ_four]; norm_num)
    (fun _ _ => by
      rw [norm_one, one_div, inv_mul_cancel₀ hsq2.ne'])
    (fun _ _ => by
      rw [norm_one, one_div, inv_mul_cancel₀ hsq2.ne'])
  obtain ⟨r, hLR, hinv, hdim, hcost⟩ := h5
  refine ⟨r, hLR, hinv, hdim, hcost.trans ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_self (by positivity : (1 / Real.sqrt 2) ≠ 0),
      one_mul, one_mul, one_div, inv_mul_cancel_left₀ h2pi.ne']

/-- **Non-Vacuity Witness for Theorems 6, 7 & 9**:
Concrete instantiations of `theorem6_part1_block_exact_and_lower` (`B = 2, r = 2, s = 1`),
`theorem7_banded_strict_subset_mode2` (`T = 4, b = 2`), and `theorem9_slidingWindow_blt` (`T = 8, w = 4`). -/
theorem witness_theorems6_7_9 :
    (gamma2 (blockLowerTri 2 2) = 1 ∧
      gammaF (blockLowerTri 2 2) = 1 / Real.sqrt 2) ∧
    (IsCausal (prefixSum 4) id id ∧ qrank (prefixSum 4) id id ≤ 1 ∧ ¬ IsBandedLower 2 (prefixSum 4)) ∧
    (∃ (v lam : Fin 4 → ℝ) (r : ℕ → ℝ),
      let L_T := lowerToeplitz 8 (bltImpulse 0 v lam)
      let R_T := lowerToeplitz 8 r
      minStateDim L_T id id ≤ 4 ∧
      L_T * R_T = slidingWindow 8 4 ∧
      costInf L_T R_T ≤ 11 * (∑ k : Fin 4, (1 : ℝ) / ((k : ℕ) + 1 : ℝ))) := by
  have h6 := theorem6_part1_block_exact_and_lower (B := 2) (r := 2) (s := 1) (by omega) (by omega)
  have h7 := theorem7_banded_strict_subset_mode2 (T := 4) (b := 2) (by omega) (by omega)
  have h9 := theorem9_slidingWindow_blt (T := 8) (w := 4) (by omega) (by omega)
  have hclog4 : Nat.clog 2 4 = 2 := by decide
  rw [hclog4] at h9
  obtain ⟨v, lam, r, _, _, _, hL, hLR, hcost⟩ := h9
  exact ⟨⟨h6.1, h6.2.1⟩, h7, ⟨v, lam, r, hL, hLR, hcost⟩⟩

/-- **Non-Vacuity Witness for Released Mechanism `dpMFReleaseMech` (Privacy, Exact MSE, & Lower Bounds)**:
Concrete instantiation of `dpMFReleaseMech (prefixSum 4) 1 1` at `ρ = 1 / 2`, `v = 1`, verifying:
1. `DPTheory.ProbZCDP (dpMFReleaseMech (prefixSum 4) 1 1) SingleEntryAdj (1 / 2)`,
2. Exact total MSE `= 10` on any stream `x : Fin 4 → ℝ`,
3. Direct application of `dpMF_zcdp_monotone_lower_bound` on `dpMFReleaseMech (prefixSum 4) 1 1`,
4. Direct application of `dpMF_zcdp_interleaved_toeplitz_lower_bound` on `dpMFReleaseMech 1 1 1`
   at `T = 4, r = 2, s = 0, ρ = 1 / 2`. -/
theorem witness_dpMFReleaseMech_zcdp_mse_and_lower_bounds (x : Fin 4 → ℝ) :
    DPTheory.ProbZCDP (dpMFReleaseMech (prefixSum 4) 1 1) SingleEntryAdj (1 / 2) ∧
    (∫ y : Fin 4 → ℝ, (∑ i : Fin 4, (y i - ((prefixSum 4 * 1) *ᵥ x) i) ^ 2)
      ∂(dpMFReleaseMech (prefixSum 4) 1 1 x) = 10) ∧
    (harmonicWeight 4 (fun _ => 1) / Real.sqrt (2 * (1 / 2) * (1 + Real.pi ^ 2)) ≤
        calibratedFrobRMSE (prefixSum 4) 1 ∧
      harmonicWeight 4 (fun _ => 1) / Real.sqrt (2 * (1 / 2) * (1 + Real.pi ^ 2)) ≤
        calibratedInfRMSE (prefixSum 4) 1) ∧
    (let Δ := interleavedPrefixSum 4 2 - (1 : Matrix (Fin 4) (Fin 4) ℝ) * 1
     let bias := min (normOneToTwo Δ) (normInfToInf Δ)
     min 1 (1 / Real.sqrt (2 * (1 / 2))) * max 0 (1 - (0 : ℝ) / (2 : ℝ)) *
         Real.sqrt (((2 * (4 / (2 * 2)) * 2 : ℕ) : ℝ) / (2 * (2 : ℝ))) ≤
       calibratedInfRMSE (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 + bias) := by
  have hnorm1 : normOneToTwo (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
    unfold normOneToTwo
    have hcol : ∀ j : Fin 4, colNormSq (1 : Matrix (Fin 4) (Fin 4) ℝ) j = 1 := fun j => by
      simp [colNormSq, Matrix.one_apply]
    have hle : Finset.univ.fold max (0 : ℝ) (fun j : Fin 4 => colNormSq (1 : Matrix (Fin 4) (Fin 4) ℝ) j) ≤ 1 :=
      fold_max_le zero_le_one fun j _ => (hcol j).le
    have hge : (1 : ℝ) ≤ Finset.univ.fold max (0 : ℝ) (fun j : Fin 4 => colNormSq (1 : Matrix (Fin 4) (Fin 4) ℝ) j) := by
      have := le_fold_max (f := fun j : Fin 4 => colNormSq (1 : Matrix (Fin 4) (Fin 4) ℝ) j) (Finset.mem_univ (0 : Fin 4))
      rwa [hcol 0] at this
    rw [le_antisymm hle hge, Real.sqrt_one]
  have hvar : (normOneToTwo (1 : Matrix (Fin 4) (Fin 4) ℝ)) ^ 2 / (2 * (1 / 2 : ℝ)) ≤ ((1 : ℝ≥0) : ℝ) := by
    rw [hnorm1]; norm_num
  have hdpP := dpMFReleaseMech_probZCDP_of_encoder (prefixSum 4) 1 one_ne_zero (by norm_num : (0 : ℝ) < 1 / 2) hvar
  have hdp1 := dpMFReleaseMech_probZCDP_of_encoder (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 one_ne_zero
    (by norm_num : (0 : ℝ) < 1 / 2) hvar
  have hmse := dpMFReleaseMech_total_mse (prefixSum 4) 1 1 x
  have hfrob : frobNormSq (prefixSum 4) = 10 := by
    unfold frobNormSq prefixSum
    simp only [Fin.sum_univ_four]
    norm_num
  rw [hfrob, NNReal.coe_one, one_mul] at hmse
  have hLR_toep : (prefixSum 4) * 1 = lowerToeplitz 4 (fun _ => 1) := by
    rw [Matrix.mul_one]; ext i j; simp [prefixSum, lowerToeplitz]
  have hlb_mono := dpMF_zcdp_monotone_lower_bound (T := 4) (by omega) (fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (prefixSum 4) 1 hLR_toep
    (by norm_num : (0 : ℝ) < 1 / 2) hdpP.2.2
  have hc1 : IsCausal (1 : Matrix (Fin 4) (Fin 4) ℝ) id id := fun i j hij => by
    have hne : i ≠ j := ne_of_lt hij
    simp [hne]
  have hdim1 : minStateDim (1 : Matrix (Fin 4) (Fin 4) ℝ) id id ≤ 0 := by
    rw [theorem1_minimal_realization hc1, qrank_le_iff]
    intro k
    have hzero : hankelBlock (1 : Matrix (Fin 4) (Fin 4) ℝ) id id k = 0 := by
      ext r c
      have hne : r.1 ≠ c.1 := fun h => by have hr := r.2; have hc := c.2; rw [h] at hr; omega
      simp [hankelBlock, hne]
    simp [hankelRank, hzero]
  have hlb_int := dpMF_zcdp_interleaved_toeplitz_lower_bound (T := 4) (m := 4) (r := 2) (s := 0)
    (by omega) (by omega) 1 id hc1 hdim1 1 (by norm_num : (0 : ℝ) < 1 / 2) hdp1.2.2
  exact ⟨hdpP, hmse, hlb_mono, by simpa using hlb_int.1⟩

/-- **Anti-Gaming Negative Control (`zero_measure_not_probZCDP`)**:
The zero measure never satisfies `DPTheory.ProbZCDP` on any nonempty input domain, ruling out
zero-measure vacuity on probability-enforced zCDP. -/
theorem zero_measure_not_probZCDP {α β : Type*} [Nonempty α] [MeasurableSpace β]
    (Adj : α → α → Prop) (ρ : ℝ) :
    ¬ DPTheory.ProbZCDP (fun _ : α => (0 : Measure β)) Adj ρ := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty α›
  have h1 : (0 : Measure β) Set.univ = 1 := (h.1 x).measure_univ
  simp at h1

/-- **Anti-Gaming Negative Control (`unnoised_prefixSum_fails_zcdp`)**:
The noiseless (`v = 0`) released DP-MF mechanism `dpMFReleaseMech (prefixSum 4) 1 0` fails
`DPTheory.ZCDP` (and hence `DPTheory.ProbZCDP`) for every `ρ : ℝ`. -/
theorem unnoised_prefixSum_fails_zcdp (ρ : ℝ) :
    ¬ DPTheory.ZCDP (dpMFReleaseMech (prefixSum 4) 1 0) SingleEntryAdj ρ := by
  intro h
  have h0 := dpMFReleaseMech_zcdp_zero_var (prefixSum 4) 1 h
  have h00 := congrFun (congrFun h0 0) 0
  simp [prefixSum] at h00

end SpecAuditWitnesses

end DPTheory.Paper09

/-! ### Section 7: Exhaustive `#print axioms` & Automated Allowlist Gate -/

#print axioms DPTheory.Paper09.costFrob_le_costInf
#print axioms DPTheory.Paper09.normInfToInf_le_two_mul_of_binary
#print axioms DPTheory.Paper09.abs_frobInner_mul_le_of_opNormLe
#print axioms DPTheory.Paper09.theorem1_lower_bound
#print axioms DPTheory.Paper09.theorem1_upper_bound
#print axioms DPTheory.Paper09.theorem1_minimal_realization
#print axioms DPTheory.Paper09.mode1_qrank_le_add
#print axioms DPTheory.Paper09.qrank_inv_eq
#print axioms DPTheory.Paper09.projection_tail_bounds
#print axioms DPTheory.Paper09.eckart_young_frob
#print axioms DPTheory.Paper09.per_block_tail_nuclear_bound
#print axioms DPTheory.Paper09.theorem2_block_hankel_inf
#print axioms DPTheory.Paper09.theorem2_block_hankel_frob
#print axioms DPTheory.Paper09.theorem2_block_hankel_moreover
#print axioms DPTheory.Paper09.theorem2_block_hankel_minStateDim
#print axioms DPTheory.Paper09.theorem3_interleaved_toeplitz
#print axioms DPTheory.Paper09.centralBinomCoeff_sq_le
#print axioms DPTheory.Paper09.centralBinomCoeff_conv
#print axioms DPTheory.Paper09.prefixSumSqrt_mul_self
#print axioms DPTheory.Paper09.interleavedSqrt_mul_self
#print axioms DPTheory.Paper09.theorem3_interleaved_unconstrained_upper
#print axioms DPTheory.Paper09.theorem3_full_separation
#print axioms DPTheory.Paper09.theorem3_corollary_r_eq_2s
#print axioms DPTheory.Paper09.theorem3_corollary_single_matrix
#print axioms DPTheory.Paper09.theorem3_interleaved_toeplitz_minStateDim
#print axioms DPTheory.Paper09.theorem6_part1_block_exact_and_lower
#print axioms DPTheory.Paper09.lemma_C1_slidingWindow_cut_rank_one
#print axioms DPTheory.Paper09.lemma_C1_slidingWindow_cut_rank
#print axioms DPTheory.Paper09.lemma_C1_slidingWindow_qrank
#print axioms DPTheory.Paper09.lemma_C1_slidingWindow_qrank_eq_pred_iff
#print axioms DPTheory.Paper09.lemma_C1_slidingWindow_8_8
#print axioms DPTheory.Paper09.lemma_C1_slidingWindow_8_5
#print axioms DPTheory.Paper09.qrank_square_le_half
#print axioms DPTheory.Paper09.qrank_prefixSum
#print axioms DPTheory.Paper09.theorem7_banded_qrank_le
#print axioms DPTheory.Paper09.theorem7_banded_strict_subset_mode2
#print axioms DPTheory.Paper09.theorem7_mode1_vs_mode2_feasibility
#print axioms DPTheory.Paper09.theorem7_mode1_vs_mode2_causal_classes
#print axioms DPTheory.Paper09.theorem7_banded_non_inclusion
#print axioms DPTheory.Paper09.theorem7_mode2_strict_subset_unconstrained_zero
#print axioms DPTheory.Paper09.theorem7_mimo_siso_operator_strictness
#print axioms DPTheory.Paper09.theorem7_conditional_mode1_embedding
#print axioms DPTheory.Paper09.theorem7_conditional_mode1_embedding_R
#print axioms DPTheory.Paper09.theorem7_partA_bandedL
#print axioms DPTheory.Paper09.theorem7_partA_bandedR
#print axioms DPTheory.Paper09.theorem7_partB_mode1_bias_barrier
#print axioms DPTheory.Paper09.theorem7_partB_mode1_bias_barrier_minStateDim
#print axioms DPTheory.Paper09.hilbertWitness_fourier
#print axioms DPTheory.Paper09.hilbertWitness_opNorm_le
#print axioms DPTheory.Paper09.frobInner_lowerToeplitz_hilbertWitness_ge
#print axioms DPTheory.Paper09.theorem4_monotone_lower_bound
#print axioms DPTheory.Paper09.theorem4_prefixSum_lower_bound
#print axioms DPTheory.Paper09.stieltjes_kernel_bound
#print axioms DPTheory.Paper09.quadrant_inequality_sum
#print axioms DPTheory.Paper09.stieltjes_envelope_domination
#print axioms DPTheory.Paper09.dyadic_pole_error_bound
#print axioms DPTheory.Paper09.costInf_le_of_truncated_symbol_bounds
#print axioms DPTheory.Paper09.blt_minStateDim_le
#print axioms DPTheory.Paper09.theorem5_asymmetric_spectral_envelope
#print axioms DPTheory.Paper09.isCompletelyMonotone_nonneg_antitone
#print axioms DPTheory.Paper09.theorem4_cm_blt_positive
#print axioms DPTheory.Paper09.theorem4_single_pole_blt_sharp
#print axioms DPTheory.Paper09.theorem4_prefixSum_blt_sharp
#print axioms DPTheory.Paper09.theorem9_slidingWindow_blt
#print axioms DPTheory.Paper09.dpMFReleaseMech_coord_variance
#print axioms DPTheory.Paper09.dpMFReleaseMech_coord_mse
#print axioms DPTheory.Paper09.dpMFReleaseMech_total_mse
#print axioms DPTheory.Paper09.calibratedRMSE_sq_eq_release_mse
#print axioms DPTheory.Paper09.renyiDiv_pi_gaussianReal
#print axioms DPTheory.Paper09.renyiDiv_map_le
#print axioms DPTheory.Paper09.dpMFEncoderMech_probZCDP
#print axioms DPTheory.Paper09.dpMFEncoderMech_zcdp_tight
#print axioms DPTheory.Paper09.dpMFReleaseMech_probZCDP_of_encoder
#print axioms DPTheory.Paper09.dpMFReleaseMech_zcdp_exists_projected_encoder
#print axioms DPTheory.Paper09.dpMFEncoderMech_zcdp_zero_var
#print axioms DPTheory.Paper09.dpMFReleaseMech_zcdp_zero_var
#print axioms DPTheory.Paper09.dpMF_zcdp_monotone_lower_bound
#print axioms DPTheory.Paper09.dpMF_zcdp_interleaved_toeplitz_lower_bound
#print axioms DPTheory.Paper09.witness_theorem1_minimal_realization
#print axioms DPTheory.Paper09.witness_theorem2_block_hankel
#print axioms DPTheory.Paper09.witness_theorem3_separation
#print axioms DPTheory.Paper09.witness_theorem4_cm_and_prefixSum_blt
#print axioms DPTheory.Paper09.witness_theorem5_asymmetric_spectral_envelope
#print axioms DPTheory.Paper09.witness_theorems6_7_9
#print axioms DPTheory.Paper09.witness_dpMFReleaseMech_zcdp_mse_and_lower_bounds
#print axioms DPTheory.Paper09.zero_measure_not_probZCDP
#print axioms DPTheory.Paper09.unnoised_prefixSum_fails_zcdp

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe then
      throwError "Paper09 audit gate failed: unsafe declaration {c}"
    if ci.isPartial && !(c.isInternal && c.toString.endsWith "._unsafe_rec") then
      throwError "Paper09 audit gate failed: user partial declaration {c}"
    if let some impl := Lean.Compiler.getImplementedBy? env c then
      throwError "Paper09 audit gate failed: @[implemented_by] declaration {c} -> {impl}"
    if Lean.isExtern env c then
      throwError "Paper09 audit gate failed: @[extern] declaration {c}"
    match ci with
    | .axiomInfo _ =>
      throwError "Paper09 audit gate failed: custom axiom {c} declared in module"
    | .opaqueInfo _ =>
      throwError "Paper09 audit gate failed: opaque declaration {c} declared in module"
    | _ => pure ()
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Paper09 audit gate failed: {c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "Paper09 audit gate failed: no declarations checked"
  logInfo m!"Paper09_MatrixFact automated axiom gate PASSED: {checked} declarations checked; all axioms ⊆ \{propext, Classical.choice, Quot.sound}; zero unsafe, zero user partial (only compiler-generated ._unsafe_rec), zero opaque/implemented_by/extern."
