/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
public import DPTheory.Papers.HG08_LpSchattenSCO
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.Kernel.Composition.RadonNikodym
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Real.Pi.Bounds
meta import Lean.Util.CollectAxioms

/-!
# Paper 1: Uniform Weighted SoS Width via Two Matrix Gaussian Series (`DPTheory.Papers.Paper01_TwoTroppSoS`)

This module formalizes the statistical and measure-theoretic proofs of Paper 1 (`prob01_book.tex`):
*Uniform Weighted SoS Width via Two Matrix Gaussian Series: Semi-Random Odd `k`-XOR
Refutation at `1/ε²` and Vadhan's Open Problem 7.9*. Specifically, for Vadhan's Open Problem 7.9
this module formalizes privacy, accuracy, and sublinear `n(d) = o(d)` sample complexity for the
idealized measurable mechanism, while polynomial-time complexity / SDP runtime remains outside the
Lean formalization (see "Formalization Scope & Not Formalized" below).

All three analytic inputs are proved in this module.
* `grothendieckBound_unconditional` constructs Krivine's Gram matrix and uses Gaussian
  hyperplane rounding with constant `π / (2 log (1 + √2)) < 1.783`.
* `troppMGS_unconditional` uses Gaussian integration by parts, even trace moments and a
  symmetric dilation to prove the rectangular bound with dimension `d₁ + d₂`.
* `borellTIS_unconditional` uses the midpoint Prékopa–Leindler theorem from
  `HG08_LpSchattenSCO` and a dyadic limit of the log moment-generating function.

The original parameterized results retain their signatures. The unconditional results
include `theorem1_unconditional`, `corollary1_semirandom_odd_k_xor_unconditional`,
`theorem2_odd_k_marginals_unconditional`, `theorem2_vadhan_7_9_unconditional`,
`theorem2_vadhan_7_9_sublinear_o_d_unconditional` and a full-scope three-way witness
`witness_theorem1_k3_d3_nontrivial_unconditional`.

## Main Formalized Results

1. **Core Objects & Explicit Textbook Hypotheses (Zero Custom Axioms)**:
   * Degree-`2ℓ` Sum-of-Squares parity relaxation `InKSoS` via positive semidefinite moment matrices
     `M : Matrix (MomentIdx d ℓ) (MomentIdx d ℓ) ℝ` invariant under symmetric difference `I ∆ J`,
     with boundedness `|Y_U| ≤ 1`, strict feasibility (`0 ∈ K`), convexity, and inclusion of true
     empirical parities `μ(D) ∈ K`.
   * Exact product standard Gaussian measure `stdGaussianMeasure ι := Measure.pi (fun _ => gaussianReal 0 1)`.
   * Three explicit `Prop` structures with proofs using only the standard Lean axioms:
     - `GrothendieckBound` (`K_G < 1.783`, Section 2.3),
     - `TroppMGS` (Tropp 2015, Theorem 4.1.1; Eq. (2)),
     - `BorellTIS` (Borell 1975 / Tsirelson–Ibragimov–Sudakov 1976 Gaussian Lipschitz concentration,
       used in Theorem 2 Accuracy Step 1).
2. **Steps 1–3 of Theorem 1**:
   * **Step 1**: Canonical unique encoding `encodeScope : ScopeSet d (2*r+1) → A × B × C` via
     `a = min U`, injectivity, pairwise disjointness, and exact polynomial identity.
   * **Step 2**: Heavy-pair peeling (`P_AB`, `P_AC`), Markov counting bound `< h√d`, Gram
     factorization of PSD moment matrices via `Matrix.IsHermitian.spectral_theorem`, self-contained
     proof of the Gaussian maximum bound from `mgf_id_gaussianReal`, and total peel width `< 6 d^{1/4} √(hl)`.
   * **Step 3**: Regularization properties (`Δ'_AB, Δ'_AC ≤ D`), shifted weights `α_a = d_a + 1/d`,
     weighted degree-`4r` SoS Cauchy–Schwarz, exact expectation separation (`≤ 2d`), diagonal
     preconditioners `V₁, V₂, W₁, W₂` with `tr(W₁), tr(W₂) ≤ 2d`, and pointwise PSD congruence
     bound `Z(g)^2 ≤ 2d + 4d ‖ΔX‖_op`.
3. **Step 4 & Theorem 1 (Uniform Weighted SoS Width)**:
   * Exact 45° orthogonal Gaussian rotation invariance of `(stdGaussianMeasure E).prod (stdGaussianMeasure E)`
     and exact decoupling identity `X(g,g) - X(g',g') = X(s,t) + X(t,s)`.
   * Bilinear decomposition `X(s,t) = ∑_{i,j} s_i t_j M_{ij}` and exact proofs of all four block
     contraction bounds `≤ 1/λ` (row variance, column variance, mixed block norm `‖M_col‖_op^2 ≤ 1/λ`,
     and transposed mixed block norm `‖M_row‖_op^2 ≤ 1/λ`).
   * Two applications of `TroppMGS`, Jensen's inequality, and assembly of **Theorem 1**
     (`theorem1_uniform_weighted_sos_width`, `≤ 14 d^{1/4} √(h ln(2h))`) plus the `k = 3`
     specialization (`theorem1_k3_bound`, `≤ 20 d^{3/4} √(ln(2d))`).
4. **Corollary 1 (Semi-Random Odd `k`-XOR Strong Refutation at `1/ε²`)**:
   * Exact identity between `xorVal` and the maximum fraction of satisfied clauses
     (`xorVal_eq_max_sat_fraction`), deterministic soundness `xorVal ≤ xorAlg`, exact
     `E|g| = √(2/π)` Rademacher-to-Gaussian comparison, self-contained McDiarmid's inequality on
     uniform `±1` signs, and the exact `m ≥ (196π √d h ln(2h) + 4 ln(1/δ_fail)) / ε²` refutation
     bound (`corollary1_semirandom_odd_k_xor` and `corollary1_k3_bound`).
5. **Theorem 2 (Differentially Private Odd `k`-Way Marginals & Statistical Guarantee for Vadhan's Open Problem 7.9)**:
   * Exact Fourier expansion of `k`-way marginals (`marginalQuery_eq_fourier`) and `ℓ_∞` error transfer
     (`marginalQuery_error_of_parity_error`).
   * Self-contained proofs over `DPTheory` of `PureDP → ZCDP` (`pureDP_to_zcdp_pmf`, Bun–Steinke
     Prop 1.4), `ZCDP → ApproxDP` (`zcdp_to_approxDP`, Bun–Steinke Prop 1.3), product Gaussian
     Rényi divergence (`renyiDiv_pi_gaussianReal`, using `DPTheory.renyiDiv_gaussianReal`),
     2-step and `T`-round adaptive zCDP composition (`rdp_adaptive_compProd`, `zcdp_adaptive_compProd`,
     `zcdp_pi_comp`, `zcdp_adaptive_pi`), and TV-coupling transfer (`approxDP_of_tvProb`).
   * Concrete `T`-round adaptive boosting mechanism `boostingMech` on `D : Fin n → (Fin d → Bool)`
     (with public `n < n_priv` zero fallback, `S`-fold `DPTheory.expMechPMF` query sampling,
     weighted Gaussian release, concrete measurable `(α²/100)`-approximate SoS projection `sosProj`,
     and continuous coordinatewise median `coordMedian` proved to satisfy `IsMedian`).
   * End-to-end `(ε, δ)`-`DPTheory.ApproxDP` proof under `DPTheory.HammingAdj` (`boostingMech_approxDP`).
   * End-to-end probabilistic `(1 - β)` accuracy proof: Step 1 (empirical ramp loss `≤ 1/8` via
     `weighted_sos_projection_optimality`, Theorem 1, and `BorellTIS`), Step 2 (self-contained uniform
     generalization `≤ 1/8` via symmetrization, Ledoux–Talagrand Rademacher contraction, Theorem 1,
     and general finite-PMF Hoeffding/McDiarmid), and Step 3 (boosting potential, `IsMedian.abs_sub_le`,
     and `adaptivePi` union bound).
   * Unified headline theorems for general odd `k` (`theorem2_odd_k_marginals`), the `k = 3`
     statistical guarantee for Vadhan's Open Problem 7.9 (`theorem2_vadhan_7_9`), and the
     sublinear `n(d) = o(d)` sample-complexity schedule for the idealized private `3`-way marginal
     mechanism (`theorem2_vadhan_7_9_sublinear_o_d`; privacy, accuracy, and sublinear `n(d) = o(d)`
     sample complexity are formalized, while polynomial-time complexity / SDP runtime remains
     outside the Lean formalization).

## Formalization Scope & Not Formalized

To keep the trust base and scope completely transparent, the following aspects of `prob01_book.tex`
are **not** formalized in this module:
* **Computational complexity and SDP algorithms**: Turing-machine polynomial runtime bounds,
  rational ellipsoid/SDP solvers, output data-structure bit/word size, and query evaluation time
  (Corollary 1 and Theorem 2 item 1) are not formalized. This is a measure-theoretic and statistical
  formalization; Step 4 of Algorithm `𝒜_k` is realized via the concrete measurable approximate
  minimizer `sosProj` over `InKSoS`.
* **Appendix B (finite-precision discretization)**: Dyadic rounding, capping, truncated-series CDF
  samplers, and bit-level complexity are not formalized, apart from the general TV-coupling privacy
  transfer lemma `approxDP_of_tvProb`.
* **Appendix C (KMOW fixed-degree SoS obstructions)**: Proposition C.1 (lower bounds for worst-case
  weighted width and multi-hypergraphs) is not formalized.
* **Pseudoexpectation equivalence**: `InKSoS` directly formalizes the paper's equivalent PSD
  moment-matrix characterization (Section 2.2); the equivalence with polynomial pseudoexpectation
  functionals is not formalized.
* **Repository build wiring**: Adding `DPTheory.Papers.Paper01_TwoTroppSoS` to `DPTheory.lean` /
  `lakefile.toml` default build targets is deferred to final repository integration; this file is
  verified directly via `lake env lean DPTheory/Papers/Paper01_TwoTroppSoS.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped ENNReal NNReal BigOperators

namespace DPTheory.Paper01

/-! ### Section 1: Core Definitions, SoS Relaxation, and Explicit Textbook Hypotheses -/

section CoreDefs

/-- Nonempty scopes `U ⊆ Fin d` of size `1 ≤ |U| ≤ k` (`𝒬_{≤ k}` in `prob01_book.tex`). -/
abbrev ScopeSet (d k : ℕ) := {U : Finset (Fin d) // 1 ≤ U.card ∧ U.card ≤ k}

/-- Subsets `S ⊆ Fin d` of size `|S| ≤ ℓ`, indexing the degree-`2ℓ` SoS moment matrix. -/
abbrev MomentIdx (d ℓ : ℕ) := {S : Finset (Fin d) // S.card ≤ ℓ}

/-- The canonical index set `ℬ = {S ⊆ Fin d : |S| ≤ r}` of cardinality `h = ∑_{j=0}^r C(d, j)`. -/
abbrev HalfScope (d r : ℕ) := MomentIdx d r

/-- Cardinality `h(d, r) = |ℬ| = ∑_{j=0}^r C(d, j)`. -/
def hCard (d r : ℕ) : ℕ := Fintype.card (HalfScope d r)

/-- A probability distribution on a finite type `α`. -/
def IsProbDist {α : Type*} [Fintype α] (W : α → ℝ) : Prop :=
  (∀ x, 0 ≤ W x) ∧ ∑ x, W x = 1

/-- Degree-`2ℓ` Sum-of-Squares relaxation `𝒦_{SoS, 2ℓ}^{(k)}` of the parity polytope
(Section 2.2 of `prob01_book.tex`): `Y ∈ 𝒦_{SoS, 2ℓ}^{(k)}` iff there exists a positive
semidefinite moment matrix `M` indexed by `MomentIdx d ℓ` with `M_{∅,∅} = 1`, depending only on
the symmetric difference `I ∆ J`, and satisfying `Y_U = M_{I,J}` whenever `I ∆ J = U`. -/
def InKSoS (d k ℓ : ℕ) (Y : ScopeSet d k → ℝ) : Prop :=
  ∃ M : Matrix (MomentIdx d ℓ) (MomentIdx d ℓ) ℝ,
    M.PosSemidef ∧
    M ⟨∅, by simp⟩ ⟨∅, by simp⟩ = 1 ∧
    (∀ I J I' J' : MomentIdx d ℓ, symmDiff I.1 J.1 = symmDiff I'.1 J'.1 → M I J = M I' J') ∧
    (∀ (U : ScopeSet d k) (I J : MomentIdx d ℓ), symmDiff I.1 J.1 = U.1 → Y U = M I J)

/-- Standard i.i.d. `𝒩(0, 1)` product Gaussian measure on `ι → ℝ`. -/
noncomputable def stdGaussianMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

instance instIsProbabilityMeasureStdGaussian (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGaussianMeasure ι) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Matrix variance parameter `v(B) = max(‖∑_i B_i B_iᵀ‖_op, ‖∑_i B_iᵀ B_i‖_op)` for a finite
family of rectangular real matrices `B : ι → Matrix ι₁ ι₂ ℝ`, using Mathlib's exact L2 operator
norm `Matrix.Norms.L2Operator`. -/
noncomputable def matrixVarianceParam {ι ι₁ ι₂ : Type*}
    [Fintype ι] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (B : ι → Matrix ι₁ ι₂ ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in
  max ‖∑ i : ι, B i * (B i)ᵀ‖ ‖∑ i : ι, (B i)ᵀ * B i‖

/-- **Grothendieck's Inequality** (Section 2.3 of `prob01_book.tex`, explicit textbook hypothesis):
there exists a universal constant `0 ≤ K_G < 1.783` such that for all finite index types `ι₁, ι₂, N`,
every matrix `A : ι₁ → ι₂ → ℝ`, and all unit vectors `u : ι₁ → N → ℝ`, `v : ι₂ → N → ℝ`,
`∑_{i,j} A_{ij} ⟨u_i, v_j⟩ ≤ K_G * max_{x ∈ {±1}^{ι₁}, z ∈ {±1}^{ι₂}} ∑_{i,j} A_{ij} x_i z_j`. -/
structure GrothendieckBound : Prop where
  exists_const :
    ∃ K_G : ℝ, 0 ≤ K_G ∧ K_G < 1.783 ∧
      ∀ {ι₁ ι₂ N : Type} [Fintype ι₁] [Fintype ι₂] [Fintype N]
        (A : ι₁ → ι₂ → ℝ) (u : ι₁ → N → ℝ) (v : ι₂ → N → ℝ),
        (∀ i, ∑ k : N, (u i k) ^ 2 = 1) →
        (∀ j, ∑ k : N, (v j k) ^ 2 = 1) →
        ∃ (x : ι₁ → Bool) (z : ι₂ → Bool),
          ∑ i : ι₁, ∑ j : ι₂, A i j * (∑ k : N, u i k * v j k) ≤
            K_G * ∑ i : ι₁, ∑ j : ι₂,
              A i j * (if x i then (1 : ℝ) else -1) * (if z j then (1 : ℝ) else -1)

/-- **Rectangular Matrix Gaussian Series Inequality** (Tropp 2015, Theorem 4.1.1; Eq. (2) of
`prob01_book.tex`, explicit textbook hypothesis): for deterministic matrices
`B : ι → Matrix ι₁ ι₂ ℝ` with `|ι₁| + |ι₂| ≥ 2` and i.i.d. `g ~ 𝒩(0, I)`,
`𝔼[‖∑_i g_i B_i‖_op] ≤ √(2 v(B) ln(|ι₁| + |ι₂|))`. -/
structure TroppMGS : Prop where
  bound : ∀ {ι ι₁ ι₂ : Type} [Fintype ι] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (_hdim : 2 ≤ Fintype.card ι₁ + Fintype.card ι₂)
    (B : ι → Matrix ι₁ ι₂ ℝ),
    open scoped Matrix.Norms.L2Operator in
    ∫ g : ι → ℝ, ‖∑ i : ι, g i • B i‖ ∂(stdGaussianMeasure ι) ≤
      Real.sqrt (2 * matrixVarianceParam B * Real.log (Fintype.card ι₁ + Fintype.card ι₂ : ℝ))

/-- **Borell–TIS Gaussian Concentration Inequality** (Borell 1975; Tsirelson–Ibragimov–Sudakov 1976;
Ledoux–Talagrand 1991; Appendix A.3 Step 1 of `prob01_book.tex`, explicit textbook hypothesis):
for every finite index type `ι`, every `L`-Lipschitz function `F : (ι → ℝ) → ℝ` with respect to
the Euclidean `ℓ₂` metric (`L > 0`), and every `s ≥ 0`,
`ℙ_{g ~ 𝒩(0, I)}[F g - 𝔼[F] ≥ s] ≤ exp(-s² / (2 L²))`. -/
structure BorellTIS : Prop where
  tail : ∀ {ι : Type} [Fintype ι] (F : (ι → ℝ) → ℝ) {L s : ℝ},
    0 < L → 0 ≤ s →
    (∀ g g' : ι → ℝ, |F g - F g'| ≤ L * Real.sqrt (∑ i : ι, (g i - g' i) ^ 2)) →
    (stdGaussianMeasure ι).real { g | F g - ∫ g', F g' ∂(stdGaussianMeasure ι) ≥ s } ≤
      Real.exp (-s ^ 2 / (2 * L ^ 2))

end CoreDefs

/-! ### Section 2: Cardinality, SoS Relaxation Properties, PSD Lemmas & Gaussian Preliminaries -/

section Preliminaries

/-- Exact formula `hCard d r = ∑_{j=0}^r C(d, j)`. -/
theorem hCard_eq_sum_choose (d r : ℕ) :
    hCard d r = ∑ j ∈ Finset.range (r + 1), d.choose j := by
  unfold hCard HalfScope MomentIdx
  rw [Fintype.card_subtype]
  have hfilter :
      (Finset.univ.filter fun S : Finset (Fin d) => S.card ≤ r) =
        (Finset.range (r + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin d))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨S.card, h, rfl⟩, fun ⟨j, hj, hEq⟩ => hEq ▸ hj⟩
  rw [hfilter, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint (Finset.powersetCard i Finset.univ) (Finset.powersetCard j Finset.univ)
    rw [Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)

/-- For `r = 1` (the `k = 3` case), `hCard d 1 = d + 1`. -/
theorem hCard_one (d : ℕ) : hCard d 1 = d + 1 := by
  rw [hCard_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

/-- For `r ≥ 1`, `d + 1 ≤ hCard d r`. -/
theorem hCard_ge_add_one {d r : ℕ} (hr : 1 ≤ r) : d + 1 ≤ hCard d r := by
  rw [hCard_eq_sum_choose]
  have hsub : Finset.range 2 ⊆ Finset.range (r + 1) := by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  calc
    d + 1 = ∑ j ∈ Finset.range 2, d.choose j := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [add_comm]
    _ ≤ ∑ j ∈ Finset.range (r + 1), d.choose j :=
      Finset.sum_le_sum_of_subset hsub

/-- For `d ≥ 2` and `r ≥ 1`, `3 ≤ hCard d r`, `d < hCard d r`, and `1 < Real.log (2 * hCard d r)`. -/
lemma hCard_bounds {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    3 ≤ hCard d r ∧ d < hCard d r ∧ 1 < Real.log (2 * (hCard d r : ℝ)) := by
  have h1 : d + 1 ≤ hCard d r := hCard_ge_add_one hr
  have h3 : 3 ≤ hCard d r := by omega
  have hgt : d < hCard d r := by omega
  refine ⟨h3, hgt, ?_⟩
  have h2h : (6 : ℝ) ≤ 2 * (hCard d r : ℝ) := by
    have : (3 : ℝ) ≤ (hCard d r : ℝ) := by exact_mod_cast h3
    linarith
  have he : Real.exp 1 < 6 := by
    have := Real.exp_one_lt_d9
    linarith
  have hlt : Real.exp 1 < 2 * (hCard d r : ℝ) := lt_of_lt_of_le he h2h
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (2 * (hCard d r : ℝ)) :=
      Real.log_lt_log (Real.exp_pos 1) hlt

/-! #### Basic Properties of `InKSoS` -/

/-- Every PSD moment matrix `M` satisfying `InKSoS` has unit diagonal `M I I = 1`. -/
lemma moment_diag_eq_one {d ℓ : ℕ} {M : Matrix (MomentIdx d ℓ) (MomentIdx d ℓ) ℝ}
    (h0 : M ⟨∅, by simp⟩ ⟨∅, by simp⟩ = 1)
    (hsym : ∀ I J I' J' : MomentIdx d ℓ, symmDiff I.1 J.1 = symmDiff I'.1 J'.1 → M I J = M I' J')
    (I : MomentIdx d ℓ) : M I I = 1 := by
  have h : symmDiff I.1 I.1 = symmDiff (∅ : Finset (Fin d)) ∅ := by simp
  rw [hsym I I ⟨∅, by simp⟩ ⟨∅, by simp⟩ h, h0]

/-- Off-diagonal entry bound for any real PSD matrix: `|M i j| ≤ (M i i + M j j) / 2`. -/
lemma posSemidef_abs_entry_le {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℝ} (hM : M.PosSemidef) (i j : N) :
    |M i j| ≤ (M i i + M j j) / 2 := by
  have hsym : M j i = M i j := by
    have := congr_fun (congr_fun hM.1.eq i) j
    simpa using this
  have hplus := hM.2 (Finsupp.single i 1 + Finsupp.single j 1)
  have hminus := hM.2 (Finsupp.single i 1 + Finsupp.single j (-1))
  have eval_pair : ∀ (c : ℝ),
      (Finsupp.single i (1 : ℝ) + Finsupp.single j c).sum
        (fun a xa => (Finsupp.single i (1 : ℝ) + Finsupp.single j c).sum
          (fun b xb => star xa * M a b * xb)) =
        M i i + 2 * c * M i j + c ^ 2 * M j j := by
    intro c
    have hsum : ∀ f : N → ℝ → ℝ, (∀ a, f a 0 = 0) →
        (∀ a x y, f a (x + y) = f a x + f a y) →
        (Finsupp.single i (1 : ℝ) + Finsupp.single j c).sum f = f i 1 + f j c := by
      intro f hf0 hfadd
      rw [Finsupp.sum_add_index (fun a _ => hf0 a) (fun a _ x y => hfadd a x y),
        Finsupp.sum_single_index (hf0 i), Finsupp.sum_single_index (hf0 j)]
    have h1 := hsum
      (fun a xa => (Finsupp.single i (1 : ℝ) + Finsupp.single j c).sum (fun b xb => star xa * M a b * xb))
      (fun a => by simp)
      (fun a x y => by simp [add_mul, Finsupp.sum_add])
    rw [h1]
    have h2 : ∀ a xa,
        (Finsupp.single i (1 : ℝ) + Finsupp.single j c).sum (fun b xb => star xa * M a b * xb) =
          star xa * M a i * 1 + star xa * M a j * c := fun a xa =>
      hsum (fun b xb => star xa * M a b * xb) (fun b => by simp) (fun b x y => by ring)
    rw [h2 i 1, h2 j c]
    simp only [star_trivial]
    rw [hsym]
    ring
  rw [eval_pair 1] at hplus
  rw [eval_pair (-1)] at hminus
  rw [abs_le]
  constructor <;> linarith

/-- Splitting any finset `U` of size `≤ 2 * ℓ` into two disjoint subsets of size `≤ ℓ`. -/
lemma exists_split_of_card_le_two_mul {d ℓ : ℕ} (U : Finset (Fin d)) (hU : U.card ≤ 2 * ℓ) :
    ∃ (I J : MomentIdx d ℓ), symmDiff I.1 J.1 = U := by
  let L := U.toList
  have hLlen : L.length = U.card := Finset.length_toList U
  have hLnodup : L.Nodup := Finset.nodup_toList U
  let L₁ := L.take ℓ
  let L₂ := L.drop ℓ
  have happ : L₁ ++ L₂ = L := List.take_append_drop ℓ L
  have hnd : (L₁ ++ L₂).Nodup := happ ▸ hLnodup
  have hnd1 : L₁.Nodup := (List.nodup_append.mp hnd).1
  have hnd2 : L₂.Nodup := (List.nodup_append.mp hnd).2.1
  have hdisjL : ∀ a ∈ L₁, ∀ b ∈ L₂, a ≠ b := (List.nodup_append.mp hnd).2.2
  let I : Finset (Fin d) := L₁.toFinset
  let J : Finset (Fin d) := L₂.toFinset
  have hIcard : I.card ≤ ℓ := by
    calc I.card ≤ L₁.length := List.toFinset_card_le L₁
      _ ≤ ℓ := List.length_take_le ℓ L
  have hJcard : J.card ≤ ℓ := by
    calc J.card ≤ L₂.length := List.toFinset_card_le L₂
      _ = L.length - ℓ := List.length_drop
      _ ≤ ℓ := by omega
  refine ⟨⟨I, hIcard⟩, ⟨J, hJcard⟩, ?_⟩
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    exact hdisjL x (List.mem_toFinset.mp hxI) x (List.mem_toFinset.mp hxJ) rfl
  rw [hdisj.symmDiff_eq_sup]
  ext x
  simp only [I, J, Finset.mem_union, List.mem_toFinset]
  rw [← List.mem_append, happ]
  exact Finset.mem_toList

/-- Strict feasibility: `0 ∈ 𝒦_{SoS, 2ℓ}^{(k)}`, witnessed by the identity matrix `M = 1`. -/
theorem inKSoS_zero (d k ℓ : ℕ) : InKSoS d k ℓ 0 := by
  refine ⟨1, Matrix.PosSemidef.one, by simp, ?_, ?_⟩
  · intro I J I' J' h
    have hiff : I = J ↔ I' = J' := by
      constructor
      · intro hIJ
        have : symmDiff I'.1 J'.1 = ⊥ := by rw [← h, hIJ, symmDiff_self]
        exact Subtype.ext (symmDiff_eq_bot.mp this)
      · intro hI'J'
        have : symmDiff I.1 J.1 = ⊥ := by rw [h, hI'J', symmDiff_self]
        exact Subtype.ext (symmDiff_eq_bot.mp this)
    by_cases hIJ : I = J
    · rw [hIJ, hiff.mp hIJ]; simp
    · have hI'J' : I' ≠ J' := fun hc => hIJ (hiff.mpr hc)
      simp [Matrix.one_apply_ne hIJ, Matrix.one_apply_ne hI'J']
  · intro U I J hIJ
    have hne : I ≠ J := by
      intro hc
      have h0 : U.1 = ∅ := by
        have := hIJ.symm.trans (by rw [hc, symmDiff_self])
        exact this
      have hcard := U.2.1
      rw [h0, Finset.card_empty] at hcard
      omega
    simp [Matrix.one_apply_ne hne]

/-- Boundedness: every `Y ∈ 𝒦_{SoS, 2ℓ}^{(k)}` with `k ≤ 2ℓ` satisfies `|Y U| ≤ 1`. -/
theorem inKSoS_abs_le_one {d k ℓ : ℕ} (hk : k ≤ 2 * ℓ) {Y : ScopeSet d k → ℝ}
    (hY : InKSoS d k ℓ Y) (U : ScopeSet d k) : |Y U| ≤ 1 := by
  rcases hY with ⟨M, hM, h0, hsym, hmatch⟩
  obtain ⟨I, J, hIJ⟩ := exists_split_of_card_le_two_mul U.1 (U.2.2.trans hk)
  rw [hmatch U I J hIJ]
  have hle := posSemidef_abs_entry_le hM I J
  rw [moment_diag_eq_one h0 hsym I, moment_diag_eq_one h0 hsym J] at hle
  linarith

/-- Parity product identity on Boolean vectors `y ∈ {±1}^d`:
`(∏_{i ∈ I} y_i) * (∏_{j ∈ J} y_j) = ∏_{i ∈ I ∆ J} y_i`. -/
lemma prod_symmDiff_of_sq_eq_one {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, y i ^ 2 = 1)
    (I J : Finset (Fin d)) :
    (∏ i ∈ I, y i) * (∏ j ∈ J, y j) = ∏ i ∈ symmDiff I J, y i := by
  have hI : I = (I \ J) ∪ (I ∩ J) := (Finset.sdiff_union_inter I J).symm
  have hJ : J = (J \ I) ∪ (I ∩ J) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter J I).symm
  have hdI : Disjoint (I \ J) (I ∩ J) := Finset.disjoint_sdiff_inter I J
  have hdJ : Disjoint (J \ I) (I ∩ J) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter J I
  have hdIJ : Disjoint (I \ J) (J \ I) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hpI : ∏ i ∈ I, y i = (∏ i ∈ I \ J, y i) * (∏ i ∈ I ∩ J, y i) := by
    conv_lhs => rw [hI]
    exact Finset.prod_union hdI
  have hpJ : ∏ j ∈ J, y j = (∏ j ∈ J \ I, y j) * (∏ j ∈ I ∩ J, y j) := by
    conv_lhs => rw [hJ]
    exact Finset.prod_union hdJ
  rw [hpI, hpJ]
  have hsq : (∏ i ∈ I ∩ J, y i) * (∏ i ∈ I ∩ J, y i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    simpa [sq] using hy i
  calc
    (∏ i ∈ I \ J, y i) * (∏ i ∈ I ∩ J, y i) * ((∏ i ∈ J \ I, y i) * (∏ i ∈ I ∩ J, y i))
      = ((∏ i ∈ I \ J, y i) * (∏ i ∈ J \ I, y i)) * ((∏ i ∈ I ∩ J, y i) * (∏ i ∈ I ∩ J, y i)) := by ring
    _ = (∏ i ∈ I \ J, y i) * (∏ i ∈ J \ I, y i) := by rw [hsq, mul_one]
    _ = ∏ i ∈ (I \ J) ∪ (J \ I), y i := (Finset.prod_union hdIJ).symm
    _ = ∏ i ∈ symmDiff I J, y i := by rw [Finset.symmDiff_def]

/-- True Boolean parity vector `Y_U = ∏_{i ∈ U} y_i` lies in `𝒦_{SoS, 2ℓ}^{(k)}`. -/
theorem inKSoS_boolean {d k ℓ : ℕ} {y : Fin d → ℝ} (hy : ∀ i, y i ^ 2 = 1) :
    InKSoS d k ℓ (fun U => ∏ i ∈ U.1, y i) := by
  let v : MomentIdx d ℓ → ℝ := fun I => ∏ i ∈ I.1, y i
  let M : Matrix (MomentIdx d ℓ) (MomentIdx d ℓ) ℝ := fun I J => v I * v J
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun x => ?_⟩
    · ext I J
      simp only [M]
      exact mul_comm _ _
    · have hsum :
          x.sum (fun I xI => x.sum fun J xJ => star xI * M I J * xJ) =
            (x.sum fun I xI => xI * v I) ^ 2 := by
        rw [sq, Finsupp.sum_mul]
        refine Finsupp.sum_congr fun I _ => ?_
        rw [Finsupp.mul_sum]
        refine Finsupp.sum_congr fun J _ => ?_
        simp only [M, star_trivial]
        ring
      rw [hsum]
      exact sq_nonneg _
  · simp [M, v]
  · intro I J I' J' h
    simp only [M, v, prod_symmDiff_of_sq_eq_one hy, h]
  · intro U I J h
    simp only [M, v, prod_symmDiff_of_sq_eq_one hy, h]

/-- Convex combinations of points in `𝒦_{SoS, 2ℓ}^{(k)}` stay in `𝒦_{SoS, 2ℓ}^{(k)}`. -/
theorem inKSoS_convex_finset {d k ℓ : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (Y : ι → ScopeSet d k → ℝ) (hY : ∀ i ∈ s, InKSoS d k ℓ (Y i)) :
    InKSoS d k ℓ (fun U => ∑ i ∈ s, w i * Y i U) := by
  classical
  have hM : ∀ i : ι, ∃ M : Matrix (MomentIdx d ℓ) (MomentIdx d ℓ) ℝ,
      i ∈ s →
        M.PosSemidef ∧
        M ⟨∅, by simp⟩ ⟨∅, by simp⟩ = 1 ∧
        (∀ I J I' J' : MomentIdx d ℓ, symmDiff I.1 J.1 = symmDiff I'.1 J'.1 → M I J = M I' J') ∧
        (∀ (U : ScopeSet d k) (I J : MomentIdx d ℓ), symmDiff I.1 J.1 = U.1 → Y i U = M I J) := by
    intro i
    by_cases hi : i ∈ s
    · rcases hY i hi with ⟨M, h1, h2, h3, h4⟩
      exact ⟨M, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose M hM using hM
  refine ⟨∑ i ∈ s, w i • M i, ?_, ?_, ?_, ?_⟩
  · -- Finite nonnegative linear combination of PSD matrices is PSD
    have : (∑ i ∈ s, w i • M i) ∈ Matrix.PosSemidef.addSubmonoid (MomentIdx d ℓ) ℝ := by
      refine sum_mem fun i hi => ?_
      exact (hM i hi).1.smul (hw i hi)
    exact this
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ i ∈ s, w i * M i ⟨∅, by simp⟩ ⟨∅, by simp⟩
        = ∑ i ∈ s, w i * 1 := Finset.sum_congr rfl fun i hi => by rw [(hM i hi).2.1]
      _ = 1 := by simpa using hsum
  · intro I J I' J' h
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i hi => by rw [(hM i hi).2.2.1 I J I' J' h]
  · intro U I J h
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i hi => by rw [(hM i hi).2.2.2 U I J h]

/-! #### PSD Spectral Gram Factorization & Frobenius Inner Product -/

/-- Every real positive semidefinite matrix `M : Matrix N N ℝ` admits an exact Gram factorization
`M i j = ∑ k, B i k * B j k` via the spectral theorem. -/
theorem posSemidef_gram_factorization {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℝ} (hM : M.PosSemidef) :
    ∃ B : N → N → ℝ, ∀ i j : N, M i j = ∑ k : N, B i k * B j k := by
  let hH := hM.1
  let U : Matrix N N ℝ := (hH.eigenvectorUnitary : Matrix N N ℝ)
  let B : N → N → ℝ := fun i k => U i k * Real.sqrt (hH.eigenvalues k)
  refine ⟨B, fun i j => ?_⟩
  have hspec := hH.spectral_theorem
  have hUstar : (star (hH.eigenvectorUnitary : Matrix N N ℝ)) = Uᵀ := rfl
  have h1 := congr_fun (congr_fun hspec i) j
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    RCLike.ofReal_real_eq_id] at h1
  rw [h1]
  trans ∑ k : N, (U i k * hH.eigenvalues k) * U j k
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hinner : ∑ x : N, (↑hH.eigenvectorUnitary : Matrix N N ℝ) i x *
        (if x = k then (id ∘ hH.eigenvalues) x else 0) = U i k * hH.eigenvalues k := by
      simp [U]
    rw [hinner]
    change U i k * hH.eigenvalues k * ((↑hH.eigenvectorUnitary : Matrix N N ℝ)ᴴ k j) = _
    simp [U]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hnn : 0 ≤ hH.eigenvalues k := hM.eigenvalues_nonneg k
    have hsq : Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k) = hH.eigenvalues k :=
      Real.mul_self_sqrt hnn
    dsimp only [B]
    calc (U i k * hH.eigenvalues k) * U j k
        = U i k * (Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k)) * U j k := by rw [hsq]
      _ = U i k * Real.sqrt (hH.eigenvalues k) * (U j k * Real.sqrt (hH.eigenvalues k)) := by ring

/-- Frobenius inner product of two real PSD matrices is nonnegative: `tr(Aᵀ B) = ∑_{i,j} A_{ij} B_{ij} ≥ 0`. -/
theorem posSemidef_frobenius_inner_nonneg {N : Type*} [Fintype N] [DecidableEq N]
    {A B : Matrix N N ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ∑ i : N, ∑ j : N, A i j * B i j := by
  obtain ⟨P, hP⟩ := posSemidef_gram_factorization hA
  have hrew : ∑ i : N, ∑ j : N, A i j * B i j =
      ∑ k : N, ∑ i : N, ∑ j : N, P i k * B i j * P j k := by
    calc ∑ i : N, ∑ j : N, A i j * B i j
        = ∑ i : N, ∑ j : N, (∑ k : N, P i k * P j k) * B i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hP i j]
      _ = ∑ i : N, ∑ j : N, ∑ k : N, P i k * B i j * P j k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : N, ∑ k : N, ∑ j : N, P i k * B i j * P j k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : N, ∑ i : N, ∑ j : N, P i k * B i j * P j k := Finset.sum_comm
  rw [hrew]
  refine Finset.sum_nonneg fun k _ => ?_
  let x : N →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i => P i k)
  have hx := hB.2 x
  have hx_eq : x.sum (fun i xi => x.sum fun j xj => star xi * B i j * xj) =
      ∑ i : N, ∑ j : N, P i k * B i j * P j k := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [x, star_trivial]
  linarith

/-! #### Self-Contained Gaussian Moment, Exponential MGF & Maximum Bounds -/

/-- Exact MGF of a linear combination of i.i.d. standard Gaussians:
`𝔼[exp(∑_i a_i g_i)] = exp((∑_i a_i^2) / 2)`. -/
theorem integral_exp_linear_stdGaussian {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∫ g : ι → ℝ, Real.exp (∑ i : ι, a i * g i) ∂(stdGaussianMeasure ι) =
      Real.exp ((∑ i : ι, (a i) ^ 2) / 2) := by
  have hprod : ∀ g : ι → ℝ, Real.exp (∑ i : ι, a i * g i) = ∏ i : ι, Real.exp (a i * g i) :=
    fun g => Real.exp_sum Finset.univ (fun i => a i * g i)
  simp_rw [hprod]
  unfold stdGaussianMeasure
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun i x => Real.exp (a i * x))]
  have h1d : ∀ i : ι, ∫ x : ℝ, Real.exp (a i * x) ∂(gaussianReal 0 1) = Real.exp ((a i) ^ 2 / 2) := by
    intro i
    have hmgf := congr_fun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) (a i)
    simp only [mgf, id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] at hmgf
    exact hmgf
  simp_rw [h1d, ← Real.exp_sum, Finset.sum_div]

/-- Integrability of `g ↦ exp(∑_i a_i g_i)` under `stdGaussianMeasure ι`. -/
lemma integrable_exp_linear_stdGaussian {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Integrable (fun g : ι → ℝ => Real.exp (∑ i : ι, a i * g i)) (stdGaussianMeasure ι) := by
  have hprod : (fun g : ι → ℝ => Real.exp (∑ i : ι, a i * g i)) =
      fun g => ∏ i : ι, Real.exp (a i * g i) := by
    ext g; exact Real.exp_sum Finset.univ (fun i => a i * g i)
  rw [hprod]
  unfold stdGaussianMeasure
  exact Integrable.fintype_prod (f := fun i x => Real.exp (a i * x))
    (fun i => integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (a i))

/-- Helper: finset sum of integrable functions is integrable. -/
lemma integrable_sum_finset {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: integral of a finset sum equals the finset sum of integrals. -/
lemma integral_sum_finset {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_sum_finset t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Integrability of a single coordinate `g ↦ g i` under `stdGaussianMeasure ι`. -/
lemma integrable_coord_stdGaussian {ι : Type*} [Fintype ι] (i : ι) :
    Integrable (fun g : ι → ℝ => g i) (stdGaussianMeasure ι) := by
  unfold stdGaussianMeasure
  have h1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 1).integrable le_rfl
  exact MeasureTheory.integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) h1

/-- Integrability of `g ↦ (g i)^2` under `stdGaussianMeasure ι`. -/
lemma integrable_coord_sq_stdGaussian {ι : Type*} [Fintype ι] (i : ι) :
    Integrable (fun g : ι → ℝ => (g i) ^ 2) (stdGaussianMeasure ι) := by
  unfold stdGaussianMeasure
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have hmem := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2
    simpa [sq] using hmem.integrable_sq
  exact MeasureTheory.integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) h2

/-- Integrability of `g ↦ g i * g j` under `stdGaussianMeasure ι`. -/
lemma integrable_coord_mul_stdGaussian {ι : Type*} [Fintype ι] (i j : ι) :
    Integrable (fun g : ι → ℝ => g i * g j) (stdGaussianMeasure ι) := by
  have hdom : Integrable (fun g : ι → ℝ => (g i) ^ 2 + (g j) ^ 2) (stdGaussianMeasure ι) :=
    (integrable_coord_sq_stdGaussian i).add (integrable_coord_sq_stdGaussian j)
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have : (|g i| - |g j|) ^ 2 ≥ 0 := sq_nonneg _
  nlinarith [sq_abs (g i), sq_abs (g j)]

/-- Coordinate mean `𝔼[g_i] = 0` under `stdGaussianMeasure ι`. -/
theorem integral_coord_stdGaussian {ι : Type*} [Fintype ι] (i : ι) :
    ∫ g : ι → ℝ, g i ∂(stdGaussianMeasure ι) = 0 := by
  unfold stdGaussianMeasure
  have h := MeasureTheory.integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
    (f := id) (by fun_prop)
  simpa [integral_id_gaussianReal] using h

/-- Coordinate second moment `𝔼[g_i^2] = 1` under `stdGaussianMeasure ι`. -/
theorem integral_coord_sq_stdGaussian {ι : Type*} [Fintype ι] (i : ι) :
    ∫ g : ι → ℝ, (g i) ^ 2 ∂(stdGaussianMeasure ι) = 1 := by
  unfold stdGaussianMeasure
  have h := MeasureTheory.integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
    (f := fun x : ℝ => x ^ 2) (by fun_prop)
  rw [show (∫ g : ι → ℝ, (g i) ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 from h]
  have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  rw [variance_eq_integral (by fun_prop : AEMeasurable id _)] at hvar
  simpa [integral_id_gaussianReal] using hvar

/-- Coordinate cross-moment `𝔼[g_i g_j] = δ_{ij}` under `stdGaussianMeasure ι`. -/
theorem integral_coord_mul_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∫ g : ι → ℝ, g i * g j ∂(stdGaussianMeasure ι) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simpa [sq] using integral_coord_sq_stdGaussian i
  · simp only [hij, ↓reduceIte]
    let f : ι → ℝ → ℝ := fun k x => if k = i ∨ k = j then x else 1
    have hprod : ∀ g : ι → ℝ, g i * g j = ∏ k : ι, f k (g k) := by
      intro g
      rw [← Finset.prod_subset (s₁ := {i, j}) (Finset.subset_univ _)]
      · rw [Finset.prod_pair hij]
        simp [f]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [f, hk.1, hk.2]
    simp_rw [hprod]
    unfold stdGaussianMeasure
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    have hi : ∫ x : ℝ, f i x ∂(gaussianReal 0 1) = 0 := by
      simp only [f, true_or, ↓reduceIte]
      exact integral_id_gaussianReal
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- Integrability of any continuous function with linear growth `‖f g‖ ≤ C * ∑ i, |g i| + D`
under `stdGaussianMeasure ι`. -/
lemma integrable_of_linear_growth_stdGaussian {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) {C D : ℝ}
    (hbound : ∀ g : ι → ℝ, ‖f g‖ ≤ C * ∑ i : ι, |g i| + D) :
    Integrable f (stdGaussianMeasure ι) := by
  have hsum : Integrable (fun g : ι → ℝ => C * ∑ i : ι, |g i| + D) (stdGaussianMeasure ι) := by
    have h1 : Integrable (fun g : ι → ℝ => ∑ i : ι, |g i|) (stdGaussianMeasure ι) :=
      integrable_sum_finset Finset.univ fun i _ => (integrable_coord_stdGaussian i).abs
    exact (h1.const_mul C).add (integrable_const D)
  exact hsum.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

/-- Integrability of any continuous function with quadratic growth `‖f g‖ ≤ C * ∑ i, (g i)^2 + D`
under `stdGaussianMeasure ι`. -/
lemma integrable_of_quad_growth_stdGaussian {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) {C D : ℝ}
    (hbound : ∀ g : ι → ℝ, ‖f g‖ ≤ C * ∑ i : ι, (g i) ^ 2 + D) :
    Integrable f (stdGaussianMeasure ι) := by
  have hsum : Integrable (fun g : ι → ℝ => C * ∑ i : ι, (g i) ^ 2 + D) (stdGaussianMeasure ι) := by
    have h1 : Integrable (fun g : ι → ℝ => ∑ i : ι, (g i) ^ 2) (stdGaussianMeasure ι) :=
      integrable_sum_finset Finset.univ fun i _ => integrable_coord_sq_stdGaussian i
    exact (h1.const_mul C).add (integrable_const D)
  exact hsum.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

/-- Continuity of a finite pointwise supremum of continuous real-valued functions. -/
lemma continuous_finset_sup' {α X : Type*} [TopologicalSpace X]
    (S : Finset α) (hS : S.Nonempty) (f : α → X → ℝ) (hf : ∀ k ∈ S, Continuous (f k)) :
    Continuous (fun x => S.sup' hS (fun k => f k x)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert a t).sup' hS (fun k => f k x)) =
          fun x => max (f a x) (t.sup' ht (fun k => f k x)) := by
        ext x; exact Finset.sup'_insert ht (fun k => f k x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun k hk => hf k (Finset.mem_insert_of_mem hk))
    · have ht_eq : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      have heq : (fun x => (insert a t).sup' hS (fun k => f k x)) = f a := by
        ext x
        subst ht_eq
        simp
      rw [heq]
      exact hf a (Finset.mem_insert_self a t)

/-- **Self-Contained Gaussian Maximum Bound** (Section 2.3 of `prob01_book.tex`):
for any nonempty finite family `S` of centered Gaussians `Z_k(g) = ∑_i a_{k,i} g_i` with
`Var(Z_k) = ∑_i a_{k,i}^2 ≤ σ^2` (`σ ≥ 0`),
`𝔼[max_{k ∈ S} Z_k] ≤ σ * √(2 ln |S|)`. Proved directly from `integral_exp_linear_stdGaussian`
and Jensen's inequality (`ConvexOn.map_integral_le`), with zero external hypotheses. -/
theorem gaussian_max_bound {α ι : Type*} [Fintype ι]
    (S : Finset α) (hS : S.Nonempty) (a : α → ι → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ k ∈ S, ∑ i : ι, (a k i) ^ 2 ≤ σ ^ 2) :
    ∫ g : ι → ℝ, S.sup' hS (fun k => ∑ i : ι, a k i * g i) ∂(stdGaussianMeasure ι) ≤
      σ * Real.sqrt (2 * Real.log S.card) := by
  let M : (ι → ℝ) → ℝ := fun g => S.sup' hS (fun k => ∑ i : ι, a k i * g i)
  have hM_cont : Continuous M :=
    continuous_finset_sup' (X := ι → ℝ) S hS (fun k g => ∑ i : ι, a k i * g i) fun k _ => by
      fun_prop
  have hM_int : Integrable M (stdGaussianMeasure ι) := by
    refine integrable_of_linear_growth_stdGaussian hM_cont
      (C := ∑ k ∈ S, ∑ i : ι, |a k i|) (D := 0) fun g => ?_
    rw [Real.norm_eq_abs, add_zero]
    have habs : ∀ k ∈ S, |∑ i : ι, a k i * g i| ≤ (∑ k' ∈ S, ∑ i : ι, |a k' i|) * ∑ i : ι, |g i| := by
      intro k hk
      calc |∑ i : ι, a k i * g i|
          ≤ ∑ i : ι, |a k i * g i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : ι, |a k i| * |g i| := by simp_rw [abs_mul]
        _ ≤ ∑ i : ι, (∑ i' : ι, |a k i'|) * |g i| := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => abs_nonneg (a k j)) (Finset.mem_univ i)) (abs_nonneg _)
        _ = (∑ i' : ι, |a k i'|) * ∑ i : ι, |g i| := (Finset.mul_sum _ _ _).symm
        _ ≤ (∑ k' ∈ S, ∑ i' : ι, |a k' i'|) * ∑ i : ι, |g i| := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => abs_nonneg _)
          exact Finset.single_le_sum
            (f := fun k' => ∑ j : ι, |a k' j|)
            (fun k' _ => Finset.sum_nonneg fun j _ => abs_nonneg (a k' j)) hk
    have hle : M g ≤ (∑ k' ∈ S, ∑ i : ι, |a k' i|) * ∑ i : ι, |g i| :=
      Finset.sup'_le hS _ fun k hk => (le_abs_self _).trans (habs k hk)
    have hge : -((∑ k' ∈ S, ∑ i : ι, |a k' i|) * ∑ i : ι, |g i|) ≤ M g := by
      rcases hS with ⟨k₀, hk₀⟩
      calc -((∑ k' ∈ S, ∑ i : ι, |a k' i|) * ∑ i : ι, |g i|)
          ≤ -|∑ i : ι, a k₀ i * g i| := neg_le_neg (habs k₀ hk₀)
        _ ≤ ∑ i : ι, a k₀ i * g i := neg_abs_le _
        _ ≤ M g := Finset.le_sup' (f := fun k => ∑ i : ι, a k i * g i) hk₀
    exact abs_le.mpr ⟨hge, hle⟩
  have hexp_bound : ∀ t : ℝ, 0 < t →
      ∫ g : ι → ℝ, M g ∂(stdGaussianMeasure ι) ≤
        Real.log S.card / t + t * σ ^ 2 / 2 := by
    intro t ht
    have htM_int : Integrable (fun g => t * M g) (stdGaussianMeasure ι) := hM_int.const_mul t
    have hsum_exp_int : Integrable (fun g => ∑ k ∈ S, Real.exp (∑ i : ι, (t * a k i) * g i))
        (stdGaussianMeasure ι) :=
      integrable_sum_finset S fun k _ => integrable_exp_linear_stdGaussian (fun i => t * a k i)
    have hexp_tM_le : ∀ g : ι → ℝ,
        Real.exp (t * M g) ≤ ∑ k ∈ S, Real.exp (∑ i : ι, (t * a k i) * g i) := by
      intro g
      obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun k => ∑ i : ι, a k i * g i)
      have harg : t * M g = ∑ i : ι, (t * a k₀ i) * g i := by
        dsimp only [M]
        rw [hmax, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [harg]
      exact Finset.single_le_sum (f := fun k => Real.exp (∑ i : ι, (t * a k i) * g i))
        (fun k _ => (Real.exp_pos _).le) hk₀
    have hexp_tM_int : Integrable (fun g => Real.exp (t * M g)) (stdGaussianMeasure ι) := by
      refine hsum_exp_int.mono' (Real.continuous_exp.comp (continuous_const.mul hM_cont)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hexp_tM_le g
    have hjensen : Real.exp (∫ g, t * M g ∂(stdGaussianMeasure ι)) ≤
        ∫ g, Real.exp (t * M g) ∂(stdGaussianMeasure ι) :=
      ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ => Set.mem_univ _) htM_int hexp_tM_int
    have hchain : Real.exp (t * ∫ g, M g ∂(stdGaussianMeasure ι)) ≤
        (S.card : ℝ) * Real.exp (t ^ 2 * σ ^ 2 / 2) := by
      calc Real.exp (t * ∫ g, M g ∂(stdGaussianMeasure ι))
          = Real.exp (∫ g, t * M g ∂(stdGaussianMeasure ι)) := by rw [integral_const_mul]
        _ ≤ ∫ g, Real.exp (t * M g) ∂(stdGaussianMeasure ι) := hjensen
        _ ≤ ∫ g, ∑ k ∈ S, Real.exp (∑ i : ι, (t * a k i) * g i) ∂(stdGaussianMeasure ι) :=
          integral_mono hexp_tM_int hsum_exp_int hexp_tM_le
        _ = ∑ k ∈ S, ∫ g, Real.exp (∑ i : ι, (t * a k i) * g i) ∂(stdGaussianMeasure ι) :=
          integral_sum_finset S fun k _ => integrable_exp_linear_stdGaussian _
        _ = ∑ k ∈ S, Real.exp ((∑ i : ι, (t * a k i) ^ 2) / 2) := by
          refine Finset.sum_congr rfl fun k _ => integral_exp_linear_stdGaussian _
        _ ≤ ∑ _k ∈ S, Real.exp (t ^ 2 * σ ^ 2 / 2) := by
          refine Finset.sum_le_sum fun k hk => Real.exp_le_exp.mpr ?_
          have h1 : ∑ i : ι, (t * a k i) ^ 2 = t ^ 2 * ∑ i : ι, (a k i) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [h1]
          have h2 := hvar k hk
          nlinarith [sq_nonneg t]
        _ = (S.card : ℝ) * Real.exp (t ^ 2 * σ ^ 2 / 2) := by simp
    have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hlog := Real.log_le_log (Real.exp_pos _) hchain
    rw [Real.log_exp, Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hdiv := (div_le_div_iff_of_pos_right ht).mpr hlog
    calc ∫ g, M g ∂(stdGaussianMeasure ι)
        = t * (∫ g, M g ∂(stdGaussianMeasure ι)) / t := by field_simp [ht.ne']
      _ ≤ (Real.log S.card + t ^ 2 * σ ^ 2 / 2) / t := hdiv
      _ = Real.log S.card / t + t * σ ^ 2 / 2 := by field_simp [ht.ne']
  by_cases hcard1 : S.card = 1
  · obtain ⟨k₀, hSk₀⟩ := Finset.card_eq_one.mp hcard1
    have hM_eq : ∀ g, M g = ∑ i : ι, a k₀ i * g i := fun g => by
      simp [M, hSk₀]
    have hzero : ∫ g, M g ∂(stdGaussianMeasure ι) = 0 := by
      simp_rw [hM_eq]
      rw [integral_sum_finset _ fun i _ => (integrable_coord_stdGaussian i).const_mul _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul, integral_coord_stdGaussian, mul_zero]
    rw [hzero]
    positivity
  · have hcard_ge2 : (2 : ℝ) ≤ S.card := by
      have : 1 ≤ S.card := hS.card_pos
      have : 2 ≤ S.card := by omega
      exact_mod_cast this
    have hlog_pos : 0 < Real.log S.card := Real.log_pos (by linarith)
    by_cases hσ0 : σ = 0
    · subst hσ0
      have ha0 : ∀ k ∈ S, ∀ i : ι, a k i = 0 := by
        intro k hk i
        have hsum0 : ∑ j : ι, (a k j) ^ 2 ≤ 0 := by simpa using hvar k hk
        have hge0 : 0 ≤ (a k i) ^ 2 := sq_nonneg _
        have hle0 : (a k i) ^ 2 ≤ 0 :=
          (Finset.single_le_sum (fun j _ => sq_nonneg (a k j)) (Finset.mem_univ i)).trans hsum0
        exact sq_eq_zero_iff.mp (le_antisymm hle0 hge0)
      have hM0 : ∀ g, M g = 0 := fun g => by
        dsimp only [M]
        have : ∀ k ∈ S, ∑ i : ι, a k i * g i = 0 := fun k hk =>
          Finset.sum_eq_zero fun i _ => by rw [ha0 k hk i, zero_mul]
        exact le_antisymm (Finset.sup'_le hS _ fun k hk => (this k hk).le)
          (by rcases hS with ⟨k₀, hk₀⟩
              exact (this k₀ hk₀).symm.le.trans (Finset.le_sup' (f := fun k => ∑ i : ι, a k i * g i) hk₀))
      change ∫ g, M g ∂(stdGaussianMeasure ι) ≤ _
      simp [hM0]
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
      let s := Real.sqrt (2 * Real.log S.card)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hs_sq : s ^ 2 = 2 * Real.log S.card := Real.sq_sqrt (by positivity)
      let t : ℝ := s / σ
      have ht_pos : 0 < t := div_pos hs_pos hσ_pos
      have hopt := hexp_bound t ht_pos
      have heq : Real.log S.card / t + t * σ ^ 2 / 2 = σ * s := by
        dsimp only [t]
        field_simp [hσ_pos.ne', hs_pos.ne']
        nlinarith [hs_sq]
      linarith

end Preliminaries

/-! ### Section 3: Steps 1–3 of the Two-Tropp Proof (Encoding, Peeling, SoS CS & Preconditioning) -/

section StepsOneToThree

/-- Pulling back a product standard Gaussian measure along an injective map `φ : α → β` gives
the product standard Gaussian measure on `α`. -/
lemma map_precomp_stdGaussian {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {φ : α → β} (hφ : Function.Injective φ) :
    Measure.map (fun g : β → ℝ => g ∘ φ) (stdGaussianMeasure β) = stdGaussianMeasure α := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmeas : Measurable (fun g : β → ℝ => g ∘ φ) :=
    measurable_pi_iff.mpr fun a => measurable_pi_apply (φ a)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : β → Set ℝ := fun b => if h : ∃ a : α, φ a = b then s h.choose else Set.univ
  have hpre : (fun g : β → ℝ => g ∘ φ) ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
    ext g
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Function.comp_apply, t]
    constructor
    · intro hg b
      split_ifs with h
      · let a := h.choose
        have ha : φ a = b := h.choose_spec
        have hga : g (φ a) ∈ s a := hg a
        rwa [ha] at hga
      · trivial
    · intro hg a
      have hEx : ∃ a' : α, φ a' = φ a := ⟨a, rfl⟩
      have h1 := hg (φ a)
      simp only [hEx, ↓reduceDIte] at h1
      have hEq : hEx.choose = a := hφ hEx.choose_spec
      rwa [hEq] at h1
  rw [hpre]
  unfold stdGaussianMeasure
  rw [Measure.pi_pi]
  have hprod_eq : ∏ b : β, gaussianReal 0 1 (t b) =
      ∏ b ∈ Finset.univ.image φ, gaussianReal 0 1 (t b) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun b _ hb => ?_
    have hnot : ¬ ∃ a : α, φ a = b := by
      rintro ⟨a, rfl⟩
      exact hb (Finset.mem_image_of_mem φ (Finset.mem_univ a))
    simp [t, hnot]
  rw [hprod_eq, Finset.prod_image (fun a₁ _ a₂ _ h => hφ h)]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hEx : ∃ a' : α, φ a' = φ a := ⟨a, rfl⟩
  have hEq : hEx.choose = a := hφ hEx.choose_spec
  simp only [t, hEx, ↓reduceDIte, hEq]

/-- Product index space `E = A × B × C = Fin d × HalfScope d r × HalfScope d r`. -/
abbrev EncTriple (d r : ℕ) := Fin d × HalfScope d r × HalfScope d r

/-- **Step 1 (Canonical Unique Encoding)**: maps every nonempty scope `U` of size `1 ≤ |U| ≤ 2r+1`
to `(a, b, c) ∈ Fin d × ℬ × ℬ` where `a = min U` and `b, c` split `U \ {a}` in sorted order. -/
def encodeScope (d r : ℕ) (U : ScopeSet d (2 * r + 1)) : EncTriple d r :=
  let a : Fin d := U.1.min' (Finset.card_pos.mp U.2.1)
  let L : List (Fin d) := (U.1.erase a).sort (· ≤ ·)
  let b : HalfScope d r := ⟨(L.take r).toFinset, by
    calc ((L.take r).toFinset).card ≤ (L.take r).length := List.toFinset_card_le _
      _ ≤ r := List.length_take_le r L⟩
  let c : HalfScope d r := ⟨(L.drop r).toFinset, by
    have hmem : a ∈ U.1 := Finset.min'_mem U.1 (Finset.card_pos.mp U.2.1)
    have hlen : L.length = U.1.card - 1 := by
      dsimp only [L]
      rw [Finset.length_sort, Finset.card_erase_of_mem hmem]
    have hcard := U.2.2
    calc ((L.drop r).toFinset).card ≤ (L.drop r).length := List.toFinset_card_le _
      _ = L.length - r := List.length_drop
      _ ≤ r := by omega⟩
  (a, b, c)

/-- Pairwise disjointness and exact union recovery of `encodeScope`:
`{a}`, `b`, `c` are pairwise disjoint and `{a} ∪ b ∪ c = U`. -/
theorem encodeScope_props (d r : ℕ) (U : ScopeSet d (2 * r + 1)) :
    let e := encodeScope d r U
    Disjoint ({e.1} : Finset (Fin d)) e.2.1.1 ∧
    Disjoint ({e.1} : Finset (Fin d)) e.2.2.1 ∧
    Disjoint e.2.1.1 e.2.2.1 ∧
    insert e.1 (e.2.1.1 ∪ e.2.2.1) = U.1 := by
  dsimp only [encodeScope]
  set a := U.1.min' (Finset.card_pos.mp U.2.1)
  set L := (U.1.erase a).sort (· ≤ ·)
  have hmem_a : a ∈ U.1 := Finset.min'_mem U.1 (Finset.card_pos.mp U.2.1)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ U.1.erase a := fun x => Finset.mem_sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup (U.1.erase a) (· ≤ ·)
  have happ : L.take r ++ L.drop r = L := List.take_append_drop r L
  have hnd : (L.take r ++ L.drop r).Nodup := by rw [happ]; exact hL_nodup
  have hdisjL := (List.nodup_append.mp hnd).2.2
  have hsub1 : ∀ x ∈ L.take r, x ∈ U.1.erase a := fun x hx =>
    (hL_mem x).mp (happ ▸ List.mem_append_left _ hx)
  have hsub2 : ∀ x ∈ L.drop r, x ∈ U.1.erase a := fun x hx =>
    (hL_mem x).mp (happ ▸ List.mem_append_right _ hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_singleton_left]
    intro ha
    have := hsub1 a (List.mem_toFinset.mp ha)
    exact (Finset.mem_erase.mp this).1 rfl
  · rw [Finset.disjoint_singleton_left]
    intro ha
    have := hsub2 a (List.mem_toFinset.mp ha)
    exact (Finset.mem_erase.mp this).1 rfl
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hdisjL x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
  · ext x
    simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro (rfl | hx | hx)
      · exact hmem_a
      · exact (Finset.mem_erase.mp (hsub1 x hx)).2
      · exact (Finset.mem_erase.mp (hsub2 x hx)).2
    · intro hxU
      by_cases hxa : x = a
      · exact Or.inl hxa
      · right
        have hxL : x ∈ L := (hL_mem x).mpr (Finset.mem_erase.mpr ⟨hxa, hxU⟩)
        rw [← happ, List.mem_append] at hxL
        exact hxL

/-- `encodeScope` is injective on `ScopeSet d (2*r+1)`. -/
theorem encodeScope_injective (d r : ℕ) : Function.Injective (encodeScope d r) := by
  intro U₁ U₂ h
  have h1 := (encodeScope_props d r U₁).2.2.2
  have h2 := (encodeScope_props d r U₂).2.2.2
  apply Subtype.ext
  rw [← h1, ← h2, h]

/-- Symmetric-difference identities for `encodeScope`:
`{a} ∆ (b ∆ c) = ({a} ∪ b) ∆ c = ({a} ∪ c) ∆ b = U`. -/
lemma encodeScope_symmDiff (d r : ℕ) (U : ScopeSet d (2 * r + 1)) :
    let e := encodeScope d r U
    symmDiff ({e.1} : Finset (Fin d)) (symmDiff e.2.1.1 e.2.2.1) = U.1 ∧
    symmDiff (insert e.1 e.2.1.1) e.2.2.1 = U.1 ∧
    symmDiff (insert e.1 e.2.2.1) e.2.1.1 = U.1 := by
  obtain ⟨hab, hac, hbc, hunion⟩ := encodeScope_props d r U
  set e := encodeScope d r U
  have h1 : symmDiff e.2.1.1 e.2.2.1 = e.2.1.1 ∪ e.2.2.1 := hbc.symmDiff_eq_sup
  have hdisj_a_bc : Disjoint ({e.1} : Finset (Fin d)) (e.2.1.1 ∪ e.2.2.1) :=
    Finset.disjoint_union_right.mpr ⟨hab, hac⟩
  have hdisj_ab_c : Disjoint (insert e.1 e.2.1.1) e.2.2.1 := by
    rw [Finset.insert_eq, Finset.disjoint_union_left]; exact ⟨hac, hbc⟩
  have hdisj_ac_b : Disjoint (insert e.1 e.2.2.1) e.2.1.1 := by
    rw [Finset.insert_eq, Finset.disjoint_union_left]; exact ⟨hab, hbc.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hdisj_a_bc.symmDiff_eq_sup, ← Finset.insert_eq]
    exact hunion
  · rw [hdisj_ab_c.symmDiff_eq_sup]
    change (insert e.1 e.2.1.1) ∪ e.2.2.1 = U.1
    rw [Finset.insert_union]
    exact hunion
  · rw [hdisj_ac_b.symmDiff_eq_sup]
    change (insert e.1 e.2.2.1) ∪ e.2.1.1 = U.1
    rw [Finset.insert_union, Finset.union_comm e.2.2.1 e.2.1.1]
    exact hunion

/-- Extended weights `W_E` on `EncTriple d r` supported on the image of `encodeScope`. -/
noncomputable def extWeight {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (e : EncTriple d r) : ℝ :=
  open Classical in
  if h : ∃ U : ScopeSet d (2 * r + 1), encodeScope d r U = e then W h.choose else 0

lemma extWeight_encodeScope {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (U : ScopeSet d (2 * r + 1)) :
    extWeight W (encodeScope d r U) = W U := by
  classical
  unfold extWeight
  have hEx : ∃ U' : ScopeSet d (2 * r + 1), encodeScope d r U' = encodeScope d r U := ⟨U, rfl⟩
  simp only [hEx, ↓reduceDIte]
  rw [encodeScope_injective d r hEx.choose_spec]

lemma extWeight_of_not_mem_range {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    {e : EncTriple d r} (he : ¬ ∃ U, encodeScope d r U = e) :
    extWeight W e = 0 := by
  classical
  simp [extWeight, he]

lemma extWeight_nonneg {d r : ℕ} {W : ScopeSet d (2 * r + 1) → ℝ}
    (hW : IsProbDist W) (e : EncTriple d r) : 0 ≤ extWeight W e := by
  classical
  unfold extWeight
  split_ifs with h
  · exact hW.1 h.choose
  · exact le_rfl

lemma sum_extWeight_eq_one {d r : ℕ} {W : ScopeSet d (2 * r + 1) → ℝ}
    (hW : IsProbDist W) : ∑ e : EncTriple d r, extWeight W e = 1 := by
  classical
  have hsub : ∑ e : EncTriple d r, extWeight W e =
      ∑ e ∈ Finset.univ.image (encodeScope d r), extWeight W e := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
    apply extWeight_of_not_mem_range
    rintro ⟨U, rfl⟩
    exact he (Finset.mem_image_of_mem _ (Finset.mem_univ U))
  rw [hsub, Finset.sum_image (fun U₁ _ U₂ _ h => encodeScope_injective d r h)]
  simp_rw [extWeight_encodeScope]
  exact hW.2

/-- Peeling threshold `D = 1 / (h √d)`. -/
noncomputable def peelThreshold (d r : ℕ) : ℝ :=
  1 / ((hCard d r : ℝ) * Real.sqrt d)

/-- Regularization floor `λ = d / h^2`. -/
noncomputable def regFloor (d r : ℕ) : ℝ :=
  (d : ℝ) / ((hCard d r : ℝ) ^ 2)

lemma peelThreshold_pos {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) : 0 < peelThreshold d r := by
  have hh : 0 < (hCard d r : ℝ) := Nat.cast_pos.mpr (by have := (hCard_bounds hd hr).1; omega)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  unfold peelThreshold
  positivity

lemma regFloor_pos {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) : 0 < regFloor d r := by
  have hh : 0 < (hCard d r : ℝ) := Nat.cast_pos.mpr (by have := (hCard_bounds hd hr).1; omega)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  unfold regFloor
  positivity

/-- Marginal weights `Δ_AB(a,b) = ∑_c W_E(a,b,c)` and `Δ_AC(a,c) = ∑_b W_E(a,b,c)`. -/
noncomputable def margAB {d r : ℕ} (W_E : EncTriple d r → ℝ) (a : Fin d) (b : HalfScope d r) : ℝ :=
  ∑ c : HalfScope d r, W_E (a, b, c)

noncomputable def margAC {d r : ℕ} (W_E : EncTriple d r → ℝ) (a : Fin d) (c : HalfScope d r) : ℝ :=
  ∑ b : HalfScope d r, W_E (a, b, c)

/-- Heavy pair sets `P_AB` and `P_AC`. -/
noncomputable def heavyAB {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    Finset (Fin d × HalfScope d r) :=
  open Classical in
  Finset.univ.filter fun p => peelThreshold d r < margAB (extWeight W) p.1 p.2

noncomputable def heavyAC {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    Finset (Fin d × HalfScope d r) :=
  open Classical in
  Finset.univ.filter fun p => peelThreshold d r < margAC (extWeight W) p.1 p.2

/-- Markov counting bound: `|P_AB| < 1 / D = h √d`. -/
theorem card_heavyAB_lt {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    ((heavyAB W).card : ℝ) < (hCard d r : ℝ) * Real.sqrt d := by
  classical
  have hD : 0 < peelThreshold d r := peelThreshold_pos hd hr
  have hsum_all : ∑ p : Fin d × HalfScope d r, margAB (extWeight W) p.1 p.2 = 1 := by
    unfold margAB
    rw [Fintype.sum_prod_type]
    have h1 := sum_extWeight_eq_one hW
    rw [Fintype.sum_prod_type] at h1
    simpa [Fintype.sum_prod_type] using h1
  by_cases hempty : (heavyAB W).card = 0
  · rw [hempty, Nat.cast_zero]
    have hh : 0 < (hCard d r : ℝ) := Nat.cast_pos.mpr (by have := (hCard_bounds hd hr).1; omega)
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    positivity
  · have hne : (heavyAB W).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    have hstrict : ((heavyAB W).card : ℝ) * peelThreshold d r <
        ∑ p ∈ heavyAB W, margAB (extWeight W) p.1 p.2 := by
      calc ((heavyAB W).card : ℝ) * peelThreshold d r
          = ∑ _p ∈ heavyAB W, peelThreshold d r := by simp
        _ < ∑ p ∈ heavyAB W, margAB (extWeight W) p.1 p.2 :=
          Finset.sum_lt_sum_of_nonempty hne fun p hp => by
            simp only [heavyAB, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact hp
    have hle1 : ∑ p ∈ heavyAB W, margAB (extWeight W) p.1 p.2 ≤ 1 := by
      rw [← hsum_all]
      exact Finset.sum_le_univ_sum_of_nonneg fun p =>
        Finset.sum_nonneg fun c _ => extWeight_nonneg hW (p.1, p.2, c)
    have hlt1 : ((heavyAB W).card : ℝ) * peelThreshold d r < 1 := lt_of_lt_of_le hstrict hle1
    unfold peelThreshold at hlt1
    have hpos : 0 < (hCard d r : ℝ) * Real.sqrt d := by
      have hh : 0 < (hCard d r : ℝ) := Nat.cast_pos.mpr (by have := (hCard_bounds hd hr).1; omega)
      have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      positivity
    rw [mul_one_div, div_lt_one hpos] at hlt1
    exact hlt1

/-- Markov counting bound: `|P_AC| < 1 / D = h √d`. -/
theorem card_heavyAC_lt {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    ((heavyAC W).card : ℝ) < (hCard d r : ℝ) * Real.sqrt d := by
  classical
  have hsum_all : ∑ p : Fin d × HalfScope d r, margAC (extWeight W) p.1 p.2 = 1 := by
    unfold margAC
    rw [Fintype.sum_prod_type]
    have h1 := sum_extWeight_eq_one hW
    rw [Fintype.sum_prod_type] at h1
    trans ∑ a : Fin d, ∑ b : HalfScope d r, ∑ c : HalfScope d r, extWeight W (a, b, c)
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · simpa [Fintype.sum_prod_type] using h1
  by_cases hempty : (heavyAC W).card = 0
  · rw [hempty, Nat.cast_zero]
    have hh : 0 < (hCard d r : ℝ) := Nat.cast_pos.mpr (by have := (hCard_bounds hd hr).1; omega)
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    positivity
  · have hne : (heavyAC W).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    have hstrict : ((heavyAC W).card : ℝ) * peelThreshold d r <
        ∑ p ∈ heavyAC W, margAC (extWeight W) p.1 p.2 := by
      calc ((heavyAC W).card : ℝ) * peelThreshold d r
          = ∑ _p ∈ heavyAC W, peelThreshold d r := by simp
        _ < ∑ p ∈ heavyAC W, margAC (extWeight W) p.1 p.2 :=
          Finset.sum_lt_sum_of_nonempty hne fun p hp => by
            simp only [heavyAC, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact hp
    have hle1 : ∑ p ∈ heavyAC W, margAC (extWeight W) p.1 p.2 ≤ 1 := by
      rw [← hsum_all]
      exact Finset.sum_le_univ_sum_of_nonneg fun p =>
        Finset.sum_nonneg fun b _ => extWeight_nonneg hW (p.1, b, p.2)
    have hlt1 : ((heavyAC W).card : ℝ) * peelThreshold d r < 1 := lt_of_lt_of_le hstrict hle1
    unfold peelThreshold at hlt1
    have hpos : 0 < (hCard d r : ℝ) * Real.sqrt d := by
      have hh : 0 < (hCard d r : ℝ) := Nat.cast_pos.mpr (by have := (hCard_bounds hd hr).1; omega)
      have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      positivity
    rw [mul_one_div, div_lt_one hpos] at hlt1
    exact hlt1

/-- Three-way disjoint partition of `EncTriple d r`: `E_{P_AB}`, `E_{P_AC}`, and `E'`. -/
noncomputable def peelSetAB {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) : Finset (EncTriple d r) :=
  open Classical in
  Finset.univ.filter fun e => (e.1, e.2.1) ∈ heavyAB W

noncomputable def peelSetAC {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) : Finset (EncTriple d r) :=
  open Classical in
  Finset.univ.filter fun e => (e.1, e.2.1) ∉ heavyAB W ∧ (e.1, e.2.2) ∈ heavyAC W

noncomputable def remSet {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) : Finset (EncTriple d r) :=
  open Classical in
  Finset.univ.filter fun e => (e.1, e.2.1) ∉ heavyAB W ∧ (e.1, e.2.2) ∉ heavyAC W

/-- The SoS width supremum restricted to an encoded-triple subset `S ⊆ E`, as a function of
`g : EncTriple d r → ℝ`. -/
noncomputable def sosSupOn {d r : ℕ} (S : Finset (EncTriple d r))
    (W : ScopeSet d (2 * r + 1) → ℝ) (g : EncTriple d r → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ Y : ScopeSet d (2 * r + 1) → ℝ, InKSoS d (2 * r + 1) (2 * r) Y ∧
    v = ∑ U : ScopeSet d (2 * r + 1),
      if encodeScope d r U ∈ S then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0}

lemma sosSupOn_nonempty {d r : ℕ} (S : Finset (EncTriple d r))
    (W : ScopeSet d (2 * r + 1) → ℝ) (g : EncTriple d r → ℝ) :
    {v : ℝ | ∃ Y, InKSoS d (2 * r + 1) (2 * r) Y ∧
      v = ∑ U, if encodeScope d r U ∈ S then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0}.Nonempty :=
  ⟨0, 0, inKSoS_zero d (2 * r + 1) (2 * r), by simp⟩

lemma sosSupOn_bddAbove {d r : ℕ} (hr : 1 ≤ r) (S : Finset (EncTriple d r))
    (W : ScopeSet d (2 * r + 1) → ℝ) (g : EncTriple d r → ℝ) :
    BddAbove {v : ℝ | ∃ Y, InKSoS d (2 * r + 1) (2 * r) Y ∧
      v = ∑ U, if encodeScope d r U ∈ S then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0} := by
  refine ⟨∑ U : ScopeSet d (2 * r + 1), Real.sqrt (W U) * |g (encodeScope d r U)|, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  refine Finset.sum_le_sum fun U _ => ?_
  split_ifs
  · have hY1 : |Y U| ≤ 1 := inKSoS_abs_le_one (by omega) hY U
    have hle : Real.sqrt (W U) * g (encodeScope d r U) * Y U ≤
        |Real.sqrt (W U) * g (encodeScope d r U) * Y U| := le_abs_self _
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hle
    calc Real.sqrt (W U) * g (encodeScope d r U) * Y U
        ≤ Real.sqrt (W U) * |g (encodeScope d r U)| * |Y U| := hle
      _ ≤ Real.sqrt (W U) * |g (encodeScope d r U)| * 1 :=
        mul_le_mul_of_nonneg_left hY1 (by positivity)
      _ = Real.sqrt (W U) * |g (encodeScope d r U)| := mul_one _
  · positivity

lemma sosSupOn_nonneg {d r : ℕ} (hr : 1 ≤ r) (S : Finset (EncTriple d r))
    (W : ScopeSet d (2 * r + 1) → ℝ) (g : EncTriple d r → ℝ) :
    0 ≤ sosSupOn S W g :=
  le_csSup (sosSupOn_bddAbove hr S W g) ⟨0, inKSoS_zero d (2 * r + 1) (2 * r), by simp⟩

lemma sosSupOn_le {d r : ℕ} (S : Finset (EncTriple d r))
    (W : ScopeSet d (2 * r + 1) → ℝ) (g : EncTriple d r → ℝ) {B : ℝ}
    (hB : ∀ Y, InKSoS d (2 * r + 1) (2 * r) Y →
      (∑ U : ScopeSet d (2 * r + 1),
        if encodeScope d r U ∈ S then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0) ≤ B) :
    sosSupOn S W g ≤ B :=
  csSup_le (sosSupOn_nonempty S W g) fun _ ⟨Y, hY, hv⟩ => hv ▸ hB Y hY

lemma le_sosSupOn {d r : ℕ} (hr : 1 ≤ r) (S : Finset (EncTriple d r))
    (W : ScopeSet d (2 * r + 1) → ℝ) (g : EncTriple d r → ℝ)
    {Y : ScopeSet d (2 * r + 1) → ℝ} (hY : InKSoS d (2 * r + 1) (2 * r) Y) :
    (∑ U : ScopeSet d (2 * r + 1),
      if encodeScope d r U ∈ S then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0) ≤
      sosSupOn S W g :=
  le_csSup (sosSupOn_bddAbove hr S W g) ⟨Y, hY, rfl⟩

/-- `sosSupOn S W` is continuous (in fact Lipschitz) in `g : EncTriple d r → ℝ`. -/
lemma continuous_sosSupOn {d r : ℕ} (hr : 1 ≤ r) (S : Finset (EncTriple d r))
    (W : ScopeSet d (2 * r + 1) → ℝ) :
    Continuous (sosSupOn S W) := by
  let L : ℝ := ∑ U : ScopeSet d (2 * r + 1), Real.sqrt (W U)
  have hL : 0 ≤ L := Finset.sum_nonneg fun U _ => Real.sqrt_nonneg _
  have hlip : ∀ g₁ g₂ : EncTriple d r → ℝ,
      |sosSupOn S W g₁ - sosSupOn S W g₂| ≤ L * ‖g₁ - g₂‖ := by
    intro g₁ g₂
    have hstep : ∀ f₁ f₂ : EncTriple d r → ℝ,
        sosSupOn S W f₁ - sosSupOn S W f₂ ≤ L * ‖f₁ - f₂‖ := by
      intro f₁ f₂
      rw [sub_le_iff_le_add]
      refine sosSupOn_le S W f₁ fun Y hY => ?_
      have h2 := le_sosSupOn hr S W f₂ hY
      have hdiff : (∑ U : ScopeSet d (2 * r + 1),
            if encodeScope d r U ∈ S then Real.sqrt (W U) * f₁ (encodeScope d r U) * Y U else 0) -
          (∑ U : ScopeSet d (2 * r + 1),
            if encodeScope d r U ∈ S then Real.sqrt (W U) * f₂ (encodeScope d r U) * Y U else 0) ≤
          L * ‖f₁ - f₂‖ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_le_sum fun U _ => ?_
        split_ifs
        · have hY1 : |Y U| ≤ 1 := inKSoS_abs_le_one (by omega) hY U
          have hcoord : |f₁ (encodeScope d r U) - f₂ (encodeScope d r U)| ≤ ‖f₁ - f₂‖ :=
            norm_le_pi_norm (f₁ - f₂) (encodeScope d r U)
          have hrew : Real.sqrt (W U) * f₁ (encodeScope d r U) * Y U -
              Real.sqrt (W U) * f₂ (encodeScope d r U) * Y U =
              Real.sqrt (W U) * (f₁ (encodeScope d r U) - f₂ (encodeScope d r U)) * Y U := by ring
          rw [hrew]
          calc Real.sqrt (W U) * (f₁ (encodeScope d r U) - f₂ (encodeScope d r U)) * Y U
              ≤ |Real.sqrt (W U) * (f₁ (encodeScope d r U) - f₂ (encodeScope d r U)) * Y U| := le_abs_self _
            _ = Real.sqrt (W U) * |f₁ (encodeScope d r U) - f₂ (encodeScope d r U)| * |Y U| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            _ ≤ Real.sqrt (W U) * ‖f₁ - f₂‖ * 1 := by
                gcongr
            _ = Real.sqrt (W U) * ‖f₁ - f₂‖ := mul_one _
        · rw [sub_self]; positivity
      linarith
    rw [abs_le]
    refine ⟨?_, hstep g₁ g₂⟩
    have := hstep g₂ g₁
    rw [norm_sub_rev] at this
    linarith
  rw [Metric.continuous_iff]
  intro g ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun g' hg' => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hg'
  calc |sosSupOn S W g' - sosSupOn S W g|
      ≤ L * ‖g' - g‖ := hlip g' g
    _ < (L + 1) * (ε / (L + 1)) := by
        have hpos : 0 < ε / (L + 1) := div_pos hε (by linarith)
        have hnn : 0 ≤ ‖g' - g‖ := norm_nonneg _
        nlinarith
    _ = ε := mul_div_cancel₀ ε (by linarith)

lemma integrable_sosSupOn {d r : ℕ} (hr : 1 ≤ r) (S : Finset (EncTriple d r))
    (W : ScopeSet d (2 * r + 1) → ℝ) :
    Integrable (sosSupOn S W) (stdGaussianMeasure (EncTriple d r)) := by
  refine integrable_of_linear_growth_stdGaussian (continuous_sosSupOn hr S W)
    (C := ∑ U : ScopeSet d (2 * r + 1), Real.sqrt (W U)) (D := 0) fun g => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sosSupOn_nonneg hr S W g), add_zero]
  refine sosSupOn_le S W g fun Y hY => ?_
  have hY1 : ∀ U, |Y U| ≤ 1 := fun U => inKSoS_abs_le_one (by omega) hY U
  calc (∑ U : ScopeSet d (2 * r + 1),
        if encodeScope d r U ∈ S then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0)
      ≤ ∑ U : ScopeSet d (2 * r + 1), Real.sqrt (W U) * |g (encodeScope d r U)| := by
        refine Finset.sum_le_sum fun U _ => ?_
        split_ifs
        · calc Real.sqrt (W U) * g (encodeScope d r U) * Y U
              ≤ |Real.sqrt (W U) * g (encodeScope d r U) * Y U| := le_abs_self _
            _ = Real.sqrt (W U) * |g (encodeScope d r U)| * |Y U| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            _ ≤ Real.sqrt (W U) * |g (encodeScope d r U)| * 1 :=
                mul_le_mul_of_nonneg_left (hY1 U) (by positivity)
            _ = Real.sqrt (W U) * |g (encodeScope d r U)| := mul_one _
        · positivity
    _ ≤ ∑ U : ScopeSet d (2 * r + 1), Real.sqrt (W U) * ∑ e : EncTriple d r, |g e| := by
        refine Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun e _ => abs_nonneg (g e)) (Finset.mem_univ _))
          (Real.sqrt_nonneg _)
    _ = (∑ U : ScopeSet d (2 * r + 1), Real.sqrt (W U)) * ∑ e : EncTriple d r, |g e| :=
        (Finset.sum_mul _ _ _).symm

/-- Subadditivity of `sosSupOn` across the 3-way partition `E = E_{P_AB} ⊔ E_{P_AC} ⊔ E'`. -/
lemma sosSupOn_partition_le {d r : ℕ} (hr : 1 ≤ r) (W : ScopeSet d (2 * r + 1) → ℝ)
    (g : EncTriple d r → ℝ) :
    sosSupOn Finset.univ W g ≤
      sosSupOn (peelSetAB W) W g + sosSupOn (peelSetAC W) W g + sosSupOn (remSet W) W g := by
  classical
  refine sosSupOn_le Finset.univ W g fun Y hY => ?_
  have hsplit : (∑ U : ScopeSet d (2 * r + 1),
      if encodeScope d r U ∈ (Finset.univ : Finset (EncTriple d r))
      then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0) =
    (∑ U : ScopeSet d (2 * r + 1),
      if encodeScope d r U ∈ peelSetAB W then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0) +
    (∑ U : ScopeSet d (2 * r + 1),
      if encodeScope d r U ∈ peelSetAC W then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0) +
    (∑ U : ScopeSet d (2 * r + 1),
      if encodeScope d r U ∈ remSet W then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp only [Finset.mem_univ, ↓reduceIte, peelSetAB, peelSetAC, remSet, Finset.mem_filter, true_and]
    by_cases h1 : ((encodeScope d r U).1, (encodeScope d r U).2.1) ∈ heavyAB W <;>
    by_cases h2 : ((encodeScope d r U).1, (encodeScope d r U).2.2) ∈ heavyAC W <;>
    simp [h1, h2]
  rw [hsplit]
  have h1 := le_sosSupOn hr (peelSetAB W) W g hY
  have h2 := le_sosSupOn hr (peelSetAC W) W g hY
  have h3 := le_sosSupOn hr (remSet W) W g hY
  linarith

/-- Numeric helper: `2 * 1.783 * √(Real.log 2) < 3`. -/
lemma two_mul_KG_sqrt_log_two_lt_three {K_G : ℝ} (hK0 : 0 ≤ K_G) (hK : K_G < 1.783) :
    2 * K_G * Real.sqrt (Real.log 2) < 3 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsq : (2 * K_G * Real.sqrt (Real.log 2)) ^ 2 < 3 ^ 2 := by
    calc (2 * K_G * Real.sqrt (Real.log 2)) ^ 2
        = 4 * K_G ^ 2 * (Real.sqrt (Real.log 2)) ^ 2 := by ring
      _ = 4 * K_G ^ 2 * Real.log 2 := by rw [Real.sq_sqrt hlog2_pos.le]
      _ < 4 * (1.783 : ℝ) ^ 2 * 0.6931471808 := by
          have hKsq : K_G ^ 2 < (1.783 : ℝ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg K_G]
      _ < 3 ^ 2 := by norm_num
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK0) (Real.sqrt_nonneg (Real.log 2))]

/-- **Step 2a (Heavy `(A, B)` Pair Peel via Grothendieck's Inequality)**:
`𝔼[sosSupOn (peelSetAB W) W g] < 3 * d^(1/4) * √h`. -/
theorem peelAB_expectation_bound {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) (hG : GrothendieckBound) :
    ∫ g : EncTriple d r → ℝ, sosSupOn (peelSetAB W) W g ∂(stdGaussianMeasure (EncTriple d r)) <
      3 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r) := by
  classical
  have hh_pos : (0 : ℝ) < hCard d r := Nat.cast_pos.mpr (by have := (hCard_bounds hd hr).1; omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  by_cases hempty : (heavyAB W).card = 0
  · have hzero : ∀ g, sosSupOn (peelSetAB W) W g = 0 := by
      intro g
      refine le_antisymm (sosSupOn_le _ _ _ fun Y _ => ?_) (sosSupOn_nonneg hr _ _ _)
      have : ∀ U, encodeScope d r U ∉ peelSetAB W := by
        intro U hU
        simp only [peelSetAB, Finset.mem_filter, Finset.mem_univ, true_and] at hU
        rw [Finset.card_eq_zero.mp hempty] at hU
        exact Finset.notMem_empty _ hU
      simp [this]
    simp only [hzero, integral_zero]
    positivity
  · rcases hG.exists_const with ⟨K_G, hK0, hKlt, hGbound⟩
    let ι₁ := {p : Fin d × HalfScope d r // p ∈ heavyAB W}
    let ι₂ := HalfScope d r
    let N := MomentIdx d (2 * r)
    -- Sign-pair index type `ι_sign = (ι₁ → Bool) × (ι₂ → Bool)`
    let Ssign : Finset ((ι₁ → Bool) × (ι₂ → Bool)) := Finset.univ
    have hSsign : Ssign.Nonempty := ⟨(fun _ => true, fun _ => true), Finset.mem_univ _⟩
    let coeff : ((ι₁ → Bool) × (ι₂ → Bool)) → EncTriple d r → ℝ := fun xz e =>
      if h : (e.1, e.2.1) ∈ heavyAB W then
        Real.sqrt (extWeight W e) *
          (if xz.1 ⟨(e.1, e.2.1), h⟩ then (1 : ℝ) else -1) *
          (if xz.2 e.2.2 then (1 : ℝ) else -1)
      else 0
    -- Pointwise Grothendieck bound: `sosSupOn (peelSetAB W) W g ≤ K_G * max_{x,z} ∑_e coeff(x,z,e) g_e`
    have hpoint : ∀ g : EncTriple d r → ℝ,
        sosSupOn (peelSetAB W) W g ≤
          K_G * Ssign.sup' hSsign (fun xz => ∑ e : EncTriple d r, coeff xz e * g e) := by
      intro g
      refine sosSupOn_le _ _ _ fun Y hY => ?_
      rcases hY with ⟨M, hM, hM0, hMsym, hMmatch⟩
      obtain ⟨B, hB⟩ := posSemidef_gram_factorization hM
      -- Build the `ι₁ × ι₂` matrix `A`
      let A : ι₁ → ι₂ → ℝ := fun p c => Real.sqrt (extWeight W (p.1.1, p.1.2, c)) * g (p.1.1, p.1.2, c)
      -- Gram vectors `u_p` (from row `{a} ∪ b`) and `v_c` (from row `c`)
      let idxAB : ι₁ → N := fun p =>
        ⟨insert p.1.1 p.1.2.1, by
          calc (insert p.1.1 p.1.2.1).card ≤ p.1.2.1.card + 1 := Finset.card_insert_le _ _
            _ ≤ r + 1 := Nat.add_le_add_right p.1.2.2 1
            _ ≤ 2 * r := by omega⟩
      let idxC : ι₂ → N := fun c => ⟨c.1, c.2.trans (by omega)⟩
      let u : ι₁ → N → ℝ := fun p k => B (idxAB p) k
      let v : ι₂ → N → ℝ := fun c k => B (idxC c) k
      have hu : ∀ p : ι₁, ∑ k : N, (u p k) ^ 2 = 1 := fun p => by
        have := (hB (idxAB p) (idxAB p)).symm.trans (moment_diag_eq_one hM0 hMsym (idxAB p))
        simpa [u, sq] using this
      have hv : ∀ c : ι₂, ∑ k : N, (v c k) ^ 2 = 1 := fun c => by
        have := (hB (idxC c) (idxC c)).symm.trans (moment_diag_eq_one hM0 hMsym (idxC c))
        simpa [v, sq] using this
      -- Rewrite LHS as `∑ p : ι₁, ∑ c : ι₂, A p c * ⟨u p, v c⟩`
      have hlhs : (∑ U : ScopeSet d (2 * r + 1),
            if encodeScope d r U ∈ peelSetAB W
            then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0) =
          ∑ p : ι₁, ∑ c : ι₂, A p c * (∑ k : N, u p k * v c k) := by
        -- Pull sum over `EncTriple d r`
        have hE : (∑ U : ScopeSet d (2 * r + 1),
            if encodeScope d r U ∈ peelSetAB W
            then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0) =
          ∑ e : EncTriple d r,
            if h : (e.1, e.2.1) ∈ heavyAB W then
              A ⟨(e.1, e.2.1), h⟩ e.2.2 * (∑ k : N, u ⟨(e.1, e.2.1), h⟩ k * v e.2.2 k)
            else 0 := by
          have hsub : (∑ e : EncTriple d r,
                if h : (e.1, e.2.1) ∈ heavyAB W then
                  A ⟨(e.1, e.2.1), h⟩ e.2.2 * (∑ k : N, u ⟨(e.1, e.2.1), h⟩ k * v e.2.2 k)
                else 0) =
              ∑ e ∈ Finset.univ.image (encodeScope d r),
                if h : (e.1, e.2.1) ∈ heavyAB W then
                  A ⟨(e.1, e.2.1), h⟩ e.2.2 * (∑ k : N, u ⟨(e.1, e.2.1), h⟩ k * v e.2.2 k)
                else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
            split_ifs with h
            · have hnot : ¬ ∃ U, encodeScope d r U = e := by
                rintro ⟨U, rfl⟩; exact he (Finset.mem_image_of_mem _ (Finset.mem_univ U))
              simp [A, extWeight_of_not_mem_range W hnot]
            · rfl
          rw [hsub, Finset.sum_image (fun U₁ _ U₂ _ h => encodeScope_injective d r h)]
          refine Finset.sum_congr rfl fun U _ => ?_
          simp only [peelSetAB, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h
          · simp only [A]
            have heta : ((encodeScope d r U).1, (encodeScope d r U).2.1, (encodeScope d r U).2.2) =
                encodeScope d r U := rfl
            rw [heta, extWeight_encodeScope]
            congr 1
            have hgram : ∑ k : N, u ⟨((encodeScope d r U).1, (encodeScope d r U).2.1), h⟩ k *
                v (encodeScope d r U).2.2 k =
                M (idxAB ⟨((encodeScope d r U).1, (encodeScope d r U).2.1), h⟩)
                  (idxC (encodeScope d r U).2.2) := (hB _ _).symm
            rw [hgram]
            exact hMmatch U _ _ (encodeScope_symmDiff d r U).2.1
          · rfl
        rw [hE]
        -- Reindex `∑ e : EncTriple d r` into `∑ p : ι₁, ∑ c : ι₂`
        have hreindex : (∑ e : EncTriple d r,
            if h : (e.1, e.2.1) ∈ heavyAB W then
              A ⟨(e.1, e.2.1), h⟩ e.2.2 * (∑ k : N, u ⟨(e.1, e.2.1), h⟩ k * v e.2.2 k)
            else 0) =
          ∑ p : Fin d × HalfScope d r, ∑ c : ι₂,
            if h : p ∈ heavyAB W then A ⟨p, h⟩ c * (∑ k : N, u ⟨p, h⟩ k * v c k) else 0 := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type]
        rw [hreindex]
        calc ∑ p : Fin d × HalfScope d r, ∑ c : ι₂,
              (if h : p ∈ heavyAB W then A ⟨p, h⟩ c * (∑ k : N, u ⟨p, h⟩ k * v c k) else 0)
            = ∑ p : Fin d × HalfScope d r,
                (if h : p ∈ heavyAB W then ∑ c : ι₂, A ⟨p, h⟩ c * (∑ k : N, u ⟨p, h⟩ k * v c k) else 0) := by
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
          _ = ∑ p ∈ heavyAB W,
                (if h : p ∈ heavyAB W then ∑ c : ι₂, A ⟨p, h⟩ c * (∑ k : N, u ⟨p, h⟩ k * v c k) else 0) := by
              symm
              exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by simp [hp]
          _ = ∑ p : ι₁, ∑ c : ι₂, A p c * (∑ k : N, u p k * v c k) := by
              rw [← Finset.sum_attach (heavyAB W)]
              refine Finset.sum_congr rfl fun p _ => by simp [p.2]
      rw [hlhs]
      obtain ⟨x, z, hxz⟩ := hGbound A u v hu hv
      refine hxz.trans (mul_le_mul_of_nonneg_left ?_ hK0)
      have hrhs_eq : ∑ p : ι₁, ∑ c : ι₂,
            A p c * (if x p then (1 : ℝ) else -1) * (if z c then (1 : ℝ) else -1) =
          ∑ e : EncTriple d r, coeff (x, z) e * g e := by
        symm
        calc ∑ e : EncTriple d r, coeff (x, z) e * g e
            = ∑ p : Fin d × HalfScope d r, ∑ c : ι₂,
                if h : p ∈ heavyAB W then
                  A ⟨p, h⟩ c * (if x ⟨p, h⟩ then (1 : ℝ) else -1) * (if z c then (1 : ℝ) else -1)
                else 0 := by
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
              simp only [coeff, A]
              split_ifs <;> ring
          _ = ∑ p : Fin d × HalfScope d r,
                (if h : p ∈ heavyAB W then
                  ∑ c : ι₂, A ⟨p, h⟩ c * (if x ⟨p, h⟩ then (1 : ℝ) else -1) * (if z c then (1 : ℝ) else -1)
                else 0) := by
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
          _ = ∑ p : ι₁, ∑ c : ι₂,
                A p c * (if x p then (1 : ℝ) else -1) * (if z c then (1 : ℝ) else -1) := by
              have hsub : (∑ p : Fin d × HalfScope d r,
                if h : p ∈ heavyAB W then
                  ∑ c : ι₂, A ⟨p, h⟩ c * (if x ⟨p, h⟩ then (1 : ℝ) else -1) * (if z c then (1 : ℝ) else -1)
                else 0) =
                ∑ p ∈ heavyAB W,
                  if h : p ∈ heavyAB W then
                    ∑ c : ι₂, A ⟨p, h⟩ c * (if x ⟨p, h⟩ then (1 : ℝ) else -1) * (if z c then (1 : ℝ) else -1)
                  else 0 := by
                symm; exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by simp [hp]
              rw [hsub, ← Finset.sum_attach (heavyAB W)]
              refine Finset.sum_congr rfl fun p _ => by simp [p.2]
      rw [hrhs_eq]
      exact Finset.le_sup' (f := fun xz => ∑ e : EncTriple d r, coeff xz e * g e) (Finset.mem_univ (x, z))
    -- Variance bound for each sign pair: `∑ e, coeff(xz, e)^2 ≤ 1`
    have hvar : ∀ xz ∈ Ssign, ∑ e : EncTriple d r, (coeff xz e) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      intro xz _
      rw [one_pow, ← sum_extWeight_eq_one hW]
      refine Finset.sum_le_sum fun e _ => ?_
      dsimp only [coeff]
      by_cases h : (e.1, e.2.1) ∈ heavyAB W
      · simp only [h, ↓reduceDIte]
        have hs1 : (if xz.1 ⟨(e.1, e.2.1), h⟩ then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        have hs2 : (if xz.2 e.2.2 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        have heq : (Real.sqrt (extWeight W e) *
                (if xz.1 ⟨(e.1, e.2.1), h⟩ then (1 : ℝ) else -1) *
                (if xz.2 e.2.2 then (1 : ℝ) else -1)) ^ 2 = extWeight W e := by
          calc (Real.sqrt (extWeight W e) *
                  (if xz.1 ⟨(e.1, e.2.1), h⟩ then (1 : ℝ) else -1) *
                  (if xz.2 e.2.2 then (1 : ℝ) else -1)) ^ 2
              = (Real.sqrt (extWeight W e)) ^ 2 *
                  (if xz.1 ⟨(e.1, e.2.1), h⟩ then (1 : ℝ) else -1) ^ 2 *
                  (if xz.2 e.2.2 then (1 : ℝ) else -1) ^ 2 := by ring
            _ = extWeight W e := by rw [Real.sq_sqrt (extWeight_nonneg hW e), hs1, hs2]; ring
        exact heq.le
      · simp only [h, ↓reduceDIte, zero_pow (by norm_num : 2 ≠ 0)]
        exact extWeight_nonneg hW e
    -- Integrate pointwise bound and apply `gaussian_max_bound`
    have hsup_cont : Continuous (fun g : EncTriple d r → ℝ =>
        Ssign.sup' hSsign (fun xz => ∑ e : EncTriple d r, coeff xz e * g e)) :=
      continuous_finset_sup' (X := EncTriple d r → ℝ) Ssign hSsign
        (fun xz g => ∑ e : EncTriple d r, coeff xz e * g e) fun _ _ => by fun_prop
    have hsup_int : Integrable (fun g : EncTriple d r → ℝ =>
        K_G * Ssign.sup' hSsign (fun xz => ∑ e : EncTriple d r, coeff xz e * g e))
        (stdGaussianMeasure (EncTriple d r)) := by
      refine (integrable_of_linear_growth_stdGaussian hsup_cont
        (C := ∑ xz ∈ Ssign, ∑ e : EncTriple d r, |coeff xz e|) (D := 0) fun g => ?_).const_mul K_G
      rw [Real.norm_eq_abs, add_zero]
      have habs : ∀ xz ∈ Ssign, |∑ e : EncTriple d r, coeff xz e * g e| ≤
          (∑ xz' ∈ Ssign, ∑ e : EncTriple d r, |coeff xz' e|) * ∑ e : EncTriple d r, |g e| := by
        intro xz hxz
        calc |∑ e : EncTriple d r, coeff xz e * g e|
            ≤ ∑ e : EncTriple d r, |coeff xz e * g e| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ e : EncTriple d r, |coeff xz e| * |g e| := by simp_rw [abs_mul]
          _ ≤ ∑ e : EncTriple d r, (∑ e' : EncTriple d r, |coeff xz e'|) * |g e| :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun j _ => abs_nonneg (coeff xz j)) (Finset.mem_univ e)) (abs_nonneg _)
          _ = (∑ e' : EncTriple d r, |coeff xz e'|) * ∑ e : EncTriple d r, |g e| := (Finset.mul_sum _ _ _).symm
          _ ≤ (∑ xz' ∈ Ssign, ∑ e' : EncTriple d r, |coeff xz' e'|) * ∑ e : EncTriple d r, |g e| :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun xz' => ∑ j : EncTriple d r, |coeff xz' j|)
                (fun xz' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hxz)
              (Finset.sum_nonneg fun e _ => abs_nonneg _)
      exact abs_le.mpr ⟨by
        rcases hSsign with ⟨xz₀, hxz₀⟩
        calc -((∑ xz' ∈ Ssign, ∑ e : EncTriple d r, |coeff xz' e|) * ∑ e : EncTriple d r, |g e|)
            ≤ -|∑ e : EncTriple d r, coeff xz₀ e * g e| := neg_le_neg (habs xz₀ hxz₀)
          _ ≤ ∑ e : EncTriple d r, coeff xz₀ e * g e := neg_abs_le _
          _ ≤ _ := Finset.le_sup' (f := fun xz => ∑ e : EncTriple d r, coeff xz e * g e) hxz₀,
        Finset.sup'_le hSsign _ fun xz hxz => (le_abs_self _).trans (habs xz hxz)⟩
    have hint : ∫ g : EncTriple d r → ℝ, sosSupOn (peelSetAB W) W g
        ∂(stdGaussianMeasure (EncTriple d r)) ≤
        K_G * Real.sqrt (2 * Real.log Ssign.card) := by
      calc ∫ g, sosSupOn (peelSetAB W) W g ∂(stdGaussianMeasure (EncTriple d r))
          ≤ ∫ g, K_G * Ssign.sup' hSsign (fun xz => ∑ e, coeff xz e * g e)
              ∂(stdGaussianMeasure (EncTriple d r)) :=
            integral_mono (integrable_sosSupOn hr _ _) hsup_int hpoint
        _ = K_G * ∫ g, Ssign.sup' hSsign (fun xz => ∑ e, coeff xz e * g e)
              ∂(stdGaussianMeasure (EncTriple d r)) := integral_const_mul _ _
        _ ≤ K_G * (1 * Real.sqrt (2 * Real.log Ssign.card)) :=
            mul_le_mul_of_nonneg_left (gaussian_max_bound Ssign hSsign coeff zero_le_one hvar) hK0
        _ = K_G * Real.sqrt (2 * Real.log Ssign.card) := by ring
    -- Cardinality bound: `Ssign.card = 2^(|P_AB| + h)` and `|P_AB| + h < 2 * h * √d`
    have hcard_eq : (Ssign.card : ℝ) = (2 : ℝ) ^ ((heavyAB W).card + hCard d r) := by
      have hc : Ssign.card = 2 ^ ((heavyAB W).card + hCard d r) := by
        simp only [Ssign, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
          ι₁, ι₂, Fintype.card_coe, hCard, pow_add]
      exact_mod_cast hc
    have hlog_card : Real.log Ssign.card < (2 * (hCard d r : ℝ) * Real.sqrt d) * Real.log 2 := by
      rw [hcard_eq, Real.log_pow]
      have hsqrt_gt1 : (1 : ℝ) < Real.sqrt d := by
        rw [Real.lt_sqrt (by norm_num)]
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hP : ((heavyAB W).card : ℝ) < (hCard d r : ℝ) * Real.sqrt d := card_heavyAB_lt hd hr hW
      have hsum_lt : (((heavyAB W).card + hCard d r : ℕ) : ℝ) < 2 * (hCard d r : ℝ) * Real.sqrt d := by
        push_cast
        nlinarith
      exact mul_lt_mul_of_pos_right hsum_lt (Real.log_pos (by norm_num))
    -- Simplify `K_G * √(2 * 2 h √d * log 2) = (2 K_G √(log 2)) * d^(1/4) * √h < 3 d^(1/4) √h`
    have hd14 : Real.sqrt (Real.sqrt d) = (d : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]
      norm_num
    have hsqrt_bound : Real.sqrt (2 * Real.log Ssign.card) ≤
        2 * Real.sqrt (Real.log 2) * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r) := by
      have hle : 2 * Real.log Ssign.card ≤ 4 * Real.log 2 * (Real.sqrt d * (hCard d r : ℝ)) := by
        linarith
      calc Real.sqrt (2 * Real.log Ssign.card)
          ≤ Real.sqrt (4 * Real.log 2 * (Real.sqrt d * (hCard d r : ℝ))) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt 4 * Real.sqrt (Real.log 2) * (Real.sqrt (Real.sqrt d) * Real.sqrt (hCard d r)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              Real.sqrt_mul (Real.sqrt_nonneg _)]
        _ = 2 * Real.sqrt (Real.log 2) * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r) := by
            have h4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h4, hd14]; ring
    have hconst : 2 * K_G * Real.sqrt (Real.log 2) < 3 := two_mul_KG_sqrt_log_two_lt_three hK0 hKlt
    have hfac_pos : 0 < (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r) := by positivity
    calc ∫ g, sosSupOn (peelSetAB W) W g ∂(stdGaussianMeasure (EncTriple d r))
        ≤ K_G * Real.sqrt (2 * Real.log Ssign.card) := hint
      _ ≤ K_G * (2 * Real.sqrt (Real.log 2) * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r)) :=
          mul_le_mul_of_nonneg_left hsqrt_bound hK0
      _ = (2 * K_G * Real.sqrt (Real.log 2)) * ((d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r)) := by ring
      _ < 3 * ((d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r)) :=
          mul_lt_mul_of_pos_right hconst hfac_pos
      _ = 3 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r) := by ring

/-- **Step 2b (Heavy `(A, C)` Pair Peel via Grothendieck's Inequality)**:
`𝔼[sosSupOn (peelSetAC W) W g] < 3 * d^(1/4) * √h`. -/
theorem peelAC_expectation_bound {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) (hG : GrothendieckBound) :
    ∫ g : EncTriple d r → ℝ, sosSupOn (peelSetAC W) W g ∂(stdGaussianMeasure (EncTriple d r)) <
      3 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r) := by
  classical
  have hh_pos : (0 : ℝ) < hCard d r := Nat.cast_pos.mpr (by have := (hCard_bounds hd hr).1; omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  by_cases hempty : (heavyAC W).card = 0
  · have hzero : ∀ g, sosSupOn (peelSetAC W) W g = 0 := by
      intro g
      refine le_antisymm (sosSupOn_le _ _ _ fun Y _ => ?_) (sosSupOn_nonneg hr _ _ _)
      have : ∀ U, encodeScope d r U ∉ peelSetAC W := by
        intro U hU
        simp only [peelSetAC, Finset.mem_filter, Finset.mem_univ, true_and] at hU
        have h2 := hU.2
        rw [Finset.card_eq_zero.mp hempty] at h2
        exact Finset.notMem_empty _ h2
      simp [this]
    simp only [hzero, integral_zero]
    positivity
  · rcases hG.exists_const with ⟨K_G, hK0, hKlt, hGbound⟩
    let ι₁ := {p : Fin d × HalfScope d r // p ∈ heavyAC W}
    let ι₂ := HalfScope d r
    let N := MomentIdx d (2 * r)
    let Ssign : Finset ((ι₁ → Bool) × (ι₂ → Bool)) := Finset.univ
    have hSsign : Ssign.Nonempty := ⟨(fun _ => true, fun _ => true), Finset.mem_univ _⟩
    let coeff : ((ι₁ → Bool) × (ι₂ → Bool)) → EncTriple d r → ℝ := fun xz e =>
      if h : (e.1, e.2.1) ∉ heavyAB W ∧ (e.1, e.2.2) ∈ heavyAC W then
        Real.sqrt (extWeight W e) *
          (if xz.1 ⟨(e.1, e.2.2), h.2⟩ then (1 : ℝ) else -1) *
          (if xz.2 e.2.1 then (1 : ℝ) else -1)
      else 0
    have hpoint : ∀ g : EncTriple d r → ℝ,
        sosSupOn (peelSetAC W) W g ≤
          K_G * Ssign.sup' hSsign (fun xz => ∑ e : EncTriple d r, coeff xz e * g e) := by
      intro g
      refine sosSupOn_le _ _ _ fun Y hY => ?_
      rcases hY with ⟨M, hM, hM0, hMsym, hMmatch⟩
      obtain ⟨B, hB⟩ := posSemidef_gram_factorization hM
      let A : ι₁ → ι₂ → ℝ := fun p b =>
        if (p.1.1, b) ∉ heavyAB W then Real.sqrt (extWeight W (p.1.1, b, p.1.2)) * g (p.1.1, b, p.1.2) else 0
      let idxAC : ι₁ → N := fun p =>
        ⟨insert p.1.1 p.1.2.1, by
          calc (insert p.1.1 p.1.2.1).card ≤ p.1.2.1.card + 1 := Finset.card_insert_le _ _
            _ ≤ r + 1 := Nat.add_le_add_right p.1.2.2 1
            _ ≤ 2 * r := by omega⟩
      let idxB : ι₂ → N := fun b => ⟨b.1, b.2.trans (by omega)⟩
      let u : ι₁ → N → ℝ := fun p k => B (idxAC p) k
      let v : ι₂ → N → ℝ := fun b k => B (idxB b) k
      have hu : ∀ p : ι₁, ∑ k : N, (u p k) ^ 2 = 1 := fun p => by
        have := (hB (idxAC p) (idxAC p)).symm.trans (moment_diag_eq_one hM0 hMsym (idxAC p))
        simpa [u, sq] using this
      have hv : ∀ b : ι₂, ∑ k : N, (v b k) ^ 2 = 1 := fun b => by
        have := (hB (idxB b) (idxB b)).symm.trans (moment_diag_eq_one hM0 hMsym (idxB b))
        simpa [v, sq] using this
      have hlhs : (∑ U : ScopeSet d (2 * r + 1),
            if encodeScope d r U ∈ peelSetAC W
            then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0) =
          ∑ p : ι₁, ∑ b : ι₂, A p b * (∑ k : N, u p k * v b k) := by
        have hE : (∑ U : ScopeSet d (2 * r + 1),
            if encodeScope d r U ∈ peelSetAC W
            then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0) =
          ∑ e : EncTriple d r,
            if h : (e.1, e.2.1) ∉ heavyAB W ∧ (e.1, e.2.2) ∈ heavyAC W then
              A ⟨(e.1, e.2.2), h.2⟩ e.2.1 * (∑ k : N, u ⟨(e.1, e.2.2), h.2⟩ k * v e.2.1 k)
            else 0 := by
          have hsub : (∑ e : EncTriple d r,
                if h : (e.1, e.2.1) ∉ heavyAB W ∧ (e.1, e.2.2) ∈ heavyAC W then
                  A ⟨(e.1, e.2.2), h.2⟩ e.2.1 * (∑ k : N, u ⟨(e.1, e.2.2), h.2⟩ k * v e.2.1 k)
                else 0) =
              ∑ e ∈ Finset.univ.image (encodeScope d r),
                if h : (e.1, e.2.1) ∉ heavyAB W ∧ (e.1, e.2.2) ∈ heavyAC W then
                  A ⟨(e.1, e.2.2), h.2⟩ e.2.1 * (∑ k : N, u ⟨(e.1, e.2.2), h.2⟩ k * v e.2.1 k)
                else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
            split_ifs with h
            · have hnot : ¬ ∃ U, encodeScope d r U = e := by
                rintro ⟨U, rfl⟩; exact he (Finset.mem_image_of_mem _ (Finset.mem_univ U))
              simp [A, h.1, extWeight_of_not_mem_range W hnot]
            · rfl
          rw [hsub, Finset.sum_image (fun U₁ _ U₂ _ h => encodeScope_injective d r h)]
          refine Finset.sum_congr rfl fun U _ => ?_
          simp only [peelSetAC, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h
          · simp only [A, h.1]
            have heta : ((encodeScope d r U).1, (encodeScope d r U).2.1, (encodeScope d r U).2.2) =
                encodeScope d r U := rfl
            rw [heta, extWeight_encodeScope]
            congr 1
            have hgram : ∑ k : N, u ⟨((encodeScope d r U).1, (encodeScope d r U).2.2), h.2⟩ k *
                v (encodeScope d r U).2.1 k =
                M (idxAC ⟨((encodeScope d r U).1, (encodeScope d r U).2.2), h.2⟩)
                  (idxB (encodeScope d r U).2.1) := (hB _ _).symm
            rw [hgram]
            exact hMmatch U _ _ (encodeScope_symmDiff d r U).2.2
          · rfl
        rw [hE]
        have hreindex : (∑ e : EncTriple d r,
            if h : (e.1, e.2.1) ∉ heavyAB W ∧ (e.1, e.2.2) ∈ heavyAC W then
              A ⟨(e.1, e.2.2), h.2⟩ e.2.1 * (∑ k : N, u ⟨(e.1, e.2.2), h.2⟩ k * v e.2.1 k)
            else 0) =
          ∑ p : Fin d × HalfScope d r, ∑ b : ι₂,
            if h : p ∈ heavyAC W then A ⟨p, h⟩ b * (∑ k : N, u ⟨p, h⟩ k * v b k) else 0 := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases h1 : (a, b) ∉ heavyAB W <;> by_cases h2 : (a, c) ∈ heavyAC W <;> simp [A, h1, h2]
        rw [hreindex]
        calc ∑ p : Fin d × HalfScope d r, ∑ b : ι₂,
              (if h : p ∈ heavyAC W then A ⟨p, h⟩ b * (∑ k : N, u ⟨p, h⟩ k * v b k) else 0)
            = ∑ p : Fin d × HalfScope d r,
                (if h : p ∈ heavyAC W then ∑ b : ι₂, A ⟨p, h⟩ b * (∑ k : N, u ⟨p, h⟩ k * v b k) else 0) := by
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
          _ = ∑ p ∈ heavyAC W,
                (if h : p ∈ heavyAC W then ∑ b : ι₂, A ⟨p, h⟩ b * (∑ k : N, u ⟨p, h⟩ k * v b k) else 0) := by
              symm; exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by simp [hp]
          _ = ∑ p : ι₁, ∑ b : ι₂, A p b * (∑ k : N, u p k * v b k) := by
              rw [← Finset.sum_attach (heavyAC W)]
              refine Finset.sum_congr rfl fun p _ => by simp [p.2]
      rw [hlhs]
      obtain ⟨x, z, hxz⟩ := hGbound A u v hu hv
      refine hxz.trans (mul_le_mul_of_nonneg_left ?_ hK0)
      have hrhs_eq : ∑ p : ι₁, ∑ b : ι₂,
            A p b * (if x p then (1 : ℝ) else -1) * (if z b then (1 : ℝ) else -1) =
          ∑ e : EncTriple d r, coeff (x, z) e * g e := by
        symm
        calc ∑ e : EncTriple d r, coeff (x, z) e * g e
            = ∑ p : Fin d × HalfScope d r, ∑ b : ι₂,
                if h : p ∈ heavyAC W then
                  A ⟨p, h⟩ b * (if x ⟨p, h⟩ then (1 : ℝ) else -1) * (if z b then (1 : ℝ) else -1)
                else 0 := by
              rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
              by_cases h1 : (a, b) ∈ heavyAB W <;> by_cases h2 : (a, c) ∈ heavyAC W
              · simp [coeff, A, h1, h2]
              · simp [coeff, h1, h2]
              · simp only [coeff, A, h1, h2, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte]; ring
              · simp [coeff, h1, h2]
          _ = ∑ p : Fin d × HalfScope d r,
                (if h : p ∈ heavyAC W then
                  ∑ b : ι₂, A ⟨p, h⟩ b * (if x ⟨p, h⟩ then (1 : ℝ) else -1) * (if z b then (1 : ℝ) else -1)
                else 0) := by
              refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
          _ = ∑ p : ι₁, ∑ b : ι₂,
                A p b * (if x p then (1 : ℝ) else -1) * (if z b then (1 : ℝ) else -1) := by
              have hsub : (∑ p : Fin d × HalfScope d r,
                if h : p ∈ heavyAC W then
                  ∑ b : ι₂, A ⟨p, h⟩ b * (if x ⟨p, h⟩ then (1 : ℝ) else -1) * (if z b then (1 : ℝ) else -1)
                else 0) =
                ∑ p ∈ heavyAC W,
                  if h : p ∈ heavyAC W then
                    ∑ b : ι₂, A ⟨p, h⟩ b * (if x ⟨p, h⟩ then (1 : ℝ) else -1) * (if z b then (1 : ℝ) else -1)
                  else 0 := by
                symm; exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by simp [hp]
              rw [hsub, ← Finset.sum_attach (heavyAC W)]
              refine Finset.sum_congr rfl fun p _ => by simp [p.2]
      rw [hrhs_eq]
      exact Finset.le_sup' (f := fun xz => ∑ e : EncTriple d r, coeff xz e * g e) (Finset.mem_univ (x, z))
    have hvar : ∀ xz ∈ Ssign, ∑ e : EncTriple d r, (coeff xz e) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      intro xz _
      rw [one_pow, ← sum_extWeight_eq_one hW]
      refine Finset.sum_le_sum fun e _ => ?_
      dsimp only [coeff]
      by_cases h : (e.1, e.2.1) ∉ heavyAB W ∧ (e.1, e.2.2) ∈ heavyAC W
      · simp only [h]
        have hs1 : (if xz.1 ⟨(e.1, e.2.2), h.2⟩ then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        have hs2 : (if xz.2 e.2.1 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        have heq : (Real.sqrt (extWeight W e) *
                (if xz.1 ⟨(e.1, e.2.2), h.2⟩ then (1 : ℝ) else -1) *
                (if xz.2 e.2.1 then (1 : ℝ) else -1)) ^ 2 = extWeight W e := by
          calc (Real.sqrt (extWeight W e) *
                  (if xz.1 ⟨(e.1, e.2.2), h.2⟩ then (1 : ℝ) else -1) *
                  (if xz.2 e.2.1 then (1 : ℝ) else -1)) ^ 2
              = (Real.sqrt (extWeight W e)) ^ 2 *
                  (if xz.1 ⟨(e.1, e.2.2), h.2⟩ then (1 : ℝ) else -1) ^ 2 *
                  (if xz.2 e.2.1 then (1 : ℝ) else -1) ^ 2 := by ring
            _ = extWeight W e := by rw [Real.sq_sqrt (extWeight_nonneg hW e), hs1, hs2]; ring
        exact heq.le
      · simp only [h, ↓reduceDIte, zero_pow (by norm_num : 2 ≠ 0)]
        exact extWeight_nonneg hW e
    have hsup_cont : Continuous (fun g : EncTriple d r → ℝ =>
        Ssign.sup' hSsign (fun xz => ∑ e : EncTriple d r, coeff xz e * g e)) :=
      continuous_finset_sup' (X := EncTriple d r → ℝ) Ssign hSsign
        (fun xz g => ∑ e : EncTriple d r, coeff xz e * g e) fun _ _ => by fun_prop
    have hsup_int : Integrable (fun g : EncTriple d r → ℝ =>
        K_G * Ssign.sup' hSsign (fun xz => ∑ e : EncTriple d r, coeff xz e * g e))
        (stdGaussianMeasure (EncTriple d r)) := by
      refine (integrable_of_linear_growth_stdGaussian hsup_cont
        (C := ∑ xz ∈ Ssign, ∑ e : EncTriple d r, |coeff xz e|) (D := 0) fun g => ?_).const_mul K_G
      rw [Real.norm_eq_abs, add_zero]
      have habs : ∀ xz ∈ Ssign, |∑ e : EncTriple d r, coeff xz e * g e| ≤
          (∑ xz' ∈ Ssign, ∑ e : EncTriple d r, |coeff xz' e|) * ∑ e : EncTriple d r, |g e| := by
        intro xz hxz
        calc |∑ e : EncTriple d r, coeff xz e * g e|
            ≤ ∑ e : EncTriple d r, |coeff xz e * g e| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ e : EncTriple d r, |coeff xz e| * |g e| := by simp_rw [abs_mul]
          _ ≤ ∑ e : EncTriple d r, (∑ e' : EncTriple d r, |coeff xz e'|) * |g e| :=
            Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun j _ => abs_nonneg (coeff xz j)) (Finset.mem_univ e)) (abs_nonneg _)
          _ = (∑ e' : EncTriple d r, |coeff xz e'|) * ∑ e : EncTriple d r, |g e| := (Finset.mul_sum _ _ _).symm
          _ ≤ (∑ xz' ∈ Ssign, ∑ e' : EncTriple d r, |coeff xz' e'|) * ∑ e : EncTriple d r, |g e| :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun xz' => ∑ j : EncTriple d r, |coeff xz' j|)
                (fun xz' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hxz)
              (Finset.sum_nonneg fun e _ => abs_nonneg _)
      exact abs_le.mpr ⟨by
        rcases hSsign with ⟨xz₀, hxz₀⟩
        calc -((∑ xz' ∈ Ssign, ∑ e : EncTriple d r, |coeff xz' e|) * ∑ e : EncTriple d r, |g e|)
            ≤ -|∑ e : EncTriple d r, coeff xz₀ e * g e| := neg_le_neg (habs xz₀ hxz₀)
          _ ≤ ∑ e : EncTriple d r, coeff xz₀ e * g e := neg_abs_le _
          _ ≤ _ := Finset.le_sup' (f := fun xz => ∑ e : EncTriple d r, coeff xz e * g e) hxz₀,
        Finset.sup'_le hSsign _ fun xz hxz => (le_abs_self _).trans (habs xz hxz)⟩
    have hint : ∫ g : EncTriple d r → ℝ, sosSupOn (peelSetAC W) W g
        ∂(stdGaussianMeasure (EncTriple d r)) ≤
        K_G * Real.sqrt (2 * Real.log Ssign.card) := by
      calc ∫ g, sosSupOn (peelSetAC W) W g ∂(stdGaussianMeasure (EncTriple d r))
          ≤ ∫ g, K_G * Ssign.sup' hSsign (fun xz => ∑ e, coeff xz e * g e)
              ∂(stdGaussianMeasure (EncTriple d r)) :=
            integral_mono (integrable_sosSupOn hr _ _) hsup_int hpoint
        _ = K_G * ∫ g, Ssign.sup' hSsign (fun xz => ∑ e, coeff xz e * g e)
              ∂(stdGaussianMeasure (EncTriple d r)) := integral_const_mul _ _
        _ ≤ K_G * (1 * Real.sqrt (2 * Real.log Ssign.card)) :=
            mul_le_mul_of_nonneg_left (gaussian_max_bound Ssign hSsign coeff zero_le_one hvar) hK0
        _ = K_G * Real.sqrt (2 * Real.log Ssign.card) := by ring
    have hcard_eq : (Ssign.card : ℝ) = (2 : ℝ) ^ ((heavyAC W).card + hCard d r) := by
      have hc : Ssign.card = 2 ^ ((heavyAC W).card + hCard d r) := by
        simp only [Ssign, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
          ι₁, ι₂, Fintype.card_coe, hCard, pow_add]
      exact_mod_cast hc
    have hlog_card : Real.log Ssign.card < (2 * (hCard d r : ℝ) * Real.sqrt d) * Real.log 2 := by
      rw [hcard_eq, Real.log_pow]
      have hsqrt_gt1 : (1 : ℝ) < Real.sqrt d := by
        rw [Real.lt_sqrt (by norm_num)]
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hP : ((heavyAC W).card : ℝ) < (hCard d r : ℝ) * Real.sqrt d := card_heavyAC_lt hd hr hW
      have hsum_lt : (((heavyAC W).card + hCard d r : ℕ) : ℝ) < 2 * (hCard d r : ℝ) * Real.sqrt d := by
        push_cast; nlinarith
      exact mul_lt_mul_of_pos_right hsum_lt (Real.log_pos (by norm_num))
    have hd14 : Real.sqrt (Real.sqrt d) = (d : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]; norm_num
    have hsqrt_bound : Real.sqrt (2 * Real.log Ssign.card) ≤
        2 * Real.sqrt (Real.log 2) * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r) := by
      have hle : 2 * Real.log Ssign.card ≤ 4 * Real.log 2 * (Real.sqrt d * (hCard d r : ℝ)) := by
        linarith
      calc Real.sqrt (2 * Real.log Ssign.card)
          ≤ Real.sqrt (4 * Real.log 2 * (Real.sqrt d * (hCard d r : ℝ))) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt 4 * Real.sqrt (Real.log 2) * (Real.sqrt (Real.sqrt d) * Real.sqrt (hCard d r)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
              Real.sqrt_mul (Real.sqrt_nonneg _)]
        _ = 2 * Real.sqrt (Real.log 2) * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r) := by
            have h4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h4, hd14]; ring
    have hconst : 2 * K_G * Real.sqrt (Real.log 2) < 3 := two_mul_KG_sqrt_log_two_lt_three hK0 hKlt
    have hfac_pos : 0 < (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r) := by positivity
    calc ∫ g, sosSupOn (peelSetAC W) W g ∂(stdGaussianMeasure (EncTriple d r))
        ≤ K_G * Real.sqrt (2 * Real.log Ssign.card) := hint
      _ ≤ K_G * (2 * Real.sqrt (Real.log 2) * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r)) :=
          mul_le_mul_of_nonneg_left hsqrt_bound hK0
      _ = (2 * K_G * Real.sqrt (Real.log 2)) * ((d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r)) := by ring
      _ < 3 * ((d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r)) :=
          mul_lt_mul_of_pos_right hconst hfac_pos
      _ = 3 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (hCard d r) := by ring

/-! #### Step 3: Regularized Weights, Weighted SoS Cauchy–Schwarz & Diagonal Preconditioning -/

/-- Regularized weights `W'_{abc} = W_{abc} 1[(a,b,c) ∈ E']`. -/
noncomputable def regWeight {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (e : EncTriple d r) : ℝ :=
  open Classical in
  if e ∈ remSet W then extWeight W e else 0

lemma regWeight_nonneg {d r : ℕ} {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    (e : EncTriple d r) : 0 ≤ regWeight W e := by
  classical
  unfold regWeight
  split_ifs
  · exact extWeight_nonneg hW e
  · exact le_rfl

/-- Regularity inequalities (Eq. (3) of `prob01_book.tex`):
`∑ W' ≤ 1`, `Δ'_AB(a,b) ≤ D`, and `Δ'_AC(a,c) ≤ D`. -/
theorem regWeight_regularity {d r : ℕ} {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    (∑ e : EncTriple d r, regWeight W e ≤ 1) ∧
    (∀ a b, margAB (regWeight W) a b ≤ peelThreshold d r) ∧
    (∀ a c, margAC (regWeight W) a c ≤ peelThreshold d r) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [← sum_extWeight_eq_one hW]
    refine Finset.sum_le_sum fun e _ => ?_
    unfold regWeight; split_ifs
    · exact le_rfl
    · exact extWeight_nonneg hW e
  · intro a b
    by_cases hab : (a, b) ∈ heavyAB W
    · have : margAB (regWeight W) a b = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [regWeight, remSet, hab]
      rw [this]
      unfold peelThreshold; positivity
    · have hle : margAB (regWeight W) a b ≤ margAB (extWeight W) a b :=
        Finset.sum_le_sum fun c _ => by
          unfold regWeight; split_ifs
          · exact le_rfl
          · exact extWeight_nonneg hW _
      simp only [heavyAB, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hab
      exact hle.trans hab
  · intro a c
    by_cases hac : (a, c) ∈ heavyAC W
    · have : margAC (regWeight W) a c = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [regWeight, remSet, hac]
      rw [this]
      unfold peelThreshold; positivity
    · have hle : margAC (regWeight W) a c ≤ margAC (extWeight W) a c :=
        Finset.sum_le_sum fun b _ => by
          unfold regWeight; split_ifs
          · exact le_rfl
          · exact extWeight_nonneg hW _
      simp only [heavyAC, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hac
      exact hle.trans hac

/-- Total residual weight `d_a = ∑_{b,c} W'_{abc}` and shifted weight `α_a = d_a + 1/d`. -/
noncomputable def sliceWeight {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (a : Fin d) : ℝ :=
  ∑ b : HalfScope d r, ∑ c : HalfScope d r, regWeight W (a, b, c)

noncomputable def shiftedAlpha {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (a : Fin d) : ℝ :=
  sliceWeight W a + 1 / (d : ℝ)

lemma sliceWeight_nonneg {d r : ℕ} {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) (a : Fin d) :
    0 ≤ sliceWeight W a :=
  Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => regWeight_nonneg hW (a, b, c)

lemma sum_sliceWeight_le_one {d r : ℕ} {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    ∑ a : Fin d, sliceWeight W a ≤ 1 := by
  have h1 := (regWeight_regularity hW).1
  simpa [sliceWeight, Fintype.sum_prod_type] using h1

lemma shiftedAlpha_bounds {d r : ℕ} (hd : 2 ≤ d) {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    (∀ a, sliceWeight W a ≤ shiftedAlpha W a) ∧
    (∀ a, 1 / (d : ℝ) ≤ shiftedAlpha W a) ∧
    (∀ a, 0 < shiftedAlpha W a) ∧
    (∑ a : Fin d, shiftedAlpha W a ≤ 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  refine ⟨fun a => by unfold shiftedAlpha; linarith [div_pos one_pos hd_pos],
    fun a => by unfold shiftedAlpha; linarith [sliceWeight_nonneg hW a],
    fun a => by unfold shiftedAlpha; linarith [sliceWeight_nonneg hW a, div_pos one_pos hd_pos], ?_⟩
  unfold shiftedAlpha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel hd_pos.ne']
  linarith [sum_sliceWeight_le_one hW]

/-- Bilinear Kronecker matrix `N(g, f) = ∑_a (1 / α_a) A_a(g) ⊗ A_a(f)` indexed by `ℬ² × ℬ²`. -/
noncomputable def Nmat {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (g f : EncTriple d r → ℝ) :
    Matrix (HalfScope d r × HalfScope d r) (HalfScope d r × HalfScope d r) ℝ :=
  fun p q =>
    ∑ a : Fin d,
      (1 / shiftedAlpha W a) *
        (Real.sqrt (regWeight W (a, p.1, q.1)) * g (a, p.1, q.1)) *
        (Real.sqrt (regWeight W (a, p.2, q.2)) * f (a, p.2, q.2))

/-- Exact expectation `𝔼[N(g, g)]`: nonzero only when `b = b'` and `c = c'`. -/
noncomputable def ENmat {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    Matrix (HalfScope d r × HalfScope d r) (HalfScope d r × HalfScope d r) ℝ :=
  fun p q =>
    if p.1 = p.2 ∧ q.1 = q.2 then ∑ a : Fin d, regWeight W (a, p.1, q.1) / shiftedAlpha W a else 0

/-- Exact entrywise expectation `𝔼_g[N(g, g)_{p,q}] = ENmat_{p,q}`. -/
theorem integral_Nmat_eq_ENmat {d r : ℕ} {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    (p q : HalfScope d r × HalfScope d r) :
    ∫ g : EncTriple d r → ℝ, Nmat W g g p q ∂(stdGaussianMeasure (EncTriple d r)) = ENmat W p q := by
  classical
  unfold Nmat ENmat
  have hint_a : ∀ a : Fin d, Integrable (fun g : EncTriple d r → ℝ =>
      (1 / shiftedAlpha W a) *
        (Real.sqrt (regWeight W (a, p.1, q.1)) * g (a, p.1, q.1)) *
        (Real.sqrt (regWeight W (a, p.2, q.2)) * g (a, p.2, q.2)))
      (stdGaussianMeasure (EncTriple d r)) := by
    intro a
    have hrew : (fun g : EncTriple d r → ℝ =>
        (1 / shiftedAlpha W a) *
          (Real.sqrt (regWeight W (a, p.1, q.1)) * g (a, p.1, q.1)) *
          (Real.sqrt (regWeight W (a, p.2, q.2)) * g (a, p.2, q.2))) =
        fun g => ((1 / shiftedAlpha W a) * Real.sqrt (regWeight W (a, p.1, q.1)) *
          Real.sqrt (regWeight W (a, p.2, q.2))) * (g (a, p.1, q.1) * g (a, p.2, q.2)) := by
      ext g; ring
    rw [hrew]
    exact (integrable_coord_mul_stdGaussian (a, p.1, q.1) (a, p.2, q.2)).const_mul _
  rw [integral_sum_finset Finset.univ fun a _ => hint_a a]
  by_cases hdiag : p.1 = p.2 ∧ q.1 = q.2
  · simp only [hdiag]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hrew : (fun g : EncTriple d r → ℝ =>
        (1 / shiftedAlpha W a) *
          (Real.sqrt (regWeight W (a, p.2, q.2)) * g (a, p.2, q.2)) *
          (Real.sqrt (regWeight W (a, p.2, q.2)) * g (a, p.2, q.2))) =
        fun g => (regWeight W (a, p.2, q.2) / shiftedAlpha W a) * (g (a, p.2, q.2) ^ 2) := by
      ext g
      have hsq : Real.sqrt (regWeight W (a, p.2, q.2)) * Real.sqrt (regWeight W (a, p.2, q.2)) =
          regWeight W (a, p.2, q.2) := Real.mul_self_sqrt (regWeight_nonneg hW _)
      calc (1 / shiftedAlpha W a) * (Real.sqrt (regWeight W (a, p.2, q.2)) * g (a, p.2, q.2)) *
              (Real.sqrt (regWeight W (a, p.2, q.2)) * g (a, p.2, q.2))
          = (1 / shiftedAlpha W a) *
              (Real.sqrt (regWeight W (a, p.2, q.2)) * Real.sqrt (regWeight W (a, p.2, q.2))) *
              (g (a, p.2, q.2) ^ 2) := by ring
        _ = (regWeight W (a, p.2, q.2) / shiftedAlpha W a) * (g (a, p.2, q.2) ^ 2) := by
            rw [hsq]; ring
    rw [hrew, integral_const_mul, integral_coord_sq_stdGaussian, mul_one]
  · simp only [hdiag, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : (a, p.1, q.1) ≠ (a, p.2, q.2) := by
      intro hEq
      apply hdiag
      exact ⟨congrArg (fun t : EncTriple d r => t.2.1) hEq, congrArg (fun t : EncTriple d r => t.2.2) hEq⟩
    have hrew : (fun g : EncTriple d r → ℝ =>
        (1 / shiftedAlpha W a) *
          (Real.sqrt (regWeight W (a, p.1, q.1)) * g (a, p.1, q.1)) *
          (Real.sqrt (regWeight W (a, p.2, q.2)) * g (a, p.2, q.2))) =
        fun g => ((1 / shiftedAlpha W a) * Real.sqrt (regWeight W (a, p.1, q.1)) *
          Real.sqrt (regWeight W (a, p.2, q.2))) * (g (a, p.1, q.1) * g (a, p.2, q.2)) := by
      ext g; ring
    rw [hrew, integral_const_mul, integral_coord_mul_stdGaussian, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]

/-- Helper: symmetric difference of two `HalfScope d r` elements lies in `MomentIdx d (2*r)`. -/
def symmDiffHalf {d r : ℕ} (b₁ b₂ : HalfScope d r) : MomentIdx d (2 * r) :=
  ⟨symmDiff b₁.1 b₂.1, by
    have hsub : symmDiff b₁.1 b₂.1 ⊆ b₁.1 ∪ b₂.1 := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rw [Finset.mem_union]
      exact hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    calc (symmDiff b₁.1 b₂.1).card ≤ (b₁.1 ∪ b₂.1).card := Finset.card_le_card hsub
      _ ≤ b₁.1.card + b₂.1.card := Finset.card_union_le _ _
      _ ≤ r + r := Nat.add_le_add b₁.2 b₂.2
      _ = 2 * r := by omega⟩

/-- **Weighted Degree-`4r` SoS Cauchy–Schwarz** (Eq. (4) of `prob01_book.tex`):
for any `Y ∈ 𝒦_{SoS, 4r}^{(k)}` witnessed by moment matrix `M`,
`(∑_{U : encode(U) ∈ E'} √(W_U) g_{encode(U)} Y_U)^2 ≤ 2 ∑_{p,q} N(g,g)_{p,q} M_{p.1 ∆ p.2, q.1 ∆ q.2}`. -/
theorem weighted_sos_cauchy_schwarz {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) (g : EncTriple d r → ℝ)
    {Y : ScopeSet d (2 * r + 1) → ℝ}
    {M : Matrix (MomentIdx d (2 * r)) (MomentIdx d (2 * r)) ℝ}
    (hM : M.PosSemidef) (hM0 : M ⟨∅, by simp⟩ ⟨∅, by simp⟩ = 1)
    (hMsym : ∀ I J I' J' : MomentIdx d (2 * r), symmDiff I.1 J.1 = symmDiff I'.1 J'.1 → M I J = M I' J')
    (hMmatch : ∀ (U : ScopeSet d (2 * r + 1)) (I J : MomentIdx d (2 * r)), symmDiff I.1 J.1 = U.1 → Y U = M I J) :
    (∑ U : ScopeSet d (2 * r + 1),
      if encodeScope d r U ∈ remSet W then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0) ^ 2 ≤
      2 * ∑ p : HalfScope d r × HalfScope d r, ∑ q : HalfScope d r × HalfScope d r,
        Nmat W g g p q * M (symmDiffHalf p.1 p.2) (symmDiffHalf q.1 q.2) := by
  classical
  have hα := shiftedAlpha_bounds hd hW
  let A₀ : ℝ := ∑ a : Fin d, shiftedAlpha W a
  have hA₀_pos : 0 < A₀ := by
    let a0 : Fin d := ⟨0, by omega⟩
    exact lt_of_lt_of_le (hα.2.2.1 a0)
      (Finset.single_le_sum (fun a _ => (hα.2.2.1 a).le) (Finset.mem_univ a0))
  let B₀ : ℝ := ∑ U : ScopeSet d (2 * r + 1),
    if encodeScope d r U ∈ remSet W then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0
  let C₀ : ℝ := ∑ p : HalfScope d r × HalfScope d r, ∑ q : HalfScope d r × HalfScope d r,
    Nmat W g g p q * M (symmDiffHalf p.1 p.2) (symmDiffHalf q.1 q.2)
  -- For any `t : ℝ`, show `0 ≤ A₀ * t^2 - 2 * B₀ * t + C₀` by summing `w_a(t)ᵀ M w_a(t) ≥ 0` over `a`
  have hquad : ∀ t : ℝ, 0 ≤ A₀ * t ^ 2 - 2 * B₀ * t + C₀ := by
    intro t
    let idxA : Fin d → MomentIdx d (2 * r) := fun a => ⟨{a}, by simp; omega⟩
    let qfun : Fin d → MomentIdx d (2 * r) → ℝ := fun a I =>
      ∑ b : HalfScope d r, ∑ c : HalfScope d r,
        if symmDiffHalf b c = I then Real.sqrt (regWeight W (a, b, c)) * g (a, b, c) else 0
    -- Define vector `w_a : MomentIdx d (2*r) →₀ ℝ` directly via `Finsupp.equivFunOnFinite.symm`
    let w : Fin d → MomentIdx d (2 * r) →₀ ℝ := fun a =>
      Finsupp.equivFunOnFinite.symm fun I =>
        (if idxA a = I then t * Real.sqrt (shiftedAlpha W a) else 0) -
        (1 / Real.sqrt (shiftedAlpha W a)) * qfun a I
    have hnonneg : 0 ≤ ∑ a : Fin d,
        (w a).sum (fun I xI => (w a).sum fun J xJ => star xI * M I J * xJ) :=
      Finset.sum_nonneg fun a _ => hM.2 (w a)
    -- Helper: evaluate bilinear form `xᵀ M y` as a finite sum over `MomentIdx d (2*r)`
    have hbilin : ∀ a : Fin d,
        (w a).sum (fun I xI => (w a).sum fun J xJ => star xI * M I J * xJ) =
          shiftedAlpha W a * t ^ 2 -
          2 * t * (∑ b : HalfScope d r, ∑ c : HalfScope d r,
            Real.sqrt (regWeight W (a, b, c)) * g (a, b, c) * M (idxA a) (symmDiffHalf b c)) +
          (1 / shiftedAlpha W a) *
            ∑ b : HalfScope d r, ∑ b' : HalfScope d r, ∑ c : HalfScope d r, ∑ c' : HalfScope d r,
              (Real.sqrt (regWeight W (a, b, c)) * g (a, b, c)) *
              (Real.sqrt (regWeight W (a, b', c')) * g (a, b', c')) *
              M (symmDiffHalf b b') (symmDiffHalf c c') := by
      intro a
      let sa := Real.sqrt (shiftedAlpha W a)
      have hsa_pos : 0 < sa := Real.sqrt_pos.mpr (hα.2.2.1 a)
      have hsa_sq : sa * sa = shiftedAlpha W a := Real.mul_self_sqrt (hα.2.2.1 a).le
      let q := qfun a
      have hw_apply : ∀ I : MomentIdx d (2 * r),
          w a I = (if idxA a = I then t * sa else 0) - (1 / sa) * q I := fun _ => rfl
      have hfinsupp : (w a).sum (fun I xI => (w a).sum fun J xJ => star xI * M I J * xJ) =
          ∑ I : MomentIdx d (2 * r), ∑ J : MomentIdx d (2 * r),
            ((if idxA a = I then t * sa else 0) - (1 / sa) * q I) * M I J *
            ((if idxA a = J then t * sa else 0) - (1 / sa) * q J) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl fun J _ => by simp [star_trivial, hw_apply]
      rw [hfinsupp]
      have hM_symm : ∀ I J : MomentIdx d (2 * r), M J I = M I J := fun I J => by
        have := congr_fun (congr_fun hM.1.eq I) J; simpa using this
      -- Expand `(u I - v I) * M I J * (u J - v J)` into 4 sums
      have hexp : ∑ I : MomentIdx d (2 * r), ∑ J : MomentIdx d (2 * r),
            ((if idxA a = I then t * sa else 0) - (1 / sa) * q I) * M I J *
            ((if idxA a = J then t * sa else 0) - (1 / sa) * q J) =
          (∑ I, ∑ J, (if idxA a = I then t * sa else 0) * M I J * (if idxA a = J then t * sa else 0)) -
          (∑ I, ∑ J, (if idxA a = I then t * sa else 0) * M I J * ((1 / sa) * q J)) -
          (∑ I, ∑ J, ((1 / sa) * q I) * M I J * (if idxA a = J then t * sa else 0)) +
          (∑ I, ∑ J, ((1 / sa) * q I) * M I J * ((1 / sa) * q J)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun J _ => by ring
      rw [hexp]
      -- Term 1: `t^2 * sa^2 * M (idxA a) (idxA a) = shiftedAlpha W a * t^2`
      have hT1 : (∑ I, ∑ J, (if idxA a = I then t * sa else 0) * M I J *
            (if idxA a = J then t * sa else 0)) = shiftedAlpha W a * t ^ 2 := by
        have hinner : ∀ I, ∑ J, (if idxA a = I then t * sa else 0) * M I J *
            (if idxA a = J then t * sa else 0) =
            (if idxA a = I then t * sa else 0) * M I (idxA a) * (t * sa) := by
          intro I
          rw [Finset.sum_eq_single (idxA a)]
          · simp
          · intro J _ hJ; simp [Ne.symm hJ]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner]
        rw [Finset.sum_eq_single (idxA a)]
        · simp only [↓reduceIte, moment_diag_eq_one hM0 hMsym (idxA a)]
          calc t * sa * 1 * (t * sa) = (sa * sa) * t ^ 2 := by ring
            _ = shiftedAlpha W a * t ^ 2 := by rw [hsa_sq]
        · intro I _ hI; simp [Ne.symm hI]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Collapse `∑ J, q J * f J = ∑ b, ∑ c, √W'_{abc} g_{abc} * f (symmDiffHalf b c)`
      have hcollapse : ∀ f : MomentIdx d (2 * r) → ℝ,
          ∑ J : MomentIdx d (2 * r), q J * f J =
            ∑ b : HalfScope d r, ∑ c : HalfScope d r,
              (Real.sqrt (regWeight W (a, b, c)) * g (a, b, c)) * f (symmDiffHalf b c) := by
        intro f
        dsimp only [q, qfun]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single (symmDiffHalf b c)]
        · simp
        · intro J _ hJ; simp [Ne.symm hJ]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Term 2 and Term 3 are equal and each equals `t * ∑ b, ∑ c, √W'_{abc} g_{abc} * M (idxA a) (b∆c)`
      have hT2 : (∑ I, ∑ J, (if idxA a = I then t * sa else 0) * M I J * ((1 / sa) * q J)) =
          t * ∑ b : HalfScope d r, ∑ c : HalfScope d r,
            Real.sqrt (regWeight W (a, b, c)) * g (a, b, c) * M (idxA a) (symmDiffHalf b c) := by
        rw [Finset.sum_eq_single (idxA a)]
        · simp only [↓reduceIte]
          have hrew : ∀ J, t * sa * M (idxA a) J * ((1 / sa) * q J) = t * (q J * M (idxA a) J) := by
            intro J
            have hsa_ne : sa ≠ 0 := hsa_pos.ne'
            field_simp [hsa_ne]
          simp_rw [hrew, ← Finset.mul_sum, hcollapse]
        · intro I _ hI; simp [Ne.symm hI]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hT3 : (∑ I, ∑ J, ((1 / sa) * q I) * M I J * (if idxA a = J then t * sa else 0)) =
          t * ∑ b : HalfScope d r, ∑ c : HalfScope d r,
            Real.sqrt (regWeight W (a, b, c)) * g (a, b, c) * M (idxA a) (symmDiffHalf b c) := by
        rw [Finset.sum_comm]
        have : ∀ J I, ((1 / sa) * q I) * M I J * (if idxA a = J then t * sa else 0) =
            (if idxA a = J then t * sa else 0) * M J I * ((1 / sa) * q I) := by
          intro J I; rw [hM_symm I J]; ring
        simp_rw [this]
        exact hT2
      -- Term 4: `(1 / α_a) * ∑ b b' c c', √W'_{abc} g_{abc} √W'_{ab'c'} g_{ab'c'} M_{b∆b', c∆c'}`
      have hT4 : (∑ I, ∑ J, ((1 / sa) * q I) * M I J * ((1 / sa) * q J)) =
          (1 / shiftedAlpha W a) *
            ∑ b : HalfScope d r, ∑ b' : HalfScope d r, ∑ c : HalfScope d r, ∑ c' : HalfScope d r,
              (Real.sqrt (regWeight W (a, b, c)) * g (a, b, c)) *
              (Real.sqrt (regWeight W (a, b', c')) * g (a, b', c')) *
              M (symmDiffHalf b b') (symmDiffHalf c c') := by
        have hrew : ∀ I J, ((1 / sa) * q I) * M I J * ((1 / sa) * q J) =
            (1 / shiftedAlpha W a) * (q I * (q J * M I J)) := by
          intro I J
          have hsa_ne : sa ≠ 0 := hsa_pos.ne'
          calc ((1 / sa) * q I) * M I J * ((1 / sa) * q J)
              = (1 / (sa * sa)) * (q I * (q J * M I J)) := by ring
            _ = (1 / shiftedAlpha W a) * (q I * (q J * M I J)) := by rw [hsa_sq]
        simp_rw [hrew, ← Finset.mul_sum]
        congr 1
        have h1 : ∀ I : MomentIdx d (2 * r),
            q I * ∑ J : MomentIdx d (2 * r), q J * M I J =
            q I * ∑ b', ∑ c', (Real.sqrt (regWeight W (a, b', c')) * g (a, b', c')) *
              M I (symmDiffHalf b' c') := fun I => by
          rw [hcollapse (fun J => M I J)]
        rw [Finset.sum_congr rfl (fun I _ => h1 I), hcollapse]
        refine Finset.sum_congr rfl fun b _ => ?_
        -- Swap sums `c` and `b'` and use `M (b∆c) (b'∆c') = M (b∆b') (c∆c')`
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun c' _ => ?_
        have hsd : symmDiff (symmDiffHalf b c).1 (symmDiffHalf b' c').1 =
            symmDiff (symmDiffHalf b b').1 (symmDiffHalf c c').1 := by
          simp only [symmDiffHalf]
          rw [symmDiff_assoc, ← symmDiff_assoc c.1 b'.1 c'.1, symmDiff_comm c.1 b'.1,
            symmDiff_assoc, symmDiff_assoc]
        rw [hMsym _ _ _ _ hsd]
        ring
      rw [hT1, hT2, hT3, hT4]
      ring
    simp_rw [hbilin] at hnonneg
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hnonneg
    -- Identify the 3 sums over `a : Fin d` with `A₀ * t^2`, `2 * B₀ * t`, and `C₀`
    have hsum1 : ∑ a : Fin d, shiftedAlpha W a * t ^ 2 = A₀ * t ^ 2 :=
      (Finset.sum_mul _ _ _).symm
    have hsum2 : (∑ a : Fin d, 2 * t * ∑ b : HalfScope d r, ∑ c : HalfScope d r,
        Real.sqrt (regWeight W (a, b, c)) * g (a, b, c) * M (idxA a) (symmDiffHalf b c)) =
        2 * B₀ * t := by
      rw [← Finset.mul_sum]
      have hinner : (∑ a : Fin d, ∑ b : HalfScope d r, ∑ c : HalfScope d r,
          Real.sqrt (regWeight W (a, b, c)) * g (a, b, c) * M (idxA a) (symmDiffHalf b c)) = B₀ := by
        dsimp only [B₀]
        have hE : (∑ a : Fin d, ∑ b : HalfScope d r, ∑ c : HalfScope d r,
            Real.sqrt (regWeight W (a, b, c)) * g (a, b, c) * M (idxA a) (symmDiffHalf b c)) =
            ∑ e : EncTriple d r,
              Real.sqrt (regWeight W e) * g e * M (idxA e.1) (symmDiffHalf e.2.1 e.2.2) := by
          symm
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type]
        rw [hE]
        have hsub : (∑ e : EncTriple d r,
              Real.sqrt (regWeight W e) * g e * M (idxA e.1) (symmDiffHalf e.2.1 e.2.2)) =
            ∑ e ∈ Finset.univ.image (encodeScope d r),
              Real.sqrt (regWeight W e) * g e * M (idxA e.1) (symmDiffHalf e.2.1 e.2.2) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
          have hnot : ¬ ∃ U, encodeScope d r U = e := by
            rintro ⟨U, rfl⟩; exact he (Finset.mem_image_of_mem _ (Finset.mem_univ U))
          simp [regWeight, extWeight_of_not_mem_range W hnot]
        rw [hsub, Finset.sum_image (fun U₁ _ U₂ _ h => encodeScope_injective d r h)]
        refine Finset.sum_congr rfl fun U _ => ?_
        unfold regWeight
        split_ifs with h
        · rw [extWeight_encodeScope]
          congr 1
          exact (hMmatch U _ _ (encodeScope_symmDiff d r U).1).symm
        · simp
      rw [hinner]; ring
    have hsum3 : (∑ a : Fin d, (1 / shiftedAlpha W a) *
        ∑ b : HalfScope d r, ∑ b' : HalfScope d r, ∑ c : HalfScope d r, ∑ c' : HalfScope d r,
          (Real.sqrt (regWeight W (a, b, c)) * g (a, b, c)) *
          (Real.sqrt (regWeight W (a, b', c')) * g (a, b', c')) *
          M (symmDiffHalf b b') (symmDiffHalf c c')) = C₀ := by
      dsimp only [C₀, Nmat]
      simp_rw [Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_mul]
      -- Swap `∑ a` inside the 4 sums over `b, b', c, c'`
      calc ∑ a : Fin d, ∑ b : HalfScope d r, ∑ b' : HalfScope d r,
              ∑ c : HalfScope d r, ∑ c' : HalfScope d r,
              (1 / shiftedAlpha W a) *
                ((Real.sqrt (regWeight W (a, b, c)) * g (a, b, c)) *
                 (Real.sqrt (regWeight W (a, b', c')) * g (a, b', c')) *
                 M (symmDiffHalf b b') (symmDiffHalf c c'))
          = ∑ b : HalfScope d r, ∑ a : Fin d, ∑ b' : HalfScope d r,
              ∑ c : HalfScope d r, ∑ c' : HalfScope d r,
              (1 / shiftedAlpha W a) *
                ((Real.sqrt (regWeight W (a, b, c)) * g (a, b, c)) *
                 (Real.sqrt (regWeight W (a, b', c')) * g (a, b', c')) *
                 M (symmDiffHalf b b') (symmDiffHalf c c')) := Finset.sum_comm
        _ = ∑ b : HalfScope d r, ∑ b' : HalfScope d r, ∑ a : Fin d,
              ∑ c : HalfScope d r, ∑ c' : HalfScope d r,
              (1 / shiftedAlpha W a) *
                ((Real.sqrt (regWeight W (a, b, c)) * g (a, b, c)) *
                 (Real.sqrt (regWeight W (a, b', c')) * g (a, b', c')) *
                 M (symmDiffHalf b b') (symmDiffHalf c c')) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ b : HalfScope d r, ∑ b' : HalfScope d r, ∑ c : HalfScope d r,
              ∑ a : Fin d, ∑ c' : HalfScope d r,
              (1 / shiftedAlpha W a) *
                ((Real.sqrt (regWeight W (a, b, c)) * g (a, b, c)) *
                 (Real.sqrt (regWeight W (a, b', c')) * g (a, b', c')) *
                 M (symmDiffHalf b b') (symmDiffHalf c c')) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => Finset.sum_comm
        _ = ∑ b : HalfScope d r, ∑ b' : HalfScope d r, ∑ c : HalfScope d r,
              ∑ c' : HalfScope d r, ∑ a : Fin d,
              (1 / shiftedAlpha W a) *
                ((Real.sqrt (regWeight W (a, b, c)) * g (a, b, c)) *
                 (Real.sqrt (regWeight W (a, b', c')) * g (a, b', c')) *
                 M (symmDiffHalf b b') (symmDiffHalf c c')) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ =>
                Finset.sum_congr rfl fun a _ => by ring
    linarith
  -- Discriminant inequality at `t = B₀ / A₀` gives `B₀^2 ≤ A₀ * C₀ ≤ 2 * C₀`
  have hopt := hquad (B₀ / A₀)
  have hBsq : B₀ ^ 2 ≤ A₀ * C₀ := by
    have : 0 ≤ A₀ * (B₀ / A₀) ^ 2 - 2 * B₀ * (B₀ / A₀) + C₀ := hopt
    have hrew : A₀ * (B₀ / A₀) ^ 2 - 2 * B₀ * (B₀ / A₀) + C₀ = (A₀ * C₀ - B₀ ^ 2) / A₀ := by
      field_simp [hA₀_pos.ne']; ring
    rw [hrew, div_nonneg_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  have hC₀_nonneg : 0 ≤ C₀ := by
    have := hquad 0; linarith
  have hA₀_le2 : A₀ ≤ 2 := hα.2.2.2
  calc B₀ ^ 2 ≤ A₀ * C₀ := hBsq
    _ ≤ 2 * C₀ := mul_le_mul_of_nonneg_right hA₀_le2 hC₀_nonneg

/-- Exact mean contribution (Eq. (5) of `prob01_book.tex`):
`2 ∑_{p,q} ENmat_{p,q} M_{p.1 ∆ p.2, q.1 ∆ q.2} = 2 ∑_a d_a / α_a ≤ 2 d`. -/
theorem mean_contribution_eq_and_le {d r : ℕ} (hd : 2 ≤ d)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    {M : Matrix (MomentIdx d (2 * r)) (MomentIdx d (2 * r)) ℝ}
    (hM0 : M ⟨∅, by simp⟩ ⟨∅, by simp⟩ = 1)
    (hMsym : ∀ I J I' J' : MomentIdx d (2 * r), symmDiff I.1 J.1 = symmDiff I'.1 J'.1 → M I J = M I' J') :
    (2 * ∑ p : HalfScope d r × HalfScope d r, ∑ q : HalfScope d r × HalfScope d r,
      ENmat W p q * M (symmDiffHalf p.1 p.2) (symmDiffHalf q.1 q.2) =
      2 * ∑ a : Fin d, sliceWeight W a / shiftedAlpha W a) ∧
    (2 * ∑ a : Fin d, sliceWeight W a / shiftedAlpha W a ≤ 2 * (d : ℝ)) := by
  classical
  have hα := shiftedAlpha_bounds hd hW
  constructor
  · congr 1
    unfold ENmat
    rw [Fintype.sum_prod_type]
    have hdiag : ∀ b : HalfScope d r,
        ∑ b' : HalfScope d r, ∑ q : HalfScope d r × HalfScope d r,
          (if b = b' ∧ q.1 = q.2 then ∑ a : Fin d, regWeight W (a, b, q.1) / shiftedAlpha W a else 0) *
          M (symmDiffHalf b b') (symmDiffHalf q.1 q.2) =
        ∑ c : HalfScope d r, ∑ a : Fin d, regWeight W (a, b, c) / shiftedAlpha W a := by
      intro b
      rw [Finset.sum_eq_single b]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · have hM1 : M (symmDiffHalf b b) (symmDiffHalf c c) = 1 := by
            have hsd : symmDiff (symmDiffHalf b b).1 (symmDiffHalf c c).1 =
                symmDiff (∅ : Finset (Fin d)) ∅ := by simp [symmDiffHalf]
            rw [hMsym _ _ ⟨∅, by simp⟩ ⟨∅, by simp⟩ hsd, hM0]
          simp [hM1]
        · intro c' _ hc'; simp [Ne.symm hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'; refine Finset.sum_eq_zero fun q _ => by simp [Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdiag]
    calc ∑ b : HalfScope d r, ∑ c : HalfScope d r, ∑ a : Fin d,
            regWeight W (a, b, c) / shiftedAlpha W a
        = ∑ b : HalfScope d r, ∑ a : Fin d, ∑ c : HalfScope d r,
            regWeight W (a, b, c) / shiftedAlpha W a :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ b : HalfScope d r, ∑ c : HalfScope d r,
            regWeight W (a, b, c) / shiftedAlpha W a := Finset.sum_comm
      _ = ∑ a : Fin d, sliceWeight W a / shiftedAlpha W a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [sliceWeight, Finset.sum_div]
  · have hsum_le : ∑ a : Fin d, sliceWeight W a / shiftedAlpha W a ≤ (d : ℝ) := by
      calc ∑ a : Fin d, sliceWeight W a / shiftedAlpha W a
          ≤ ∑ _a : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun a _ => ?_
            exact (div_le_one (hα.2.2.1 a)).mpr (hα.1 a)
        _ = (d : ℝ) := by simp
    linarith

/-- Row and column variance proxies `V₁(b,b')`, `V₂(c,c')` and diagonal preconditioner entries
`u_{bb'} = V₁(b,b') + λ`, `v_{cc'} = V₂(c,c') + λ`. -/
noncomputable def varProxyV1 {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (p : HalfScope d r × HalfScope d r) : ℝ :=
  ∑ a : Fin d,
    margAB (regWeight W) a p.1 * margAB (regWeight W) a p.2 / (shiftedAlpha W a) ^ 2

noncomputable def varProxyV2 {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (q : HalfScope d r × HalfScope d r) : ℝ :=
  ∑ a : Fin d,
    margAC (regWeight W) a q.1 * margAC (regWeight W) a q.2 / (shiftedAlpha W a) ^ 2

noncomputable def precondU {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (p : HalfScope d r × HalfScope d r) : ℝ :=
  varProxyV1 W p + regFloor d r

noncomputable def precondV {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (q : HalfScope d r × HalfScope d r) : ℝ :=
  varProxyV2 W q + regFloor d r

lemma varProxyV1_nonneg {d r : ℕ} {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    (p : HalfScope d r × HalfScope d r) : 0 ≤ varProxyV1 W p := by
  refine Finset.sum_nonneg fun a _ => ?_
  have h1 : 0 ≤ margAB (regWeight W) a p.1 := Finset.sum_nonneg fun c _ => regWeight_nonneg hW _
  have h2 : 0 ≤ margAB (regWeight W) a p.2 := Finset.sum_nonneg fun c _ => regWeight_nonneg hW _
  positivity

lemma varProxyV2_nonneg {d r : ℕ} {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    (q : HalfScope d r × HalfScope d r) : 0 ≤ varProxyV2 W q := by
  refine Finset.sum_nonneg fun a _ => ?_
  have h1 : 0 ≤ margAC (regWeight W) a q.1 := Finset.sum_nonneg fun b _ => regWeight_nonneg hW _
  have h2 : 0 ≤ margAC (regWeight W) a q.2 := Finset.sum_nonneg fun b _ => regWeight_nonneg hW _
  positivity

lemma precondU_ge_regFloor {d r : ℕ} {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    (p : HalfScope d r × HalfScope d r) : regFloor d r ≤ precondU W p := by
  unfold precondU; linarith [varProxyV1_nonneg hW p]

lemma precondV_ge_regFloor {d r : ℕ} {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    (q : HalfScope d r × HalfScope d r) : regFloor d r ≤ precondV W q := by
  unfold precondV; linarith [varProxyV2_nonneg hW q]

lemma precondU_pos {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) (p : HalfScope d r × HalfScope d r) :
    0 < precondU W p :=
  lt_of_lt_of_le (regFloor_pos hd hr) (precondU_ge_regFloor hW p)

lemma precondV_pos {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) (q : HalfScope d r × HalfScope d r) :
    0 < precondV W q :=
  lt_of_lt_of_le (regFloor_pos hd hr) (precondV_ge_regFloor hW q)

/-- Trace bounds `tr(W₁) ≤ 2d` and `tr(W₂) ≤ 2d`. -/
theorem trace_precond_le {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    (∑ p : HalfScope d r × HalfScope d r, precondU W p ≤ 2 * (d : ℝ)) ∧
    (∑ q : HalfScope d r × HalfScope d r, precondV W q ≤ 2 * (d : ℝ)) := by
  have hα := shiftedAlpha_bounds hd hW
  have hh_ne : (hCard d r : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (by have := (hCard_bounds hd hr).1; omega)).ne'
  have hfloor_sum : ∑ _p : HalfScope d r × HalfScope d r, regFloor d r = (d : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    change ((hCard d r * hCard d r : ℕ) : ℝ) * ((d : ℝ) / (hCard d r : ℝ) ^ 2) = (d : ℝ)
    push_cast
    field_simp [hh_ne]
  constructor
  · unfold precondU
    rw [Finset.sum_add_distrib, hfloor_sum]
    have hV1 : ∑ p : HalfScope d r × HalfScope d r, varProxyV1 W p ≤ (d : ℝ) := by
      unfold varProxyV1
      rw [Finset.sum_comm]
      calc ∑ a : Fin d, ∑ p : HalfScope d r × HalfScope d r,
              margAB (regWeight W) a p.1 * margAB (regWeight W) a p.2 / (shiftedAlpha W a) ^ 2
          = ∑ a : Fin d, (sliceWeight W a) ^ 2 / (shiftedAlpha W a) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_div, Fintype.sum_prod_type]
            congr 1
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            have : ∑ b : HalfScope d r, margAB (regWeight W) a b = sliceWeight W a := rfl
            rw [this, sq]
        _ ≤ ∑ _a : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [div_le_one (sq_pos_of_pos (hα.2.2.1 a))]
            exact sq_le_sq' (by linarith [sliceWeight_nonneg hW a, hα.2.2.1 a]) (hα.1 a)
        _ = (d : ℝ) := by simp
    linarith
  · unfold precondV
    rw [Finset.sum_add_distrib, hfloor_sum]
    have hV2 : ∑ q : HalfScope d r × HalfScope d r, varProxyV2 W q ≤ (d : ℝ) := by
      unfold varProxyV2
      rw [Finset.sum_comm]
      calc ∑ a : Fin d, ∑ q : HalfScope d r × HalfScope d r,
              margAC (regWeight W) a q.1 * margAC (regWeight W) a q.2 / (shiftedAlpha W a) ^ 2
          = ∑ a : Fin d, (sliceWeight W a) ^ 2 / (shiftedAlpha W a) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_div, Fintype.sum_prod_type]
            congr 1
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            have : ∑ c : HalfScope d r, margAC (regWeight W) a c = sliceWeight W a := by
              unfold margAC sliceWeight; exact Finset.sum_comm
            rw [this, sq]
        _ ≤ ∑ _a : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [div_le_one (sq_pos_of_pos (hα.2.2.1 a))]
            exact sq_le_sq' (by linarith [sliceWeight_nonneg hW a, hα.2.2.1 a]) (hα.1 a)
        _ = (d : ℝ) := by simp
    linarith

/-- Preconditioned bilinear matrix `X(g, f) = W₁^{-1/2} N(g, f) W₂^{-1/2}` and its expectation
`EX = W₁^{-1/2} EN W₂^{-1/2}`. -/
noncomputable def Xmat {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (g f : EncTriple d r → ℝ) :
    Matrix (HalfScope d r × HalfScope d r) (HalfScope d r × HalfScope d r) ℝ :=
  fun p q => Nmat W g f p q / (Real.sqrt (precondU W p) * Real.sqrt (precondV W q))

noncomputable def EXmat {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    Matrix (HalfScope d r × HalfScope d r) (HalfScope d r × HalfScope d r) ℝ :=
  fun p q => ENmat W p q / (Real.sqrt (precondU W p) * Real.sqrt (precondV W q))

/-- Centered preconditioned matrix `ΔX(g) = X(g, g) - 𝔼[X(g, g)]`. -/
noncomputable def deltaX {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (g : EncTriple d r → ℝ) :
    Matrix (HalfScope d r × HalfScope d r) (HalfScope d r × HalfScope d r) ℝ :=
  Xmat W g g - EXmat W

/-- **PSD Congruence Matrix Lemma**: for any matrix `ΔX : Matrix ι₁ ι₂ ℝ` with `γ = ‖ΔX‖_op` and
positive diagonal preconditioners `u : ι₁ → ℝ`, `v : ι₂ → ℝ`, setting `ΔN p q = √(u p) * ΔX p q * √(v q)`,
the block matrix `[[γ diag(u), -ΔN], [-ΔNᵀ, γ diag(v)]]` is positive semidefinite. -/
theorem block_congruence_posSemidef {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (u : ι₁ → ℝ) (v : ι₂ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (ΔX : Matrix ι₁ ι₂ ℝ) :
    let γ : ℝ := open scoped Matrix.Norms.L2Operator in ‖ΔX‖
    let ΔN : Matrix ι₁ ι₂ ℝ := fun i j => Real.sqrt (u i) * ΔX i j * Real.sqrt (v j)
    (Matrix.fromBlocks (Matrix.diagonal (fun i => γ * u i)) (-ΔN) (-ΔNᵀ)
      (Matrix.diagonal (fun j => γ * v j))).PosSemidef := by
  intro γ ΔN
  open scoped Matrix.Norms.L2Operator in
  have hγ : 0 ≤ γ := norm_nonneg ΔX
  refine ⟨?_, fun z => ?_⟩
  · -- Symmetry (`IsHermitian`)
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl i' =>
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.fromBlocks_apply₁₁,
          Matrix.diagonal_apply]
        by_cases h : i = i'
        · subst h; simp
        · simp [h, Ne.symm h]
      | inr j =>
        simp [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
    | inr j =>
      cases b with
      | inl i =>
        simp [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
      | inr j' =>
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.fromBlocks_apply₂₂,
          Matrix.diagonal_apply]
        by_cases h : j = j'
        · subst h; simp
        · simp [h, Ne.symm h]
  · -- Quadratic form `zᵀ Q z = γ ‖x'‖² + γ ‖y'‖² - 2 ⟨x', ΔX y'⟩ ≥ 0`
    let x' : EuclideanSpace ℝ ι₁ := WithLp.toLp 2 (fun i => Real.sqrt (u i) * z (Sum.inl i))
    let y' : EuclideanSpace ℝ ι₂ := WithLp.toLp 2 (fun j => Real.sqrt (v j) * z (Sum.inr j))
    have hquad_eq : z.sum (fun a za => z.sum fun b zb =>
          star za * Matrix.fromBlocks (Matrix.diagonal (fun i => γ * u i)) (-ΔN) (-ΔNᵀ)
            (Matrix.diagonal (fun j => γ * v j)) a b * zb) =
        γ * (∑ i : ι₁, (x'.ofLp i) ^ 2) + γ * (∑ j : ι₂, (y'.ofLp j) ^ 2) -
        2 * (∑ i : ι₁, ∑ j : ι₂, x'.ofLp i * ΔX i j * y'.ofLp j) := by
      have hfinsupp : z.sum (fun a za => z.sum fun b zb =>
            star za * Matrix.fromBlocks (Matrix.diagonal (fun i => γ * u i)) (-ΔN) (-ΔNᵀ)
              (Matrix.diagonal (fun j => γ * v j)) a b * zb) =
          ∑ a, ∑ b, z a * Matrix.fromBlocks (Matrix.diagonal (fun i => γ * u i)) (-ΔN) (-ΔNᵀ)
            (Matrix.diagonal (fun j => γ * v j)) a b * z b := by
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl fun b _ => by simp [star_trivial]
      rw [hfinsupp]
      simp_rw [Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
      have h1 : ∑ i : ι₁, ∑ i' : ι₁, z (Sum.inl i) * (if i = i' then γ * u i else 0) * z (Sum.inl i') =
          γ * ∑ i : ι₁, (x'.ofLp i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, x']
          have hsq : Real.sqrt (u i) ^ 2 = u i := Real.sq_sqrt (hu i)
          calc z (Sum.inl i) * (γ * u i) * z (Sum.inl i)
              = γ * (Real.sqrt (u i) ^ 2) * z (Sum.inl i) ^ 2 := by rw [hsq]; ring
            _ = γ * (Real.sqrt (u i) * z (Sum.inl i)) ^ 2 := by ring
        · intro i' _ hi'; simp [Ne.symm hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      have h4 : ∑ j : ι₂, ∑ j' : ι₂, z (Sum.inr j) * (if j = j' then γ * v j else 0) * z (Sum.inr j') =
          γ * ∑ j : ι₂, (y'.ofLp j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, y']
          have hsq : Real.sqrt (v j) ^ 2 = v j := Real.sq_sqrt (hv j)
          calc z (Sum.inr j) * (γ * v j) * z (Sum.inr j)
              = γ * (Real.sqrt (v j) ^ 2) * z (Sum.inr j) ^ 2 := by rw [hsq]; ring
            _ = γ * (Real.sqrt (v j) * z (Sum.inr j)) ^ 2 := by ring
        · intro j' _ hj'; simp [Ne.symm hj']
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ i : ι₁, ∑ j : ι₂, z (Sum.inl i) * -ΔN i j * z (Sum.inr j) =
          -(∑ i : ι₁, ∑ j : ι₂, x'.ofLp i * ΔX i j * y'.ofLp j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp only [ΔN, x', y']; ring
      have h3 : ∑ j : ι₂, ∑ i : ι₁, z (Sum.inr j) * -ΔN i j * z (Sum.inl i) =
          -(∑ i : ι₁, ∑ j : ι₂, x'.ofLp i * ΔX i j * y'.ofLp j) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp only [ΔN, x', y']; ring
      simp only [Finset.sum_add_distrib]
      linarith
    rw [hquad_eq]
    -- Apply Cauchy–Schwarz and `l2_opNorm_mulVec`
    have hnorm_x : ‖x'‖ ^ 2 = ∑ i : ι₁, (x'.ofLp i) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x'
    have hnorm_y : ‖y'‖ ^ 2 = ∑ j : ι₂, (y'.ofLp j) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq y'
    let w : EuclideanSpace ℝ ι₁ := WithLp.toLp 2 (ΔX *ᵥ y'.ofLp)
    have hnorm_w : ‖w‖ ≤ γ * ‖y'‖ := by
      simpa [w, γ, WithLp.toLp_ofLp] using Matrix.l2_opNorm_mulVec ΔX y'.ofLp
    have hcs : ∑ i : ι₁, ∑ j : ι₂, x'.ofLp i * ΔX i j * y'.ofLp j ≤ ‖x'‖ * ‖w‖ := by
      have hinner : ∑ i : ι₁, ∑ j : ι₂, x'.ofLp i * ΔX i j * y'.ofLp j =
          ∑ i : ι₁, x'.ofLp i * w.ofLp i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hinner]
      have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x'.ofLp i) (fun i => w.ofLp i)
      have hnw : ‖w‖ ^ 2 = ∑ i : ι₁, (w.ofLp i) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq w
      rw [← hnorm_x, ← hnw] at hsq_cs
      have h1 : |∑ i : ι₁, x'.ofLp i * w.ofLp i| ^ 2 ≤ (‖x'‖ * ‖w‖) ^ 2 := by
        rw [sq_abs, mul_pow]; exact hsq_cs
      have habs : |∑ i : ι₁, x'.ofLp i * w.ofLp i| ≤ ‖x'‖ * ‖w‖ :=
        (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg x') (norm_nonneg w))).mp h1
      exact (le_abs_self _).trans habs
    have hbound : ∑ i : ι₁, ∑ j : ι₂, x'.ofLp i * ΔX i j * y'.ofLp j ≤ γ * ‖x'‖ * ‖y'‖ := by
      calc ∑ i : ι₁, ∑ j : ι₂, x'.ofLp i * ΔX i j * y'.ofLp j
          ≤ ‖x'‖ * ‖w‖ := hcs
        _ ≤ ‖x'‖ * (γ * ‖y'‖) := mul_le_mul_of_nonneg_left hnorm_w (norm_nonneg x')
        _ = γ * ‖x'‖ * ‖y'‖ := by ring
    rw [← hnorm_x, ← hnorm_y]
    have hsq_diff : 0 ≤ γ * (‖x'‖ - ‖y'‖) ^ 2 := mul_nonneg hγ (sq_nonneg _)
    nlinarith

/-- **Step 3 Pointwise PSD Congruence Bound** (Eq. (6) of `prob01_book.tex`):
pointwise in `g : EncTriple d r → ℝ`,
`Z(g)^2 ≤ 2 ∑_a d_a / α_a + 4 d ‖ΔX(g)‖_op ≤ 2 d + 4 d ‖ΔX(g)‖_op`. -/
theorem step3_pointwise_Z_sq_bound {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) (g : EncTriple d r → ℝ) :
    open scoped Matrix.Norms.L2Operator in
    (sosSupOn (remSet W) W g) ^ 2 ≤ 2 * (∑ a : Fin d, sliceWeight W a / shiftedAlpha W a) +
      4 * (d : ℝ) * ‖deltaX W g‖ ∧
    2 * (∑ a : Fin d, sliceWeight W a / shiftedAlpha W a) + 4 * (d : ℝ) * ‖deltaX W g‖ ≤
      2 * (d : ℝ) + 4 * (d : ℝ) * ‖deltaX W g‖ := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have htr := trace_precond_le hd hr hW
  have hα := shiftedAlpha_bounds hd hW
  have hmean_d : 2 * ∑ a : Fin d, sliceWeight W a / shiftedAlpha W a ≤ 2 * (d : ℝ) := by
    have hsum_le : ∑ a : Fin d, sliceWeight W a / shiftedAlpha W a ≤ (d : ℝ) := by
      calc ∑ a : Fin d, sliceWeight W a / shiftedAlpha W a
          ≤ ∑ _a : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun a _ => (div_le_one (hα.2.2.1 a)).mpr (hα.1 a)
        _ = (d : ℝ) := by simp
    linarith
  refine ⟨?_, by linarith⟩
  let RHS : ℝ := 2 * (∑ a : Fin d, sliceWeight W a / shiftedAlpha W a) +
    4 * (d : ℝ) * ‖deltaX W g‖
  have hRHS_nn : 0 ≤ RHS := by
    have h1 : 0 ≤ ∑ a : Fin d, sliceWeight W a / shiftedAlpha W a :=
      Finset.sum_nonneg fun a _ => div_nonneg (sliceWeight_nonneg hW a) (hα.2.2.1 a).le
    have h2 : 0 ≤ ‖deltaX W g‖ := norm_nonneg _
    positivity
  -- Show `sosSupOn (remSet W) W g ≤ √RHS`, then square
  have hle_sqrt : sosSupOn (remSet W) W g ≤ Real.sqrt RHS := by
    refine sosSupOn_le (remSet W) W g fun Y hY => ?_
    rcases hY with ⟨M, hM, hM0, hMsym, hMmatch⟩
    have hcs := weighted_sos_cauchy_schwarz hd hr hW g hM hM0 hMsym hMmatch
    have hmean := (mean_contribution_eq_and_le hd hW hM0 hMsym).1
    -- Apply `block_congruence_posSemidef` + `posSemidef_frobenius_inner_nonneg`
    let γ := ‖deltaX W g‖
    let ΔN : Matrix (HalfScope d r × HalfScope d r) (HalfScope d r × HalfScope d r) ℝ :=
      fun p q => Real.sqrt (precondU W p) * deltaX W g p q * Real.sqrt (precondV W q)
    have hΔN_eq : ∀ p q, ΔN p q = Nmat W g g p q - ENmat W p q := by
      intro p q
      dsimp only [ΔN, deltaX, Matrix.sub_apply, Xmat, EXmat]
      have hu_ne : Real.sqrt (precondU W p) ≠ 0 := (Real.sqrt_pos.mpr (precondU_pos hd hr hW p)).ne'
      have hv_ne : Real.sqrt (precondV W q) ≠ 0 := (Real.sqrt_pos.mpr (precondV_pos hd hr hW q)).ne'
      field_simp [hu_ne, hv_ne]
    let Q := Matrix.fromBlocks (Matrix.diagonal (fun p => γ * precondU W p)) (-ΔN) (-ΔNᵀ)
      (Matrix.diagonal (fun q => γ * precondV W q))
    have hQ : Q.PosSemidef := block_congruence_posSemidef (precondU W) (precondV W)
      (fun p => (precondU_pos hd hr hW p).le) (fun q => (precondV_pos hd hr hW q).le) (deltaX W g)
    let ιmap : (HalfScope d r × HalfScope d r) ⊕ (HalfScope d r × HalfScope d r) →
        MomentIdx d (2 * r) :=
      Sum.elim (fun p => symmDiffHalf p.1 p.2) (fun q => symmDiffHalf q.1 q.2)
    have hMsub : (M.submatrix ιmap ιmap).PosSemidef := hM.submatrix ιmap
    have hfrob := posSemidef_frobenius_inner_nonneg hQ hMsub
    -- Expand `0 ≤ ∑ a, ∑ b, Q a b * M (ιmap a) (ιmap b)`
    have hM_symm : ∀ I J, M J I = M I J := fun I J => by
      have := congr_fun (congr_fun hM.1.eq I) J; simpa using this
    have hexpand : ∑ a, ∑ b, Q a b * (M.submatrix ιmap ιmap) a b =
        γ * (∑ p, precondU W p) + γ * (∑ q, precondV W q) -
        2 * ∑ p, ∑ q, (Nmat W g g p q - ENmat W p q) *
          M (symmDiffHalf p.1 p.2) (symmDiffHalf q.1 q.2) := by
      simp_rw [Fintype.sum_sum_type, Matrix.submatrix_apply, Q, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.diagonal_apply, Matrix.neg_apply, Matrix.transpose_apply, ιmap, Sum.elim_inl,
        Sum.elim_inr]
      have h1 : ∑ p, ∑ p', (if p = p' then γ * precondU W p else 0) *
            M (symmDiffHalf p.1 p.2) (symmDiffHalf p'.1 p'.2) =
          γ * ∑ p, precondU W p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp [moment_diag_eq_one hM0 hMsym]
        · intro p' _ hp'; simp [Ne.symm hp']
        · intro h; exact absurd (Finset.mem_univ _) h
      have h4 : ∑ q, ∑ q', (if q = q' then γ * precondV W q else 0) *
            M (symmDiffHalf q.1 q.2) (symmDiffHalf q'.1 q'.2) =
          γ * ∑ q, precondV W q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single q]
        · simp [moment_diag_eq_one hM0 hMsym]
        · intro q' _ hq'; simp [Ne.symm hq']
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ p, ∑ q, (-ΔN p q) * M (symmDiffHalf p.1 p.2) (symmDiffHalf q.1 q.2) =
          -(∑ p, ∑ q, (Nmat W g g p q - ENmat W p q) * M (symmDiffHalf p.1 p.2) (symmDiffHalf q.1 q.2)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ => by rw [hΔN_eq]; ring
      have h3 : ∑ q, ∑ p, (-ΔN p q) * M (symmDiffHalf q.1 q.2) (symmDiffHalf p.1 p.2) =
          -(∑ p, ∑ q, (Nmat W g g p q - ENmat W p q) * M (symmDiffHalf p.1 p.2) (symmDiffHalf q.1 q.2)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ => by rw [hΔN_eq, hM_symm]; ring
      simp only [Finset.sum_add_distrib]
      linarith
    have hrem_bound : 2 * ∑ p, ∑ q, (Nmat W g g p q - ENmat W p q) *
        M (symmDiffHalf p.1 p.2) (symmDiffHalf q.1 q.2) ≤ 4 * (d : ℝ) * γ := by
      have h1 : 2 * ∑ p, ∑ q, (Nmat W g g p q - ENmat W p q) *
          M (symmDiffHalf p.1 p.2) (symmDiffHalf q.1 q.2) ≤
          γ * (∑ p, precondU W p) + γ * (∑ q, precondV W q) := by linarith
      have hγ_nn : 0 ≤ γ := norm_nonneg _
      nlinarith [htr.1, htr.2]
    have hsplit_N : 2 * ∑ p, ∑ q, Nmat W g g p q * M (symmDiffHalf p.1 p.2) (symmDiffHalf q.1 q.2) =
        2 * ∑ p, ∑ q, ENmat W p q * M (symmDiffHalf p.1 p.2) (symmDiffHalf q.1 q.2) +
        2 * ∑ p, ∑ q, (Nmat W g g p q - ENmat W p q) * M (symmDiffHalf p.1 p.2) (symmDiffHalf q.1 q.2) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hsq_le : (∑ U : ScopeSet d (2 * r + 1),
        if encodeScope d r U ∈ remSet W then Real.sqrt (W U) * g (encodeScope d r U) * Y U else 0) ^ 2 ≤
        RHS := by
      dsimp only [RHS, γ] at *
      linarith
    exact (Real.le_sqrt_of_sq_le hsq_le)
  calc (sosSupOn (remSet W) W g) ^ 2
      ≤ (Real.sqrt RHS) ^ 2 := sq_le_sq' (by linarith [sosSupOn_nonneg hr (remSet W) W g, Real.sqrt_nonneg RHS]) hle_sqrt
    _ = RHS := Real.sq_sqrt hRHS_nn

end StepsOneToThree


/-! ### Section 4: Step 4 (Gaussian Rotation Decoupling & Four Contractions) and Theorem 1 -/

section StepFourAndTheoremOne

open scoped Matrix.Norms.L2Operator Classical

/-! #### 4.1 Exact 45° Gaussian Rotation Invariance -/

/-- Orthogonal 45° rotation involution on `ℝ × ℝ`: `(x, y) ↦ ((x + y)/√2, (x - y)/√2)`. -/
noncomputable def rot45 (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + p.2) / Real.sqrt 2, (p.1 - p.2) / Real.sqrt 2)

/-- `rot45` as an `ℝ`-linear map on `ℝ × ℝ`. -/
noncomputable def rot45LM : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := rot45
  map_add' p q := by
    ext <;> simp only [rot45, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c p := by
    ext <;> simp only [rot45, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

lemma rot45_involutive : Function.Involutive rot45 := by
  intro ⟨x, y⟩
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext
  · simp only [rot45]
    field_simp [hne]
    rw [hsq]; ring
  · simp only [rot45]
    field_simp [hne]
    rw [hsq]; ring

lemma rot45_continuous : Continuous rot45 := by
  unfold rot45
  fun_prop

lemma rot45_measurable : Measurable rot45 := rot45_continuous.measurable

/-- `rot45` preserves 2D Lebesgue measure `volume` on `ℝ × ℝ` because `rot45 ∘ rot45 = id`,
so its linear determinant on `Fin 2 → ℝ` satisfies `det² = 1`, hence `|det⁻¹| = 1`. -/
lemma map_rot45_volume :
    Measure.map rot45 (volume : Measure (ℝ × ℝ)) = (volume : Measure (ℝ × ℝ)) := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v i =>
        if i = 0 then (v 0 + v 1) / Real.sqrt 2 else (v 0 - v 1) / Real.sqrt 2
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp <;> ring }
  have hinv : ∀ v : Fin 2 → ℝ, f (f v) = v := by
    intro v
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i
    fin_cases i
    · simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Fin.zero_eta, ↓reduceIte,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      field_simp [hne]; rw [hsq]; ring
    · simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Fin.mk_one, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ↓reduceIte]
      field_simp [hne]; rw [hsq]; ring
  have hcomp : f.comp f = LinearMap.id := LinearMap.ext hinv
  have hdet_sq : LinearMap.det f * LinearMap.det f = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hdet_ne : LinearMap.det f ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdet_sq; exact zero_ne_one hdet_sq
  have habs : |(LinearMap.det f)⁻¹| = 1 := by
    rw [abs_inv]
    have h1 : LinearMap.det f = 1 ∨ LinearMap.det f = -1 := by
      have : (LinearMap.det f) ^ 2 = 1 := by rw [sq]; exact hdet_sq
      exact sq_eq_one_iff.mp this
    rcases h1 with h | h <;> simp [h]
  have hf_meas : Measurable (⇑f) := f.continuous_of_finiteDimensional.measurable
  have hmp_f : MeasurePreserving (⇑f) (volume : Measure (Fin 2 → ℝ)) (volume : Measure (Fin 2 → ℝ)) := by
    refine ⟨hf_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hf_meas hs, Measure.addHaar_preimage_linearMap volume hdet_ne s,
        habs, ENNReal.ofReal_one, one_mul]
  have he := volume_preserving_finTwoArrow ℝ
  have hmp_rot := (he.comp hmp_f).comp he.symm
  have hfun : (⇑MeasurableEquiv.finTwoArrow ∘ ⇑f) ∘ ⇑MeasurableEquiv.finTwoArrow.symm = rot45 := by
    ext ⟨x, y⟩ <;> simp [f, rot45, MeasurableEquiv.finTwoArrow]
  rw [hfun] at hmp_rot
  exact hmp_rot.map_eq

/-- The 2D standard Gaussian density is strictly invariant under `rot45`. -/
lemma gaussianPDF_rot45_inv (p : ℝ × ℝ) :
    gaussianPDF 0 1 (rot45 p).1 * gaussianPDF 0 1 (rot45 p).2 =
      gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 := by
  simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  have hsum : (rot45 p).1 ^ 2 + (rot45 p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    simp only [rot45]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    nlinarith [hsq]
  calc
    (√(2 * Real.pi))⁻¹ * Real.exp (-(rot45 p).1 ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-(rot45 p).2 ^ 2 / 2))
      = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
          (Real.exp (-(rot45 p).1 ^ 2 / 2) * Real.exp (-(rot45 p).2 ^ 2 / 2)) := by ring
    _ = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
          Real.exp (-((rot45 p).1 ^ 2 + (rot45 p).2 ^ 2) / 2) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by rw [hsum]
    _ = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
          (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = (√(2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2 / 2)) := by ring

/-- Exact 2D Gaussian rotation invariance: `rot45` preserves `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
lemma map_rot45_gaussian2 :
    Measure.map rot45 ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have h1 : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hpdf_m : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  -- Express `((gaussianReal 0 1).prod (gaussianReal 0 1)) A` via 2D `volume` integral
  have hprod_eval : ∀ A : Set (ℝ × ℝ), MeasurableSet A →
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) A =
        ∫⁻ p : ℝ × ℝ, A.indicator 1 p * (gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) ∂volume := by
    intro A hA
    rw [← lintegral_indicator_one hA]
    have hprod_vol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
      rfl
    rw [hprod_vol, lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
    rw [h1]
    rw [lintegral_withDensity_eq_lintegral_mul _ hpdf_m (by
      exact Measurable.lintegral_prod_right' (measurable_const.indicator hA))]
    refine lintegral_congr fun x => ?_
    dsimp only [Pi.mul_apply]
    rw [lintegral_withDensity_eq_lintegral_mul _ hpdf_m (by
      exact (measurable_const.indicator hA).comp (measurable_const.prodMk measurable_id))]
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun y => ?_
    dsimp only [Pi.mul_apply]
    ring
  ext s hs
  rw [Measure.map_apply rot45_measurable hs,
      hprod_eval (rot45 ⁻¹' s) (rot45_measurable hs), hprod_eval s hs]
  have hrewrite : ∀ p : ℝ × ℝ,
      (rot45 ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) p *
        (gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) =
      s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (rot45 p) *
        (gaussianPDF 0 1 (rot45 p).1 * gaussianPDF 0 1 (rot45 p).2) := by
    intro p
    rw [← gaussianPDF_rot45_inv p]
    by_cases hp : rot45 p ∈ s
    · simp [Set.mem_preimage, hp]
    · simp [Set.mem_preimage, hp]
  simp_rw [hrewrite]
  have hch := lintegral_map (μ := (volume : Measure (ℝ × ℝ)))
    (f := fun q : ℝ × ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) q *
      (gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2))
    (g := rot45) (by fun_prop) rot45_measurable
  rw [map_rot45_volume] at hch
  exact hch.symm

/-- Coordinatewise 45° Gaussian rotation on pairs of vectors `(g, g') : (ι → ℝ) × (ι → ℝ)`. -/
noncomputable def rot45Vec {ι : Type*} (p : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (fun i => (p.1 i + p.2 i) / Real.sqrt 2, fun i => (p.1 i - p.2 i) / Real.sqrt 2)

lemma rot45Vec_involutive {ι : Type*} : Function.Involutive (rot45Vec (ι := ι)) := by
  intro ⟨g, g'⟩
  ext i
  · exact congrArg Prod.fst (rot45_involutive (g i, g' i))
  · exact congrArg Prod.snd (rot45_involutive (g i, g' i))

/-- `rot45Vec` as a `MeasurableEquiv`. -/
noncomputable def rot45VecEquiv (ι : Type*) : ((ι → ℝ) × (ι → ℝ)) ≃ᵐ ((ι → ℝ) × (ι → ℝ)) where
  toFun := rot45Vec
  invFun := rot45Vec
  left_inv := rot45Vec_involutive
  right_inv := rot45Vec_involutive
  measurable_toFun := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.mpr fun i =>
        ((measurable_pi_apply i).comp measurable_fst |>.add
          ((measurable_pi_apply i).comp measurable_snd)).div_const _
    · exact measurable_pi_iff.mpr fun i =>
        ((measurable_pi_apply i).comp measurable_fst |>.sub
          ((measurable_pi_apply i).comp measurable_snd)).div_const _
  measurable_invFun := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.mpr fun i =>
        ((measurable_pi_apply i).comp measurable_fst |>.add
          ((measurable_pi_apply i).comp measurable_snd)).div_const _
    · exact measurable_pi_iff.mpr fun i =>
        ((measurable_pi_apply i).comp measurable_fst |>.sub
          ((measurable_pi_apply i).comp measurable_snd)).div_const _

/-- Exact high-dimensional Gaussian rotation invariance on `(stdGaussianMeasure ι).prod (stdGaussianMeasure ι)`. -/
theorem measurePreserving_rot45Vec_stdGaussian (ι : Type*) [Fintype ι] :
    MeasurePreserving (rot45Vec (ι := ι))
      ((stdGaussianMeasure ι).prod (stdGaussianMeasure ι))
      ((stdGaussianMeasure ι).prod (stdGaussianMeasure ι)) := by
  let μ := stdGaussianMeasure ι
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have he : MeasurePreserving e
      (Measure.pi fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1))
      (μ.prod μ) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
      (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  have hpi : MeasurePreserving (fun f (i : ι) => rot45 (f i))
      (Measure.pi fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ⟨measurable_pi_iff.mpr fun i => rot45_measurable.comp (measurable_pi_apply i), ?_⟩
    rw [Measure.pi_map_pi (fun _ => rot45_measurable.aemeasurable)]
    simp_rw [map_rot45_gaussian2]
  have hcomp := (he.comp hpi).comp he.symm
  have hfun : (⇑e ∘ fun f (i : ι) => rot45 (f i)) ∘ ⇑e.symm = rot45Vec (ι := ι) := by
    ext p i <;> rfl
  rwa [hfun] at hcomp

lemma integrable_sum_finset_vec {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_sum_finset_vec {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_finset_vec s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! #### 4.2 Bilinear Decomposition `X(s, t) = ∑_{i, j} s_i t_j M_{ij}` & Decoupling -/

/-- Exact bilinear coefficient matrix `M_{ij} ∈ ℝ^{B² × C²}` (Eq. `eq:Mij` of `prob01_book.tex`):
for `i = (a, b, c)` and `j = (a', b', c')`, `M_{ij}` is zero unless `a = a'`, and when `a = a'`
has at most one nonzero entry at `((b, b'), (c, c'))`. -/
noncomputable def Mij {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (i j : EncTriple d r) :
    Matrix (HalfScope d r × HalfScope d r) (HalfScope d r × HalfScope d r) ℝ :=
  fun p q =>
    if i.1 = j.1 ∧ p = (i.2.1, j.2.1) ∧ q = (i.2.2, j.2.2) then
      Real.sqrt (regWeight W i * regWeight W j) /
        (shiftedAlpha W i.1 * Real.sqrt (precondU W p * precondV W q))
    else 0

/-- Exact bilinear expansion `X(s, t) = ∑_{i, j ∈ E} (s_i t_j) • M_{ij}`. -/
theorem Xmat_eq_sum_Mij {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    (s t : EncTriple d r → ℝ) :
    Xmat W s t = ∑ i : EncTriple d r, ∑ j : EncTriple d r, (s i * t j) • Mij W i j := by
  have hα := shiftedAlpha_bounds hd hW
  have hlam : 0 < regFloor d r := by
    unfold regFloor
    have h3 := (hCard_bounds hd hr).1
    positivity
  ext p q
  rcases p with ⟨b₁, b₂⟩
  rcases q with ⟨c₁, c₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Xmat, Nmat, Mij]
  have hU_pos : 0 < precondU W (b₁, b₂) := lt_of_lt_of_le hlam (precondU_ge_regFloor hW _)
  have hV_pos : 0 < precondV W (c₁, c₂) := lt_of_lt_of_le hlam (precondV_ge_regFloor hW _)
  -- Collapse the double sum over `i = (a, b, c)` and `j = (a', b', c')` to a sum over `a : Fin d`
  have hrhs : ∑ i : EncTriple d r, ∑ j : EncTriple d r,
        s i * t j *
          (if i.1 = j.1 ∧ (b₁, b₂) = (i.2.1, j.2.1) ∧ (c₁, c₂) = (i.2.2, j.2.2) then
            Real.sqrt (regWeight W i * regWeight W j) /
              (shiftedAlpha W i.1 * Real.sqrt (precondU W (b₁, b₂) * precondV W (c₁, c₂)))
          else 0) =
      ∑ a : Fin d,
        s (a, b₁, c₁) * t (a, b₂, c₂) *
          (Real.sqrt (regWeight W (a, b₁, c₁) * regWeight W (a, b₂, c₂)) /
            (shiftedAlpha W a * Real.sqrt (precondU W (b₁, b₂) * precondV W (c₁, c₂)))) := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single c₁]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b₂]
          · rw [Finset.sum_eq_single c₂]
            · simp
            · intro c' _ hc'; simp [Ne.symm hc']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b' _ hb'
            exact Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hb']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => by simp [Ne.symm ha']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        exact Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ =>
          Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a' _ =>
        Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.sqrt_mul (regWeight_nonneg hW (a, b₁, c₁)), Real.sqrt_mul hU_pos.le]
  have hsu : Real.sqrt (precondU W (b₁, b₂)) ≠ 0 := (Real.sqrt_pos.mpr hU_pos).ne'
  have hsv : Real.sqrt (precondV W (c₁, c₂)) ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
  have ha : shiftedAlpha W a ≠ 0 := (hα.2.2.1 a).ne'
  field_simp [hsu, hsv, ha]

/-- **Exact 45° Rotation Decoupling Identity**: for `s = (g + g')/√2` and `t = (g - g')/√2`,
`X(g, g) - X(g', g') = X(s, t) + X(t, s)` identically (including all diagonal terms). -/
theorem Xmat_rotation_decoupling {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (g g' : EncTriple d r → ℝ) :
    let st := rot45Vec (g, g')
    Xmat W g g - Xmat W g' g' = Xmat W st.1 st.2 + Xmat W st.2 st.1 := by
  intro st
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext p q
  simp only [Matrix.sub_apply, Matrix.add_apply, Xmat, Nmat, st, rot45Vec]
  rw [← sub_div, ← add_div]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hscalar : ∀ x y x' y' : ℝ,
      x * y - x' * y' =
        ((x + x') / Real.sqrt 2) * ((y - y') / Real.sqrt 2) +
        ((x - x') / Real.sqrt 2) * ((y + y') / Real.sqrt 2) := by
    intro x y x' y'
    field_simp [hne]
    rw [hsq]; ring
  have h := hscalar (g (a, p.1, q.1)) (g (a, p.2, q.2)) (g' (a, p.1, q.1)) (g' (a, p.2, q.2))
  calc
    1 / shiftedAlpha W a *
        (Real.sqrt (regWeight W (a, p.1, q.1)) * g (a, p.1, q.1)) *
        (Real.sqrt (regWeight W (a, p.2, q.2)) * g (a, p.2, q.2)) -
      1 / shiftedAlpha W a *
        (Real.sqrt (regWeight W (a, p.1, q.1)) * g' (a, p.1, q.1)) *
        (Real.sqrt (regWeight W (a, p.2, q.2)) * g' (a, p.2, q.2))
      = (1 / shiftedAlpha W a * Real.sqrt (regWeight W (a, p.1, q.1)) *
          Real.sqrt (regWeight W (a, p.2, q.2))) *
          (g (a, p.1, q.1) * g (a, p.2, q.2) - g' (a, p.1, q.1) * g' (a, p.2, q.2)) := by ring
    _ = (1 / shiftedAlpha W a * Real.sqrt (regWeight W (a, p.1, q.1)) *
          Real.sqrt (regWeight W (a, p.2, q.2))) *
          (((g (a, p.1, q.1) + g' (a, p.1, q.1)) / Real.sqrt 2) *
              ((g (a, p.2, q.2) - g' (a, p.2, q.2)) / Real.sqrt 2) +
            ((g (a, p.1, q.1) - g' (a, p.1, q.1)) / Real.sqrt 2) *
              ((g (a, p.2, q.2) + g' (a, p.2, q.2)) / Real.sqrt 2)) := by rw [h]
    _ = _ := by ring

lemma integrable_Xmat_diag {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    Integrable (fun g => Xmat W g g) (stdGaussianMeasure (EncTriple d r)) := by
  have hrew : (fun g => Xmat W g g) =
      fun g => ∑ i : EncTriple d r, ∑ j : EncTriple d r, (g i * g j) • Mij W i j := by
    funext g; exact Xmat_eq_sum_Mij hd hr hW g g
  rw [hrew]
  refine integrable_sum_finset_vec (Finset.univ : Finset (EncTriple d r)) fun i _ =>
    integrable_sum_finset_vec (Finset.univ : Finset (EncTriple d r)) fun j _ => ?_
  exact (integrable_coord_mul_stdGaussian i j).smul_const (Mij W i j)

lemma integral_Xmat_diag {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    ∫ g, Xmat W g g ∂(stdGaussianMeasure (EncTriple d r)) = EXmat W := by
  have hrew : (fun g => Xmat W g g) =
      fun g => ∑ i : EncTriple d r, ∑ j : EncTriple d r, (g i * g j) • Mij W i j := by
    funext g; exact Xmat_eq_sum_Mij hd hr hW g g
  rw [hrew]
  have houter : ∫ g, (∑ i : EncTriple d r, ∑ j : EncTriple d r, (g i * g j) • Mij W i j)
        ∂(stdGaussianMeasure (EncTriple d r)) =
      ∑ i : EncTriple d r, ∫ g, (∑ j : EncTriple d r, (g i * g j) • Mij W i j)
        ∂(stdGaussianMeasure (EncTriple d r)) :=
    integral_sum_finset_vec (Finset.univ : Finset (EncTriple d r))
      (fun i _ => integrable_sum_finset_vec (Finset.univ : Finset (EncTriple d r)) fun j _ =>
        (integrable_coord_mul_stdGaussian i j).smul_const (Mij W i j))
  rw [houter]
  have hinner : ∀ i : EncTriple d r,
      ∫ g, (∑ j : EncTriple d r, (g i * g j) • Mij W i j) ∂(stdGaussianMeasure (EncTriple d r)) =
        Mij W i i := by
    intro i
    have hstep : ∫ g, (∑ j : EncTriple d r, (g i * g j) • Mij W i j)
          ∂(stdGaussianMeasure (EncTriple d r)) =
        ∑ j : EncTriple d r, ∫ g, (g i * g j) • Mij W i j
          ∂(stdGaussianMeasure (EncTriple d r)) :=
      integral_sum_finset_vec (Finset.univ : Finset (EncTriple d r))
        (fun j _ => (integrable_coord_mul_stdGaussian i j).smul_const (Mij W i j))
    rw [hstep]
    rw [Finset.sum_eq_single i]
    · rw [integral_smul_const, integral_coord_mul_stdGaussian]; simp
    · intro j _ hji
      rw [integral_smul_const, integral_coord_mul_stdGaussian]
      simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  have hα := shiftedAlpha_bounds hd hW
  have hlam : 0 < regFloor d r := by
    unfold regFloor; have h3 := (hCard_bounds hd hr).1; positivity
  ext p q
  rcases p with ⟨b₁, b₂⟩
  rcases q with ⟨c₁, c₂⟩
  simp only [Matrix.sum_apply, Mij, EXmat, ENmat]
  have hU_pos : 0 < precondU W (b₁, b₂) := lt_of_lt_of_le hlam (precondU_ge_regFloor hW _)
  have hV_pos : 0 < precondV W (c₁, c₂) := lt_of_lt_of_le hlam (precondV_ge_regFloor hW _)
  by_cases hdiag : b₁ = b₂ ∧ c₁ = c₂
  · rcases hdiag with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single c₁]
      · simp only [true_and, ↓reduceIte]
        rw [Real.sqrt_mul_self (regWeight_nonneg hW (a, b₁, c₁)), Real.sqrt_mul hU_pos.le]
        have hsu : Real.sqrt (precondU W (b₁, b₁)) ≠ 0 := (Real.sqrt_pos.mpr hU_pos).ne'
        have hsv : Real.sqrt (precondV W (c₁, c₁)) ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
        have ha : shiftedAlpha W a ≠ 0 := (hα.2.2.1 a).ne'
        field_simp [hsu, hsv, ha]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hdiag, ↓reduceIte, zero_div]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : ¬((b₁, b₂) = (i.2.1, i.2.1) ∧ (c₁, c₂) = (i.2.2, i.2.2)) := by
      rintro ⟨hb, hc⟩
      have hb1 : b₁ = i.2.1 := congrArg Prod.fst hb
      have hb2 : b₂ = i.2.1 := congrArg Prod.snd hb
      have hc1 : c₁ = i.2.2 := congrArg Prod.fst hc
      have hc2 : c₂ = i.2.2 := congrArg Prod.snd hc
      exact hdiag ⟨hb1.trans hb2.symm, hc1.trans hc2.symm⟩
    split_ifs with h
    · exact absurd h.2 hne
    · rfl

lemma integrable_Xmat_prod {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    Integrable (fun p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ) => Xmat W p.1 p.2)
      ((stdGaussianMeasure (EncTriple d r)).prod (stdGaussianMeasure (EncTriple d r))) := by
  have hrew : (fun p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ) => Xmat W p.1 p.2) =
      fun p => ∑ i : EncTriple d r, ∑ j : EncTriple d r, (p.1 i * p.2 j) • Mij W i j := by
    funext p; exact Xmat_eq_sum_Mij hd hr hW p.1 p.2
  rw [hrew]
  refine integrable_sum_finset_vec (Finset.univ : Finset (EncTriple d r)) fun i _ =>
    integrable_sum_finset_vec (Finset.univ : Finset (EncTriple d r)) fun j _ => ?_
  have hmul : Integrable (fun p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ) => p.1 i * p.2 j)
      ((stdGaussianMeasure (EncTriple d r)).prod (stdGaussianMeasure (EncTriple d r))) :=
    (integrable_coord_stdGaussian i).mul_prod (integrable_coord_stdGaussian j)
  exact hmul.smul_const (Mij W i j)

lemma integrable_deltaX_norm {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    Integrable (fun g => ‖deltaX W g‖) (stdGaussianMeasure (EncTriple d r)) := by
  unfold deltaX
  exact ((integrable_Xmat_diag hd hr hW).sub (integrable_const (EXmat W))).norm

/-- **Step 4 Decoupling Bound**: by Jensen's inequality, 45° Gaussian rotation invariance,
and the symmetry `(s, t) ≍ (t, s)`,
`𝔼_g[‖ΔX(g)‖_op] ≤ 2 𝔼_{s, t}[‖X(s, t)‖_op]`. -/
theorem step4_jensen_decoupling_bound {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    ∫ g, ‖deltaX W g‖ ∂(stdGaussianMeasure (EncTriple d r)) ≤
      2 * ∫ p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ), ‖Xmat W p.1 p.2‖
        ∂((stdGaussianMeasure (EncTriple d r)).prod (stdGaussianMeasure (EncTriple d r))) := by
  let μ := stdGaussianMeasure (EncTriple d r)
  have hdiag_int := integrable_Xmat_diag hd hr hW
  have hEX := integral_Xmat_diag hd hr hW
  have hpt : ∀ g, ‖deltaX W g‖ ≤ ∫ g', ‖Xmat W g g - Xmat W g' g'‖ ∂μ := by
    intro g
    have hEq : deltaX W g = ∫ g', (Xmat W g g - Xmat W g' g') ∂μ := by
      unfold deltaX
      rw [integral_sub (integrable_const _) hdiag_int, integral_const, hEX]
      simp
    rw [hEq]
    exact norm_integral_le_integral_norm _
  have hdiff_int : Integrable (fun p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ) =>
      ‖Xmat W p.1 p.1 - Xmat W p.2 p.2‖) (μ.prod μ) :=
    ((hdiag_int.comp_fst μ).sub (hdiag_int.comp_snd μ)).norm
  have hjensen : ∫ g, ‖deltaX W g‖ ∂μ ≤
      ∫ p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ), ‖Xmat W p.1 p.1 - Xmat W p.2 p.2‖
        ∂(μ.prod μ) := by
    calc
      ∫ g, ‖deltaX W g‖ ∂μ
        ≤ ∫ g, (∫ g', ‖Xmat W g g - Xmat W g' g'‖ ∂μ) ∂μ :=
          integral_mono (integrable_deltaX_norm hd hr hW) hdiff_int.integral_prod_left hpt
      _ = ∫ p, ‖Xmat W p.1 p.1 - Xmat W p.2 p.2‖ ∂(μ.prod μ) := (integral_prod _ hdiff_int).symm
  have hrot_eq : ∀ p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ),
      ‖Xmat W p.1 p.1 - Xmat W p.2 p.2‖ ≤
        ‖Xmat W (rot45Vec p).1 (rot45Vec p).2‖ + ‖Xmat W (rot45Vec p).2 (rot45Vec p).1‖ := by
    intro p
    rw [Xmat_rotation_decoupling W p.1 p.2]
    exact norm_add_le _ _
  let eRot := rot45VecEquiv (EncTriple d r)
  have hmp : MeasurePreserving eRot (μ.prod μ) (μ.prod μ) :=
    measurePreserving_rot45Vec_stdGaussian (EncTriple d r)
  have hswap : MeasurePreserving (⇑(MeasurableEquiv.prodComm (α := EncTriple d r → ℝ)
      (β := EncTriple d r → ℝ))) (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  have hX_norm_int : Integrable (fun p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ) =>
      ‖Xmat W p.1 p.2‖) (μ.prod μ) := (integrable_Xmat_prod hd hr hW).norm
  have hX_swap_int : Integrable (fun p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ) =>
      ‖Xmat W p.2 p.1‖) (μ.prod μ) :=
    (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding
      (g := fun p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ) => ‖Xmat W p.1 p.2‖)).mpr hX_norm_int
  have h1_int : Integrable (fun p => ‖Xmat W (rot45Vec p).1 (rot45Vec p).2‖) (μ.prod μ) :=
    (hmp.integrable_comp_emb eRot.measurableEmbedding
      (g := fun p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ) => ‖Xmat W p.1 p.2‖)).mpr hX_norm_int
  have h2_int : Integrable (fun p => ‖Xmat W (rot45Vec p).2 (rot45Vec p).1‖) (μ.prod μ) :=
    (hmp.integrable_comp_emb eRot.measurableEmbedding
      (g := fun p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ) => ‖Xmat W p.2 p.1‖)).mpr hX_swap_int
  have h1_eq : ∫ p, ‖Xmat W (rot45Vec p).1 (rot45Vec p).2‖ ∂(μ.prod μ) =
      ∫ p, ‖Xmat W p.1 p.2‖ ∂(μ.prod μ) :=
    hmp.integral_comp' (f := eRot) (g := fun p => ‖Xmat W p.1 p.2‖)
  have h2_eq : ∫ p, ‖Xmat W (rot45Vec p).2 (rot45Vec p).1‖ ∂(μ.prod μ) =
      ∫ p, ‖Xmat W p.1 p.2‖ ∂(μ.prod μ) := by
    calc
      ∫ p, ‖Xmat W (rot45Vec p).2 (rot45Vec p).1‖ ∂(μ.prod μ)
        = ∫ p, ‖Xmat W p.2 p.1‖ ∂(μ.prod μ) :=
          hmp.integral_comp' (f := eRot) (g := fun p => ‖Xmat W p.2 p.1‖)
      _ = ∫ p, ‖Xmat W p.1 p.2‖ ∂(μ.prod μ) :=
          hswap.integral_comp' (f := MeasurableEquiv.prodComm) (g := fun p => ‖Xmat W p.1 p.2‖)
  calc
    ∫ g, ‖deltaX W g‖ ∂μ
      ≤ ∫ p, ‖Xmat W p.1 p.1 - Xmat W p.2 p.2‖ ∂(μ.prod μ) := hjensen
    _ ≤ ∫ p, (‖Xmat W (rot45Vec p).1 (rot45Vec p).2‖ + ‖Xmat W (rot45Vec p).2 (rot45Vec p).1‖)
          ∂(μ.prod μ) := integral_mono hdiff_int (h1_int.add h2_int) hrot_eq
    _ = (∫ p, ‖Xmat W (rot45Vec p).1 (rot45Vec p).2‖ ∂(μ.prod μ)) +
        (∫ p, ‖Xmat W (rot45Vec p).2 (rot45Vec p).1‖ ∂(μ.prod μ)) := integral_add h1_int h2_int
    _ = 2 * ∫ p, ‖Xmat W p.1 p.2‖ ∂(μ.prod μ) := by rw [h1_eq, h2_eq]; ring

/-! #### 4.3 Operator Norm Helpers for Real Matrices & Block-Diagonal Matrices -/

/-- Exact characterization for bounding the L2 operator norm of a real matrix `A`:
if `0 ≤ C` and `∑_i (∑_j A_{ij} x_j)^2 ≤ C^2 ∑_j x_j^2` for all `x`, then `‖A‖_op ≤ C`. -/
lemma l2_opNorm_le_of_sum_sq_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : n → ℝ, ∑ i : m, (∑ j : n, A i j * x j) ^ 2 ≤ C ^ 2 * ∑ j : n, (x j) ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have hnorm_x : ‖x‖ = Real.sqrt (∑ j : n, (x.ofLp j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hnorm_Ax : ‖(Matrix.toEuclideanLin A) x‖ =
      Real.sqrt (∑ i : m, (∑ j : n, A i j * x.ofLp j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    change (Matrix.mulVec A x.ofLp i) ^ 2 = _
    simp [Matrix.mulVec, dotProduct]
  change ‖(Matrix.toEuclideanLin A) x‖ ≤ C * ‖x‖
  rw [hnorm_Ax, hnorm_x]
  calc
    Real.sqrt (∑ i : m, (∑ j : n, A i j * x.ofLp j) ^ 2)
      ≤ Real.sqrt (C ^ 2 * ∑ j : n, (x.ofLp j) ^ 2) := Real.sqrt_le_sqrt (hbound x.ofLp)
    _ = C * Real.sqrt (∑ j : n, (x.ofLp j) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

/-- Exact real Gram norm identity: `‖Aᵀ * A‖_op = ‖A‖_op ^ 2`. -/
lemma l2_opNorm_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  have hct : Aᴴ = Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply, star_trivial]
  rw [hct] at h
  rw [h, sq]

/-- Exact real Gram norm identity: `‖A * Aᵀ‖_op = ‖A‖_op ^ 2`. -/
lemma l2_opNorm_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A * Aᵀ‖ = ‖A‖ ^ 2 := by
  have h1 := l2_opNorm_transpose_mul Aᵀ
  have hct : Aᴴ = Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply, star_trivial]
  rw [Matrix.transpose_transpose] at h1
  rw [h1, ← hct, Matrix.l2_opNorm_conjTranspose]

/-- Exact L2 operator norm of a 2×2 block-diagonal matrix:
`‖fromBlocks A 0 0 B‖_op = max ‖A‖_op ‖B‖_op`. -/
lemma l2_opNorm_fromBlocks_diag {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    ‖Matrix.fromBlocks A 0 0 B‖ = max ‖A‖ ‖B‖ := by
  apply le_antisymm
  · refine l2_opNorm_le_of_sum_sq_le _ (le_trans (norm_nonneg A) (le_max_left _ _)) fun x => ?_
    let x₁ : EuclideanSpace ℝ n₁ := WithLp.toLp 2 (fun j => x (Sum.inl j))
    let x₂ : EuclideanSpace ℝ n₂ := WithLp.toLp 2 (fun j => x (Sum.inr j))
    have hA_sq : ∑ i : m₁, (∑ j : n₁, A i j * x (Sum.inl j)) ^ 2 ≤
        ‖A‖ ^ 2 * ∑ j : n₁, (x (Sum.inl j)) ^ 2 := by
      have hmul := Matrix.l2_opNorm_mulVec A x₁
      have hnx : ‖x₁‖ ^ 2 = ∑ j : n₁, (x (Sum.inl j)) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ => by simp [x₁, Real.norm_eq_abs]
      have hnAx : ‖(Matrix.toEuclideanLin A) x₁‖ ^ 2 =
          ∑ i : m₁, (∑ j : n₁, A i j * x (Sum.inl j)) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        change (Matrix.mulVec A x₁.ofLp i) ^ 2 = _
        simp [Matrix.mulVec, dotProduct, x₁]
      have hsq : ‖(Matrix.toEuclideanLin A) x₁‖ ^ 2 ≤ (‖A‖ * ‖x₁‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmul 2
      rw [hnAx, mul_pow, hnx] at hsq
      exact hsq
    have hB_sq : ∑ i : m₂, (∑ j : n₂, B i j * x (Sum.inr j)) ^ 2 ≤
        ‖B‖ ^ 2 * ∑ j : n₂, (x (Sum.inr j)) ^ 2 := by
      have hmul := Matrix.l2_opNorm_mulVec B x₂
      have hnx : ‖x₂‖ ^ 2 = ∑ j : n₂, (x (Sum.inr j)) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ => by simp [x₂, Real.norm_eq_abs]
      have hnBx : ‖(Matrix.toEuclideanLin B) x₂‖ ^ 2 =
          ∑ i : m₂, (∑ j : n₂, B i j * x (Sum.inr j)) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        change (Matrix.mulVec B x₂.ofLp i) ^ 2 = _
        simp [Matrix.mulVec, dotProduct, x₂]
      have hsq : ‖(Matrix.toEuclideanLin B) x₂‖ ^ 2 ≤ (‖B‖ * ‖x₂‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmul 2
      rw [hnBx, mul_pow, hnx] at hsq
      exact hsq
    simp_rw [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    have hAm : ‖A‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg A) (le_max_left _ _) 2
    have hBm : ‖B‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg B) (le_max_right _ _) 2
    have hs1 : 0 ≤ ∑ j : n₁, (x (Sum.inl j)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs2 : 0 ≤ ∑ j : n₂, (x (Sum.inr j)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  · apply max_le
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x₁ => ?_
      let x : EuclideanSpace ℝ (n₁ ⊕ n₂) :=
        WithLp.toLp 2 (Sum.elim x₁.ofLp (fun _ => 0))
      have hmul := Matrix.l2_opNorm_mulVec (Matrix.fromBlocks A 0 0 B) x
      have hnx : ‖x‖ = ‖x₁‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        rw [Fintype.sum_sum_type]
        simp [x]
      have hnAx : ‖(Matrix.toEuclideanLin A) x₁‖ ≤
          ‖(Matrix.toEuclideanLin (Matrix.fromBlocks A 0 0 B)) x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        rw [Fintype.sum_sum_type]
        have h1 : ∑ i : m₁, ‖((Matrix.toEuclideanLin (Matrix.fromBlocks A 0 0 B)) x).ofLp (Sum.inl i)‖ ^ 2 =
            ∑ i : m₁, ‖((Matrix.toEuclideanLin A) x₁).ofLp i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 2
          change Matrix.mulVec (Matrix.fromBlocks A 0 0 B) x.ofLp (Sum.inl i) =
            Matrix.mulVec A x₁.ofLp i
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x]
        rw [h1]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc
        ‖(Matrix.toEuclideanLin A) x₁‖
          ≤ ‖(Matrix.toEuclideanLin (Matrix.fromBlocks A 0 0 B)) x‖ := hnAx
        _ ≤ ‖Matrix.fromBlocks A 0 0 B‖ * ‖x‖ := hmul
        _ = ‖Matrix.fromBlocks A 0 0 B‖ * ‖x₁‖ := by rw [hnx]
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x₂ => ?_
      let x : EuclideanSpace ℝ (n₁ ⊕ n₂) :=
        WithLp.toLp 2 (Sum.elim (fun _ => 0) x₂.ofLp)
      have hmul := Matrix.l2_opNorm_mulVec (Matrix.fromBlocks A 0 0 B) x
      have hnx : ‖x‖ = ‖x₂‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        rw [Fintype.sum_sum_type]
        simp [x]
      have hnBx : ‖(Matrix.toEuclideanLin B) x₂‖ ≤
          ‖(Matrix.toEuclideanLin (Matrix.fromBlocks A 0 0 B)) x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        rw [Fintype.sum_sum_type]
        have h2 : ∑ i : m₂, ‖((Matrix.toEuclideanLin (Matrix.fromBlocks A 0 0 B)) x).ofLp (Sum.inr i)‖ ^ 2 =
            ∑ i : m₂, ‖((Matrix.toEuclideanLin B) x₂).ofLp i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 2
          change Matrix.mulVec (Matrix.fromBlocks A 0 0 B) x.ofLp (Sum.inr i) =
            Matrix.mulVec B x₂.ofLp i
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x]
        rw [h2]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc
        ‖(Matrix.toEuclideanLin B) x₂‖
          ≤ ‖(Matrix.toEuclideanLin (Matrix.fromBlocks A 0 0 B)) x‖ := hnBx
        _ ≤ ‖Matrix.fromBlocks A 0 0 B‖ * ‖x‖ := hmul
        _ = ‖Matrix.fromBlocks A 0 0 B‖ * ‖x₂‖ := by rw [hnx]

/-- Operator norm bound for a nonnegative diagonal matrix whose entries are at most `C`. -/
lemma l2_opNorm_diagonal_le {m : Type*} [Fintype m] [DecidableEq m]
    (D : Matrix m m ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hoff : ∀ i j, i ≠ j → D i j = 0)
    (hdiag : ∀ i, 0 ≤ D i i ∧ D i i ≤ C) :
    ‖D‖ ≤ C := by
  refine l2_opNorm_le_of_sum_sq_le D hC fun x => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [mul_pow]
    have hsq : (D i i) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (hdiag i).1 (hdiag i).2 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · intro j _ hji; rw [hoff i j (Ne.symm hji), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! #### 4.4 First & Second Matrix Gaussian Series Objects and ALL FOUR Block Contractions -/

/-- Conditional coefficient matrices `H_i(t) = ∑_j t_j M_{ij}` for the first Tropp application (over `s`). -/
noncomputable def Hmat {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (t : EncTriple d r → ℝ) (i : EncTriple d r) :
    Matrix (HalfScope d r × HalfScope d r) (HalfScope d r × HalfScope d r) ℝ :=
  ∑ j : EncTriple d r, t j • Mij W i j

/-- Deterministic horizontal block concatenation `R_j = [M_{1,j}, ..., M_{n,j}] ∈ ℝ^{B² × (E × C²)}`. -/
noncomputable def RmatJ {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (j : EncTriple d r) :
    Matrix (HalfScope d r × HalfScope d r) (EncTriple d r × (HalfScope d r × HalfScope d r)) ℝ :=
  fun p ⟨i, q⟩ => Mij W i j p q

/-- Deterministic vertical block concatenation `C_j = [M_{1,j}ᵀ, ..., M_{n,j}ᵀ]ᵀ ∈ ℝ^{(E × B²) × C²}`. -/
noncomputable def CmatJ {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (j : EncTriple d r) :
    Matrix (EncTriple d r × (HalfScope d r × HalfScope d r)) (HalfScope d r × HalfScope d r) ℝ :=
  fun ⟨i, p⟩ q => Mij W i j p q

/-- Horizontal concatenation `R(t) = [H_1(t), ..., H_n(t)] = ∑_j t_j R_j`. -/
noncomputable def Rmat {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (t : EncTriple d r → ℝ) :
    Matrix (HalfScope d r × HalfScope d r) (EncTriple d r × (HalfScope d r × HalfScope d r)) ℝ :=
  fun p ⟨i, q⟩ => Hmat W t i p q

/-- Vertical concatenation `C(t) = [H_1(t)ᵀ, ..., H_n(t)ᵀ]ᵀ = ∑_j t_j C_j`. -/
noncomputable def Cmat {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (t : EncTriple d r → ℝ) :
    Matrix (EncTriple d r × (HalfScope d r × HalfScope d r)) (HalfScope d r × HalfScope d r) ℝ :=
  fun ⟨i, p⟩ q => Hmat W t i p q

/-- Deterministic block-diagonal coefficient matrix `blockdiag(R_j, C_j)` for the second Tropp
application (over `t`). -/
noncomputable def YmatJ {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (j : EncTriple d r) :
    Matrix
      ((HalfScope d r × HalfScope d r) ⊕ (EncTriple d r × (HalfScope d r × HalfScope d r)))
      ((EncTriple d r × (HalfScope d r × HalfScope d r)) ⊕ (HalfScope d r × HalfScope d r))
      ℝ :=
  Matrix.fromBlocks (RmatJ W j) 0 0 (CmatJ W j)

/-- Second Matrix Gaussian Series `Y(t) = blockdiag(R(t), C(t)) = ∑_j t_j blockdiag(R_j, C_j)`. -/
noncomputable def Ymat {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (t : EncTriple d r → ℝ) :
    Matrix
      ((HalfScope d r × HalfScope d r) ⊕ (EncTriple d r × (HalfScope d r × HalfScope d r)))
      ((EncTriple d r × (HalfScope d r × HalfScope d r)) ⊕ (HalfScope d r × HalfScope d r))
      ℝ :=
  Matrix.fromBlocks (Rmat W t) 0 0 (Cmat W t)

/-- Mixed block matrix `ℳ_col = [M_{ij}]_{i,j ∈ E} ∈ ℝ^{(E × B²) × (E × C²)}`. -/
noncomputable def Mcol {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    Matrix (EncTriple d r × (HalfScope d r × HalfScope d r))
      (EncTriple d r × (HalfScope d r × HalfScope d r)) ℝ :=
  fun ⟨i, p⟩ ⟨j, q⟩ => Mij W i j p q

/-- Transposed mixed block matrix `ℳ_row = [M_{ji}]_{i,j ∈ E}` (whose `(j, i)`-block is `M_{ij}`). -/
noncomputable def Mrow {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    Matrix (EncTriple d r × (HalfScope d r × HalfScope d r))
      (EncTriple d r × (HalfScope d r × HalfScope d r)) ℝ :=
  fun ⟨j, p⟩ ⟨i, q⟩ => Mij W i j p q

lemma Xmat_eq_sum_Hmat {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    (s t : EncTriple d r → ℝ) :
    Xmat W s t = ∑ i : EncTriple d r, s i • Hmat W t i := by
  rw [Xmat_eq_sum_Mij hd hr hW s t]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Hmat
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]

lemma sum_Hmat_mul_transpose {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (t : EncTriple d r → ℝ) :
    ∑ i : EncTriple d r, Hmat W t i * (Hmat W t i)ᵀ = Rmat W t * (Rmat W t)ᵀ := by
  ext p p'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Rmat,
    Fintype.sum_prod_type]

lemma sum_Hmat_transpose_mul {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (t : EncTriple d r → ℝ) :
    ∑ i : EncTriple d r, (Hmat W t i)ᵀ * Hmat W t i = (Cmat W t)ᵀ * Cmat W t := by
  ext q q'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Cmat,
    Fintype.sum_prod_type]

/-- Exact variance parameter identity for the first Matrix Gaussian Series:
`v(H(t)) = ‖Y(t)‖_op ^ 2`. -/
lemma matrixVarianceParam_Hmat_eq {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (t : EncTriple d r → ℝ) :
    matrixVarianceParam (Hmat W t) = ‖Ymat W t‖ ^ 2 := by
  unfold matrixVarianceParam Ymat
  rw [sum_Hmat_mul_transpose, sum_Hmat_transpose_mul,
      l2_opNorm_mul_transpose, l2_opNorm_transpose_mul]
  have hfb : ‖Matrix.fromBlocks (Rmat W t) 0 0 (Cmat W t)‖ = max ‖Rmat W t‖ ‖Cmat W t‖ := by
    convert l2_opNorm_fromBlocks_diag (Rmat W t) (Cmat W t)
  rw [hfb]
  rcases le_total ‖Rmat W t‖ ‖Cmat W t‖ with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]

lemma Ymat_eq_sum_YmatJ {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) (t : EncTriple d r → ℝ) :
    Ymat W t = ∑ j : EncTriple d r, t j • YmatJ W j := by
  ext r_idx c_idx
  cases r_idx <;> cases c_idx <;>
    simp [Ymat, YmatJ, Rmat, Cmat, RmatJ, CmatJ, Hmat, Matrix.sum_apply]

lemma sum_YmatJ_mul_transpose {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    ∑ j : EncTriple d r, YmatJ W j * (YmatJ W j)ᵀ =
      Matrix.fromBlocks
        (∑ j : EncTriple d r, RmatJ W j * (RmatJ W j)ᵀ) 0 0
        (∑ j : EncTriple d r, CmatJ W j * (CmatJ W j)ᵀ) := by
  ext r_idx c_idx
  cases r_idx <;> cases c_idx <;>
    simp [YmatJ, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type]

lemma sum_YmatJ_transpose_mul {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    ∑ j : EncTriple d r, (YmatJ W j)ᵀ * YmatJ W j =
      Matrix.fromBlocks
        (∑ j : EncTriple d r, (RmatJ W j)ᵀ * RmatJ W j) 0 0
        (∑ j : EncTriple d r, (CmatJ W j)ᵀ * CmatJ W j) := by
  ext r_idx c_idx
  cases r_idx <;> cases c_idx <;>
    simp [YmatJ, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type]

lemma sum_RmatJ_mul_transpose_eq {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    ∑ j : EncTriple d r, RmatJ W j * (RmatJ W j)ᵀ =
      ∑ i : EncTriple d r, ∑ j : EncTriple d r, Mij W i j * (Mij W i j)ᵀ := by
  ext p p'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, RmatJ]
  have h1 : ∀ j : EncTriple d r,
      ∑ x : EncTriple d r × (HalfScope d r × HalfScope d r),
          Mij W x.1 j p x.2 * Mij W x.1 j p' x.2 =
        ∑ i : EncTriple d r, ∑ q : HalfScope d r × HalfScope d r,
          Mij W i j p q * Mij W i j p' q := fun j =>
    Fintype.sum_prod_type _
  simp_rw [h1]
  rw [Finset.sum_comm]

lemma sum_CmatJ_transpose_mul_eq {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    ∑ j : EncTriple d r, (CmatJ W j)ᵀ * CmatJ W j =
      ∑ i : EncTriple d r, ∑ j : EncTriple d r, (Mij W i j)ᵀ * Mij W i j := by
  ext q q'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, CmatJ]
  have h1 : ∀ j : EncTriple d r,
      ∑ x : EncTriple d r × (HalfScope d r × HalfScope d r),
          Mij W x.1 j x.2 q * Mij W x.1 j x.2 q' =
        ∑ i : EncTriple d r, ∑ p : HalfScope d r × HalfScope d r,
          Mij W i j p q * Mij W i j p q' := fun j =>
    Fintype.sum_prod_type _
  simp_rw [h1]
  rw [Finset.sum_comm]

lemma sum_CmatJ_mul_transpose_eq_Mcol {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    ∑ j : EncTriple d r, CmatJ W j * (CmatJ W j)ᵀ = Mcol W * (Mcol W)ᵀ := by
  ext ip ip'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, CmatJ, Mcol,
    Fintype.sum_prod_type]

lemma sum_RmatJ_transpose_mul_eq_Mrow {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    ∑ j : EncTriple d r, (RmatJ W j)ᵀ * RmatJ W j = (Mrow W)ᵀ * Mrow W := by
  ext iq iq'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, RmatJ, Mrow,
    Fintype.sum_prod_type]

/-- **Contraction 1 (Row Variance)**:
`∑_{i, j} M_{ij} M_{ij}ᵀ` is strictly diagonal and satisfies `‖∑_{i, j} M_{ij} M_{ij}ᵀ‖_op ≤ 1/λ`. -/
theorem contraction1_row_variance {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    ‖∑ i : EncTriple d r, ∑ j : EncTriple d r, Mij W i j * (Mij W i j)ᵀ‖ ≤ 1 / regFloor d r := by
  have hα := shiftedAlpha_bounds hd hW
  have hlam : 0 < regFloor d r := by
    unfold regFloor; have h3 := (hCard_bounds hd hr).1; positivity
  refine l2_opNorm_diagonal_le _ (by positivity) ?_ ?_
  · intro p p' hpp'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Mij]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => ?_
    split_ifs with h1 h2
    · exact absurd (h1.2.1.trans h2.2.1.symm) hpp'
    · ring
    · ring
    · ring
  · intro p
    rcases p with ⟨b, b'⟩
    have hU_ge := precondU_ge_regFloor hW (b, b')
    have hU_pos : 0 < precondU W (b, b') := lt_of_lt_of_le hlam hU_ge
    constructor
    · simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun q _ => mul_self_nonneg _
    · -- Compute exact diagonal entry and bound by `V₁(b, b') / ((V₁(b, b') + λ) * λ) ≤ 1/λ`
      have hentry :
          (∑ i : EncTriple d r, ∑ j : EncTriple d r, Mij W i j * (Mij W i j)ᵀ) (b, b') (b, b') =
            (1 / precondU W (b, b')) *
              ∑ a : Fin d, (1 / (shiftedAlpha W a) ^ 2) *
                ∑ c : HalfScope d r, ∑ c' : HalfScope d r,
                  (regWeight W (a, b, c) * regWeight W (a, b', c')) / precondV W (c, c') := by
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Mij]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single b]
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b']
            · rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c' _ => ?_
              rw [Finset.sum_eq_single c]
              · rw [Finset.sum_eq_single c']
                · simp only [and_self, ↓reduceIte]
                  have hV_pos : 0 < precondV W (c, c') :=
                    lt_of_lt_of_le hlam (precondV_ge_regFloor hW _)
                  have hsq_num : Real.sqrt (regWeight W (a, b, c) * regWeight W (a, b', c')) ^ 2 =
                      regWeight W (a, b, c) * regWeight W (a, b', c') :=
                    Real.sq_sqrt (mul_nonneg (regWeight_nonneg hW _) (regWeight_nonneg hW _))
                  have hsq_den : Real.sqrt (precondU W (b, b') * precondV W (c, c')) ^ 2 =
                      precondU W (b, b') * precondV W (c, c') :=
                    Real.sq_sqrt (mul_nonneg hU_pos.le hV_pos.le)
                  have ha : shiftedAlpha W a ≠ 0 := (hα.2.2.1 a).ne'
                  have hu : precondU W (b, b') ≠ 0 := hU_pos.ne'
                  have hv : precondV W (c, c') ≠ 0 := hV_pos.ne'
                  calc
                    Real.sqrt (regWeight W (a, b, c) * regWeight W (a, b', c')) /
                        (shiftedAlpha W a * Real.sqrt (precondU W (b, b') * precondV W (c, c'))) *
                      (Real.sqrt (regWeight W (a, b, c) * regWeight W (a, b', c')) /
                        (shiftedAlpha W a * Real.sqrt (precondU W (b, b') * precondV W (c, c'))))
                      = (Real.sqrt (regWeight W (a, b, c) * regWeight W (a, b', c')) ^ 2) /
                          ((shiftedAlpha W a) ^ 2 *
                            Real.sqrt (precondU W (b, b') * precondV W (c, c')) ^ 2) := by ring
                    _ = (regWeight W (a, b, c) * regWeight W (a, b', c')) /
                          ((shiftedAlpha W a) ^ 2 * (precondU W (b, b') * precondV W (c, c'))) := by
                        rw [hsq_num, hsq_den]
                    _ = 1 / precondU W (b, b') * (1 / (shiftedAlpha W a) ^ 2 *
                          (regWeight W (a, b, c) * regWeight W (a, b', c') / precondV W (c, c'))) := by
                        field_simp [ha, hu, hv]
                · intro c₂ _ hc₂; simp [hc₂]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro c₁ _ hc₁
                exact Finset.sum_eq_zero fun c₂ _ => by simp [hc₁]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b₂ _ hb₂
              exact Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun c₁ _ =>
                Finset.sum_eq_zero fun c₂ _ => by simp [Ne.symm hb₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a' _ ha'
            exact Finset.sum_eq_zero fun b₂ _ => Finset.sum_eq_zero fun c' _ =>
              Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => by simp [Ne.symm ha']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b₁ _ hb₁
          exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a' _ =>
            Finset.sum_eq_zero fun b₂ _ => Finset.sum_eq_zero fun c' _ =>
              Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => by simp [Ne.symm hb₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hentry]
      have hinner_le : ∀ a : Fin d,
          ∑ c : HalfScope d r, ∑ c' : HalfScope d r,
            (regWeight W (a, b, c) * regWeight W (a, b', c')) / precondV W (c, c') ≤
          (1 / regFloor d r) *
            ((∑ c : HalfScope d r, regWeight W (a, b, c)) *
             (∑ c' : HalfScope d r, regWeight W (a, b', c'))) := by
        intro a
        have hstep : ∑ c : HalfScope d r, ∑ c' : HalfScope d r,
            (regWeight W (a, b, c) * regWeight W (a, b', c')) / precondV W (c, c') ≤
          ∑ c : HalfScope d r, ∑ c' : HalfScope d r,
            (regWeight W (a, b, c) * regWeight W (a, b', c')) / regFloor d r := by
          refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => ?_
          exact div_le_div_of_nonneg_left (mul_nonneg (regWeight_nonneg hW _) (regWeight_nonneg hW _))
            hlam (precondV_ge_regFloor hW (c, c'))
        refine le_trans hstep ?_
        rw [Finset.sum_mul_sum]
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun c _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ => by ring
      have hsum_le : ∑ a : Fin d, (1 / (shiftedAlpha W a) ^ 2) *
            ∑ c : HalfScope d r, ∑ c' : HalfScope d r,
              (regWeight W (a, b, c) * regWeight W (a, b', c')) / precondV W (c, c') ≤
          (1 / regFloor d r) * varProxyV1 W (b, b') := by
        unfold varProxyV1 margAB
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hinner_le a)
          (by positivity : 0 ≤ 1 / (shiftedAlpha W a) ^ 2)
        refine le_trans h1 (le_of_eq ?_)
        ring
      have hV1_nn : 0 ≤ varProxyV1 W (b, b') := varProxyV1_nonneg hW (b, b')
      calc
        (1 / precondU W (b, b')) *
            ∑ a : Fin d, (1 / (shiftedAlpha W a) ^ 2) *
              ∑ c : HalfScope d r, ∑ c' : HalfScope d r,
                (regWeight W (a, b, c) * regWeight W (a, b', c')) / precondV W (c, c')
          ≤ (1 / precondU W (b, b')) * ((1 / regFloor d r) * varProxyV1 W (b, b')) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (varProxyV1 W (b, b') / precondU W (b, b')) * (1 / regFloor d r) := by ring
        _ ≤ 1 * (1 / regFloor d r) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one hU_pos]
            unfold precondU; linarith
        _ = 1 / regFloor d r := one_mul _

/-- **Contraction 2 (Column Variance)**:
`∑_{i, j} M_{ij}ᵀ M_{ij}` is strictly diagonal and satisfies `‖∑_{i, j} M_{ij}ᵀ M_{ij}‖_op ≤ 1/λ`. -/
theorem contraction2_col_variance {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    ‖∑ i : EncTriple d r, ∑ j : EncTriple d r, (Mij W i j)ᵀ * Mij W i j‖ ≤ 1 / regFloor d r := by
  have hα := shiftedAlpha_bounds hd hW
  have hlam : 0 < regFloor d r := by
    unfold regFloor; have h3 := (hCard_bounds hd hr).1; positivity
  refine l2_opNorm_diagonal_le _ (by positivity) ?_ ?_
  · intro q q' hqq'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Mij]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ => ?_
    split_ifs with h1 h2
    · exact absurd (h1.2.2.trans h2.2.2.symm) hqq'
    · ring
    · ring
    · ring
  · intro q
    rcases q with ⟨c, c'⟩
    have hV_ge := precondV_ge_regFloor hW (c, c')
    have hV_pos : 0 < precondV W (c, c') := lt_of_lt_of_le hlam hV_ge
    constructor
    · simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun p _ => mul_self_nonneg _
    · have hentry :
          (∑ i : EncTriple d r, ∑ j : EncTriple d r, (Mij W i j)ᵀ * Mij W i j) (c, c') (c, c') =
            (1 / precondV W (c, c')) *
              ∑ a : Fin d, (1 / (shiftedAlpha W a) ^ 2) *
                ∑ b : HalfScope d r, ∑ b' : HalfScope d r,
                  (regWeight W (a, b, c) * regWeight W (a, b', c')) / precondU W (b, b') := by
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Mij]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single a]
          · rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [Finset.sum_eq_single c']
            · rw [Finset.sum_eq_single b]
              · rw [Finset.sum_eq_single b']
                · simp only [and_self, ↓reduceIte]
                  have hU_pos : 0 < precondU W (b, b') :=
                    lt_of_lt_of_le hlam (precondU_ge_regFloor hW _)
                  have hsq_num : Real.sqrt (regWeight W (a, b, c) * regWeight W (a, b', c')) ^ 2 =
                      regWeight W (a, b, c) * regWeight W (a, b', c') :=
                    Real.sq_sqrt (mul_nonneg (regWeight_nonneg hW _) (regWeight_nonneg hW _))
                  have hsq_den : Real.sqrt (precondU W (b, b') * precondV W (c, c')) ^ 2 =
                      precondU W (b, b') * precondV W (c, c') :=
                    Real.sq_sqrt (mul_nonneg hU_pos.le hV_pos.le)
                  have ha : shiftedAlpha W a ≠ 0 := (hα.2.2.1 a).ne'
                  have hu : precondU W (b, b') ≠ 0 := hU_pos.ne'
                  have hv : precondV W (c, c') ≠ 0 := hV_pos.ne'
                  calc
                    Real.sqrt (regWeight W (a, b, c) * regWeight W (a, b', c')) /
                        (shiftedAlpha W a * Real.sqrt (precondU W (b, b') * precondV W (c, c'))) *
                      (Real.sqrt (regWeight W (a, b, c) * regWeight W (a, b', c')) /
                        (shiftedAlpha W a * Real.sqrt (precondU W (b, b') * precondV W (c, c'))))
                      = (Real.sqrt (regWeight W (a, b, c) * regWeight W (a, b', c')) ^ 2) /
                          ((shiftedAlpha W a) ^ 2 *
                            Real.sqrt (precondU W (b, b') * precondV W (c, c')) ^ 2) := by ring
                    _ = (regWeight W (a, b, c) * regWeight W (a, b', c')) /
                          ((shiftedAlpha W a) ^ 2 * (precondU W (b, b') * precondV W (c, c'))) := by
                        rw [hsq_num, hsq_den]
                    _ = 1 / precondV W (c, c') * (1 / (shiftedAlpha W a) ^ 2 *
                          (regWeight W (a, b, c) * regWeight W (a, b', c') / precondU W (b, b'))) := by
                        field_simp [ha, hu, hv]
                · intro b₂ _ hb₂; simp [hb₂]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro b₁ _ hb₁
                exact Finset.sum_eq_zero fun b₂ _ => by simp [hb₁]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro c₂ _ hc₂
              exact Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm hc₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a' _ ha'
            exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c₂ _ =>
              Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm ha']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c₁ _ hc₁
          exact Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ =>
            Finset.sum_eq_zero fun c₂ _ => Finset.sum_eq_zero fun b₁ _ =>
              Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm hc₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hentry]
      have hinner_le : ∀ a : Fin d,
          ∑ b : HalfScope d r, ∑ b' : HalfScope d r,
            (regWeight W (a, b, c) * regWeight W (a, b', c')) / precondU W (b, b') ≤
          (1 / regFloor d r) *
            ((∑ b : HalfScope d r, regWeight W (a, b, c)) *
             (∑ b' : HalfScope d r, regWeight W (a, b', c'))) := by
        intro a
        have hstep : ∑ b : HalfScope d r, ∑ b' : HalfScope d r,
            (regWeight W (a, b, c) * regWeight W (a, b', c')) / precondU W (b, b') ≤
          ∑ b : HalfScope d r, ∑ b' : HalfScope d r,
            (regWeight W (a, b, c) * regWeight W (a, b', c')) / regFloor d r := by
          refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => ?_
          exact div_le_div_of_nonneg_left (mul_nonneg (regWeight_nonneg hW _) (regWeight_nonneg hW _))
            hlam (precondU_ge_regFloor hW (b, b'))
        refine le_trans hstep ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => by ring
      have hsum_le : ∑ a : Fin d, (1 / (shiftedAlpha W a) ^ 2) *
            ∑ b : HalfScope d r, ∑ b' : HalfScope d r,
              (regWeight W (a, b, c) * regWeight W (a, b', c')) / precondU W (b, b') ≤
          (1 / regFloor d r) * varProxyV2 W (c, c') := by
        unfold varProxyV2 margAC
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hinner_le a)
          (by positivity : 0 ≤ 1 / (shiftedAlpha W a) ^ 2)
        refine le_trans h1 (le_of_eq ?_)
        ring
      calc
        (1 / precondV W (c, c')) *
            ∑ a : Fin d, (1 / (shiftedAlpha W a) ^ 2) *
              ∑ b : HalfScope d r, ∑ b' : HalfScope d r,
                (regWeight W (a, b, c) * regWeight W (a, b', c')) / precondU W (b, b')
          ≤ (1 / precondV W (c, c')) * ((1 / regFloor d r) * varProxyV2 W (c, c')) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (varProxyV2 W (c, c') / precondV W (c, c')) * (1 / regFloor d r) := by ring
        _ ≤ 1 * (1 / regFloor d r) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one hV_pos]
            unfold precondV; linarith
        _ = 1 / regFloor d r := one_mul _

/-- **Rank-1 Block Decomposition of `ℳ_col`**: every nonzero entry of `Mcol W ((a,b,c),(b₁,b₂)) ((a',b',c'),(c₁,c₂))`
forces `a = a' ∧ b₁ = b ∧ b₂ = b' ∧ c₁ = c ∧ c₂ = c'`, and factors as the rank-1 outer product
keyed by `(a, b', c)` with row vector `(√W'_{a,b,c} / (α_a √u_{b,b'}))_{b ∈ B}` and column vector
`(√W'_{a,b',c'} / √v_{c,c'})_{c' ∈ C}`. -/
lemma Mcol_rank1_block_formula {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    (a a' : Fin d) (b b' b₁ b₂ c c' c₁ c₂ : HalfScope d r) :
    Mcol W ((a, b, c), (b₁, b₂)) ((a', b', c'), (c₁, c₂)) =
      if a = a' ∧ b₁ = b ∧ b₂ = b' ∧ c₁ = c ∧ c₂ = c' then
        (1 / shiftedAlpha W a) *
          (Real.sqrt (regWeight W (a, b, c)) / Real.sqrt (precondU W (b, b'))) *
          (Real.sqrt (regWeight W (a, b', c')) / Real.sqrt (precondV W (c, c')))
      else 0 := by
  have hlam : 0 < regFloor d r := by
    unfold regFloor; have h3 := (hCard_bounds hd hr).1; positivity
  unfold Mcol Mij
  dsimp only
  have hcond : (a = a' ∧ (b₁, b₂) = (b, b') ∧ (c₁, c₂) = (c, c')) ↔
      (a = a' ∧ b₁ = b ∧ b₂ = b' ∧ c₁ = c ∧ c₂ = c') := by
    simp [Prod.mk.injEq, and_assoc]
  by_cases h : a = a' ∧ b₁ = b ∧ b₂ = b' ∧ c₁ = c ∧ c₂ = c'
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    have hU : 0 ≤ precondU W (b₁, b₂) := le_trans hlam.le (precondU_ge_regFloor hW _)
    rw [Real.sqrt_mul (regWeight_nonneg hW _), Real.sqrt_mul hU]
    ring
  · have h' : ¬(a = a' ∧ (b₁, b₂) = (b, b') ∧ (c₁, c₂) = (c, c')) := fun hc => h (hcond.mp hc)
    simp only [h', h, ↓reduceIte]

/-- **Contraction 3 (Mixed Block Norm `‖ℳ_col‖_op^2 ≤ 1/λ`)**:
`‖Mcol W‖_op ≤ 1 / √λ`, hence `‖∑_j C_j C_jᵀ‖_op = ‖Mcol W‖_op^2 ≤ 1 / λ`. -/
theorem contraction3_mixed_col_norm {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    ‖Mcol W‖ ^ 2 ≤ 1 / regFloor d r ∧
      ‖∑ j : EncTriple d r, CmatJ W j * (CmatJ W j)ᵀ‖ ≤ 1 / regFloor d r := by
  have hreg := regWeight_regularity hW
  have hα := shiftedAlpha_bounds hd hW
  have hlam : 0 < regFloor d r := by
    unfold regFloor; have h3 := (hCard_bounds hd hr).1; positivity
  have hD_nn : 0 ≤ peelThreshold d r := by
    unfold peelThreshold; have h3 := (hCard_bounds hd hr).1; positivity
  have hnorm : ‖Mcol W‖ ≤ 1 / Real.sqrt (regFloor d r) := by
    refine l2_opNorm_le_of_sum_sq_le (Mcol W) (by positivity) fun x => ?_
    have hrow : ∀ (a : Fin d) (b c b₁ b₂ : HalfScope d r),
        (∑ jq : EncTriple d r × (HalfScope d r × HalfScope d r),
          Mcol W ((a, b, c), (b₁, b₂)) jq * x jq) ^ 2 ≤
        if b₁ = b then
          (regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂))) *
          (peelThreshold d r / regFloor d r) *
          (∑ c' : HalfScope d r, (x ((a, b₂, c'), (c, c'))) ^ 2)
        else 0 := by
      intro a b c b₁ b₂
      by_cases hb : b₁ = b
      · subst b₁
        simp only [↓reduceIte]
        have hsum_eq : ∑ jq : EncTriple d r × (HalfScope d r × HalfScope d r),
              Mcol W ((a, b, c), (b, b₂)) jq * x jq =
            (Real.sqrt (regWeight W (a, b, c)) /
              (shiftedAlpha W a * Real.sqrt (precondU W (b, b₂)))) *
            ∑ c' : HalfScope d r,
              (Real.sqrt (regWeight W (a, b₂, c')) / Real.sqrt (precondV W (c, c'))) *
                x ((a, b₂, c'), (c, c')) := by
          simp_rw [Fintype.sum_prod_type, Mcol_rank1_block_formula hd hr hW]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b₂]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c' _ => ?_
              rw [Finset.sum_eq_single c]
              · rw [Finset.sum_eq_single c']
                · simp only [and_self, ↓reduceIte]; ring
                · intro c₂ _ hc₂; simp [hc₂]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro c₁ _ hc₁
                exact Finset.sum_eq_zero fun c₂ _ => by simp [hc₁]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b' _ hb'
              exact Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun c₁ _ =>
                Finset.sum_eq_zero fun c₂ _ => by simp [Ne.symm hb']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a' _ ha'
            exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ =>
              Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => by simp [Ne.symm ha']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_eq, mul_pow]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (HalfScope d r))
          (fun c' => Real.sqrt (regWeight W (a, b₂, c')) / Real.sqrt (precondV W (c, c')))
          (fun c' => x ((a, b₂, c'), (c, c')))
        have hcol_norm : ∑ c' : HalfScope d r,
            (Real.sqrt (regWeight W (a, b₂, c')) / Real.sqrt (precondV W (c, c'))) ^ 2 ≤
            peelThreshold d r / regFloor d r := by
          calc
            ∑ c' : HalfScope d r,
                (Real.sqrt (regWeight W (a, b₂, c')) / Real.sqrt (precondV W (c, c'))) ^ 2
              = ∑ c' : HalfScope d r, regWeight W (a, b₂, c') / precondV W (c, c') := by
                refine Finset.sum_congr rfl fun c' _ => ?_
                have hV_nn : 0 ≤ precondV W (c, c') :=
                  le_trans hlam.le (precondV_ge_regFloor hW _)
                rw [div_pow, Real.sq_sqrt (regWeight_nonneg hW _), Real.sq_sqrt hV_nn]
            _ ≤ ∑ c' : HalfScope d r, regWeight W (a, b₂, c') / regFloor d r := by
                refine Finset.sum_le_sum fun c' _ =>
                  div_le_div_of_nonneg_left (regWeight_nonneg hW _) hlam (precondV_ge_regFloor hW _)
            _ = (∑ c' : HalfScope d r, regWeight W (a, b₂, c')) / regFloor d r := by
                rw [← Finset.sum_div]
            _ ≤ peelThreshold d r / regFloor d r :=
                div_le_div_of_nonneg_right (hreg.2.1 a b₂) hlam.le
        have hpref_eq : (Real.sqrt (regWeight W (a, b, c)) /
              (shiftedAlpha W a * Real.sqrt (precondU W (b, b₂)))) ^ 2 =
            regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂)) := by
          have hU_nn : 0 ≤ precondU W (b, b₂) :=
            le_trans hlam.le (precondU_ge_regFloor hW _)
          rw [div_pow, mul_pow, Real.sq_sqrt (regWeight_nonneg hW _), Real.sq_sqrt hU_nn]
        rw [hpref_eq]
        have hpref_nn : 0 ≤ regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂)) := by
          have hU_pos : 0 < precondU W (b, b₂) := lt_of_lt_of_le hlam (precondU_ge_regFloor hW _)
          exact div_nonneg (regWeight_nonneg hW _) (mul_nonneg (sq_nonneg _) hU_pos.le)
        calc
          (regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂))) *
              (∑ c' : HalfScope d r,
                Real.sqrt (regWeight W (a, b₂, c')) / Real.sqrt (precondV W (c, c')) *
                  x ((a, b₂, c'), (c, c'))) ^ 2
            ≤ (regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂))) *
                ((∑ c' : HalfScope d r,
                    (Real.sqrt (regWeight W (a, b₂, c')) / Real.sqrt (precondV W (c, c'))) ^ 2) *
                  (∑ c' : HalfScope d r, (x ((a, b₂, c'), (c, c'))) ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs hpref_nn
          _ ≤ (regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂))) *
                ((peelThreshold d r / regFloor d r) *
                  (∑ c' : HalfScope d r, (x ((a, b₂, c'), (c, c'))) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcol_norm (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                hpref_nn
          _ = _ := by ring
      · simp only [hb, ↓reduceIte]
        have hzero : ∑ jq : EncTriple d r × (HalfScope d r × HalfScope d r),
            Mcol W ((a, b, c), (b₁, b₂)) jq * x jq = 0 := by
          refine Finset.sum_eq_zero fun jq _ => ?_
          rcases jq with ⟨⟨a', b', c'⟩, ⟨c₁, c₂⟩⟩
          rw [Mcol_rank1_block_formula hd hr hW]
          simp [hb]
        rw [hzero, sq, zero_mul]
    have hsum1 : ∑ ip : EncTriple d r × (HalfScope d r × HalfScope d r),
        (∑ jq, Mcol W ip jq * x jq) ^ 2 ≤
      ∑ a : Fin d, ∑ b₂ : HalfScope d r, ∑ c : HalfScope d r,
        ((∑ b : HalfScope d r,
            regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂))) *
          (peelThreshold d r / regFloor d r) *
          (∑ c' : HalfScope d r, (x ((a, b₂, c'), (c, c'))) ^ 2)) := by
      have hle : ∑ ip : EncTriple d r × (HalfScope d r × HalfScope d r),
            (∑ jq, Mcol W ip jq * x jq) ^ 2 ≤
          ∑ a : Fin d, ∑ b : HalfScope d r, ∑ c : HalfScope d r,
            ∑ b₁ : HalfScope d r, ∑ b₂ : HalfScope d r,
              if b₁ = b then
                (regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂))) *
                (peelThreshold d r / regFloor d r) *
                (∑ c' : HalfScope d r, (x ((a, b₂, c'), (c, c'))) ^ 2)
              else 0 := by
        have houter : ∀ f : EncTriple d r × (HalfScope d r × HalfScope d r) → ℝ,
            ∑ ip, f ip = ∑ a, ∑ b, ∑ c, ∑ b₁, ∑ b₂, f ((a, b, c), (b₁, b₂)) := fun f => by
          simp_rw [Fintype.sum_prod_type]
        rw [houter]
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun b₁ _ =>
            Finset.sum_le_sum fun b₂ _ => hrow a b c b₁ b₂
      refine le_trans hle (le_of_eq ?_)
      have hcol_b1 : ∀ a b c,
          ∑ b₁ : HalfScope d r, ∑ b₂ : HalfScope d r,
            (if b₁ = b then
              (regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂))) *
              (peelThreshold d r / regFloor d r) *
              (∑ c' : HalfScope d r, (x ((a, b₂, c'), (c, c'))) ^ 2)
            else 0) =
          ∑ b₂ : HalfScope d r,
            (regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂))) *
            (peelThreshold d r / regFloor d r) *
            (∑ c' : HalfScope d r, (x ((a, b₂, c'), (c, c'))) ^ 2) := by
        intro a b c
        rw [Finset.sum_eq_single b]
        · simp
        · intro b₁ _ hb₁; exact Finset.sum_eq_zero fun b₂ _ => by simp [hb₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcol_b1]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_lhs =>
        arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [← Finset.sum_mul]
    have hrow_norm : ∀ (a : Fin d) (b₂ c : HalfScope d r),
        ∑ b : HalfScope d r,
          regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂)) ≤
        ((d : ℝ) ^ 2 * peelThreshold d r) / regFloor d r := by
      intro a b₂ c
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hα_ge : 1 / (d : ℝ) ≤ shiftedAlpha W a := hα.2.1 a
      have hstep : ∀ b : HalfScope d r,
          regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂)) ≤
          regWeight W (a, b, c) / ((1 / (d : ℝ)) ^ 2 * regFloor d r) := by
        intro b
        refine div_le_div_of_nonneg_left (regWeight_nonneg hW _) (by positivity) ?_
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hα_ge 2)
          (precondU_ge_regFloor hW _) hlam.le (sq_nonneg _)
      calc
        ∑ b : HalfScope d r,
            regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂))
          ≤ ∑ b : HalfScope d r, regWeight W (a, b, c) / ((1 / (d : ℝ)) ^ 2 * regFloor d r) :=
            Finset.sum_le_sum fun b _ => hstep b
        _ = (∑ b : HalfScope d r, regWeight W (a, b, c)) / ((1 / (d : ℝ)) ^ 2 * regFloor d r) := by
            rw [← Finset.sum_div]
        _ ≤ peelThreshold d r / ((1 / (d : ℝ)) ^ 2 * regFloor d r) :=
            div_le_div_of_nonneg_right (hreg.2.2 a c) (by positivity)
        _ = ((d : ℝ) ^ 2 * peelThreshold d r) / regFloor d r := by
            field_simp [hd_pos.ne', hlam.ne']
    have hconst_eq : (((d : ℝ) ^ 2 * peelThreshold d r) / regFloor d r) *
        (peelThreshold d r / regFloor d r) = (1 / Real.sqrt (regFloor d r)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hlam.le]
      unfold peelThreshold regFloor
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hh_pos : (0 : ℝ) < (hCard d r : ℝ) := by
        have := (hCard_bounds hd hr).1; exact_mod_cast (by omega : 0 < hCard d r)
      have hsd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      field_simp [hd_pos.ne', hh_pos.ne', hsd_ne]
      nlinarith [hsd]
    have hsum_x : ∑ a : Fin d, ∑ b₂ : HalfScope d r, ∑ c : HalfScope d r,
          ∑ c' : HalfScope d r, (x ((a, b₂, c'), (c, c'))) ^ 2 ≤
        ∑ jq : EncTriple d r × (HalfScope d r × HalfScope d r), (x jq) ^ 2 := by
      let φ : Fin d × HalfScope d r × HalfScope d r × HalfScope d r →
          EncTriple d r × (HalfScope d r × HalfScope d r) :=
        fun ⟨a, b₂, c, c'⟩ => ((a, b₂, c'), (c, c'))
      have hinj : Function.Injective φ := by
        rintro ⟨a₁, b₁, c₁, c₁'⟩ ⟨a₂, b₂, c₂, c₂'⟩ h
        simp only [φ, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, _⟩⟩; rfl
      have h1 : ∑ a : Fin d, ∑ b₂ : HalfScope d r, ∑ c : HalfScope d r,
            ∑ c' : HalfScope d r, (x ((a, b₂, c'), (c, c'))) ^ 2 =
          ∑ idx ∈ (Finset.univ : Finset (Fin d × HalfScope d r × HalfScope d r × HalfScope d r)).image φ,
            (x idx) ^ 2 := by
        rw [Finset.sum_image (fun u _ v _ h => hinj h)]
        simp_rw [Fintype.sum_prod_type]
        rfl
      rw [h1]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    calc
      ∑ ip : EncTriple d r × (HalfScope d r × HalfScope d r), (∑ jq, Mcol W ip jq * x jq) ^ 2
        ≤ ∑ a : Fin d, ∑ b₂ : HalfScope d r, ∑ c : HalfScope d r,
            ((∑ b : HalfScope d r,
                regWeight W (a, b, c) / ((shiftedAlpha W a) ^ 2 * precondU W (b, b₂))) *
              (peelThreshold d r / regFloor d r) *
              (∑ c' : HalfScope d r, (x ((a, b₂, c'), (c, c'))) ^ 2)) := hsum1
      _ ≤ ∑ a : Fin d, ∑ b₂ : HalfScope d r, ∑ c : HalfScope d r,
            ((((d : ℝ) ^ 2 * peelThreshold d r) / regFloor d r) *
              (peelThreshold d r / regFloor d r) *
              (∑ c' : HalfScope d r, (x ((a, b₂, c'), (c, c'))) ^ 2)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b₂ _ =>
            Finset.sum_le_sum fun c _ => ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hrow_norm a b₂ c) (div_nonneg hD_nn hlam.le))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (1 / Real.sqrt (regFloor d r)) ^ 2 *
            ∑ a : Fin d, ∑ b₂ : HalfScope d r, ∑ c : HalfScope d r,
              ∑ c' : HalfScope d r, (x ((a, b₂, c'), (c, c'))) ^ 2 := by
          simp_rw [hconst_eq, ← Finset.mul_sum]
      _ ≤ (1 / Real.sqrt (regFloor d r)) ^ 2 *
            ∑ jq : EncTriple d r × (HalfScope d r × HalfScope d r), (x jq) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_x (sq_nonneg _)
  have hsq : ‖Mcol W‖ ^ 2 ≤ 1 / regFloor d r := by
    calc
      ‖Mcol W‖ ^ 2 ≤ (1 / Real.sqrt (regFloor d r)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = 1 / regFloor d r := by rw [div_pow, one_pow, Real.sq_sqrt hlam.le]
  refine ⟨hsq, ?_⟩
  rw [sum_CmatJ_mul_transpose_eq_Mcol, l2_opNorm_mul_transpose]
  exact hsq

/-- **Rank-1 Block Decomposition of `ℳ_row`**: every nonzero entry of `Mrow W ((a',b',c'),(b₁,b₂)) ((a,b,c),(c₁,c₂))`
forces `a = a' ∧ b₁ = b ∧ b₂ = b' ∧ c₁ = c ∧ c₂ = c'`, factoring into disjoint rank-1 blocks
keyed by `(a, b, c')` with `(b', c)` varying. -/
lemma Mrow_rank1_block_formula {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    (a' a : Fin d) (b' b b₁ b₂ c' c c₁ c₂ : HalfScope d r) :
    Mrow W ((a', b', c'), (b₁, b₂)) ((a, b, c), (c₁, c₂)) =
      if a = a' ∧ b₁ = b ∧ b₂ = b' ∧ c₁ = c ∧ c₂ = c' then
        (1 / shiftedAlpha W a) *
          (Real.sqrt (regWeight W (a, b', c')) / Real.sqrt (precondU W (b, b'))) *
          (Real.sqrt (regWeight W (a, b, c)) / Real.sqrt (precondV W (c, c')))
      else 0 := by
  change Mcol W ((a, b, c), (b₁, b₂)) ((a', b', c'), (c₁, c₂)) = _
  rw [Mcol_rank1_block_formula hd hr hW]
  split_ifs <;> ring

/-- **Contraction 4 (Transposed Mixed Block Norm `‖ℳ_row‖_op^2 ≤ 1/λ`)**:
`‖Mrow W‖_op ≤ 1 / √λ`, hence `‖∑_j R_jᵀ R_j‖_op = ‖Mrow W‖_op^2 ≤ 1 / λ`. -/
theorem contraction4_mixed_row_norm {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    ‖Mrow W‖ ^ 2 ≤ 1 / regFloor d r ∧
      ‖∑ j : EncTriple d r, (RmatJ W j)ᵀ * RmatJ W j‖ ≤ 1 / regFloor d r := by
  have hreg := regWeight_regularity hW
  have hα := shiftedAlpha_bounds hd hW
  have hlam : 0 < regFloor d r := by
    unfold regFloor; have h3 := (hCard_bounds hd hr).1; positivity
  have hD_nn : 0 ≤ peelThreshold d r := by
    unfold peelThreshold; have h3 := (hCard_bounds hd hr).1; positivity
  have hnorm : ‖Mrow W‖ ≤ 1 / Real.sqrt (regFloor d r) := by
    refine l2_opNorm_le_of_sum_sq_le (Mrow W) (by positivity) fun x => ?_
    have hrow : ∀ (a' : Fin d) (b' c' b₁ b₂ : HalfScope d r),
        (∑ iq : EncTriple d r × (HalfScope d r × HalfScope d r),
          Mrow W ((a', b', c'), (b₁, b₂)) iq * x iq) ^ 2 ≤
        if b₂ = b' then
          (regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b'))) *
          (peelThreshold d r / regFloor d r) *
          (∑ c : HalfScope d r, (x ((a', b₁, c), (c, c'))) ^ 2)
        else 0 := by
      intro a' b' c' b₁ b₂
      by_cases hb : b₂ = b'
      · subst b₂
        simp only [↓reduceIte]
        have hsum_eq : ∑ iq : EncTriple d r × (HalfScope d r × HalfScope d r),
              Mrow W ((a', b', c'), (b₁, b')) iq * x iq =
            (Real.sqrt (regWeight W (a', b', c')) /
              (shiftedAlpha W a' * Real.sqrt (precondU W (b₁, b')))) *
            ∑ c : HalfScope d r,
              (Real.sqrt (regWeight W (a', b₁, c)) / Real.sqrt (precondV W (c, c'))) *
                x ((a', b₁, c), (c, c')) := by
          simp_rw [Fintype.sum_prod_type, Mrow_rank1_block_formula hd hr hW]
          rw [Finset.sum_eq_single a']
          · rw [Finset.sum_eq_single b₁]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_eq_single c]
              · rw [Finset.sum_eq_single c']
                · simp only [and_self, ↓reduceIte]; ring
                · intro c₂ _ hc₂; simp [hc₂]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro c₁ _ hc₁
                exact Finset.sum_eq_zero fun c₂ _ => by simp [hc₁]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b _ hb_ne
              exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c₁ _ =>
                Finset.sum_eq_zero fun c₂ _ => by simp [Ne.symm hb_ne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha
            exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
              Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => by simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_eq, mul_pow]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (HalfScope d r))
          (fun c => Real.sqrt (regWeight W (a', b₁, c)) / Real.sqrt (precondV W (c, c')))
          (fun c => x ((a', b₁, c), (c, c')))
        have hcol_norm : ∑ c : HalfScope d r,
            (Real.sqrt (regWeight W (a', b₁, c)) / Real.sqrt (precondV W (c, c'))) ^ 2 ≤
            peelThreshold d r / regFloor d r := by
          calc
            ∑ c : HalfScope d r,
                (Real.sqrt (regWeight W (a', b₁, c)) / Real.sqrt (precondV W (c, c'))) ^ 2
              = ∑ c : HalfScope d r, regWeight W (a', b₁, c) / precondV W (c, c') := by
                refine Finset.sum_congr rfl fun c _ => ?_
                have hV_nn : 0 ≤ precondV W (c, c') :=
                  le_trans hlam.le (precondV_ge_regFloor hW _)
                rw [div_pow, Real.sq_sqrt (regWeight_nonneg hW _), Real.sq_sqrt hV_nn]
            _ ≤ ∑ c : HalfScope d r, regWeight W (a', b₁, c) / regFloor d r := by
                refine Finset.sum_le_sum fun c _ =>
                  div_le_div_of_nonneg_left (regWeight_nonneg hW _) hlam (precondV_ge_regFloor hW _)
            _ = (∑ c : HalfScope d r, regWeight W (a', b₁, c)) / regFloor d r := by
                rw [← Finset.sum_div]
            _ ≤ peelThreshold d r / regFloor d r :=
                div_le_div_of_nonneg_right (hreg.2.1 a' b₁) hlam.le
        have hpref_eq : (Real.sqrt (regWeight W (a', b', c')) /
              (shiftedAlpha W a' * Real.sqrt (precondU W (b₁, b')))) ^ 2 =
            regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b')) := by
          have hU_nn : 0 ≤ precondU W (b₁, b') :=
            le_trans hlam.le (precondU_ge_regFloor hW _)
          rw [div_pow, mul_pow, Real.sq_sqrt (regWeight_nonneg hW _), Real.sq_sqrt hU_nn]
        rw [hpref_eq]
        have hpref_nn : 0 ≤ regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b')) := by
          have hU_pos : 0 < precondU W (b₁, b') := lt_of_lt_of_le hlam (precondU_ge_regFloor hW _)
          exact div_nonneg (regWeight_nonneg hW _) (mul_nonneg (sq_nonneg _) hU_pos.le)
        calc
          (regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b'))) *
              (∑ c : HalfScope d r,
                Real.sqrt (regWeight W (a', b₁, c)) / Real.sqrt (precondV W (c, c')) *
                  x ((a', b₁, c), (c, c'))) ^ 2
            ≤ (regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b'))) *
                ((∑ c : HalfScope d r,
                    (Real.sqrt (regWeight W (a', b₁, c)) / Real.sqrt (precondV W (c, c'))) ^ 2) *
                  (∑ c : HalfScope d r, (x ((a', b₁, c), (c, c'))) ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs hpref_nn
          _ ≤ (regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b'))) *
                ((peelThreshold d r / regFloor d r) *
                  (∑ c : HalfScope d r, (x ((a', b₁, c), (c, c'))) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcol_norm (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                hpref_nn
          _ = _ := by ring
      · simp only [hb, ↓reduceIte]
        have hzero : ∑ iq : EncTriple d r × (HalfScope d r × HalfScope d r),
            Mrow W ((a', b', c'), (b₁, b₂)) iq * x iq = 0 := by
          refine Finset.sum_eq_zero fun iq _ => ?_
          rcases iq with ⟨⟨a, b, c⟩, ⟨c₁, c₂⟩⟩
          rw [Mrow_rank1_block_formula hd hr hW]
          simp [hb]
        rw [hzero, sq, zero_mul]
    have hsum1 : ∑ jp : EncTriple d r × (HalfScope d r × HalfScope d r),
        (∑ iq, Mrow W jp iq * x iq) ^ 2 ≤
      ∑ a' : Fin d, ∑ b₁ : HalfScope d r, ∑ c' : HalfScope d r,
        ((∑ b' : HalfScope d r,
            regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b'))) *
          (peelThreshold d r / regFloor d r) *
          (∑ c : HalfScope d r, (x ((a', b₁, c), (c, c'))) ^ 2)) := by
      have hle : ∑ jp : EncTriple d r × (HalfScope d r × HalfScope d r),
            (∑ iq, Mrow W jp iq * x iq) ^ 2 ≤
          ∑ a' : Fin d, ∑ b' : HalfScope d r, ∑ c' : HalfScope d r,
            ∑ b₁ : HalfScope d r, ∑ b₂ : HalfScope d r,
              if b₂ = b' then
                (regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b'))) *
                (peelThreshold d r / regFloor d r) *
                (∑ c : HalfScope d r, (x ((a', b₁, c), (c, c'))) ^ 2)
              else 0 := by
        have houter : ∀ f : EncTriple d r × (HalfScope d r × HalfScope d r) → ℝ,
            ∑ jp, f jp = ∑ a', ∑ b', ∑ c', ∑ b₁, ∑ b₂, f ((a', b', c'), (b₁, b₂)) := fun f => by
          simp_rw [Fintype.sum_prod_type]
        rw [houter]
        exact Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun b' _ =>
          Finset.sum_le_sum fun c' _ => Finset.sum_le_sum fun b₁ _ =>
            Finset.sum_le_sum fun b₂ _ => hrow a' b' c' b₁ b₂
      refine le_trans hle (le_of_eq ?_)
      have hcol_b2 : ∀ a' b' c' b₁,
          ∑ b₂ : HalfScope d r,
            (if b₂ = b' then
              (regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b'))) *
              (peelThreshold d r / regFloor d r) *
              (∑ c : HalfScope d r, (x ((a', b₁, c), (c, c'))) ^ 2)
            else 0) =
          (regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b'))) *
          (peelThreshold d r / regFloor d r) *
          (∑ c : HalfScope d r, (x ((a', b₁, c), (c, c'))) ^ 2) := by
        intro a' b' c' b₁
        rw [Finset.sum_eq_single b']
        · simp
        · intro b₂ _ hb₂; simp [hb₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcol_b2]
      refine Finset.sum_congr rfl fun a' _ => ?_
      conv_lhs =>
        arg 2; ext b'; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp_rw [← Finset.sum_mul]
    have hrow_norm : ∀ (a' : Fin d) (b₁ c' : HalfScope d r),
        ∑ b' : HalfScope d r,
          regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b')) ≤
        ((d : ℝ) ^ 2 * peelThreshold d r) / regFloor d r := by
      intro a' b₁ c'
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hα_ge : 1 / (d : ℝ) ≤ shiftedAlpha W a' := hα.2.1 a'
      have hstep : ∀ b' : HalfScope d r,
          regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b')) ≤
          regWeight W (a', b', c') / ((1 / (d : ℝ)) ^ 2 * regFloor d r) := by
        intro b'
        refine div_le_div_of_nonneg_left (regWeight_nonneg hW _) (by positivity) ?_
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hα_ge 2)
          (precondU_ge_regFloor hW _) hlam.le (sq_nonneg _)
      calc
        ∑ b' : HalfScope d r,
            regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b'))
          ≤ ∑ b' : HalfScope d r, regWeight W (a', b', c') / ((1 / (d : ℝ)) ^ 2 * regFloor d r) :=
            Finset.sum_le_sum fun b' _ => hstep b'
        _ = (∑ b' : HalfScope d r, regWeight W (a', b', c')) / ((1 / (d : ℝ)) ^ 2 * regFloor d r) := by
            rw [← Finset.sum_div]
        _ ≤ peelThreshold d r / ((1 / (d : ℝ)) ^ 2 * regFloor d r) :=
            div_le_div_of_nonneg_right (hreg.2.2 a' c') (by positivity)
        _ = ((d : ℝ) ^ 2 * peelThreshold d r) / regFloor d r := by
            field_simp [hd_pos.ne', hlam.ne']
    have hconst_eq : (((d : ℝ) ^ 2 * peelThreshold d r) / regFloor d r) *
        (peelThreshold d r / regFloor d r) = (1 / Real.sqrt (regFloor d r)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hlam.le]
      unfold peelThreshold regFloor
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hh_pos : (0 : ℝ) < (hCard d r : ℝ) := by
        have := (hCard_bounds hd hr).1; exact_mod_cast (by omega : 0 < hCard d r)
      have hsd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      field_simp [hd_pos.ne', hh_pos.ne', hsd_ne]
      nlinarith [hsd]
    have hsum_x : ∑ a' : Fin d, ∑ b₁ : HalfScope d r, ∑ c' : HalfScope d r,
          ∑ c : HalfScope d r, (x ((a', b₁, c), (c, c'))) ^ 2 ≤
        ∑ iq : EncTriple d r × (HalfScope d r × HalfScope d r), (x iq) ^ 2 := by
      let φ : Fin d × HalfScope d r × HalfScope d r × HalfScope d r →
          EncTriple d r × (HalfScope d r × HalfScope d r) :=
        fun ⟨a', b₁, c', c⟩ => ((a', b₁, c), (c, c'))
      have hinj : Function.Injective φ := by
        rintro ⟨a₁, b₁, c₁', c₁⟩ ⟨a₂, b₂, c₂', c₂⟩ h
        simp only [φ, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl, rfl⟩, ⟨_, rfl⟩⟩; rfl
      have h1 : ∑ a' : Fin d, ∑ b₁ : HalfScope d r, ∑ c' : HalfScope d r,
            ∑ c : HalfScope d r, (x ((a', b₁, c), (c, c'))) ^ 2 =
          ∑ idx ∈ (Finset.univ : Finset (Fin d × HalfScope d r × HalfScope d r × HalfScope d r)).image φ,
            (x idx) ^ 2 := by
        rw [Finset.sum_image (fun u _ v _ h => hinj h)]
        simp_rw [Fintype.sum_prod_type]
        rfl
      rw [h1]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    calc
      ∑ jp : EncTriple d r × (HalfScope d r × HalfScope d r), (∑ iq, Mrow W jp iq * x iq) ^ 2
        ≤ ∑ a' : Fin d, ∑ b₁ : HalfScope d r, ∑ c' : HalfScope d r,
            ((∑ b' : HalfScope d r,
                regWeight W (a', b', c') / ((shiftedAlpha W a') ^ 2 * precondU W (b₁, b'))) *
              (peelThreshold d r / regFloor d r) *
              (∑ c : HalfScope d r, (x ((a', b₁, c), (c, c'))) ^ 2)) := hsum1
      _ ≤ ∑ a' : Fin d, ∑ b₁ : HalfScope d r, ∑ c' : HalfScope d r,
            ((((d : ℝ) ^ 2 * peelThreshold d r) / regFloor d r) *
              (peelThreshold d r / regFloor d r) *
              (∑ c : HalfScope d r, (x ((a', b₁, c), (c, c'))) ^ 2)) := by
          refine Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun b₁ _ =>
            Finset.sum_le_sum fun c' _ => ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hrow_norm a' b₁ c') (div_nonneg hD_nn hlam.le))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (1 / Real.sqrt (regFloor d r)) ^ 2 *
            ∑ a' : Fin d, ∑ b₁ : HalfScope d r, ∑ c' : HalfScope d r,
              ∑ c : HalfScope d r, (x ((a', b₁, c), (c, c'))) ^ 2 := by
          simp_rw [hconst_eq, ← Finset.mul_sum]
      _ ≤ (1 / Real.sqrt (regFloor d r)) ^ 2 *
            ∑ iq : EncTriple d r × (HalfScope d r × HalfScope d r), (x iq) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_x (sq_nonneg _)
  have hsq : ‖Mrow W‖ ^ 2 ≤ 1 / regFloor d r := by
    calc
      ‖Mrow W‖ ^ 2 ≤ (1 / Real.sqrt (regFloor d r)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = 1 / regFloor d r := by rw [div_pow, one_pow, Real.sq_sqrt hlam.le]
  refine ⟨hsq, ?_⟩
  rw [sum_RmatJ_transpose_mul_eq_Mrow, l2_opNorm_transpose_mul]
  exact hsq

/-- **Combined Four-Contraction Variance Parameter Bound** for the second Matrix Gaussian Series `Y(t)`:
`matrixVarianceParam (YmatJ W) ≤ 1 / regFloor d r`. -/
theorem matrixVarianceParam_YmatJ_le {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    matrixVarianceParam (YmatJ W) ≤ 1 / regFloor d r := by
  unfold matrixVarianceParam
  rw [sum_YmatJ_mul_transpose, sum_YmatJ_transpose_mul]
  have hfb1 : ‖Matrix.fromBlocks
      (∑ j : EncTriple d r, RmatJ W j * (RmatJ W j)ᵀ) 0 0
      (∑ j : EncTriple d r, CmatJ W j * (CmatJ W j)ᵀ)‖ =
      max ‖∑ j : EncTriple d r, RmatJ W j * (RmatJ W j)ᵀ‖
          ‖∑ j : EncTriple d r, CmatJ W j * (CmatJ W j)ᵀ‖ := by
    convert l2_opNorm_fromBlocks_diag
      (∑ j : EncTriple d r, RmatJ W j * (RmatJ W j)ᵀ)
      (∑ j : EncTriple d r, CmatJ W j * (CmatJ W j)ᵀ)
    rfl
  have hfb2 : ‖Matrix.fromBlocks
      (∑ j : EncTriple d r, (RmatJ W j)ᵀ * RmatJ W j) 0 0
      (∑ j : EncTriple d r, (CmatJ W j)ᵀ * CmatJ W j)‖ =
      max ‖∑ j : EncTriple d r, (RmatJ W j)ᵀ * RmatJ W j‖
          ‖∑ j : EncTriple d r, (CmatJ W j)ᵀ * CmatJ W j‖ := by
    convert l2_opNorm_fromBlocks_diag
      (∑ j : EncTriple d r, (RmatJ W j)ᵀ * RmatJ W j)
      (∑ j : EncTriple d r, (CmatJ W j)ᵀ * CmatJ W j)
    rfl
  rw [hfb1, hfb2, sum_RmatJ_mul_transpose_eq, sum_CmatJ_transpose_mul_eq]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · exact contraction1_row_variance hd hr hW
  · exact (contraction3_mixed_col_norm hd hr hW).2
  · exact (contraction4_mixed_row_norm hd hr hW).2
  · exact contraction2_col_variance hd hr hW

/-! #### 4.5 Two Applications of Tropp's Inequality & Theorem 1 -/

/-- Dimension log bound for the first Tropp application: `ln(2 h²) < 2 ln(2h)`. -/
lemma log_dim_first_tropp {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    Real.log ((Fintype.card (HalfScope d r × HalfScope d r) +
      Fintype.card (HalfScope d r × HalfScope d r) : ℕ) : ℝ) ≤
      2 * Real.log (2 * (hCard d r : ℝ)) := by
  have h3 := (hCard_bounds hd hr).1
  have hh_pos : (0 : ℝ) < (hCard d r : ℝ) := by exact_mod_cast (by omega : 0 < hCard d r)
  have hcard : ((Fintype.card (HalfScope d r × HalfScope d r) +
      Fintype.card (HalfScope d r × HalfScope d r) : ℕ) : ℝ) = 2 * (hCard d r : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, hCard]; push_cast; ring
  rw [hcard]
  have hle : 2 * (hCard d r : ℝ) ^ 2 ≤ (2 * (hCard d r : ℝ)) ^ 2 := by nlinarith
  calc
    Real.log (2 * (hCard d r : ℝ) ^ 2)
      ≤ Real.log ((2 * (hCard d r : ℝ)) ^ 2) := Real.log_le_log (by positivity) hle
    _ = 2 * Real.log (2 * (hCard d r : ℝ)) := by rw [Real.log_pow]; norm_num

/-- Dimension log bound for the second Tropp application:
`ln((dh² + 1) · 2h²) ≤ 5 ln(2h)`. -/
lemma log_dim_second_tropp {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    Real.log
      ((Fintype.card ((HalfScope d r × HalfScope d r) ⊕
          (EncTriple d r × (HalfScope d r × HalfScope d r))) +
        Fintype.card ((EncTriple d r × (HalfScope d r × HalfScope d r)) ⊕
          (HalfScope d r × HalfScope d r)) : ℕ) : ℝ) ≤
      5 * Real.log (2 * (hCard d r : ℝ)) := by
  have hb := hCard_bounds hd hr
  have hh_ge3 : (3 : ℝ) ≤ (hCard d r : ℝ) := by exact_mod_cast hb.1
  have hd_le_hm1 : (d : ℝ) ≤ (hCard d r : ℝ) - 1 := by
    have : d + 1 ≤ hCard d r := hCard_ge_add_one hr
    have : (d : ℝ) + 1 ≤ (hCard d r : ℝ) := by exact_mod_cast this
    linarith
  have hcard :
      ((Fintype.card ((HalfScope d r × HalfScope d r) ⊕
          (EncTriple d r × (HalfScope d r × HalfScope d r))) +
        Fintype.card ((EncTriple d r × (HalfScope d r × HalfScope d r)) ⊕
          (HalfScope d r × HalfScope d r)) : ℕ) : ℝ) =
      ((d : ℝ) * (hCard d r : ℝ) ^ 2 + 1) * (2 * (hCard d r : ℝ) ^ 2) := by
    simp only [Fintype.card_sum, Fintype.card_prod, EncTriple, Fintype.card_fin, hCard]
    push_cast; ring
  rw [hcard]
  have h1 : (d : ℝ) * (hCard d r : ℝ) ^ 2 + 1 ≤ (hCard d r : ℝ) ^ 3 := by
    nlinarith [hd_le_hm1, hh_ge3]
  have h2 : ((d : ℝ) * (hCard d r : ℝ) ^ 2 + 1) * (2 * (hCard d r : ℝ) ^ 2) ≤
      (2 * (hCard d r : ℝ)) ^ 5 := by
    have hpos : 0 ≤ 2 * (hCard d r : ℝ) ^ 2 := by positivity
    calc
      ((d : ℝ) * (hCard d r : ℝ) ^ 2 + 1) * (2 * (hCard d r : ℝ) ^ 2)
        ≤ (hCard d r : ℝ) ^ 3 * (2 * (hCard d r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hpos
      _ = 2 * (hCard d r : ℝ) ^ 5 := by ring
      _ ≤ 32 * (hCard d r : ℝ) ^ 5 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < hCard d r) 5]
      _ = (2 * (hCard d r : ℝ)) ^ 5 := by ring
  calc
    Real.log (((d : ℝ) * (hCard d r : ℝ) ^ 2 + 1) * (2 * (hCard d r : ℝ) ^ 2))
      ≤ Real.log ((2 * (hCard d r : ℝ)) ^ 5) := Real.log_le_log (by positivity) h2
    _ = 5 * Real.log (2 * (hCard d r : ℝ)) := by rw [Real.log_pow]; norm_num

/-- **Two-Tropp Decoupled Norm Bound**: applying `TroppMGS` first over `s` (conditioned on `t`)
and then over `t` (using all four contraction bounds `≤ 1/λ`) yields
`𝔼_{s, t}[‖X(s, t)‖_op] ≤ √40 · h · ln(2h) / √d`. -/
theorem step4_decoupled_X_expectation_bound {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) (hTropp : TroppMGS) :
    ∫ p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ), ‖Xmat W p.1 p.2‖
        ∂((stdGaussianMeasure (EncTriple d r)).prod (stdGaussianMeasure (EncTriple d r))) ≤
      Real.sqrt 40 * (hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ)) / Real.sqrt (d : ℝ) := by
  let μ := stdGaussianMeasure (EncTriple d r)
  let h : ℝ := (hCard d r : ℝ)
  let l : ℝ := Real.log (2 * h)
  have hb := hCard_bounds hd hr
  have hh_pos : 0 < h := by dsimp only [h]; exact_mod_cast (by omega : 0 < hCard d r)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hl_pos : 0 < l := lt_trans zero_lt_one hb.2.2
  have hlam : 0 < regFloor d r := by unfold regFloor; positivity
  -- First Tropp application for each fixed `t`
  have hdim1 : 2 ≤ Fintype.card (HalfScope d r × HalfScope d r) +
      Fintype.card (HalfScope d r × HalfScope d r) := by
    simp only [Fintype.card_prod]
    change 2 ≤ hCard d r * hCard d r + hCard d r * hCard d r
    nlinarith [hb.1]
  have htropp1 : ∀ t : EncTriple d r → ℝ,
      ∫ s, ‖Xmat W s t‖ ∂μ ≤ Real.sqrt (4 * l) * ‖Ymat W t‖ := by
    intro t
    have hrew : (fun s => ‖Xmat W s t‖) = fun s => ‖∑ i : EncTriple d r, s i • Hmat W t i‖ := by
      funext s; rw [Xmat_eq_sum_Hmat hd hr hW s t]
    rw [hrew]
    have hT := hTropp.bound hdim1 (Hmat W t)
    rw [matrixVarianceParam_Hmat_eq W t, ← Nat.cast_add] at hT
    have hlog1 := log_dim_first_tropp hd hr
    have hle : 2 * ‖Ymat W t‖ ^ 2 *
        Real.log ((Fintype.card (HalfScope d r × HalfScope d r) +
          Fintype.card (HalfScope d r × HalfScope d r) : ℕ) : ℝ) ≤
        (4 * l) * ‖Ymat W t‖ ^ 2 := by
      have : 2 * ‖Ymat W t‖ ^ 2 *
          Real.log ((Fintype.card (HalfScope d r × HalfScope d r) +
            Fintype.card (HalfScope d r × HalfScope d r) : ℕ) : ℝ) ≤
          2 * ‖Ymat W t‖ ^ 2 * (2 * l) :=
        mul_le_mul_of_nonneg_left (by simpa [h, l] using hlog1) (by positivity)
      linarith
    calc
      ∫ s, ‖∑ i : EncTriple d r, s i • Hmat W t i‖ ∂μ
        ≤ Real.sqrt (2 * ‖Ymat W t‖ ^ 2 *
            Real.log ((Fintype.card (HalfScope d r × HalfScope d r) +
              Fintype.card (HalfScope d r × HalfScope d r) : ℕ) : ℝ)) := hT
      _ ≤ Real.sqrt ((4 * l) * ‖Ymat W t‖ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (4 * l) * ‖Ymat W t‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  -- Second Tropp application over `t`
  have hdim2 : 2 ≤ Fintype.card ((HalfScope d r × HalfScope d r) ⊕
        (EncTriple d r × (HalfScope d r × HalfScope d r))) +
      Fintype.card ((EncTriple d r × (HalfScope d r × HalfScope d r)) ⊕
        (HalfScope d r × HalfScope d r)) := by
    simp only [Fintype.card_sum, Fintype.card_prod]
    have h1 : 3 ≤ Fintype.card (HalfScope d r) := hb.1
    have h2 : 2 ≤ Fintype.card (HalfScope d r) * Fintype.card (HalfScope d r) := by nlinarith
    omega
  have htropp2 : ∫ t, ‖Ymat W t‖ ∂μ ≤ Real.sqrt (10 * l / regFloor d r) := by
    have hrew : (fun t => ‖Ymat W t‖) = fun t => ‖∑ j : EncTriple d r, t j • YmatJ W j‖ := by
      funext t; rw [Ymat_eq_sum_YmatJ W t]
    rw [hrew]
    have hT := hTropp.bound hdim2 (YmatJ W)
    rw [← Nat.cast_add] at hT
    have hv := matrixVarianceParam_YmatJ_le hd hr hW
    have hlog2 := log_dim_second_tropp hd hr
    have hlog_nn : 0 ≤ Real.log
        ((Fintype.card ((HalfScope d r × HalfScope d r) ⊕
            (EncTriple d r × (HalfScope d r × HalfScope d r))) +
          Fintype.card ((EncTriple d r × (HalfScope d r × HalfScope d r)) ⊕
            (HalfScope d r × HalfScope d r)) : ℕ) : ℝ) := by
      refine Real.log_nonneg ?_
      have : (2 : ℝ) ≤ ((Fintype.card ((HalfScope d r × HalfScope d r) ⊕
            (EncTriple d r × (HalfScope d r × HalfScope d r))) +
          Fintype.card ((EncTriple d r × (HalfScope d r × HalfScope d r)) ⊕
            (HalfScope d r × HalfScope d r)) : ℕ) : ℝ) := by exact_mod_cast hdim2
      linarith
    have hv_nn : 0 ≤ matrixVarianceParam (YmatJ W) := by
      unfold matrixVarianceParam
      exact le_trans (norm_nonneg _) (le_max_left _ _)
    have hle : 2 * matrixVarianceParam (YmatJ W) *
        Real.log
          ((Fintype.card ((HalfScope d r × HalfScope d r) ⊕
              (EncTriple d r × (HalfScope d r × HalfScope d r))) +
            Fintype.card ((EncTriple d r × (HalfScope d r × HalfScope d r)) ⊕
              (HalfScope d r × HalfScope d r)) : ℕ) : ℝ) ≤
        10 * l / regFloor d r := by
      calc
        2 * matrixVarianceParam (YmatJ W) * _
          ≤ 2 * (1 / regFloor d r) * (5 * l) := by
            have h1 := mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)
            have h2 := mul_le_mul h1 (by simpa [h, l] using hlog2) hlog_nn (by positivity)
            exact h2
        _ = 10 * l / regFloor d r := by ring
    exact le_trans hT (Real.sqrt_le_sqrt hle)
  -- Integrability of `‖Ymat W t‖` over `μ`
  have hY_int : Integrable (fun t => ‖Ymat W t‖) μ := by
    have hrew : (fun t => Ymat W t) = fun t => ∑ j : EncTriple d r, t j • YmatJ W j := by
      funext t; exact Ymat_eq_sum_YmatJ W t
    have h1 : Integrable (fun t => Ymat W t) μ := by
      rw [hrew]
      exact integrable_sum_finset_vec (Finset.univ : Finset (EncTriple d r)) fun j _ =>
        (integrable_coord_stdGaussian j).smul_const (YmatJ W j)
    exact h1.norm
  -- Combine via Fubini (`integral_prod_symm`)
  have hX_int : Integrable (fun p : (EncTriple d r → ℝ) × (EncTriple d r → ℝ) =>
      ‖Xmat W p.1 p.2‖) (μ.prod μ) := (integrable_Xmat_prod hd hr hW).norm
  calc
    ∫ p, ‖Xmat W p.1 p.2‖ ∂(μ.prod μ)
      = ∫ t, (∫ s, ‖Xmat W s t‖ ∂μ) ∂μ := integral_prod_symm _ hX_int
    _ ≤ ∫ t, (Real.sqrt (4 * l) * ‖Ymat W t‖) ∂μ :=
        integral_mono hX_int.integral_prod_right (hY_int.const_mul _) htropp1
    _ = Real.sqrt (4 * l) * ∫ t, ‖Ymat W t‖ ∂μ := integral_const_mul _ _
    _ ≤ Real.sqrt (4 * l) * Real.sqrt (10 * l / regFloor d r) :=
        mul_le_mul_of_nonneg_left htropp2 (Real.sqrt_nonneg _)
    _ = Real.sqrt ((4 * l) * (10 * l / regFloor d r)) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ = Real.sqrt (40 * l ^ 2 * h ^ 2 / (d : ℝ)) := by
        congr 1; unfold regFloor; field_simp [hh_pos.ne', hd_pos.ne']; ring
    _ = Real.sqrt 40 * h * l / Real.sqrt (d : ℝ) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity), Real.sqrt_sq hl_pos.le, Real.sqrt_sq hh_pos.le]
        ring

/-- Elementary L² Jensen inequality on a probability space:
if `f` and `f²` are integrable, then `(∫ f dμ)² ≤ ∫ f² dμ`. -/
lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  set m := ∫ ω, f ω ∂μ
  have hsub_int : Integrable (fun ω => (f ω - m) ^ 2) μ := by
    have hrew : (fun ω => (f ω - m) ^ 2) = fun ω => (f ω) ^ 2 - 2 * m * f ω + m ^ 2 := by
      funext ω; ring
    rw [hrew]
    exact (hf2.sub (hf.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hnn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hexp : ∫ ω, (f ω - m) ^ 2 ∂μ = (∫ ω, (f ω) ^ 2 ∂μ) - m ^ 2 := by
    have hrew : (fun ω => (f ω - m) ^ 2) = fun ω => ((f ω) ^ 2 - 2 * m * f ω) + m ^ 2 := by
      funext ω; ring
    rw [hrew, integral_add (f := fun ω => (f ω) ^ 2 - 2 * m * f ω) (g := fun _ => m ^ 2)
        (hf2.sub (hf.const_mul (2 * m))) (integrable_const (m ^ 2)),
        integral_sub (f := fun ω => (f ω) ^ 2) (g := fun ω => 2 * m * f ω)
        hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    change (∫ ω, (f ω) ^ 2 ∂μ) - 2 * m * m + m ^ 2 = (∫ ω, (f ω) ^ 2 ∂μ) - m ^ 2
    ring
  linarith

/-- **Step 4 Regularized Residual Width Bound**:
`𝔼_g[Z(g)] ≤ 8 d^{1/4} √(h ln(2h))`. -/
theorem step4_remSet_expectation_bound {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) (hTropp : TroppMGS) :
    ∫ g, sosSupOn (remSet W) W g ∂(stdGaussianMeasure (EncTriple d r)) ≤
      8 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) := by
  let μ := stdGaussianMeasure (EncTriple d r)
  let h : ℝ := (hCard d r : ℝ)
  let l : ℝ := Real.log (2 * h)
  have hb := hCard_bounds hd hr
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hh_pos : 0 < h := by dsimp only [h]; exact_mod_cast (by omega : 0 < hCard d r)
  have hl_pos : 0 < l := lt_trans zero_lt_one hb.2.2
  have hZ_int : Integrable (fun g => sosSupOn (remSet W) W g) μ :=
    integrable_sosSupOn hr (remSet W) W
  have hRHS_int : Integrable (fun g => 2 * (d : ℝ) + 4 * (d : ℝ) * ‖deltaX W g‖) μ :=
    (integrable_const _).add ((integrable_deltaX_norm hd hr hW).const_mul _)
  have hZ2_pt : ∀ g, (sosSupOn (remSet W) W g) ^ 2 ≤ 2 * (d : ℝ) + 4 * (d : ℝ) * ‖deltaX W g‖ :=
    fun g => le_trans (step3_pointwise_Z_sq_bound hd hr hW g).1
      (step3_pointwise_Z_sq_bound hd hr hW g).2
  have hZ2_int : Integrable (fun g => (sosSupOn (remSet W) W g) ^ 2) μ := by
    refine Integrable.mono' hRHS_int
      ((continuous_sosSupOn hr (remSet W) W).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hZ2_pt g
  -- Bound `∫ Z²` via Step 3 + Step 4 decoupling + Two-Tropp
  have hZ2_le : ∫ g, (sosSupOn (remSet W) W g) ^ 2 ∂μ ≤
      64 * Real.sqrt (d : ℝ) * h * l := by
    have hstep1 : ∫ g, (sosSupOn (remSet W) W g) ^ 2 ∂μ ≤
        2 * (d : ℝ) + 4 * (d : ℝ) * ∫ g, ‖deltaX W g‖ ∂μ := by
      calc
        ∫ g, (sosSupOn (remSet W) W g) ^ 2 ∂μ
          ≤ ∫ g, (2 * (d : ℝ) + 4 * (d : ℝ) * ‖deltaX W g‖) ∂μ :=
            integral_mono hZ2_int hRHS_int hZ2_pt
        _ = 2 * (d : ℝ) + 4 * (d : ℝ) * ∫ g, ‖deltaX W g‖ ∂μ := by
            rw [integral_add (integrable_const _) ((integrable_deltaX_norm hd hr hW).const_mul _),
                integral_const, integral_const_mul]
            simp [μ]
    have hdec := step4_jensen_decoupling_bound hd hr hW
    have htr := step4_decoupled_X_expectation_bound hd hr hW hTropp
    have hsqrt_d : (d : ℝ) / Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hd_pos).ne', Real.mul_self_sqrt hd_pos.le]
    have h8sqrt40 : 8 * Real.sqrt 40 ≤ 51 := by
      have : (8 * Real.sqrt 40) ^ 2 ≤ 51 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 40)]; norm_num
      nlinarith [Real.sqrt_nonneg 40]
    have hd_lt_h : (d : ℝ) ≤ h := by dsimp only [h]; exact_mod_cast hb.2.1.le
    have h1_le_sd : 1 ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ d))
    have h2d_le : 2 * (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) * h * l := by
      have h1 : (d : ℝ) ≤ Real.sqrt (d : ℝ) * h := by nlinarith
      have h2 : Real.sqrt (d : ℝ) * h ≤ Real.sqrt (d : ℝ) * h * l := by
        have := hb.2.2; nlinarith [mul_pos (Real.sqrt_pos.mpr hd_pos) hh_pos]
      linarith
    have hterm2 : 4 * (d : ℝ) * ∫ g, ‖deltaX W g‖ ∂μ ≤
        8 * Real.sqrt 40 * Real.sqrt (d : ℝ) * h * l := by
      have h1 : 4 * (d : ℝ) * ∫ g, ‖deltaX W g‖ ∂μ ≤
          4 * (d : ℝ) * (2 * (Real.sqrt 40 * h * l / Real.sqrt (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_trans hdec (mul_le_mul_of_nonneg_left htr (by norm_num)))
          (by positivity)
      refine le_trans h1 (le_of_eq ?_)
      calc
        4 * (d : ℝ) * (2 * (Real.sqrt 40 * h * l / Real.sqrt (d : ℝ)))
          = 8 * Real.sqrt 40 * ((d : ℝ) / Real.sqrt (d : ℝ)) * h * l := by ring
        _ = 8 * Real.sqrt 40 * Real.sqrt (d : ℝ) * h * l := by rw [hsqrt_d]
    have hsdhl_nn : 0 ≤ Real.sqrt (d : ℝ) * h * l := by positivity
    nlinarith [hstep1, hterm2, h2d_le, h8sqrt40, hsdhl_nn]
  -- Apply L² Jensen: `(∫ Z)² ≤ ∫ Z² ≤ 64 √d h l = (8 d^{1/4} √(h l))²`
  have hZ_nn : 0 ≤ ∫ g, sosSupOn (remSet W) W g ∂μ :=
    integral_nonneg fun g => sosSupOn_nonneg hr (remSet W) W g
  have hsq : (∫ g, sosSupOn (remSet W) W g ∂μ) ^ 2 ≤
      (8 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (h * l)) ^ 2 := by
    have hd_rpow : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (d : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
      norm_num
    calc
      (∫ g, sosSupOn (remSet W) W g ∂μ) ^ 2
        ≤ ∫ g, (sosSupOn (remSet W) W g) ^ 2 ∂μ := sq_integral_le_integral_sq hZ_int hZ2_int
      _ ≤ 64 * Real.sqrt (d : ℝ) * h * l := hZ2_le
      _ = (8 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (h * l)) ^ 2 := by
          rw [mul_pow, mul_pow, hd_rpow, Real.sq_sqrt (mul_nonneg hh_pos.le hl_pos.le)]
          ring
  have hrhs_nn : 0 ≤ 8 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (h * l) := by positivity
  nlinarith [hsq, hZ_nn, hrhs_nn]

/-- The weighted degree-`4r` SoS Gaussian width functional on `ScopeSet d (2*r+1) → ℝ`:
`sosWidth W g := sup_{Y ∈ 𝒦_{SoS, 4r}^{(2r+1)}} ∑_{U ∈ 𝒬_{≤ 2r+1}} √(W_U) g_U Y_U`. -/
noncomputable def sosWidth {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (g : ScopeSet d (2 * r + 1) → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ Y : ScopeSet d (2 * r + 1) → ℝ,
    InKSoS d (2 * r + 1) (2 * r) Y ∧
    v = ∑ U : ScopeSet d (2 * r + 1), Real.sqrt (W U) * g U * Y U }

lemma sosWidth_comp_encode {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ)
    (g : EncTriple d r → ℝ) :
    sosWidth W (fun U => g (encodeScope d r U)) = sosSupOn Finset.univ W g := by
  unfold sosWidth sosSupOn
  congr 1; ext v; simp

/-- **Theorem 1 (Uniform Weighted SoS Width via Two Matrix Gaussian Series)**
(Theorem 1 of `prob01_book.tex`):
Let `k = 2r + 1 ≥ 3` (`r ≥ 1`), `d ≥ 2`, and let `W` be ANY probability distribution over
`ScopeSet d (2r + 1)` (`𝒬_{≤ k}`). Assuming Grothendieck's inequality (`GrothendieckBound`)
and Tropp's Matrix Gaussian Series inequality (`TroppMGS`),
`𝔼_{g ~ 𝒩(0, I)} [sup_{Y ∈ 𝒦_{SoS, 4r}^{(k)}} ∑_{U} √(W_U) g_U Y_U] ≤ 14 d^{1/4} √(h ln(2h))`,
where `h = ∑_{j=0}^r C(d, j)`. -/
theorem theorem1_uniform_weighted_sos_width {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    (hG : GrothendieckBound) (hTropp : TroppMGS) :
    ∫ g : ScopeSet d (2 * r + 1) → ℝ, sosWidth W g
        ∂(stdGaussianMeasure (ScopeSet d (2 * r + 1))) ≤
      14 * (d : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) := by
  let μE := stdGaussianMeasure (EncTriple d r)
  let μQ := stdGaussianMeasure (ScopeSet d (2 * r + 1))
  let h : ℝ := (hCard d r : ℝ)
  let l : ℝ := Real.log (2 * h)
  have hb := hCard_bounds hd hr
  have hh_pos : 0 < h := by dsimp only [h]; exact_mod_cast (by omega : 0 < hCard d r)
  have hl_gt1 : 1 < l := hb.2.2
  -- Step 1: Pull back from `μQ` to `μE` via the injective canonical encoding `encodeScope d r`
  have hmap : Measure.map (fun g : EncTriple d r → ℝ => fun U => g (encodeScope d r U)) μE = μQ :=
    map_precomp_stdGaussian (encodeScope_injective d r)
  have hcont_width : Continuous (fun g : ScopeSet d (2 * r + 1) → ℝ => sosWidth W g) := by
    let dec : EncTriple d r → Option (ScopeSet d (2 * r + 1)) := fun e =>
      if h : ∃ U, encodeScope d r U = e then some h.choose else none
    let lift : (ScopeSet d (2 * r + 1) → ℝ) → (EncTriple d r → ℝ) := fun g e =>
      match dec e with
      | some U => g U
      | none => 0
    have hlift_cont : Continuous lift := by
      refine continuous_pi fun e => ?_
      dsimp only [lift]
      cases hde : dec e with
      | none => exact continuous_const
      | some U => exact continuous_apply U
    have hcomp_eq : (fun g : ScopeSet d (2 * r + 1) → ℝ => sosWidth W g) =
        (fun g' => sosSupOn Finset.univ W g') ∘ lift := by
      funext g
      change sosWidth W g = sosSupOn Finset.univ W (lift g)
      rw [← sosWidth_comp_encode]
      congr 1; funext U
      dsimp only [lift, dec]
      have hex : ∃ U', encodeScope d r U' = encodeScope d r U := ⟨U, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg g (encodeScope_injective d r hex.choose_spec).symm
    rw [hcomp_eq]
    exact (continuous_sosSupOn hr Finset.univ W).comp hlift_cont
  have hpre_meas : Measurable (fun g : EncTriple d r → ℝ => fun U => g (encodeScope d r U)) :=
    measurable_pi_iff.mpr fun U => measurable_pi_apply (encodeScope d r U)
  have hpull : ∫ g, sosWidth W g ∂μQ = ∫ g, sosSupOn Finset.univ W g ∂μE := by
    rw [← hmap, integral_map hpre_meas.aemeasurable hcont_width.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => sosWidth_comp_encode W g)
  rw [hpull]
  -- Steps 2–4: partition `Finset.univ = peelSetAB ∪ peelSetAC ∪ remSet`
  have hint_univ := integrable_sosSupOn hr Finset.univ W
  have hint_AB := integrable_sosSupOn hr (peelSetAB W) W
  have hint_AC := integrable_sosSupOn hr (peelSetAC W) W
  have hint_rem := integrable_sosSupOn hr (remSet W) W
  have hpart_int : ∫ g, sosSupOn Finset.univ W g ∂μE ≤
      (∫ g, sosSupOn (peelSetAB W) W g ∂μE) +
      (∫ g, sosSupOn (peelSetAC W) W g ∂μE) +
      (∫ g, sosSupOn (remSet W) W g ∂μE) := by
    calc
      ∫ g, sosSupOn Finset.univ W g ∂μE
        ≤ ∫ g, (sosSupOn (peelSetAB W) W g + sosSupOn (peelSetAC W) W g +
            sosSupOn (remSet W) W g) ∂μE :=
          integral_mono hint_univ ((hint_AB.add hint_AC).add hint_rem)
            (sosSupOn_partition_le hr W)
      _ = (∫ g, sosSupOn (peelSetAB W) W g ∂μE) +
          (∫ g, sosSupOn (peelSetAC W) W g ∂μE) +
          (∫ g, sosSupOn (remSet W) W g ∂μE) := by
          rw [integral_add
              (f := fun g => sosSupOn (peelSetAB W) W g + sosSupOn (peelSetAC W) W g)
              (g := fun g => sosSupOn (remSet W) W g) (hint_AB.add hint_AC) hint_rem,
            integral_add
              (f := fun g => sosSupOn (peelSetAB W) W g)
              (g := fun g => sosSupOn (peelSetAC W) W g) hint_AB hint_AC]
  have hAB := peelAB_expectation_bound hd hr hW hG
  have hAC := peelAC_expectation_bound hd hr hW hG
  have hrem := step4_remSet_expectation_bound hd hr hW hTropp
  have hsqrt_le : Real.sqrt h ≤ Real.sqrt (h * l) :=
    Real.sqrt_le_sqrt (by nlinarith [hh_pos, hl_gt1])
  have hd_rpow_nn : 0 ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  calc
    ∫ g, sosSupOn Finset.univ W g ∂μE
      ≤ (∫ g, sosSupOn (peelSetAB W) W g ∂μE) +
        (∫ g, sosSupOn (peelSetAC W) W g ∂μE) +
        (∫ g, sosSupOn (remSet W) W g ∂μE) := hpart_int
    _ ≤ 3 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt h +
        3 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt h +
        8 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (h * l) := by linarith
    _ ≤ 3 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (h * l) +
        3 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (h * l) +
        8 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (h * l) := by
        nlinarith [mul_le_mul_of_nonneg_left hsqrt_le hd_rpow_nn]
    _ = 14 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (h * l) := by ring

/-- **Theorem 1 Specialization to `k = 3` (`r = 1`, `h = d + 1`)**:
for `d ≥ 2` and any probability distribution `W` on `ScopeSet d 3`,
`𝔼_g [sup_{Y ∈ 𝒦_{SoS, 4}^{(3)}} ∑_{U} √(W_U) g_U Y_U] ≤ 20 d^{3/4} √(ln(2d))`. -/
theorem theorem1_k3_bound {d : ℕ} (hd : 2 ≤ d)
    {W : ScopeSet d 3 → ℝ} (hW : IsProbDist W)
    (hG : GrothendieckBound) (hTropp : TroppMGS) :
    ∫ g : ScopeSet d 3 → ℝ, sosWidth (d := d) (r := 1) W g
        ∂(stdGaussianMeasure (ScopeSet d 3)) ≤
      20 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (Real.log (2 * (d : ℝ))) := by
  have h1 := theorem1_uniform_weighted_sos_width (d := d) (r := 1) hd le_rfl hW hG hTropp
  rw [hCard_one d] at h1
  refine le_trans h1 ?_
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := by
    apply Real.log_pos; linarith
  -- Key elementary inequality: `3 ln(2d + 2) ≤ 4 ln(2d)` since `(2d + 2)^3 ≤ 27 d^3 ≤ 16 d^4 = (2d)^4`
  have hlog_ratio : Real.log (2 * ((d + 1 : ℕ) : ℝ)) ≤ (4 / 3 : ℝ) * Real.log (2 * (d : ℝ)) := by
    have hpow : (2 * ((d + 1 : ℕ) : ℝ)) ^ 3 ≤ (2 * (d : ℝ)) ^ 4 := by
      push_cast
      have h1 : 2 * ((d : ℝ) + 1) ≤ 3 * (d : ℝ) := by linarith
      have h2 : (2 * ((d : ℝ) + 1)) ^ 3 ≤ (3 * (d : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have h3 : (3 * (d : ℝ)) ^ 3 ≤ (2 * (d : ℝ)) ^ 4 := by
        have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := pow_pos hd_pos 3
        have hstep : 27 * (d : ℝ) ^ 3 ≤ 16 * (d : ℝ) * (d : ℝ) ^ 3 := by nlinarith [hd_ge2, hd3]
        calc
          (3 * (d : ℝ)) ^ 3 = 27 * (d : ℝ) ^ 3 := by ring
          _ ≤ 16 * (d : ℝ) * (d : ℝ) ^ 3 := hstep
          _ = (2 * (d : ℝ)) ^ 4 := by ring
      exact le_trans h2 h3
    have hlog_pow := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    rw [Nat.cast_add, Nat.cast_one]
    norm_num at hlog_pow
    linarith
  have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (d : ℝ) := by push_cast; linarith
  have hprod_le : 196 * (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ))) ≤
      400 * ((d : ℝ) * Real.log (2 * (d : ℝ))) := by
    have hlog_nn : 0 ≤ Real.log (2 * ((d + 1 : ℕ) : ℝ)) := by
      apply Real.log_nonneg; push_cast; linarith
    have hstep : ((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ)) ≤
        ((3 / 2 : ℝ) * (d : ℝ)) * ((4 / 3 : ℝ) * Real.log (2 * (d : ℝ))) :=
      mul_le_mul hd1_le hlog_ratio hlog_nn (by positivity)
    nlinarith [mul_pos hd_pos hlog2d_pos]
  have hsqrt_le : 14 * Real.sqrt (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ))) ≤
      20 * Real.sqrt (d : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ))) := by
    have hlhs_nn : 0 ≤ 14 * Real.sqrt (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ))) := by
      positivity
    have hrhs_nn : 0 ≤ 20 * Real.sqrt (d : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ))) := by
      positivity
    have hsq : (14 * Real.sqrt (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ)))) ^ 2 ≤
        (20 * Real.sqrt (d : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ)))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_nonneg (by push_cast; linarith))),
          Real.sq_sqrt hd_pos.le, Real.sq_sqrt hlog2d_pos.le]
      linarith
    nlinarith
  have hd_rpow : (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (d : ℝ) = (d : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]
    norm_num
  calc
    14 * (d : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ)))
      = (d : ℝ) ^ ((1 : ℝ) / 4) *
          (14 * Real.sqrt (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ)))) := by ring
    _ ≤ (d : ℝ) ^ ((1 : ℝ) / 4) *
          (20 * Real.sqrt (d : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = 20 * ((d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (d : ℝ)) * Real.sqrt (Real.log (2 * (d : ℝ))) := by
        ring
    _ = 20 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (Real.log (2 * (d : ℝ))) := by rw [hd_rpow]

end StepFourAndTheoremOne

/-! ### Section 5: Corollary 1 — Semi-Random Odd `k`-XOR Strong Refutation at `1/ε²` -/

section CorollaryOne

open scoped Classical

/-! #### 5.1 Rademacher Signs, `k`-XOR Value & Degree-`4r` SoS Refutation -/

/-- Sign map `Bool → {±1} ⊂ ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

lemma rademacherSign_abs (b : Bool) : |rademacherSign b| = 1 := by
  cases b <;> simp [rademacherSign]

lemma rademacherSign_sq (b : Bool) : (rademacherSign b) ^ 2 = 1 := by
  cases b <;> simp [rademacherSign]

lemma rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by
  cases b <;> simp [rademacherSign]

/-- Uniform distribution on `Fin m → Bool` (i.i.d. Rademacher signs `ξ ~ Unif({±1}^m)`). -/
noncomputable def rademacherPMF (m : ℕ) : PMF (Fin m → Bool) :=
  PMF.ofFintype (fun _ : Fin m → Bool => ((2 : ℝ≥0∞) ^ m)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by positivity)
          (ENNReal.pow_ne_top (by simp))])

/-- Probability measure on `Fin m → Bool` induced by `rademacherPMF m`. -/
noncomputable def rademacherMeasure (m : ℕ) : Measure (Fin m → Bool) :=
  (rademacherPMF m).toMeasure

instance instIsProbabilityMeasureRademacher (m : ℕ) :
    IsProbabilityMeasure (rademacherMeasure m) :=
  PMF.toMeasure.isProbabilityMeasure (rademacherPMF m)

/-- Exact finite-average formula for integration against `rademacherMeasure m`. -/
lemma integral_rademacherMeasure (m : ℕ) (f : (Fin m → Bool) → ℝ) :
    ∫ ξ, f ξ ∂(rademacherMeasure m) =
      (1 / (2 : ℝ) ^ m) * ∑ ξ : Fin m → Bool, f ξ := by
  rw [integral_fintype (Integrable.of_finite)]
  have hterm : ∀ ξ : Fin m → Bool,
      ((rademacherMeasure m).real {ξ}) • f ξ = (1 / (2 : ℝ) ^ m) * f ξ := by
    intro ξ
    unfold rademacherMeasure rademacherPMF
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [smul_eq_mul, one_div]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Exact counting probability formula under `rademacherMeasure m`. -/
lemma rademacherMeasure_real_setOf (m : ℕ) (P : (Fin m → Bool) → Prop) :
    (rademacherMeasure m).real { ξ | P ξ } =
      ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ m := by
  unfold rademacherMeasure
  rw [Measure.real, PMF.toMeasure_apply_fintype]
  have hsum : ∑ ξ : Fin m → Bool, ({ ξ | P ξ }.indicator (rademacherPMF m) ξ) =
      ∑ _ξ ∈ Finset.univ.filter P, ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases h : P ξ
    · simp [h, rademacherPMF]
    · simp [h]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv]

/-- Linear SoS supremum functional for clause list `e : Fin m → ScopeSet d (2*r+1)` and
weights `c : Fin m → ℝ`:
`xorZ e c := sup_{Y ∈ 𝒦_{SoS, 4r}^{(2r+1)}} ∑_{j=1}^m c_j Y_{e_j}`. -/
noncomputable def xorZ {d r m : ℕ} (e : Fin m → ScopeSet d (2 * r + 1)) (c : Fin m → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ Y : ScopeSet d (2 * r + 1) → ℝ,
    InKSoS d (2 * r + 1) (2 * r) Y ∧ v = ∑ j : Fin m, c j * Y (e j) }

/-- True maximum fraction of satisfied clauses in the `k`-XOR instance `(e, ξ)`:
`val(ℐ) = max_{y ∈ {±1}^d} (1/m) ∑_{j=1}^m (1 + ξ_j y_{e_j}) / 2`. -/
noncomputable def xorVal {d r m : ℕ} (e : Fin m → ScopeSet d (2 * r + 1))
    (ξ : Fin m → Bool) : ℝ :=
  1 / 2 +
    (sSup { v : ℝ | ∃ y : Fin d → Bool,
      v = ∑ j : Fin m, rademacherSign (ξ j) *
        (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1) }) / (2 * (m : ℝ))

/-- Per-assignment indicator bridge for `k`-XOR satisfaction fraction:
for `m ≥ 1` and every `y : Fin d → Bool`, the fraction of clauses satisfied by `y` equals
`1/2 + (∑_j ξ_j ∏_{i ∈ e_j} y_i) / (2m)`. -/
lemma xorSatFraction_eq {d r m : ℕ} (hm : 1 ≤ m)
    (e : Fin m → ScopeSet d (2 * r + 1)) (ξ : Fin m → Bool) (y : Fin d → Bool) :
    (1 / (m : ℝ)) *
        ∑ j : Fin m,
          (if (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1) = rademacherSign (ξ j) then (1 : ℝ) else 0) =
      1 / 2 +
        (∑ j : Fin m, rademacherSign (ξ j) * (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1)) /
          (2 * (m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j : Fin m,
      (if (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1) = rademacherSign (ξ j) then (1 : ℝ) else 0) =
        (1 + rademacherSign (ξ j) * (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1)) / 2 := by
    intro j
    have hprod_pm : (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1) = 1 ∨
        (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1) = -1 := by
      have hsq : (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_eq_one fun i _ => by cases y i <;> norm_num
      exact sq_eq_one_iff.mp hsq
    rcases hprod_pm with hp | hp <;> cases hξ : ξ j <;> simp [hp, rademacherSign] <;> norm_num
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hm_ne]

/-- Exact equivalence between `xorVal e ξ` and the maximum fraction of satisfied clauses
`max_{y ∈ {±1}^d} (1/m) ∑_{j=1}^m 1[∏_{i ∈ e_j} y_i = ξ_j]` (Corollary 1 of `prob01_book.tex`). -/
theorem xorVal_eq_max_sat_fraction {d r m : ℕ} (hm : 1 ≤ m)
    (e : Fin m → ScopeSet d (2 * r + 1)) (ξ : Fin m → Bool) :
    xorVal e ξ =
      sSup { v : ℝ | ∃ y : Fin d → Bool,
        v = (1 / (m : ℝ)) *
          ∑ j : Fin m,
            if (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1) = rademacherSign (ξ j) then (1 : ℝ) else 0 } := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  let S₁ : Set ℝ := { v : ℝ | ∃ y : Fin d → Bool,
    v = ∑ j : Fin m, rademacherSign (ξ j) * (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1) }
  let S₂ : Set ℝ := { v : ℝ | ∃ y : Fin d → Bool,
    v = (1 / (m : ℝ)) * ∑ j : Fin m,
      if (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1) = rademacherSign (ξ j) then (1 : ℝ) else 0 }
  have hS1_ne : S₁.Nonempty := ⟨_, fun _ => true, rfl⟩
  have hS2_ne : S₂.Nonempty := ⟨_, fun _ => true, rfl⟩
  have hS1_bdd : BddAbove S₁ := by
    refine ⟨(m : ℝ), ?_⟩
    rintro _ ⟨y, rfl⟩
    calc ∑ j : Fin m, rademacherSign (ξ j) * (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1)
        ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          have hp : |∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1| = 1 := by
            rw [Finset.abs_prod]
            exact Finset.prod_eq_one fun i _ => by cases y i <;> simp
          calc rademacherSign (ξ j) * (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1)
              ≤ |rademacherSign (ξ j) * (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1)| := le_abs_self _
            _ = |rademacherSign (ξ j)| * |∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1| := abs_mul _ _
            _ = 1 := by rw [rademacherSign_abs, hp, mul_one]
      _ = (m : ℝ) := by simp
  have hS2_bdd : BddAbove S₂ := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hsum : ∑ j : Fin m,
        (if (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1) = rademacherSign (ξ j) then (1 : ℝ) else 0) ≤
        (m : ℝ) := by
      calc _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
        _ = (m : ℝ) := by simp
    calc (1 / (m : ℝ)) * _ ≤ (1 / (m : ℝ)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp [hm_pos.ne']
  unfold xorVal
  change 1 / 2 + sSup S₁ / (2 * (m : ℝ)) = sSup S₂
  apply le_antisymm
  · have hle : sSup S₁ ≤ (sSup S₂ - 1 / 2) * (2 * (m : ℝ)) := by
      refine csSup_le hS1_ne ?_
      rintro _ ⟨y, rfl⟩
      have hmem : (1 / 2 : ℝ) +
          (∑ j : Fin m, rademacherSign (ξ j) * (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1)) /
            (2 * (m : ℝ)) ∈ S₂ :=
        ⟨y, (xorSatFraction_eq hm e ξ y).symm⟩
      have h := le_csSup hS2_bdd hmem
      have h1 : (∑ j : Fin m, rademacherSign (ξ j) * (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1)) /
          (2 * (m : ℝ)) ≤ sSup S₂ - 1 / 2 := by linarith
      exact (div_le_iff₀ h2m_pos).mp h1
    have hdiv := (div_le_iff₀ h2m_pos).mpr hle
    linarith
  · refine csSup_le hS2_ne ?_
    rintro _ ⟨y, rfl⟩
    rw [xorSatFraction_eq hm e ξ y]
    have hmem : (∑ j : Fin m, rademacherSign (ξ j) * (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1)) ∈ S₁ :=
      ⟨y, rfl⟩
    have h := le_csSup hS1_bdd hmem
    have hdiv := div_le_div_of_nonneg_right h h2m_pos.le
    linarith

/-- Degree-`4r` SoS refutation upper bound `alg(ℐ) = 1/2 + Z(ξ) / (2m)`. -/
noncomputable def xorAlg {d r m : ℕ} (e : Fin m → ScopeSet d (2 * r + 1))
    (ξ : Fin m → Bool) : ℝ :=
  1 / 2 + xorZ e (fun j => rademacherSign (ξ j)) / (2 * (m : ℝ))

lemma xorZ_nonempty {d r m : ℕ} (_hr : 1 ≤ r)
    (e : Fin m → ScopeSet d (2 * r + 1)) (c : Fin m → ℝ) :
    { v : ℝ | ∃ Y : ScopeSet d (2 * r + 1) → ℝ,
      InKSoS d (2 * r + 1) (2 * r) Y ∧ v = ∑ j : Fin m, c j * Y (e j) }.Nonempty :=
  ⟨0, fun _ => 0, inKSoS_zero d (2 * r + 1) (2 * r), by simp⟩

lemma xorZ_bddAbove {d r m : ℕ} (hr : 1 ≤ r)
    (e : Fin m → ScopeSet d (2 * r + 1)) (c : Fin m → ℝ) :
    BddAbove { v : ℝ | ∃ Y : ScopeSet d (2 * r + 1) → ℝ,
      InKSoS d (2 * r + 1) (2 * r) Y ∧ v = ∑ j : Fin m, c j * Y (e j) } := by
  refine ⟨∑ j : Fin m, |c j|, ?_⟩
  rintro v ⟨Y, hY, rfl⟩
  refine Finset.sum_le_sum fun j _ => ?_
  have habs := inKSoS_abs_le_one (by omega : 2 * r + 1 ≤ 2 * (2 * r)) hY (e j)
  calc
    c j * Y (e j) ≤ |c j * Y (e j)| := le_abs_self _
    _ = |c j| * |Y (e j)| := abs_mul _ _
    _ ≤ |c j| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = |c j| := mul_one _

lemma le_xorZ {d r m : ℕ} (hr : 1 ≤ r) (e : Fin m → ScopeSet d (2 * r + 1)) (c : Fin m → ℝ)
    {Y : ScopeSet d (2 * r + 1) → ℝ} (hY : InKSoS d (2 * r + 1) (2 * r) Y) :
    ∑ j : Fin m, c j * Y (e j) ≤ xorZ e c :=
  le_csSup (xorZ_bddAbove hr e c) ⟨Y, hY, rfl⟩

lemma xorZ_le {d r m : ℕ} (hr : 1 ≤ r) (e : Fin m → ScopeSet d (2 * r + 1)) (c : Fin m → ℝ)
    {B : ℝ} (hB : ∀ Y, InKSoS d (2 * r + 1) (2 * r) Y → ∑ j : Fin m, c j * Y (e j) ≤ B) :
    xorZ e c ≤ B :=
  csSup_le (xorZ_nonempty hr e c) fun _ ⟨Y, hY, hv⟩ => hv ▸ hB Y hY

lemma xorZ_nonneg {d r m : ℕ} (hr : 1 ≤ r) (e : Fin m → ScopeSet d (2 * r + 1)) (c : Fin m → ℝ) :
    0 ≤ xorZ e c := by
  simpa using le_xorZ hr e c (inKSoS_zero d (2 * r + 1) (2 * r))

/-- Lipschitz / bounded-differences property of `xorZ`:
`|xorZ e c - xorZ e c'| ≤ ∑_j |c j - c' j|`. -/
lemma abs_xorZ_sub_le {d r m : ℕ} (hr : 1 ≤ r)
    (e : Fin m → ScopeSet d (2 * r + 1)) (c c' : Fin m → ℝ) :
    |xorZ e c - xorZ e c'| ≤ ∑ j : Fin m, |c j - c' j| := by
  have hdir : ∀ a b : Fin m → ℝ, xorZ e a - xorZ e b ≤ ∑ j : Fin m, |a j - b j| := by
    intro a b
    have hle : xorZ e a ≤ xorZ e b + ∑ j : Fin m, |a j - b j| := by
      refine xorZ_le hr e a fun Y hY => ?_
      have hsub : ∑ j : Fin m, a j * Y (e j) - ∑ j : Fin m, b j * Y (e j) ≤
          ∑ j : Fin m, |a j - b j| := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have habs := inKSoS_abs_le_one (by omega : 2 * r + 1 ≤ 2 * (2 * r)) hY (e j)
        calc
          a j * Y (e j) - b j * Y (e j) = (a j - b j) * Y (e j) := by ring
          _ ≤ |(a j - b j) * Y (e j)| := le_abs_self _
          _ = |a j - b j| * |Y (e j)| := abs_mul _ _
          _ ≤ |a j - b j| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
          _ = |a j - b j| := mul_one _
      linarith [le_xorZ hr e b hY]
    linarith
  rw [abs_le]
  constructor
  · have h := hdir c' c
    have hsym : ∑ j : Fin m, |c' j - c j| = ∑ j : Fin m, |c j - c' j| :=
      Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
    linarith
  · exact hdir c c'

/-- Continuity of `c ↦ xorZ e c`. -/
lemma continuous_xorZ {d r m : ℕ} (hr : 1 ≤ r) (e : Fin m → ScopeSet d (2 * r + 1)) :
    Continuous (xorZ e) := by
  rw [Metric.continuous_iff]
  intro c ε hε
  by_cases hm : m = 0
  · refine ⟨1, one_pos, fun c' _ => ?_⟩
    subst hm
    have h0 := abs_xorZ_sub_le hr e c' c
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
    rw [Real.dist_eq]; linarith
  · refine ⟨ε / ((m : ℝ) + 1), by positivity, fun c' hc' => ?_⟩
    rw [Real.dist_eq]
    have h1 := abs_xorZ_sub_le hr e c' c
    have h2 : ∑ j : Fin m, |c' j - c j| ≤ (m : ℝ) * (ε / ((m : ℝ) + 1)) := by
      have hpt : ∀ j : Fin m, |c' j - c j| ≤ ε / ((m : ℝ) + 1) := fun j => by
        have hdj := dist_le_pi_dist c' c j
        rw [Real.dist_eq] at hdj
        exact le_trans hdj hc'.le
      calc
        ∑ j : Fin m, |c' j - c j|
          ≤ ∑ _j : Fin m, (ε / ((m : ℝ) + 1)) := Finset.sum_le_sum fun j _ => hpt j
        _ = (m : ℝ) * (ε / ((m : ℝ) + 1)) := by simp
    have hlt : (m : ℝ) * (ε / ((m : ℝ) + 1)) < ε := by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hm1]
      nlinarith
    exact lt_of_le_of_lt (le_trans h1 h2) hlt

lemma integrable_xorZ_stdGaussian {d r m : ℕ} (hr : 1 ≤ r)
    (e : Fin m → ScopeSet d (2 * r + 1)) :
    Integrable (xorZ e) (stdGaussianMeasure (Fin m)) := by
  have hdom : Integrable (fun g : Fin m → ℝ => ∑ j : Fin m, |g j|) (stdGaussianMeasure (Fin m)) :=
    integrable_sum_finset (Finset.univ : Finset (Fin m)) fun j _ =>
      (integrable_coord_stdGaussian j).abs
  refine Integrable.mono' hdom (continuous_xorZ hr e).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (xorZ_nonneg hr e g)]
  exact xorZ_le hr e g fun Y hY => Finset.sum_le_sum fun j _ => by
    have habs := inKSoS_abs_le_one (by omega : 2 * r + 1 ≤ 2 * (2 * r)) hY (e j)
    calc
      g j * Y (e j) ≤ |g j * Y (e j)| := le_abs_self _
      _ = |g j| * |Y (e j)| := abs_mul _ _
      _ ≤ |g j| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = |g j| := mul_one _

/-- **Deterministic Soundness of Corollary 1**: every Boolean assignment `y ∈ {±1}^d` yields
a feasible SoS vector `Y(y) ∈ 𝒦_{SoS, 4r}^{(2r+1)}`, so `xorVal e ξ ≤ xorAlg e ξ` for all `ξ`. -/
theorem xorVal_le_xorAlg {d r m : ℕ} (hr : 1 ≤ r)
    (e : Fin m → ScopeSet d (2 * r + 1)) (ξ : Fin m → Bool) :
    xorVal e ξ ≤ xorAlg e ξ := by
  unfold xorVal xorAlg
  have hdiv :
      (sSup { v : ℝ | ∃ y : Fin d → Bool,
        v = ∑ j : Fin m, rademacherSign (ξ j) *
          (∏ i ∈ (e j).1, if y i then (1 : ℝ) else -1) }) / (2 * (m : ℝ)) ≤
      xorZ e (fun j => rademacherSign (ξ j)) / (2 * (m : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine csSup_le ⟨∑ j : Fin m, rademacherSign (ξ j) * (∏ _i ∈ (e j).1, (1 : ℝ)),
        fun _ => true, by simp⟩ ?_
    rintro v ⟨y, rfl⟩
    let Y : ScopeSet d (2 * r + 1) → ℝ := fun U => ∏ i ∈ U.1, if y i then (1 : ℝ) else -1
    have hY : InKSoS d (2 * r + 1) (2 * r) Y :=
      inKSoS_boolean (d := d) (k := 2 * r + 1) (ℓ := 2 * r)
        (y := fun i => if y i then (1 : ℝ) else -1) (fun i => by cases y i <;> norm_num)
    exact le_xorZ hr e (fun j => rademacherSign (ξ j)) hY
  linarith

/-! #### 5.2 Exact `𝔼|g| = √(2/π)` & Rademacher-to-Gaussian Comparison -/

/-- Exact first absolute moment of a standard Gaussian:
`∫ x, |x| ∂(gaussianReal 0 1) = √(2 / π)`. -/
theorem integral_abs_gaussianReal :
    ∫ x : ℝ, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  have hdens : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [hdens, integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have hrew : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • |x|) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-x ^ 2 / 2)) := by
    funext x
    simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hrew, integral_const_mul]
  -- Prove `Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) volume` via `|x| ≤ exp(|x|)` or `memLp_id_gaussianReal`
  have hfull_int : Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) volume := by
    have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 1).integrable le_rfl).abs
    have hnn_eq : gaussianReal 0 1 =
        volume.withDensity (fun x => ((gaussianPDFReal 0 1 x).toNNReal : ℝ≥0∞)) := hdens
    rw [hnn_eq] at h1
    have hm_nn : AEMeasurable (fun x => (gaussianPDFReal 0 1 x).toNNReal) volume :=
      ((measurable_gaussianPDFReal 0 1).real_toNNReal).aemeasurable
    have h2 := (integrable_withDensity_iff_integrable_smul₀ hm_nn).mp h1
    have h3 : (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) =
        fun x : ℝ => Real.sqrt (2 * Real.pi) * ((gaussianPDFReal 0 1 x).toNNReal • |x|) := by
      funext x
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      simp only [NNReal.smul_def, smul_eq_mul]
      rw [Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _)]
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      field_simp [hne]
    rw [h3]
    exact h2.const_mul _
  have hint_pos : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Set.Ioi 0) volume := by
    refine (hfull_int.integrableOn (s := Set.Ioi 0)).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at hx
    dsimp only
    rw [abs_of_pos hx]
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2) = 1 := by
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
        have := ((hasDerivAt_pow 2 x).neg).div_const 2
        convert this using 1; ring
      have h2 := (Real.hasDerivAt_exp _).comp x h1
      have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2 / 2))
          (-(Real.exp (-x ^ 2 / 2) * (-x))) x := h2.neg
      exact h3.congr_deriv (by ring)
    have htend : Filter.Tendsto (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) Filter.atTop (nhds 0) := by
      have hlim : Filter.Tendsto (fun t : ℝ => -t ^ 2 / 2) Filter.atTop Filter.atBot := by
        have hsq : Filter.Tendsto (fun t : ℝ => t ^ 2 / 2) Filter.atTop Filter.atTop :=
          (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
        have hneg : Filter.Tendsto (fun t : ℝ => -(t ^ 2 / 2)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp hsq
        simpa [neg_div] using hneg
      have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hlim
      simpa using hexp.neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_pos htend
    simpa using hftc
  have hsplit : ∫ x : ℝ, |x| * Real.exp (-x ^ 2 / 2) =
      (∫ x in Set.Iic (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2)) +
      (∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2)) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hfull_int.integrableOn hfull_int.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ]
  have hpos_eq : ∫ x in Set.Ioi (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [← hIoi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_of_pos hx]
  have hneg_eq : ∫ x in Set.Iic (0 : ℝ), |x| * Real.exp (-x ^ 2 / 2) = 1 := by
    have hch := (integral_comp_neg_Ioi (c := (0 : ℝ))
      (f := fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2))).symm
    simp only [neg_zero, abs_neg, neg_sq] at hch
    rw [hch, hpos_eq]
  rw [hsplit, hneg_eq, hpos_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) := by
    rw [eq_div_iff hne, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    have : 2 / Real.pi * (2 * Real.pi) = (2 : ℝ) ^ 2 := by field_simp [hpi.ne']
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [hsq]; ring

/-- Sign-flipping coordinates preserves `stdGaussianMeasure ι`. -/
lemma measurePreserving_signFlip_stdGaussian {ι : Type*} [Fintype ι] (ξ : ι → Bool) :
    MeasurePreserving (fun g : ι → ℝ => fun i => rademacherSign (ξ i) * g i)
      (stdGaussianMeasure ι) (stdGaussianMeasure ι) := by
  refine ⟨measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i), ?_⟩
  unfold stdGaussianMeasure
  rw [Measure.pi_map_pi (f := fun i x => rademacherSign (ξ i) * x)
      (fun i => (measurable_const.mul measurable_id).aemeasurable)]
  congr 1; funext i
  cases h : ξ i
  · have hneg : (fun x : ℝ => rademacherSign false * x) = fun x => -x := by
      funext x; simp [rademacherSign]
    rw [hneg, gaussianReal_map_neg, neg_zero]
  · have hid : (fun x : ℝ => rademacherSign true * x) = id := by
      funext x; simp [rademacherSign]
    rw [hid, Measure.map_id]

/-- **Rademacher-to-Gaussian Comparison**:
`𝔼_ξ[Z(ξ)] ≤ √(π/2) 𝔼_g[Z(g)]`. -/
theorem rademacher_to_gaussian_comparison {d r m : ℕ} (hr : 1 ≤ r)
    (e : Fin m → ScopeSet d (2 * r + 1)) :
    ∫ ξ, xorZ e (fun j => rademacherSign (ξ j)) ∂(rademacherMeasure m) ≤
      Real.sqrt (Real.pi / 2) * ∫ g, xorZ e g ∂(stdGaussianMeasure (Fin m)) := by
  let μ := stdGaussianMeasure (Fin m)
  have hpi2 : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    have : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [Real.pi_pos.ne']
    rw [this, Real.sqrt_one]
  have habs_coord : ∀ j : Fin m, ∫ g : Fin m → ℝ, |g j| ∂μ = Real.sqrt (2 / Real.pi) := by
    intro j
    have h := MeasureTheory.integral_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1)
      (i := j) (f := fun x : ℝ => |x|) (by fun_prop)
    simpa [μ, stdGaussianMeasure, integral_abs_gaussianReal] using h
  -- Integrability of `g ↦ xorZ e (fun j => rademacherSign (ξ j) * |g j|)`
  have hint_abs : ∀ ξ : Fin m → Bool,
      Integrable (fun g : Fin m → ℝ => xorZ e (fun j => rademacherSign (ξ j) * |g j|)) μ := by
    intro ξ
    have hcont : Continuous (fun g : Fin m → ℝ => xorZ e (fun j => rademacherSign (ξ j) * |g j|)) :=
      (continuous_xorZ hr e).comp (continuous_pi fun j =>
        continuous_const.mul (continuous_abs.comp (continuous_apply j)))
    have hdom : Integrable (fun g : Fin m → ℝ => ∑ j : Fin m, |g j|) μ :=
      integrable_sum_finset (Finset.univ : Finset (Fin m)) fun j _ =>
        (integrable_coord_stdGaussian j).abs
    refine Integrable.mono' hdom hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (xorZ_nonneg hr e _)]
    refine xorZ_le hr e _ fun Y hY => Finset.sum_le_sum fun j _ => ?_
    have habs := inKSoS_abs_le_one (by omega : 2 * r + 1 ≤ 2 * (2 * r)) hY (e j)
    calc
      rademacherSign (ξ j) * |g j| * Y (e j)
        ≤ |rademacherSign (ξ j) * |g j| * Y (e j)| := le_abs_self _
      _ = |rademacherSign (ξ j)| * |g j| * |Y (e j)| := by rw [abs_mul, abs_mul, abs_abs]
      _ ≤ 1 * |g j| * 1 := by
          rw [rademacherSign_abs]
          exact mul_le_mul_of_nonneg_left habs (by positivity)
      _ = |g j| := by ring
  -- Pointwise Jensen in `ξ`: `Z(ξ) ≤ √(π/2) ∫ g, Z(ξ ⊙ |g|) ∂μ`
  have hpt : ∀ ξ : Fin m → Bool,
      xorZ e (fun j => rademacherSign (ξ j)) ≤
        Real.sqrt (Real.pi / 2) * ∫ g : Fin m → ℝ, xorZ e (fun j => rademacherSign (ξ j) * |g j|) ∂μ := by
    intro ξ
    refine xorZ_le hr e _ fun Y hY => ?_
    have hEq : ∑ j : Fin m, rademacherSign (ξ j) * Y (e j) =
        Real.sqrt (Real.pi / 2) *
          ∫ g : Fin m → ℝ, (∑ j : Fin m, (rademacherSign (ξ j) * |g j|) * Y (e j)) ∂μ := by
      rw [integral_sum_finset (Finset.univ : Finset (Fin m)) fun j _ => by
        have h1 : Integrable (fun g : Fin m → ℝ => |g j|) μ := (integrable_coord_stdGaussian j).abs
        have hrew : (fun g : Fin m → ℝ => (rademacherSign (ξ j) * |g j|) * Y (e j)) =
            fun g => (rademacherSign (ξ j) * Y (e j)) * |g j| := by funext g; ring
        rw [hrew]; exact h1.const_mul _]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrew : (fun g : Fin m → ℝ => (rademacherSign (ξ j) * |g j|) * Y (e j)) =
          fun g => (rademacherSign (ξ j) * Y (e j)) * |g j| := by funext g; ring
      rw [hrew, integral_const_mul, habs_coord j]
      calc
        rademacherSign (ξ j) * Y (e j)
          = (Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi)) *
              (rademacherSign (ξ j) * Y (e j)) := by rw [hpi2, one_mul]
        _ = Real.sqrt (Real.pi / 2) * (rademacherSign (ξ j) * Y (e j) * Real.sqrt (2 / Real.pi)) := by
            ring
    rw [hEq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine integral_mono
      (integrable_sum_finset (Finset.univ : Finset (Fin m)) fun j _ => by
        have hrew : (fun g : Fin m → ℝ => (rademacherSign (ξ j) * |g j|) * Y (e j)) =
            fun g => (rademacherSign (ξ j) * Y (e j)) * |g j| := by funext g; ring
        rw [hrew]; exact ((integrable_coord_stdGaussian j).abs).const_mul _)
      (hint_abs ξ) (fun g => le_xorZ hr e _ hY)
  -- Average over `ξ : Fin m → Bool`, re-index `ξ ↦ ξ'` per `g` to remove `|·|`, and use sign-flip invariance.
  rw [integral_rademacherMeasure]
  have havg : (1 / (2 : ℝ) ^ m) * ∑ ξ : Fin m → Bool, xorZ e (fun j => rademacherSign (ξ j)) ≤
      Real.sqrt (Real.pi / 2) *
        ((1 / (2 : ℝ) ^ m) * ∑ ξ : Fin m → Bool,
          ∫ g : Fin m → ℝ, xorZ e (fun j => rademacherSign (ξ j) * |g j|) ∂μ) := by
    have h1 : ∑ ξ : Fin m → Bool, xorZ e (fun j => rademacherSign (ξ j)) ≤
        ∑ ξ : Fin m → Bool, Real.sqrt (Real.pi / 2) *
          ∫ g : Fin m → ℝ, xorZ e (fun j => rademacherSign (ξ j) * |g j|) ∂μ :=
      Finset.sum_le_sum fun ξ _ => hpt ξ
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m)
    linarith
  refine le_trans havg (le_of_eq ?_)
  congr 1
  -- Swap finite sum over `ξ` inside `∫ g ∂μ`
  rw [← integral_sum_finset (Finset.univ : Finset (Fin m → Bool)) (fun ξ _ => hint_abs ξ)]
  -- For each fixed `g`, re-index `ξ ↦ fun j => if 0 ≤ g j then ξ j else !(ξ j)`
  have hreindex : ∀ g : Fin m → ℝ,
      ∑ ξ : Fin m → Bool, xorZ e (fun j => rademacherSign (ξ j) * |g j|) =
        ∑ ξ : Fin m → Bool, xorZ e (fun j => rademacherSign (ξ j) * g j) := by
    intro g
    let flip : (Fin m → Bool) → (Fin m → Bool) := fun ξ j => if 0 ≤ g j then ξ j else !(ξ j)
    have hinv : Function.Involutive flip := by
      intro ξ; funext j; dsimp only [flip]; split_ifs <;> simp
    refine Fintype.sum_equiv hinv.toPerm _ _ fun ξ => ?_
    congr 1; funext j
    dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, flip]
    split_ifs with h0
    · rw [abs_of_nonneg h0]
    · have hlt : g j < 0 := lt_of_not_ge h0
      rw [abs_of_neg hlt, rademacherSign_not]; ring
  simp_rw [hreindex]
  -- Swap the finite sum back outside and use `measurePreserving_signFlip_stdGaussian`
  have hint_flip : ∀ ξ : Fin m → Bool,
      Integrable (fun g : Fin m → ℝ => xorZ e (fun j => rademacherSign (ξ j) * g j)) μ := by
    intro ξ
    have hmp := measurePreserving_signFlip_stdGaussian ξ
    let eFlip : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
      { toFun := fun g j => rademacherSign (ξ j) * g j
        invFun := fun g j => rademacherSign (ξ j) * g j
        left_inv := fun g => by
          funext j
          have := rademacherSign_sq (ξ j)
          calc rademacherSign (ξ j) * (rademacherSign (ξ j) * g j)
              = (rademacherSign (ξ j)) ^ 2 * g j := by ring
            _ = g j := by rw [this, one_mul]
        right_inv := fun g => by
          funext j
          have := rademacherSign_sq (ξ j)
          calc rademacherSign (ξ j) * (rademacherSign (ξ j) * g j)
              = (rademacherSign (ξ j)) ^ 2 * g j := by ring
            _ = g j := by rw [this, one_mul]
        measurable_toFun := measurable_pi_iff.mpr fun j => measurable_const.mul (measurable_pi_apply j)
        measurable_invFun := measurable_pi_iff.mpr fun j => measurable_const.mul (measurable_pi_apply j) }
    exact (hmp.integrable_comp_emb eFlip.measurableEmbedding (g := xorZ e)).mpr
      (integrable_xorZ_stdGaussian hr e)
  rw [integral_sum_finset (Finset.univ : Finset (Fin m → Bool)) (fun ξ _ => hint_flip ξ)]
  have heq_flip : ∀ ξ : Fin m → Bool,
      ∫ g : Fin m → ℝ, xorZ e (fun j => rademacherSign (ξ j) * g j) ∂μ =
        ∫ g : Fin m → ℝ, xorZ e g ∂μ := by
    intro ξ
    have hmp := measurePreserving_signFlip_stdGaussian ξ
    let eFlip : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
      { toFun := fun g j => rademacherSign (ξ j) * g j
        invFun := fun g j => rademacherSign (ξ j) * g j
        left_inv := fun g => by
          funext j
          have := rademacherSign_sq (ξ j)
          calc rademacherSign (ξ j) * (rademacherSign (ξ j) * g j)
              = (rademacherSign (ξ j)) ^ 2 * g j := by ring
            _ = g j := by rw [this, one_mul]
        right_inv := fun g => by
          funext j
          have := rademacherSign_sq (ξ j)
          calc rademacherSign (ξ j) * (rademacherSign (ξ j) * g j)
              = (rademacherSign (ξ j)) ^ 2 * g j := by ring
            _ = g j := by rw [this, one_mul]
        measurable_toFun := measurable_pi_iff.mpr fun j => measurable_const.mul (measurable_pi_apply j)
        measurable_invFun := measurable_pi_iff.mpr fun j => measurable_const.mul (measurable_pi_apply j) }
    exact hmp.integral_comp' (f := eFlip) (g := xorZ e)
  simp_rw [heq_flip, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  have h2m : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
  rw [h2m]
  dsimp only [μ]
  field_simp

/-! #### 5.3 Exact Scope Grouping (`∑_{j : e_j = U} g_j ~ √(m W_U) g_U`) -/

/-- The sum of `n` i.i.d. standard Gaussians has distribution `𝒩(0, n)`. -/
lemma map_sum_fin_stdGaussian : ∀ n : ℕ,
    Measure.map (fun g : Fin n → ℝ => ∑ j : Fin n, g j) (stdGaussianMeasure (Fin n)) =
      gaussianReal 0 (n : ℝ≥0)
  | 0 => by
    have hzero : (fun g : Fin 0 → ℝ => ∑ j : Fin 0, g j) = fun _ => 0 := by
      funext g; simp
    rw [hzero, Measure.map_const, measure_univ, one_smul]
    simp
  | n + 1 => by
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => gaussianReal 0 1) (0 : Fin (n + 1))
    have hadd : (fun g : Fin (n + 1) → ℝ => ∑ j : Fin (n + 1), g j) =
        (fun p : ℝ × (Fin n → ℝ) => p.1 + ∑ j : Fin n, p.2 j) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) := by
      funext g
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succ]
      rfl
    rw [hadd]
    have hm1 : Measurable (fun p : ℝ × (Fin n → ℝ) => p.1 + ∑ j : Fin n, p.2 j) :=
      measurable_fst.add (Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply j).comp measurable_snd)
    rw [← Measure.map_map hm1 (MeasurableEquiv.piFinSuccAbove _ _).measurable]
    change Measure.map (fun p : ℝ × (Fin n → ℝ) => p.1 + ∑ j : Fin n, p.2 j)
      (Measure.map (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0))
        (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1)) = _
    rw [hmp.map_eq]
    have hfac : (fun p : ℝ × (Fin n → ℝ) => p.1 + ∑ j : Fin n, p.2 j) =
        (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map id (fun g : Fin n → ℝ => ∑ j : Fin n, g j) := rfl
    rw [hfac, ← Measure.map_map (g := fun q : ℝ × ℝ => q.1 + q.2)
        (f := Prod.map id (fun g : Fin n → ℝ => ∑ j : Fin n, g j))
        (measurable_fst.add measurable_snd)
        (measurable_id.prodMap (Finset.measurable_sum _ fun j _ => measurable_pi_apply j))]
    rw [← Measure.map_prod_map _ _ measurable_id
        (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)]
    rw [Measure.map_id]
    have hih : Measure.map (fun g : Fin n → ℝ => ∑ j : Fin n, g j)
        (Measure.pi fun _ : Fin n => gaussianReal 0 1) = gaussianReal 0 (n : ℝ≥0) :=
      map_sum_fin_stdGaussian n
    rw [hih]
    have hconv : Measure.map (fun q : ℝ × ℝ => q.1 + q.2)
        ((gaussianReal 0 1).prod (gaussianReal 0 (n : ℝ≥0))) =
        (gaussianReal 0 1) ∗ (gaussianReal 0 (n : ℝ≥0)) := rfl
    rw [hconv, gaussianReal_conv_gaussianReal, zero_add]
    congr 1; push_cast; ring

/-- The sum of i.i.d. standard Gaussians over any finite type `α` has distribution `𝒩(0, |α|)`. -/
lemma map_sum_stdGaussian (α : Type*) [Fintype α] :
    Measure.map (fun g : α → ℝ => ∑ j : α, g j) (stdGaussianMeasure α) =
      gaussianReal 0 (Fintype.card α : ℝ≥0) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card α) => gaussianReal 0 1) e
  have hsum : (fun g : Fin (Fintype.card α) → ℝ => ∑ j : Fin (Fintype.card α), g j) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card α) => ℝ) e) =
      (fun g : α → ℝ => ∑ j : α, g j) := by
    funext g
    simp only [Function.comp_apply]
    exact (Fintype.sum_equiv e (fun j => g j)
      (fun k => (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card α) => ℝ) e) g k)
      (fun j => by simp [MeasurableEquiv.piCongrLeft])).symm
  rw [← hsum, ← Measure.map_map
      (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
      (MeasurableEquiv.piCongrLeft _ _).measurable]
  change Measure.map (fun g : Fin (Fintype.card α) → ℝ => ∑ j : Fin (Fintype.card α), g j)
    (Measure.map (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card α) => ℝ) e))
      (Measure.pi fun _ : α => gaussianReal 0 1)) = _
  rw [hmp.map_eq]
  exact map_sum_fin_stdGaussian (Fintype.card α)

/-- Exact law of grouped i.i.d. standard Gaussians across a finite partition `e : Fin m → ι`:
the vector `u ↦ ∑_{j : e j = u} g_j` has distribution `∏_{u} 𝒩(0, |{j : e j = u}|)`. -/
lemma map_grouped_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (e : Fin m → ι) :
    ∀ S : Finset ι,
      Measure.map
        (fun (g : { j : Fin m // e j ∈ S } → ℝ) (u : S) =>
          ∑ j : { j : Fin m // e j ∈ S }, if e j.1 = u.1 then g j else 0)
        (stdGaussianMeasure { j : Fin m // e j ∈ S }) =
      Measure.pi (fun u : S => gaussianReal 0 ((Finset.univ.filter fun j : Fin m => e j = u.1).card : ℝ≥0)) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine Measure.pi_eq (fun s _ => ?_) |>.symm
    have hsub : Subsingleton (({ x // x ∈ (∅ : Finset ι) } : Type _) → ℝ) :=
      ⟨fun f g => funext fun ⟨x, hx⟩ => absurd hx (Finset.notMem_empty x)⟩
    have huniv_or : Set.univ.pi s = Set.univ := by
      ext f; simp only [Set.mem_pi, Set.mem_univ, forall_true_left, iff_true]
      intro ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x)
    rw [huniv_or, Measure.map_apply (measurable_pi_iff.mpr fun ⟨x, hx⟩ => absurd hx (Finset.notMem_empty x))
        MeasurableSet.univ, Set.preimage_univ, measure_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | @insert u₀ S hu₀ ih =>
    -- Split `{ j // e j ∈ insert u₀ S }` into `{ j // e j = u₀ }` and `{ j // e j ∈ S }`
    let A := { j : Fin m // e j ∈ insert u₀ S }
    let pA : A → Prop := fun j => e j.1 = u₀
    have hsplit := measurePreserving_piEquivPiSubtypeProd
      (fun _ : A => gaussianReal 0 1) pA
    -- Biject `{ j : A // pA j } ≃ { j : Fin m // e j = u₀ }` and `{ j : A // ¬ pA j } ≃ { j : Fin m // e j ∈ S }`
    let eq1 : { j : A // pA j } ≃ { j : Fin m // e j = u₀ } :=
      { toFun := fun j => ⟨j.1.1, j.2⟩
        invFun := fun j => ⟨⟨j.1, Finset.mem_insert.mpr (Or.inl j.2)⟩, j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eq2 : { j : A // ¬pA j } ≃ { j : Fin m // e j ∈ S } :=
      { toFun := fun j => ⟨j.1.1, (Finset.mem_insert.mp j.1.2).resolve_left j.2⟩
        invFun := fun j => ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩, fun h => hu₀ (h ▸ j.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let pS : { u // u ∈ insert u₀ S } → Prop := fun u => u.1 = u₀
    let eqS1 : { u : { u // u ∈ insert u₀ S } // pS u } ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨⟨u₀, Finset.mem_insert_self u₀ S⟩, rfl⟩
        left_inv := fun ⟨⟨u, _⟩, hu⟩ => Subtype.ext (Subtype.ext hu.symm)
        right_inv := fun () => rfl }
    let eqS2 : { u : { u // u ∈ insert u₀ S } // ¬pS u } ≃ S :=
      { toFun := fun u => ⟨u.1.1, (Finset.mem_insert.mp u.1.2).resolve_left u.2⟩
        invFun := fun u => ⟨⟨u.1, Finset.mem_insert_of_mem u.2⟩, fun h => hu₀ (h ▸ u.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    -- Prove equality directly via `Measure.pi_eq` on measurable rectangles `Set.univ.pi B`.
    refine (Measure.pi_eq fun B hB => ?_).symm
    let fA : (A → ℝ) → ({ u // u ∈ insert u₀ S } → ℝ) :=
      fun g u => ∑ j : A, if e j.1 = u.1 then g j else 0
    have hfA_meas : Measurable fA :=
      measurable_pi_iff.mpr fun u => Finset.measurable_sum _ fun j _ => by
        by_cases h : e j.1 = u.1
        · simp [h]; fun_prop
        · simp [h]
    rw [Measure.map_apply hfA_meas (MeasurableSet.univ_pi hB)]
    -- Transport preimage through `hsplit` + `eq1` + `eq2`
    let eProd : (A → ℝ) ≃ᵐ ({ j : Fin m // e j = u₀ } → ℝ) × ({ j : Fin m // e j ∈ S } → ℝ) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : A => ℝ) pA).trans
        ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eq1).prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eq2))
    have heProd_mp : MeasurePreserving eProd (stdGaussianMeasure A)
        ((stdGaussianMeasure { j : Fin m // e j = u₀ }).prod
          (stdGaussianMeasure { j : Fin m // e j ∈ S })) := by
      refine MeasurePreserving.trans hsplit ?_
      exact (measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) eq1).prod
        (measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) eq2)
    -- Show `fA ⁻¹' (Set.univ.pi B) = eProd ⁻¹' (T₁ ×ˢ T₂)`
    let T₁ : Set ({ j : Fin m // e j = u₀ } → ℝ) :=
      (fun g₁ => ∑ j : { j : Fin m // e j = u₀ }, g₁ j) ⁻¹' B ⟨u₀, Finset.mem_insert_self u₀ S⟩
    let T₂ : Set ({ j : Fin m // e j ∈ S } → ℝ) :=
      (fun g₂ (u : S) => ∑ j : { j : Fin m // e j ∈ S }, if e j.1 = u.1 then g₂ j else 0) ⁻¹'
        Set.univ.pi (fun u : S => B ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
    have hpre_eq : fA ⁻¹' Set.univ.pi B = eProd ⁻¹' (T₁ ×ˢ T₂) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        T₁, T₂]
      -- Compute `fA g ⟨u₀, _⟩` and `fA g ⟨u, _⟩` for `u ∈ S`
      have hfu0 : fA g ⟨u₀, Finset.mem_insert_self u₀ S⟩ =
          ∑ j : { j : Fin m // e j = u₀ }, (eProd g).1 j := by
        have he1 : ∀ j : { j : Fin m // e j = u₀ }, (eProd g).1 j =
            g ⟨j.1, Finset.mem_insert.mpr (Or.inl j.2)⟩ := fun _ => rfl
        simp_rw [he1]
        dsimp only [fA]
        have hsum_part : ∑ j : A, (if e j.1 = u₀ then g j else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : A => e j.1 = u₀), g j := by
          rw [Finset.sum_filter]
        rw [hsum_part]
        refine Finset.sum_bij (fun (j : A) (hj : j ∈ Finset.univ.filter (fun j : A => e j.1 = u₀)) =>
            (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : { j : Fin m // e j = u₀ }))
          (fun _ _ => Finset.mem_univ _)
          (fun ⟨j₁, _⟩ _ ⟨j₂, _⟩ _ h => by cases h; rfl)
          (fun ⟨j, hj⟩ _ => ⟨⟨j, Finset.mem_insert.mpr (Or.inl hj)⟩, by simp [hj], rfl⟩)
          (fun _ _ => rfl)
      have hfuS : ∀ u : S, fA g ⟨u.1, Finset.mem_insert_of_mem u.2⟩ =
          ∑ j : { j : Fin m // e j ∈ S }, if e j.1 = u.1 then (eProd g).2 j else 0 := by
        intro u
        have he2 : ∀ j : { j : Fin m // e j ∈ S }, (eProd g).2 j =
            g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ := fun _ => rfl
        simp_rw [he2]
        dsimp only [fA]
        have hsum_part : ∑ j : A, (if e j.1 = u.1 then g j else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : A => e j.1 = u.1), g j := by
          rw [Finset.sum_filter]
        have hsum_rhs : ∑ j : { j : Fin m // e j ∈ S }, (if e j.1 = u.1 then
              g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : { j : Fin m // e j ∈ S } => e j.1 = u.1),
              g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ := by
          rw [Finset.sum_filter]
        rw [hsum_part, hsum_rhs]
        refine Finset.sum_bij
          (fun (j : A) (hj : j ∈ Finset.univ.filter (fun j : A => e j.1 = u.1)) =>
            (⟨j.1, by have h1 := (Finset.mem_filter.mp hj).2; rw [h1]; exact u.2⟩ :
              { j : Fin m // e j ∈ S }))
          (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
          (fun ⟨j₁, _⟩ _ ⟨j₂, _⟩ _ h => by cases h; rfl)
          (fun ⟨j, hjS⟩ hj => ⟨⟨j, Finset.mem_insert_of_mem hjS⟩,
            by simp [(Finset.mem_filter.mp hj).2], rfl⟩)
          (fun _ _ => rfl)
      constructor
      · intro hall
        refine ⟨?_, ?_⟩
        · rw [← hfu0]; exact hall ⟨u₀, Finset.mem_insert_self u₀ S⟩
        · intro u; rw [← hfuS u]; exact hall ⟨u.1, Finset.mem_insert_of_mem u.2⟩
      · rintro ⟨h1, h2⟩ ⟨u, hu⟩
        rcases Finset.mem_insert.mp hu with rfl | huS
        · rw [hfu0]; exact h1
        · rw [hfuS ⟨u, huS⟩]; exact h2 ⟨u, huS⟩
    have hT1_meas : MeasurableSet T₁ :=
      (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) (hB ⟨u₀, Finset.mem_insert_self u₀ S⟩)
    have hT2_meas : MeasurableSet T₂ :=
      (measurable_pi_iff.mpr fun u => Finset.measurable_sum _ fun j _ => by
        by_cases h : e j.1 = u.1
        · simp [h]; fun_prop
        · simp [h])
      (MeasurableSet.univ_pi fun u => hB ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
    rw [hpre_eq, heProd_mp.measure_preimage (hT1_meas.prod hT2_meas).nullMeasurableSet,
        Measure.prod_prod]
    -- Evaluate factor 1 via `map_sum_stdGaussian` and factor 2 via `ih`
    have hm1 : (stdGaussianMeasure { j : Fin m // e j = u₀ }) T₁ =
        gaussianReal 0 ((Finset.univ.filter fun j : Fin m => e j = u₀).card : ℝ≥0)
          (B ⟨u₀, Finset.mem_insert_self u₀ S⟩) := by
      have hcard : Fintype.card { j : Fin m // e j = u₀ } =
          (Finset.univ.filter fun j : Fin m => e j = u₀).card :=
        Fintype.card_subtype _
      rw [← hcard, ← map_sum_stdGaussian { j : Fin m // e j = u₀ },
          Measure.map_apply (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
            (hB ⟨u₀, Finset.mem_insert_self u₀ S⟩)]
    have hm2 : (stdGaussianMeasure { j : Fin m // e j ∈ S }) T₂ =
        ∏ u : S, gaussianReal 0 ((Finset.univ.filter fun j : Fin m => e j = u.1).card : ℝ≥0)
          (B ⟨u.1, Finset.mem_insert_of_mem u.2⟩) := by
      have hmeas2 : Measurable (fun (g₂ : { j : Fin m // e j ∈ S } → ℝ) (u : S) =>
          ∑ j : { j : Fin m // e j ∈ S }, if e j.1 = u.1 then g₂ j else 0) :=
        measurable_pi_iff.mpr fun u => Finset.measurable_sum _ fun j _ => by
          by_cases h : e j.1 = u.1
          · simp [h]; fun_prop
          · simp [h]
      rw [← Measure.map_apply hmeas2
          (MeasurableSet.univ_pi fun u => hB ⟨u.1, Finset.mem_insert_of_mem u.2⟩),
          ih, Measure.pi_pi]
    rw [hm1, hm2]
    -- Match the product over `insert u₀ S` via `Option S ≃ { u // u ∈ insert u₀ S }`
    have hprod' : ∏ u : { u // u ∈ insert u₀ S },
        gaussianReal 0 ((Finset.univ.filter fun j : Fin m => e j = u.1).card : ℝ≥0) (B u) =
      gaussianReal 0 ((Finset.univ.filter fun j : Fin m => e j = u₀).card : ℝ≥0)
          (B ⟨u₀, Finset.mem_insert_self u₀ S⟩) *
        ∏ u : S, gaussianReal 0 ((Finset.univ.filter fun j : Fin m => e j = u.1).card : ℝ≥0)
          (B ⟨u.1, Finset.mem_insert_of_mem u.2⟩) := by
      let eqOpt : Option S ≃ { u // u ∈ insert u₀ S } :=
        { toFun := fun o => match o with
            | none => ⟨u₀, Finset.mem_insert_self u₀ S⟩
            | some u => ⟨u.1, Finset.mem_insert_of_mem u.2⟩
          invFun := fun ⟨u, hu⟩ =>
            if h : u = u₀ then none else some ⟨u, (Finset.mem_insert.mp hu).resolve_left h⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some u =>
              have hne : u.1 ≠ u₀ := fun h => hu₀ (h ▸ u.2)
              simp [hne]
          right_inv := fun ⟨u, hu⟩ => by
            by_cases h : u = u₀
            · subst h; simp
            · simp [h] }
      have h1 := Fintype.prod_equiv eqOpt
        (fun o => gaussianReal 0 ((Finset.univ.filter fun j : Fin m => e j = (eqOpt o).1).card : ℝ≥0)
          (B (eqOpt o)))
        (fun u => gaussianReal 0 ((Finset.univ.filter fun j : Fin m => e j = u.1).card : ℝ≥0) (B u))
        (fun _ => rfl)
      rw [← h1, Fintype.prod_option]
      rfl
    exact hprod'.symm

/-- Empirical scope frequency distribution `W_U = |{j : e_j = U}| / m`. -/
noncomputable def scopeWeight {d r m : ℕ} (e : Fin m → ScopeSet d (2 * r + 1))
    (U : ScopeSet d (2 * r + 1)) : ℝ :=
  ((Finset.univ.filter fun j : Fin m => e j = U).card : ℝ) / (m : ℝ)

lemma isProbDist_scopeWeight {d r m : ℕ} (hm : 1 ≤ m)
    (e : Fin m → ScopeSet d (2 * r + 1)) :
    IsProbDist (scopeWeight e) := by
  refine ⟨fun U => by unfold scopeWeight; positivity, ?_⟩
  unfold scopeWeight
  rw [← Finset.sum_div]
  have hsum : ∑ U : ScopeSet d (2 * r + 1),
      ((Finset.univ.filter fun j : Fin m => e j = U).card : ℝ) = (m : ℝ) := by
    have hnat : ∑ U : ScopeSet d (2 * r + 1),
        (Finset.univ.filter fun j : Fin m => e j = U).card = m := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := e) (s := (Finset.univ : Finset (Fin m)))
        (t := (Finset.univ : Finset (ScopeSet d (2 * r + 1))))
        (fun _ _ => Finset.mem_univ _)
      simpa using h.symm
    exact_mod_cast hnat
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- Exact Gaussian scope-grouping identity:
`𝔼_g[xorZ e g] = √m · 𝔼_{g'}[sosWidth (scopeWeight e) g']`. -/
theorem gaussian_grouping_eq_sosWidth {d r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (e : Fin m → ScopeSet d (2 * r + 1)) :
    ∫ g : Fin m → ℝ, xorZ e g ∂(stdGaussianMeasure (Fin m)) =
      Real.sqrt (m : ℝ) *
        ∫ g' : ScopeSet d (2 * r + 1) → ℝ, sosWidth (scopeWeight e) g'
          ∂(stdGaussianMeasure (ScopeSet d (2 * r + 1))) := by
  let Q := ScopeSet d (2 * r + 1)
  let G : (Q → ℝ) → ℝ := fun v =>
    sSup { x : ℝ | ∃ Y : Q → ℝ, InKSoS d (2 * r + 1) (2 * r) Y ∧ x = ∑ U : Q, v U * Y U }
  -- Express both sides as `∫ v, G v ∂ν` where `ν = ∏_U 𝒩(0, c_U)`.
  let L1 : (Fin m → ℝ) → (Q → ℝ) := fun g U => ∑ j : Fin m, if e j = U then g j else 0
  let L2 : (Q → ℝ) → (Q → ℝ) := fun g' U =>
    Real.sqrt ((Finset.univ.filter fun j : Fin m => e j = U).card : ℝ) * g' U
  let ν : Measure (Q → ℝ) :=
    Measure.pi fun U : Q => gaussianReal 0 ((Finset.univ.filter fun j : Fin m => e j = U).card : ℝ≥0)
  have hL1_map : Measure.map L1 (stdGaussianMeasure (Fin m)) = ν := by
    let eqFin : Fin m ≃ { j : Fin m // e j ∈ (Finset.univ : Finset Q) } :=
      { toFun := fun j => ⟨j, Finset.mem_univ _⟩
        invFun := fun j => j.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eqQ : { U : Q // U ∈ (Finset.univ : Finset Q) } ≃ Q :=
      { toFun := fun U => U.1
        invFun := fun U => ⟨U, Finset.mem_univ _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hmpFin := measurePreserving_piCongrLeft (fun _ : { j : Fin m // e j ∈ (Finset.univ : Finset Q) } =>
      gaussianReal 0 1) eqFin
    have hmpQ := measurePreserving_piCongrLeft
      (fun U : Q => gaussianReal 0 ((Finset.univ.filter fun j : Fin m => e j = U).card : ℝ≥0)) eqQ
    have hbase := map_grouped_stdGaussian e (Finset.univ : Finset Q)
    have hcomp : L1 =
        (⇑(MeasurableEquiv.piCongrLeft (fun _ : Q => ℝ) eqQ)) ∘
        (fun (g : { j : Fin m // e j ∈ (Finset.univ : Finset Q) } → ℝ)
          (u : { U : Q // U ∈ (Finset.univ : Finset Q) }) =>
            ∑ j : { j : Fin m // e j ∈ (Finset.univ : Finset Q) }, if e j.1 = u.1 then g j else 0) ∘
        (⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqFin)) := by
      funext g U
      change (∑ j : Fin m, if e j = U then g j else 0) =
        ∑ j : { j : Fin m // e j ∈ (Finset.univ : Finset Q) }, if e j.1 = U then g j.1 else 0
      exact (Fintype.sum_equiv eqFin (fun j => if e j = U then g j else 0)
        (fun j => if e j.1 = U then g j.1 else 0) (fun _ => rfl))
    have hm_mid : Measurable (fun (g : { j : Fin m // e j ∈ (Finset.univ : Finset Q) } → ℝ)
        (u : { U : Q // U ∈ (Finset.univ : Finset Q) }) =>
          ∑ j : { j : Fin m // e j ∈ (Finset.univ : Finset Q) }, if e j.1 = u.1 then g j else 0) :=
      measurable_pi_iff.mpr fun u => Finset.measurable_sum _ fun j _ => by
        by_cases h : e j.1 = u.1
        · simp [h]; fun_prop
        · simp [h]
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.piCongrLeft _ _).measurable
        (hm_mid.comp (MeasurableEquiv.piCongrLeft _ _).measurable),
        ← Measure.map_map hm_mid (MeasurableEquiv.piCongrLeft _ _).measurable]
    change Measure.map (⇑(MeasurableEquiv.piCongrLeft (fun _ : Q => ℝ) eqQ))
      (Measure.map _ (Measure.map (⇑(MeasurableEquiv.piCongrLeft
          (fun _ : { j : Fin m // e j ∈ (Finset.univ : Finset Q) } => ℝ) eqFin))
        (Measure.pi fun _ : Fin m => gaussianReal 0 1))) = ν
    rw [hmpFin.map_eq]
    change Measure.map (⇑(MeasurableEquiv.piCongrLeft (fun _ : Q => ℝ) eqQ))
      (Measure.map _ (stdGaussianMeasure { j : Fin m // e j ∈ (Finset.univ : Finset Q) })) = ν
    rw [hbase]
    exact hmpQ.map_eq
  have hL2_map : Measure.map L2 (stdGaussianMeasure Q) = ν := by
    unfold stdGaussianMeasure ν L2
    rw [Measure.pi_map_pi
        (f := fun U x => Real.sqrt ((Finset.univ.filter fun j : Fin m => e j = U).card : ℝ) * x)
        (fun U => (measurable_const.mul measurable_id).aemeasurable)]
    congr 1; funext U
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mk, NNReal.coe_natCast]
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  -- Relate `xorZ e g = G (L1 g)` and `√m * sosWidth (scopeWeight e) g' = G (L2 g')`
  have hG_L1 : ∀ g : Fin m → ℝ, xorZ e g = G (L1 g) := by
    intro g
    unfold xorZ G L1
    congr 1; ext x
    refine exists_congr fun Y => and_congr_right fun _ => ?_
    have h1 : ∑ U : Q, (∑ j : Fin m, if e j = U then g j else 0) * Y U =
        ∑ j : Fin m, ∑ U : Q, (if e j = U then g j * Y U else 0) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun U _ => by
        split_ifs <;> ring
    have h2 : ∑ j : Fin m, g j * Y (e j) =
        ∑ U : Q, (∑ j : Fin m, if e j = U then g j else 0) * Y U := by
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (e j)]
      · simp
      · intro U _ hU; simp [Ne.symm hU]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h2]
  have hG_L2 : ∀ g' : Q → ℝ, Real.sqrt (m : ℝ) * sosWidth (scopeWeight e) g' = G (L2 g') := by
    intro g'
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hmul_set : ∀ (S : Set ℝ) (c : ℝ), 0 ≤ c → S.Nonempty → BddAbove S →
        c * sSup S = sSup ((fun x => c * x) '' S) := by
      intro S c hc hne hbdd
      by_cases hc0 : c = 0
      · subst hc0
        have : (fun x : ℝ => (0 : ℝ) * x) '' S = {0} := by
          ext y; simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => let ⟨x, hx⟩ := hne; ⟨x, hx, h.symm⟩⟩
        rw [this, csSup_singleton, zero_mul]
      · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        apply le_antisymm
        · rw [← le_div_iff₀' hcp]
          refine csSup_le hne fun x hx => ?_
          rw [le_div_iff₀' hcp]
          have hbdd' : BddAbove ((fun x => c * x) '' S) := by
            rcases hbdd with ⟨M, hM⟩
            exact ⟨c * M, fun y ⟨x, hx, hy⟩ => hy ▸ mul_le_mul_of_nonneg_left (hM hx) hc⟩
          exact le_csSup hbdd' ⟨x, hx, rfl⟩
        · refine csSup_le (hne.image _) fun y ⟨x, hx, hy⟩ => ?_
          rw [← hy]
          exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hc
    have hne : { v : ℝ | ∃ Y : Q → ℝ, InKSoS d (2 * r + 1) (2 * r) Y ∧
        v = ∑ U : Q, Real.sqrt (scopeWeight e U) * g' U * Y U }.Nonempty :=
      ⟨0, fun _ => 0, inKSoS_zero d (2 * r + 1) (2 * r), by simp⟩
    have hbdd : BddAbove { v : ℝ | ∃ Y : Q → ℝ, InKSoS d (2 * r + 1) (2 * r) Y ∧
        v = ∑ U : Q, Real.sqrt (scopeWeight e U) * g' U * Y U } := by
      refine ⟨∑ U : Q, |Real.sqrt (scopeWeight e U) * g' U|, ?_⟩
      rintro v ⟨Y, hY, rfl⟩
      refine Finset.sum_le_sum fun U _ => ?_
      have habs := inKSoS_abs_le_one (by omega : 2 * r + 1 ≤ 2 * (2 * r)) hY U
      calc
        Real.sqrt (scopeWeight e U) * g' U * Y U
          ≤ |Real.sqrt (scopeWeight e U) * g' U * Y U| := le_abs_self _
        _ = |Real.sqrt (scopeWeight e U) * g' U| * |Y U| := abs_mul _ _
        _ ≤ |Real.sqrt (scopeWeight e U) * g' U| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = |Real.sqrt (scopeWeight e U) * g' U| := mul_one _
    unfold sosWidth G L2
    rw [hmul_set _ _ hsm_pos.le hne hbdd]
    congr 1; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨Y, hY, rfl⟩, rfl⟩
      refine ⟨Y, hY, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      unfold scopeWeight
      rw [Real.sqrt_div (Nat.cast_nonneg _)]
      field_simp [hsm_pos.ne']
    · rintro ⟨Y, hY, rfl⟩
      refine ⟨∑ U : Q, Real.sqrt (scopeWeight e U) * g' U * Y U, ⟨Y, hY, rfl⟩, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      unfold scopeWeight
      rw [Real.sqrt_div (Nat.cast_nonneg _)]
      field_simp [hsm_pos.ne']
  -- Continuity of `G` (hence `AEStronglyMeasurable`)
  have hG_cont : Continuous G := by
    rw [Metric.continuous_iff]
    intro v ε hε
    have hcard_pos : (0 : ℝ) < (Fintype.card Q : ℝ) + 1 := by positivity
    refine ⟨ε / ((Fintype.card Q : ℝ) + 1), by positivity, fun v' hv' => ?_⟩
    have hdir : ∀ a b : Q → ℝ, G a - G b ≤ ∑ U : Q, |a U - b U| := by
      intro a b
      have hne : ∀ u : Q → ℝ, { x : ℝ | ∃ Y : Q → ℝ, InKSoS d (2 * r + 1) (2 * r) Y ∧
          x = ∑ U : Q, u U * Y U }.Nonempty := fun u =>
        ⟨0, fun _ => 0, inKSoS_zero d (2 * r + 1) (2 * r), by simp⟩
      have hbdd : ∀ u : Q → ℝ, BddAbove { x : ℝ | ∃ Y : Q → ℝ, InKSoS d (2 * r + 1) (2 * r) Y ∧
          x = ∑ U : Q, u U * Y U } := fun u => ⟨∑ U : Q, |u U|, by
        rintro x ⟨Y, hY, rfl⟩
        refine Finset.sum_le_sum fun U _ => ?_
        have habs := inKSoS_abs_le_one (by omega : 2 * r + 1 ≤ 2 * (2 * r)) hY U
        calc u U * Y U ≤ |u U * Y U| := le_abs_self _
          _ = |u U| * |Y U| := abs_mul _ _
          _ ≤ |u U| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
          _ = |u U| := mul_one _⟩
      have hle : G a ≤ G b + ∑ U : Q, |a U - b U| := by
        refine csSup_le (hne a) fun x ⟨Y, hY, hx⟩ => ?_
        rw [hx]
        have hsub : ∑ U : Q, a U * Y U - ∑ U : Q, b U * Y U ≤ ∑ U : Q, |a U - b U| := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun U _ => ?_
          have habs := inKSoS_abs_le_one (by omega : 2 * r + 1 ≤ 2 * (2 * r)) hY U
          calc a U * Y U - b U * Y U = (a U - b U) * Y U := by ring
            _ ≤ |(a U - b U) * Y U| := le_abs_self _
            _ = |a U - b U| * |Y U| := abs_mul _ _
            _ ≤ |a U - b U| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
            _ = |a U - b U| := mul_one _
        linarith [le_csSup (hbdd b) ⟨Y, hY, rfl⟩]
      linarith
    have habs : |G v' - G v| ≤ ∑ U : Q, |v' U - v U| := by
      rw [abs_le]
      constructor
      · have h := hdir v v'
        have hs : ∑ U : Q, |v U - v' U| = ∑ U : Q, |v' U - v U| :=
          Finset.sum_congr rfl fun U _ => abs_sub_comm _ _
        linarith
      · exact hdir v' v
    rw [Real.dist_eq]
    have hsum : ∑ U : Q, |v' U - v U| ≤ (Fintype.card Q : ℝ) * (ε / ((Fintype.card Q : ℝ) + 1)) := by
      calc ∑ U : Q, |v' U - v U|
          ≤ ∑ _U : Q, (ε / ((Fintype.card Q : ℝ) + 1)) := Finset.sum_le_sum fun U _ => by
            have h := dist_le_pi_dist v' v U; rw [Real.dist_eq] at h; exact le_trans h hv'.le
        _ = (Fintype.card Q : ℝ) * (ε / ((Fintype.card Q : ℝ) + 1)) := by simp
    have hlt : (Fintype.card Q : ℝ) * (ε / ((Fintype.card Q : ℝ) + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hcard_pos]; nlinarith
    exact lt_of_le_of_lt (le_trans habs hsum) hlt
  have hL1_meas : Measurable L1 :=
    measurable_pi_iff.mpr fun U => Finset.measurable_sum _ fun j _ => by
      by_cases h : e j = U
      · simp [h]; fun_prop
      · simp [h]
  have hL2_meas : Measurable L2 :=
    measurable_pi_iff.mpr fun U => measurable_const.mul (measurable_pi_apply U)
  calc
    ∫ g : Fin m → ℝ, xorZ e g ∂(stdGaussianMeasure (Fin m))
      = ∫ g : Fin m → ℝ, G (L1 g) ∂(stdGaussianMeasure (Fin m)) := by
        simp_rw [hG_L1]
    _ = ∫ v : Q → ℝ, G v ∂(Measure.map L1 (stdGaussianMeasure (Fin m))) :=
        (integral_map hL1_meas.aemeasurable hG_cont.aestronglyMeasurable).symm
    _ = ∫ v : Q → ℝ, G v ∂(Measure.map L2 (stdGaussianMeasure Q)) := by
        rw [hL1_map, hL2_map]
    _ = ∫ g' : Q → ℝ, G (L2 g') ∂(stdGaussianMeasure Q) :=
        integral_map hL2_meas.aemeasurable hG_cont.aestronglyMeasurable
    _ = ∫ g' : Q → ℝ, (Real.sqrt (m : ℝ) * sosWidth (scopeWeight e) g') ∂(stdGaussianMeasure Q) := by
        simp_rw [← hG_L2]
    _ = Real.sqrt (m : ℝ) * ∫ g' : Q → ℝ, sosWidth (scopeWeight e) g' ∂(stdGaussianMeasure Q) :=
        integral_const_mul _ _

/-- **Expected Rademacher SoS Width for Semi-Random Odd `k`-XOR**:
`𝔼_ξ[Z(ξ)] ≤ 14 √(π/2) d^{1/4} √(h ln(2h)) √m`. -/
theorem rademacher_xorZ_expectation_bound {d r m : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (e : Fin m → ScopeSet d (2 * r + 1))
    (hG : GrothendieckBound) (hTropp : TroppMGS) :
    ∫ ξ, xorZ e (fun j => rademacherSign (ξ j)) ∂(rademacherMeasure m) ≤
      (14 * Real.sqrt (Real.pi / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ)))) * Real.sqrt (m : ℝ) := by
  have hcomp := rademacher_to_gaussian_comparison hr e
  have hgrp := gaussian_grouping_eq_sosWidth hr hm e
  have hthm1 := theorem1_uniform_weighted_sos_width hd hr (isProbDist_scopeWeight hm e) hG hTropp
  calc
    ∫ ξ, xorZ e (fun j => rademacherSign (ξ j)) ∂(rademacherMeasure m)
      ≤ Real.sqrt (Real.pi / 2) * ∫ g, xorZ e g ∂(stdGaussianMeasure (Fin m)) := hcomp
    _ = Real.sqrt (Real.pi / 2) * (Real.sqrt (m : ℝ) *
          ∫ g', sosWidth (scopeWeight e) g' ∂(stdGaussianMeasure (ScopeSet d (2 * r + 1)))) := by
        rw [hgrp]
    _ ≤ Real.sqrt (Real.pi / 2) * (Real.sqrt (m : ℝ) *
          (14 * (d : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hthm1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = (14 * Real.sqrt (Real.pi / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ)))) * Real.sqrt (m : ℝ) := by
        ring

/-! #### 5.4 Self-Contained McDiarmid's Inequality on Uniform `{±1}^m` & Corollary 1 -/

/-- Elementary hyperbolic cosine sub-Gaussian bound (proved via derivatives, zero series):
`(e^x + e^{-x}) / 2 ≤ e^{x²/2}` for all `x : ℝ`. -/
lemma cosh_le_exp_half_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  -- Reduce to `x ≥ 0` by even symmetry
  suffices hnn : ∀ t : ℝ, 0 ≤ t → (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnn x hx
    · have h := hnn (-x) (neg_nonneg.mpr hx)
      simpa [neg_neg, neg_sq, add_comm] using h
  intro t ht
  -- Step 1: `q(u) = (1 + u) e^{-u} - (1 - u) e^u ≥ 0` for `u ≥ 0`
  have hq : ∀ u : ℝ, 0 ≤ u → 0 ≤ (1 + u) * Real.exp (-u) - (1 - u) * Real.exp u := by
    let q : ℝ → ℝ := fun u => (1 + u) * Real.exp (-u) - (1 - u) * Real.exp u
    have hq_mono : MonotoneOn q (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (by unfold q; fun_prop : Continuous q).continuousOn
      · exact (by unfold q; fun_prop : Differentiable ℝ q).differentiableOn
      · intro u hu
        simp only [interior_Ici, Set.mem_Ioi] at hu
        have hd : HasDerivAt q (u * (Real.exp u - Real.exp (-u))) u := by
          have h1 : HasDerivAt (fun v => (1 + v) * Real.exp (-v))
              (1 * Real.exp (-u) + (1 + u) * (Real.exp (-u) * (-1))) u := by
            have ha : HasDerivAt (fun v : ℝ => 1 + v) 1 u := (hasDerivAt_id u).const_add 1
            have hb : HasDerivAt (fun v : ℝ => Real.exp (-v)) (Real.exp (-u) * (-1)) u :=
              (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
            exact ha.mul hb
          have h2 : HasDerivAt (fun v => (1 - v) * Real.exp v)
              ((-1) * Real.exp u + (1 - u) * Real.exp u) u := by
            have ha : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
              ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
            exact ha.mul (Real.hasDerivAt_exp u)
          convert h1.sub h2 using 1; ring
        rw [hd.deriv]
        have hexp : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
        exact mul_nonneg hu.le (sub_nonneg.mpr hexp)
    intro u hu
    have h0 : q 0 ≤ q u := hq_mono (Set.mem_Ici.mpr le_rfl) hu hu
    simpa [q] using h0
  -- Step 2: `g(u) = exp(-u²/2) * (exp u + exp (-u))` is antitone on `[0, ∞)`
  let g : ℝ → ℝ := fun u => Real.exp (-u ^ 2 / 2) * (Real.exp u + Real.exp (-u))
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (by unfold g; fun_prop : Continuous g).continuousOn
    · exact (by unfold g; fun_prop : Differentiable ℝ g).differentiableOn
    · intro u hu
      simp only [interior_Ici, Set.mem_Ioi] at hu
      have hd : HasDerivAt g
          (Real.exp (-u ^ 2 / 2) * ((1 - u) * Real.exp u - (1 + u) * Real.exp (-u))) u := by
        have h1 : HasDerivAt (fun v : ℝ => Real.exp (-v ^ 2 / 2))
            (Real.exp (-u ^ 2 / 2) * (-u)) u := by
          have ha : HasDerivAt (fun v : ℝ => -v ^ 2 / 2) (-u) u := by
            have := ((hasDerivAt_pow 2 u).neg).div_const 2
            convert this using 1; ring
          exact (Real.hasDerivAt_exp _).comp u ha
        have h2 : HasDerivAt (fun v : ℝ => Real.exp v + Real.exp (-v))
            (Real.exp u + Real.exp (-u) * (-1)) u :=
          (Real.hasDerivAt_exp u).add ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))
        convert h1.mul h2 using 1; ring
      rw [hd.deriv]
      have hqu := hq u hu.le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hgt : g t ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) ht ht
  have hg0 : g 0 = 2 := by simp [g]; norm_num
  rw [hg0] at hgt
  have hmul : Real.exp (t ^ 2 / 2) * g t ≤ Real.exp (t ^ 2 / 2) * 2 :=
    mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
  have hcancel : Real.exp (t ^ 2 / 2) * g t = Real.exp t + Real.exp (-t) := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add]
    have : t ^ 2 / 2 + -t ^ 2 / 2 = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  linarith

/-- Self-contained MGF bound for bounded-differences functions on uniform `Fin m → Bool`:
if flipping any coordinate changes `f` by at most `c`, then
`𝔼_ξ[exp(t (f ξ - 𝔼[f]))] ≤ exp(t² m c² / 8)`. -/
lemma mcdiarmid_mgf_rademacher : ∀ (m : ℕ) (f : (Fin m → Bool) → ℝ) {c : ℝ} (_hc : 0 ≤ c)
    (_hdiff : ∀ (ξ : Fin m → Bool) (j : Fin m), |f ξ - f (Function.update ξ j !(ξ j))| ≤ c)
    (t : ℝ),
    (1 / (2 : ℝ) ^ m) *
      ∑ ξ : Fin m → Bool,
        Real.exp (t * (f ξ - (1 / (2 : ℝ) ^ m) * ∑ ξ' : Fin m → Bool, f ξ')) ≤
      Real.exp (t ^ 2 * (m : ℝ) * c ^ 2 / 8)
  | 0, f, c, _hc, _hdiff, t => by
    have huniq : ∀ ξ : Fin 0 → Bool, ξ = Fin.elim0 := fun ξ => funext fun i => i.elim0
    have hsum : ∑ ξ : Fin 0 → Bool, f ξ = f Fin.elim0 := by
      rw [Finset.sum_eq_single Fin.elim0]
      · intro ξ _ hξ; exact absurd (huniq ξ) hξ
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∑ ξ : Fin 0 → Bool,
        Real.exp (t * (f ξ - (1 / (2 : ℝ) ^ 0) * ∑ ξ' : Fin 0 → Bool, f ξ')) = 1 := by
      rw [Finset.sum_eq_single Fin.elim0]
      · rw [hsum]; simp
      · intro ξ _ hξ; exact absurd (huniq ξ) hξ
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum2]; simp
  | m + 1, f, c, hc, hdiff, t => by
    -- Condition on the first `m` coordinates `ξ' : Fin m → Bool` via `Fin.snoc`
    let f0 : (Fin m → Bool) → ℝ := fun ξ' => f (Fin.snoc ξ' false)
    let f1 : (Fin m → Bool) → ℝ := fun ξ' => f (Fin.snoc ξ' true)
    let g : (Fin m → Bool) → ℝ := fun ξ' => (f0 ξ' + f1 ξ') / 2
    let δ : (Fin m → Bool) → ℝ := fun ξ' => (f1 ξ' - f0 ξ') / 2
    -- Split any sum over `Fin (m + 1) → Bool` into `Fin.snoc ξ' false` and `Fin.snoc ξ' true`
    have hsplit_sum : ∀ F : (Fin (m + 1) → Bool) → ℝ,
        ∑ ξ : Fin (m + 1) → Bool, F ξ =
          ∑ ξ' : Fin m → Bool, (F (Fin.snoc ξ' false) + F (Fin.snoc ξ' true)) := by
      intro F
      let eqSnoc : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun ξ => (Fin.init ξ, ξ (Fin.last m))
          left_inv := fun ⟨ξ', b⟩ => by
            ext i
            · simp [Fin.init, Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun ξ => Fin.snoc_init_self ξ }
      rw [← Fintype.sum_equiv eqSnoc (fun p => F (Fin.snoc p.1 p.2)) F (fun _ => rfl),
          Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ξ' _ => by simp [add_comm]
    -- Show `avg g = avg f`
    have havg : (1 / (2 : ℝ) ^ m) * ∑ ξ' : Fin m → Bool, g ξ' =
        (1 / (2 : ℝ) ^ (m + 1)) * ∑ ξ : Fin (m + 1) → Bool, f ξ := by
      rw [hsplit_sum f]
      dsimp only [g, f0, f1]
      rw [← Finset.sum_div, pow_succ]
      ring
    -- Show `|δ ξ'| ≤ c / 2`
    have hδ_le : ∀ ξ' : Fin m → Bool, |δ ξ'| ≤ c / 2 := by
      intro ξ'
      have hupd : Function.update (Fin.snoc (α := fun _ => Bool) ξ' true) (Fin.last m)
          (!((Fin.snoc (α := fun _ => Bool) ξ' true) (Fin.last m))) =
          Fin.snoc (α := fun _ => Bool) ξ' false := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j
          simp [Fin.snoc_castSucc]
      have hd := hdiff (Fin.snoc (α := fun _ => Bool) ξ' true) (Fin.last m)
      rw [hupd] at hd
      dsimp only [δ, f0, f1]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    -- Show `g` has bounded differences `≤ c` on `Fin m → Bool`
    have hg_diff : ∀ (ξ' : Fin m → Bool) (j : Fin m),
        |g ξ' - g (Function.update ξ' j !(ξ' j))| ≤ c := by
      intro ξ' j
      have hupd_b : ∀ b : Bool,
          Function.update (Fin.snoc (α := fun _ => Bool) ξ' b) j.castSucc
            (!((Fin.snoc (α := fun _ => Bool) ξ' b) j.castSucc)) =
            Fin.snoc (α := fun _ => Bool) (Function.update ξ' j !(ξ' j)) b := by
        intro b; ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Function.update_of_ne (Fin.castSucc_ne_last j).symm, Fin.snoc_last]
        · intro k
          by_cases hk : k = j
          · subst hk; simp [Fin.snoc_castSucc]
          · have hne : k.castSucc ≠ j.castSucc := fun h => hk (Fin.castSucc_injective m h)
            simp [Function.update_of_ne hne, Function.update_of_ne hk, Fin.snoc_castSucc]
      have hd0 := hdiff (Fin.snoc ξ' false) j.castSucc
      have hd1 := hdiff (Fin.snoc ξ' true) j.castSucc
      rw [hupd_b false] at hd0
      rw [hupd_b true] at hd1
      dsimp only [g, f0, f1]
      have heq : (f (Fin.snoc ξ' false) + f (Fin.snoc ξ' true)) / 2 -
          (f (Fin.snoc (Function.update ξ' j !(ξ' j)) false) +
            f (Fin.snoc (Function.update ξ' j !(ξ' j)) true)) / 2 =
          ((f (Fin.snoc ξ' false) - f (Fin.snoc (Function.update ξ' j !(ξ' j)) false)) +
            (f (Fin.snoc ξ' true) - f (Fin.snoc (Function.update ξ' j !(ξ' j)) true))) / 2 := by
        ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_add_le
        (f (Fin.snoc ξ' false) - f (Fin.snoc (Function.update ξ' j !(ξ' j)) false))
        (f (Fin.snoc ξ' true) - f (Fin.snoc (Function.update ξ' j !(ξ' j)) true))
      linarith
    -- Apply `cosh_le_exp_half_sq` on each `ξ'` and apply IH to `g`
    set μf := (1 / (2 : ℝ) ^ (m + 1)) * ∑ ξ : Fin (m + 1) → Bool, f ξ
    have hstep : ∀ ξ' : Fin m → Bool,
        (Real.exp (t * (f0 ξ' - μf)) + Real.exp (t * (f1 ξ' - μf))) / 2 ≤
          Real.exp (t * (g ξ' - μf)) * Real.exp (t ^ 2 * c ^ 2 / 8) := by
      intro ξ'
      have hfac : (Real.exp (t * (f0 ξ' - μf)) + Real.exp (t * (f1 ξ' - μf))) / 2 =
          Real.exp (t * (g ξ' - μf)) * ((Real.exp (t * δ ξ') + Real.exp (-(t * δ ξ'))) / 2) := by
        have hf0 : t * (f0 ξ' - μf) = t * (g ξ' - μf) + -(t * δ ξ') := by dsimp [g, δ]; ring
        have hf1 : t * (f1 ξ' - μf) = t * (g ξ' - μf) + t * δ ξ' := by dsimp [g, δ]; ring
        rw [hf0, hf1, Real.exp_add, Real.exp_add]
        ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine le_trans (cosh_le_exp_half_sq (t * δ ξ')) (Real.exp_le_exp.mpr ?_)
      have hsq : (t * δ ξ') ^ 2 ≤ (t * (c / 2)) ^ 2 := by
        rw [mul_pow, mul_pow]
        have hδ2 : (δ ξ') ^ 2 ≤ (c / 2) ^ 2 := by
          rw [← sq_abs (δ ξ')]
          exact pow_le_pow_left₀ (abs_nonneg _) (hδ_le ξ') 2
        exact mul_le_mul_of_nonneg_left hδ2 (sq_nonneg t)
      linarith
    have hih := mcdiarmid_mgf_rademacher m g hc hg_diff t
    rw [havg] at hih
    calc
      (1 / (2 : ℝ) ^ (m + 1)) * ∑ ξ : Fin (m + 1) → Bool, Real.exp (t * (f ξ - μf))
        = (1 / (2 : ℝ) ^ m) * ∑ ξ' : Fin m → Bool,
            ((Real.exp (t * (f0 ξ' - μf)) + Real.exp (t * (f1 ξ' - μf))) / 2) := by
          rw [hsplit_sum, ← Finset.sum_div, pow_succ]; ring
      _ ≤ (1 / (2 : ℝ) ^ m) * ∑ ξ' : Fin m → Bool,
            (Real.exp (t * (g ξ' - μf)) * Real.exp (t ^ 2 * c ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ' _ => hstep ξ') (by positivity)
      _ = ((1 / (2 : ℝ) ^ m) * ∑ ξ' : Fin m → Bool, Real.exp (t * (g ξ' - μf))) *
            Real.exp (t ^ 2 * c ^ 2 / 8) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ Real.exp (t ^ 2 * (m : ℝ) * c ^ 2 / 8) * Real.exp (t ^ 2 * c ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right hih (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * ((m + 1 : ℕ) : ℝ) * c ^ 2 / 8) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Self-Contained McDiarmid's Inequality on Uniform `{±1}^m`**:
for `m ≥ 1`, `c > 0`, `s ≥ 0`, and any `f : (Fin m → Bool) → ℝ` with coordinatewise
bounded differences `≤ c`,
`ℙ[f(ξ) - 𝔼[f] ≥ s] ≤ exp(-2 s² / (m c²))`. -/
theorem mcdiarmid_rademacher {m : ℕ} (hm : 1 ≤ m) (f : (Fin m → Bool) → ℝ)
    {c : ℝ} (hc : 0 < c)
    (hdiff : ∀ (ξ : Fin m → Bool) (j : Fin m), |f ξ - f (Function.update ξ j !(ξ j))| ≤ c)
    {s : ℝ} (hs : 0 ≤ s) :
    (rademacherMeasure m).real { ξ | f ξ - ∫ ξ', f ξ' ∂(rademacherMeasure m) ≥ s } ≤
      Real.exp (-2 * s ^ 2 / ((m : ℝ) * c ^ 2)) := by
  rw [rademacherMeasure_real_setOf, integral_rademacherMeasure]
  set μf := (1 / (2 : ℝ) ^ m) * ∑ ξ' : Fin m → Bool, f ξ'
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set t : ℝ := 4 * s / ((m : ℝ) * c ^ 2)
  have ht_nn : 0 ≤ t := by positivity
  -- Markov on `exp(t * (f ξ - μf))`
  have hmarkov : Real.exp (t * s) *
      (((Finset.univ.filter fun ξ : Fin m → Bool => f ξ - μf ≥ s).card : ℝ) / (2 : ℝ) ^ m) ≤
      (1 / (2 : ℝ) ^ m) * ∑ ξ : Fin m → Bool, Real.exp (t * (f ξ - μf)) := by
    have hsum_le : ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin m → Bool => f ξ - μf ≥ s),
          Real.exp (t * s) ≤
        ∑ ξ : Fin m → Bool, Real.exp (t * (f ξ - μf)) := by
      refine le_trans (Finset.sum_le_sum fun ξ hξ => ?_)
        (Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le)
      have hge : s ≤ f ξ - μf := (Finset.mem_filter.mp hξ).2
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge ht_nn)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m)
    linarith [show Real.exp (t * s) *
        (((Finset.univ.filter fun ξ : Fin m → Bool => f ξ - μf ≥ s).card : ℝ) / (2 : ℝ) ^ m) =
        (1 / (2 : ℝ) ^ m) *
        (((Finset.univ.filter fun ξ : Fin m → Bool => f ξ - μf ≥ s).card : ℝ) * Real.exp (t * s))
      by ring]
  have hmgf := mcdiarmid_mgf_rademacher m f hc.le hdiff t
  have hcomb : Real.exp (t * s) *
      (((Finset.univ.filter fun ξ : Fin m → Bool => f ξ - μf ≥ s).card : ℝ) / (2 : ℝ) ^ m) ≤
      Real.exp (t ^ 2 * (m : ℝ) * c ^ 2 / 8) := le_trans hmarkov hmgf
  have hdiv : ((Finset.univ.filter fun ξ : Fin m → Bool => f ξ - μf ≥ s).card : ℝ) / (2 : ℝ) ^ m ≤
      Real.exp (t ^ 2 * (m : ℝ) * c ^ 2 / 8 - t * s) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    linarith
  refine le_trans hdiv (le_of_eq ?_)
  congr 1
  dsimp only [t]
  field_simp [hm_pos.ne', hc.ne']
  ring

/-- **Corollary 1 (Semi-Random Odd `k`-XOR Strong Refutation at `1/ε²`)**
(Corollary 1 of `prob01_book.tex`):
Let `k = 2r + 1 ≥ 3` (`r ≥ 1`), `d ≥ 2`, `ε > 0`, `δ_fail ∈ (0, 1)`, and let
`e : Fin m → ScopeSet d (2r + 1)` be an arbitrary deterministic clause hypergraph with
`m ≥ (196 π √d h ln(2h) + 4 ln(1/δ_fail)) / ε²`.
Then under uniform independent signs `ξ ~ Unif({±1}^m)`:
1. `xorVal e ξ ≤ xorAlg e ξ` holds deterministically for every `ξ`.
2. `ℙ_ξ[xorAlg e ξ ≤ 1/2 + ε/2] ≥ 1 - δ_fail`.
3. For any certified SDP output `algHat` with `xorAlg e ξ ≤ algHat ξ ≤ xorAlg e ξ + ε/2`,
   `xorVal e ξ ≤ algHat ξ` deterministically and `ℙ_ξ[algHat ξ ≤ 1/2 + ε] ≥ 1 - δ_fail`. -/
theorem corollary1_semirandom_odd_k_xor {d r m : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (e : Fin m → ScopeSet d (2 * r + 1))
    {ε δ_fail : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ_fail) (hδ1 : δ_fail < 1)
    (hm_ge :
      (196 * Real.pi * Real.sqrt (d : ℝ) * (hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ)) +
        4 * Real.log (1 / δ_fail)) / ε ^ 2 ≤ (m : ℝ))
    (hG : GrothendieckBound) (hTropp : TroppMGS) :
    (∀ ξ, xorVal e ξ ≤ xorAlg e ξ) ∧
    1 - δ_fail ≤ (rademacherMeasure m).real { ξ | xorAlg e ξ ≤ 1 / 2 + ε / 2 } ∧
    ∀ algHat : (Fin m → Bool) → ℝ,
      (∀ ξ, xorAlg e ξ ≤ algHat ξ ∧ algHat ξ ≤ xorAlg e ξ + ε / 2) →
      (∀ ξ, xorVal e ξ ≤ algHat ξ) ∧
      1 - δ_fail ≤ (rademacherMeasure m).real { ξ | algHat ξ ≤ 1 / 2 + ε } := by
  have hsound : ∀ ξ, xorVal e ξ ≤ xorAlg e ξ := fun ξ => xorVal_le_xorAlg hr e ξ
  -- Set up `A = 14 √(π/2) d^{1/4} √(h ln(2h))` and `s = √(2 m ln(1/δ_fail))`
  let f : (Fin m → Bool) → ℝ := fun ξ => xorZ e (fun j => rademacherSign (ξ j))
  let A : ℝ := 14 * Real.sqrt (Real.pi / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
    Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ)))
  have hb := hCard_bounds hd hr
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hh_pos : (0 : ℝ) < (hCard d r : ℝ) := by exact_mod_cast (by omega : 0 < hCard d r)
  have hl_pos : 0 < Real.log (2 * (hCard d r : ℝ)) := lt_trans zero_lt_one hb.2.2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogδ_pos : 0 < Real.log (1 / δ_fail) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  have hA_nn : 0 ≤ A := by positivity
  -- Verify `2 * A^2 = 196 * π * √d * h * ln(2h)`
  have h2A2 : 2 * A ^ 2 =
      196 * Real.pi * Real.sqrt (d : ℝ) * (hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ)) := by
    dsimp only [A]
    have hd_rpow : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (d : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        hd_rpow, Real.sq_sqrt (mul_nonneg hh_pos.le hl_pos.le)]
    ring
  -- Show `(A + √(2 ln(1/δ_fail))) * √m ≤ m * ε`
  have hsum_le_meps : (A + Real.sqrt (2 * Real.log (1 / δ_fail))) * Real.sqrt (m : ℝ) ≤
      (m : ℝ) * ε := by
    have hsq1 : (A + Real.sqrt (2 * Real.log (1 / δ_fail))) ^ 2 ≤
        2 * A ^ 2 + 4 * Real.log (1 / δ_fail) := by
      have h2xy : (A + Real.sqrt (2 * Real.log (1 / δ_fail))) ^ 2 ≤
          2 * A ^ 2 + 2 * (Real.sqrt (2 * Real.log (1 / δ_fail))) ^ 2 := by
        nlinarith [sq_nonneg (A - Real.sqrt (2 * Real.log (1 / δ_fail)))]
      rw [Real.sq_sqrt (by positivity)] at h2xy
      linarith
    have hsq2 : (A + Real.sqrt (2 * Real.log (1 / δ_fail))) ^ 2 ≤ (m : ℝ) * ε ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hε)] at hm_ge
      linarith [h2A2]
    have hsq3 : ((A + Real.sqrt (2 * Real.log (1 / δ_fail))) * Real.sqrt (m : ℝ)) ^ 2 ≤
        ((m : ℝ) * ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le, mul_pow]
      nlinarith [hm_pos]
    have hl_nn : 0 ≤ (A + Real.sqrt (2 * Real.log (1 / δ_fail))) * Real.sqrt (m : ℝ) := by
      positivity
    have hr_nn : 0 ≤ (m : ℝ) * ε := by positivity
    nlinarith
  -- Coordinatewise bounded differences of `f` with `c = 2`
  have hf_diff : ∀ (ξ : Fin m → Bool) (j : Fin m),
      |f ξ - f (Function.update ξ j !(ξ j))| ≤ 2 := by
    intro ξ j
    refine le_trans (abs_xorZ_sub_le hr e _ _) ?_
    rw [Finset.sum_eq_single j]
    · simp only [Function.update_self, rademacherSign_not]
      have : rademacherSign (ξ j) - -rademacherSign (ξ j) = 2 * rademacherSign (ξ j) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), rademacherSign_abs, mul_one]
    · intro k _ hkj
      simp [Function.update_of_ne hkj]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- McDiarmid tail bound at `s = √(2 m ln(1/δ_fail))`
  let s : ℝ := Real.sqrt (2 * (m : ℝ) * Real.log (1 / δ_fail))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hmcd := mcdiarmid_rademacher hm f (by norm_num : (0 : ℝ) < 2) hf_diff hs_nn
  have hexp_eq : Real.exp (-2 * s ^ 2 / ((m : ℝ) * 2 ^ 2)) = δ_fail := by
    dsimp only [s]
    rw [Real.sq_sqrt (by positivity)]
    have hsimpl : -2 * (2 * (m : ℝ) * Real.log (1 / δ_fail)) / ((m : ℝ) * 2 ^ 2) =
        Real.log δ_fail := by
      rw [one_div, Real.log_inv]
      field_simp [hm_pos.ne']
    rw [hsimpl, Real.exp_log hδ0]
  rw [hexp_eq] at hmcd
  -- Show bad event `{ξ | ¬(xorAlg e ξ ≤ 1/2 + ε/2)} ⊆ {ξ | f ξ - 𝔼[f] ≥ s}`
  have hexp_f : ∫ ξ', f ξ' ∂(rademacherMeasure m) ≤ A * Real.sqrt (m : ℝ) :=
    rademacher_xorZ_expectation_bound hd hr hm e hG hTropp
  have hs_eq : s = Real.sqrt (2 * Real.log (1 / δ_fail)) * Real.sqrt (m : ℝ) := by
    dsimp only [s]
    rw [show 2 * (m : ℝ) * Real.log (1 / δ_fail) = (2 * Real.log (1 / δ_fail)) * (m : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
  have hbad_sub : { ξ | ¬(xorAlg e ξ ≤ 1 / 2 + ε / 2) } ⊆
      { ξ | f ξ - ∫ ξ', f ξ' ∂(rademacherMeasure m) ≥ s } := by
    intro ξ hξ
    simp only [Set.mem_ofPred_eq, not_le, ge_iff_le] at hξ ⊢
    unfold xorAlg at hξ
    have hf_gt : (m : ℝ) * ε < f ξ := by
      have h1 : ε / 2 < f ξ / (2 * (m : ℝ)) := by linarith
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))] at h1
      linarith
    linarith [hsum_le_meps, hexp_f, hs_eq]
  have hbad_le : (rademacherMeasure m).real { ξ | ¬(xorAlg e ξ ≤ 1 / 2 + ε / 2) } ≤ δ_fail := by
    refine le_trans ?_ hmcd
    exact measureReal_mono hbad_sub
  have hgood : 1 - δ_fail ≤ (rademacherMeasure m).real { ξ | xorAlg e ξ ≤ 1 / 2 + ε / 2 } := by
    let P : (Fin m → Bool) → Prop := fun ξ => xorAlg e ξ ≤ 1 / 2 + ε / 2
    have hdisj : Disjoint ({ ξ | P ξ } : Set (Fin m → Bool)) { ξ | ¬P ξ } :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2 h1
    have hcomp : (rademacherMeasure m).real { ξ | P ξ } +
        (rademacherMeasure m).real { ξ | ¬P ξ } = 1 := by
      rw [← measureReal_union hdisj MeasurableSet.of_discrete]
      have hunion : ({ ξ | P ξ } : Set (Fin m → Bool)) ∪ { ξ | ¬P ξ } = Set.univ := by
        ext ξ; simp [em]
      rw [hunion, Measure.real, measure_univ, ENNReal.toReal_one]
    linarith
  refine ⟨hsound, hgood, fun algHat halg => ?_⟩
  refine ⟨fun ξ => le_trans (hsound ξ) (halg ξ).1, ?_⟩
  refine le_trans hgood (measureReal_mono fun ξ hξ => ?_)
  simp only [Set.mem_ofPred_eq] at hξ ⊢
  linarith [(halg ξ).2]

/-- **Corollary 1 Specialization to `k = 3` (`r = 1`, `h = d + 1`)**:
semi-random `3`-XOR strong refutation succeeds with probability `≥ 1 - δ_fail` whenever
`m ≥ (400 π d^{3/2} ln(2d) + 4 ln(1/δ_fail)) / ε²`, including for any certified SDP output `algHat`
with `xorAlg ≤ algHat ≤ xorAlg + ε/2`. -/
theorem corollary1_k3_bound {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (e : Fin m → ScopeSet d 3)
    {ε δ_fail : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ_fail) (hδ1 : δ_fail < 1)
    (hm_ge :
      (400 * Real.pi * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log (2 * (d : ℝ)) +
        4 * Real.log (1 / δ_fail)) / ε ^ 2 ≤ (m : ℝ))
    (hG : GrothendieckBound) (hTropp : TroppMGS) :
    (∀ ξ, xorVal (d := d) (r := 1) e ξ ≤ xorAlg (d := d) (r := 1) e ξ) ∧
    1 - δ_fail ≤ (rademacherMeasure m).real { ξ | xorAlg (d := d) (r := 1) e ξ ≤ 1 / 2 + ε / 2 } ∧
    ∀ algHat : (Fin m → Bool) → ℝ,
      (∀ ξ, xorAlg (d := d) (r := 1) e ξ ≤ algHat ξ ∧ algHat ξ ≤ xorAlg (d := d) (r := 1) e ξ + ε / 2) →
      (∀ ξ, xorVal (d := d) (r := 1) e ξ ≤ algHat ξ) ∧
      1 - δ_fail ≤ (rademacherMeasure m).real { ξ | algHat ξ ≤ 1 / 2 + ε } := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := Real.log_pos (by linarith)
  have hlog_ratio : Real.log (2 * ((d + 1 : ℕ) : ℝ)) ≤ (4 / 3 : ℝ) * Real.log (2 * (d : ℝ)) := by
    have hpow : (2 * ((d + 1 : ℕ) : ℝ)) ^ 3 ≤ (2 * (d : ℝ)) ^ 4 := by
      push_cast
      have h1 : 2 * ((d : ℝ) + 1) ≤ 3 * (d : ℝ) := by linarith
      have h2 : (2 * ((d : ℝ) + 1)) ^ 3 ≤ (3 * (d : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have h3 : (3 * (d : ℝ)) ^ 3 ≤ (2 * (d : ℝ)) ^ 4 := by
        have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := pow_pos hd_pos 3
        have hstep : 27 * (d : ℝ) ^ 3 ≤ 16 * (d : ℝ) * (d : ℝ) ^ 3 := by nlinarith [hd_ge2, hd3]
        calc (3 * (d : ℝ)) ^ 3 = 27 * (d : ℝ) ^ 3 := by ring
          _ ≤ 16 * (d : ℝ) * (d : ℝ) ^ 3 := hstep
          _ = (2 * (d : ℝ)) ^ 4 := by ring
      exact le_trans h2 h3
    have hlog_pow := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    rw [Nat.cast_add, Nat.cast_one]
    norm_num at hlog_pow
    linarith
  have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (d : ℝ) := by push_cast; linarith
  have h32 : Real.sqrt (d : ℝ) * (d : ℝ) = (d : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd_pos]; norm_num
  have hcomp :
      196 * Real.pi * Real.sqrt (d : ℝ) * (hCard d 1 : ℝ) * Real.log (2 * (hCard d 1 : ℝ)) ≤
      400 * Real.pi * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log (2 * (d : ℝ)) := by
    rw [hCard_one d]
    have hlog_nn : 0 ≤ Real.log (2 * ((d + 1 : ℕ) : ℝ)) :=
      Real.log_nonneg (by push_cast; linarith)
    have hstep : ((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ)) ≤
        2 * (d : ℝ) * Real.log (2 * (d : ℝ)) := by
      have := mul_le_mul hd1_le hlog_ratio hlog_nn (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep
      (by positivity : (0 : ℝ) ≤ 196 * Real.pi * Real.sqrt (d : ℝ))
    have h392 : 196 * Real.pi * Real.sqrt (d : ℝ) * (2 * (d : ℝ) * Real.log (2 * (d : ℝ))) =
        392 * Real.pi * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log (2 * (d : ℝ)) := by
      rw [← h32]; ring
    have hrhs_pos : 0 ≤ Real.pi * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log (2 * (d : ℝ)) := by positivity
    linarith
  have hm_ge' :
      (196 * Real.pi * Real.sqrt (d : ℝ) * (hCard d 1 : ℝ) * Real.log (2 * (hCard d 1 : ℝ)) +
        4 * Real.log (1 / δ_fail)) / ε ^ 2 ≤ (m : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)) hm_ge
  exact corollary1_semirandom_odd_k_xor (d := d) (r := 1) hd le_rfl hm e hε hδ0 hδ1 hm_ge' hG hTropp

end CorollaryOne

/-! ### Section 6: Theorem 2 — Differentially Private `k`-Way Marginals & Statistical Guarantee for Vadhan's Open Problem 7.9 -/

section TheoremTwoDPBridge

open scoped Classical

/-! #### 6.1 General `DPTheory` zCDP Conversion, Product Gaussian zCDP, & TV Coupling -/

/-- **Bun–Steinke Proposition 1.3 (`ZCDP → ApproxDP`)**, proved directly over
`DPTheory.ZCDP` and `DPTheory.ApproxDP`:
for every probability-valued `ρ`-zCDP mechanism (`ρ > 0`) and every `δ' ∈ (0, 1)`,
`M` satisfies `(ρ + 2 √(ρ ln(1/δ')), δ')`-`DPTheory.ApproxDP`. -/
theorem zcdp_to_approxDP {α β : Type*} [MeasurableSpace β]
    {M : α → Measure β} {Adj : α → α → Prop} {ρ δ' : ℝ}
    [∀ x, IsProbabilityMeasure (M x)]
    (hρ : 0 < ρ) (hδ0 : 0 < δ') (hδ1 : δ' < 1)
    (hM : DPTheory.ZCDP M Adj ρ) :
    DPTheory.ApproxDP M Adj (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ'))) δ' := by
  intro x y hxy S hS
  have hlog_pos : 0 < Real.log (1 / δ') := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  set u : ℝ := Real.sqrt (Real.log (1 / δ') / ρ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hlog_pos hρ)
  have hu_sq : u ^ 2 = Real.log (1 / δ') / ρ := Real.sq_sqrt (div_nonneg hlog_pos.le hρ.le)
  set r : ℝ := 1 + u
  have hr : 1 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  set ε : ℝ := ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ'))
  have hε_eq : ε = ρ + 2 * ρ * u := by
    dsimp only [ε, u]
    have h1 : Real.sqrt (ρ * Real.log (1 / δ')) = ρ * Real.sqrt (Real.log (1 / δ') / ρ) := by
      rw [Real.sqrt_div hlog_pos.le, Real.sqrt_mul hρ.le]
      have hsr : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
      have hsq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ.le
      field_simp [hsr]; nlinarith [hsq]
    rw [h1]; ring
  -- Extract `M x ≪ M y` and the exact Rényi moment bound from `hM x y hxy r hr`
  have hren := hM x y hxy r hr
  have hac : M x ≪ M y := by
    by_contra hnot
    rw [DPTheory.renyiDiv_of_not_ac hr hnot] at hren
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hren)
  set L : β → ℝ≥0∞ := (M x).rnDeriv (M y)
  have hL_meas : Measurable L := Measure.measurable_rnDeriv (M x) (M y)
  have hI_ne_top : ∫⁻ ω, (L ω) ^ r ∂(M y) ≠ ⊤ := by
    intro htop
    have htop' : DPTheory.renyiDiv r (M x) (M y) = ⊤ := by
      simp [DPTheory.renyiDiv, hr, hac, L, htop]
    rw [htop'] at hren
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hren)
  rw [DPTheory.renyiDiv_of_ac hr hac hI_ne_top] at hren
  have hI_pos : 0 < (∫⁻ ω, (L ω) ^ r ∂(M y)).toReal := by
    -- Since `∫⁻ L d(M y) = M x univ = 1`, `L` cannot be `0` a.e.
    have hI_ne0 : ∫⁻ ω, (L ω) ^ r ∂(M y) ≠ 0 := by
      intro h0
      have hae0 : (fun ω => (L ω) ^ r) =ᵐ[M y] 0 := (lintegral_eq_zero_iff (hL_meas.pow_const r)).mp h0
      have haeL : L =ᵐ[M y] 0 := hae0.mono fun ω hω => by
        have hpos : (0 : ℝ) < r := by linarith
        exact (ENNReal.rpow_eq_zero_iff.mp hω).elim (fun h => h.1) (fun h => absurd h.2 (not_lt_of_ge hpos.le))
      have h1 : (1 : ℝ≥0∞) = M x Set.univ := (measure_univ).symm
      rw [← Measure.withDensity_rnDeriv_eq (M x) (M y) hac, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ] at h1
      have h0' : ∫⁻ ω, L ω ∂(M y) = 0 := by rw [lintegral_congr_ae haeL]; simp
      exact one_ne_zero (h1.trans h0')
    exact ENNReal.toReal_pos hI_ne0 hI_ne_top
  have hlog_le : (r - 1)⁻¹ * Real.log (∫⁻ ω, (L ω) ^ r ∂(M y)).toReal ≤ r * ρ := by
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hren
  have hI_le : ∫⁻ ω, (L ω) ^ r ∂(M y) ≤ ENNReal.ofReal (Real.exp ((r - 1) * (r * ρ))) := by
    rw [← ENNReal.ofReal_toReal hI_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_log hI_pos]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hlog_le hr1.le
    rw [← mul_assoc, mul_inv_cancel₀ hr1.ne', one_mul] at hmul
    exact hmul
  -- Split `S` into `S₁ = S ∩ {L ≤ e^ε}` and `S₂ = S ∩ {L > e^ε}`
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
  let S₁ : Set β := S ∩ { ω | L ω ≤ c }
  let S₂ : Set β := S ∩ { ω | c < L ω }
  have hS1_m : MeasurableSet S₁ := hS.inter (measurableSet_le hL_meas measurable_const)
  have hS2_m : MeasurableSet S₂ := hS.inter (measurableSet_lt measurable_const hL_meas)
  have hS_sub : S ⊆ S₁ ∪ S₂ := fun ω hω => by
    rcases le_or_gt (L ω) c with h | h
    · exact Or.inl ⟨hω, h⟩
    · exact Or.inr ⟨hω, h⟩
  have hMx_eq : ∀ T, MeasurableSet T → M x T = ∫⁻ ω in T, L ω ∂(M y) := fun T hT => by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (M x) (M y) hac]
    exact withDensity_apply L hT
  have hpart1 : M x S₁ ≤ c * M y S := by
    rw [hMx_eq S₁ hS1_m]
    calc
      ∫⁻ ω in S₁, L ω ∂(M y)
        ≤ ∫⁻ _ω in S₁, c ∂(M y) := setLIntegral_mono' hS1_m (fun ω hω => hω.2)
      _ = c * M y S₁ := by rw [setLIntegral_const]
      _ ≤ c * M y S := mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) zero_le
  have hpart2 : M x S₂ ≤ ENNReal.ofReal δ' := by
    rw [hMx_eq S₂ hS2_m]
    have hc_pos : (0 : ℝ≥0∞) < c := ENNReal.ofReal_pos.mpr (Real.exp_pos ε)
    have hc_ne_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hpt : ∀ ω ∈ S₂, L ω ≤ c ^ (-(r - 1)) * (L ω) ^ r := by
      intro ω hω
      have hgt : c < L ω := hω.2
      have h1 : (1 : ℝ≥0∞) ≤ (L ω / c) ^ (r - 1) := by
        have hge : 1 ≤ L ω / c := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl hc_ne_top), one_mul]
          exact hgt.le
        simpa using ENNReal.rpow_le_rpow hge hr1.le
      calc
        L ω = L ω * 1 := (mul_one _).symm
        _ ≤ L ω * (L ω / c) ^ (r - 1) := mul_le_mul_of_nonneg_left h1 zero_le
        _ = L ω * ((L ω) ^ (r - 1) * c ^ (-(r - 1))) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hr1.le,
                ENNReal.inv_rpow, ← ENNReal.rpow_neg]
            ac_rfl
        _ = c ^ (-(r - 1)) * (L ω * (L ω) ^ (r - 1)) := by ac_rfl
        _ = c ^ (-(r - 1)) * (L ω) ^ r := by
            congr 1
            have : (L ω) ^ (1 : ℝ) * (L ω) ^ (r - 1) = (L ω) ^ ((1 : ℝ) + (r - 1)) :=
              (ENNReal.rpow_add_of_nonneg (x := L ω) (1 : ℝ) (r - 1) zero_le_one hr1.le).symm
            simpa using this
    have hbound : ∫⁻ ω in S₂, L ω ∂(M y) ≤
        c ^ (-(r - 1)) * ENNReal.ofReal (Real.exp ((r - 1) * (r * ρ))) := by
      calc
        ∫⁻ ω in S₂, L ω ∂(M y)
          ≤ ∫⁻ ω in S₂, c ^ (-(r - 1)) * (L ω) ^ r ∂(M y) := setLIntegral_mono' hS2_m hpt
        _ = c ^ (-(r - 1)) * ∫⁻ ω in S₂, (L ω) ^ r ∂(M y) :=
            lintegral_const_mul _ (hL_meas.pow_const r)
        _ ≤ c ^ (-(r - 1)) * ∫⁻ ω, (L ω) ^ r ∂(M y) :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral S₂ _) zero_le
        _ ≤ c ^ (-(r - 1)) * ENNReal.ofReal (Real.exp ((r - 1) * (r * ρ))) :=
            mul_le_mul_of_nonneg_left hI_le zero_le
    refine le_trans hbound (le_of_eq ?_)
    have hc_rpow : c ^ (-(r - 1)) = ENNReal.ofReal (Real.exp (-(r - 1) * ε)) := by
      dsimp only [c]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε), ← Real.exp_mul]
      congr 2; ring
    rw [hc_rpow, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 1
    have hexp : -(r - 1) * ε + (r - 1) * (r * ρ) = Real.log δ' := by
      have h1 : -(r - 1) * ε + (r - 1) * (r * ρ) = -ρ * u ^ 2 := by
        rw [hε_eq]; dsimp only [r]; ring
      rw [h1, hu_sq, one_div, Real.log_inv]
      field_simp [hρ.ne']
    rw [hexp, Real.exp_log hδ0]
  calc
    M x S ≤ M x (S₁ ∪ S₂) := measure_mono hS_sub
    _ ≤ M x S₁ + M x S₂ := measure_union_le S₁ S₂
    _ ≤ c * M y S + ENNReal.ofReal δ' := add_le_add hpart1 hpart2

/-- **Bun–Steinke Proposition 1.4 (`PureDP → ZCDP`)** on finite `PMF` mechanisms:
every `ε₀`-PureDP discrete mechanism (`0 ≤ ε₀`, symmetric adjacency `Adj`) satisfies
`(ε₀² / 2)`-`DPTheory.ZCDP`. -/
theorem pureDP_to_zcdp_pmf {α Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {P : α → PMF Ω} {Adj : α → α → Prop} {ε₀ : ℝ}
    (hsymm : ∀ x y, Adj x y → Adj y x) (hε : 0 ≤ ε₀)
    (hP : DPTheory.PureDP (fun x => (P x).toMeasure) Adj ε₀) :
    DPTheory.ZCDP (fun x => (P x).toMeasure) Adj (ε₀ ^ 2 / 2) := by
  intro x y hxy r hr
  rw [DPTheory.renyiDiv_pmf_eq]
  have hr1 : 0 < r - 1 := by linarith
  have hpt_xy : ∀ ω : Ω, P x ω ≤ ENNReal.ofReal (Real.exp ε₀) * P y ω :=
    DPTheory.pureDP_pmf_iff.mp hP x y hxy
  have hpt_yx : ∀ ω : Ω, P y ω ≤ ENNReal.ofReal (Real.exp ε₀) * P x ω :=
    DPTheory.pureDP_pmf_iff.mp hP y x (hsymm x y hxy)
  have hac : ∀ ω : Ω, P y ω = 0 → P x ω = 0 := fun ω h0 => by
    have h := hpt_xy ω; rw [h0, mul_zero] at h; exact le_antisymm h zero_le
  -- Handle `ε₀ = 0` separately (identical distributions)
  by_cases hε0 : ε₀ = 0
  · subst hε0
    have heq : P x = P y := by
      ext ω
      have h1 := hpt_xy ω
      have h2 := hpt_yx ω
      simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1 h2
      exact le_antisymm h1 h2
    rw [heq, ← DPTheory.renyiDiv_pmf_eq, DPTheory.renyiDiv_self]
    simp
  have hε_pos : 0 < ε₀ := lt_of_le_of_ne hε (Ne.symm hε0)
  -- Express `I = ∑ ω, (p_ω / q_ω)^r * q_ω` in `ℝ`
  let p : Ω → ℝ := fun ω => (P x ω).toReal
  let q : Ω → ℝ := fun ω => (P y ω).toReal
  have hp_nn : ∀ ω, 0 ≤ p ω := fun _ => ENNReal.toReal_nonneg
  have hq_nn : ∀ ω, 0 ≤ q ω := fun _ => ENNReal.toReal_nonneg
  have hp_sum : ∑ ω : Ω, p ω = 1 := by
    have h := P x |>.tsum_coe
    rw [tsum_fintype] at h
    have hne : ∀ ω ∈ (Finset.univ : Finset Ω), P x ω ≠ ⊤ := fun ω _ => (P x).apply_ne_top ω
    have htr := ENNReal.toReal_sum hne
    rw [h, ENNReal.toReal_one] at htr
    exact htr.symm
  have hq_sum : ∑ ω : Ω, q ω = 1 := by
    have h := P y |>.tsum_coe
    rw [tsum_fintype] at h
    have hne : ∀ ω ∈ (Finset.univ : Finset Ω), P y ω ≠ ⊤ := fun ω _ => (P y).apply_ne_top ω
    have htr := ENNReal.toReal_sum hne
    rw [h, ENNReal.toReal_one] at htr
    exact htr.symm
  have hratio : ∀ ω : Ω, Real.exp (-ε₀) * q ω ≤ p ω ∧ p ω ≤ Real.exp ε₀ * q ω := by
    intro ω
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((P y).apply_ne_top ω))
      (hpt_xy ω)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((P x).apply_ne_top ω))
      (hpt_yx ω)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h2
    refine ⟨?_, h1⟩
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos ε₀)]
    exact h2
  -- Key 1D calculus bound: with `w₁ = 1 / (e^{ε₀} + 1)`, `w₂ = e^{ε₀} / (e^{ε₀} + 1)`,
  -- `ln(w₁ e^{r ε₀} + w₂ e^{-r ε₀}) ≤ r (r - 1) ε₀² / 2` for all `r > 1`.
  let w₁ : ℝ := 1 / (Real.exp ε₀ + 1)
  let w₂ : ℝ := Real.exp ε₀ / (Real.exp ε₀ + 1)
  have hw_pos1 : 0 < w₁ := by dsimp only [w₁]; positivity
  have hw_pos2 : 0 < w₂ := by dsimp only [w₂]; positivity
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]; field_simp [(by positivity : Real.exp ε₀ + 1 ≠ 0)]; ring
  have hw_mean : w₁ * Real.exp ε₀ + w₂ * Real.exp (-ε₀) = 1 := by
    dsimp only [w₁, w₂]
    have hinv : Real.exp ε₀ * Real.exp (-ε₀) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [(by positivity : Real.exp ε₀ + 1 ≠ 0)]
    linarith [hinv]
  have hlog_mgf : Real.log (w₁ * Real.exp (r * ε₀) + w₂ * Real.exp (-(r * ε₀))) ≤
      r * (r - 1) * ε₀ ^ 2 / 2 := by
    let D : ℝ → ℝ := fun t => w₁ * Real.exp (t * ε₀) + w₂ * Real.exp (-(t * ε₀))
    let N : ℝ → ℝ := fun t => w₁ * Real.exp (t * ε₀) - w₂ * Real.exp (-(t * ε₀))
    have hD_pos : ∀ t : ℝ, 0 < D t := fun t => by dsimp only [D]; positivity
    let φ : ℝ → ℝ := fun t => t * (t - 1) * ε₀ ^ 2 / 2 - Real.log (D t)
    let φ' : ℝ → ℝ := fun t => (t - 1 / 2) * ε₀ ^ 2 - ε₀ * (N t / D t)
    have hD_d : ∀ t : ℝ, HasDerivAt D (ε₀ * N t) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => s * ε₀) ε₀ t := by
        simpa using (hasDerivAt_id t).mul_const ε₀
      have hlin_neg : HasDerivAt (fun s : ℝ => -(s * ε₀)) (-ε₀) t := hlin.neg
      have ha : HasDerivAt (fun s : ℝ => w₁ * Real.exp (s * ε₀))
          (w₁ * (Real.exp (t * ε₀) * ε₀)) t :=
        hlin.exp.const_mul w₁
      have hb : HasDerivAt (fun s : ℝ => w₂ * Real.exp (-(s * ε₀)))
          (w₂ * (Real.exp (-(t * ε₀)) * (-ε₀))) t :=
        hlin_neg.exp.const_mul w₂
      exact (ha.add hb).congr_deriv (by dsimp only [N]; ring)
    have hN_d : ∀ t : ℝ, HasDerivAt N (ε₀ * D t) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => s * ε₀) ε₀ t := by
        simpa using (hasDerivAt_id t).mul_const ε₀
      have hlin_neg : HasDerivAt (fun s : ℝ => -(s * ε₀)) (-ε₀) t := hlin.neg
      have ha : HasDerivAt (fun s : ℝ => w₁ * Real.exp (s * ε₀))
          (w₁ * (Real.exp (t * ε₀) * ε₀)) t :=
        hlin.exp.const_mul w₁
      have hb : HasDerivAt (fun s : ℝ => w₂ * Real.exp (-(s * ε₀)))
          (w₂ * (Real.exp (-(t * ε₀)) * (-ε₀))) t :=
        hlin_neg.exp.const_mul w₂
      exact (ha.sub hb).congr_deriv (by dsimp only [D]; ring)
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s * (s - 1) * ε₀ ^ 2 / 2) ((t - 1 / 2) * ε₀ ^ 2) t := by
        have ha : HasDerivAt (fun s : ℝ => s * (s - 1)) (1 * (t - 1) + t * 1) t :=
          (hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const 1)
        exact ((ha.mul_const (ε₀ ^ 2)).div_const 2).congr_deriv (by ring)
      have hlog_d : HasDerivAt (fun s => Real.log (D s)) (ε₀ * (N t / D t)) t :=
        ((hD_d t).log (hD_pos t).ne').congr_deriv (by ring)
      exact h1.sub hlog_d
    have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (ε₀ ^ 2 * (N t / D t) ^ 2) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => (s - 1 / 2) * ε₀ ^ 2) (ε₀ ^ 2) t :=
        (((hasDerivAt_id t).sub_const (1 / 2)).mul_const (ε₀ ^ 2)).congr_deriv (by ring)
      have hq_d : HasDerivAt (fun s => N s / D s) ((ε₀ * D t * D t - N t * (ε₀ * N t)) / (D t) ^ 2) t :=
        (hN_d t).div (hD_d t) (hD_pos t).ne'
      have h2 := hq_d.const_mul ε₀
      exact (h1.sub h2).congr_deriv (by
        have hDne : D t ≠ 0 := (hD_pos t).ne'
        field_simp [hDne]; ring)
    have hφ'_mono : Monotone φ' := monotone_of_deriv_nonneg
      (fun t => (hφ'_deriv t).differentiableAt)
      (fun t => by rw [(hφ'_deriv t).deriv]; positivity)
    -- MVT on `[0, 1]` and `[1, r]` using `φ 0 = 0` and `φ 1 = 0`
    have hφ0 : φ 0 = 0 := by simp [φ, D, hw_sum]
    have hφ1 : φ 1 = 0 := by simp [φ, D, hw_mean]
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
      (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => hφ_deriv t)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hr
      (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => hφ_deriv t)
    rw [hφ1, hφ0, sub_self, zero_div] at hc₁_eq
    rw [hφ1, sub_zero] at hc₂_eq
    have hc_le : c₁ ≤ c₂ := le_trans hc₁.2.le hc₂.1.le
    have h0_le : 0 ≤ φ r / (r - 1) := by rw [← hc₁_eq, ← hc₂_eq]; exact hφ'_mono hc_le
    have hφr_nn : 0 ≤ φ r := (div_nonneg_iff.mp h0_le).elim (fun h => h.1) (fun h => by linarith)
    dsimp only [φ, D] at hφr_nn
    linarith
  -- Convexity bound on `[e^{-ε₀}, e^{ε₀}]` for `t ↦ t^r` (`r > 1`)
  have hchord : ∀ t : ℝ, Real.exp (-ε₀) ≤ t → t ≤ Real.exp ε₀ →
      t ^ r ≤ ((Real.exp ε₀ - t) * Real.exp (-(r * ε₀)) +
        (t - Real.exp (-ε₀)) * Real.exp (r * ε₀)) / (Real.exp ε₀ - Real.exp (-ε₀)) := by
    intro t ht1 ht2
    have hgap : 0 < Real.exp ε₀ - Real.exp (-ε₀) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    let lam : ℝ := (t - Real.exp (-ε₀)) / (Real.exp ε₀ - Real.exp (-ε₀))
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr ht1) hgap.le
    have hlam1 : 0 ≤ 1 - lam := by
      dsimp only [lam]; rw [sub_nonneg, div_le_one hgap]; linarith
    have ht_eq : t = (1 - lam) * Real.exp (-ε₀) + lam * Real.exp ε₀ := by
      dsimp only [lam]; field_simp [hgap.ne']; ring
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ => u ^ r) :=
      convexOn_rpow hr.le
    have hineq := hconv.2 (Real.exp_pos (-ε₀)).le (Real.exp_pos ε₀).le hlam1 hlam0 (by ring)
    simp only [smul_eq_mul] at hineq
    rw [← ht_eq] at hineq
    have hp1 : (Real.exp (-ε₀)) ^ r = Real.exp (-(r * ε₀)) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hp2 : (Real.exp ε₀) ^ r = Real.exp (r * ε₀) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hp1, hp2] at hineq
    refine le_trans hineq (le_of_eq ?_)
    dsimp only [lam]; field_simp [hgap.ne']; ring
  -- Sum over `ω : Ω` to bound `I_real = ∑ ω, (p ω / q ω)^r * q ω`
  let I_real : ℝ := ∑ ω : Ω, (p ω / q ω) ^ r * q ω
  have hI_real_le : I_real ≤ w₁ * Real.exp (r * ε₀) + w₂ * Real.exp (-(r * ε₀)) := by
    have hgap : 0 < Real.exp ε₀ - Real.exp (-ε₀) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hterm : ∀ ω : Ω, (p ω / q ω) ^ r * q ω ≤
        ((Real.exp ε₀ * q ω - p ω) * Real.exp (-(r * ε₀)) +
          (p ω - Real.exp (-ε₀) * q ω) * Real.exp (r * ε₀)) / (Real.exp ε₀ - Real.exp (-ε₀)) := by
      intro ω
      by_cases hq0 : q ω = 0
      · have hp0 : p ω = 0 := by
          have := (hratio ω).2; rw [hq0, mul_zero] at this; exact le_antisymm this (hp_nn ω)
        simp [hq0, hp0]
      · have hqp : 0 < q ω := lt_of_le_of_ne (hq_nn ω) (Ne.symm hq0)
        have h1 : Real.exp (-ε₀) ≤ p ω / q ω := (le_div_iff₀ hqp).mpr (hratio ω).1
        have h2 : p ω / q ω ≤ Real.exp ε₀ := (div_le_iff₀ hqp).mpr (hratio ω).2
        have hc := mul_le_mul_of_nonneg_right (hchord (p ω / q ω) h1 h2) hqp.le
        refine le_trans hc (le_of_eq ?_)
        field_simp [hqp.ne', hgap.ne']
    have hsum : I_real ≤
        ((Real.exp ε₀ * (∑ ω, q ω) - ∑ ω, p ω) * Real.exp (-(r * ε₀)) +
          ((∑ ω, p ω) - Real.exp (-ε₀) * ∑ ω, q ω) * Real.exp (r * ε₀)) /
          (Real.exp ε₀ - Real.exp (-ε₀)) := by
      calc
        I_real ≤ ∑ ω : Ω,
            ((Real.exp ε₀ * q ω - p ω) * Real.exp (-(r * ε₀)) +
              (p ω - Real.exp (-ε₀) * q ω) * Real.exp (r * ε₀)) /
              (Real.exp ε₀ - Real.exp (-ε₀)) := Finset.sum_le_sum fun ω _ => hterm ω
        _ = _ := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
                Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hp_sum, hq_sum, mul_one, mul_one] at hsum
    refine le_trans hsum (le_of_eq ?_)
    dsimp only [w₁, w₂]
    have hinv : Real.exp ε₀ * Real.exp (-ε₀) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hene : Real.exp ε₀ + 1 ≠ 0 := by positivity
    field_simp [hgap.ne', hene]
    have hA : (Real.exp ε₀ - 1) * (Real.exp ε₀ + 1) =
        (Real.exp ε₀ - Real.exp (-ε₀)) * Real.exp ε₀ := by nlinarith [hinv]
    have hB : (1 - Real.exp (-ε₀)) * (Real.exp ε₀ + 1) =
        Real.exp ε₀ - Real.exp (-ε₀) := by nlinarith [hinv]
    linear_combination Real.exp (-(r * ε₀)) * hA + Real.exp (r * ε₀) * hB
  -- Connect `∑' ω, (P x ω / P y ω)^r * P y ω` to `ENNReal.ofReal I_real`
  have hI_eq : ∑' ω : Ω, (P x ω / P y ω) ^ r * P y ω = ENNReal.ofReal I_real := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun ω _ =>
      mul_nonneg (Real.rpow_nonneg (div_nonneg (hp_nn ω) (hq_nn ω)) r) (hq_nn ω))]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hq0 : P y ω = 0
    · simp [hq0, hac ω hq0, p, q]
    · have hq_top : P y ω ≠ ⊤ := (P y).apply_ne_top ω
      have hp_top : P x ω ≠ ⊤ := (P x).apply_ne_top ω
      have hq_pos : 0 < q ω := ENNReal.toReal_pos hq0 hq_top
      rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_toReal hq_top]
      change (ENNReal.ofReal (p ω) / ENNReal.ofReal (q ω)) ^ r * ENNReal.ofReal (q ω) = _
      rw [← ENNReal.ofReal_div_of_pos hq_pos,
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hp_nn ω) (hq_nn ω)) (by linarith),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (hp_nn ω) (hq_nn ω)) r)]
  have hI_nn : 0 ≤ I_real := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (Real.rpow_nonneg (div_nonneg (hp_nn ω) (hq_nn ω)) r) (hq_nn ω)
  -- Conclude `renyiDivPMF r (P x) (P y) ≤ ENNReal.ofReal (r * (ε₀^2 / 2))`
  unfold DPTheory.renyiDivPMF
  simp only [hr, ↓reduceIte, hI_eq, ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_ofReal hI_nn]
  split_ifs
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hI0 : I_real = 0
  · rw [hI0, Real.log_zero, mul_zero]; positivity
  have hI_pos : 0 < I_real := lt_of_le_of_ne hI_nn (Ne.symm hI0)
  have hlog_I : Real.log I_real ≤ r * (r - 1) * ε₀ ^ 2 / 2 :=
    le_trans (Real.log_le_log hI_pos hI_real_le) hlog_mgf
  calc
    (r - 1)⁻¹ * Real.log I_real
      ≤ (r - 1)⁻¹ * (r * (r - 1) * ε₀ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hlog_I (inv_nonneg.mpr hr1.le)
    _ = r * (ε₀ ^ 2 / 2) := by field_simp [hr1.ne']

/-- Product `lintegral` factorization on `Measure.pi` over `Fin n`. -/
lemma lintegral_pi_fin_prod : ∀ (n : ℕ) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (_hf : ∀ i, Measurable (f i)),
    ∫⁻ x : Fin n → ℝ, (∏ i : Fin n, f i (x i)) ∂(Measure.pi μ) =
      ∏ i : Fin n, ∫⁻ y : ℝ, f i y ∂(μ i)
  | 0, _, _, _, _ => by simp
  | n + 1, μ, _, f, hf => by
    have hmp := measurePreserving_piFinSuccAbove μ (0 : Fin (n + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
    have hprod_eq : ∀ x : Fin (n + 1) → ℝ,
        ∏ i : Fin (n + 1), f i (x i) =
          f 0 (e x).1 * ∏ j : Fin n, f j.succ ((e x).2 j) := by
      intro x
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [hprod_eq]
    have hm : Measurable (fun p : ℝ × (Fin n → ℝ) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod _ fun j _ => (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
    rw [← lintegral_map hm e.measurable, hmp.map_eq, lintegral_prod _ hm.aemeasurable]
    simp only [Fin.succAbove_zero]
    have hinner : ∀ a : ℝ,
        ∫⁻ b : Fin n → ℝ, f 0 a * ∏ j : Fin n, f j.succ (b j) ∂(Measure.pi fun j => μ j.succ) =
          f 0 a * ∏ j : Fin n, ∫⁻ y : ℝ, f j.succ y ∂(μ j.succ) := by
      intro a
      rw [lintegral_const_mul _ (Finset.measurable_prod _ fun j _ =>
          (hf j.succ).comp (measurable_pi_apply j)),
          lintegral_pi_fin_prod n (fun j => μ j.succ) (fun j => f j.succ) (fun j => hf j.succ)]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

/-- Product `lintegral` factorization on `Measure.pi` over any `[Fintype ι]`. -/
lemma lintegral_pi_fintype_prod {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → ℝ, (∏ i : ι, f i (x i)) ∂(Measure.pi μ) =
      ∏ i : ι, ∫⁻ y : ℝ, f i y ∂(μ i) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hmp := measurePreserving_piCongrLeft (fun k => μ (e.symm k)) e
  let eM := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e
  have hrew : ∀ x : ι → ℝ, ∏ i : ι, f i (x i) = ∏ k : Fin (Fintype.card ι), f (e.symm k) (eM x k) := by
    intro x
    exact Fintype.prod_equiv e (fun i => f i (x i))
      (fun k => f (e.symm k) (eM x k)) (fun i => by simp [eM, MeasurableEquiv.piCongrLeft])
  simp_rw [hrew]
  have hm : Measurable (fun y : Fin (Fintype.card ι) → ℝ =>
      ∏ k : Fin (Fintype.card ι), f (e.symm k) (y k)) :=
    Finset.measurable_prod _ fun k _ => (hf (e.symm k)).comp (measurable_pi_apply k)
  have hmap_eq : Measure.map eM (Measure.pi μ) = Measure.pi (fun k => μ (e.symm k)) := by
    have hμ : (fun i : ι => μ (e.symm (e i))) = μ := by funext i; simp
    simpa [hμ] using hmp.map_eq
  rw [← lintegral_map hm eM.measurable, hmap_eq,
      lintegral_pi_fin_prod (Fintype.card ι) (fun k => μ (e.symm k))
        (fun k => f (e.symm k)) (fun k => hf (e.symm k))]
  exact (Fintype.prod_equiv e (fun i => ∫⁻ y, f i y ∂(μ i))
    (fun k => ∫⁻ y, f (e.symm k) y ∂(μ (e.symm k))) (fun i => by simp)).symm

/-- **Exact Rényi Divergence of Product Gaussians (Multivariate Gaussian Mechanism)**
(Bun–Steinke Lemma 2.5, directly matching `DPTheory.renyiDiv` and `DPTheory.renyiDiv_gaussianReal`):
for any finite index type `ι`, means `μ₁, μ₂ : ι → ℝ`, and nonzero variances `v : ι → ℝ≥0`,
`D_r(∏_i 𝒩(μ₁ i, v i) ‖ ∏_i 𝒩(μ₂ i, v i)) = ∑_i r (μ₁ i - μ₂ i)² / (2 v i)`. -/
theorem renyiDiv_pi_gaussianReal {ι : Type*} [Fintype ι]
    {r : ℝ} (hr : 1 < r) (μ₁ μ₂ : ι → ℝ) (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    DPTheory.renyiDiv r
      (Measure.pi fun i : ι => gaussianReal (μ₁ i) (v i))
      (Measure.pi fun i : ι => gaussianReal (μ₂ i) (v i)) =
      ENNReal.ofReal (∑ i : ι, r * (μ₁ i - μ₂ i) ^ 2 / (2 * (v i : ℝ))) := by
  let P := Measure.pi fun i : ι => gaussianReal (μ₁ i) (v i)
  let Q := Measure.pi fun i : ι => gaussianReal (μ₂ i) (v i)
  let ρ : ι → ℝ → ℝ≥0∞ := fun i x => gaussianPDF (μ₁ i) (v i) x / gaussianPDF (μ₂ i) (v i) x
  have hρ_meas : ∀ i, Measurable (ρ i) := fun i =>
    (measurable_gaussianPDF (μ₁ i) (v i)).div (measurable_gaussianPDF (μ₂ i) (v i))
  let R : (ι → ℝ) → ℝ≥0∞ := fun x => ∏ i : ι, ρ i (x i)
  have hR_meas : Measurable R := Finset.measurable_prod _ fun i _ =>
    (hρ_meas i).comp (measurable_pi_apply i)
  -- Show `P = Q.withDensity R` via `Measure.pi_eq` on rectangles.
  have hwd : P = Q.withDensity R := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : ∀ x : ι → ℝ, (Set.univ.pi s).indicator R x =
        ∏ i : ι, (s i).indicator (ρ i) (x i) := by
      intro x
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
        rcases hx with ⟨i₀, hi₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [Set.indicator_of_notMem hi₀]
    simp_rw [hind]
    rw [lintegral_pi_fintype_prod (fun i => gaussianReal (μ₂ i) (v i))
        (fun i => (s i).indicator (ρ i)) (fun i => (hρ_meas i).indicator (hs i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_indicator (hs i), ← withDensity_apply (ρ i) (hs i)]
    have h1d : (gaussianReal (μ₂ i) (v i)).withDensity (ρ i) = gaussianReal (μ₁ i) (v i) := by
      rw [gaussianReal_of_var_ne_zero (μ₁ i) (hv i), gaussianReal_of_var_ne_zero (μ₂ i) (hv i),
          ← withDensity_mul volume (measurable_gaussianPDF (μ₂ i) (v i)) (hρ_meas i)]
      congr 1; funext x
      have hpos : gaussianPDF (μ₂ i) (v i) x ≠ 0 := (gaussianPDF_pos (μ₂ i) (hv i) x).ne'
      exact ENNReal.mul_div_cancel hpos gaussianPDF_ne_top
    rw [h1d]
  have hac : P ≪ Q := by rw [hwd]; exact withDensity_absolutelyContinuous Q R
  have hrn : P.rnDeriv Q =ᵐ[Q] R := by
    conv_lhs => rw [hwd]
    exact Measure.rnDeriv_withDensity Q hR_meas
  -- Factor `∫⁻ x, (R x)^r ∂Q = ∏ i, ∫⁻ y, (ρ i y)^r ∂(gaussianReal (μ₂ i) (v i))`
  have h1d_I : ∀ i : ι,
      ∫⁻ y, (ρ i y) ^ r ∂(gaussianReal (μ₂ i) (v i)) =
        ENNReal.ofReal (Real.exp (r * (r - 1) * (μ₁ i - μ₂ i) ^ 2 / (2 * (v i : ℝ)))) := by
    intro i
    have hren := DPTheory.renyiDiv_gaussianReal hr (μ₁ i) (μ₂ i) (hv i)
    have hrn_i := DPTheory.gaussianReal_rnDeriv_gaussianReal (μ₁ i) (μ₂ i) (hv i)
    have hac_i := DPTheory.gaussianReal_absolutelyContinuous (μ₁ i) (μ₂ i) (hv i)
    have hEq_I : ∫⁻ y, ((gaussianReal (μ₁ i) (v i)).rnDeriv (gaussianReal (μ₂ i) (v i)) y) ^ r
        ∂(gaussianReal (μ₂ i) (v i)) =
      ∫⁻ y, (ρ i y) ^ r ∂(gaussianReal (μ₂ i) (v i)) :=
      lintegral_congr_ae (hrn_i.mono fun y hy => by simp [ρ, hy])
    have hne_top : ∫⁻ y, (ρ i y) ^ r ∂(gaussianReal (μ₂ i) (v i)) ≠ ⊤ := by
      intro htop
      rw [← hEq_I] at htop
      have : DPTheory.renyiDiv r (gaussianReal (μ₁ i) (v i)) (gaussianReal (μ₂ i) (v i)) = ⊤ := by
        simp [DPTheory.renyiDiv, hr, hac_i, htop]
      rw [this] at hren
      exact ENNReal.ofReal_ne_top hren.symm
    rw [DPTheory.renyiDiv_of_ac hr hac_i (by rwa [hEq_I]), hEq_I] at hren
    have hhr : 0 < r - 1 := by linarith
    have hne0 : ∫⁻ y, (ρ i y) ^ r ∂(gaussianReal (μ₂ i) (v i)) ≠ 0 := by
      intro h0
      have hae0 : (fun y => (ρ i y) ^ r) =ᵐ[gaussianReal (μ₂ i) (v i)] 0 :=
        (lintegral_eq_zero_iff ((hρ_meas i).pow_const r)).mp h0
      have hρ_pos : ∀ y, 0 < ρ i y := fun y =>
        ENNReal.div_pos (gaussianPDF_pos (μ₁ i) (hv i) y).ne' gaussianPDF_ne_top
      have h1 : ∀ᵐ y ∂(gaussianReal (μ₂ i) (v i)), False := hae0.mono fun y hy => by
        dsimp at hy
        have hp : 0 < (ρ i y) ^ r := ENNReal.rpow_pos (hρ_pos y) (ENNReal.div_ne_top gaussianPDF_ne_top
          (gaussianPDF_pos (μ₂ i) (hv i) y).ne')
        exact hp.ne' hy
      have h0u : (gaussianReal (μ₂ i) (v i)) Set.univ = 0 := by
        simpa using ae_iff.mp h1
      exact one_ne_zero (measure_univ.symm.trans h0u)
    have hpos : 0 < (∫⁻ y, (ρ i y) ^ r ∂(gaussianReal (μ₂ i) (v i))).toReal :=
      ENNReal.toReal_pos hne0 hne_top
    have hlog_eq : (r - 1)⁻¹ * Real.log (∫⁻ y, (ρ i y) ^ r ∂(gaussianReal (μ₂ i) (v i))).toReal =
        r * (μ₁ i - μ₂ i) ^ 2 / (2 * (v i : ℝ)) := by
      have hv_pos : (0 : ℝ) < (v i : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i))
      have hrhs_nn : 0 ≤ r * (μ₁ i - μ₂ i) ^ 2 / (2 * (v i : ℝ)) := by positivity
      -- Show LHS ≥ 0 since `renyiDiv` equals RHS ≥ 0
      by_cases h0 : (r - 1)⁻¹ * Real.log (∫⁻ y, (ρ i y) ^ r ∂(gaussianReal (μ₂ i) (v i))).toReal < 0
      · have hlhs0 : ENNReal.ofReal ((r - 1)⁻¹ * Real.log (∫⁻ y, (ρ i y) ^ r ∂(gaussianReal (μ₂ i) (v i))).toReal) = 0 :=
          ENNReal.ofReal_eq_zero.mpr h0.le
        rw [hlhs0] at hren
        have hrhs0 : r * (μ₁ i - μ₂ i) ^ 2 / (2 * (v i : ℝ)) = 0 :=
          le_antisymm (ENNReal.ofReal_eq_zero.mp hren.symm) hrhs_nn
        -- If RHS = 0 then `μ₁ i = μ₂ i`, so `ρ i = 1`, `∫ ρ^r = 1`, `log 1 = 0`, contradicting `h0`.
        have hμeq : μ₁ i = μ₂ i := by
          have hnum0 : r * (μ₁ i - μ₂ i) ^ 2 = 0 :=
            (div_eq_zero_iff.mp hrhs0).resolve_right (by positivity)
          have hsq0 : (μ₁ i - μ₂ i) ^ 2 = 0 :=
            (mul_eq_zero.mp hnum0).resolve_left (by linarith)
          linarith [sq_eq_zero_iff.mp hsq0]
        have hρ1 : ∀ y, ρ i y = 1 := fun y => by
          simp [ρ, hμeq, ENNReal.div_self (gaussianPDF_pos (μ₂ i) (hv i) y).ne' gaussianPDF_ne_top]
        have hI1 : (∫⁻ y, (ρ i y) ^ r ∂(gaussianReal (μ₂ i) (v i))).toReal = 1 := by
          simp [hρ1]
        rw [hI1, Real.log_one, mul_zero] at h0
        exact absurd h0 (lt_irrefl 0)
      · exact (ENNReal.ofReal_eq_ofReal_iff (not_lt.mp h0) hrhs_nn).mp hren
    rw [← ENNReal.ofReal_toReal hne_top]
    congr 1
    rw [← Real.exp_log hpos]
    congr 1
    have hmul := congrArg ((r - 1) * ·) hlog_eq
    rw [← mul_assoc, mul_inv_cancel₀ hhr.ne', one_mul] at hmul
    rw [hmul]; ring
  have hI_prod : ∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q =
      ENNReal.ofReal (Real.exp (∑ i : ι, r * (r - 1) * (μ₁ i - μ₂ i) ^ 2 / (2 * (v i : ℝ)))) := by
    have hpow_finset : ∀ (s : Finset ι) (x : ι → ℝ),
        (∏ i ∈ s, ρ i (x i)) ^ r = ∏ i ∈ s, (ρ i (x i)) ^ r := by
      intro s x
      induction s using Finset.cons_induction with
      | empty => simp [ENNReal.one_rpow]
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ih]
    have hpow : ∀ x : ι → ℝ, (R x) ^ r = ∏ i : ι, (ρ i (x i)) ^ r := fun x => hpow_finset Finset.univ x
    calc
      ∫⁻ x, (P.rnDeriv Q x) ^ r ∂Q
        = ∫⁻ x, (R x) ^ r ∂Q := lintegral_congr_ae (hrn.mono fun x hx => by simp [hx])
      _ = ∫⁻ x, (∏ i : ι, (ρ i (x i)) ^ r) ∂Q := by simp_rw [hpow]
      _ = ∏ i : ι, ∫⁻ y, (ρ i y) ^ r ∂(gaussianReal (μ₂ i) (v i)) :=
          lintegral_pi_fintype_prod (fun i => gaussianReal (μ₂ i) (v i))
            (fun i y => (ρ i y) ^ r) (fun i => (hρ_meas i).pow_const r)
      _ = ∏ i : ι, ENNReal.ofReal (Real.exp (r * (r - 1) * (μ₁ i - μ₂ i) ^ 2 / (2 * (v i : ℝ)))) :=
          Finset.prod_congr rfl fun i _ => h1d_I i
      _ = ENNReal.ofReal (∏ i : ι, Real.exp (r * (r - 1) * (μ₁ i - μ₂ i) ^ 2 / (2 * (v i : ℝ)))) := by
          rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
      _ = ENNReal.ofReal (Real.exp (∑ i : ι, r * (r - 1) * (μ₁ i - μ₂ i) ^ 2 / (2 * (v i : ℝ)))) := by
          rw [Real.exp_sum]
  rw [DPTheory.renyiDiv_of_ac hr hac (by rw [hI_prod]; exact ENNReal.ofReal_ne_top), hI_prod,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr1 : r - 1 ≠ 0 := by linarith
  have hv_ne : (v i : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hv i)
  field_simp [hr1, hv_ne]

/-- **TV-Coupling Privacy Preservation (Appendix B.3 of `prob01_book.tex`)**, directly over
`DPTheory.ApproxDP` and `DPTheory.tvProb`:
if `M` is `(ε, δ')`-`ApproxDP` and `tvProb (M x) (M' x) ≤ τ` for every dataset `x`,
then `M'` is `(ε, δ' + (1 + e^ε) τ)`-`ApproxDP`. -/
theorem approxDP_of_tvProb {α β : Type*} [MeasurableSpace β]
    {M M' : α → Measure β} {Adj : α → α → Prop} {ε δ' τ : ℝ}
    [∀ x, IsProbabilityMeasure (M x)] [∀ x, IsProbabilityMeasure (M' x)]
    (hδ' : 0 ≤ δ') (hτ : 0 ≤ τ)
    (hM : DPTheory.ApproxDP M Adj ε δ')
    (htv : ∀ x, DPTheory.tvProb (M x) (M' x) ≤ τ) :
    DPTheory.ApproxDP M' Adj ε (δ' + (1 + Real.exp ε) * τ) := by
  intro x y hxy s hs
  have h1 := DPTheory.abs_sub_le_tvProb (M x) (M' x) hs
  have h2 := DPTheory.abs_sub_le_tvProb (M y) (M' y) hs
  have hdp := hM x y hxy s hs
  have hM_fin : ∀ (ν : Measure β) [IsProbabilityMeasure ν], ν s ≠ ⊤ := fun ν _ => measure_ne_top ν s
  have hdp_r : (M x s).toReal ≤ Real.exp ε * (M y s).toReal + δ' := by
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hM_fin (M y)),
        ENNReal.ofReal_ne_top⟩) hdp
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hM_fin (M y)))
        ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_ofReal hδ'] at htr
    exact htr
  have hMx' : (M' x s).toReal ≤ (M x s).toReal + τ := by
    have := (abs_le.mp (le_trans h1 (htv x))).1; linarith
  have hMy : (M y s).toReal ≤ (M' y s).toReal + τ := by
    have := (abs_le.mp (le_trans h2 (htv y))).2; linarith
  have hfinal : (M' x s).toReal ≤
      Real.exp ε * (M' y s).toReal + (δ' + (1 + Real.exp ε) * τ) := by
    nlinarith [Real.exp_pos ε]
  rw [← ENNReal.ofReal_toReal (hM_fin (M' x)), ← ENNReal.ofReal_toReal (hM_fin (M' y)),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hfinal

/-! #### 6.1b Adaptive Rényi DP and zCDP Composition (Bun–Steinke Lemma 2.3) -/

/-- Exact moment characterization of Rényi divergence bounds for probability measures:
for `r > 1` and `ε ≥ 0`, `D_r(μ ‖ ν) ≤ ε` iff `μ ≪ ν` and
`∫⁻ (dμ/dν)^r dν ≤ exp((r - 1) ε)`. -/
lemma renyiDiv_le_iff_moment_le {β : Type*} [MeasurableSpace β]
    {μ ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r ε : ℝ} (hr : 1 < r) (hε : 0 ≤ ε) :
    DPTheory.renyiDiv r μ ν ≤ ENNReal.ofReal ε ↔
      μ ≪ ν ∧ ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν ≤ ENNReal.ofReal (Real.exp ((r - 1) * ε)) := by
  have hr1 : 0 < r - 1 := by linarith
  constructor
  · intro hren
    have hac : μ ≪ ν := by
      by_contra hnot
      rw [DPTheory.renyiDiv_of_not_ac hr hnot] at hren
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hren)
    have hI_ne_top : ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν ≠ ⊤ := by
      intro htop
      have htop' : DPTheory.renyiDiv r μ ν = ⊤ := by
        simp [DPTheory.renyiDiv, hr, hac, htop]
      rw [htop'] at hren
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hren)
    rw [DPTheory.renyiDiv_of_ac hr hac hI_ne_top] at hren
    refine ⟨hac, ?_⟩
    have hI_ne0 : ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν ≠ 0 := by
      intro h0
      have hae0 : (fun x => (μ.rnDeriv ν x) ^ r) =ᵐ[ν] 0 :=
        (lintegral_eq_zero_iff ((Measure.measurable_rnDeriv μ ν).pow_const r)).mp h0
      have haeL : μ.rnDeriv ν =ᵐ[ν] 0 := hae0.mono fun x hx => by
        have hpos : (0 : ℝ) < r := by linarith
        exact (ENNReal.rpow_eq_zero_iff.mp hx).elim (fun h => h.1)
          (fun h => absurd h.2 (not_lt_of_ge hpos.le))
      have h1 : (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      rw [← Measure.withDensity_rnDeriv_eq μ ν hac, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ] at h1
      have h0' : ∫⁻ x, μ.rnDeriv ν x ∂ν = 0 := by rw [lintegral_congr_ae haeL]; simp
      exact one_ne_zero (h1.trans h0')
    have hI_pos : 0 < (∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν).toReal :=
      ENNReal.toReal_pos hI_ne0 hI_ne_top
    have hlog_le : (r - 1)⁻¹ * Real.log (∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν).toReal ≤ ε :=
      (ENNReal.ofReal_le_ofReal_iff hε).mp hren
    rw [← ENNReal.ofReal_toReal hI_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_log hI_pos]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hlog_le hr1.le
    rw [← mul_assoc, mul_inv_cancel₀ hr1.ne', one_mul] at hmul
    exact hmul
  · rintro ⟨hac, hI⟩
    have hI_ne_top : ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν ≠ ⊤ :=
      (lt_of_le_of_lt hI ENNReal.ofReal_lt_top).ne
    rw [DPTheory.renyiDiv_of_ac hr hac hI_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hI0 : (∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν).toReal = 0
    · rw [hI0, Real.log_zero, mul_zero]; exact hε
    · have hI_pos : 0 < (∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hI0)
      have hI_real : (∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν).toReal ≤ Real.exp ((r - 1) * ε) := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
        rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1
      have hlog := Real.log_le_log hI_pos hI_real
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hr1.le)
      rw [← mul_assoc, inv_mul_cancel₀ hr1.ne', one_mul] at hmul
      exact hmul

/-- Rényi divergence is invariant under measurable equivalences (`e : β ≃ᵐ γ`). -/
theorem renyiDiv_map_measurableEquiv {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (e : β ≃ᵐ γ) (r : ℝ) (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    DPTheory.renyiDiv r (μ.map e) (ν.map e) = DPTheory.renyiDiv r μ ν := by
  by_cases hr : 1 < r
  · have hac_iff : μ.map e ≪ ν.map e ↔ μ ≪ ν := by
      constructor
      · intro h
        have h' := h.map e.symm.measurable
        rw [Measure.map_map e.symm.measurable e.measurable,
            Measure.map_map e.symm.measurable e.measurable,
            MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at h'
        exact h'
      · intro h
        exact h.map e.measurable
    by_cases hac : μ ≪ ν
    · have hac' : μ.map e ≪ ν.map e := hac_iff.mpr hac
      let f : γ → ℝ≥0∞ := fun y => μ.rnDeriv ν (e.symm y)
      have hf_meas : Measurable f := (Measure.measurable_rnDeriv μ ν).comp e.symm.measurable
      have hwd : μ.map e = (ν.map e).withDensity f := by
        ext s hs
        rw [Measure.map_apply e.measurable hs, withDensity_apply f hs,
            setLIntegral_map hs hf_meas e.measurable]
        have hcomp : ∀ x : β, f (e x) = μ.rnDeriv ν x := fun x => by simp [f]
        simp_rw [hcomp]
        rw [← withDensity_apply (μ.rnDeriv ν) (e.measurable hs),
            Measure.withDensity_rnDeriv_eq μ ν hac]
      have hrn : (μ.map e).rnDeriv (ν.map e) =ᵐ[ν.map e] f := by
        conv_lhs => rw [hwd]
        exact Measure.rnDeriv_withDensity (ν.map e) hf_meas
      have hI_eq : ∫⁻ y, ((μ.map e).rnDeriv (ν.map e) y) ^ r ∂(ν.map e) =
          ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν := by
        calc
          ∫⁻ y, ((μ.map e).rnDeriv (ν.map e) y) ^ r ∂(ν.map e)
            = ∫⁻ y, (f y) ^ r ∂(ν.map e) :=
                lintegral_congr_ae (hrn.mono fun y hy => by simp [hy])
          _ = ∫⁻ x, (f (e x)) ^ r ∂ν :=
                lintegral_map (hf_meas.pow_const r) e.measurable
          _ = ∫⁻ x, (μ.rnDeriv ν x) ^ r ∂ν := by
                refine lintegral_congr fun x => by simp [f]
      simp only [DPTheory.renyiDiv, hr, ↓reduceIte, hac, hac', hI_eq]
    · have hac' : ¬ μ.map e ≪ ν.map e := fun h => hac (hac_iff.mp h)
      simp only [DPTheory.renyiDiv, hr, ↓reduceIte, hac, hac']
  · simp [DPTheory.renyiDiv, hr]

/-- **`zCDP` invariance under measurable equivalences** (`e : β ≃ᵐ γ`). -/
theorem zcdp_postprocess_measurableEquiv {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {M : α → Measure β} [∀ x, IsProbabilityMeasure (M x)]
    {Adj : α → α → Prop} {ρ : ℝ} (e : β ≃ᵐ γ)
    (hM : DPTheory.ZCDP M Adj ρ) :
    DPTheory.ZCDP (fun x => (M x).map e) Adj ρ := by
  intro x y hxy r hr
  rw [renyiDiv_map_measurableEquiv e r (M x) (M y)]
  exact hM x y hxy r hr

/-- **Adaptive 2-step sequential composition for `DPTheory.RDP`** (via `Measure.compProd`):
if `M₁` is `(r, ε₁)`-RDP and for every fixed first output `b`, `x ↦ κ₂ x b` is `(r, ε₂)`-RDP
(`0 ≤ ε₁`, `0 ≤ ε₂`), then `x ↦ (M₁ x).compProd (κ₂ x)` is `(r, ε₁ + ε₂)`-RDP. -/
theorem rdp_adaptive_compProd {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace.CountableOrCountablyGenerated β γ]
    {Adj : α → α → Prop}
    {M₁ : α → Measure β} [∀ x, IsProbabilityMeasure (M₁ x)]
    {κ₂ : α → Kernel β γ} [∀ x, IsMarkovKernel (κ₂ x)]
    {r ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h₁ : DPTheory.RDP M₁ Adj r ε₁)
    (h₂ : ∀ b, DPTheory.RDP (fun x => κ₂ x b) Adj r ε₂) :
    DPTheory.RDP (fun x => (M₁ x).compProd (κ₂ x)) Adj r (ε₁ + ε₂) := by
  have hr : 1 < r := h₁.1
  have hr_pos : 0 < r := by linarith
  refine ⟨hr, fun x y hxy => ?_⟩
  have h1 := (renyiDiv_le_iff_moment_le hr hε₁).mp (h₁.2 x y hxy)
  have h2 : ∀ b : β, κ₂ x b ≪ κ₂ y b ∧
      ∫⁻ c, ((κ₂ x b).rnDeriv (κ₂ y b) c) ^ r ∂(κ₂ y b) ≤
        ENNReal.ofReal (Real.exp ((r - 1) * ε₂)) :=
    fun b => (renyiDiv_le_iff_moment_le hr hε₂).mp ((h₂ b).2 x y hxy)
  rw [renyiDiv_le_iff_moment_le hr (add_nonneg hε₁ hε₂)]
  refine ⟨h1.1.compProd (ae_of_all _ fun b => (h2 b).1), ?_⟩
  have hrn := ProbabilityTheory.rnDeriv_measure_compProd (M₁ x) (M₁ y) (κ₂ x) (κ₂ y)
  have hm_prod : Measurable (fun p : β × γ =>
      ((M₁ x).rnDeriv (M₁ y) p.1) ^ r * ((κ₂ x).rnDeriv (κ₂ y) p.1 p.2) ^ r) :=
    (((Measure.measurable_rnDeriv (M₁ x) (M₁ y)).comp measurable_fst).pow_const r).mul
      ((ProbabilityTheory.Kernel.measurable_rnDeriv (κ₂ x) (κ₂ y)).pow_const r)
  have hI_eq : ∫⁻ p, (((M₁ x).compProd (κ₂ x)).rnDeriv ((M₁ y).compProd (κ₂ y)) p) ^ r
        ∂((M₁ y).compProd (κ₂ y)) =
      ∫⁻ b, ((M₁ x).rnDeriv (M₁ y) b) ^ r *
        (∫⁻ c, ((κ₂ x b).rnDeriv (κ₂ y b) c) ^ r ∂(κ₂ y b)) ∂(M₁ y) := by
    calc
      ∫⁻ p, (((M₁ x).compProd (κ₂ x)).rnDeriv ((M₁ y).compProd (κ₂ y)) p) ^ r
          ∂((M₁ y).compProd (κ₂ y))
        = ∫⁻ p, (((M₁ x).rnDeriv (M₁ y) p.1) ^ r * ((κ₂ x).rnDeriv (κ₂ y) p.1 p.2) ^ r)
            ∂((M₁ y).compProd (κ₂ y)) := by
          refine lintegral_congr_ae (hrn.mono fun p hp => ?_)
          dsimp only
          rw [hp, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
      _ = ∫⁻ b, ∫⁻ c, (((M₁ x).rnDeriv (M₁ y) b) ^ r * ((κ₂ x).rnDeriv (κ₂ y) b c) ^ r)
            ∂(κ₂ y b) ∂(M₁ y) :=
          Measure.lintegral_compProd hm_prod
      _ = ∫⁻ b, ((M₁ x).rnDeriv (M₁ y) b) ^ r *
            (∫⁻ c, ((κ₂ x).rnDeriv (κ₂ y) b c) ^ r ∂(κ₂ y b)) ∂(M₁ y) := by
          refine lintegral_congr fun b => ?_
          exact lintegral_const_mul _ (((ProbabilityTheory.Kernel.measurable_rnDeriv (κ₂ x) (κ₂ y)).comp
            (measurable_prodMk_left)).pow_const r)
      _ = ∫⁻ b, ((M₁ x).rnDeriv (M₁ y) b) ^ r *
            (∫⁻ c, ((κ₂ x b).rnDeriv (κ₂ y b) c) ^ r ∂(κ₂ y b)) ∂(M₁ y) := by
          refine lintegral_congr fun b => ?_
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [ProbabilityTheory.Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ₂ x) (η := κ₂ y) (a := b)]
            with c hc
          simp [hc]
  rw [hI_eq]
  calc
    ∫⁻ b, ((M₁ x).rnDeriv (M₁ y) b) ^ r *
        (∫⁻ c, ((κ₂ x b).rnDeriv (κ₂ y b) c) ^ r ∂(κ₂ y b)) ∂(M₁ y)
      ≤ ∫⁻ b, ((M₁ x).rnDeriv (M₁ y) b) ^ r *
          ENNReal.ofReal (Real.exp ((r - 1) * ε₂)) ∂(M₁ y) := by
        refine lintegral_mono fun b => ?_
        have hb := (h2 b).2
        gcongr
    _ = (∫⁻ b, ((M₁ x).rnDeriv (M₁ y) b) ^ r ∂(M₁ y)) *
          ENNReal.ofReal (Real.exp ((r - 1) * ε₂)) :=
        lintegral_mul_const _ ((Measure.measurable_rnDeriv (M₁ x) (M₁ y)).pow_const r)
    _ ≤ ENNReal.ofReal (Real.exp ((r - 1) * ε₁)) *
          ENNReal.ofReal (Real.exp ((r - 1) * ε₂)) := by
        have h1b := h1.2
        gcongr
    _ = ENNReal.ofReal (Real.exp ((r - 1) * (ε₁ + ε₂))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2; ring

/-- **Adaptive 2-step sequential composition for `DPTheory.ZCDP`** (Bun–Steinke Lemma 2.3):
if `M₁` is `ρ₁`-zCDP and for every fixed first output `b`, `x ↦ κ₂ x b` is `ρ₂`-zCDP
(`0 ≤ ρ₁`, `0 ≤ ρ₂`), then `x ↦ (M₁ x).compProd (κ₂ x)` is `(ρ₁ + ρ₂)`-zCDP. -/
theorem zcdp_adaptive_compProd {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace.CountableOrCountablyGenerated β γ]
    {Adj : α → α → Prop}
    {M₁ : α → Measure β} [∀ x, IsProbabilityMeasure (M₁ x)]
    {κ₂ : α → Kernel β γ} [∀ x, IsMarkovKernel (κ₂ x)]
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (h₁ : DPTheory.ZCDP M₁ Adj ρ₁)
    (h₂ : ∀ b, DPTheory.ZCDP (fun x => κ₂ x b) Adj ρ₂) :
    DPTheory.ZCDP (fun x => (M₁ x).compProd (κ₂ x)) Adj (ρ₁ + ρ₂) := by
  rw [DPTheory.zcdp_iff_forall_rdp] at h₁ ⊢
  intro r hr
  have hr_pos : 0 ≤ r := by linarith
  have hcomp := rdp_adaptive_compProd (mul_nonneg hr_pos hρ₁) (mul_nonneg hr_pos hρ₂)
    (h₁ r hr) (fun b => (DPTheory.zcdp_iff_forall_rdp.mp (h₂ b)) r hr)
  have heq : r * ρ₁ + r * ρ₂ = r * (ρ₁ + ρ₂) := by ring
  rwa [heq] at hcomp

/-- Measurable equivalence `(Fin k → β) × β ≃ᵐ (Fin (k + 1) → β)` given by `Fin.snoc`. -/
def measurableEquivFinSnoc (k : ℕ) (β : Type*) [MeasurableSpace β] :
    ((Fin k → β) × β) ≃ᵐ (Fin (k + 1) → β) where
  toFun p := Fin.snoc (α := fun _ => β) p.1 p.2
  invFun f := (Fin.init f, f (Fin.last k))
  left_inv p := by
    ext i
    · simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv f := Fin.snoc_init_self f
  measurable_toFun := DPTheory.measurable_finSnoc
  measurable_invFun :=
    (measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last k))

/-- **Independent `S`-fold product composition (`Measure.pi`) for `DPTheory.ZCDP`**:
running `S` independent probability mechanisms `M j` with zCDP budgets `ρ j ≥ 0`
satisfies `(∑ j, ρ j)`-zCDP. -/
theorem zcdp_pi_comp {α β : Type*} [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β]
    {Adj : α → α → Prop} {S : ℕ}
    {M : Fin S → α → Measure β} [∀ j x, IsProbabilityMeasure (M j x)]
    {ρ : Fin S → ℝ} (hρ : ∀ j, 0 ≤ ρ j)
    (hM : ∀ j, DPTheory.ZCDP (M j) Adj (ρ j)) :
    DPTheory.ZCDP (fun x => Measure.pi (fun j : Fin S => M j x)) Adj (∑ j : Fin S, ρ j) := by
  induction S with
  | zero =>
    intro x y _ r _
    have heq : (fun j : Fin 0 => M j x) = (fun j : Fin 0 => M j y) := funext fun j => j.elim0
    dsimp only
    rw [heq, DPTheory.renyiDiv_self]
    simp
  | succ S ih =>
    let M' : Fin S → α → Measure β := fun j x => M j.castSucc x
    have hrest : DPTheory.ZCDP (fun x => Measure.pi (fun j : Fin S => M' j x)) Adj
        (∑ j : Fin S, ρ j.castSucc) :=
      ih (fun j => hρ j.castSucc) (fun j => hM j.castSucc)
    have hsum_nn : 0 ≤ ∑ j : Fin S, ρ j.castSucc :=
      Finset.sum_nonneg fun j _ => hρ j.castSucc
    have hcomp : DPTheory.ZCDP
        (fun x => (Measure.pi fun j : Fin S => M' j x).compProd
          (Kernel.const (Fin S → β) (M (Fin.last S) x)))
        Adj ((∑ j : Fin S, ρ j.castSucc) + ρ (Fin.last S)) :=
      zcdp_adaptive_compProd hsum_nn (hρ (Fin.last S)) hrest (fun _ => hM (Fin.last S))
    have hprod_eq : ∀ x,
        (Measure.pi fun j : Fin S => M' j x).compProd
          (Kernel.const (Fin S → β) (M (Fin.last S) x)) =
          (Measure.pi fun j : Fin S => M' j x).prod (M (Fin.last S) x) :=
      fun x => Measure.compProd_const
    simp_rw [hprod_eq] at hcomp
    have hmap := zcdp_postprocess_measurableEquiv (measurableEquivFinSnoc S β) hcomp
    have heq : ∀ x,
        ((Measure.pi fun j : Fin S => M' j x).prod (M (Fin.last S) x)).map
          (measurableEquivFinSnoc S β) = Measure.pi (fun j : Fin (S + 1) => M j x) := by
      intro x
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply (measurableEquivFinSnoc S β).measurable (MeasurableSet.univ_pi hs)]
      have hpre : (measurableEquivFinSnoc S β) ⁻¹' Set.univ.pi s =
          (Set.univ.pi fun j : Fin S => s j.castSucc) ×ˢ s (Fin.last S) := by
        ext ⟨f, b⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
          measurableEquivFinSnoc, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        constructor
        · intro h
          exact ⟨fun j => by simpa [Fin.snoc_castSucc] using h j.castSucc,
                 by simpa [Fin.snoc_last] using h (Fin.last S)⟩
        · rintro ⟨hf, hb⟩ i
          refine Fin.lastCases ?_ ?_ i
          · simpa [Fin.snoc_last] using hb
          · intro j; simpa [Fin.snoc_castSucc] using hf j
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
    simp_rw [heq] at hmap
    simpa [Fin.sum_univ_castSucc] using hmap

/-- **`T`-round adaptive sequential composition for `DPTheory.ZCDP`** (Bun–Steinke Lemma 2.3):
if round `j` kernel `κ j` is `ρ j`-zCDP (`0 ≤ ρ j`) for every fixed prior transcript
`h : Fin j → β`, then the `T`-round adaptive transcript `DPTheory.adaptivePi κ T` is
`(∑ j : Fin T, ρ j)`-zCDP. -/
theorem zcdp_adaptive_pi {α β : Type*} [MeasurableSpace β] [MeasurableSpace.CountablyGenerated β]
    {Adj : α → α → Prop}
    {κ : ∀ j : ℕ, α → Kernel (Fin j → β) β} [∀ j x, IsMarkovKernel (κ j x)]
    {ρ : ℕ → ℝ} (hρ : ∀ j, 0 ≤ ρ j)
    (hκ : ∀ j (h : Fin j → β), DPTheory.ZCDP (fun x => κ j x h) Adj (ρ j)) (T : ℕ) :
    DPTheory.ZCDP (DPTheory.adaptivePi κ T) Adj (∑ j : Fin T, ρ j) := by
  induction T with
  | zero =>
    intro x y _ r _
    simp [DPTheory.adaptivePi, DPTheory.renyiDiv_self]
  | succ T ih =>
    have hsum_nn : 0 ≤ ∑ j : Fin T, ρ j := Finset.sum_nonneg fun j _ => hρ j
    have hcomp : DPTheory.ZCDP (fun x => (DPTheory.adaptivePi κ T x).compProd (κ T x)) Adj
        ((∑ j : Fin T, ρ j) + ρ T) :=
      zcdp_adaptive_compProd hsum_nn (hρ T) ih (hκ T)
    have hmap := zcdp_postprocess_measurableEquiv (measurableEquivFinSnoc T β) hcomp
    simpa [DPTheory.adaptivePi, measurableEquivFinSnoc, Fin.sum_univ_castSucc] using hmap

/-! #### 6.2 Empirical Parities, Exact Fourier Expansion of `k`-Way Marginals, & Privacy Accounting -/

/-- Row sign encoding `{-1, +1}^d` of a Boolean data record `x : Fin d → Bool`. -/
def rowSign {d : ℕ} (x : Fin d → Bool) (i : Fin d) : ℝ :=
  if x i then 1 else -1

/-- Empirical parity vector `μ(D) ∈ [-1, 1]^{𝒬_{≤ k}}` on dataset `D : Fin n → (Fin d → Bool)`:
`μ_U(D) = (1 / n) ∑_{t=1}^n ∏_{i ∈ U} x_{t, i}`. -/
noncomputable def empiricalParity {n d k : ℕ} (D : Fin n → (Fin d → Bool))
    (U : ScopeSet d k) : ℝ :=
  (1 / (n : ℝ)) * ∑ t : Fin n, ∏ i ∈ U.1, rowSign (D t) i

/-- **Feasibility of Empirical Parities**: for `n ≥ 1`, `μ(D) ∈ 𝒦_{SoS, 2ℓ}^{(k)}`. -/
theorem inKSoS_empiricalParity {n d k ℓ : ℕ} (hn : 1 ≤ n) (D : Fin n → (Fin d → Bool)) :
    InKSoS d k ℓ (empiricalParity D) := by
  let w : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  let Ys : Fin n → ScopeSet d k → ℝ := fun t U => ∏ i ∈ U.1, rowSign (D t) i
  have hw_nn : ∀ t : Fin n, 0 ≤ w t := fun _ => by dsimp only [w]; positivity
  have hw_sum : ∑ t : Fin n, w t = 1 := by
    dsimp only [w]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hmem : ∀ t : Fin n, InKSoS d k ℓ (Ys t) := fun t =>
    inKSoS_boolean (y := rowSign (D t)) (fun i => by unfold rowSign; cases D t i <;> norm_num)
  have hconv := inKSoS_convex_finset (Finset.univ : Finset (Fin n)) w (fun t _ => hw_nn t) hw_sum
    Ys (fun t _ => hmem t)
  have heq : (fun U => ∑ t : Fin n, w t * Ys t U) = empiricalParity D := by
    funext U; unfold empiricalParity; dsimp only [w, Ys]; rw [← Finset.mul_sum]
  rwa [heq] at hconv

/-- **Hamming Sensitivity of Empirical Parities**: changing one row changes every `μ_U(D)`
by at most `2 / n`. -/
theorem empiricalParity_hamming_sens {n d k : ℕ} (hn : 1 ≤ n)
    {D D' : Fin n → (Fin d → Bool)} (hadj : DPTheory.HammingAdj D D') (U : ScopeSet d k) :
    |empiricalParity D U - empiricalParity D' U| ≤ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold empiricalParity
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ)),
      ← Finset.sum_sub_distrib]
  have hdiff_le : |∑ t : Fin n, ((∏ i ∈ U.1, rowSign (D t) i) - ∏ i ∈ U.1, rowSign (D' t) i)| ≤ 2 := by
    let S := Finset.univ.filter (fun t : Fin n => D t ≠ D' t)
    have hcard : S.card ≤ 1 := hadj
    have hsum_eq : ∑ t : Fin n, ((∏ i ∈ U.1, rowSign (D t) i) - ∏ i ∈ U.1, rowSign (D' t) i) =
        ∑ t ∈ S, ((∏ i ∈ U.1, rowSign (D t) i) - ∏ i ∈ U.1, rowSign (D' t) i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin n => D t ≠ D' t)]
      have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin n => ¬D t ≠ D' t),
          ((∏ i ∈ U.1, rowSign (D t) i) - ∏ i ∈ U.1, rowSign (D' t) i) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have heq : D t = D' t := by simpa using (Finset.mem_filter.mp ht).2
        simp [heq]
      rw [h0, add_zero]
    rw [hsum_eq]
    have hterm : ∀ t : Fin n, |(∏ i ∈ U.1, rowSign (D t) i) - ∏ i ∈ U.1, rowSign (D' t) i| ≤ 2 := by
      intro t
      have hp1 : |∏ i ∈ U.1, rowSign (D t) i| = 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_eq_one fun i _ => by unfold rowSign; cases D t i <;> simp
      have hp2 : |∏ i ∈ U.1, rowSign (D' t) i| = 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_eq_one fun i _ => by unfold rowSign; cases D' t i <;> simp
      calc
        |(∏ i ∈ U.1, rowSign (D t) i) - ∏ i ∈ U.1, rowSign (D' t) i|
          ≤ |∏ i ∈ U.1, rowSign (D t) i| + |∏ i ∈ U.1, rowSign (D' t) i| := abs_sub _ _
        _ = 2 := by rw [hp1, hp2]; norm_num
    calc
      |∑ t ∈ S, ((∏ i ∈ U.1, rowSign (D t) i) - ∏ i ∈ U.1, rowSign (D' t) i)|
        ≤ ∑ t ∈ S, |(∏ i ∈ U.1, rowSign (D t) i) - ∏ i ∈ U.1, rowSign (D' t) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ S, (2 : ℝ) := Finset.sum_le_sum fun t _ => hterm t
      _ = (S.card : ℝ) * 2 := by simp
      _ ≤ 1 * 2 := by
          have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
          linarith
      _ = 2 := one_mul 2
  calc
    1 / (n : ℝ) * |∑ t : Fin n, ((∏ i ∈ U.1, rowSign (D t) i) - ∏ i ∈ U.1, rowSign (D' t) i)|
      ≤ 1 / (n : ℝ) * 2 := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    _ = 2 / (n : ℝ) := by ring

/-- Exact `k`-way marginal query `q_{S, b}(D) = (1/n) ∑_{t=1}^n 1[∀ j ∈ S, D t j = b j]`. -/
noncomputable def marginalQuery {n d : ℕ} (D : Fin n → (Fin d → Bool))
    (S : Finset (Fin d)) (b : Fin d → Bool) : ℝ :=
  (1 / (n : ℝ)) * ∑ t : Fin n, if ∀ j ∈ S, D t j = b j then (1 : ℝ) else 0

/-- Fourier marginal evaluator from any parity table `T : ScopeSet d k → ℝ` (Eq. `eq:fourier`). -/
noncomputable def fourierMarginal {d k : ℕ} (T : ScopeSet d k → ℝ)
    (S : Finset (Fin d)) (_hS : S.card ≤ k) (b : Fin d → Bool) : ℝ :=
  (1 / (2 : ℝ) ^ S.card) *
    (1 + ∑ U ∈ S.powerset.erase ∅,
      if hU : 1 ≤ U.card ∧ U.card ≤ k then
        (∏ j ∈ U, rowSign b j) * T ⟨U, hU⟩
      else 0)

/-- **Exact Fourier Expansion of `k`-Way Marginals** (Eq. `eq:fourier` of `prob01_book.tex`):
`marginalQuery D S b = fourierMarginal (empiricalParity D) S hS b` for every `n ≥ 1`, `|S| ≤ k`. -/
theorem marginalQuery_eq_fourier {n d k : ℕ} (hn : 1 ≤ n)
    (D : Fin n → (Fin d → Bool)) (S : Finset (Fin d)) (hS : S.card ≤ k) (b : Fin d → Bool) :
    marginalQuery D S b = fourierMarginal (empiricalParity D) S hS b := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Per-row exact Boolean Fourier identity: `∏_{j ∈ S} (1 + b_j x_j) = 2^{|S|} 1[∀ j ∈ S, x_j = b_j]`
  have hrow : ∀ x : Fin d → Bool,
      (if ∀ j ∈ S, x j = b j then (1 : ℝ) else 0) =
        (1 / (2 : ℝ) ^ S.card) *
          (1 + ∑ U ∈ S.powerset.erase ∅, (∏ j ∈ U, rowSign b j) * (∏ j ∈ U, rowSign x j)) := by
    intro x
    have hprod : ∏ j ∈ S, (1 + rowSign b j * rowSign x j) =
        if ∀ j ∈ S, x j = b j then (2 : ℝ) ^ S.card else 0 := by
      by_cases hall : ∀ j ∈ S, x j = b j
      · simp only [eq_true hall, ↓reduceIte]
        have h2 : ∀ j ∈ S, (1 : ℝ) + rowSign b j * rowSign x j = 2 := fun j hj => by
          unfold rowSign; rw [hall j hj]; cases b j <;> norm_num
        rw [Finset.prod_congr rfl h2, Finset.prod_const]
      · simp only [eq_false hall, ↓reduceIte]
        simp only [not_forall] at hall
        rcases hall with ⟨j₀, hj₀, hne⟩
        refine Finset.prod_eq_zero hj₀ ?_
        unfold rowSign
        cases h1 : b j₀ <;> cases h2 : x j₀ <;> simp_all
    have hexp : ∏ j ∈ S, (1 + rowSign b j * rowSign x j) =
        1 + ∑ U ∈ S.powerset.erase ∅, (∏ j ∈ U, rowSign b j) * (∏ j ∈ U, rowSign x j) := by
      rw [Finset.prod_one_add]
      have hmem : (∅ : Finset (Fin d)) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset S)
      rw [← Finset.add_sum_erase _ _ hmem, Finset.prod_empty]
      congr 1
      refine Finset.sum_congr rfl fun U _ => Finset.prod_mul_distrib
    rw [← hexp, hprod]
    split_ifs
    · field_simp
    · simp
  unfold marginalQuery fourierMarginal
  simp_rw [hrow, ← Finset.mul_sum]
  rw [mul_left_comm]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, mul_add]
  have h1 : 1 / (n : ℝ) * (n : ℝ) = 1 := by field_simp [hn_ne]
  rw [h1]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hU_mem : U ∈ S.powerset := (Finset.mem_erase.mp hU).2
  have hU_ne : U ≠ ∅ := (Finset.mem_erase.mp hU).1
  have hU_card : 1 ≤ U.card ∧ U.card ≤ k :=
    ⟨Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hU_ne),
      le_trans (Finset.card_le_card (Finset.mem_powerset.mp hU_mem)) hS⟩
  simp only [hU_card.1, hU_card.2, and_self, ↓reduceDIte, empiricalParity]
  rw [← Finset.mul_sum]; ring

/-- **Exact `ℓ_∞` Marginal Error Transfer**:
if `∀ U, |Tbar U - μ_U(D)| ≤ α`, then every nonempty `k`-way marginal query evaluated via
`fourierMarginal` has error at most `(1 - 2^{-|S|}) α < α`. -/
theorem marginalQuery_error_of_parity_error {n d k : ℕ} (hn : 1 ≤ n)
    (D : Fin n → (Fin d → Bool)) (Tbar : ScopeSet d k → ℝ)
    {α : ℝ} (hα : 0 < α) (herr : ∀ U : ScopeSet d k, |Tbar U - empiricalParity D U| ≤ α)
    (S : Finset (Fin d)) (_hS_ne : S.Nonempty) (hS : S.card ≤ k) (b : Fin d → Bool) :
    |fourierMarginal Tbar S hS b - marginalQuery D S b| ≤ (1 - 1 / (2 : ℝ) ^ S.card) * α ∧
    |fourierMarginal Tbar S hS b - marginalQuery D S b| < α := by
  rw [marginalQuery_eq_fourier hn D S hS b]
  unfold fourierMarginal
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ S.card)]
  have hsub :
      (1 + ∑ U ∈ S.powerset.erase ∅,
          if hU : 1 ≤ U.card ∧ U.card ≤ k then (∏ j ∈ U, rowSign b j) * Tbar ⟨U, hU⟩ else 0) -
      (1 + ∑ U ∈ S.powerset.erase ∅,
          if hU : 1 ≤ U.card ∧ U.card ≤ k then (∏ j ∈ U, rowSign b j) * empiricalParity D ⟨U, hU⟩ else 0) =
      ∑ U ∈ S.powerset.erase ∅,
        if hU : 1 ≤ U.card ∧ U.card ≤ k then
          (∏ j ∈ U, rowSign b j) * (Tbar ⟨U, hU⟩ - empiricalParity D ⟨U, hU⟩)
        else 0 := by
    have : ∀ x y : ℝ, (1 + x) - (1 + y) = x - y := fun _ _ => by ring
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs <;> ring
  rw [hsub]
  have hsum_le : |∑ U ∈ S.powerset.erase ∅,
      if hU : 1 ≤ U.card ∧ U.card ≤ k then
        (∏ j ∈ U, rowSign b j) * (Tbar ⟨U, hU⟩ - empiricalParity D ⟨U, hU⟩)
      else 0| ≤ ((2 : ℝ) ^ S.card - 1) * α := by
    calc
      |∑ U ∈ S.powerset.erase ∅, _|
        ≤ ∑ U ∈ S.powerset.erase ∅, |if hU : 1 ≤ U.card ∧ U.card ≤ k then
            (∏ j ∈ U, rowSign b j) * (Tbar ⟨U, hU⟩ - empiricalParity D ⟨U, hU⟩) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _U ∈ S.powerset.erase ∅, α := by
          refine Finset.sum_le_sum fun U _ => ?_
          split_ifs with hU
          · rw [abs_mul, Finset.abs_prod]
            have h1 : ∏ j ∈ U, |rowSign b j| = 1 :=
              Finset.prod_eq_one fun j _ => by unfold rowSign; cases b j <;> simp
            rw [h1, one_mul]; exact herr ⟨U, hU⟩
          · rw [abs_zero]; exact hα.le
      _ = ((S.powerset.erase ∅).card : ℝ) * α := by simp
      _ = ((2 : ℝ) ^ S.card - 1) * α := by
          congr 1
          have hmem : (∅ : Finset (Fin d)) ∈ S.powerset := Finset.mem_powerset.mpr (Finset.empty_subset S)
          rw [Finset.card_erase_of_mem hmem, Finset.card_powerset]
          have hge1 : 1 ≤ 2 ^ S.card := Nat.one_le_pow _ _ (by norm_num)
          rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have h1 : 1 / (2 : ℝ) ^ S.card * |∑ U ∈ S.powerset.erase ∅,
      if hU : 1 ≤ U.card ∧ U.card ≤ k then
        (∏ j ∈ U, rowSign b j) * (Tbar ⟨U, hU⟩ - empiricalParity D ⟨U, hU⟩)
      else 0| ≤ (1 - 1 / (2 : ℝ) ^ S.card) * α := by
    calc
      1 / (2 : ℝ) ^ S.card * |∑ U ∈ S.powerset.erase ∅, _|
        ≤ 1 / (2 : ℝ) ^ S.card * (((2 : ℝ) ^ S.card - 1) * α) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 - 1 / (2 : ℝ) ^ S.card) * α := by
          have hne : (2 : ℝ) ^ S.card ≠ 0 := by positivity
          field_simp [hne]
  refine ⟨h1, lt_of_le_of_lt h1 ?_⟩
  have hpos : 0 < 1 / (2 : ℝ) ^ S.card := by positivity
  nlinarith

/-- Piecewise-linear `(4/α)`-Lipschitz ramp loss `ℓ_U(D) = clip_{[0, 1]}((|T_hat - μ| - α/2) / (α/4))`. -/
noncomputable def rampLoss (α T_hat μ : ℝ) : ℝ :=
  max 0 (min 1 ((|T_hat - μ| - α / 2) / (α / 4)))

lemma rampLoss_bounds {α : ℝ} (hα : 0 < α) (T_hat μ : ℝ) :
    0 ≤ rampLoss α T_hat μ ∧
    rampLoss α T_hat μ ≤ 1 ∧
    (α < |T_hat - μ| → rampLoss α T_hat μ = 1) ∧
    rampLoss α T_hat μ ≤ (4 / α ^ 2) * (T_hat - μ) ^ 2 := by
  unfold rampLoss
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _), ?_, ?_⟩
  · intro hgt
    have h1 : 1 ≤ (|T_hat - μ| - α / 2) / (α / 4) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < α / 4)]; linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]
  · by_cases hhalf : |T_hat - μ| ≤ α / 2
    · have hle0 : (|T_hat - μ| - α / 2) / (α / 4) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have h0 : max 0 (min 1 ((|T_hat - μ| - α / 2) / (α / 4))) = 0 :=
        max_eq_left (le_trans (min_le_right _ _) hle0)
      rw [h0]; positivity
    · have hgt : α / 2 < |T_hat - μ| := lt_of_not_ge hhalf
      have hsq : α ^ 2 / 4 ≤ (T_hat - μ) ^ 2 := by
        have h1 : (α / 2) ^ 2 ≤ |T_hat - μ| ^ 2 := pow_le_pow_left₀ (by positivity) hgt.le 2
        rw [sq_abs] at h1; linarith
      have h1_le : 1 ≤ (4 / α ^ 2) * (T_hat - μ) ^ 2 := by
        have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
        rw [div_mul_eq_mul_div, one_le_div hα2]; linarith
      exact le_trans (max_le zero_le_one (min_le_left _ _)) h1_le

lemma rampLoss_lipschitz {α : ℝ} (hα : 0 < α) (T_hat μ₁ μ₂ : ℝ) :
    |rampLoss α T_hat μ₁ - rampLoss α T_hat μ₂| ≤ (4 / α) * |μ₁ - μ₂| := by
  unfold rampLoss
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb, sub_self, abs_zero]
    · exact le_rfl
    · rw [abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
    · rw [abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
    · exact abs_nonneg _
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb, sub_self, abs_zero]
    · exact le_rfl
    · rw [abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
    · rw [abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]
    · exact abs_nonneg _
  refine le_trans (hmax _ _) (le_trans (hmin _ _) ?_)
  have hsub : (|T_hat - μ₁| - α / 2) / (α / 4) - (|T_hat - μ₂| - α / 2) / (α / 4) =
      (4 / α) * (|T_hat - μ₁| - |T_hat - μ₂|) := by field_simp [hα.ne']; ring
  rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / α)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htri : |(|T_hat - μ₁| - |T_hat - μ₂|)| ≤ |(T_hat - μ₁) - (T_hat - μ₂)| := abs_abs_sub_abs_le _ _
  have heq : (T_hat - μ₁) - (T_hat - μ₂) = -(μ₁ - μ₂) := by ring
  rw [heq, abs_neg] at htri
  exact htri

/-- **Single Query-Draw Privacy (PureDP + zCDP directly via `DPTheory.expMechPMF_pureDP` and `pureDP_to_zcdp_pmf`)**:
conditioned on rounds `1, ..., t - 1` (`t - 1 ≤ T`), the exponential-weights query draw
`expMechPMF` with cumulative ramp-loss score `s_U^{(t)}(D)` and `η = 1/2` satisfies
`(8 T / (α n))`-`DPTheory.PureDP` AND `(32 T² / (α² n²))`-`DPTheory.ZCDP` under `DPTheory.HammingAdj`. -/
theorem queryDraw_pureDP_and_zcdp {n d k T : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 1 ≤ k) (hT : 1 ≤ T)
    {α : ℝ} (hα : 0 < α)
    (prevCount : ℕ) (hprev : prevCount ≤ T)
    (prevHat : Fin prevCount → ScopeSet d k → ℝ) :
    let score : (Fin n → (Fin d → Bool)) → ScopeSet d k → ℝ :=
      fun D U => ∑ s : Fin prevCount, rampLoss α (prevHat s U) (empiricalParity D U)
    let Δ : ℝ := 8 * (T : ℝ) / (α * (n : ℝ))
    letI : Nonempty (ScopeSet d k) :=
      ⟨⟨{⟨0, by omega⟩}, by simp [hk]⟩⟩
    DPTheory.PureDP (fun D => (DPTheory.expMechPMF score Δ Δ D).toMeasure)
        DPTheory.HammingAdj (8 * (T : ℝ) / (α * (n : ℝ))) ∧
    DPTheory.ZCDP (fun D => (DPTheory.expMechPMF score Δ Δ D).toMeasure)
        DPTheory.HammingAdj (32 * (T : ℝ) ^ 2 / (α ^ 2 * (n : ℝ) ^ 2)) := by
  intro score Δ
  let _inst : Nonempty (ScopeSet d k) := ⟨⟨{⟨0, by omega⟩}, by simp [hk]⟩⟩
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hsens : ∀ D D' : Fin n → (Fin d → Bool), DPTheory.HammingAdj D D' →
      ∀ U : ScopeSet d k, |score D U - score D' U| ≤ Δ := by
    intro D D' hadj U
    dsimp only [score, Δ]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ s : Fin prevCount, (rampLoss α (prevHat s U) (empiricalParity D U) -
          rampLoss α (prevHat s U) (empiricalParity D' U))|
        ≤ ∑ s : Fin prevCount, |rampLoss α (prevHat s U) (empiricalParity D U) -
            rampLoss α (prevHat s U) (empiricalParity D' U)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin prevCount, (4 / α) * (2 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          exact le_trans (rampLoss_lipschitz hα (prevHat s U) _ _)
            (mul_le_mul_of_nonneg_left (empiricalParity_hamming_sens hn hadj U) (by positivity))
      _ = (prevCount : ℝ) * ((4 / α) * (2 / (n : ℝ))) := by simp
      _ ≤ (T : ℝ) * ((4 / α) * (2 / (n : ℝ))) := by
          have : (prevCount : ℝ) ≤ (T : ℝ) := by exact_mod_cast hprev
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 8 * (T : ℝ) / (α * (n : ℝ)) := by ring
  have hpure : DPTheory.PureDP (fun D => (DPTheory.expMechPMF score Δ Δ D).toMeasure)
      DPTheory.HammingAdj Δ :=
    DPTheory.expMechPMF_pureDP hΔ_pos hΔ_pos.le hsens
  have hzcdp : DPTheory.ZCDP (fun D => (DPTheory.expMechPMF score Δ Δ D).toMeasure)
      DPTheory.HammingAdj (Δ ^ 2 / 2) :=
    pureDP_to_zcdp_pmf (fun _ _ h => DPTheory.hammingAdj_symm h) hΔ_pos.le hpure
  have hrho : Δ ^ 2 / 2 = 32 * (T : ℝ) ^ 2 / (α ^ 2 * (n : ℝ) ^ 2) := by
    dsimp only [Δ]; ring
  rw [hrho] at hzcdp
  exact ⟨hpure, hzcdp⟩

/-- **Weighted Gaussian Release Privacy (`DPTheory.ZCDP`)**:
conditioned on the empirical weights `W_hat` on active support `supp` (`∑_{U ∈ supp} W_hat U ≤ 1`,
`W_hat U > 0` on `supp`), releasing independent `𝒩(μ_U(D), σ₀² / W_hat U)` across `supp`
satisfies `(2 / (σ₀² n²))`-`DPTheory.ZCDP` under `DPTheory.HammingAdj`. -/
theorem weighted_gaussian_zcdp {n d k : ℕ} (hn : 1 ≤ n)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (supp : Finset (ScopeSet d k))
    (W_hat : ScopeSet d k → ℝ)
    (hW_pos : ∀ U ∈ supp, 0 < W_hat U)
    (hW_sum : ∑ U ∈ supp, W_hat U ≤ 1) :
    let v : { U // U ∈ supp } → ℝ≥0 := fun U => ⟨σ₀ ^ 2 / W_hat U.1, by
      have := hW_pos U.1 U.2; positivity⟩
    DPTheory.ZCDP
      (fun D : Fin n → (Fin d → Bool) =>
        Measure.pi fun U : { U // U ∈ supp } => gaussianReal (empiricalParity D U.1) (v U))
      DPTheory.HammingAdj (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) := by
  intro v D D' hadj r hr
  have hv_ne : ∀ U : { U // U ∈ supp }, v U ≠ 0 := fun U => by
    intro h0
    have hval : σ₀ ^ 2 / W_hat U.1 = 0 := congrArg NNReal.toReal h0
    have hpos : 0 < σ₀ ^ 2 / W_hat U.1 := div_pos (sq_pos_of_pos hσ₀) (hW_pos U.1 U.2)
    linarith
  rw [renyiDiv_pi_gaussianReal hr _ _ v hv_ne]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm : ∀ U : { U // U ∈ supp },
      r * (empiricalParity D U.1 - empiricalParity D' U.1) ^ 2 / (2 * (v U : ℝ)) ≤
        r * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) * W_hat U.1 := by
    intro U
    have hW_p : 0 < W_hat U.1 := hW_pos U.1 U.2
    have hsens := empiricalParity_hamming_sens hn hadj U.1
    have hsq : (empiricalParity D U.1 - empiricalParity D' U.1) ^ 2 ≤ (2 / (n : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsens 2
    have hv_val : (v U : ℝ) = σ₀ ^ 2 / W_hat U.1 := rfl
    rw [hv_val]
    have hdiv_eq : r * (empiricalParity D U.1 - empiricalParity D' U.1) ^ 2 / (2 * (σ₀ ^ 2 / W_hat U.1)) =
        (r * W_hat U.1 / (2 * σ₀ ^ 2)) * (empiricalParity D U.1 - empiricalParity D' U.1) ^ 2 := by
      field_simp [hW_p.ne', hσ₀.ne']
    rw [hdiv_eq]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ r * W_hat U.1 / (2 * σ₀ ^ 2))
    refine le_trans hmul (le_of_eq ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hσ₀.ne', hn_ne]
  calc
    ∑ U : { U // U ∈ supp },
        r * (empiricalParity D U.1 - empiricalParity D' U.1) ^ 2 / (2 * (v U : ℝ))
      ≤ ∑ U : { U // U ∈ supp }, r * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) * W_hat U.1 :=
        Finset.sum_le_sum fun U _ => hterm U
    _ = r * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) * ∑ U : { U // U ∈ supp }, W_hat U.1 := by
        rw [← Finset.mul_sum]
    _ = r * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) * ∑ U ∈ supp, W_hat U := by
        congr 1; exact Finset.sum_coe_sort supp W_hat
    _ ≤ r * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) * 1 :=
        mul_le_mul_of_nonneg_left hW_sum (by positivity)
    _ = r * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) := mul_one _

/-- **zCDP Budget Arithmetic and `(ε, δ)`-ApproxDP Conversion** (Appendix A.2 & B.3 of
`prob01_book.tex`):
when `n ≥ 32 √S T^{3/2} √(ln(1/δ')) / (ε α)`, `σ₀ = 8 √(T ln(1/δ')) / (ε n)`, `ε ∈ (0, 1]`,
and `δ' = δ / 2 ∈ (0, 1/4)`, the budget `ρ_tot = S T · 32 T² / (α² n²) + T · 2 / (σ₀² n²)`
satisfies `ρ_tot ≤ ε² / (16 ln(1/δ'))`, so any `ρ_tot`-`ZCDP` mechanism `M` converts via
`zcdp_to_approxDP` to `(ε, δ/2)`-`ApproxDP`, and any mechanism `M_rd` within TV distance
`δ / (2 (1 + e^ε))` of `M` satisfies `(ε, δ)`-`ApproxDP`.
Below, `boostingTranscript_zcdp` discharges `hM_zcdp` for the actual `T`-round boosting transcript
via `zcdp_adaptive_pi`. -/
theorem theorem2_zcdp_budget_and_approxDP_conversion
    {α β : Type*} [MeasurableSpace β]
    {Adj : α → α → Prop}
    {M M_rd : α → Measure β}
    [∀ x, IsProbabilityMeasure (M x)] [∀ x, IsProbabilityMeasure (M_rd x)]
    {S T n : ℕ} (hS : 1 ≤ S) (hT : 1 ≤ T) (hn : 1 ≤ n)
    {ε δ α_err : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hα : 0 < α_err)
    (hn_priv : 32 * Real.sqrt (S : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2) *
      Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α_err) ≤ (n : ℝ))
    (hM_zcdp : DPTheory.ZCDP M Adj
      ((S : ℝ) * (T : ℝ) * (32 * (T : ℝ) ^ 2 / (α_err ^ 2 * (n : ℝ) ^ 2)) +
        (T : ℝ) * (2 / ((8 * Real.sqrt ((T : ℝ) * Real.log (1 / (δ / 2))) / (ε * (n : ℝ))) ^ 2 * (n : ℝ) ^ 2))))
    (htv : ∀ x, DPTheory.tvProb (M x) (M_rd x) ≤ δ / (2 * (1 + Real.exp ε))) :
    let δ' := δ / 2
    let σ₀ := 8 * Real.sqrt ((T : ℝ) * Real.log (1 / δ')) / (ε * (n : ℝ))
    let ρ_tot := (S : ℝ) * (T : ℝ) * (32 * (T : ℝ) ^ 2 / (α_err ^ 2 * (n : ℝ) ^ 2)) +
      (T : ℝ) * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2))
    ρ_tot ≤ ε ^ 2 / (16 * Real.log (1 / δ')) ∧
    DPTheory.ApproxDP M Adj ε (δ / 2) ∧
    DPTheory.ApproxDP M_rd Adj ε δ := by
  intro δ' σ₀ ρ_tot
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; linarith
  have hδ'_lt : δ' < 1 / 4 := by dsimp only [δ']; linarith
  have hδ'_lt1 : δ' < 1 := by linarith
  have hlog4 : Real.log 4 < Real.log (1 / δ') := by
    apply Real.log_lt_log (by norm_num)
    rw [lt_div_iff₀ hδ'_pos]; linarith
  have hlog4_gt : (1 : ℝ) < Real.log 4 := by
    have h1 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h1, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hlog_pos : 0 < Real.log (1 / δ') := by linarith
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Bound Term 1 (`32 S T^3 / (α² n²) ≤ ε² / (32 ln(1/δ'))`)
  have hT32_sq : ((T : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (T : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
    norm_num
  have hterm1 : (S : ℝ) * (T : ℝ) * (32 * (T : ℝ) ^ 2 / (α_err ^ 2 * (n : ℝ) ^ 2)) ≤
      ε ^ 2 / (32 * Real.log (1 / δ')) := by
    have hmul : 32 * Real.sqrt (S : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (1 / δ')) ≤
        (n : ℝ) * (ε * α_err) := (div_le_iff₀ (mul_pos hε0 hα)).mp hn_priv
    have hsq : (32 * Real.sqrt (S : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (1 / δ'))) ^ 2 ≤
        ((n : ℝ) * (ε * α_err)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hS_pos.le, hT32_sq,
        Real.sq_sqrt hlog_pos.le, mul_pow, mul_pow] at hsq
    have hdiv : (S : ℝ) * (T : ℝ) * (32 * (T : ℝ) ^ 2 / (α_err ^ 2 * (n : ℝ) ^ 2)) =
        32 * (S : ℝ) * (T : ℝ) ^ 3 / (α_err ^ 2 * (n : ℝ) ^ 2) := by ring
    rw [hdiv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hsq]
  -- Simplify Term 2 (`2 T / (σ₀² n²) = ε² / (32 ln(1/δ'))`)
  have hterm2 : (T : ℝ) * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) = ε ^ 2 / (32 * Real.log (1 / δ')) := by
    dsimp only [σ₀]
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hT_pos.le hlog_pos.le)]
    field_simp [hT_pos.ne', hlog_pos.ne', hε0.ne', hn_pos.ne']
    ring
  have hρ_le : ρ_tot ≤ ε ^ 2 / (16 * Real.log (1 / δ')) := by
    dsimp only [ρ_tot]
    have hadd : ε ^ 2 / (32 * Real.log (1 / δ')) + ε ^ 2 / (32 * Real.log (1 / δ')) =
        ε ^ 2 / (16 * Real.log (1 / δ')) := by
      field_simp [hlog_pos.ne']; ring
    linarith
  have hρ_pos : 0 < ρ_tot := by
    dsimp only [ρ_tot]; rw [hterm2]; positivity
  -- Convert `ρ_tot`-zCDP to `(ε, δ/2)`-ApproxDP via `zcdp_to_approxDP`
  have hM_approx_raw := zcdp_to_approxDP hρ_pos hδ'_pos hδ'_lt1 hM_zcdp
  have hε_le : ρ_tot + 2 * Real.sqrt (ρ_tot * Real.log (1 / δ')) ≤ ε := by
    have h1 : ρ_tot ≤ ε / 16 := by
      have h16 : 16 ≤ 16 * Real.log (1 / δ') := by linarith
      calc
        ρ_tot ≤ ε ^ 2 / (16 * Real.log (1 / δ')) := hρ_le
        _ ≤ ε ^ 2 / 16 := div_le_div_of_nonneg_left (sq_nonneg ε) (by norm_num) h16
        _ ≤ ε / 16 := by nlinarith [sq_nonneg ε]
    have h2 : 2 * Real.sqrt (ρ_tot * Real.log (1 / δ')) ≤ ε / 2 := by
      have hprod : ρ_tot * Real.log (1 / δ') ≤ (ε / 4) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hρ_le hlog_pos.le
        have hsimp : ε ^ 2 / (16 * Real.log (1 / δ')) * Real.log (1 / δ') = (ε / 4) ^ 2 := by
          field_simp [hlog_pos.ne']; ring
        linarith
      have hsq := Real.sqrt_le_sqrt hprod
      rw [Real.sqrt_sq (by positivity : 0 ≤ ε / 4)] at hsq
      linarith
    linarith
  have hM_approx : DPTheory.ApproxDP M Adj ε (δ / 2) :=
    hM_approx_raw.mono hε_le le_rfl
  -- TV-coupling to `(ε, δ)`-ApproxDP via `approxDP_of_tvProb`
  have hMrd_approx : DPTheory.ApproxDP M_rd Adj ε δ := by
    have htv_dp := approxDP_of_tvProb hδ'_pos.le (by positivity) hM_approx htv
    refine htv_dp.mono le_rfl (le_of_eq ?_)
    have hpos : (1 : ℝ) + Real.exp ε ≠ 0 := by positivity
    field_simp [hpos]; ring
  exact ⟨hρ_le, hM_approx, hMrd_approx⟩

/-! #### 6.3 Weighted SoS Projection Optimality, Boosting Potential, Median Contradiction & Statistical Guarantee for Vadhan 7.9 -/

/-- **Weighted SoS Projection Optimality** (Appendix A.3 Step 1 of `prob01_book.tex`):
for any `T_hat ∈ 𝒦_{SoS, 4r}^{(2r+1)}` achieving `α²/100`-approximate optimality on the
weighted projection objective with noise `G_U = (σ₀ / √(W_hat U)) g_U` (`g ~ 𝒩(0, I)`),
`‖T_hat - μ(D)‖_{W_hat}² ≤ 2 σ₀ (sosWidth W_hat g + sosWidth W_hat (-g)) + α²/100`. -/
theorem weighted_sos_projection_optimality {n d r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (D : Fin n → (Fin d → Bool))
    (W_hat : ScopeSet d (2 * r + 1) → ℝ) (hW_nn : ∀ U, 0 ≤ W_hat U)
    {σ₀ α : ℝ} (hσ₀ : 0 ≤ σ₀)
    (g : ScopeSet d (2 * r + 1) → ℝ)
    (T_hat : ScopeSet d (2 * r + 1) → ℝ)
    (hThat : InKSoS d (2 * r + 1) (2 * r) T_hat)
    (hopt :
      ∑ U : ScopeSet d (2 * r + 1),
          (if W_hat U > 0 then
            W_hat U * (T_hat U - empiricalParity D U - σ₀ / Real.sqrt (W_hat U) * g U) ^ 2
          else 0) ≤
        (∑ U : ScopeSet d (2 * r + 1),
          (if W_hat U > 0 then
            W_hat U * (-(σ₀ / Real.sqrt (W_hat U) * g U)) ^ 2
          else 0)) + α ^ 2 / 100) :
    ∑ U : ScopeSet d (2 * r + 1), W_hat U * (T_hat U - empiricalParity D U) ^ 2 ≤
      2 * σ₀ * (sosWidth W_hat g + sosWidth W_hat (-g)) + α ^ 2 / 100 := by
  -- Expand squares pointwise on `W_hat U > 0`
  have hdiff : ∑ U : ScopeSet d (2 * r + 1), W_hat U * (T_hat U - empiricalParity D U) ^ 2 ≤
      2 * σ₀ * ∑ U : ScopeSet d (2 * r + 1),
        Real.sqrt (W_hat U) * g U * (T_hat U - empiricalParity D U) + α ^ 2 / 100 := by
    have hrew : ∀ U : ScopeSet d (2 * r + 1),
        W_hat U * (T_hat U - empiricalParity D U) ^ 2 -
          2 * σ₀ * (Real.sqrt (W_hat U) * g U * (T_hat U - empiricalParity D U)) =
        (if W_hat U > 0 then
            W_hat U * (T_hat U - empiricalParity D U - σ₀ / Real.sqrt (W_hat U) * g U) ^ 2
          else 0) -
        (if W_hat U > 0 then
            W_hat U * (-(σ₀ / Real.sqrt (W_hat U) * g U)) ^ 2
          else 0) := by
      intro U
      by_cases hpos : W_hat U > 0
      · simp only [hpos, ↓reduceIte]
        set s := Real.sqrt (W_hat U)
        have hs : W_hat U = s ^ 2 := (Real.sq_sqrt hpos.le).symm
        have hne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        rw [hs]
        field_simp [hne]
        ring
      · have h0 : W_hat U = 0 := le_antisymm (not_lt.mp hpos) (hW_nn U)
        simp [h0]
    have hsum_eq :
        (∑ U, W_hat U * (T_hat U - empiricalParity D U) ^ 2) -
          2 * σ₀ * ∑ U, Real.sqrt (W_hat U) * g U * (T_hat U - empiricalParity D U) =
        (∑ U, if W_hat U > 0 then
            W_hat U * (T_hat U - empiricalParity D U - σ₀ / Real.sqrt (W_hat U) * g U) ^ 2
          else 0) -
        (∑ U, if W_hat U > 0 then
            W_hat U * (-(σ₀ / Real.sqrt (W_hat U) * g U)) ^ 2
          else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun U _ => hrew U
    linarith
  -- Split `∑ √W_hat g (T_hat - μ(D)) = ∑ √W_hat g T_hat + ∑ √W_hat (-g) μ(D)`
  have hbdd : ∀ g' : ScopeSet d (2 * r + 1) → ℝ,
      BddAbove { v : ℝ | ∃ Y : ScopeSet d (2 * r + 1) → ℝ,
        InKSoS d (2 * r + 1) (2 * r) Y ∧
        v = ∑ U : ScopeSet d (2 * r + 1), Real.sqrt (W_hat U) * g' U * Y U } := fun g' => by
    refine ⟨∑ U, |Real.sqrt (W_hat U) * g' U|, ?_⟩
    rintro v ⟨Y, hY, rfl⟩
    refine Finset.sum_le_sum fun U _ => ?_
    have habs := inKSoS_abs_le_one (by omega : 2 * r + 1 ≤ 2 * (2 * r)) hY U
    calc
      Real.sqrt (W_hat U) * g' U * Y U ≤ |Real.sqrt (W_hat U) * g' U * Y U| := le_abs_self _
      _ = |Real.sqrt (W_hat U) * g' U| * |Y U| := abs_mul _ _
      _ ≤ |Real.sqrt (W_hat U) * g' U| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = |Real.sqrt (W_hat U) * g' U| := mul_one _
  have h1 : ∑ U, Real.sqrt (W_hat U) * g U * T_hat U ≤ sosWidth W_hat g :=
    le_csSup (hbdd g) ⟨T_hat, hThat, rfl⟩
  have h2 : ∑ U, Real.sqrt (W_hat U) * (-g) U * empiricalParity D U ≤ sosWidth W_hat (-g) :=
    le_csSup (hbdd (-g)) ⟨empiricalParity D, inKSoS_empiricalParity hn D, rfl⟩
  have hsplit : ∑ U, Real.sqrt (W_hat U) * g U * (T_hat U - empiricalParity D U) =
      (∑ U, Real.sqrt (W_hat U) * g U * T_hat U) +
      (∑ U, Real.sqrt (W_hat U) * (-g) U * empiricalParity D U) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => by simp only [Pi.neg_apply]; ring
  rw [hsplit] at hdiff
  nlinarith

/-- Convexity of `z ↦ e^{η z}` on `[0, 1]`: `e^{η z} ≤ 1 + (e^η - 1) z`. -/
lemma exp_le_linear_unit (η : ℝ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp (η * z) ≤ 1 + (Real.exp η - 1) * z := by
  have h := (convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ η)
    (sub_nonneg.mpr hz1) hz0 (by ring))
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at h
  have hmul : z * η = η * z := mul_comm z η
  rw [hmul] at h
  linarith

/-- Exact numerical boosting constant (Appendix A.3 Step 3 of `prob01_book.tex`):
`1 + (e^{1/2} - 1) / 4 ≤ e^{0.1503}`. -/
lemma boosting_step_constant :
    1 + (Real.exp (1 / 2 : ℝ) - 1) / 4 ≤ Real.exp (0.1503 : ℝ) := by
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hhalf_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hhalf_lt : Real.exp (1 / 2 : ℝ) < 1.6487213 := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 < (1.6487213 : ℝ) ^ 2 := by
      rw [hhalf_sq]; norm_num at he_lt ⊢; linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_ge : (1.162182 : ℝ) ≤ Real.exp (0.1503 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1503) 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  linarith

/-- **Empirical Ramp-Loss Bound `≤ 1/8`** (Appendix A.3 Step 1 of `prob01_book.tex`):
when `n ≥ 1600 √(T ln(1/δ')) (W_k + √(2 ln(4T/β'))) / (ε α²)` and the concentration event
`‖T_hat - μ(D)‖_{W_hat}² ≤ 4 σ₀ (W_k + √(2 ln(4T/β'))) + α²/100` holds, the empirical weighted
ramp loss is at most `1/8`. -/
theorem empirical_ramp_loss_le_eighth {n d k : ℕ} (hn : 1 ≤ n)
    (D : Fin n → (Fin d → Bool))
    (W_hat : ScopeSet d k → ℝ) (hW_nn : ∀ U, 0 ≤ W_hat U)
    (T_hat : ScopeSet d k → ℝ)
    {ε δ' β' α W_k : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hε : 0 < ε) (_hδ' : 0 < Real.log (1 / δ')) (hα : 0 < α)
    (_hW_k : 0 ≤ W_k) (_hβ' : 0 ≤ Real.log (4 * (T : ℝ) / β'))
    (hn_acc : 1600 * Real.sqrt ((T : ℝ) * Real.log (1 / δ')) *
      (W_k + Real.sqrt (2 * Real.log (4 * (T : ℝ) / β'))) / (ε * α ^ 2) ≤ (n : ℝ))
    (hproj :
      ∑ U : ScopeSet d k, W_hat U * (T_hat U - empiricalParity D U) ^ 2 ≤
        4 * (8 * Real.sqrt ((T : ℝ) * Real.log (1 / δ')) / (ε * (n : ℝ))) *
          (W_k + Real.sqrt (2 * Real.log (4 * (T : ℝ) / β'))) + α ^ 2 / 100) :
    ∑ U : ScopeSet d k, W_hat U * rampLoss α (T_hat U) (empiricalParity D U) ≤ 1 / 8 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα
  have hl2_le : ∑ U : ScopeSet d k, W_hat U * (T_hat U - empiricalParity D U) ^ 2 ≤
      α ^ 2 / 32 := by
    have hmul : 1600 * Real.sqrt ((T : ℝ) * Real.log (1 / δ')) *
        (W_k + Real.sqrt (2 * Real.log (4 * (T : ℝ) / β'))) ≤ (n : ℝ) * (ε * α ^ 2) :=
      (div_le_iff₀ (mul_pos hε hα2_pos)).mp hn_acc
    have h1 : 4 * (8 * Real.sqrt ((T : ℝ) * Real.log (1 / δ')) / (ε * (n : ℝ))) *
        (W_k + Real.sqrt (2 * Real.log (4 * (T : ℝ) / β'))) ≤ α ^ 2 / 50 := by
      have hrew : 4 * (8 * Real.sqrt ((T : ℝ) * Real.log (1 / δ')) / (ε * (n : ℝ))) *
          (W_k + Real.sqrt (2 * Real.log (4 * (T : ℝ) / β'))) =
          (32 * Real.sqrt ((T : ℝ) * Real.log (1 / δ')) *
            (W_k + Real.sqrt (2 * Real.log (4 * (T : ℝ) / β')))) / (ε * (n : ℝ)) := by ring
      rw [hrew, div_le_iff₀ (mul_pos hε hn_pos)]
      linarith
    linarith
  calc
    ∑ U : ScopeSet d k, W_hat U * rampLoss α (T_hat U) (empiricalParity D U)
      ≤ ∑ U : ScopeSet d k, W_hat U * ((4 / α ^ 2) * (T_hat U - empiricalParity D U) ^ 2) :=
        Finset.sum_le_sum fun U _ =>
          mul_le_mul_of_nonneg_left (rampLoss_bounds hα (T_hat U) (empiricalParity D U)).2.2.2 (hW_nn U)
    _ = (4 / α ^ 2) * ∑ U : ScopeSet d k, W_hat U * (T_hat U - empiricalParity D U) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U _ => by ring
    _ ≤ (4 / α ^ 2) * (α ^ 2 / 32) := mul_le_mul_of_nonneg_left hl2_le (by positivity)
    _ = 1 / 8 := by field_simp [hα.ne']; ring

/-- Exact median predicate on `Fin T → ℝ`, covering both odd medians and the average of the
two middle order statistics for even `T`. -/
def IsMedian {T : ℕ} (x : Fin T → ℝ) (v : ℝ) : Prop :=
  T ≤ 2 * (Finset.univ.filter fun t => x t ≤ v).card ∧
  T ≤ 2 * (Finset.univ.filter fun t => v ≤ x t).card

/-- If strictly fewer than `T / 2` entries of `x : Fin T → ℝ` deviate from `μ` by more than `α`,
then any median `v` of `x` satisfies `|v - μ| ≤ α`. -/
theorem IsMedian.abs_sub_le {T : ℕ} {x : Fin T → ℝ} {v μ α : ℝ} (hm : IsMedian x v)
    (hc : ((Finset.univ.filter fun t : Fin T => α < |x t - μ|).card : ℝ) < (T : ℝ) / 2) :
    |v - μ| ≤ α := by
  have hc' : 2 * (Finset.univ.filter fun t : Fin T => α < |x t - μ|).card < T := by
    have : (2 * (Finset.univ.filter fun t : Fin T => α < |x t - μ|).card : ℝ) < T := by linarith
    exact_mod_cast this
  by_contra h
  rcases lt_abs.mp (not_le.mp h) with h | h
  · have : (Finset.univ.filter fun t => v ≤ x t).card ≤
        (Finset.univ.filter fun t => α < |x t - μ|).card := by
      refine Finset.card_le_card fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    have := hm.2; omega
  · have : (Finset.univ.filter fun t => x t ≤ v).card ≤
        (Finset.univ.filter fun t => α < |x t - μ|).card := by
      refine Finset.card_le_card fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    have := hm.1; omega

/-- Continuity of a finite pointwise infimum of continuous real-valued functions. -/
lemma continuous_finset_inf' {α X : Type*} [TopologicalSpace X]
    (S : Finset α) (hS : S.Nonempty) (f : α → X → ℝ) (hf : ∀ k ∈ S, Continuous (f k)) :
    Continuous (fun x => S.inf' hS (fun k => f k x)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert a t).inf' hS (fun k => f k x)) =
          fun x => min (f a x) (t.inf' ht (fun k => f k x)) := by
        ext x; exact Finset.inf'_insert ht (fun k => f k x)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun k hk => hf k (Finset.mem_insert_of_mem hk))
    · have ht_eq : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      have heq : (fun x => (insert a t).inf' hS (fun k => f k x)) = f a := by
        ext x; subst ht_eq; simp
      rw [heq]
      exact hf a (Finset.mem_insert_self a t)

/-- The `k`-th smallest order statistic (`1 ≤ k ≤ T`) of `x : Fin T → ℝ`, defined canonically via
the min-max formula `min_{|S| = k} max_{t ∈ S} x t` (manifestly continuous). -/
noncomputable def orderStat {T : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkT : k ≤ T) (x : Fin T → ℝ) : ℝ :=
  (Finset.powersetCard k (Finset.univ : Finset (Fin T))).attach.inf'
    (Finset.attach_nonempty_iff.mpr (Finset.powersetCard_nonempty.mpr (by simpa using hkT)))
    (fun S => S.1.sup' (Finset.card_pos.mp (by
      have := (Finset.mem_powersetCard.mp S.2).2; omega)) x)

lemma continuous_orderStat {T : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkT : k ≤ T) :
    Continuous (orderStat (T := T) k hk1 hkT) := by
  unfold orderStat
  refine continuous_finset_inf' (X := Fin T → ℝ) _ _ _ fun S _ => ?_
  exact continuous_finset_sup' (X := Fin T → ℝ) _ _ (fun t x => x t) fun t _ => continuous_apply t

lemma orderStat_mono {T : ℕ} {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (h12 : k₁ ≤ k₂) (hk2 : k₂ ≤ T)
    (x : Fin T → ℝ) :
    orderStat k₁ hk1 (h12.trans hk2) x ≤ orderStat k₂ (hk1.trans h12) hk2 x := by
  unfold orderStat
  refine Finset.le_inf' _ _ fun S₂ _ => ?_
  have hcard2 : S₂.1.card = k₂ := (Finset.mem_powersetCard.mp S₂.2).2
  obtain ⟨S₁, hsub, hcard1⟩ := Finset.exists_subset_card_eq (hcard2 ▸ h12)
  have hS1_mem : S₁ ∈ Finset.powersetCard k₁ (Finset.univ : Finset (Fin T)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard1⟩
  refine le_trans (Finset.inf'_le (s := (Finset.powersetCard k₁ Finset.univ).attach)
    (f := fun S => S.1.sup' _ x) (Finset.mem_attach _ ⟨S₁, hS1_mem⟩)) ?_
  refine Finset.sup'_le _ _ fun t ht => ?_
  exact Finset.le_sup' (f := x) (hsub ht)

lemma orderStat_le_count {T : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkT : k ≤ T) (x : Fin T → ℝ) :
    k ≤ (Finset.univ.filter fun t : Fin T => x t ≤ orderStat k hk1 hkT x).card := by
  obtain ⟨S₀, _, hEq⟩ := Finset.exists_mem_eq_inf'
    (Finset.attach_nonempty_iff.mpr (Finset.powersetCard_nonempty.mpr (by simpa using hkT)))
    (fun S : { S // S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin T)) } =>
      S.1.sup' (Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp S.2).2; omega)) x)
  have hcard : S₀.1.card = k := (Finset.mem_powersetCard.mp S₀.2).2
  calc k = S₀.1.card := hcard.symm
    _ ≤ (Finset.univ.filter fun t : Fin T => x t ≤ orderStat k hk1 hkT x).card := by
      refine Finset.card_le_card fun t ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change x t ≤ (Finset.powersetCard k (Finset.univ : Finset (Fin T))).attach.inf' _ _
      rw [hEq]
      exact Finset.le_sup' (f := x) ht

lemma orderStat_ge_count {T : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkT : k ≤ T) (x : Fin T → ℝ) :
    T - k + 1 ≤ (Finset.univ.filter fun t : Fin T => orderStat k hk1 hkT x ≤ x t).card := by
  have hlt_le : (Finset.univ.filter fun t : Fin T => x t < orderStat k hk1 hkT x).card ≤ k - 1 := by
    by_contra h
    have hge : k ≤ (Finset.univ.filter fun t : Fin T => x t < orderStat k hk1 hkT x).card := by omega
    obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq hge
    have hS_mem : S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin T)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hsup_lt : S.sup' hS_ne x < orderStat k hk1 hkT x := by
      rw [Finset.sup'_lt_iff]
      intro t ht
      exact (Finset.mem_filter.mp (hsub ht)).2
    have hle : orderStat k hk1 hkT x ≤ S.sup' hS_ne x :=
      Finset.inf'_le (s := (Finset.powersetCard k Finset.univ).attach)
        (f := fun S' => S'.1.sup' _ x) (Finset.mem_attach _ ⟨S, hS_mem⟩)
    linarith
  have hpart :
      (Finset.univ.filter fun t : Fin T => x t < orderStat k hk1 hkT x).card +
      (Finset.univ.filter fun t : Fin T => orderStat k hk1 hkT x ≤ x t).card = T := by
    have hdisj : Disjoint (Finset.univ.filter fun t : Fin T => x t < orderStat k hk1 hkT x)
        (Finset.univ.filter fun t : Fin T => orderStat k hk1 hkT x ≤ x t) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := (Finset.mem_filter.mp ht1).2
      have h2 := (Finset.mem_filter.mp ht2).2
      linarith
    have hunion : (Finset.univ.filter fun t : Fin T => x t < orderStat k hk1 hkT x) ∪
        (Finset.univ.filter fun t : Fin T => orderStat k hk1 hkT x ≤ x t) = Finset.univ := by
      ext t; simp [lt_or_ge]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

/-- Exact median of `x : Fin T → ℝ` (`T ≥ 1`): equals the middle order statistic for odd `T`,
and the average of the two middle order statistics for even `T` (Figure 1 of `prob01_book.tex`). -/
noncomputable def coordMedian {T : ℕ} (hT : 1 ≤ T) (x : Fin T → ℝ) : ℝ :=
  (orderStat ((T + 1) / 2) (by omega) (by omega) x +
   orderStat (T / 2 + 1) (by omega) (by omega) x) / 2

lemma continuous_coordMedian {T : ℕ} (hT : 1 ≤ T) :
    Continuous (coordMedian (T := T) hT) :=
  ((continuous_orderStat _ _ _).add (continuous_orderStat _ _ _)).div_const 2

theorem coordMedian_isMedian {T : ℕ} (hT : 1 ≤ T) (x : Fin T → ℝ) :
    IsMedian x (coordMedian hT x) := by
  have hab : orderStat ((T + 1) / 2) (by omega) (by omega) x ≤
      orderStat (T / 2 + 1) (by omega) (by omega) x :=
    orderStat_mono (by omega) (by omega) (by omega) x
  have hmid_ge : orderStat ((T + 1) / 2) (by omega) (by omega) x ≤ coordMedian hT x := by
    dsimp [coordMedian]; linarith
  have hmid_le : coordMedian hT x ≤ orderStat (T / 2 + 1) (by omega) (by omega) x := by
    dsimp [coordMedian]; linarith
  constructor
  · have h1 := orderStat_le_count ((T + 1) / 2) (by omega) (by omega) x
    have h2 : (Finset.univ.filter fun t : Fin T =>
          x t ≤ orderStat ((T + 1) / 2) (by omega) (by omega) x).card ≤
        (Finset.univ.filter fun t : Fin T => x t ≤ coordMedian hT x).card :=
      Finset.card_le_card fun t ht => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht.trans hmid_ge
    omega
  · have h1 := orderStat_ge_count (T / 2 + 1) (by omega) (by omega) x
    have h2 : (Finset.univ.filter fun t : Fin T =>
          orderStat (T / 2 + 1) (by omega) (by omega) x ≤ x t).card ≤
        (Finset.univ.filter fun t : Fin T => coordMedian hT x ≤ x t).card :=
      Finset.card_le_card fun t ht => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact hmid_le.trans ht
    omega

/-- **Theorem 2 Boosting Potential & Median Contradiction** (Appendix A.3 Step 3 of `prob01_book.tex`):
if `m_Q = |ScopeSet d k| ≥ 2`, `T ≥ 11 ln m_Q`, and in every boosting round `t : Fin T` the
exponential-weights expected ramp loss is at most `1/4`, then:
1. For every scope `U : ScopeSet d k`, strictly fewer than `T / 2` rounds violate `|T_hat t U - μ_U(D)| > α`.
2. For any coordinatewise median `Tbar` satisfying `∀ U, IsMedian (fun t => That t U) (Tbar U)`
   (in particular `coordMedian`), `|Tbar U - μ_U(D)| ≤ α` for all `U`, and every `k`-way marginal
   query evaluated via `fourierMarginal Tbar` has additive error at most `α` (and strictly `< α`
   for every nonempty query scope `S`). -/
theorem theorem2_boosting_median_accuracy {n d k T : ℕ} (hn : 1 ≤ n)
    (hmQ : 2 ≤ Fintype.card (ScopeSet d k))
    (D : Fin n → (Fin d → Bool))
    {α : ℝ} (hα : 0 < α)
    (hT : 11 * Real.log (Fintype.card (ScopeSet d k) : ℝ) ≤ (T : ℝ))
    (That : Fin T → ScopeSet d k → ℝ)
    (hround : ∀ t : Fin T,
      let s : ScopeSet d k → ℝ := fun U =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t.1),
          rampLoss α (That j U) (empiricalParity D U)
      let Z : ℝ := ∑ U : ScopeSet d k, Real.exp ((1 / 2 : ℝ) * s U)
      (∑ U : ScopeSet d k, (Real.exp ((1 / 2 : ℝ) * s U) / Z) *
        rampLoss α (That t U) (empiricalParity D U)) ≤ 1 / 4) :
    (∀ U : ScopeSet d k,
      ((Finset.univ.filter fun t : Fin T => α < |That t U - empiricalParity D U|).card : ℝ) <
        (T : ℝ) / 2) ∧
    (∀ Tbar : ScopeSet d k → ℝ,
      (∀ U : ScopeSet d k, IsMedian (fun t => That t U) (Tbar U)) →
      (∀ U : ScopeSet d k, |Tbar U - empiricalParity D U| ≤ α) ∧
      (∀ (S : Finset (Fin d)) (hS : S.card ≤ k) (b : Fin d → Bool),
        |fourierMarginal Tbar S hS b - marginalQuery D S b| ≤ α) ∧
      (∀ (S : Finset (Fin d)) (_hS_ne : S.Nonempty) (hS : S.card ≤ k) (b : Fin d → Bool),
        |fourierMarginal Tbar S hS b - marginalQuery D S b| < α)) := by
  let Q := ScopeSet d k
  let mQ : ℝ := (Fintype.card Q : ℝ)
  have hmQ_ge2 : (2 : ℝ) ≤ mQ := by dsimp only [mQ, Q]; exact_mod_cast hmQ
  have hlogmQ_pos : 0 < Real.log mQ := Real.log_pos (by linarith)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  -- Potential after `t` rounds (`0 ≤ t ≤ T`)
  let pot : ℕ → ℝ := fun t =>
    ∑ U : Q, Real.exp ((1 / 2 : ℝ) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t),
        rampLoss α (That j U) (empiricalParity D U))
  -- Prove by induction on `t ≤ T` that `pot t ≤ mQ * exp(0.1503 * t)`
  have hpot_le : ∀ t : ℕ, t ≤ T → pot t ≤ mQ * Real.exp (0.1503 * (t : ℝ)) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [pot, mQ]
    | succ t ih =>
      intro ht
      have ht_lt : t < T := Nat.lt_of_succ_le ht
      let tFin : Fin T := ⟨t, ht_lt⟩
      have hQ_pos : 0 < Fintype.card Q := by dsimp only [Q]; omega
      have hZ_pos : 0 < pot t :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _)
          (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hQ_pos))
      have hfilt : ∀ U : Q,
          ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t + 1),
            rampLoss α (That j U) (empiricalParity D U) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t),
            rampLoss α (That j U) (empiricalParity D U)) +
          rampLoss α (That tFin U) (empiricalParity D U) := by
        intro U
        have hset : Finset.univ.filter (fun j : Fin T => j.1 < t + 1) =
            insert tFin (Finset.univ.filter (fun j : Fin T => j.1 < t)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, tFin]
          omega
        have hnotmem : tFin ∉ Finset.univ.filter (fun j : Fin T => j.1 < t) := by simp [tFin]
        rw [hset, Finset.sum_insert hnotmem, add_comm]
      have hstep : pot (t + 1) ≤ pot t * Real.exp (0.1503 : ℝ) := by
        have hlin : pot (t + 1) ≤
            pot t * (1 + (Real.exp (1 / 2 : ℝ) - 1) *
              ∑ U : Q, (Real.exp ((1 / 2 : ℝ) *
                ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t),
                  rampLoss α (That j U) (empiricalParity D U)) / pot t) *
                rampLoss α (That tFin U) (empiricalParity D U)) := by
          have hstep1 : pot (t + 1) ≤
              ∑ U : Q, Real.exp ((1 / 2 : ℝ) *
                  ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t),
                    rampLoss α (That j U) (empiricalParity D U)) *
                (1 + (Real.exp (1 / 2 : ℝ) - 1) * rampLoss α (That tFin U) (empiricalParity D U)) := by
            dsimp only [pot]
            refine Finset.sum_le_sum fun U _ => ?_
            rw [hfilt U, mul_add, Real.exp_add]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have hb := rampLoss_bounds hα (That tFin U) (empiricalParity D U)
            exact exp_le_linear_unit (1 / 2) hb.1 hb.2.1
          refine le_trans hstep1 (le_of_eq ?_)
          have hrhs : pot t * (1 + (Real.exp (1 / 2 : ℝ) - 1) *
                ∑ U : Q, (Real.exp ((1 / 2 : ℝ) *
                  ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t),
                    rampLoss α (That j U) (empiricalParity D U)) / pot t) *
                  rampLoss α (That tFin U) (empiricalParity D U)) =
              pot t + (Real.exp (1 / 2 : ℝ) - 1) *
                ∑ U : Q, Real.exp ((1 / 2 : ℝ) *
                  ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t),
                    rampLoss α (That j U) (empiricalParity D U)) *
                  rampLoss α (That tFin U) (empiricalParity D U) := by
            rw [mul_add, mul_one, ← mul_assoc, mul_comm (pot t) (Real.exp (1 / 2 : ℝ) - 1),
                mul_assoc, Finset.mul_sum]
            congr 2; refine Finset.sum_congr rfl fun U _ => by field_simp [hZ_pos.ne']
          rw [hrhs]
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ => by ring
        have hrt := hround tFin
        have hpos_e : 0 ≤ Real.exp (1 / 2 : ℝ) - 1 := by
          have : 1 ≤ Real.exp (1 / 2 : ℝ) := Real.one_le_exp (by norm_num)
          linarith
        have hbr : 1 + (Real.exp (1 / 2 : ℝ) - 1) *
            ∑ U : Q, (Real.exp ((1 / 2 : ℝ) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t),
                rampLoss α (That j U) (empiricalParity D U)) / pot t) *
              rampLoss α (That tFin U) (empiricalParity D U) ≤ Real.exp (0.1503 : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hrt hpos_e
          have h2 := boosting_step_constant
          linarith
        exact le_trans hlin (mul_le_mul_of_nonneg_left hbr hZ_pos.le)
      calc
        pot (t + 1) ≤ pot t * Real.exp (0.1503 : ℝ) := hstep
        _ ≤ (mQ * Real.exp (0.1503 * (t : ℝ))) * Real.exp (0.1503 : ℝ) :=
            mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le ht)) (Real.exp_pos _).le
        _ = mQ * Real.exp (0.1503 * ((t + 1 : ℕ) : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  -- Contradiction if any scope `U*` violates `|That t U* - μ_{U*}(D)| > α` in `≥ T/2` rounds
  have hcount : ∀ U : Q,
      ((Finset.univ.filter fun t : Fin T => α < |That t U - empiricalParity D U|).card : ℝ) <
        (T : ℝ) / 2 := by
    intro U
    by_contra hge
    have hge' : (T : ℝ) / 2 ≤
        ((Finset.univ.filter fun t : Fin T => α < |That t U - empiricalParity D U|).card : ℝ) :=
      not_lt.mp hge
    have hscore_ge : (T : ℝ) / 2 ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < T),
          rampLoss α (That j U) (empiricalParity D U) := by
      have hall : Finset.univ.filter (fun j : Fin T => j.1 < T) = Finset.univ := by
        ext j; simp
      rw [hall]
      calc
        (T : ℝ) / 2
          ≤ ((Finset.univ.filter fun t : Fin T => α < |That t U - empiricalParity D U|).card : ℝ) := hge'
        _ = ∑ _t ∈ Finset.univ.filter (fun t : Fin T => α < |That t U - empiricalParity D U|),
              (1 : ℝ) := by simp
        _ = ∑ t ∈ Finset.univ.filter (fun t : Fin T => α < |That t U - empiricalParity D U|),
              rampLoss α (That t U) (empiricalParity D U) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            exact ((rampLoss_bounds hα (That t U) (empiricalParity D U)).2.2.1
              (Finset.mem_filter.mp ht).2).symm
        _ ≤ ∑ t : Fin T, rampLoss α (That t U) (empiricalParity D U) :=
            Finset.sum_le_univ_sum_of_nonneg fun t =>
              (rampLoss_bounds hα (That t U) (empiricalParity D U)).1
    have hlow : Real.exp ((T : ℝ) / 4) ≤ pot T := by
      have hterm_le : Real.exp ((1 / 2 : ℝ) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < T),
            rampLoss α (That j U) (empiricalParity D U)) ≤ pot T := by
        dsimp only [pot]
        exact Finset.single_le_sum
          (f := fun U' : Q => Real.exp ((1 / 2 : ℝ) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < T),
              rampLoss α (That j U') (empiricalParity D U')))
          (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ U)
      refine le_trans (Real.exp_le_exp.mpr (by linarith)) hterm_le
    have hup := hpot_le T le_rfl
    have hcomb : Real.exp ((T : ℝ) / 4) ≤ mQ * Real.exp (0.1503 * (T : ℝ)) :=
      le_trans hlow hup
    have hlog := Real.log_le_log (Real.exp_pos _) hcomb
    rw [Real.log_exp, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hlog
    nlinarith [hlog, hT, hlogmQ_pos]
  refine ⟨hcount, fun Tbar hmed => ?_⟩
  have herr : ∀ U : Q, |Tbar U - empiricalParity D U| ≤ α := fun U =>
    (hmed U).abs_sub_le (hcount U)
  refine ⟨herr, ?_, fun S hS_ne hS b => (marginalQuery_error_of_parity_error hn D Tbar hα herr S hS_ne hS b).2⟩
  intro S hS b
  by_cases hS_ne : S.Nonempty
  · exact (marginalQuery_error_of_parity_error hn D Tbar hα herr S hS_ne hS b).2.le
  · have hS_eq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS_ne
    subst hS_eq
    have heq : fourierMarginal Tbar ∅ hS b = marginalQuery D ∅ b := by
      rw [marginalQuery_eq_fourier hn D ∅ hS b]
      simp [fourierMarginal]
    rw [heq, sub_self, abs_zero]
    exact hα.le

/-! #### 6.4 Concrete Boosting Algorithm `𝒜_k` (`boostingMech`) and End-to-End Privacy -/

/-- For `d ≥ 2` and `k ≥ 1`, there are at least `2` nonempty scopes of size `≤ k`. -/
lemma card_scopeSet_ge_two {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    2 ≤ Fintype.card (ScopeSet d k) := by
  let U₀ : ScopeSet d k := ⟨{⟨0, by omega⟩}, by simp [hk]⟩
  let U₁ : ScopeSet d k := ⟨{⟨1, by omega⟩}, by simp [hk]⟩
  have hne : U₀ ≠ U₁ := by
    intro h
    have h1 : ({⟨0, by omega⟩} : Finset (Fin d)) = {⟨1, by omega⟩} := congrArg Subtype.val h
    have hmem : (⟨0, by omega⟩ : Fin d) ∈ ({⟨1, by omega⟩} : Finset (Fin d)) := by
      rw [← h1]; simp
    simp only [Finset.mem_singleton, Fin.ext_iff] at hmem
    omega
  have h2 : ({U₀, U₁} : Finset (ScopeSet d k)).card ≤ (Finset.univ : Finset (ScopeSet d k)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_pair hne, Finset.card_univ] at h2
  exact h2

/-- Upper bound `|ScopeSet d k| ≤ d ^ k` for `k ≥ 1` (Section 2.1 of `prob01_book.tex`). -/
lemma card_scopeSet_le_pow {d k : ℕ} (_hk : 1 ≤ k) :
    Fintype.card (ScopeSet d k) ≤ d ^ k := by
  let f : ScopeSet d k → (Fin k → Fin d) := fun U i =>
    let L := U.1.sort (· ≤ ·)
    if hi : i.1 < L.length then L[i.1] else U.1.min' (Finset.card_pos.mp U.2.1)
  have hinj : Function.Injective f := by
    intro U V hUV
    apply Subtype.ext
    have himg : ∀ W : ScopeSet d k, Finset.univ.image (f W) = W.1 := by
      intro W
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
      set L := W.1.sort (· ≤ ·)
      set m := W.1.min' (Finset.card_pos.mp W.2.1)
      have hm_mem : m ∈ W.1 := Finset.min'_mem W.1 (Finset.card_pos.mp W.2.1)
      have hL_len : L.length = W.1.card := Finset.length_sort (· ≤ ·)
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.1 < L.length
        · simp only [hi, ↓reduceDIte]
          exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
        · simp only [hi, ↓reduceDIte]
          exact hm_mem
      · intro hxW
        have hxL : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hxW
        obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hxL
        have hidx_k : idx < k := lt_of_lt_of_le (hL_len ▸ hidx_lt) W.2.2
        refine ⟨⟨idx, hidx_k⟩, ?_⟩
        simp only [hidx_lt, ↓reduceDIte]
        exact hget
    rw [← himg U, ← himg V, hUV]
  have hle := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

/-- Weighted squared-error projection objective for empirical weights `W_hat` and noisy vector `T_tilde`. -/
noncomputable def projObj {d r : ℕ} (W_hat T_tilde Y : ScopeSet d (2 * r + 1) → ℝ) : ℝ :=
  ∑ U : ScopeSet d (2 * r + 1), if W_hat U > 0 then W_hat U * (Y U - T_tilde U) ^ 2 else 0

lemma projObj_nonneg {d r : ℕ} {W_hat : ScopeSet d (2 * r + 1) → ℝ} (hW : ∀ U, 0 ≤ W_hat U)
    (T_tilde Y : ScopeSet d (2 * r + 1) → ℝ) :
    0 ≤ projObj W_hat T_tilde Y :=
  Finset.sum_nonneg fun U _ => by
    split_ifs with h
    · exact mul_nonneg (hW U) (sq_nonneg _)
    · exact le_rfl

lemma continuous_projObj_left {d r : ℕ} (W_hat Y : ScopeSet d (2 * r + 1) → ℝ) :
    Continuous (fun T_tilde => projObj W_hat T_tilde Y) := by
  have heq : (fun T_tilde => projObj W_hat T_tilde Y) =
      fun T_tilde => ∑ U : ScopeSet d (2 * r + 1),
        (if W_hat U > 0 then W_hat U else 0) * (Y U - T_tilde U) ^ 2 := by
    funext T_tilde; unfold projObj
    refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
  rw [heq]; fun_prop

lemma continuous_projObj_right {d r : ℕ} (W_hat T_tilde : ScopeSet d (2 * r + 1) → ℝ) :
    Continuous (fun Y => projObj W_hat T_tilde Y) := by
  have heq : (fun Y => projObj W_hat T_tilde Y) =
      fun Y => ∑ U : ScopeSet d (2 * r + 1),
        (if W_hat U > 0 then W_hat U else 0) * (Y U - T_tilde U) ^ 2 := by
    funext Y; unfold projObj
    refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
  rw [heq]; fun_prop

/-- Fixed countable dense sequence inside the SoS polytope `InKSoS d (2*r+1) (2*r)`. -/
noncomputable def inKSoSDenseSeq (d r : ℕ) :
    ℕ → { Y : ScopeSet d (2 * r + 1) → ℝ // InKSoS d (2 * r + 1) (2 * r) Y } :=
  haveI : Nonempty { Y : ScopeSet d (2 * r + 1) → ℝ // InKSoS d (2 * r + 1) (2 * r) Y } :=
    ⟨⟨0, inKSoS_zero d (2 * r + 1) (2 * r)⟩⟩
  (TopologicalSpace.exists_dense_seq
    { Y : ScopeSet d (2 * r + 1) → ℝ // InKSoS d (2 * r + 1) (2 * r) Y }).choose

lemma inKSoSDenseSeq_dense (d r : ℕ) :
    DenseRange (inKSoSDenseSeq d r) := by
  have : Nonempty { Y : ScopeSet d (2 * r + 1) → ℝ // InKSoS d (2 * r + 1) (2 * r) Y } :=
    ⟨⟨0, inKSoS_zero d (2 * r + 1) (2 * r)⟩⟩
  exact (TopologicalSpace.exists_dense_seq
    { Y : ScopeSet d (2 * r + 1) → ℝ // InKSoS d (2 * r + 1) (2 * r) Y }).choose_spec

/-- Existence of a sequence index achieving within `α²/100` of the countable infimum of `projObj`. -/
lemma exists_sosProj_idx {d r S : ℕ} (α : ℝ) (hα : 0 < α)
    (u : Fin S → ScopeSet d (2 * r + 1)) (T_tilde : ScopeSet d (2 * r + 1) → ℝ) :
    ∃ j : ℕ,
      projObj (scopeWeight u) T_tilde (inKSoSDenseSeq d r j).1 <
        (⨅ k : ℕ, projObj (scopeWeight u) T_tilde (inKSoSDenseSeq d r k).1) + α ^ 2 / 100 := by
  have hlt : (⨅ k : ℕ, projObj (scopeWeight u) T_tilde (inKSoSDenseSeq d r k).1) <
      (⨅ k : ℕ, projObj (scopeWeight u) T_tilde (inKSoSDenseSeq d r k).1) + α ^ 2 / 100 := by
    have : 0 < α ^ 2 / 100 := by positivity
    linarith
  obtain ⟨v, ⟨j, rfl⟩, hj⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  exact ⟨j, hj⟩

/-- **Concrete Deterministic Measurable SoS Projection** (`sosProj`):
for any sampled scopes `u : Fin S → ScopeSet d (2*r+1)` and noisy vector `T_tilde`, selects the
first element of the fixed dense sequence in `InKSoS d (2*r+1) (2*r)` achieving objective value
within `α²/100` of the infimum over `InKSoS d (2*r+1) (2*r)`. -/
noncomputable def sosProj {d r S : ℕ} (α : ℝ) (hα : 0 < α)
    (u : Fin S → ScopeSet d (2 * r + 1)) (T_tilde : ScopeSet d (2 * r + 1) → ℝ) :
    ScopeSet d (2 * r + 1) → ℝ :=
  (inKSoSDenseSeq d r (Nat.find (exists_sosProj_idx α hα u T_tilde))).1

lemma sosProj_mem {d r S : ℕ} (α : ℝ) (hα : 0 < α)
    (u : Fin S → ScopeSet d (2 * r + 1)) (T_tilde : ScopeSet d (2 * r + 1) → ℝ) :
    InKSoS d (2 * r + 1) (2 * r) (sosProj α hα u T_tilde) :=
  (inKSoSDenseSeq d r _).2

lemma sosProj_approx_opt {d r S : ℕ} (α : ℝ) (hα : 0 < α)
    (u : Fin S → ScopeSet d (2 * r + 1)) (T_tilde : ScopeSet d (2 * r + 1) → ℝ)
    {Y : ScopeSet d (2 * r + 1) → ℝ} (hY : InKSoS d (2 * r + 1) (2 * r) Y) :
    projObj (scopeWeight u) T_tilde (sosProj α hα u T_tilde) ≤
      projObj (scopeWeight u) T_tilde Y + α ^ 2 / 100 := by
  have hW_nn : ∀ U, 0 ≤ scopeWeight u U := fun U => by unfold scopeWeight; positivity
  have hbdd : BddBelow (Set.range fun k : ℕ => projObj (scopeWeight u) T_tilde (inKSoSDenseSeq d r k).1) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact projObj_nonneg hW_nn T_tilde _⟩
  have hfind := Nat.find_spec (exists_sosProj_idx α hα u T_tilde)
  have hinf_le : (⨅ k : ℕ, projObj (scopeWeight u) T_tilde (inKSoSDenseSeq d r k).1) ≤
      projObj (scopeWeight u) T_tilde Y := by
    by_contra hgt
    have hlt : projObj (scopeWeight u) T_tilde Y <
        (⨅ k : ℕ, projObj (scopeWeight u) T_tilde (inKSoSDenseSeq d r k).1) := lt_of_not_ge hgt
    let fK : { Z : ScopeSet d (2 * r + 1) → ℝ // InKSoS d (2 * r + 1) (2 * r) Z } → ℝ :=
      fun Z => projObj (scopeWeight u) T_tilde Z.1
    have hfK_cont : Continuous fK := (continuous_projObj_right _ _).comp continuous_subtypeVal
    let Uopen : Set { Z : ScopeSet d (2 * r + 1) → ℝ // InKSoS d (2 * r + 1) (2 * r) Z } :=
      fK ⁻¹' Set.Iio (⨅ k : ℕ, projObj (scopeWeight u) T_tilde (inKSoSDenseSeq d r k).1)
    have hopen : IsOpen Uopen := isOpen_Iio.preimage hfK_cont
    have hne : Uopen.Nonempty := ⟨⟨Y, hY⟩, hlt⟩
    obtain ⟨k, hk⟩ := (inKSoSDenseSeq_dense d r).exists_mem_open hopen hne
    have hkle : (⨅ j : ℕ, projObj (scopeWeight u) T_tilde (inKSoSDenseSeq d r j).1) ≤
        projObj (scopeWeight u) T_tilde (inKSoSDenseSeq d r k).1 := ciInf_le hbdd k
    exact not_lt_of_ge hkle hk
  dsimp only [sosProj]
  linarith

lemma measurable_sosProj_snd {d r S : ℕ} (α : ℝ) (hα : 0 < α)
    (u : Fin S → ScopeSet d (2 * r + 1)) :
    Measurable (sosProj (d := d) (r := r) (S := S) α hα u) := by
  let idx : (ScopeSet d (2 * r + 1) → ℝ) → ℕ := fun T_tilde =>
    Nat.find (exists_sosProj_idx α hα u T_tilde)
  have hidx_meas : Measurable idx := by
    refine measurable_to_countable' fun j => ?_
    let opt : (ScopeSet d (2 * r + 1) → ℝ) → ℝ := fun T_tilde =>
      ⨅ k : ℕ, projObj (scopeWeight u) T_tilde (inKSoSDenseSeq d r k).1
    have hopt_meas : Measurable opt :=
      Measurable.iInf fun k => (continuous_projObj_left _ _).measurable
    let A : ℕ → Set (ScopeSet d (2 * r + 1) → ℝ) := fun k =>
      { T_tilde | projObj (scopeWeight u) T_tilde (inKSoSDenseSeq d r k).1 <
        opt T_tilde + α ^ 2 / 100 }
    have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
      measurableSet_lt (continuous_projObj_left _ _).measurable (hopt_meas.add measurable_const)
    have hpre : idx ⁻¹' {j} = A j ∩ ⋂ k ∈ Finset.range j, (A k)ᶜ := by
      ext T_tilde
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff, idx, A, Set.mem_ofPred_eq]
      rw [Nat.find_eq_iff]
    rw [hpre]
    exact (hA_meas j).inter (MeasurableSet.biInter (Finset.countable_toSet (Finset.range j)) fun k _ =>
      (hA_meas k).compl)
  exact (Measurable.of_discrete (f := fun j : ℕ => (inKSoSDenseSeq d r j).1)).comp hidx_meas

lemma measurable_sosProj {d r S : ℕ} (α : ℝ) (hα : 0 < α) :
    Measurable (fun p : (Fin S → ScopeSet d (2 * r + 1)) × (ScopeSet d (2 * r + 1) → ℝ) =>
      sosProj α hα p.1 p.2) := by
  intro s hs
  have hunion :
      (fun p : (Fin S → ScopeSet d (2 * r + 1)) × (ScopeSet d (2 * r + 1) → ℝ) =>
        sosProj α hα p.1 p.2) ⁻¹' s =
      ⋃ u : Fin S → ScopeSet d (2 * r + 1), ({u} ×ˢ (sosProj α hα u ⁻¹' s)) := by
    ext ⟨u, T_tilde⟩
    simp
  rw [hunion]
  exact MeasurableSet.iUnion fun u =>
    (MeasurableSet.of_discrete).prod (measurable_sosProj_snd α hα u hs)

/-! #### Public Parameters and Kernel Construction of Algorithm `𝒜_k` (Figure 1 of `prob01_book.tex`) -/

/-- Uniform Theorem 1 width bound `W_k = 14 d^{1/4} √(h ln(2h))`. -/
noncomputable def boostW (d r : ℕ) : ℝ :=
  14 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ)))

/-- Number of boosting rounds `T = ⌈11 ln m_Q⌉`. -/
noncomputable def boostT (d r : ℕ) : ℕ :=
  Nat.ceil (11 * Real.log (Fintype.card (ScopeSet d (2 * r + 1)) : ℝ))

/-- Queries sampled per round `S = ⌈5 · 10^5 · (W_k² / α² + ln(4 T / (β / 2)))⌉`. -/
noncomputable def boostS (d r : ℕ) (α β : ℝ) : ℕ :=
  Nat.ceil (5 * 10 ^ 5 * ((boostW d r) ^ 2 / α ^ 2 + Real.log (4 * (boostT d r : ℝ) / (β / 2))))

/-- Public privacy sample-size threshold `n_priv = 32 √S T^{3/2} √(ln(2/δ)) / (ε α)`. -/
noncomputable def boostNPriv (d r : ℕ) (ε δ α β : ℝ) : ℝ :=
  32 * Real.sqrt (boostS d r α β : ℝ) * (boostT d r : ℝ) ^ ((3 : ℝ) / 2) *
    Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α)

/-- Gaussian noise scale `σ₀ = 8 √(T ln(2/δ)) / (ε n)`. -/
noncomputable def boostSigma0 (d r n : ℕ) (ε δ : ℝ) : ℝ :=
  8 * Real.sqrt ((boostT d r : ℝ) * Real.log (1 / (δ / 2))) / (ε * (n : ℝ))

lemma boostW_gt_38 {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) : (38 : ℝ) < boostW d r := by
  have hb := hCard_bounds hd hr
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hh_ge3 : (3 : ℝ) ≤ (hCard d r : ℝ) := by exact_mod_cast hb.1
  have hl_ge : (1.79 : ℝ) < Real.log (2 * (hCard d r : ℝ)) := by
    have h6 : (6 : ℝ) ≤ 2 * (hCard d r : ℝ) := by linarith
    have he179 : Real.exp (1.79 : ℝ) < 6 := by
      have hhalf : Real.exp (0.895 : ℝ) < 2.448 := by
        have h := Real.exp_bound (x := (0.895 : ℝ)) (n := 6) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Nat.factorial] at h
        have h2 := (abs_sub_le_iff.mp h).1
        norm_num at h2
        linarith
      have hsq : Real.exp (1.79 : ℝ) = (Real.exp (0.895 : ℝ)) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [hsq]
      have : (2.448 : ℝ) ^ 2 < 6 := by norm_num
      nlinarith [Real.exp_pos (0.895 : ℝ)]
    have hlt : Real.exp (1.79 : ℝ) < 2 * (hCard d r : ℝ) := lt_of_lt_of_le he179 h6
    calc (1.79 : ℝ) = Real.log (Real.exp 1.79) := (Real.log_exp _).symm
      _ < Real.log (2 * (hCard d r : ℝ)) := Real.log_lt_log (Real.exp_pos _) hlt
  have hd14 : (1.18 : ℝ) < (d : ℝ) ^ ((1 : ℝ) / 4) := by
    have h4 : (1.18 : ℝ) ^ 4 < (d : ℝ) := by
      have : (1.18 : ℝ) ^ 4 < 2 := by norm_num
      linarith
    have hpow : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (d : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    by_contra hle
    have h4' : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 ≤ (1.18 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) (not_lt.mp hle) 4
    linarith
  have hsqrt_gt : (2.31 : ℝ) < Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) := by
    have hprod : (2.31 : ℝ) ^ 2 < (hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ)) := by
      have : (2.31 : ℝ) ^ 2 < 3 * 1.79 := by norm_num
      nlinarith
    have hsq := Real.sq_sqrt (by linarith : 0 ≤ (hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ)))
    nlinarith [Real.sqrt_nonneg ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ)))]
  unfold boostW
  nlinarith

lemma boostT_ge_one {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) : 1 ≤ boostT d r := by
  have hmQ : 2 ≤ Fintype.card (ScopeSet d (2 * r + 1)) := card_scopeSet_ge_two hd (by omega)
  have hlog : 0 < Real.log (Fintype.card (ScopeSet d (2 * r + 1)) : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (Fintype.card (ScopeSet d (2 * r + 1)) : ℝ) := by exact_mod_cast hmQ
    linarith
  have hpos : 0 < 11 * Real.log (Fintype.card (ScopeSet d (2 * r + 1)) : ℝ) := by positivity
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'

lemma boostT_le_bound {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    11 * Real.log (Fintype.card (ScopeSet d (2 * r + 1)) : ℝ) ≤ (boostT d r : ℝ) ∧
    (boostT d r : ℝ) ≤ 12 * ((2 * r + 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ)) := by
  refine ⟨Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (a := 11 * Real.log (Fintype.card (ScopeSet d (2 * r + 1)) : ℝ))
    (by
      have hmQ := card_scopeSet_ge_two (d := d) (k := 2 * r + 1) hd (by omega)
      have : (2 : ℝ) ≤ (Fintype.card (ScopeSet d (2 * r + 1)) : ℝ) := by exact_mod_cast hmQ
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ _)
      positivity)
  have hcard_le : (Fintype.card (ScopeSet d (2 * r + 1)) : ℝ) ≤ (d : ℝ) ^ (2 * r + 1) := by
    exact_mod_cast card_scopeSet_le_pow (d := d) (k := 2 * r + 1) (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hmQ_pos : (0 : ℝ) < (Fintype.card (ScopeSet d (2 * r + 1)) : ℝ) := by
    have := card_scopeSet_ge_two (d := d) (k := 2 * r + 1) hd (by omega); exact_mod_cast (by omega : 0 < _)
  have hlog_le : Real.log (Fintype.card (ScopeSet d (2 * r + 1)) : ℝ) ≤
      ((2 * r + 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ)) := by
    calc Real.log (Fintype.card (ScopeSet d (2 * r + 1)) : ℝ)
        ≤ Real.log ((d : ℝ) ^ (2 * r + 1)) := Real.log_le_log hmQ_pos hcard_le
      _ = ((2 * r + 1 : ℕ) : ℝ) * Real.log (d : ℝ) := Real.log_pow _ _
      _ ≤ ((2 * r + 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.log_le_log hd_pos (by linarith)) (by positivity)
  have hlog2d_gt1 : (1 : ℝ) < Real.log (2 * (d : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (d : ℝ) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      have h1 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h1, Real.log_pow]; norm_num; linarith [Real.log_two_gt_d9]
    exact lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) h4)
  have hk_ge1 : (1 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r + 1)
  unfold boostT
  nlinarith

lemma boostS_bounds {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    1 ≤ boostS d r α β ∧
    5 * 10 ^ 5 * ((boostW d r) ^ 2 / α ^ 2 + Real.log (4 * (boostT d r : ℝ) / (β / 2))) ≤
      (boostS d r α β : ℝ) ∧
    (boostS d r α β : ℝ) ≤
      6 * 10 ^ 5 * ((boostW d r) ^ 2 / α ^ 2 + Real.log (4 * (boostT d r : ℝ) / (β / 2))) := by
  have hW := boostW_gt_38 hd hr
  have hT := boostT_ge_one hd hr
  have hT_ge1 : (1 : ℝ) ≤ (boostT d r : ℝ) := by exact_mod_cast hT
  have hlogβ_pos : 0 < Real.log (4 * (boostT d r : ℝ) / (β / 2)) := by
    apply Real.log_pos
    rw [one_lt_div (by linarith)]
    linarith
  have hW_div : (38 : ℝ) ^ 2 < (boostW d r) ^ 2 / α ^ 2 := by
    have hα2 : α ^ 2 ≤ 1 := by nlinarith
    have h1 : (38 : ℝ) ^ 2 < (boostW d r) ^ 2 := by nlinarith
    have h2 : (boostW d r) ^ 2 ≤ (boostW d r) ^ 2 / α ^ 2 :=
      le_div_self (sq_nonneg _) (sq_pos_of_pos hα0) hα2
    linarith
  have hterm_pos : 0 < (boostW d r) ^ 2 / α ^ 2 + Real.log (4 * (boostT d r : ℝ) / (β / 2)) := by
    linarith
  have hle := Nat.le_ceil
    (5 * 10 ^ 5 * ((boostW d r) ^ 2 / α ^ 2 + Real.log (4 * (boostT d r : ℝ) / (β / 2))))
  have hlt := Nat.ceil_lt_add_one
    (a := 5 * 10 ^ 5 * ((boostW d r) ^ 2 / α ^ 2 + Real.log (4 * (boostT d r : ℝ) / (β / 2))))
    (by positivity)
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne', hle, ?_⟩
  have h1 : (1 : ℝ) ≤ 10 ^ 5 * ((boostW d r) ^ 2 / α ^ 2 + Real.log (4 * (boostT d r : ℝ) / (β / 2))) := by
    nlinarith
  unfold boostS at hlt ⊢
  linarith

/-- Single-round transcript output: `(sampled queries, noisy parity vector)`. -/
abbrev RoundOut (d r S : ℕ) :=
  (Fin S → ScopeSet d (2 * r + 1)) × (ScopeSet d (2 * r + 1) → ℝ)

/-- Cumulative ramp-loss score for round `t` (clamped to the first `T` rounds so privacy sensitivity
is uniformly bounded by `8 T / (α n)` for every `t : ℕ`). -/
noncomputable def roundScore {n d r S : ℕ} (T : ℕ) (α : ℝ) (hα : 0 < α) {t : ℕ}
    (hist : Fin t → RoundOut d r S) (D : Fin n → (Fin d → Bool))
    (U : ScopeSet d (2 * r + 1)) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin t => s.1 < T),
    rampLoss α (sosProj α hα (hist s).1 (hist s).2 U) (empiricalParity D U)

/-- Single exponential-weights query draw PMF in round `t` with `η = 1/2`. -/
noncomputable def roundQueryPMF {n d r S : ℕ} (hd : 2 ≤ d) (_hr : 1 ≤ r)
    (T : ℕ) (α : ℝ) (hα : 0 < α) {t : ℕ}
    (hist : Fin t → RoundOut d r S) (D : Fin n → (Fin d → Bool)) :
    PMF (ScopeSet d (2 * r + 1)) :=
  letI : Nonempty (ScopeSet d (2 * r + 1)) :=
    ⟨⟨{⟨0, by omega⟩}, by rw [Finset.card_singleton]; omega⟩⟩
  DPTheory.expMechPMF (roundScore T α hα hist)
    (8 * (T : ℝ) / (α * (n : ℝ))) (8 * (T : ℝ) / (α * (n : ℝ))) D

/-- Weighted Gaussian perturbation measure in Step 3 of Algorithm `𝒜_k`:
independent `𝒩(μ_U(D), σ₀² / W_hat_U)` on active scopes (`W_hat_U > 0`), and data-independent
`𝒩(0, 1)` on inactive scopes (`W_hat_U = 0`, ignored by `projObj` and `sosProj`). -/
noncomputable def weightedGaussMeasure {n d r S : ℕ} (σ₀ : ℝ)
    (D : Fin n → (Fin d → Bool)) (u : Fin S → ScopeSet d (2 * r + 1)) :
    Measure (ScopeSet d (2 * r + 1) → ℝ) :=
  Measure.pi fun U : ScopeSet d (2 * r + 1) =>
    if 0 < scopeWeight u U then
      gaussianReal (empiricalParity D U) (Real.toNNReal (σ₀ ^ 2 / scopeWeight u U))
    else
      gaussianReal 0 1

instance instIsProbabilityMeasureWeightedGauss {n d r S : ℕ} (σ₀ : ℝ)
    (D : Fin n → (Fin d → Bool)) (u : Fin S → ScopeSet d (2 * r + 1)) :
    IsProbabilityMeasure (weightedGaussMeasure σ₀ D u) := by
  unfold weightedGaussMeasure
  have : ∀ U : ScopeSet d (2 * r + 1), IsProbabilityMeasure
      (if 0 < scopeWeight u U then
        gaussianReal (empiricalParity D U) (Real.toNNReal (σ₀ ^ 2 / scopeWeight u U))
      else gaussianReal 0 1) := fun U => by
    split_ifs <;> infer_instance
  exact Measure.pi.instIsProbabilityMeasure _

/-- Weighted Gaussian release Markov kernel `u ↦ weightedGaussMeasure σ₀ D u`. -/
noncomputable def weightedGaussKernel {n d r S : ℕ} (σ₀ : ℝ)
    (D : Fin n → (Fin d → Bool)) :
    Kernel (Fin S → ScopeSet d (2 * r + 1)) (ScopeSet d (2 * r + 1) → ℝ) :=
  Kernel.mk (weightedGaussMeasure σ₀ D) Measurable.of_discrete

instance instIsMarkovKernelWeightedGauss {n d r S : ℕ} (σ₀ : ℝ)
    (D : Fin n → (Fin d → Bool)) :
    IsMarkovKernel (weightedGaussKernel (r := r) (S := S) σ₀ D) :=
  ⟨fun u => instIsProbabilityMeasureWeightedGauss σ₀ D u⟩

/-- Exact `(2 / (σ₀² n²))`-zCDP of `weightedGaussMeasure σ₀ D u` under `DPTheory.HammingAdj`. -/
theorem weightedGaussMeasure_zcdp {n d r S : ℕ} (hn : 1 ≤ n) (hS : 1 ≤ S)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (u : Fin S → ScopeSet d (2 * r + 1)) :
    DPTheory.ZCDP (fun D : Fin n → (Fin d → Bool) => weightedGaussMeasure σ₀ D u)
      DPTheory.HammingAdj (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) := by
  intro D D' hadj ord hord
  let μ₁ : ScopeSet d (2 * r + 1) → ℝ := fun U =>
    if 0 < scopeWeight u U then empiricalParity D U else 0
  let μ₂ : ScopeSet d (2 * r + 1) → ℝ := fun U =>
    if 0 < scopeWeight u U then empiricalParity D' U else 0
  let v : ScopeSet d (2 * r + 1) → ℝ≥0 := fun U =>
    if 0 < scopeWeight u U then Real.toNNReal (σ₀ ^ 2 / scopeWeight u U) else 1
  have hv_ne : ∀ U, v U ≠ 0 := fun U => by
    dsimp only [v]
    by_cases hpos : 0 < scopeWeight u U
    · simp only [hpos, ↓reduceIte]
      have hgt : 0 < σ₀ ^ 2 / scopeWeight u U := div_pos (sq_pos_of_pos hσ₀) hpos
      exact (Real.toNNReal_pos.mpr hgt).ne'
    · simp only [hpos, ↓reduceIte]
      exact one_ne_zero
  have hpi : ∀ E : Fin n → (Fin d → Bool),
      weightedGaussMeasure σ₀ E u =
        Measure.pi fun U : ScopeSet d (2 * r + 1) =>
          gaussianReal (if 0 < scopeWeight u U then empiricalParity E U else 0) (v U) := by
    intro E
    unfold weightedGaussMeasure
    congr 1; funext U
    dsimp only [v]
    by_cases hpos : 0 < scopeWeight u U <;> simp [hpos]
  dsimp only
  rw [hpi D, hpi D', renyiDiv_pi_gaussianReal hord μ₁ μ₂ v hv_ne]
  refine ENNReal.ofReal_le_ofReal ?_
  have hW_prob := isProbDist_scopeWeight hS u
  have hterm : ∀ U : ScopeSet d (2 * r + 1),
      ord * (μ₁ U - μ₂ U) ^ 2 / (2 * (v U : ℝ)) ≤
        ord * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) * scopeWeight u U := by
    intro U
    dsimp only [μ₁, μ₂, v]
    by_cases hpos : 0 < scopeWeight u U
    · simp only [hpos, ↓reduceIte]
      have hsens := empiricalParity_hamming_sens hn hadj U
      have hsq : (empiricalParity D U - empiricalParity D' U) ^ 2 ≤ (2 / (n : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hsens 2
      rw [Real.coe_toNNReal _ (by positivity)]
      have hdiv_eq : ord * (empiricalParity D U - empiricalParity D' U) ^ 2 /
            (2 * (σ₀ ^ 2 / scopeWeight u U)) =
          (ord * scopeWeight u U / (2 * σ₀ ^ 2)) *
            (empiricalParity D U - empiricalParity D' U) ^ 2 := by
        field_simp [hpos.ne', hσ₀.ne']
      rw [hdiv_eq]
      have hmul := mul_le_mul_of_nonneg_left hsq
        (by positivity : 0 ≤ ord * scopeWeight u U / (2 * σ₀ ^ 2))
      refine le_trans hmul (le_of_eq ?_)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hσ₀.ne', hn_ne]
    · simp only [hpos, ↓reduceIte, sub_self, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, zero_div]
      have hnn := hW_prob.1 U
      positivity
  calc
    ∑ U : ScopeSet d (2 * r + 1), ord * (μ₁ U - μ₂ U) ^ 2 / (2 * (v U : ℝ))
      ≤ ∑ U : ScopeSet d (2 * r + 1),
          ord * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) * scopeWeight u U :=
        Finset.sum_le_sum fun U _ => hterm U
    _ = ord * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) * ∑ U : ScopeSet d (2 * r + 1), scopeWeight u U := by
        rw [← Finset.mul_sum]
    _ = ord * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) := by rw [hW_prob.2, mul_one]

/-- Single-round adaptive Markov kernel of Algorithm `𝒜_k`:
given previous rounds `hist : Fin t → RoundOut d r S`, draws `S` i.i.d. queries from
`roundQueryPMF` and then releases the weighted Gaussian perturbation via `weightedGaussKernel`. -/
noncomputable def boostRoundKernel {n d r S : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (T : ℕ) (α : ℝ) (hα : 0 < α) (σ₀ : ℝ)
    (t : ℕ) (D : Fin n → (Fin d → Bool)) :
    Kernel (Fin t → RoundOut d r S) (RoundOut d r S) :=
  Kernel.mk
    (fun hist =>
      (Measure.pi fun _ : Fin S => (roundQueryPMF hd hr T α hα hist D).toMeasure).compProd
        (weightedGaussKernel (r := r) (S := S) σ₀ D))
    (by
      refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
      have hrewrite :
          (fun hist : Fin t → RoundOut d r S =>
            ((Measure.pi fun _ : Fin S => (roundQueryPMF hd hr T α hα hist D).toMeasure).compProd
              (weightedGaussKernel (r := r) (S := S) σ₀ D)) E) =
          fun hist =>
            ∑ u : Fin S → ScopeSet d (2 * r + 1),
              (∏ i : Fin S, roundQueryPMF hd hr T α hα hist D (u i)) *
                weightedGaussMeasure σ₀ D u (Prod.mk u ⁻¹' E) := by
        funext hist
        rw [Measure.compProd_apply hE, lintegral_fintype]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hsing : (Measure.pi fun _ : Fin S => (roundQueryPMF hd hr T α hα hist D).toMeasure) {u} =
            ∏ i : Fin S, roundQueryPMF hd hr T α hα hist D (u i) := by
          have hpi_sing : ({u} : Set (Fin S → ScopeSet d (2 * r + 1))) =
              Set.univ.pi (fun i => {u i}) := by
            ext v; simp [funext_iff]
          rw [hpi_sing, Measure.pi_pi]
          refine Finset.prod_congr rfl fun i _ => ?_
          exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
        rw [hsing, mul_comm]
        rfl
      rw [hrewrite]
      refine Finset.measurable_sum _ fun u _ => ?_
      refine (Finset.measurable_prod _ fun i _ => ?_).mul measurable_const
      have hscore_meas : ∀ U : ScopeSet d (2 * r + 1),
          Measurable (fun hist : Fin t → RoundOut d r S => roundScore T α hα hist D U) := by
        intro U
        unfold roundScore
        refine Finset.measurable_sum _ fun s _ => ?_
        have hproj_s : Measurable (fun hist : Fin t → RoundOut d r S =>
            sosProj α hα (hist s).1 (hist s).2 U) :=
          (measurable_pi_apply U).comp ((measurable_sosProj α hα).comp (measurable_pi_apply s))
        have hramp_cont : Continuous (fun z : ℝ => rampLoss α z (empiricalParity D U)) := by
          unfold rampLoss
          fun_prop
        exact hramp_cont.measurable.comp hproj_s
      let c : ℝ := (8 * (T : ℝ) / (α * (n : ℝ))) / (2 * (8 * (T : ℝ) / (α * (n : ℝ))))
      have hform : (fun hist : Fin t → RoundOut d r S =>
          roundQueryPMF hd hr T α hα hist D (u i)) =
        fun hist =>
          ENNReal.ofReal
            (Real.exp (c * roundScore T α hα hist D (u i)) /
              ∑ U' : ScopeSet d (2 * r + 1), Real.exp (c * roundScore T α hα hist D U')) := by
        funext hist
        have : Nonempty (ScopeSet d (2 * r + 1)) :=
          ⟨⟨{⟨0, by omega⟩}, by rw [Finset.card_singleton]; omega⟩⟩
        unfold roundQueryPMF DPTheory.expMechPMF
        rw [DPTheory.boltzmannPMF_apply]
        rfl
      rw [hform]
      exact ENNReal.measurable_ofReal.comp
        ((Real.continuous_exp.measurable.comp (measurable_const.mul (hscore_meas (u i)))).div
          (Finset.measurable_sum _ fun U' _ =>
            Real.continuous_exp.measurable.comp (measurable_const.mul (hscore_meas U')))))

instance instIsMarkovKernelBoostRound {n d r S : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (T : ℕ) (α : ℝ) (hα : 0 < α) (σ₀ : ℝ)
    (t : ℕ) (D : Fin n → (Fin d → Bool)) :
    IsMarkovKernel (boostRoundKernel (S := S) hd hr T α hα σ₀ t D) := by
  refine ⟨fun hist => ?_⟩
  change IsProbabilityMeasure
    ((Measure.pi fun _ : Fin S => (roundQueryPMF hd hr T α hα hist D).toMeasure).compProd
      (weightedGaussKernel (r := r) (S := S) σ₀ D))
  infer_instance

/-- **Full `T`-round adaptive boosting transcript** of Algorithm `𝒜_k` via `DPTheory.adaptivePi`. -/
noncomputable def boostingTranscript (d r n : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (ε δ α β : ℝ) (hα0 : 0 < α)
    (D : Fin n → (Fin d → Bool)) :
    Measure (Fin (boostT d r) → RoundOut d r (boostS d r α β)) :=
  DPTheory.adaptivePi
    (fun t (E : Fin n → (Fin d → Bool)) =>
      boostRoundKernel (S := boostS d r α β) hd hr (boostT d r) α hα0
        (boostSigma0 d r n ε δ) t E)
    (boostT d r) D

instance instIsProbabilityMeasureBoostingTranscript (d r n : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (ε δ α β : ℝ) (hα0 : 0 < α) (D : Fin n → (Fin d → Bool)) :
    IsProbabilityMeasure (boostingTranscript d r n hd hr ε δ α β hα0 D) := by
  unfold boostingTranscript
  infer_instance

/-- **Exact `T`-round Adaptive zCDP Guarantee of `boostingTranscript`**, proved directly by
composing `queryDraw_pureDP_and_zcdp` + `weightedGaussMeasure_zcdp` via `zcdp_pi_comp`,
`zcdp_adaptive_compProd`, and `zcdp_adaptive_pi` (zero assumed zCDP hypotheses). -/
theorem boostingTranscript_zcdp {d r n : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : 1 ≤ n)
    {ε δ α β : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    let T := boostT d r
    let S := boostS d r α β
    let σ₀ := boostSigma0 d r n ε δ
    DPTheory.ZCDP (boostingTranscript d r n hd hr ε δ α β hα0) DPTheory.HammingAdj
      ((S : ℝ) * (T : ℝ) * (32 * (T : ℝ) ^ 2 / (α ^ 2 * (n : ℝ) ^ 2)) +
        (T : ℝ) * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2))) := by
  intro T S σ₀
  have hT1 : 1 ≤ T := boostT_ge_one hd hr
  have hS1 : 1 ≤ S := (boostS_bounds hd hr hα0 hα1 hβ0 hβ1).1
  have hσ₀_pos : 0 < σ₀ := by
    dsimp only [σ₀, boostSigma0]
    have hT_pos : (0 : ℝ) < (boostT d r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (1 / (δ / 2)) := by
      apply Real.log_pos; rw [one_lt_div (by linarith)]; linarith
    positivity
  let ρ_draw : ℝ := 32 * (T : ℝ) ^ 2 / (α ^ 2 * (n : ℝ) ^ 2)
  let ρ_gauss : ℝ := 2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)
  let ρ_round : ℝ := (S : ℝ) * ρ_draw + ρ_gauss
  have hρ_draw_nn : 0 ≤ ρ_draw := by dsimp only [ρ_draw]; positivity
  have hρ_gauss_nn : 0 ≤ ρ_gauss := by dsimp only [ρ_gauss]; positivity
  have hρ_round_nn : 0 ≤ ρ_round := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hρ_draw_nn) hρ_gauss_nn
  -- Prove every single round kernel is `ρ_round`-zCDP conditioned on any history `hist`
  have hround_zcdp : ∀ (t : ℕ) (hist : Fin t → RoundOut d r S),
      DPTheory.ZCDP
        (fun D : Fin n → (Fin d → Bool) =>
          boostRoundKernel (S := S) hd hr T α hα0 σ₀ t D hist)
        DPTheory.HammingAdj ρ_round := by
    intro t hist
    -- First: single query draw is `ρ_draw`-zCDP
    have hdraw_zcdp : DPTheory.ZCDP
        (fun D : Fin n → (Fin d → Bool) => (roundQueryPMF hd hr T α hα0 hist D).toMeasure)
        DPTheory.HammingAdj ρ_draw := by
      let filt := Finset.univ.filter (fun s : Fin t => s.1 < T)
      have hcard_le : filt.card ≤ T := by
        have hsub : filt.image (fun s : Fin t => s.1) ⊆ Finset.range T := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h1
        exact h1
      let eqF : Fin filt.card ≃ { s : Fin t // s ∈ filt } :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe filt)).symm
      let prevHat : Fin filt.card → ScopeSet d (2 * r + 1) → ℝ := fun j U =>
        sosProj α hα0 (hist (eqF j).1).1 (hist (eqF j).1).2 U
      have hscore_eq : roundScore (n := n) T α hα0 hist =
          fun D U => ∑ j : Fin filt.card, rampLoss α (prevHat j U) (empiricalParity D U) := by
        funext D U
        unfold roundScore
        rw [← Finset.sum_attach filt]
        exact (Fintype.sum_equiv eqF _ _ (fun _ => rfl)).symm
      have hq := (queryDraw_pureDP_and_zcdp (n := n) (d := d) (k := 2 * r + 1) (T := T)
        hn (by omega) (by omega) hT1 hα0 filt.card hcard_le prevHat).2
      have hpmf_eq : ∀ D : Fin n → (Fin d → Bool), roundQueryPMF hd hr T α hα0 hist D =
          @DPTheory.expMechPMF _ _ _
            ⟨⟨{⟨0, by omega⟩}, by rw [Finset.card_singleton]; omega⟩⟩
            (fun D U => ∑ j : Fin filt.card, rampLoss α (prevHat j U) (empiricalParity D U))
            (8 * (T : ℝ) / (α * (n : ℝ))) (8 * (T : ℝ) / (α * (n : ℝ))) D := by
        intro D
        unfold roundQueryPMF
        rw [hscore_eq]
      simp_rw [hpmf_eq]
      exact hq
    -- Second: `S`-fold i.i.d. query draw is `(S * ρ_draw)`-zCDP via `zcdp_pi_comp`
    have hpi_zcdp : DPTheory.ZCDP
        (fun D : Fin n → (Fin d → Bool) =>
          Measure.pi fun _ : Fin S => (roundQueryPMF hd hr T α hα0 hist D).toMeasure)
        DPTheory.HammingAdj ((S : ℝ) * ρ_draw) := by
      have h := zcdp_pi_comp (S := S) (β := ScopeSet d (2 * r + 1))
        (M := fun _ (D : Fin n → (Fin d → Bool)) => (roundQueryPMF hd hr T α hα0 hist D).toMeasure)
        (ρ := fun _ => ρ_draw) (fun _ => hρ_draw_nn) (fun _ => hdraw_zcdp)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
    -- Third: adaptive composition with `weightedGaussKernel` via `zcdp_adaptive_compProd`
    exact zcdp_adaptive_compProd (mul_nonneg (Nat.cast_nonneg _) hρ_draw_nn) hρ_gauss_nn
      hpi_zcdp (fun u => weightedGaussMeasure_zcdp hn hS1 hσ₀_pos u)
  -- Compose all `T` adaptive rounds via `zcdp_adaptive_pi`
  have hcomp := zcdp_adaptive_pi
    (κ := fun t (D : Fin n → (Fin d → Bool)) => boostRoundKernel (S := S) hd hr T α hα0 σ₀ t D)
    (ρ := fun _ => ρ_round) (fun _ => hρ_round_nn) hround_zcdp T
  have hsum_eq : ∑ _j : Fin T, ρ_round =
      (S : ℝ) * (T : ℝ) * (32 * (T : ℝ) ^ 2 / (α ^ 2 * (n : ℝ) ^ 2)) +
        (T : ℝ) * (2 / (σ₀ ^ 2 * (n : ℝ) ^ 2)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ρ_round, ρ_draw, ρ_gauss]
    ring
  rw [hsum_eq] at hcomp
  exact hcomp

/-- Deterministic measurable post-processing mapping a `T`-round boosting transcript to the
coordinatewise median parity synopsis `Tbar : ScopeSet d (2*r+1) → ℝ`. -/
noncomputable def boostingPostprocess {d r S : ℕ} (T : ℕ) (hT : 1 ≤ T) (α : ℝ) (hα : 0 < α)
    (tr : Fin T → RoundOut d r S) : ScopeSet d (2 * r + 1) → ℝ :=
  fun U => coordMedian hT (fun t => sosProj α hα (tr t).1 (tr t).2 U)

lemma measurable_boostingPostprocess {d r S : ℕ} (T : ℕ) (hT : 1 ≤ T) (α : ℝ) (hα : 0 < α) :
    Measurable (boostingPostprocess (d := d) (r := r) (S := S) T hT α hα) := by
  unfold boostingPostprocess
  rw [measurable_pi_iff]
  intro U
  refine (continuous_coordMedian hT).measurable.comp ?_
  rw [measurable_pi_iff]
  intro t
  exact (measurable_pi_apply U).comp ((measurable_sosProj α hα).comp (measurable_pi_apply t))

/-- **Algorithm `𝒜_k` (`boostingMech`, Figure 1 of `prob01_book.tex`)**:
takes a binary dataset `D : Fin n → (Fin d → Bool)` and releases a parity synopsis
`Tbar : ScopeSet d (2*r+1) → ℝ` (used to evaluate all `(2r+1)`-way marginals via `fourierMarginal`):
- If `n < n_priv` (public threshold check), deterministically outputs the zero synopsis `0`.
- If `n ≥ n_priv`, runs the `T`-round adaptive boosting transcript `boostingTranscript` and applies
  the deterministic measurable coordinatewise-median post-processing `boostingPostprocess`. -/
noncomputable def boostingMech (d r n : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (ε δ α β : ℝ) (hα0 : 0 < α)
    (D : Fin n → (Fin d → Bool)) : Measure (ScopeSet d (2 * r + 1) → ℝ) :=
  if (n : ℝ) < boostNPriv d r ε δ α β then
    Measure.dirac (fun _ => 0)
  else
    (boostingTranscript d r n hd hr ε δ α β hα0 D).map
      (boostingPostprocess (boostT d r) (boostT_ge_one hd hr) α hα0)

instance instIsProbabilityMeasureBoostingMech (d r n : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (ε δ α β : ℝ) (hα0 : 0 < α) (D : Fin n → (Fin d → Bool)) :
    IsProbabilityMeasure (boostingMech d r n hd hr ε δ α β hα0 D) := by
  unfold boostingMech
  split_ifs
  · infer_instance
  · exact ⟨by
      rw [Measure.map_apply (measurable_boostingPostprocess _ _ _ _) MeasurableSet.univ]
      simp⟩

/-- **End-to-End Privacy of Algorithm `𝒜_k` (`boostingMech_approxDP`)**:
for every `d ≥ 2`, `r ≥ 1`, `n ≥ 1`, `ε ∈ (0, 1]`, `δ ∈ (0, 1/2)`, `α ∈ (0, 1]`, `β ∈ (0, 1/2)`,
`boostingMech` satisfies `(ε, δ/2)`-`DPTheory.ApproxDP` (and hence `(ε, δ)`-`DPTheory.ApproxDP`)
under `DPTheory.HammingAdj` with zero unproved privacy assumptions. -/
theorem boostingMech_approxDP {d r n : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : 1 ≤ n)
    {ε δ α β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    DPTheory.ApproxDP (boostingMech d r n hd hr ε δ α β hα0) DPTheory.HammingAdj ε (δ / 2) ∧
    DPTheory.ApproxDP (boostingMech d r n hd hr ε δ α β hα0) DPTheory.HammingAdj ε δ := by
  have hhalf :
      DPTheory.ApproxDP (boostingMech d r n hd hr ε δ α β hα0) DPTheory.HammingAdj ε (δ / 2) := by
    by_cases hlt : (n : ℝ) < boostNPriv d r ε δ α β
    · -- Public fallback: constant zero output is `(0, 0)`-DP hence `(ε, δ/2)`-DP
      intro D D' _ s _
      simp only [boostingMech, hlt, ↓reduceIte]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
      calc
        Measure.dirac (fun _ : ScopeSet d (2 * r + 1) => (0 : ℝ)) s
          = 1 * Measure.dirac (fun _ : ScopeSet d (2 * r + 1) => (0 : ℝ)) s := (one_mul _).symm
        _ ≤ ENNReal.ofReal (Real.exp ε) *
              Measure.dirac (fun _ : ScopeSet d (2 * r + 1) => (0 : ℝ)) s := by gcongr
        _ ≤ ENNReal.ofReal (Real.exp ε) *
              Measure.dirac (fun _ : ScopeSet d (2 * r + 1) => (0 : ℝ)) s +
              ENNReal.ofReal (δ / 2) := le_self_add
    · -- Main regime `n ≥ n_priv`: compose zCDP, convert to `(ε, δ/2)`-ApproxDP, and post-process
      have hn_priv : boostNPriv d r ε δ α β ≤ (n : ℝ) := not_lt.mp hlt
      have hzcdp := boostingTranscript_zcdp hd hr hn hε0 hδ0 hδ1 hα0 hα1 hβ0 hβ1
      have htr_dp :
          DPTheory.ApproxDP (boostingTranscript d r n hd hr ε δ α β hα0)
            DPTheory.HammingAdj ε (δ / 2) :=
        (theorem2_zcdp_budget_and_approxDP_conversion
          (M := boostingTranscript d r n hd hr ε δ α β hα0)
          (M_rd := boostingTranscript d r n hd hr ε δ α β hα0)
          (boostS_bounds hd hr hα0 hα1 hβ0 hβ1).1 (boostT_ge_one hd hr) hn
          hε0 hε1 hδ0 hδ1 hα0 hn_priv hzcdp
          (fun D => by rw [DPTheory.tvProb_self]; positivity)).2.1
      have hpost := htr_dp.postprocess_map
        (measurable_boostingPostprocess (boostT d r) (boostT_ge_one hd hr) α hα0)
      intro D D' hadj s hs
      simp only [boostingMech, hlt, ↓reduceIte]
      exact hpost D D' hadj s hs
  exact ⟨hhalf, hhalf.mono le_rfl (by linarith)⟩

/-! #### 6.5 Probabilistic Accuracy Analysis of `boostingMech` (Appendix A.3 Steps 1–3) -/

/-! ##### 6.5a Step 1: Empirical Ramp-Loss Tail Bound via Theorem 1 and `BorellTIS` -/

/-- `g ↦ sosWidth W g` is `1`-Lipschitz in Euclidean `ℓ₂` norm for every probability distribution `W`. -/
lemma sosWidth_lipschitz_l2 {d r : ℕ} (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W)
    (g g' : ScopeSet d (2 * r + 1) → ℝ) :
    |sosWidth W g - sosWidth W g'| ≤
      1 * Real.sqrt (∑ U : ScopeSet d (2 * r + 1), (g U - g' U) ^ 2) := by
  rw [one_mul]
  have hne : ∀ f : ScopeSet d (2 * r + 1) → ℝ,
      { v : ℝ | ∃ Y : ScopeSet d (2 * r + 1) → ℝ, InKSoS d (2 * r + 1) (2 * r) Y ∧
        v = ∑ U, Real.sqrt (W U) * f U * Y U }.Nonempty := fun f =>
    ⟨0, 0, inKSoS_zero d (2 * r + 1) (2 * r), by simp⟩
  have hbdd : ∀ f : ScopeSet d (2 * r + 1) → ℝ,
      BddAbove { v : ℝ | ∃ Y : ScopeSet d (2 * r + 1) → ℝ, InKSoS d (2 * r + 1) (2 * r) Y ∧
        v = ∑ U, Real.sqrt (W U) * f U * Y U } := fun f =>
    ⟨∑ U, Real.sqrt (W U) * |f U|, by
      rintro _ ⟨Y, hY, rfl⟩
      refine Finset.sum_le_sum fun U _ => ?_
      have h1 := inKSoS_abs_le_one (by omega : 2 * r + 1 ≤ 2 * (2 * r)) hY U
      calc Real.sqrt (W U) * f U * Y U
          ≤ |Real.sqrt (W U) * f U * Y U| := le_abs_self _
        _ = Real.sqrt (W U) * |f U| * |Y U| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ Real.sqrt (W U) * |f U| * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.sqrt (W U) * |f U| := mul_one _⟩
  have hdir : ∀ a b : ScopeSet d (2 * r + 1) → ℝ,
      sosWidth W a - sosWidth W b ≤
        Real.sqrt (∑ U : ScopeSet d (2 * r + 1), (a U - b U) ^ 2) := by
    intro a b
    have hcs : ∑ U : ScopeSet d (2 * r + 1), Real.sqrt (W U) * |a U - b U| ≤
        Real.sqrt (∑ U : ScopeSet d (2 * r + 1), (a U - b U) ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (ScopeSet d (2 * r + 1)))
        (fun U => Real.sqrt (W U)) (fun U => |a U - b U|)
      have hw1 : ∑ U : ScopeSet d (2 * r + 1), (Real.sqrt (W U)) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (hW.1 _)]; exact hW.2
      have habs2 : ∑ U : ScopeSet d (2 * r + 1), |a U - b U| ^ 2 =
          ∑ U : ScopeSet d (2 * r + 1), (a U - b U) ^ 2 :=
        Finset.sum_congr rfl fun U _ => sq_abs _
      rw [hw1, one_mul, habs2] at hsq
      have hle := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun U _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))] at hle
    have hle : sosWidth W a ≤ sosWidth W b +
        Real.sqrt (∑ U : ScopeSet d (2 * r + 1), (a U - b U) ^ 2) := by
      refine csSup_le (hne a) ?_
      rintro _ ⟨Y, hY, rfl⟩
      have hsub : (∑ U, Real.sqrt (W U) * a U * Y U) - (∑ U, Real.sqrt (W U) * b U * Y U) ≤
          ∑ U, Real.sqrt (W U) * |a U - b U| := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun U _ => ?_
        have h1 := inKSoS_abs_le_one (by omega : 2 * r + 1 ≤ 2 * (2 * r)) hY U
        calc Real.sqrt (W U) * a U * Y U - Real.sqrt (W U) * b U * Y U
            = Real.sqrt (W U) * (a U - b U) * Y U := by ring
          _ ≤ |Real.sqrt (W U) * (a U - b U) * Y U| := le_abs_self _
          _ = Real.sqrt (W U) * |a U - b U| * |Y U| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ Real.sqrt (W U) * |a U - b U| * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = Real.sqrt (W U) * |a U - b U| := mul_one _
      have hb_le : ∑ U, Real.sqrt (W U) * b U * Y U ≤ sosWidth W b :=
        le_csSup (hbdd b) ⟨Y, hY, rfl⟩
      linarith
    linarith
  rw [abs_le]
  constructor
  · have h := hdir g' g
    have hsym : ∑ U : ScopeSet d (2 * r + 1), (g' U - g U) ^ 2 =
        ∑ U : ScopeSet d (2 * r + 1), (g U - g' U) ^ 2 :=
      Finset.sum_congr rfl fun U _ => by ring
    rw [hsym] at h
    linarith
  · exact hdir g g'

/-- Negating the Gaussian vector preserves the expected weighted SoS width. -/
lemma sosWidth_neg_expectation_eq {d r : ℕ} (W : ScopeSet d (2 * r + 1) → ℝ) :
    ∫ g : ScopeSet d (2 * r + 1) → ℝ, sosWidth W (-g)
        ∂(stdGaussianMeasure (ScopeSet d (2 * r + 1))) =
      ∫ g : ScopeSet d (2 * r + 1) → ℝ, sosWidth W g
        ∂(stdGaussianMeasure (ScopeSet d (2 * r + 1))) := by
  have hmp := measurePreserving_signFlip_stdGaussian (fun _ : ScopeSet d (2 * r + 1) => false)
  let eNeg : (ScopeSet d (2 * r + 1) → ℝ) ≃ᵐ (ScopeSet d (2 * r + 1) → ℝ) :=
    { toFun := fun g U => -g U
      invFun := fun g U => -g U
      left_inv := fun g => by funext U; simp
      right_inv := fun g => by funext U; simp
      measurable_toFun := measurable_pi_iff.mpr fun U => (measurable_pi_apply U).neg
      measurable_invFun := measurable_pi_iff.mpr fun U => (measurable_pi_apply U).neg }
  have hmp' : MeasurePreserving eNeg (stdGaussianMeasure (ScopeSet d (2 * r + 1)))
      (stdGaussianMeasure (ScopeSet d (2 * r + 1))) := by
    convert hmp using 1
    funext g U; simp [eNeg, rademacherSign]
  exact hmp'.integral_comp' (f := eNeg) (g := sosWidth W)

/-- Affine reparameterization realizing `weightedGaussMeasure σ₀ D u` as the pushforward of
`stdGaussianMeasure (ScopeSet d (2*r+1))`. -/
noncomputable def weightedGaussMap {n d r S : ℕ} (σ₀ : ℝ)
    (D : Fin n → (Fin d → Bool)) (u : Fin S → ScopeSet d (2 * r + 1))
    (g : ScopeSet d (2 * r + 1) → ℝ) : ScopeSet d (2 * r + 1) → ℝ :=
  fun U =>
    if 0 < scopeWeight u U then
      empiricalParity D U + (σ₀ / Real.sqrt (scopeWeight u U)) * g U
    else
      g U

lemma measurable_weightedGaussMap {n d r S : ℕ} (σ₀ : ℝ)
    (D : Fin n → (Fin d → Bool)) (u : Fin S → ScopeSet d (2 * r + 1)) :
    Measurable (weightedGaussMap σ₀ D u) := by
  rw [measurable_pi_iff]
  intro U
  unfold weightedGaussMap
  by_cases h : 0 < scopeWeight u U
  · simp only [h, ↓reduceIte]; fun_prop
  · simp only [h, ↓reduceIte]; exact measurable_pi_apply U

lemma map_weightedGaussMap_stdGaussian {n d r S : ℕ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (D : Fin n → (Fin d → Bool)) (u : Fin S → ScopeSet d (2 * r + 1)) :
    Measure.map (weightedGaussMap σ₀ D u) (stdGaussianMeasure (ScopeSet d (2 * r + 1))) =
      weightedGaussMeasure σ₀ D u := by
  unfold stdGaussianMeasure weightedGaussMeasure weightedGaussMap
  rw [Measure.pi_map_pi (f := fun U x =>
        if 0 < scopeWeight u U then empiricalParity D U + (σ₀ / Real.sqrt (scopeWeight u U)) * x
        else x)
      (fun U => by
        by_cases h : 0 < scopeWeight u U
        · simp only [h, ↓reduceIte]; exact (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
        · simp only [h, ↓reduceIte]; exact measurable_id.aemeasurable)]
  congr 1; funext U
  by_cases hpos : 0 < scopeWeight u U
  · simp only [hpos, ↓reduceIte]
    have hcomp : (fun x : ℝ => empiricalParity D U + (σ₀ / Real.sqrt (scopeWeight u U)) * x) =
        (fun y : ℝ => y + empiricalParity D U) ∘
          (fun x : ℝ => (σ₀ / Real.sqrt (scopeWeight u U)) * x) := by
      funext x; simp [add_comm]
    rw [hcomp, ← Measure.map_map
        (g := fun y : ℝ => y + empiricalParity D U)
        (f := fun x : ℝ => (σ₀ / Real.sqrt (scopeWeight u U)) * x)
        (by fun_prop) (by fun_prop),
        gaussianReal_map_const_mul, mul_zero, mul_one,
        gaussianReal_map_add_const, zero_add]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mk, Real.coe_toNNReal _ (by positivity : 0 ≤ σ₀ ^ 2 / scopeWeight u U)]
    rw [div_pow, Real.sq_sqrt hpos.le]
  · simp only [hpos, ↓reduceIte]
    exact Measure.map_id

/-- **Accuracy Step 1 (Probabilistic Empirical Ramp-Loss Bound)** (Appendix A.3 Step 1 of
`prob01_book.tex`):
conditioned on any sampled query tuple `u : Fin S → ScopeSet d (2*r+1)`, under the weighted
Gaussian release `weightedGaussMeasure σ₀ D u`, the empirical ramp loss of `sosProj` exceeds `1/8`
with probability at most `β' / (2 T) = β / (4 T)` whenever `n ≥ n_acc`. -/
theorem step1_empirical_ramp_loss_tail {n d r S T : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : 1 ≤ n) (hS : 1 ≤ S) (hT : 1 ≤ T)
    (D : Fin n → (Fin d → Bool)) (u : Fin S → ScopeSet d (2 * r + 1))
    {ε δ α β : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hn_acc :
      1600 * Real.sqrt ((T : ℝ) * Real.log (1 / (δ / 2))) *
        (boostW d r + Real.sqrt (2 * Real.log (4 * (T : ℝ) / (β / 2)))) / (ε * α ^ 2) ≤ (n : ℝ))
    (hG : GrothendieckBound) (hTropp : TroppMGS) (hBorell : BorellTIS) :
    let σ₀ := 8 * Real.sqrt ((T : ℝ) * Real.log (1 / (δ / 2))) / (ε * (n : ℝ))
    weightedGaussMeasure σ₀ D u
      { T_tilde | 1 / 8 < ∑ U : ScopeSet d (2 * r + 1),
          scopeWeight u U * rampLoss α (sosProj α hα u T_tilde U) (empiricalParity D U) } ≤
      ENNReal.ofReal ((β / 2) / (2 * (T : ℝ))) := by
  intro σ₀
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ'_pos : 0 < δ / 2 := by linarith
  have hlogδ_pos : 0 < Real.log (1 / (δ / 2)) := by
    apply Real.log_pos; rw [one_lt_div hδ'_pos]; linarith
  have hβ'_pos : 0 < β / 2 := by linarith
  have hlogβ_pos : 0 < Real.log (4 * (T : ℝ) / (β / 2)) := by
    apply Real.log_pos; rw [one_lt_div hβ'_pos]
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hW_prob : IsProbDist (scopeWeight u) := isProbDist_scopeWeight hS u
  have hW_gt : 0 ≤ boostW d r := (lt_trans (by norm_num) (boostW_gt_38 hd hr)).le
  -- Set `s = √(2 ln(4 T / (β / 2)))`
  set s : ℝ := Real.sqrt (2 * Real.log (4 * (T : ℝ) / (β / 2)))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hexp_s : Real.exp (-s ^ 2 / (2 * (1 : ℝ) ^ 2)) = (β / 2) / (4 * (T : ℝ)) := by
    dsimp only [s]
    rw [Real.sq_sqrt (by positivity), one_pow, mul_one]
    have hsimp : -(2 * Real.log (4 * (T : ℝ) / (β / 2))) / 2 =
        Real.log ((β / 2) / (4 * (T : ℝ))) := by
      rw [show -(2 * Real.log (4 * (T : ℝ) / (β / 2))) / 2 = -Real.log (4 * (T : ℝ) / (β / 2)) by ring,
          ← Real.log_inv, inv_div]
    rw [hsimp, Real.exp_log (by positivity)]
  -- Pull back along `weightedGaussMap`
  let E : Set (ScopeSet d (2 * r + 1) → ℝ) :=
    { T_tilde | 1 / 8 < ∑ U : ScopeSet d (2 * r + 1),
        scopeWeight u U * rampLoss α (sosProj α hα u T_tilde U) (empiricalParity D U) }
  have hE_meas : MeasurableSet E := by
    have hm : Measurable (fun T_tilde : ScopeSet d (2 * r + 1) → ℝ =>
        ∑ U : ScopeSet d (2 * r + 1),
          scopeWeight u U * rampLoss α (sosProj α hα u T_tilde U) (empiricalParity D U)) := by
      refine Finset.measurable_sum _ fun U _ => ?_
      have hramp_cont : Continuous (fun z : ℝ => rampLoss α z (empiricalParity D U)) := by
        unfold rampLoss; fun_prop
      exact measurable_const.mul
        (hramp_cont.measurable.comp ((measurable_pi_apply U).comp (measurable_sosProj_snd α hα u)))
    exact measurableSet_lt measurable_const hm
  rw [← map_weightedGaussMap_stdGaussian hσ₀_pos D u,
      Measure.map_apply (measurable_weightedGaussMap σ₀ D u) hE_meas]
  -- Define the two Borell–TIS bad events for `+g` and `-g`
  let μ_g := stdGaussianMeasure (ScopeSet d (2 * r + 1))
  let B₁ : Set (ScopeSet d (2 * r + 1) → ℝ) :=
    { g | sosWidth (scopeWeight u) g - ∫ g', sosWidth (scopeWeight u) g' ∂μ_g ≥ s }
  let B₂ : Set (ScopeSet d (2 * r + 1) → ℝ) :=
    { g | sosWidth (scopeWeight u) (-g) - ∫ g', sosWidth (scopeWeight u) (-g') ∂μ_g ≥ s }
  -- Containment: `weightedGaussMap⁻¹ E ⊆ B₁ ∪ B₂`
  have hsub : weightedGaussMap σ₀ D u ⁻¹' E ⊆ B₁ ∪ B₂ := by
    intro g hg
    by_contra hnot
    simp only [Set.mem_union, not_or, B₁, B₂, Set.mem_ofPred_eq, ge_iff_le, not_le] at hnot
    have hE1 : ∫ g', sosWidth (scopeWeight u) g' ∂μ_g ≤ boostW d r :=
      theorem1_uniform_weighted_sos_width hd hr hW_prob hG hTropp
    have hE2 : ∫ g', sosWidth (scopeWeight u) (-g') ∂μ_g ≤ boostW d r := by
      rw [sosWidth_neg_expectation_eq]; exact hE1
    have hw1 : sosWidth (scopeWeight u) g ≤ boostW d r + s := by linarith [hnot.1, hE1]
    have hw2 : sosWidth (scopeWeight u) (-g) ≤ boostW d r + s := by linarith [hnot.2, hE2]
    let T_tilde := weightedGaussMap σ₀ D u g
    let T_hat := sosProj α hα u T_tilde
    have hopt_raw := sosProj_approx_opt α hα u T_tilde (inKSoS_empiricalParity hn D)
    have hopt :
        ∑ U : ScopeSet d (2 * r + 1),
          (if scopeWeight u U > 0 then
            scopeWeight u U * (T_hat U - empiricalParity D U -
              σ₀ / Real.sqrt (scopeWeight u U) * g U) ^ 2
          else 0) ≤
        (∑ U : ScopeSet d (2 * r + 1),
          (if scopeWeight u U > 0 then
            scopeWeight u U * (-(σ₀ / Real.sqrt (scopeWeight u U) * g U)) ^ 2
          else 0)) + α ^ 2 / 100 := by
      have hlhs :
          (∑ U, if scopeWeight u U > 0 then
            scopeWeight u U * (T_hat U - empiricalParity D U -
              σ₀ / Real.sqrt (scopeWeight u U) * g U) ^ 2 else 0) =
          projObj (scopeWeight u) T_tilde T_hat := by
        unfold projObj
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hpos : 0 < scopeWeight u U
        · simp only [hpos, ↓reduceIte, T_tilde, weightedGaussMap]; ring
        · simp [hpos]
      have hrhs :
          (∑ U, if scopeWeight u U > 0 then
            scopeWeight u U * (-(σ₀ / Real.sqrt (scopeWeight u U) * g U)) ^ 2 else 0) =
          projObj (scopeWeight u) T_tilde (empiricalParity D) := by
        unfold projObj
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hpos : 0 < scopeWeight u U
        · simp only [hpos, ↓reduceIte, T_tilde, weightedGaussMap]; ring
        · simp [hpos]
      rw [hlhs, hrhs]
      exact hopt_raw
    have hproj_opt := weighted_sos_projection_optimality hn hr D (scopeWeight u) hW_prob.1
      hσ₀_pos.le g T_hat (sosProj_mem α hα u T_tilde) hopt
    have hproj :
        ∑ U : ScopeSet d (2 * r + 1), scopeWeight u U * (T_hat U - empiricalParity D U) ^ 2 ≤
          4 * σ₀ * (boostW d r + s) + α ^ 2 / 100 := by
      have : 2 * σ₀ * (sosWidth (scopeWeight u) g + sosWidth (scopeWeight u) (-g)) ≤
          4 * σ₀ * (boostW d r + s) := by nlinarith
      linarith
    have hloss := empirical_ramp_loss_le_eighth hn D (scopeWeight u) hW_prob.1 T_hat
      hT hε hlogδ_pos hα hW_gt hlogβ_pos.le hn_acc hproj
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq] at hg
    linarith
  -- Apply `BorellTIS` to `B₁` and `B₂`
  have hB1 : μ_g.real B₁ ≤ (β / 2) / (4 * (T : ℝ)) := by
    have h := hBorell.tail (sosWidth (scopeWeight u)) zero_lt_one hs_nn
      (sosWidth_lipschitz_l2 hr hW_prob)
    rwa [hexp_s] at h
  have hB2 : μ_g.real B₂ ≤ (β / 2) / (4 * (T : ℝ)) := by
    have hlip_neg : ∀ g g' : ScopeSet d (2 * r + 1) → ℝ,
        |sosWidth (scopeWeight u) (-g) - sosWidth (scopeWeight u) (-g')| ≤
          1 * Real.sqrt (∑ U : ScopeSet d (2 * r + 1), (g U - g' U) ^ 2) := by
      intro g g'
      have h := sosWidth_lipschitz_l2 hr hW_prob (-g) (-g')
      have hsq : ∑ U : ScopeSet d (2 * r + 1), ((-g) U - (-g') U) ^ 2 =
          ∑ U : ScopeSet d (2 * r + 1), (g U - g' U) ^ 2 :=
        Finset.sum_congr rfl fun U _ => by simp only [Pi.neg_apply]; ring
      rwa [hsq] at h
    have h := hBorell.tail (fun g => sosWidth (scopeWeight u) (-g)) zero_lt_one hs_nn hlip_neg
    rwa [hexp_s] at h
  have hB1_enn : μ_g B₁ ≤ ENNReal.ofReal ((β / 2) / (4 * (T : ℝ))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ_g B₁)]
    exact ENNReal.ofReal_le_ofReal hB1
  have hB2_enn : μ_g B₂ ≤ ENNReal.ofReal ((β / 2) / (4 * (T : ℝ))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ_g B₂)]
    exact ENNReal.ofReal_le_ofReal hB2
  calc
    μ_g (weightedGaussMap σ₀ D u ⁻¹' E)
      ≤ μ_g (B₁ ∪ B₂) := measure_mono hsub
    _ ≤ μ_g B₁ + μ_g B₂ := measure_union_le B₁ B₂
    _ ≤ ENNReal.ofReal ((β / 2) / (4 * (T : ℝ))) + ENNReal.ofReal ((β / 2) / (4 * (T : ℝ))) :=
        add_le_add hB1_enn hB2_enn
    _ = ENNReal.ofReal ((β / 2) / (2 * (T : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ##### 6.5b Step 2: Self-Contained Hoeffding, General Finite-PMF McDiarmid,
Symmetrization, Ledoux–Talagrand Contraction, and Uniform Generalization Bound -/

/-- Variance bound for any bounded random variable on `[a, b]` under a finite probability
distribution `p`: `∑ p_q (X_q - μ)² ≤ (b - a)² / 4`. -/
lemma finset_variance_le_quarter_range {Q : Type*} [Fintype Q]
    (p X : Q → ℝ) (hp_nn : ∀ q, 0 ≤ p q) (hp_sum : ∑ q, p q = 1)
    {a b : ℝ} (hX : ∀ q, a ≤ X q ∧ X q ≤ b) :
    (∑ q, p q * X q ^ 2) - (∑ q, p q * X q) ^ 2 ≤ (b - a) ^ 2 / 4 := by
  set μ : ℝ := ∑ q, p q * X q
  set m : ℝ := (a + b) / 2
  have hvar_eq : (∑ q, p q * X q ^ 2) - μ ^ 2 = ∑ q, p q * (X q - μ) ^ 2 := by
    have hexp : ∑ q, p q * (X q - μ) ^ 2 =
        (∑ q, p q * X q ^ 2) - 2 * μ * (∑ q, p q * X q) + μ ^ 2 * (∑ q, p q) := by
      have : ∀ q, p q * (X q - μ) ^ 2 = p q * X q ^ 2 - 2 * μ * (p q * X q) + μ ^ 2 * p q :=
        fun q => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hp_sum]; dsimp only [μ]; ring
  have hshift : ∑ q, p q * (X q - μ) ^ 2 ≤ ∑ q, p q * (X q - m) ^ 2 := by
    have hdiff : (∑ q, p q * (X q - m) ^ 2) - (∑ q, p q * (X q - μ) ^ 2) = (μ - m) ^ 2 := by
      have hexp : ∀ q, p q * (X q - m) ^ 2 - p q * (X q - μ) ^ 2 =
          2 * (μ - m) * (p q * X q) + (m ^ 2 - μ ^ 2) * p q := fun q => by ring
      rw [← Finset.sum_sub_distrib]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum]
      dsimp only [μ]; ring
    nlinarith [sq_nonneg (μ - m)]
  have hpt : ∀ q, p q * (X q - m) ^ 2 ≤ p q * ((b - a) ^ 2 / 4) := fun q => by
    refine mul_le_mul_of_nonneg_left ?_ (hp_nn q)
    have h1 := (hX q).1; have h2 := (hX q).2
    dsimp only [m]
    nlinarith [sq_nonneg (X q - (a + b) / 2)]
  calc
    (∑ q, p q * X q ^ 2) - μ ^ 2
      = ∑ q, p q * (X q - μ) ^ 2 := hvar_eq
    _ ≤ ∑ q, p q * (X q - m) ^ 2 := hshift
    _ ≤ ∑ q, p q * ((b - a) ^ 2 / 4) := Finset.sum_le_sum fun q _ => hpt q
    _ = (∑ q, p q) * ((b - a) ^ 2 / 4) := (Finset.sum_mul _ _ _).symm
    _ = (b - a) ^ 2 / 4 := by rw [hp_sum, one_mul]

/-- **Self-Contained Hoeffding's Lemma** on any finite probability distribution `w`:
if `∑ w_q = 1`, `w_q ≥ 0`, `∑ w_q X_q = 0`, and `a ≤ X_q ≤ b`, then
`∑ w_q exp(t X_q) ≤ exp(t² (b - a)² / 8)` for all `t : ℝ`. -/
theorem hoeffding_lemma_finite {Q : Type*} [Fintype Q]
    (w X : Q → ℝ) (hw_nn : ∀ q, 0 ≤ w q) (hw_sum : ∑ q, w q = 1)
    (hmean : ∑ q, w q * X q = 0) {a b : ℝ} (hX : ∀ q, a ≤ X q ∧ X q ≤ b) (t : ℝ) :
    ∑ q, w q * Real.exp (t * X q) ≤ Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  let Z : ℝ → ℝ := fun u => ∑ q, w q * Real.exp (u * X q)
  let Z' : ℝ → ℝ := fun u => ∑ q, w q * X q * Real.exp (u * X q)
  let Z'' : ℝ → ℝ := fun u => ∑ q, w q * X q ^ 2 * Real.exp (u * X q)
  have hZ_pos : ∀ u : ℝ, 0 < Z u := by
    intro u
    by_contra hle
    have h0 : Z u ≤ 0 := not_lt.mp hle
    have hnn : ∀ q ∈ (Finset.univ : Finset Q), 0 ≤ w q * Real.exp (u * X q) :=
      fun q _ => mul_nonneg (hw_nn q) (Real.exp_pos _).le
    have hge : 0 ≤ Z u := Finset.sum_nonneg hnn
    have hall0 : ∀ q ∈ (Finset.univ : Finset Q), w q * Real.exp (u * X q) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm h0 hge)
    have hw0 : ∀ q : Q, w q = 0 := fun q =>
      (mul_eq_zero.mp (hall0 q (Finset.mem_univ q))).resolve_right (Real.exp_pos _).ne'
    have hsum0 : ∑ q, w q = 0 := Finset.sum_eq_zero fun q _ => hw0 q
    linarith
  have hdZ : ∀ u : ℝ, HasDerivAt Z (Z' u) u := fun u => by
    unfold Z Z'
    exact HasDerivAt.fun_sum fun q _ => by
      have h1 : HasDerivAt (fun v => v * X q) (X q) u := by
        simpa using (hasDerivAt_id u).mul_const (X q)
      have h2 : HasDerivAt (fun v => Real.exp (v * X q)) (Real.exp (u * X q) * X q) u := h1.exp
      have h3 : HasDerivAt (fun v => w q * Real.exp (v * X q))
          (w q * (Real.exp (u * X q) * X q)) u := h2.const_mul (w q)
      have hder : w q * (Real.exp (u * X q) * X q) = w q * X q * Real.exp (u * X q) := by ring
      rwa [hder] at h3
  have hdZ' : ∀ u : ℝ, HasDerivAt Z' (Z'' u) u := fun u => by
    unfold Z' Z''
    exact HasDerivAt.fun_sum fun q _ => by
      have h1 : HasDerivAt (fun v => v * X q) (X q) u := by
        simpa using (hasDerivAt_id u).mul_const (X q)
      have h2 : HasDerivAt (fun v => Real.exp (v * X q)) (Real.exp (u * X q) * X q) u := h1.exp
      have h3 : HasDerivAt (fun v => w q * X q * Real.exp (v * X q))
          (w q * X q * (Real.exp (u * X q) * X q)) u := h2.const_mul (w q * X q)
      have hder : w q * X q * (Real.exp (u * X q) * X q) = w q * X q ^ 2 * Real.exp (u * X q) := by ring
      rwa [hder] at h3
  let g : ℝ → ℝ := fun u => Real.log (Z u) - u ^ 2 * (b - a) ^ 2 / 8
  let g' : ℝ → ℝ := fun u => Z' u / Z u - u * (b - a) ^ 2 / 4
  have hdg : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u => by
    have h1 : HasDerivAt (fun v => Real.log (Z v)) (Z' u / Z u) u :=
      (hdZ u).log (hZ_pos u).ne'
    have h2 : HasDerivAt (fun v => v ^ 2 * (b - a) ^ 2 / 8) (u * (b - a) ^ 2 / 4) u := by
      have := (((hasDerivAt_pow 2 u).mul_const ((b - a) ^ 2)).div_const 8)
      convert this using 1; ring
    exact h1.sub h2
  have hdg' : ∀ u : ℝ, HasDerivAt g'
      ((Z'' u * Z u - Z' u * Z' u) / (Z u) ^ 2 - (b - a) ^ 2 / 4) u := fun u => by
    have h1 := (hdZ' u).div (hdZ u) (hZ_pos u).ne'
    have h2 : HasDerivAt (fun v => v * (b - a) ^ 2 / 4) ((b - a) ^ 2 / 4) u := by
      have hmul : HasDerivAt (fun v : ℝ => v * (b - a) ^ 2) (1 * (b - a) ^ 2) u :=
        (hasDerivAt_id' u).mul_const ((b - a) ^ 2)
      convert hmul.div_const 4 using 1; ring
    exact h1.sub h2
  -- Show `g'' u ≤ 0` everywhere via `finset_variance_le_quarter_range`
  have hg''_le : ∀ u : ℝ, (Z'' u * Z u - Z' u * Z' u) / (Z u) ^ 2 - (b - a) ^ 2 / 4 ≤ 0 := by
    intro u
    let p : Q → ℝ := fun q => w q * Real.exp (u * X q) / Z u
    have hp_nn : ∀ q, 0 ≤ p q := fun q => div_nonneg (mul_nonneg (hw_nn q) (Real.exp_pos _).le) (hZ_pos u).le
    have hp_sum : ∑ q, p q = 1 := by
      dsimp only [p]; rw [← Finset.sum_div]; exact div_self (hZ_pos u).ne'
    have hvar := finset_variance_le_quarter_range p X hp_nn hp_sum hX
    have h1 : ∑ q, p q * X q ^ 2 = Z'' u / Z u := by
      dsimp only [p, Z'']; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => by ring
    have h2 : ∑ q, p q * X q = Z' u / Z u := by
      dsimp only [p, Z']; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [h1, h2] at hvar
    have heq : (Z'' u * Z u - Z' u * Z' u) / (Z u) ^ 2 = Z'' u / Z u - (Z' u / Z u) ^ 2 := by
      field_simp [(hZ_pos u).ne']
    linarith
  -- `g'` is antitone on `ℝ`
  have hg'_anti : Antitone g' := antitone_of_deriv_nonpos
    (fun u => (hdg' u).differentiableAt)
    (fun u => by rw [(hdg' u).deriv]; exact hg''_le u)
  have hg0 : g 0 = 0 := by simp [g, Z, hw_sum]
  have hg'0 : g' 0 = 0 := by
    simp only [g', Z', Z, zero_mul, Real.exp_zero, mul_one, hw_sum, div_one, zero_div, sub_zero]
    exact hmean
  have hgt_le : g t ≤ 0 := by
    rcases le_total 0 t with ht | ht
    · have hanti : AntitoneOn g (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun u _ => (hdg u).continuousAt.continuousWithinAt)
          (fun u _ => (hdg u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hdg u).deriv]
            have h0u : (0 : ℝ) ≤ u := by simp only [interior_Ici, Set.mem_Ioi] at hu; exact hu.le
            exact (hg'_anti h0u).trans_eq hg'0)
      exact (hanti (Set.mem_Ici.mpr le_rfl) ht ht).trans_eq hg0
    · have hmono : MonotoneOn g (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun u _ => (hdg u).continuousAt.continuousWithinAt)
          (fun u _ => (hdg u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hdg u).deriv]
            have hu0 : u ≤ (0 : ℝ) := by simp only [interior_Iic, Set.mem_Iio] at hu; exact hu.le
            exact hg'0.symm.le.trans (hg'_anti hu0))
      exact (hmono ht (Set.mem_Iic.mpr le_rfl) ht).trans_eq hg0
  have hlog_le : Real.log (Z t) ≤ t ^ 2 * (b - a) ^ 2 / 8 := by dsimp only [g] at hgt_le; linarith
  calc Z t = Real.exp (Real.log (Z t)) := (Real.exp_log (hZ_pos t)).symm
    _ ≤ Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

/-- Exact finite-sum formula for real weights of a `PMF` on a finite type. -/
lemma sum_pmf_toReal_eq_one {Q : Type*} [Fintype Q] (W : PMF Q) :
    ∑ q : Q, (W q).toReal = 1 := by
  have h := W.tsum_coe
  rw [tsum_fintype] at h
  have htr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun q _ => W.apply_ne_top q), ENNReal.toReal_one] at htr
  exact htr

/-- Product weight `∏ i, (W (u i)).toReal` on `Fin S → Q` sums to `1`. -/
lemma sum_pi_pmf_weights {Q : Type*} [Fintype Q] (W : PMF Q) (S : ℕ) :
    ∑ u : Fin S → Q, ∏ i : Fin S, (W (u i)).toReal = 1 := by
  have h := (Fintype.prod_sum (fun (_ : Fin S) (q : Q) => (W q).toReal)).symm
  simp_rw [sum_pmf_toReal_eq_one, Finset.prod_const_one] at h
  exact h

/-- Exact finite-sum formula for integration against `Measure.pi (fun _ : Fin S => W.toMeasure)`. -/
lemma integral_pi_pmf {Q : Type*} [Fintype Q] [MeasurableSpace Q] [DiscreteMeasurableSpace Q]
    (W : PMF Q) (S : ℕ) (f : (Fin S → Q) → ℝ) :
    ∫ u : Fin S → Q, f u ∂(Measure.pi fun _ : Fin S => W.toMeasure) =
      ∑ u : Fin S → Q, (∏ i : Fin S, (W (u i)).toReal) * f u := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hsing : (Measure.pi fun _ : Fin S => W.toMeasure) {u} = ∏ i : Fin S, W (u i) := by
    have hpi : ({u} : Set (Fin S → Q)) = Set.univ.pi (fun i => {u i}) := by
      ext v; simp [funext_iff]
    rw [hpi, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
  rw [Measure.real, hsing, ENNReal.toReal_prod, smul_eq_mul]

/-- Exact finite-sum probability formula under `Measure.pi (fun _ : Fin S => W.toMeasure)`. -/
lemma measureReal_pi_pmf {Q : Type*} [Fintype Q] [MeasurableSpace Q] [DiscreteMeasurableSpace Q]
    (W : PMF Q) (S : ℕ) (P : (Fin S → Q) → Prop) :
    (Measure.pi fun _ : Fin S => W.toMeasure).real { u | P u } =
      ∑ u ∈ Finset.univ.filter P, ∏ i : Fin S, (W (u i)).toReal := by
  have h1 : (Measure.pi fun _ : Fin S => W.toMeasure).real { u | P u } =
      ∫ u : Fin S → Q, (if P u then (1 : ℝ) else 0) ∂(Measure.pi fun _ : Fin S => W.toMeasure) := by
    have hind : (fun u : Fin S → Q => if P u then (1 : ℝ) else 0) =
        ({ u | P u } : Set (Fin S → Q)).indicator (fun _ => (1 : ℝ)) := by
      funext u; by_cases h : P u <;> simp [h]
    rw [hind, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, integral_pi_pmf, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring

/-- Inductive MGF bound for bounded-differences functions on i.i.d. finite-PMF product spaces. -/
lemma mcdiarmid_mgf_pmf_pi {Q : Type*} [Fintype Q] [Nonempty Q] (W : PMF Q) :
    ∀ (S : ℕ) (f : (Fin S → Q) → ℝ) {c : ℝ} (_hc : 0 ≤ c)
      (_hdiff : ∀ (u : Fin S → Q) (j : Fin S) (q : Q), |f u - f (Function.update u j q)| ≤ c)
      (t : ℝ),
      ∑ u : Fin S → Q,
        (∏ i : Fin S, (W (u i)).toReal) *
          Real.exp (t * (f u - ∑ u' : Fin S → Q, (∏ i : Fin S, (W (u' i)).toReal) * f u')) ≤
        Real.exp (t ^ 2 * (S : ℝ) * c ^ 2 / 8)
  | 0, f, c, _hc, _hdiff, t => by
    have huniq : ∀ u : Fin 0 → Q, u = Fin.elim0 := fun u => funext fun i => i.elim0
    have hsum : ∑ u : Fin 0 → Q, (∏ i : Fin 0, (W (u i)).toReal) * f u = f Fin.elim0 := by
      rw [Finset.sum_eq_single Fin.elim0]
      · simp
      · intro u _ hu; exact absurd (huniq u) hu
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_eq_single Fin.elim0]
    · rw [hsum]; simp
    · intro u _ hu; exact absurd (huniq u) hu
    · intro h; exact absurd (Finset.mem_univ _) h
  | S + 1, f, c, hc, hdiff, t => by
    let w : Q → ℝ := fun q => (W q).toReal
    have hw_nn : ∀ q, 0 ≤ w q := fun _ => ENNReal.toReal_nonneg
    have hw_sum : ∑ q, w q = 1 := sum_pmf_toReal_eq_one W
    let g : (Fin S → Q) → ℝ := fun u' => ∑ q : Q, w q * f (Fin.snoc u' q)
    -- Split any sum over `Fin (S + 1) → Q` via `Fin.snoc`
    have hsplit : ∀ F : (Fin (S + 1) → Q) → ℝ,
        ∑ u : Fin (S + 1) → Q, (∏ i : Fin (S + 1), w (u i)) * F u =
          ∑ u' : Fin S → Q, (∏ i : Fin S, w (u' i)) *
            ∑ q : Q, w q * F (Fin.snoc u' q) := by
      intro F
      let eqSnoc : (Fin S → Q) × Q ≃ (Fin (S + 1) → Q) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun u => (Fin.init u, u (Fin.last S))
          left_inv := fun ⟨u', q⟩ => by
            ext i
            · simp [Fin.init, Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun u => Fin.snoc_init_self u }
      rw [← Fintype.sum_equiv eqSnoc
            (fun p => (∏ i : Fin (S + 1), w (eqSnoc p i)) * F (eqSnoc p))
            (fun u => (∏ i : Fin (S + 1), w (u i)) * F u) (fun _ => rfl),
          Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [eqSnoc, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    have havg : ∑ u' : Fin S → Q, (∏ i : Fin S, w (u' i)) * g u' =
        ∑ u : Fin (S + 1) → Q, (∏ i : Fin (S + 1), w (u i)) * f u :=
      (hsplit f).symm
    -- `g` has bounded differences `≤ c`
    have hg_diff : ∀ (u' : Fin S → Q) (j : Fin S) (q₀ : Q),
        |g u' - g (Function.update u' j q₀)| ≤ c := by
      intro u' j q₀
      have hupd : ∀ q : Q,
          Function.update (Fin.snoc (α := fun _ => Q) u' q) j.castSucc q₀ =
            Fin.snoc (α := fun _ => Q) (Function.update u' j q₀) q := by
        intro q; ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Function.update_of_ne (Fin.castSucc_ne_last j).symm, Fin.snoc_last]
        · intro k
          by_cases hk : k = j
          · subst hk; simp [Fin.snoc_castSucc]
          · have hne : k.castSucc ≠ j.castSucc := fun h => hk (Fin.castSucc_injective S h)
            simp [Function.update_of_ne hne, Function.update_of_ne hk, Fin.snoc_castSucc]
      dsimp only [g]
      rw [← Finset.sum_sub_distrib]
      calc |∑ q : Q, (w q * f (Fin.snoc u' q) - w q * f (Fin.snoc (Function.update u' j q₀) q))|
          ≤ ∑ q : Q, |w q * (f (Fin.snoc u' q) - f (Fin.snoc (Function.update u' j q₀) q))| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q _ => ?_)
            exact le_of_eq (by congr 1; ring)
        _ ≤ ∑ q : Q, w q * c := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [abs_mul, abs_of_nonneg (hw_nn q), ← hupd q]
            exact mul_le_mul_of_nonneg_left (hdiff (Fin.snoc u' q) j.castSucc q₀) (hw_nn q)
        _ = c := by rw [← Finset.sum_mul, hw_sum, one_mul]
    set μf := ∑ u : Fin (S + 1) → Q, (∏ i : Fin (S + 1), w (u i)) * f u
    -- Apply Hoeffding's lemma to `X q := f (Fin.snoc u' q) - g u'` for each `u'`
    have hstep : ∀ u' : Fin S → Q,
        ∑ q : Q, w q * Real.exp (t * (f (Fin.snoc u' q) - μf)) ≤
          Real.exp (t * (g u' - μf)) * Real.exp (t ^ 2 * c ^ 2 / 8) := by
      intro u'
      let X : Q → ℝ := fun q => f (Fin.snoc u' q) - g u'
      have hX_mean : ∑ q : Q, w q * X q = 0 := by
        dsimp only [X]
        have : ∀ q, w q * (f (Fin.snoc u' q) - g u') = w q * f (Fin.snoc u' q) - w q * g u' :=
          fun q => by ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
        dsimp only [g]; ring
      let a : ℝ := Finset.univ.inf' Finset.univ_nonempty X
      let b : ℝ := Finset.univ.sup' Finset.univ_nonempty X
      have hX_ab : ∀ q : Q, a ≤ X q ∧ X q ≤ b := fun q =>
        ⟨Finset.inf'_le X (Finset.mem_univ q), Finset.le_sup' X (Finset.mem_univ q)⟩
      have hba_le : b - a ≤ c := by
        obtain ⟨q_max, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
        obtain ⟨q_min, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty X
        have hupd : Function.update (Fin.snoc (α := fun _ => Q) u' q_max) (Fin.last S) q_min =
            Fin.snoc (α := fun _ => Q) u' q_min := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro j; simp [Fin.snoc_castSucc]
        have hd := hdiff (Fin.snoc u' q_max) (Fin.last S) q_min
        rw [hupd] at hd
        have heq : b - a = f (Fin.snoc u' q_max) - f (Fin.snoc u' q_min) := by
          dsimp only [a, b]; rw [hmax, hmin]; dsimp only [X]; ring
        rw [heq]
        exact (le_abs_self _).trans hd
      have hhoef := hoeffding_lemma_finite w X hw_nn hw_sum hX_mean hX_ab t
      have hba_nn : 0 ≤ b - a := by
        have q₀ : Q := Classical.arbitrary Q
        linarith [(hX_ab q₀).1, (hX_ab q₀).2]
      have hba_sq : (b - a) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hba_nn hba_le 2
      have hhoef' : ∑ q : Q, w q * Real.exp (t * X q) ≤ Real.exp (t ^ 2 * c ^ 2 / 8) := by
        refine hhoef.trans (Real.exp_le_exp.mpr ?_)
        have := mul_le_mul_of_nonneg_left hba_sq (sq_nonneg t)
        linarith
      have hfac : ∑ q : Q, w q * Real.exp (t * (f (Fin.snoc u' q) - μf)) =
          Real.exp (t * (g u' - μf)) * ∑ q : Q, w q * Real.exp (t * X q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        have harg : t * (f (Fin.snoc u' q) - μf) = t * (g u' - μf) + t * X q := by
          dsimp only [X]; ring
        rw [harg, Real.exp_add]; ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hhoef' (Real.exp_pos _).le
    have hih := mcdiarmid_mgf_pmf_pi W S g hc hg_diff t
    rw [havg] at hih
    calc
      ∑ u : Fin (S + 1) → Q, (∏ i : Fin (S + 1), w (u i)) * Real.exp (t * (f u - μf))
        = ∑ u' : Fin S → Q, (∏ i : Fin S, w (u' i)) *
            ∑ q : Q, w q * Real.exp (t * (f (Fin.snoc u' q) - μf)) := hsplit _
      _ ≤ ∑ u' : Fin S → Q, (∏ i : Fin S, w (u' i)) *
            (Real.exp (t * (g u' - μf)) * Real.exp (t ^ 2 * c ^ 2 / 8)) :=
          Finset.sum_le_sum fun u' _ =>
            mul_le_mul_of_nonneg_left (hstep u') (Finset.prod_nonneg fun i _ => hw_nn _)
      _ = (∑ u' : Fin S → Q, (∏ i : Fin S, w (u' i)) * Real.exp (t * (g u' - μf))) *
            Real.exp (t ^ 2 * c ^ 2 / 8) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u' _ => by ring
      _ ≤ Real.exp (t ^ 2 * (S : ℝ) * c ^ 2 / 8) * Real.exp (t ^ 2 * c ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right hih (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * ((S + 1 : ℕ) : ℝ) * c ^ 2 / 8) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Self-Contained General Finite-PMF McDiarmid's Inequality**:
for i.i.d. draws `u : Fin S → Q` from any `W : PMF Q`, `S ≥ 1`, `c > 0`, `s ≥ 0`, and any `f`
with coordinatewise bounded differences `≤ c`:
`ℙ[f u - 𝔼[f] ≥ s] ≤ exp(-2 s² / (S c²))`. -/
theorem mcdiarmid_pmf_pi {Q : Type*} [Fintype Q] [Nonempty Q] [MeasurableSpace Q]
    [DiscreteMeasurableSpace Q] (W : PMF Q) {S : ℕ} (hS : 1 ≤ S)
    (f : (Fin S → Q) → ℝ) {c : ℝ} (hc : 0 < c)
    (hdiff : ∀ (u : Fin S → Q) (j : Fin S) (q : Q), |f u - f (Function.update u j q)| ≤ c)
    {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin S => W.toMeasure).real
        { u | f u - ∫ u', f u' ∂(Measure.pi fun _ : Fin S => W.toMeasure) ≥ s } ≤
      Real.exp (-2 * s ^ 2 / ((S : ℝ) * c ^ 2)) := by
  rw [measureReal_pi_pmf, integral_pi_pmf]
  set μf := ∑ u' : Fin S → Q, (∏ i : Fin S, (W (u' i)).toReal) * f u'
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  set t : ℝ := 4 * s / ((S : ℝ) * c ^ 2)
  have ht_nn : 0 ≤ t := by positivity
  have hmarkov : Real.exp (t * s) *
      ∑ u ∈ Finset.univ.filter (fun u : Fin S → Q => f u - μf ≥ s),
        ∏ i : Fin S, (W (u i)).toReal ≤
      ∑ u : Fin S → Q, (∏ i : Fin S, (W (u i)).toReal) * Real.exp (t * (f u - μf)) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun u hu => ?_)
      (Finset.sum_le_univ_sum_of_nonneg fun u =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg) (Real.exp_pos _).le)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hu).2 ht_nn)
  have hmgf := mcdiarmid_mgf_pmf_pi W S f hc.le hdiff t
  have hcomb := le_trans hmarkov hmgf
  have hdiv : ∑ u ∈ Finset.univ.filter (fun u : Fin S → Q => f u - μf ≥ s),
        ∏ i : Fin S, (W (u i)).toReal ≤
      Real.exp (t ^ 2 * (S : ℝ) * c ^ 2 / 8 - t * s) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    linarith
  refine le_trans hdiv (le_of_eq ?_)
  congr 1
  dsimp only [t]
  field_simp [hS_pos.ne', hc.ne']
  ring

/-- **One-coordinate Ledoux–Talagrand Peeling Lemma**:
for any nonempty set `K`, bounded shift `a : K → ℝ`, and `L`-Lipschitz `φ` (`L ≥ 0`),
`sup_Y (a Y + φ (Y u₀)) + sup_Y (a Y - φ (Y u₀)) ≤ sup_Y (a Y + L Y u₀) + sup_Y (a Y - L Y u₀)`. -/
lemma ledoux_talagrand_one_step {Q : Type*}
    (K : Set (Q → ℝ)) (hK : K.Nonempty) (u₀ : Q)
    (a : (Q → ℝ) → ℝ) {M_a : ℝ} (ha : ∀ Y ∈ K, |a Y| ≤ M_a)
    (φ : ℝ → ℝ) {L : ℝ} (_hL : 0 ≤ L) (hLip : ∀ x y, |φ x - φ y| ≤ L * |x - y|)
    (hY1 : ∀ Y ∈ K, |Y u₀| ≤ 1) :
    sSup { v : ℝ | ∃ Y ∈ K, v = a Y + φ (Y u₀) } +
    sSup { v : ℝ | ∃ Y ∈ K, v = a Y - φ (Y u₀) } ≤
      sSup { v : ℝ | ∃ Y ∈ K, v = a Y + L * Y u₀ } +
      sSup { v : ℝ | ∃ Y ∈ K, v = a Y - L * Y u₀ } := by
  have hbddL : ∀ s : ℝ, BddAbove { v : ℝ | ∃ Y ∈ K, v = a Y + s * Y u₀ } := fun s =>
    ⟨M_a + |s|, by
      rintro _ ⟨Y, hY, rfl⟩
      have h1 : a Y ≤ M_a := (le_abs_self _).trans (ha Y hY)
      have h2 : s * Y u₀ ≤ |s| := by
        calc s * Y u₀ ≤ |s * Y u₀| := le_abs_self _
          _ = |s| * |Y u₀| := abs_mul _ _
          _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left (hY1 Y hY) (abs_nonneg _)
          _ = |s| := mul_one _
      linarith⟩
  have hbddL_sub : BddAbove { v : ℝ | ∃ Y ∈ K, v = a Y - L * Y u₀ } := by
    have h := hbddL (-L)
    convert h using 2; ext v; simp [sub_eq_add_neg, neg_mul]
  have hne1 : { v : ℝ | ∃ Y ∈ K, v = a Y + φ (Y u₀) }.Nonempty := by
    rcases hK with ⟨Y₀, hY₀⟩; exact ⟨_, Y₀, hY₀, rfl⟩
  have hne2 : { v : ℝ | ∃ Y ∈ K, v = a Y - φ (Y u₀) }.Nonempty := by
    rcases hK with ⟨Y₀, hY₀⟩; exact ⟨_, Y₀, hY₀, rfl⟩
  set R₁ := sSup { v : ℝ | ∃ Y ∈ K, v = a Y + L * Y u₀ }
  set R₂ := sSup { v : ℝ | ∃ Y ∈ K, v = a Y - L * Y u₀ }
  have hpair : ∀ Y ∈ K, ∀ Y' ∈ K, (a Y + φ (Y u₀)) + (a Y' - φ (Y' u₀)) ≤ R₁ + R₂ := by
    intro Y hY Y' hY'
    have hlip := hLip (Y u₀) (Y' u₀)
    have hdiff : φ (Y u₀) - φ (Y' u₀) ≤ L * |Y u₀ - Y' u₀| := (le_abs_self _).trans hlip
    rcases le_total (Y' u₀) (Y u₀) with hge | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hdiff
      have h1 : a Y + L * Y u₀ ≤ R₁ := le_csSup (hbddL L) ⟨Y, hY, rfl⟩
      have h2 : a Y' - L * Y' u₀ ≤ R₂ := le_csSup hbddL_sub ⟨Y', hY', rfl⟩
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdiff
      have h1 : a Y' + L * Y' u₀ ≤ R₁ := le_csSup (hbddL L) ⟨Y', hY', rfl⟩
      have h2 : a Y - L * Y u₀ ≤ R₂ := le_csSup hbddL_sub ⟨Y, hY, rfl⟩
      linarith
  have h1 : ∀ Y' ∈ K, sSup { v : ℝ | ∃ Y ∈ K, v = a Y + φ (Y u₀) } ≤ R₁ + R₂ - (a Y' - φ (Y' u₀)) := by
    intro Y' hY'
    refine csSup_le hne1 ?_
    rintro _ ⟨Y, hY, rfl⟩
    linarith [hpair Y hY Y' hY']
  have h2 : sSup { v : ℝ | ∃ Y ∈ K, v = a Y - φ (Y u₀) } ≤
      R₁ + R₂ - sSup { v : ℝ | ∃ Y ∈ K, v = a Y + φ (Y u₀) } := by
    refine csSup_le hne2 ?_
    rintro _ ⟨Y', hY', rfl⟩
    linarith [h1 Y' hY']
  linarith

/-- **Self-Contained Ledoux–Talagrand Rademacher Contraction Principle** (proved by induction on
`m` via `ledoux_talagrand_one_step`, zero external hypotheses):
for any nonempty `K ⊆ [-1, 1]^Q`, `L`-Lipschitz functions `φ_i` (`L ≥ 0`), and bounded shift `a`:
`𝔼_ξ[sup_{Y ∈ K} (a Y + ∑_{i=1}^m ξ_i φ_i(Y_{u_i}))] ≤ 𝔼_ξ[sup_{Y ∈ K} (a Y + L ∑_{i=1}^m ξ_i Y_{u_i})]`. -/
theorem rademacher_contraction_sup_aux {Q : Type*}
    (K : Set (Q → ℝ)) (hK : K.Nonempty) (hY1 : ∀ Y ∈ K, ∀ q : Q, |Y q| ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) :
    ∀ (m : ℕ) (u : Fin m → Q) (φ : Fin m → ℝ → ℝ)
      (_hLip : ∀ i x y, |φ i x - φ i y| ≤ L * |x - y|)
      (a : (Q → ℝ) → ℝ) {M_a : ℝ} (_ha : ∀ Y ∈ K, |a Y| ≤ M_a),
      (1 / (2 : ℝ) ^ m) * ∑ ξ : Fin m → Bool,
        sSup { v : ℝ | ∃ Y ∈ K, v = a Y + ∑ i : Fin m, rademacherSign (ξ i) * φ i (Y (u i)) } ≤
      (1 / (2 : ℝ) ^ m) * ∑ ξ : Fin m → Bool,
        sSup { v : ℝ | ∃ Y ∈ K, v = a Y + ∑ i : Fin m, rademacherSign (ξ i) * (L * Y (u i)) }
  | 0, _, _, _, a, _, _ => by
    simp
  | m + 1, u, φ, hLip, a, M_a, ha => by
    have hsplit : ∀ F : (Fin (m + 1) → Bool) → ℝ,
        ∑ ξ : Fin (m + 1) → Bool, F ξ =
          ∑ ξ' : Fin m → Bool, (F (Fin.snoc ξ' true) + F (Fin.snoc ξ' false)) := by
      intro F
      let eqSnoc : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun ξ => (Fin.init ξ, ξ (Fin.last m))
          left_inv := fun ⟨ξ', b⟩ => by
            ext i
            · simp [Fin.init, Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun ξ => Fin.snoc_init_self ξ }
      rw [← Fintype.sum_equiv eqSnoc (fun p => F (Fin.snoc p.1 p.2)) F (fun _ => rfl),
          Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ξ' _ => by simp
    -- Step 1: peel coordinate `Fin.last m` for every fixed `ξ' : Fin m → Bool`
    have hpeel : ∀ ξ' : Fin m → Bool,
        sSup { v : ℝ | ∃ Y ∈ K, v = a Y + ∑ i : Fin (m + 1),
            rademacherSign (Fin.snoc (α := fun _ => Bool) ξ' true i) * φ i (Y (u i)) } +
        sSup { v : ℝ | ∃ Y ∈ K, v = a Y + ∑ i : Fin (m + 1),
            rademacherSign (Fin.snoc (α := fun _ => Bool) ξ' false i) * φ i (Y (u i)) } ≤
        sSup { v : ℝ | ∃ Y ∈ K, v = (a Y + L * Y (u (Fin.last m))) +
            ∑ i : Fin m, rademacherSign (ξ' i) * φ i.castSucc (Y (u i.castSucc)) } +
        sSup { v : ℝ | ∃ Y ∈ K, v = (a Y - L * Y (u (Fin.last m))) +
            ∑ i : Fin m, rademacherSign (ξ' i) * φ i.castSucc (Y (u i.castSucc)) } := by
      intro ξ'
      let a' : (Q → ℝ) → ℝ := fun Y =>
        a Y + ∑ i : Fin m, rademacherSign (ξ' i) * φ i.castSucc (Y (u i.castSucc))
      have ha' : ∀ Y ∈ K, |a' Y| ≤ M_a + ∑ i : Fin m, (|φ i.castSucc 0| + L) := by
        intro Y hY
        dsimp only [a']
        calc |a Y + ∑ i : Fin m, rademacherSign (ξ' i) * φ i.castSucc (Y (u i.castSucc))|
            ≤ |a Y| + |∑ i : Fin m, rademacherSign (ξ' i) * φ i.castSucc (Y (u i.castSucc))| := abs_add_le _ _
          _ ≤ M_a + ∑ i : Fin m, |rademacherSign (ξ' i) * φ i.castSucc (Y (u i.castSucc))| :=
              add_le_add (ha Y hY) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ M_a + ∑ i : Fin m, (|φ i.castSucc 0| + L) := by
              refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
              rw [abs_mul, rademacherSign_abs, one_mul]
              have hl := hLip i.castSucc (Y (u i.castSucc)) 0
              rw [sub_zero] at hl
              have h1 : |φ i.castSucc (Y (u i.castSucc))| ≤ |φ i.castSucc 0| + L * |Y (u i.castSucc)| := by
                have := abs_sub_abs_le_abs_sub (φ i.castSucc (Y (u i.castSucc))) (φ i.castSucc 0)
                linarith
              have h2 : L * |Y (u i.castSucc)| ≤ L := by
                simpa using mul_le_mul_of_nonneg_left (hY1 Y hY (u i.castSucc)) hL
              linarith
      have h1 := ledoux_talagrand_one_step K hK (u (Fin.last m)) a' ha'
        (φ (Fin.last m)) hL (hLip (Fin.last m)) (fun Y hY => hY1 Y hY (u (Fin.last m)))
      have heq1 : { v : ℝ | ∃ Y ∈ K, v = a Y + ∑ i : Fin (m + 1),
            rademacherSign (Fin.snoc (α := fun _ => Bool) ξ' true i) * φ i (Y (u i)) } =
          { v : ℝ | ∃ Y ∈ K, v = a' Y + φ (Fin.last m) (Y (u (Fin.last m))) } := by
        ext v; refine exists_congr fun Y => and_congr_right fun _ => ?_
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, rademacherSign, ↓reduceIte, one_mul, a']
        constructor <;> intro h <;> linarith
      have heq2 : { v : ℝ | ∃ Y ∈ K, v = a Y + ∑ i : Fin (m + 1),
            rademacherSign (Fin.snoc (α := fun _ => Bool) ξ' false i) * φ i (Y (u i)) } =
          { v : ℝ | ∃ Y ∈ K, v = a' Y - φ (Fin.last m) (Y (u (Fin.last m))) } := by
        ext v; refine exists_congr fun Y => and_congr_right fun _ => ?_
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, rademacherSign, Bool.false_eq_true, ↓reduceIte,
          neg_one_mul, a']
        constructor <;> intro h <;> linarith
      have heq3 : { v : ℝ | ∃ Y ∈ K, v = a' Y + L * Y (u (Fin.last m)) } =
          { v : ℝ | ∃ Y ∈ K, v = (a Y + L * Y (u (Fin.last m))) +
              ∑ i : Fin m, rademacherSign (ξ' i) * φ i.castSucc (Y (u i.castSucc)) } := by
        ext v; refine exists_congr fun Y => and_congr_right fun _ => ?_
        dsimp only [a']; constructor <;> intro h <;> linarith
      have heq4 : { v : ℝ | ∃ Y ∈ K, v = a' Y - L * Y (u (Fin.last m)) } =
          { v : ℝ | ∃ Y ∈ K, v = (a Y - L * Y (u (Fin.last m))) +
              ∑ i : Fin m, rademacherSign (ξ' i) * φ i.castSucc (Y (u i.castSucc)) } := by
        ext v; refine exists_congr fun Y => and_congr_right fun _ => ?_
        dsimp only [a']; constructor <;> intro h <;> linarith
      rw [heq1, heq2, ← heq3, ← heq4]
      exact h1
    -- Step 2: apply IH on the first `m` coordinates for both `+L Y_{u_m}` and `-L Y_{u_m}`
    have ha_plus : ∀ Y ∈ K, |a Y + L * Y (u (Fin.last m))| ≤ M_a + L := fun Y hY => by
      calc |a Y + L * Y (u (Fin.last m))|
          ≤ |a Y| + |L * Y (u (Fin.last m))| := abs_add_le _ _
        _ = |a Y| + L * |Y (u (Fin.last m))| := by rw [abs_mul, abs_of_nonneg hL]
        _ ≤ M_a + L * 1 := add_le_add (ha Y hY) (mul_le_mul_of_nonneg_left (hY1 Y hY _) hL)
        _ = M_a + L := by ring
    have ha_minus : ∀ Y ∈ K, |a Y - L * Y (u (Fin.last m))| ≤ M_a + L := fun Y hY => by
      calc |a Y - L * Y (u (Fin.last m))|
          ≤ |a Y| + |L * Y (u (Fin.last m))| := abs_sub _ _
        _ = |a Y| + L * |Y (u (Fin.last m))| := by rw [abs_mul, abs_of_nonneg hL]
        _ ≤ M_a + L * 1 := add_le_add (ha Y hY) (mul_le_mul_of_nonneg_left (hY1 Y hY _) hL)
        _ = M_a + L := by ring
    have hih_plus := rademacher_contraction_sup_aux K hK hY1 hL m
      (fun i => u i.castSucc) (fun i => φ i.castSucc) (fun i => hLip i.castSucc)
      (fun Y => a Y + L * Y (u (Fin.last m))) ha_plus
    have hih_minus := rademacher_contraction_sup_aux K hK hY1 hL m
      (fun i => u i.castSucc) (fun i => φ i.castSucc) (fun i => hLip i.castSucc)
      (fun Y => a Y - L * Y (u (Fin.last m))) ha_minus
    rw [hsplit, hsplit]
    have hpow : (1 / (2 : ℝ) ^ (m + 1)) = (1 / 2) * (1 / (2 : ℝ) ^ m) := by rw [pow_succ]; ring
    rw [hpow, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      (1 / (2 : ℝ) ^ m) * ∑ ξ' : Fin m → Bool, _
        ≤ (1 / (2 : ℝ) ^ m) * ∑ ξ' : Fin m → Bool,
            (sSup { v : ℝ | ∃ Y ∈ K, v = (a Y + L * Y (u (Fin.last m))) +
                ∑ i : Fin m, rademacherSign (ξ' i) * φ i.castSucc (Y (u i.castSucc)) } +
             sSup { v : ℝ | ∃ Y ∈ K, v = (a Y - L * Y (u (Fin.last m))) +
                ∑ i : Fin m, rademacherSign (ξ' i) * φ i.castSucc (Y (u i.castSucc)) }) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ' _ => hpeel ξ') (by positivity)
      _ = (1 / (2 : ℝ) ^ m) * (∑ ξ' : Fin m → Bool,
            sSup { v : ℝ | ∃ Y ∈ K, v = (a Y + L * Y (u (Fin.last m))) +
              ∑ i : Fin m, rademacherSign (ξ' i) * φ i.castSucc (Y (u i.castSucc)) }) +
          (1 / (2 : ℝ) ^ m) * (∑ ξ' : Fin m → Bool,
            sSup { v : ℝ | ∃ Y ∈ K, v = (a Y - L * Y (u (Fin.last m))) +
              ∑ i : Fin m, rademacherSign (ξ' i) * φ i.castSucc (Y (u i.castSucc)) }) := by
          rw [Finset.sum_add_distrib, mul_add]
      _ ≤ (1 / (2 : ℝ) ^ m) * (∑ ξ' : Fin m → Bool,
            sSup { v : ℝ | ∃ Y ∈ K, v = (a Y + L * Y (u (Fin.last m))) +
              ∑ i : Fin m, rademacherSign (ξ' i) * (L * Y (u i.castSucc)) }) +
          (1 / (2 : ℝ) ^ m) * (∑ ξ' : Fin m → Bool,
            sSup { v : ℝ | ∃ Y ∈ K, v = (a Y - L * Y (u (Fin.last m))) +
              ∑ i : Fin m, rademacherSign (ξ' i) * (L * Y (u i.castSucc)) }) :=
          add_le_add hih_plus hih_minus
      _ = (1 / (2 : ℝ) ^ m) * ∑ ξ' : Fin m → Bool,
            (sSup { v : ℝ | ∃ Y ∈ K, v = a Y + ∑ i : Fin (m + 1),
                rademacherSign (Fin.snoc (α := fun _ => Bool) ξ' true i) * (L * Y (u i)) } +
             sSup { v : ℝ | ∃ Y ∈ K, v = a Y + ∑ i : Fin (m + 1),
                rademacherSign (Fin.snoc (α := fun _ => Bool) ξ' false i) * (L * Y (u i)) }) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun ξ' _ => ?_
          congr 1
          · congr 1; ext v; refine exists_congr fun Y => and_congr_right fun _ => ?_
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, rademacherSign, ↓reduceIte, one_mul]
            constructor <;> intro h <;> linarith
          · congr 1; ext v; refine exists_congr fun Y => and_congr_right fun _ => ?_
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, rademacherSign, Bool.false_eq_true,
              ↓reduceIte, neg_one_mul]
            constructor <;> intro h <;> linarith

/-- One-sided uniform generalization gap on `InKSoS d (2*r+1) (2*r)` for empirical sample `u`
against query distribution `W`. -/
noncomputable def genGap {n d r S : ℕ} (D : Fin n → (Fin d → Bool)) (α : ℝ)
    (W : PMF (ScopeSet d (2 * r + 1))) (u : Fin S → ScopeSet d (2 * r + 1)) : ℝ :=
  sSup { v : ℝ | ∃ Y : ScopeSet d (2 * r + 1) → ℝ, InKSoS d (2 * r + 1) (2 * r) Y ∧
    v = (∑ U : ScopeSet d (2 * r + 1), (W U).toReal * rampLoss α (Y U) (empiricalParity D U)) -
        (1 / (S : ℝ)) * ∑ i : Fin S, rampLoss α (Y (u i)) (empiricalParity D (u i)) }

lemma genGap_bddAbove {n d r S : ℕ} (hS : 1 ≤ S) (D : Fin n → (Fin d → Bool)) {α : ℝ} (hα : 0 < α)
    (W : PMF (ScopeSet d (2 * r + 1))) (u : Fin S → ScopeSet d (2 * r + 1)) :
    BddAbove { v : ℝ | ∃ Y : ScopeSet d (2 * r + 1) → ℝ, InKSoS d (2 * r + 1) (2 * r) Y ∧
      v = (∑ U : ScopeSet d (2 * r + 1), (W U).toReal * rampLoss α (Y U) (empiricalParity D U)) -
          (1 / (S : ℝ)) * ∑ i : Fin S, rampLoss α (Y (u i)) (empiricalParity D (u i)) } := by
  refine ⟨1, ?_⟩
  rintro _ ⟨Y, _, rfl⟩
  have h1 : ∑ U : ScopeSet d (2 * r + 1), (W U).toReal * rampLoss α (Y U) (empiricalParity D U) ≤ 1 := by
    calc _ ≤ ∑ U : ScopeSet d (2 * r + 1), (W U).toReal * 1 :=
          Finset.sum_le_sum fun U _ =>
            mul_le_mul_of_nonneg_left (rampLoss_bounds hα (Y U) _).2.1 ENNReal.toReal_nonneg
      _ = 1 := by simp_rw [mul_one]; exact sum_pmf_toReal_eq_one W
  have h2 : 0 ≤ (1 / (S : ℝ)) * ∑ i : Fin S, rampLoss α (Y (u i)) (empiricalParity D (u i)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (rampLoss_bounds hα (Y (u i)) _).1)
  linarith

/-- Empirical average equals weighted sum against `scopeWeight u`. -/
lemma avg_eq_sum_scopeWeight {d r S : ℕ} (u : Fin S → ScopeSet d (2 * r + 1))
    (f : ScopeSet d (2 * r + 1) → ℝ) :
    (1 / (S : ℝ)) * ∑ i : Fin S, f (u i) =
      ∑ U : ScopeSet d (2 * r + 1), scopeWeight u U * f U := by
  unfold scopeWeight
  rw [one_div, inv_mul_eq_div]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin S)))
    (t := (Finset.univ : Finset (ScopeSet d (2 * r + 1))))
    (g := u) (f := fun i => f (u i)) (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin S => u i = U), f (u i) =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin S => u i = U), f U :=
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

/-- **Self-Contained Symmetrization + Contraction + Theorem 1 Expectation Bound for `genGap`**:
`𝔼_u[genGap D α W u] ≤ (8 √(π/2) / α) * (boostW d r / √S)`. -/
theorem genGap_expectation_bound {n d r S : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hS : 1 ≤ S)
    (D : Fin n → (Fin d → Bool)) {α : ℝ} (hα : 0 < α)
    (W : PMF (ScopeSet d (2 * r + 1)))
    (hG : GrothendieckBound) (hTropp : TroppMGS) :
    ∫ u : Fin S → ScopeSet d (2 * r + 1), genGap D α W u
        ∂(Measure.pi fun _ : Fin S => W.toMeasure) ≤
      (8 * Real.sqrt (Real.pi / 2) * boostW d r) / (α * Real.sqrt (S : ℝ)) := by
  let Q := ScopeSet d (2 * r + 1)
  let K : Set (Q → ℝ) := { Y | InKSoS d (2 * r + 1) (2 * r) Y }
  have hK_ne : K.Nonempty := ⟨0, inKSoS_zero d (2 * r + 1) (2 * r)⟩
  let φ : Q → ℝ → ℝ := fun U z => rampLoss α z (empiricalParity D U)
  let p : (Fin S → Q) → ℝ := fun u => ∏ i : Fin S, (W (u i)).toReal
  have hp_nn : ∀ u, 0 ≤ p u := fun u => Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hp_sum : ∑ u : Fin S → Q, p u = 1 := sum_pi_pmf_weights W S
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Express `𝔼_W[φ_U(Y_U)]` as the expectation of `(1/S) ∑_i φ_{u'_i}(Y_{u'_i})` over ghost sample `u'`
  have hghost : ∀ Y : Q → ℝ,
      ∑ U : Q, (W U).toReal * φ U (Y U) =
        ∑ u' : Fin S → Q, p u' * ((1 / (S : ℝ)) * ∑ i : Fin S, φ (u' i) (Y (u' i))) := by
    intro Y
    have hcoord : ∀ i : Fin S,
        ∑ u' : Fin S → Q, p u' * φ (u' i) (Y (u' i)) = ∑ U : Q, (W U).toReal * φ U (Y U) := by
      intro i
      -- Factor out coordinate `i` via `MeasurableEquiv.piFinSuccAbove` (or `Equiv.piFinSuccAbove`)
      let f : Fin S → Q → ℝ := fun j q =>
        if j = i then (W q).toReal * φ q (Y q) else (W q).toReal
      have hprod_eq : ∀ u' : Fin S → Q, p u' * φ (u' i) (Y (u' i)) = ∏ j : Fin S, f j (u' j) := by
        intro u'
        dsimp only [p]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hrest : ∏ j ∈ Finset.univ.erase i, f j (u' j) =
            ∏ j ∈ Finset.univ.erase i, (W (u' j)).toReal :=
          Finset.prod_congr rfl fun j hj => by simp [f, (Finset.mem_erase.mp hj).1]
        rw [hrest]; simp only [f, ↓reduceIte]; ring
      simp_rw [hprod_eq]
      rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hones : ∏ j ∈ Finset.univ.erase i, ∑ q : Q, f j q = 1 :=
        Finset.prod_eq_one fun j hj => by
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [f, hne, sum_pmf_toReal_eq_one]
      rw [hones, mul_one]
      simp [f]
    symm
    calc
      ∑ u' : Fin S → Q, p u' * ((1 / (S : ℝ)) * ∑ i : Fin S, φ (u' i) (Y (u' i)))
        = ∑ u' : Fin S → Q, ∑ i : Fin S, (1 / (S : ℝ)) * (p u' * φ (u' i) (Y (u' i))) := by
            refine Finset.sum_congr rfl fun u' _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin S, ∑ u' : Fin S → Q, (1 / (S : ℝ)) * (p u' * φ (u' i) (Y (u' i))) :=
            Finset.sum_comm
      _ = (1 / (S : ℝ)) * ∑ i : Fin S, ∑ u' : Fin S → Q, p u' * φ (u' i) (Y (u' i)) := by
            simp_rw [← Finset.mul_sum]
      _ = (1 / (S : ℝ)) * ∑ _i : Fin S, ∑ U : Q, (W U).toReal * φ U (Y U) := by
            simp_rw [hcoord]
      _ = ∑ U : Q, (W U).toReal * φ U (Y U) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hS_pos.ne']
  -- Symmetrization Step 1: pull ghost average outside `sSup`
  let Dsup : (Fin S → Q) → (Fin S → Q) → (Fin S → Bool) → ℝ := fun u u' ξ =>
    sSup { v : ℝ | ∃ Y ∈ K,
      v = (1 / (S : ℝ)) * ∑ i : Fin S,
        rademacherSign (ξ i) * (φ (u' i) (Y (u' i)) - φ (u i) (Y (u i))) }
  have hDsup_bdd : ∀ (u u' : Fin S → Q) (ξ : Fin S → Bool), BddAbove { v : ℝ | ∃ Y ∈ K,
      v = (1 / (S : ℝ)) * ∑ i : Fin S,
        rademacherSign (ξ i) * (φ (u' i) (Y (u' i)) - φ (u i) (Y (u i))) } := fun u u' ξ =>
    ⟨1, by
      rintro _ ⟨Y, _, rfl⟩
      have hsum : ∑ i : Fin S, rademacherSign (ξ i) * (φ (u' i) (Y (u' i)) - φ (u i) (Y (u i))) ≤
          (S : ℝ) := by
        calc _ ≤ ∑ _i : Fin S, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
              have hb1 := rampLoss_bounds hα (Y (u' i)) (empiricalParity D (u' i))
              have hb2 := rampLoss_bounds hα (Y (u i)) (empiricalParity D (u i))
              have habs : |φ (u' i) (Y (u' i)) - φ (u i) (Y (u i))| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith [hb1.1, hb1.2.1, hb2.1, hb2.2.1]
              calc rademacherSign (ξ i) * (φ (u' i) (Y (u' i)) - φ (u i) (Y (u i)))
                  ≤ |rademacherSign (ξ i) * (φ (u' i) (Y (u' i)) - φ (u i) (Y (u i)))| := le_abs_self _
                _ = |rademacherSign (ξ i)| * |φ (u' i) (Y (u' i)) - φ (u i) (Y (u i))| := abs_mul _ _
                _ = |φ (u' i) (Y (u' i)) - φ (u i) (Y (u i))| := by rw [rademacherSign_abs, one_mul]
                _ ≤ 1 := habs
          _ = (S : ℝ) := by simp
      calc (1 / (S : ℝ)) * _ ≤ (1 / (S : ℝ)) * (S : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := by field_simp [hS_pos.ne']⟩
  have hsym1 : ∀ u : Fin S → Q,
      genGap D α W u ≤ ∑ u' : Fin S → Q, p u' * Dsup u u' (fun _ => true) := by
    intro u
    unfold genGap
    refine csSup_le ⟨_, 0, inKSoS_zero d (2 * r + 1) (2 * r), rfl⟩ ?_
    rintro _ ⟨Y, hY, rfl⟩
    have hrew : (∑ U : Q, (W U).toReal * φ U (Y U)) -
          (1 / (S : ℝ)) * ∑ i : Fin S, φ (u i) (Y (u i)) =
        ∑ u' : Fin S → Q, p u' * ((1 / (S : ℝ)) * ∑ i : Fin S,
          rademacherSign true * (φ (u' i) (Y (u' i)) - φ (u i) (Y (u i)))) := by
      rw [hghost Y]
      have h2 : (1 / (S : ℝ)) * ∑ i : Fin S, φ (u i) (Y (u i)) =
          ∑ u' : Fin S → Q, p u' * ((1 / (S : ℝ)) * ∑ i : Fin S, φ (u i) (Y (u i))) := by
        rw [← Finset.sum_mul, hp_sum, one_mul]
      conv_lhs => rhs; rw [h2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u' _ => ?_
      simp only [rademacherSign, ↓reduceIte, one_mul, Finset.sum_sub_distrib]
      ring
    change (∑ U : Q, (W U).toReal * φ U (Y U)) -
        (1 / (S : ℝ)) * ∑ i : Fin S, φ (u i) (Y (u i)) ≤ _
    rw [hrew]
    refine Finset.sum_le_sum fun u' _ => mul_le_mul_of_nonneg_left ?_ (hp_nn u')
    exact le_csSup (hDsup_bdd u u' (fun _ => true)) ⟨Y, hY, rfl⟩
  -- Symmetrization Step 2: invariance under sign-swapping `(u_i, u'_i)` for every `ξ : Fin S → Bool`
  have hswap_eq : ∀ ξ : Fin S → Bool,
      ∑ u : Fin S → Q, ∑ u' : Fin S → Q, p u * p u' * Dsup u u' (fun _ => true) =
      ∑ u : Fin S → Q, ∑ u' : Fin S → Q, p u * p u' * Dsup u u' ξ := by
    intro ξ
    let sw : (Fin S → Q) × (Fin S → Q) → (Fin S → Q) × (Fin S → Q) := fun q =>
      (fun i => if ξ i then q.1 i else q.2 i, fun i => if ξ i then q.2 i else q.1 i)
    have hinv : Function.Involutive sw := by
      rintro ⟨u, u'⟩; ext i <;> dsimp [sw] <;> cases ξ i <;> simp
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv hinv.toPerm _ _ fun ⟨u, u'⟩ => ?_).symm
    dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, sw]
    have hp_sw : p (fun i => if ξ i then u i else u' i) *
        p (fun i => if ξ i then u' i else u i) = p u * p u' := by
      dsimp only [p]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by cases ξ i <;> simp [mul_comm]
    have hD_sw : Dsup (fun i => if ξ i then u i else u' i)
        (fun i => if ξ i then u' i else u i) (fun _ => true) = Dsup u u' ξ := by
      unfold Dsup
      congr 1; ext v; refine exists_congr fun Y => and_congr_right fun _ => ?_
      have hsum :
          ∑ i : Fin S,
            rademacherSign true *
              (φ (if ξ i = true then u' i else u i) (Y (if ξ i = true then u' i else u i)) -
               φ (if ξ i = true then u i else u' i) (Y (if ξ i = true then u i else u' i))) =
          ∑ i : Fin S, rademacherSign (ξ i) * (φ (u' i) (Y (u' i)) - φ (u i) (Y (u i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hξ : ξ i <;> simp [rademacherSign]
      rw [hsum]
    rw [hp_sw, hD_sw]
  -- Symmetrization Step 3: average over `ξ` and split `Dsup u u' ξ ≤ R u' ξ + R u (!ξ)`
  let Rsup : (Fin S → Q) → (Fin S → Bool) → ℝ := fun u ξ =>
    sSup { v : ℝ | ∃ Y ∈ K, v = ∑ i : Fin S, rademacherSign (ξ i) * φ (u i) (Y (u i)) }
  have hRsup_bdd : ∀ (u : Fin S → Q) (ξ : Fin S → Bool), BddAbove { v : ℝ | ∃ Y ∈ K,
      v = ∑ i : Fin S, rademacherSign (ξ i) * φ (u i) (Y (u i)) } := fun u ξ =>
    ⟨(S : ℝ), by
      rintro _ ⟨Y, _, rfl⟩
      calc _ ≤ ∑ _i : Fin S, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have hb := rampLoss_bounds hα (Y (u i)) (empiricalParity D (u i))
            calc rademacherSign (ξ i) * φ (u i) (Y (u i))
                ≤ |rademacherSign (ξ i) * φ (u i) (Y (u i))| := le_abs_self _
              _ = |φ (u i) (Y (u i))| := by rw [abs_mul, rademacherSign_abs, one_mul]
              _ = φ (u i) (Y (u i)) := abs_of_nonneg hb.1
              _ ≤ 1 := hb.2.1
        _ = (S : ℝ) := by simp⟩
  have hDsup_split : ∀ u u' ξ, Dsup u u' ξ ≤ (1 / (S : ℝ)) * (Rsup u' ξ + Rsup u (fun i => !(ξ i))) := by
    intro u u' ξ
    unfold Dsup
    refine csSup_le ⟨_, 0, inKSoS_zero d (2 * r + 1) (2 * r), rfl⟩ ?_
    rintro _ ⟨Y, hY, rfl⟩
    have hsplit : ∑ i : Fin S, rademacherSign (ξ i) * (φ (u' i) (Y (u' i)) - φ (u i) (Y (u i))) =
        (∑ i : Fin S, rademacherSign (ξ i) * φ (u' i) (Y (u' i))) +
        (∑ i : Fin S, rademacherSign (!(ξ i)) * φ (u i) (Y (u i))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [rademacherSign_not]; ring
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact add_le_add (le_csSup (hRsup_bdd u' ξ) ⟨Y, hY, rfl⟩)
      (le_csSup (hRsup_bdd u (fun i => !(ξ i))) ⟨Y, hY, rfl⟩)
  -- For every fixed `u`, apply Ledoux–Talagrand contraction + `rademacher_xorZ_expectation_bound`.
  have hrad_bound : ∀ u : Fin S → Q,
      (1 / (2 : ℝ) ^ S) * ∑ ξ : Fin S → Bool, Rsup u ξ ≤
        (4 / α) * (14 * Real.sqrt (Real.pi / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) * Real.sqrt (S : ℝ)) := by
    intro u
    have hLip_u : ∀ (i : Fin S) (x y : ℝ), |φ (u i) x - φ (u i) y| ≤ (4 / α) * |x - y| := by
      intro i x y
      -- Note `rampLoss α z μ = rampLoss α μ z` since `|z - μ| = |μ - z|`
      have hsym : ∀ z, φ (u i) z = rampLoss α (empiricalParity D (u i)) z := fun z => by
        dsimp only [φ]; unfold rampLoss; rw [abs_sub_comm]
      rw [hsym x, hsym y]
      exact rampLoss_lipschitz hα (empiricalParity D (u i)) x y
    have hcont := rademacher_contraction_sup_aux K hK_ne
      (fun Y hY q => inKSoS_abs_le_one (by omega : 2 * r + 1 ≤ 2 * (2 * r)) hY q)
      (by positivity : (0 : ℝ) ≤ 4 / α) S u (fun i => φ (u i)) hLip_u
      (fun _ => (0 : ℝ)) (M_a := 0) (fun _ _ => by simp)
    have hrhs_eq : ∀ ξ : Fin S → Bool,
        sSup { v : ℝ | ∃ Y ∈ K, v = 0 + ∑ i : Fin S, rademacherSign (ξ i) * ((4 / α) * Y (u i)) } =
          (4 / α) * xorZ u (fun i => rademacherSign (ξ i)) := by
      intro ξ
      have hne_z : { v : ℝ | ∃ Y ∈ K, v = ∑ i : Fin S, rademacherSign (ξ i) * Y (u i) }.Nonempty :=
        ⟨0, 0, inKSoS_zero d (2 * r + 1) (2 * r), by simp⟩
      have hbdd_z := xorZ_bddAbove hr u (fun i => rademacherSign (ξ i))
      have hmul_sSup : (4 / α) * xorZ u (fun i => rademacherSign (ξ i)) =
          sSup ((fun x => (4 / α) * x) '' { v : ℝ | ∃ Y ∈ K,
            v = ∑ i : Fin S, rademacherSign (ξ i) * Y (u i) }) := by
        have hc : 0 < 4 / α := by positivity
        apply le_antisymm
        · rw [← le_div_iff₀' hc]
          refine csSup_le hne_z fun x hx => ?_
          rw [le_div_iff₀' hc]
          have hbdd' : BddAbove ((fun x => (4 / α) * x) '' { v : ℝ | ∃ Y ∈ K,
              v = ∑ i : Fin S, rademacherSign (ξ i) * Y (u i) }) := by
            rcases hbdd_z with ⟨M, hM⟩
            exact ⟨(4 / α) * M, fun y ⟨x, hx, hy⟩ => hy ▸ mul_le_mul_of_nonneg_left (hM hx) hc.le⟩
          exact le_csSup hbdd' ⟨x, hx, rfl⟩
        · refine csSup_le (hne_z.image _) fun y ⟨x, hx, hy⟩ => ?_
          rw [← hy]; exact mul_le_mul_of_nonneg_left (le_csSup hbdd_z hx) hc.le
      rw [hmul_sSup]
      congr 1; ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, zero_add]
      constructor
      · rintro ⟨Y, hY, rfl⟩
        refine ⟨∑ i : Fin S, rademacherSign (ξ i) * Y (u i), ⟨Y, hY, rfl⟩, ?_⟩
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
        refine ⟨Y, hY, ?_⟩
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hlhs_eq : ∀ ξ : Fin S → Bool,
        sSup { v : ℝ | ∃ Y ∈ K, v = 0 + ∑ i : Fin S, rademacherSign (ξ i) * φ (u i) (Y (u i)) } =
          Rsup u ξ := fun ξ => by unfold Rsup; simp only [zero_add]
    simp_rw [hlhs_eq, hrhs_eq, ← Finset.mul_sum] at hcont
    have hxor := rademacher_xorZ_expectation_bound hd hr hS u hG hTropp
    rw [integral_rademacherMeasure] at hxor
    calc
      (1 / (2 : ℝ) ^ S) * ∑ ξ : Fin S → Bool, Rsup u ξ
        ≤ (1 / (2 : ℝ) ^ S) * ((4 / α) * ∑ ξ : Fin S → Bool, xorZ u (fun i => rademacherSign (ξ i))) :=
          hcont
      _ = (4 / α) * ((1 / (2 : ℝ) ^ S) * ∑ ξ : Fin S → Bool, xorZ u (fun i => rademacherSign (ξ i))) := by
          ring
      _ ≤ (4 / α) * (14 * Real.sqrt (Real.pi / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) * Real.sqrt (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hxor (by positivity)
  -- Assemble the full chain
  rw [integral_pi_pmf]
  have hnot_eq : ∀ u : Fin S → Q,
      ∑ ξ : Fin S → Bool, Rsup u (fun i => !(ξ i)) = ∑ ξ : Fin S → Bool, Rsup u ξ := by
    intro u
    let fl : (Fin S → Bool) → (Fin S → Bool) := fun ξ i => !(ξ i)
    have hinv : Function.Involutive fl := fun ξ => by funext i; simp [fl]
    exact Fintype.sum_equiv hinv.toPerm _ _ fun _ => rfl
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  calc
    ∑ u : Fin S → Q, p u * genGap D α W u
      ≤ ∑ u : Fin S → Q, p u * ∑ u' : Fin S → Q, p u' * Dsup u u' (fun _ => true) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hsym1 u) (hp_nn u)
    _ = ∑ u : Fin S → Q, ∑ u' : Fin S → Q, p u * p u' * Dsup u u' (fun _ => true) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ => by ring
    _ = (1 / (2 : ℝ) ^ S) * ∑ ξ : Fin S → Bool,
          ∑ u : Fin S → Q, ∑ u' : Fin S → Q, p u * p u' * Dsup u u' ξ := by
        have hconst : ∑ ξ : Fin S → Bool,
              ∑ u : Fin S → Q, ∑ u' : Fin S → Q, p u * p u' * Dsup u u' ξ =
            ((2 : ℝ) ^ S) *
              ∑ u : Fin S → Q, ∑ u' : Fin S → Q, p u * p u' * Dsup u u' (fun _ => true) := by
          simp_rw [← hswap_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
        rw [hconst]; field_simp [h2S_pos.ne']
    _ ≤ (1 / (2 : ℝ) ^ S) * ∑ ξ : Fin S → Bool,
          ∑ u : Fin S → Q, ∑ u' : Fin S → Q,
            p u * p u' * ((1 / (S : ℝ)) * (Rsup u' ξ + Rsup u (fun i => !(ξ i)))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ =>
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ =>
            mul_le_mul_of_nonneg_left (hDsup_split u u' ξ) (mul_nonneg (hp_nn u) (hp_nn u')))
          (by positivity)
    _ = (2 / (S : ℝ)) * ∑ u : Fin S → Q, p u * ((1 / (2 : ℝ) ^ S) * ∑ ξ : Fin S → Bool, Rsup u ξ) := by
        have hpart1 :
            ∑ ξ : Fin S → Bool, ∑ u : Fin S → Q, ∑ u' : Fin S → Q, p u * p u' * Rsup u' ξ =
            ∑ u' : Fin S → Q, p u' * ∑ ξ : Fin S → Bool, Rsup u' ξ := by
          have h1 : ∀ ξ, ∑ u : Fin S → Q, ∑ u' : Fin S → Q, p u * p u' * Rsup u' ξ =
              ∑ u' : Fin S → Q, p u' * Rsup u' ξ := fun ξ => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u' _ => ?_
            have : ∀ u, p u * p u' * Rsup u' ξ = p u * (p u' * Rsup u' ξ) := fun u => by ring
            simp_rw [this, ← Finset.sum_mul, hp_sum, one_mul]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u' _ => (Finset.mul_sum _ _ _).symm
        have hpart2 :
            ∑ ξ : Fin S → Bool, ∑ u : Fin S → Q, ∑ u' : Fin S → Q,
              p u * p u' * Rsup u (fun i => !(ξ i)) =
            ∑ u : Fin S → Q, p u * ∑ ξ : Fin S → Bool, Rsup u ξ := by
          have h1 : ∀ ξ : Fin S → Bool, ∑ u : Fin S → Q, ∑ u' : Fin S → Q, p u * p u' * Rsup u (fun i => !(ξ i)) =
              ∑ u : Fin S → Q, p u * Rsup u (fun i => !(ξ i)) := fun ξ => by
            refine Finset.sum_congr rfl fun u _ => ?_
            have : ∀ u', p u * p u' * Rsup u (fun i => !(ξ i)) =
                p u' * (p u * Rsup u (fun i => !(ξ i))) := fun u' => by ring
            simp_rw [this, ← Finset.sum_mul, hp_sum, one_mul]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, hnot_eq u]
        have hcomb :
            ∑ ξ : Fin S → Bool, ∑ u : Fin S → Q, ∑ u' : Fin S → Q,
              p u * p u' * ((1 / (S : ℝ)) * (Rsup u' ξ + Rsup u (fun i => !(ξ i)))) =
            (1 / (S : ℝ)) * (
              (∑ ξ : Fin S → Bool, ∑ u : Fin S → Q, ∑ u' : Fin S → Q, p u * p u' * Rsup u' ξ) +
              (∑ ξ : Fin S → Bool, ∑ u : Fin S → Q, ∑ u' : Fin S → Q,
                p u * p u' * Rsup u (fun i => !(ξ i)))) := by
          symm
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ => by ring
        rw [hcomb, hpart1, hpart2]
        have hpull : ∑ u : Fin S → Q, p u * ((1 / (2 : ℝ) ^ S) * ∑ ξ : Fin S → Bool, Rsup u ξ) =
            (1 / (2 : ℝ) ^ S) * ∑ u : Fin S → Q, p u * ∑ ξ : Fin S → Bool, Rsup u ξ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        rw [hpull]; ring
    _ ≤ (2 / (S : ℝ)) * ∑ u : Fin S → Q, p u *
          ((4 / α) * (14 * Real.sqrt (Real.pi / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) * Real.sqrt (S : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hrad_bound u) (hp_nn u))
          (by positivity)
    _ = (8 * Real.sqrt (Real.pi / 2) * boostW d r) / (α * Real.sqrt (S : ℝ)) := by
        rw [← Finset.sum_mul, hp_sum, one_mul]
        unfold boostW
        have hsqrtS_ne : Real.sqrt (S : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
        field_simp [hS_pos.ne', hα.ne', hsqrtS_ne]
        rw [Real.sq_sqrt hS_pos.le]
        ring

/-- **Accuracy Step 2 (Self-Contained Probabilistic Uniform Generalization Tail Bound)**
(Appendix A.3 Step 2 of `prob01_book.tex`):
for any query distribution `W`, under `S ≥ 5 · 10^5 · (W_k² / α² + ln(4 T / (β / 2)))` i.i.d.
draws from `W`, the uniform generalization gap `genGap D α W u` exceeds `1/8` with probability at
most `β' / (2 T) = β / (4 T)`. -/
theorem step2_generalization_tail {n d r S T : ℕ}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (hS : 1 ≤ S) (hT : 1 ≤ T)
    (D : Fin n → (Fin d → Bool)) (W : PMF (ScopeSet d (2 * r + 1)))
    {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hS_ge :
      5 * 10 ^ 5 * ((boostW d r) ^ 2 / α ^ 2 + Real.log (4 * (T : ℝ) / (β / 2))) ≤ (S : ℝ))
    (hG : GrothendieckBound) (hTropp : TroppMGS) :
    (Measure.pi fun _ : Fin S => W.toMeasure) { u | 1 / 8 < genGap D α W u } ≤
      ENNReal.ofReal ((β / 2) / (2 * (T : ℝ))) := by
  have : Nonempty (ScopeSet d (2 * r + 1)) :=
    ⟨⟨{⟨0, by omega⟩}, by rw [Finset.card_singleton]; omega⟩⟩
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hβ'_pos : 0 < β / 2 := by linarith
  have hlog2T_pos : 0 < Real.log (2 * (T : ℝ) / (β / 2)) := by
    apply Real.log_pos; rw [one_lt_div hβ'_pos]; linarith
  have hlog4T_ge : Real.log (2 * (T : ℝ) / (β / 2)) ≤ Real.log (4 * (T : ℝ) / (β / 2)) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hβ'_pos.le)
  have hW_pos : 0 < boostW d r := lt_trans (by norm_num) (boostW_gt_38 hd hr)
  -- Bounded differences of `genGap`: replacing one coordinate shifts by at most `1 / S`
  have hdiff : ∀ (u : Fin S → ScopeSet d (2 * r + 1)) (j : Fin S) (q : ScopeSet d (2 * r + 1)),
      |genGap D α W u - genGap D α W (Function.update u j q)| ≤ 1 / (S : ℝ) := by
    intro u j q
    have hdir : ∀ a b : Fin S → ScopeSet d (2 * r + 1),
        (∀ i ≠ j, a i = b i) → genGap D α W a - genGap D α W b ≤ 1 / (S : ℝ) := by
      intro a b hab
      have hle : genGap D α W a ≤ genGap D α W b + 1 / (S : ℝ) := by
        refine csSup_le ⟨_, 0, inKSoS_zero d (2 * r + 1) (2 * r), rfl⟩ ?_
        rintro _ ⟨Y, hY, rfl⟩
        have hb_le :
            (∑ U, (W U).toReal * rampLoss α (Y U) (empiricalParity D U)) -
              (1 / (S : ℝ)) * ∑ i : Fin S, rampLoss α (Y (b i)) (empiricalParity D (b i)) ≤
            genGap D α W b :=
          le_csSup (genGap_bddAbove hS D hα W b) ⟨Y, hY, rfl⟩
        have hsum_diff :
            (∑ i : Fin S, rampLoss α (Y (b i)) (empiricalParity D (b i))) -
            (∑ i : Fin S, rampLoss α (Y (a i)) (empiricalParity D (a i))) ≤ 1 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · have hb1 := rampLoss_bounds hα (Y (b j)) (empiricalParity D (b j))
            have hb2 := rampLoss_bounds hα (Y (a j)) (empiricalParity D (a j))
            linarith [hb1.2.1, hb2.1]
          · intro i _ hij; rw [hab i hij, sub_self]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hmul := mul_le_mul_of_nonneg_left hsum_diff (by positivity : 0 ≤ 1 / (S : ℝ))
        linarith
      linarith
    rw [abs_le]
    constructor
    · have := hdir (Function.update u j q) u (fun i hij => Function.update_of_ne hij _ _)
      linarith
    · exact hdir u (Function.update u j q) (fun i hij => (Function.update_of_ne hij _ _).symm)
  -- Bound the mean `𝔼[genGap] < 1/16`
  have hmean_lt :
      ∫ u : Fin S → ScopeSet d (2 * r + 1), genGap D α W u
          ∂(Measure.pi fun _ : Fin S => W.toMeasure) ≤ 1 / 16 := by
    have hmean := genGap_expectation_bound hd hr hS D hα W hG hTropp
    have hpi_lt : Real.sqrt (Real.pi / 2) < 2 := by
      have hsq : Real.pi / 2 < 2 ^ 2 := by linarith [Real.pi_le_four]
      have := Real.sqrt_lt_sqrt (by positivity) hsq
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
    have hS_W : 5 * 10 ^ 5 * ((boostW d r) ^ 2 / α ^ 2) ≤ (S : ℝ) := by
      have hlog4_nn : 0 ≤ Real.log (4 * (T : ℝ) / (β / 2)) := le_trans hlog2T_pos.le hlog4T_ge
      nlinarith
    have hsqrtS : 700 * (boostW d r / α) ≤ Real.sqrt (S : ℝ) := by
      have hsq : (700 * (boostW d r / α)) ^ 2 ≤ (S : ℝ) := by
        have h1 : (700 : ℝ) ^ 2 ≤ 5 * 10 ^ 5 := by norm_num
        have h2 : (700 * (boostW d r / α)) ^ 2 = 700 ^ 2 * ((boostW d r) ^ 2 / α ^ 2) := by ring
        rw [h2]
        nlinarith [div_nonneg (sq_nonneg (boostW d r)) (sq_nonneg α)]
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    have hfrac : (8 * Real.sqrt (Real.pi / 2) * boostW d r) / (α * Real.sqrt (S : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 8 * Real.sqrt (Real.pi / 2) * boostW d r ≤ 16 * boostW d r := by nlinarith
      have h2 : 700 * boostW d r ≤ α * Real.sqrt (S : ℝ) := by
        have := mul_le_mul_of_nonneg_left hsqrtS hα.le
        have hsimp : α * (700 * (boostW d r / α)) = 700 * boostW d r := by field_simp [hα.ne']
        linarith
      nlinarith
    exact hmean.trans hfrac
  -- Deviation `s = √(ln(2 T / (β / 2)) / (2 S)) < 1 / 16`
  set s : ℝ := Real.sqrt (Real.log (2 * (T : ℝ) / (β / 2)) / (2 * (S : ℝ)))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_lt : s < 1 / 16 := by
    have hS_log : 5 * 10 ^ 5 * Real.log (2 * (T : ℝ) / (β / 2)) ≤ (S : ℝ) := by
      have hW2_nn : 0 ≤ (boostW d r) ^ 2 / α ^ 2 := by positivity
      nlinarith
    have hquot : Real.log (2 * (T : ℝ) / (β / 2)) / (2 * (S : ℝ)) < (1 / 16 : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have := Real.sqrt_lt_sqrt (by positivity) hquot
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 16)] at this
  -- Apply `mcdiarmid_pmf_pi`
  have hmcd := mcdiarmid_pmf_pi W hS (genGap D α W) (c := 1 / (S : ℝ)) (by positivity) hdiff hs_nn
  have hexp_eq : Real.exp (-2 * s ^ 2 / ((S : ℝ) * (1 / (S : ℝ)) ^ 2)) = (β / 2) / (2 * (T : ℝ)) := by
    dsimp only [s]
    rw [Real.sq_sqrt (by positivity)]
    have hsimpl : -2 * (Real.log (2 * (T : ℝ) / (β / 2)) / (2 * (S : ℝ))) /
        ((S : ℝ) * (1 / (S : ℝ)) ^ 2) = Real.log ((β / 2) / (2 * (T : ℝ))) := by
      have h1 : -2 * (Real.log (2 * (T : ℝ) / (β / 2)) / (2 * (S : ℝ))) /
          ((S : ℝ) * (1 / (S : ℝ)) ^ 2) = -Real.log (2 * (T : ℝ) / (β / 2)) := by
        field_simp [hS_pos.ne']
      rw [h1, ← Real.log_inv, inv_div]
    rw [hsimpl, Real.exp_log (by positivity)]
  rw [hexp_eq] at hmcd
  let μS := Measure.pi fun _ : Fin S => W.toMeasure
  have hsub : { u : Fin S → ScopeSet d (2 * r + 1) | 1 / 8 < genGap D α W u } ⊆
      { u : Fin S → ScopeSet d (2 * r + 1) | genGap D α W u - ∫ u', genGap D α W u' ∂μS ≥ s } := by
    intro u hu
    simp only [Set.mem_ofPred_eq, ge_iff_le] at hu ⊢
    linarith [hmean_lt, hs_lt]
  have hreal_le : μS.real { u | 1 / 8 < genGap D α W u } ≤ (β / 2) / (2 * (T : ℝ)) :=
    (measureReal_mono hsub).trans hmcd
  rw [← ENNReal.ofReal_toReal (measure_ne_top μS _)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-! ##### 6.5c Step 3: `adaptivePi` Union Bound and End-to-End `(1 - β)` Accuracy of `boostingMech` -/

/-- **Union bound over `T` adaptive rounds (`DPTheory.adaptivePi`)**:
if in every round `j < T` and for every prior transcript `hist : Fin j → β`, the round kernel `κ j`
fails with probability at most `p`, then the probability that any round `j : Fin T` fails is at
most `T * p`. -/
lemma adaptivePi_union_bound {β : Type*} [MeasurableSpace β]
    (κ : ∀ j : ℕ, Kernel (Fin j → β) β) [∀ j, IsMarkovKernel (κ j)]
    (Bad : ∀ j : ℕ, (Fin j → β) → β → Prop)
    (hBad_meas : ∀ j, MeasurableSet { q : (Fin j → β) × β | Bad j q.1 q.2 })
    (p : ℝ≥0∞) :
    ∀ T : ℕ,
      (∀ j : ℕ, j < T → ∀ hist : Fin j → β, κ j hist { y | Bad j hist y } ≤ p) →
      (DPTheory.adaptivePi (fun j (_ : Unit) => κ j) T ())
        { tr : Fin T → β | ∃ j : Fin T,
          Bad j.1 (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 j.2⟩) (tr j) } ≤
        (T : ℝ≥0∞) * p
  | 0, _ => by
    have hempty : { tr : Fin 0 → β | ∃ j : Fin 0,
        Bad j.1 (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 j.2⟩) (tr j) } = ∅ := by
      ext tr; simp
    rw [hempty, measure_empty]
    simp
  | T + 1, hbound => by
    let μT : Measure (Fin T → β) := DPTheory.adaptivePi (fun j (_ : Unit) => κ j) T ()
    let E_all : Set (Fin (T + 1) → β) :=
      { tr | ∃ j : Fin (T + 1), Bad j.1 (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 j.2⟩) (tr j) }
    let E_prev : Set (Fin (T + 1) → β) :=
      { tr | ∃ j : Fin T, Bad j.1 (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 (Nat.lt_succ_of_lt j.2)⟩)
          (tr j.castSucc) }
    let E_last : Set (Fin (T + 1) → β) :=
      { tr | Bad T (Fin.init tr) (tr (Fin.last T)) }
    have hE_sub : E_all ⊆ E_prev ∪ E_last := by
      intro tr ⟨j, hj⟩
      refine Fin.lastCases ?_ ?_ j hj
      · intro hlast; exact Or.inr hlast
      · intro j' hj'; exact Or.inl ⟨j', hj'⟩
    have hE_prev_meas : MeasurableSet E_prev := by
      have hunion : E_prev = ⋃ j : Fin T,
          (fun tr : Fin (T + 1) → β =>
            (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 (Nat.lt_succ_of_lt j.2)⟩, tr j.castSucc)) ⁻¹'
          { q : (Fin j.1 → β) × β | Bad j.1 q.1 q.2 } := by
        ext tr; simp [E_prev]
      rw [hunion]
      refine MeasurableSet.iUnion fun j => ?_
      have hm : Measurable (fun tr : Fin (T + 1) → β =>
          (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 (Nat.lt_succ_of_lt j.2)⟩, tr j.castSucc)) :=
        (measurable_pi_iff.mpr fun s => measurable_pi_apply _).prodMk (measurable_pi_apply _)
      exact hm (hBad_meas j.1)
    have hE_last_meas : MeasurableSet E_last := by
      have hm : Measurable (fun tr : Fin (T + 1) → β => (Fin.init tr, tr (Fin.last T))) :=
        (measurable_pi_iff.mpr fun s => measurable_pi_apply s.castSucc).prodMk
          (measurable_pi_apply (Fin.last T))
      exact hm (hBad_meas T)
    have hET_meas : MeasurableSet { tr : Fin T → β | ∃ j : Fin T,
        Bad j.1 (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 j.2⟩) (tr j) } := by
      have hunion : { tr : Fin T → β | ∃ j : Fin T,
          Bad j.1 (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 j.2⟩) (tr j) } =
        ⋃ j : Fin T,
          (fun tr : Fin T → β =>
            (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 j.2⟩, tr j)) ⁻¹'
          { q : (Fin j.1 → β) × β | Bad j.1 q.1 q.2 } := by
        ext tr; simp
      rw [hunion]
      refine MeasurableSet.iUnion fun j => ?_
      have hm : Measurable (fun tr : Fin T → β =>
          (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 j.2⟩, tr j)) :=
        (measurable_pi_iff.mpr fun s => measurable_pi_apply _).prodMk (measurable_pi_apply _)
      exact hm (hBad_meas j.1)
    have hpre_prev : (fun q : (Fin T → β) × β => Fin.snoc (α := fun _ => β) q.1 q.2) ⁻¹' E_prev =
        { tr : Fin T → β | ∃ j : Fin T,
          Bad j.1 (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 j.2⟩) (tr j) } ×ˢ Set.univ := by
      ext ⟨h, y⟩
      simp only [Set.mem_preimage, E_prev, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
      refine exists_congr fun j => ?_
      have h1 : (fun s : Fin j.1 => Fin.snoc (α := fun _ => β) h y
          ⟨s.1, lt_trans s.2 (Nat.lt_succ_of_lt j.2)⟩) =
          (fun s : Fin j.1 => h ⟨s.1, lt_trans s.2 j.2⟩) := by
        funext s
        change Fin.snoc (α := fun _ => β) h y (⟨s.1, lt_trans s.2 j.2⟩ : Fin T).castSucc = _
        rw [Fin.snoc_castSucc]
      rw [h1, Fin.snoc_castSucc]
    have hpre_last : (fun q : (Fin T → β) × β => Fin.snoc (α := fun _ => β) q.1 q.2) ⁻¹' E_last =
        { q : (Fin T → β) × β | Bad T q.1 q.2 } := by
      ext ⟨h, y⟩
      simp only [Set.mem_preimage, E_last, Set.mem_ofPred_eq]
      have hinit : Fin.init (Fin.snoc (α := fun _ => β) h y) = h := by
        funext s; simp [Fin.init, Fin.snoc_castSucc]
      rw [hinit, Fin.snoc_last]
    have hμ_prev : (DPTheory.adaptivePi (fun j (_ : Unit) => κ j) (T + 1) ()) E_prev ≤
        (T : ℝ≥0∞) * p := by
      simp only [DPTheory.adaptivePi]
      rw [Measure.map_apply DPTheory.measurable_finSnoc hE_prev_meas, hpre_prev,
          Measure.compProd_apply_prod hET_meas MeasurableSet.univ]
      simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact adaptivePi_union_bound κ Bad hBad_meas p T
        (fun j hj => hbound j (Nat.lt_succ_of_lt hj))
    have hμ_last : (DPTheory.adaptivePi (fun j (_ : Unit) => κ j) (T + 1) ()) E_last ≤ p := by
      simp only [DPTheory.adaptivePi]
      rw [Measure.map_apply DPTheory.measurable_finSnoc hE_last_meas, hpre_last,
          Measure.compProd_apply (hBad_meas T)]
      calc
        ∫⁻ hist, κ T hist (Prod.mk hist ⁻¹' { q : (Fin T → β) × β | Bad T q.1 q.2 }) ∂μT
          ≤ ∫⁻ _hist, p ∂μT := lintegral_mono fun hist => hbound T (Nat.lt_succ_self T) hist
        _ = p := by simp [μT]
    calc
      (DPTheory.adaptivePi (fun j (_ : Unit) => κ j) (T + 1) ()) E_all
        ≤ (DPTheory.adaptivePi (fun j (_ : Unit) => κ j) (T + 1) ()) (E_prev ∪ E_last) :=
            measure_mono hE_sub
      _ ≤ (DPTheory.adaptivePi (fun j (_ : Unit) => κ j) (T + 1) ()) E_prev +
          (DPTheory.adaptivePi (fun j (_ : Unit) => κ j) (T + 1) ()) E_last :=
            measure_union_le E_prev E_last
      _ ≤ (T : ℝ≥0∞) * p + p := add_le_add hμ_prev hμ_last
      _ = ((T + 1 : ℕ) : ℝ≥0∞) * p := by push_cast; ring

/-- Exact exponential-weights formula for `roundQueryPMF` at any round `t < T`. -/
lemma roundQueryPMF_toReal_eq {n d r S T t : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hT : 1 ≤ T) (ht : t < T) {α : ℝ} (hα : 0 < α)
    (hist : Fin t → RoundOut d r S) (D : Fin n → (Fin d → Bool))
    (U : ScopeSet d (2 * r + 1)) :
    (roundQueryPMF hd hr T α hα hist D U).toReal =
      Real.exp ((1 / 2 : ℝ) * ∑ s : Fin t,
          rampLoss α (sosProj α hα (hist s).1 (hist s).2 U) (empiricalParity D U)) /
      ∑ U' : ScopeSet d (2 * r + 1),
        Real.exp ((1 / 2 : ℝ) * ∑ s : Fin t,
          rampLoss α (sosProj α hα (hist s).1 (hist s).2 U') (empiricalParity D U')) := by
  have : Nonempty (ScopeSet d (2 * r + 1)) :=
    ⟨⟨{⟨0, by omega⟩}, by rw [Finset.card_singleton]; omega⟩⟩
  have hΔ_pos : 0 < 8 * (T : ℝ) / (α * (n : ℝ)) := by
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hcoef : (8 * (T : ℝ) / (α * (n : ℝ))) / (2 * (8 * (T : ℝ) / (α * (n : ℝ)))) = 1 / 2 := by
    field_simp [hΔ_pos.ne']
  have hfilt_eq : Finset.univ.filter (fun s : Fin t => s.1 < T) = Finset.univ := by
    ext s; simp [lt_trans s.2 ht]
  unfold roundQueryPMF DPTheory.expMechPMF
  rw [DPTheory.boltzmannPMF_apply]
  unfold DPTheory.expPartition roundScore
  simp only [hcoef, hfilt_eq]
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))]

/-- **End-to-End Probabilistic `(1 - β)` Accuracy of Algorithm `𝒜_k` (`boostingMech_accuracy`)**:
whenever `n ≥ boostNPriv` and `n ≥ n_acc`, for every binary dataset `D : Fin n → (Fin d → Bool)`,
with probability at least `1 - β/2` (and hence at least `1 - β`), the parity synopsis `Tbar`
output by `boostingMech` achieves `|Tbar U - μ_U(D)| ≤ α` for all scopes `U` and answers EVERY
`(2r+1)`-way marginal query `q_{S, b}(D)` via `fourierMarginal` to additive error at most `α`. -/
theorem boostingMech_accuracy {d r n : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : 1 ≤ n)
    {ε δ α β : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hn_priv : boostNPriv d r ε δ α β ≤ (n : ℝ))
    (hn_acc :
      1600 * Real.sqrt ((boostT d r : ℝ) * Real.log (1 / (δ / 2))) *
        (boostW d r + Real.sqrt (2 * Real.log (4 * (boostT d r : ℝ) / (β / 2)))) /
        (ε * α ^ 2) ≤ (n : ℝ))
    (hG : GrothendieckBound) (hTropp : TroppMGS) (hBorell : BorellTIS)
    (D : Fin n → (Fin d → Bool)) :
    1 - β / 2 ≤
      (boostingMech d r n hd hr ε δ α β hα0 D).real
        { Tbar |
          (∀ U : ScopeSet d (2 * r + 1), |Tbar U - empiricalParity D U| ≤ α) ∧
          (∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ 2 * r + 1) (b : Fin d → Bool),
            |fourierMarginal Tbar S_q hS_q b - marginalQuery D S_q b| ≤ α) } := by
  set T := boostT d r
  set S := boostS d r α β
  set σ₀ := boostSigma0 d r n ε δ
  have hT1 : 1 ≤ T := boostT_ge_one hd hr
  have hS_b := boostS_bounds hd hr hα0 hα1 hβ0 hβ1
  have hS1 : 1 ≤ S := hS_b.1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Define per-round bad predicate on `(hist, round_out)`
  let Bad : ∀ j : ℕ, (Fin j → RoundOut d r S) → RoundOut d r S → Prop := fun j hist out =>
    1 / 4 < ∑ U : ScopeSet d (2 * r + 1),
      (roundQueryPMF hd hr T α hα0 hist D U).toReal *
        rampLoss α (sosProj α hα0 out.1 out.2 U) (empiricalParity D U)
  have hBad_meas : ∀ j : ℕ,
      MeasurableSet { q : (Fin j → RoundOut d r S) × RoundOut d r S | Bad j q.1 q.2 } := by
    intro j
    have hm : Measurable (fun q : (Fin j → RoundOut d r S) × RoundOut d r S =>
        ∑ U : ScopeSet d (2 * r + 1),
          (roundQueryPMF hd hr T α hα0 q.1 D U).toReal *
            rampLoss α (sosProj α hα0 q.2.1 q.2.2 U) (empiricalParity D U)) := by
      refine Finset.measurable_sum _ fun U _ => Measurable.mul ?_ ?_
      · have hscore_m : ∀ V : ScopeSet d (2 * r + 1),
            Measurable (fun hist : Fin j → RoundOut d r S => roundScore T α hα0 hist D V) := by
          intro V
          unfold roundScore
          refine Finset.measurable_sum _ fun s _ => ?_
          have hramp_c : Continuous (fun z : ℝ => rampLoss α z (empiricalParity D V)) := by
            unfold rampLoss; fun_prop
          exact hramp_c.measurable.comp
            ((measurable_pi_apply V).comp ((measurable_sosProj α hα0).comp (measurable_pi_apply s)))
        let c : ℝ := (8 * (T : ℝ) / (α * (n : ℝ))) / (2 * (8 * (T : ℝ) / (α * (n : ℝ))))
        have hform : (fun hist : Fin j → RoundOut d r S =>
            (roundQueryPMF hd hr T α hα0 hist D U).toReal) =
          fun hist =>
            Real.exp (c * roundScore T α hα0 hist D U) /
            ∑ U' : ScopeSet d (2 * r + 1), Real.exp (c * roundScore T α hα0 hist D U') := by
          funext hist
          have : Nonempty (ScopeSet d (2 * r + 1)) :=
            ⟨⟨{⟨0, by omega⟩}, by rw [Finset.card_singleton]; omega⟩⟩
          unfold roundQueryPMF DPTheory.expMechPMF
          rw [DPTheory.boltzmannPMF_apply]
          unfold DPTheory.expPartition
          exact ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le
            (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
        have hm1 : Measurable (fun hist : Fin j → RoundOut d r S =>
            (roundQueryPMF hd hr T α hα0 hist D U).toReal) := by
          rw [hform]
          exact (Real.continuous_exp.measurable.comp (measurable_const.mul (hscore_m U))).div
            (Finset.measurable_sum _ fun U' _ =>
              Real.continuous_exp.measurable.comp (measurable_const.mul (hscore_m U')))
        exact hm1.comp measurable_fst
      · have hramp_c : Continuous (fun z : ℝ => rampLoss α z (empiricalParity D U)) := by
          unfold rampLoss; fun_prop
        exact hramp_c.measurable.comp
          ((measurable_pi_apply U).comp ((measurable_sosProj α hα0).comp measurable_snd))
    exact measurableSet_lt measurable_const hm
  -- Per-round failure probability `≤ (β / 2) / T` via Step 1 + Step 2
  have hround_bad : ∀ j : ℕ, j < T → ∀ hist : Fin j → RoundOut d r S,
      boostRoundKernel (S := S) hd hr T α hα0 σ₀ j D hist { out | Bad j hist out } ≤
        ENNReal.ofReal ((β / 2) / (T : ℝ)) := by
    intro j _ hist
    let W := roundQueryPMF hd hr T α hα0 hist D
    let B_gen : Set (RoundOut d r S) := { out | 1 / 8 < genGap D α W out.1 }
    let B_emp : Set (RoundOut d r S) :=
      { out | 1 / 8 < ∑ U : ScopeSet d (2 * r + 1),
          scopeWeight out.1 U * rampLoss α (sosProj α hα0 out.1 out.2 U) (empiricalParity D U) }
    have hsub : { out | Bad j hist out } ⊆ B_gen ∪ B_emp := by
      intro out hout
      by_contra hnot
      simp only [Set.mem_union, not_or, B_gen, B_emp, Set.mem_ofPred_eq, not_lt] at hnot
      have hmem : InKSoS d (2 * r + 1) (2 * r) (sosProj α hα0 out.1 out.2) :=
        sosProj_mem α hα0 out.1 out.2
      have hgap_le :
          (∑ U, (W U).toReal * rampLoss α (sosProj α hα0 out.1 out.2 U) (empiricalParity D U)) -
          (1 / (S : ℝ)) * ∑ i : Fin S,
            rampLoss α (sosProj α hα0 out.1 out.2 (out.1 i)) (empiricalParity D (out.1 i)) ≤
          genGap D α W out.1 :=
        le_csSup (genGap_bddAbove hS1 D hα0 W out.1) ⟨sosProj α hα0 out.1 out.2, hmem, rfl⟩
      rw [avg_eq_sum_scopeWeight out.1 (fun U => rampLoss α (sosProj α hα0 out.1 out.2 U) (empiricalParity D U))]
        at hgap_le
      simp only [Set.mem_ofPred_eq, Bad] at hout
      linarith [hnot.1, hnot.2, hgap_le]
    have hB_gen_meas : MeasurableSet B_gen := by
      change MeasurableSet (Prod.fst ⁻¹' { u : Fin S → ScopeSet d (2 * r + 1) | 1 / 8 < genGap D α W u })
      exact measurable_fst MeasurableSet.of_discrete
    have hB_emp_meas : MeasurableSet B_emp := by
      have hm : Measurable (fun out : RoundOut d r S =>
          ∑ U : ScopeSet d (2 * r + 1),
            scopeWeight out.1 U * rampLoss α (sosProj α hα0 out.1 out.2 U) (empiricalParity D U)) := by
        refine Finset.measurable_sum _ fun U _ => Measurable.mul ?_ ?_
        · exact (Measurable.of_discrete (f := fun u : Fin S → ScopeSet d (2 * r + 1) =>
            scopeWeight u U)).comp measurable_fst
        · have hramp_c : Continuous (fun z : ℝ => rampLoss α z (empiricalParity D U)) := by
            unfold rampLoss; fun_prop
          exact hramp_c.measurable.comp ((measurable_pi_apply U).comp (measurable_sosProj α hα0))
      exact measurableSet_lt measurable_const hm
    let μu := Measure.pi fun _ : Fin S => W.toMeasure
    have hgen_bound :
        (μu.compProd (weightedGaussKernel (r := r) (S := S) σ₀ D)) B_gen ≤
          ENNReal.ofReal ((β / 2) / (2 * (T : ℝ))) := by
      have hB_eq : B_gen = { u | 1 / 8 < genGap D α W u } ×ˢ Set.univ := by
        ext ⟨u, T_tilde⟩; simp [B_gen]
      rw [hB_eq, Measure.compProd_apply_prod MeasurableSet.of_discrete MeasurableSet.univ]
      simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact step2_generalization_tail hd hr hS1 hT1 D W hα0 hβ0 hβ1 hS_b.2.1 hG hTropp
    have hemp_bound :
        (μu.compProd (weightedGaussKernel (r := r) (S := S) σ₀ D)) B_emp ≤
          ENNReal.ofReal ((β / 2) / (2 * (T : ℝ))) := by
      rw [Measure.compProd_apply hB_emp_meas]
      calc
        ∫⁻ u, weightedGaussMeasure σ₀ D u (Prod.mk u ⁻¹' B_emp) ∂μu
          ≤ ∫⁻ _u, ENNReal.ofReal ((β / 2) / (2 * (T : ℝ))) ∂μu :=
            lintegral_mono fun u => step1_empirical_ramp_loss_tail hd hr hn hS1 hT1 D u
              hε0 hδ0 hδ1 hα0 hβ0 hβ1 hn_acc hG hTropp hBorell
        _ = ENNReal.ofReal ((β / 2) / (2 * (T : ℝ))) := by simp [μu]
    calc
      boostRoundKernel (S := S) hd hr T α hα0 σ₀ j D hist { out | Bad j hist out }
        ≤ (μu.compProd (weightedGaussKernel (r := r) (S := S) σ₀ D)) (B_gen ∪ B_emp) :=
            measure_mono hsub
      _ ≤ (μu.compProd (weightedGaussKernel (r := r) (S := S) σ₀ D)) B_gen +
          (μu.compProd (weightedGaussKernel (r := r) (S := S) σ₀ D)) B_emp :=
            measure_union_le B_gen B_emp
      _ ≤ ENNReal.ofReal ((β / 2) / (2 * (T : ℝ))) + ENNReal.ofReal ((β / 2) / (2 * (T : ℝ))) :=
            add_le_add hgen_bound hemp_bound
      _ = ENNReal.ofReal ((β / 2) / (T : ℝ)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  -- Union bound over all `T` rounds via `adaptivePi_union_bound`
  let BadAny : Set (Fin T → RoundOut d r S) :=
    { tr | ∃ j : Fin T, Bad j.1 (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 j.2⟩) (tr j) }
  have hBadAny_le :
      (boostingTranscript d r n hd hr ε δ α β hα0 D) BadAny ≤ ENNReal.ofReal (β / 2) := by
    have hEq_tr : boostingTranscript d r n hd hr ε δ α β hα0 D =
        DPTheory.adaptivePi (fun j (_ : Unit) => boostRoundKernel (S := S) hd hr T α hα0 σ₀ j D) T () := by
      -- Prove equality by induction on `k` (both unfold identically)
      have hgen : ∀ k : ℕ,
          DPTheory.adaptivePi (fun j (E : Fin n → (Fin d → Bool)) =>
            boostRoundKernel (S := S) hd hr T α hα0 σ₀ j E) k D =
          DPTheory.adaptivePi (fun j (_ : Unit) =>
            boostRoundKernel (S := S) hd hr T α hα0 σ₀ j D) k () := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp only [DPTheory.adaptivePi, ih]
      exact hgen T
    rw [hEq_tr]
    have hub := adaptivePi_union_bound
      (fun j => boostRoundKernel (S := S) hd hr T α hα0 σ₀ j D)
      Bad hBad_meas (ENNReal.ofReal ((β / 2) / (T : ℝ))) T hround_bad
    refine hub.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
    congr 1; field_simp [hT_pos.ne']
  -- On `BadAnyᶜ`, deterministic boosting + median accuracy guarantees `≤ α` on all marginals.
  let GoodOut : Set (ScopeSet d (2 * r + 1) → ℝ) :=
    { Tbar |
      (∀ U : ScopeSet d (2 * r + 1), |Tbar U - empiricalParity D U| ≤ α) ∧
      (∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ 2 * r + 1) (b : Fin d → Bool),
        |fourierMarginal Tbar S_q hS_q b - marginalQuery D S_q b| ≤ α) }
  have hGood_sub : BadAnyᶜ ⊆ boostingPostprocess T hT1 α hα0 ⁻¹' GoodOut := by
    intro tr htr
    simp only [Set.mem_compl_iff, BadAny, Set.mem_ofPred_eq, not_exists, Bad, not_lt] at htr
    let That : Fin T → ScopeSet d (2 * r + 1) → ℝ := fun t U => sosProj α hα0 (tr t).1 (tr t).2 U
    have hround_le : ∀ t : Fin T,
        let s : ScopeSet d (2 * r + 1) → ℝ := fun U =>
          ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t.1),
            rampLoss α (That j U) (empiricalParity D U)
        let Z : ℝ := ∑ U : ScopeSet d (2 * r + 1), Real.exp ((1 / 2 : ℝ) * s U)
        (∑ U : ScopeSet d (2 * r + 1), (Real.exp ((1 / 2 : ℝ) * s U) / Z) *
          rampLoss α (That t U) (empiricalParity D U)) ≤ 1 / 4 := by
      intro t
      have ht := htr t
      let hist : Fin t.1 → RoundOut d r S := fun s => tr ⟨s.1, lt_trans s.2 t.2⟩
      have hsum_eq : ∀ U : ScopeSet d (2 * r + 1),
          (∑ s : Fin t.1, rampLoss α (sosProj α hα0 (hist s).1 (hist s).2 U) (empiricalParity D U)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t.1),
            rampLoss α (That j U) (empiricalParity D U) := by
        intro U
        refine Finset.sum_bij (fun (s : Fin t.1) _ => (⟨s.1, lt_trans s.2 t.2⟩ : Fin T))
          (fun s _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact s.2)
          (fun s₁ _ s₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      have hpmf : ∀ U : ScopeSet d (2 * r + 1),
          (roundQueryPMF hd hr T α hα0 hist D U).toReal =
            Real.exp ((1 / 2 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t.1),
              rampLoss α (That j U) (empiricalParity D U)) /
            ∑ U' : ScopeSet d (2 * r + 1),
              Real.exp ((1 / 2 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin T => j.1 < t.1),
                rampLoss α (That j U') (empiricalParity D U')) := by
        intro U
        rw [roundQueryPMF_toReal_eq hd hr hn hT1 t.2 hα0 hist D U]
        simp_rw [hsum_eq]
      change ∑ U : ScopeSet d (2 * r + 1),
          (roundQueryPMF hd hr T α hα0 hist D U).toReal *
            rampLoss α (That t U) (empiricalParity D U) ≤ 1 / 4 at ht
      simpa only [hpmf] using ht
    have hboost := (theorem2_boosting_median_accuracy hn
      (card_scopeSet_ge_two hd (by omega)) D hα0 (boostT_le_bound hd hr).1 That hround_le).2
      (boostingPostprocess T hT1 α hα0 tr)
      (fun U => coordMedian_isMedian hT1 (fun t => That t U))
    exact ⟨hboost.1, hboost.2.1⟩
  have hGoodOut_meas : MeasurableSet GoodOut := by
    have h1 : MeasurableSet { Tbar : ScopeSet d (2 * r + 1) → ℝ |
        ∀ U : ScopeSet d (2 * r + 1), |Tbar U - empiricalParity D U| ≤ α } := by
      have hrew : { Tbar : ScopeSet d (2 * r + 1) → ℝ |
          ∀ U : ScopeSet d (2 * r + 1), |Tbar U - empiricalParity D U| ≤ α } =
        ⋂ U : ScopeSet d (2 * r + 1), { Tbar | |Tbar U - empiricalParity D U| ≤ α } := by
        ext Tbar; simp
      rw [hrew]
      refine MeasurableSet.iInter fun U =>
        measurableSet_le (continuous_abs.comp ((continuous_apply U).sub continuous_const)).measurable
          measurable_const
    have h2 : MeasurableSet { Tbar : ScopeSet d (2 * r + 1) → ℝ |
        ∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ 2 * r + 1) (b : Fin d → Bool),
          |fourierMarginal Tbar S_q hS_q b - marginalQuery D S_q b| ≤ α } := by
      have hrew : { Tbar : ScopeSet d (2 * r + 1) → ℝ |
          ∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ 2 * r + 1) (b : Fin d → Bool),
            |fourierMarginal Tbar S_q hS_q b - marginalQuery D S_q b| ≤ α } =
        ⋂ (S_q : { S : Finset (Fin d) // S.card ≤ 2 * r + 1 }),
          ⋂ (b : Fin d → Bool),
            { Tbar | |fourierMarginal Tbar S_q.1 S_q.2 b - marginalQuery D S_q.1 b| ≤ α } := by
        ext Tbar; simp
      rw [hrew]
      refine MeasurableSet.iInter fun S_q => MeasurableSet.iInter fun b => ?_
      have hf_meas : Measurable (fun Tbar : ScopeSet d (2 * r + 1) → ℝ =>
          fourierMarginal Tbar S_q.1 S_q.2 b) := by
        have hrew_f : (fun Tbar : ScopeSet d (2 * r + 1) → ℝ =>
            fourierMarginal Tbar S_q.1 S_q.2 b) =
          fun Tbar => (1 / (2 : ℝ) ^ S_q.1.card) *
            (1 + ∑ U ∈ (S_q.1.powerset.erase ∅).attach,
              if hU : 1 ≤ U.1.card ∧ U.1.card ≤ 2 * r + 1 then
                (∏ j ∈ U.1, rowSign b j) * Tbar ⟨U.1, hU⟩
              else 0) := by
          funext Tbar; unfold fourierMarginal
          congr 2; exact (Finset.sum_attach _ _).symm
        rw [hrew_f]
        refine measurable_const.mul (measurable_const.add ?_)
        refine Finset.measurable_sum _ fun U _ => ?_
        by_cases hU : 1 ≤ U.1.card ∧ U.1.card ≤ 2 * r + 1
        · simp only [hU]; exact measurable_const.mul (measurable_pi_apply (⟨U.1, hU⟩ : ScopeSet d (2 * r + 1)))
        · simp only [hU, ↓reduceDIte]; exact measurable_const
      exact measurableSet_le
        (continuous_abs.measurable.comp (hf_meas.sub measurable_const)) measurable_const
    exact h1.inter h2
  have hBadAny_meas : MeasurableSet BadAny := by
    have hunion : BadAny = ⋃ j : Fin T,
        (fun tr : Fin T → RoundOut d r S =>
          (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 j.2⟩, tr j)) ⁻¹'
        { q : (Fin j.1 → RoundOut d r S) × RoundOut d r S | Bad j.1 q.1 q.2 } := by
      ext tr; simp [BadAny]
    rw [hunion]
    refine MeasurableSet.iUnion fun j => ?_
    have hm : Measurable (fun tr : Fin T → RoundOut d r S =>
        (fun s : Fin j.1 => tr ⟨s.1, lt_trans s.2 j.2⟩, tr j)) :=
      (measurable_pi_iff.mpr fun s => measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact hm (hBad_meas j.1)
  have hnot_lt : ¬ (n : ℝ) < boostNPriv d r ε δ α β := not_lt.mpr hn_priv
  simp only [boostingMech, hnot_lt, ↓reduceIte]
  rw [Measure.real, Measure.map_apply (measurable_boostingPostprocess T hT1 α hα0) hGoodOut_meas]
  let μtr := boostingTranscript d r n hd hr ε δ α β hα0 D
  have hcomp : μtr.real BadAny + μtr.real BadAnyᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hBadAny_meas.compl, Set.union_compl_self,
        Measure.real, measure_univ, ENNReal.toReal_one]
  have hbad_real : μtr.real BadAny ≤ β / 2 := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBadAny_le
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ β / 2)] at htr
  have hgood_real : 1 - β / 2 ≤ μtr.real BadAnyᶜ := by linarith
  exact hgood_real.trans (measureReal_mono hGood_sub)

/-! #### 6.6 Unified Headline Theorems (Theorem 2 for General Odd `k`, `k = 3` Statistical Guarantee for Vadhan 7.9, and Sublinear `n = o(d)`) -/

/-- Sharp threshold reduction (matching Eq. (17) of `prob01_book.tex`, including the sharp
`(α T^{3/2} + √T) √(ln(4 T / (β / 2)))` confidence term): a single combined lower bound on `n`
implies both the privacy threshold `boostNPriv ≤ n` and the accuracy threshold `n_acc ≤ n`. -/
lemma boost_thresholds_of_sharp_bound {d r n : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {ε δ α β : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hn_sharp :
      (32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α ^ 2)) *
        (boostW d r * (boostT d r : ℝ) ^ ((3 : ℝ) / 2) +
          (α * (boostT d r : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (boostT d r : ℝ)) *
            Real.sqrt (Real.log (4 * (boostT d r : ℝ) / (β / 2)))) ≤ (n : ℝ)) :
    boostNPriv d r ε δ α β ≤ (n : ℝ) ∧
    1600 * Real.sqrt ((boostT d r : ℝ) * Real.log (1 / (δ / 2))) *
      (boostW d r + Real.sqrt (2 * Real.log (4 * (boostT d r : ℝ) / (β / 2)))) / (ε * α ^ 2) ≤
        (n : ℝ) := by
  set T := boostT d r
  set S := boostS d r α β
  set W := boostW d r
  have hT1 : 1 ≤ T := boostT_ge_one hd hr
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hW_pos : 0 < W := lt_trans (by norm_num) (boostW_gt_38 hd hr)
  have hδ'_pos : 0 < δ / 2 := by linarith
  have hlogδ_pos : 0 < Real.log (1 / (δ / 2)) := by
    apply Real.log_pos; rw [one_lt_div hδ'_pos]; linarith
  have hβ'_pos : 0 < β / 2 := by linarith
  have hlogβ_pos : 0 < Real.log (4 * (T : ℝ) / (β / 2)) := by
    apply Real.log_pos; rw [one_lt_div hβ'_pos]; linarith
  have hS_le := (boostS_bounds hd hr hα0 hα1 hβ0 hβ1).2.2
  have hsqrtS : Real.sqrt (S : ℝ) ≤
      Real.sqrt (6 * 10 ^ 5) * (W / α + Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) := by
    have hadd_sq : W ^ 2 / α ^ 2 + Real.log (4 * (T : ℝ) / (β / 2)) ≤
        (W / α + Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) ^ 2 := by
      have h1 : (W / α + Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) ^ 2 =
          W ^ 2 / α ^ 2 + 2 * (W / α) * Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2))) +
            Real.log (4 * (T : ℝ) / (β / 2)) := by
        rw [add_sq, div_pow, Real.sq_sqrt hlogβ_pos.le]
      have hcross : 0 ≤ 2 * (W / α) * Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2))) := by positivity
      linarith
    have hS2 : (S : ℝ) ≤ (6 * 10 ^ 5) * (W / α + Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) ^ 2 :=
      le_trans hS_le (mul_le_mul_of_nonneg_left hadd_sq (by positivity))
    calc
      Real.sqrt (S : ℝ)
        ≤ Real.sqrt ((6 * 10 ^ 5) * (W / α + Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) ^ 2) :=
          Real.sqrt_le_sqrt hS2
      _ = Real.sqrt (6 * 10 ^ 5) * (W / α + Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  constructor
  · -- Part 1: `boostNPriv ≤ n`
    unfold boostNPriv
    have hstep : 32 * Real.sqrt (S : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2) *
          Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α) ≤
        (32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α ^ 2)) *
          (W * (T : ℝ) ^ ((3 : ℝ) / 2) +
            α * (T : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrtS (by norm_num : (0 : ℝ) ≤ 32))
        (by positivity : 0 ≤ (T : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α))
      refine le_trans (le_of_eq (by ring)) (le_trans hmul (le_of_eq ?_))
      field_simp [hε0.ne', hα0.ne']
    have hdrop : (32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α ^ 2)) *
          (W * (T : ℝ) ^ ((3 : ℝ) / 2) +
            α * (T : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) ≤
        (32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α ^ 2)) *
          (W * (T : ℝ) ^ ((3 : ℝ) / 2) +
            (α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
              Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnn : 0 ≤ Real.sqrt (T : ℝ) * Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2))) := by positivity
      linarith
    exact le_trans (le_trans hstep hdrop) hn_sharp
  · -- Part 2: `n_acc ≤ n`
    have hT_le : Real.sqrt (T : ℝ) ≤ (T : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
    have hconst2 : 1600 * Real.sqrt 2 ≤ 32 * Real.sqrt (6 * 10 ^ 5) := by
      have hsq : (1600 * Real.sqrt 2) ^ 2 ≤ (32 * Real.sqrt (6 * 10 ^ 5)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg (6 * 10 ^ 5)]
    have hconst1 : (1600 : ℝ) ≤ 32 * Real.sqrt (6 * 10 ^ 5) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith
    have hstep : 1600 * Real.sqrt ((T : ℝ) * Real.log (1 / (δ / 2))) *
          (W + Real.sqrt (2 * Real.log (4 * (T : ℝ) / (β / 2)))) / (ε * α ^ 2) ≤
        (32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α ^ 2)) *
          (W * (T : ℝ) ^ ((3 : ℝ) / 2) +
            (α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
              Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) := by
      rw [Real.sqrt_mul hT_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hnum : 1600 * (Real.sqrt (T : ℝ) * Real.sqrt (Real.log (1 / (δ / 2)))) *
            (W + Real.sqrt 2 * Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) ≤
          (32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt (Real.log (1 / (δ / 2)))) *
            (W * (T : ℝ) ^ ((3 : ℝ) / 2) +
              (α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
                Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) := by
        have h1 : 1600 * Real.sqrt (T : ℝ) * W ≤
            32 * Real.sqrt (6 * 10 ^ 5) * (W * (T : ℝ) ^ ((3 : ℝ) / 2)) := by
          have ha : 1600 * Real.sqrt (T : ℝ) ≤ 32 * Real.sqrt (6 * 10 ^ 5) * (T : ℝ) ^ ((3 : ℝ) / 2) :=
            mul_le_mul hconst1 hT_le (Real.sqrt_nonneg _) (by positivity)
          have hb := mul_le_mul_of_nonneg_right ha hW_pos.le
          linarith
        have h2 : 1600 * Real.sqrt (T : ℝ) * (Real.sqrt 2 * Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) ≤
            32 * Real.sqrt (6 * 10 ^ 5) *
              ((α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
                Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) := by
          have ha : (1600 * Real.sqrt 2) * (Real.sqrt (T : ℝ) * Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) ≤
              (32 * Real.sqrt (6 * 10 ^ 5)) * (Real.sqrt (T : ℝ) * Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) :=
            mul_le_mul_of_nonneg_right hconst2 (by positivity)
          have hnn : 0 ≤ 32 * Real.sqrt (6 * 10 ^ 5) *
              (α * (T : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) := by
            positivity
          linarith
        have hsum : 1600 * Real.sqrt (T : ℝ) * (W + Real.sqrt 2 * Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) ≤
            32 * Real.sqrt (6 * 10 ^ 5) *
              (W * (T : ℝ) ^ ((3 : ℝ) / 2) +
                (α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
                  Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg (Real.log (1 / (δ / 2))))
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum (mul_pos hε0 (sq_pos_of_pos hα0)).le
      refine le_trans hdiv (le_of_eq (by ring))
    exact le_trans hstep hn_sharp

/-- Elementary `k = 3` (`r = 1`) bound on `boostW d 1`: `boostW d 1 ≤ 20 d^{3/4} √(ln(2 d))`. -/
lemma boostW_k3_le {d : ℕ} (hd : 2 ≤ d) :
    boostW d 1 ≤ 20 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (Real.log (2 * (d : ℝ))) := by
  unfold boostW
  rw [hCard_one d]
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := by apply Real.log_pos; linarith
  have hlog_ratio : Real.log (2 * ((d + 1 : ℕ) : ℝ)) ≤ (4 / 3 : ℝ) * Real.log (2 * (d : ℝ)) := by
    have hpow : (2 * ((d + 1 : ℕ) : ℝ)) ^ 3 ≤ (2 * (d : ℝ)) ^ 4 := by
      push_cast
      have h1 : 2 * ((d : ℝ) + 1) ≤ 3 * (d : ℝ) := by linarith
      have h2 : (2 * ((d : ℝ) + 1)) ^ 3 ≤ (3 * (d : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have h3 : (3 * (d : ℝ)) ^ 3 ≤ (2 * (d : ℝ)) ^ 4 := by
        have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := pow_pos hd_pos 3
        have hstep : 27 * (d : ℝ) ^ 3 ≤ 16 * (d : ℝ) * (d : ℝ) ^ 3 := by nlinarith [hd_ge2, hd3]
        calc (3 * (d : ℝ)) ^ 3 = 27 * (d : ℝ) ^ 3 := by ring
          _ ≤ 16 * (d : ℝ) * (d : ℝ) ^ 3 := hstep
          _ = (2 * (d : ℝ)) ^ 4 := by ring
      exact le_trans h2 h3
    have hlog_pow := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    norm_num at hlog_pow
    push_cast
    linarith
  have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (d : ℝ) := by push_cast; linarith
  have hlog_nn : 0 ≤ Real.log (2 * ((d + 1 : ℕ) : ℝ)) := by
    apply Real.log_nonneg; push_cast; linarith
  have hprod_le : 196 * (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ))) ≤
      400 * ((d : ℝ) * Real.log (2 * (d : ℝ))) := by
    have hstep : ((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ)) ≤
        ((3 / 2 : ℝ) * (d : ℝ)) * ((4 / 3 : ℝ) * Real.log (2 * (d : ℝ))) :=
      mul_le_mul hd1_le hlog_ratio hlog_nn (by positivity)
    nlinarith [mul_pos hd_pos hlog2d_pos]
  have hsqrt_le : 14 * Real.sqrt (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ))) ≤
      20 * Real.sqrt (d : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ))) := by
    have hsq1 : (14 * Real.sqrt (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ)))) ^ 2 =
        196 * (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ))) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hlog_nn)]; ring
    have hsq2 : (20 * Real.sqrt (d : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ)))) ^ 2 =
        400 * ((d : ℝ) * Real.log (2 * (d : ℝ))) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt hlog2d_pos.le]; ring
    have hnn2 : 0 ≤ 20 * Real.sqrt (d : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ))) := by positivity
    nlinarith [hprod_le, hsq1, hsq2, hnn2,
      Real.sqrt_nonneg (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ)))]
  have hmul := mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg hd_pos.le ((1 : ℝ) / 4))
  have hd34 : (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (d : ℝ) = (d : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]; norm_num
  calc
    14 * (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ)))
      = (d : ℝ) ^ ((1 : ℝ) / 4) *
          (14 * Real.sqrt (((d + 1 : ℕ) : ℝ) * Real.log (2 * ((d + 1 : ℕ) : ℝ)))) := by ring
    _ ≤ (d : ℝ) ^ ((1 : ℝ) / 4) * (20 * Real.sqrt (d : ℝ) * Real.sqrt (Real.log (2 * (d : ℝ)))) := hmul
    _ = 20 * ((d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (d : ℝ)) * Real.sqrt (Real.log (2 * (d : ℝ))) := by ring
    _ = 20 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (Real.log (2 * (d : ℝ))) := by rw [hd34]

/-- **Unified Theorem 2 (General Odd `k = 2 r + 1` Private Marginals, `prob01_book.tex` Theorem 2)**:
for every `d ≥ 2`, `r ≥ 1` (`k = 2 r + 1`), `n ≥ 1`, `ε ∈ (0, 1]`, `δ ∈ (0, 1/2)`, `α ∈ (0, 1]`,
`β ∈ (0, 1/2)`, the concrete adaptive boosting mechanism `boostingMech` satisfies BOTH:
1. `(ε, δ)`-`DPTheory.ApproxDP` under `DPTheory.HammingAdj` (unconditionally for every `n ≥ 1`,
   with zero assumed privacy hypotheses), AND
2. Whenever `n` meets the closed-form sample-complexity threshold with sharp
   `(α k^{3/2} (ln(2d))^{3/2} + √(k ln(2d))) √(ln(96 k ln(2d) / β))` confidence term, for every
   dataset `D : Fin n → (Fin d → Bool)`, with probability at least `1 - β`, `boostingMech` outputs
   a synopsis achieving `ℓ_∞` error at most `α` simultaneously on all `(2 r + 1)`-way parities
   and all `(2 r + 1)`-way marginal queries. -/
theorem theorem2_odd_k_marginals {d r n : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : 1 ≤ n)
    {ε δ α β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hG : GrothendieckBound) (hTropp : TroppMGS) (hBorell : BorellTIS) :
    let k := 2 * r + 1
    DPTheory.ApproxDP (boostingMech d r n hd hr ε δ α β hα0) DPTheory.HammingAdj ε δ ∧
    ((3 * 10 ^ 7 * Real.sqrt (Real.log (1 / δ)) / (ε * α ^ 2)) *
        (((k : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) *
            (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2)) +
          (α * (k : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) +
            Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ)))) *
            Real.sqrt (Real.log (96 * (k : ℝ) * Real.log (2 * (d : ℝ)) / β))) ≤ (n : ℝ) →
      ∀ D : Fin n → (Fin d → Bool),
        1 - β ≤
          (boostingMech d r n hd hr ε δ α β hα0 D).real
            { Tbar |
              (∀ U : ScopeSet d k, |Tbar U - empiricalParity D U| ≤ α) ∧
              (∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ k) (b : Fin d → Bool),
                |fourierMarginal Tbar S_q hS_q b - marginalQuery D S_q b| ≤ α) }) := by
  intro k
  refine ⟨(boostingMech_approxDP hd hr hn hε0 hε1 hδ0 hδ1 hα0 hα1 hβ0 hβ1).2, fun hn_ge D => ?_⟩
  set T := boostT d r
  have hT1 : 1 ≤ T := boostT_ge_one hd hr
  have hT_le : (T : ℝ) ≤ 12 * (k : ℝ) * Real.log (2 * (d : ℝ)) := by
    simpa [k, T] using (boostT_le_bound hd hr).2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := by
    apply Real.log_pos
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlogδ_pos : 0 < Real.log (1 / δ) := by
    apply Real.log_pos; rw [one_lt_div hδ0]; linarith
  have hlogδ'_le : Real.sqrt (Real.log (1 / (δ / 2))) ≤ Real.sqrt 2 * Real.sqrt (Real.log (1 / δ)) := by
    have h1 : Real.log (1 / (δ / 2)) = Real.log 2 + Real.log (1 / δ) := by
      rw [show (1 : ℝ) / (δ / 2) = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h2 : Real.log 2 < Real.log (1 / δ) := Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hδ0]; linarith)
    have h3 : Real.log (1 / (δ / 2)) ≤ 2 * Real.log (1 / δ) := by linarith
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt h3
  have hT32_le : (T : ℝ) ^ ((3 : ℝ) / 2) ≤ 42 * (k : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) := by
    have h1 : (T : ℝ) ^ ((3 : ℝ) / 2) ≤ (12 * ((k : ℝ) * Real.log (2 * (d : ℝ)))) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hk_pos.le hlog2d_pos.le] at h1
    have h12 : (12 : ℝ) ^ ((3 : ℝ) / 2) ≤ 42 := by
      have hsq : ((12 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ 42 ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 12) ((3 : ℝ) / 2)]
    have hmul := mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2))
    linarith
  have hT12_le : Real.sqrt (T : ℝ) ≤ 4 * Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ))) := by
    have h1 : Real.sqrt (T : ℝ) ≤ Real.sqrt (12 * ((k : ℝ) * Real.log (2 * (d : ℝ)))) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_mul (by norm_num)] at h1
    have h12 : Real.sqrt 12 ≤ 4 := by
      have h4 : (4 : ℝ) = Real.sqrt 16 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg ((k : ℝ) * Real.log (2 * (d : ℝ)))]
  have hlogβ_le : Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2))) ≤
      Real.sqrt (Real.log (96 * (k : ℝ) * Real.log (2 * (d : ℝ)) / β)) := by
    refine Real.sqrt_le_sqrt (Real.log_le_log (by positivity) ?_)
    have hrew : 4 * (T : ℝ) / (β / 2) = 8 * (T : ℝ) / β := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hβ0.le
  have hC : 32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt 2 ≤ 35200 := by
    have hsq : (32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt 2) ^ 2 ≤ 35200 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (6 * 10 ^ 5), Real.sqrt_nonneg 2]
  -- Reduce the sharp bound to `hn_ge`
  have hn_sharp :
      (32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α ^ 2)) *
        (boostW d r * (T : ℝ) ^ ((3 : ℝ) / 2) +
          (α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
            Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) ≤ (n : ℝ) := by
    have hW_term : boostW d r * (T : ℝ) ^ ((3 : ℝ) / 2) ≤
        588 * ((k : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) *
          (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2)) := by
      have hW_nn : 0 ≤ boostW d r := (lt_trans (by norm_num) (boostW_gt_38 hd hr)).le
      have hmul := mul_le_mul_of_nonneg_left hT32_le hW_nn
      unfold boostW at hmul ⊢
      linarith
    have hconf_term : (α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
          Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2))) ≤
        42 * ((α * (k : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) +
          Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ)))) *
          Real.sqrt (Real.log (96 * (k : ℝ) * Real.log (2 * (d : ℝ)) / β))) := by
      have ha : α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ) ≤
          42 * (α * (k : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) +
            Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ)))) := by
        have h1 := mul_le_mul_of_nonneg_left hT32_le hα0.le
        have h2 : (0 : ℝ) ≤ Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ))) := Real.sqrt_nonneg _
        linarith
      have hb := mul_le_mul ha hlogβ_le (Real.sqrt_nonneg _) (by positivity)
      linarith
    have hbr : boostW d r * (T : ℝ) ^ ((3 : ℝ) / 2) +
          (α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
            Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2))) ≤
        588 * (((k : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) *
            (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2)) +
          (α * (k : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) +
            Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ)))) *
            Real.sqrt (Real.log (96 * (k : ℝ) * Real.log (2 * (d : ℝ)) / β))) := by
      have hnn : 0 ≤ (α * (k : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) +
            Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ)))) *
            Real.sqrt (Real.log (96 * (k : ℝ) * Real.log (2 * (d : ℝ)) / β)) := by positivity
      linarith
    have hpref : 32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α ^ 2) ≤
        35200 * Real.sqrt (Real.log (1 / δ)) / (ε * α ^ 2) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hlogδ'_le (by positivity : 0 ≤ 32 * Real.sqrt (6 * 10 ^ 5))
      have h2 := mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg (Real.log (1 / δ)))
      linarith
    have hbr_nn : 0 ≤ boostW d r * (T : ℝ) ^ ((3 : ℝ) / 2) +
          (α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
            Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2))) :=
      add_nonneg (mul_nonneg (lt_trans (by norm_num) (boostW_gt_38 hd hr)).le (by positivity)) (by positivity)
    have hprod := mul_le_mul hpref hbr hbr_nn (by positivity)
    have hnum : 35200 * (588 : ℝ) ≤ 3 * 10 ^ 7 := by norm_num
    have hnn_rhs : 0 ≤ (Real.sqrt (Real.log (1 / δ)) / (ε * α ^ 2)) *
        (((k : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) *
            (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2)) +
          (α * (k : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) +
            Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ)))) *
            Real.sqrt (Real.log (96 * (k : ℝ) * Real.log (2 * (d : ℝ)) / β))) :=
      mul_nonneg (by positivity) (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.sqrt_nonneg _)) (by positivity))
        (mul_nonneg (add_nonneg (by positivity) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
    have hfinal : (35200 * Real.sqrt (Real.log (1 / δ)) / (ε * α ^ 2)) *
          (588 * (((k : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
              Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) *
              (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2)) +
            (α * (k : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) +
              Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ)))) *
              Real.sqrt (Real.log (96 * (k : ℝ) * Real.log (2 * (d : ℝ)) / β)))) ≤
        (3 * 10 ^ 7 * Real.sqrt (Real.log (1 / δ)) / (ε * α ^ 2)) *
          (((k : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
              Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) *
              (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2)) +
            (α * (k : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) +
              Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ)))) *
              Real.sqrt (Real.log (96 * (k : ℝ) * Real.log (2 * (d : ℝ)) / β))) := by
      have hmul := mul_le_mul_of_nonneg_right hnum hnn_rhs
      refine le_trans (le_of_eq (by ring)) (le_trans hmul (le_of_eq (by ring)))
    exact le_trans (le_trans hprod hfinal) hn_ge
  have ⟨hn_priv, hn_acc⟩ := boost_thresholds_of_sharp_bound hd hr hε0 hδ0 hδ1 hα0 hα1 hβ0 hβ1 hn_sharp
  have hacc := boostingMech_accuracy hd hr hn hε0 hδ0 hδ1 hα0 hα1 hβ0 hβ1 hn_priv hn_acc hG hTropp hBorell D
  linarith

/-- **Unified Theorem 2 — Statistical Guarantee for Vadhan's Open Problem 7.9 (`k = 3`, `n = Õ(d^{3/4} / (ε α²))`)**:
for every `d ≥ 2`, `n ≥ 1`, `ε ∈ (0, 1]`, `δ ∈ (0, 1/2)`, `α ∈ (0, 1]`, `β ∈ (0, 1/2)`, the
idealized measurable `k = 3` adaptive boosting mechanism `boostingMech d 1 n ...` satisfies BOTH:
1. `(ε, δ)`-`DPTheory.ApproxDP` under `DPTheory.HammingAdj` (unconditionally for every `n ≥ 1`), AND
2. Whenever `n ≥ (2 · 10^8 √(ln(1/δ)) / (ε α²)) · (d^{3/4} (ln(2d))² + (α (ln(2d))^{3/2} + √(ln(2d))) √(ln(288 ln(2d)/β)))`,
   for every dataset `D : Fin n → (Fin d → Bool)`, with probability at least `1 - β`, its output
   achieves `ℓ_∞` error at most `α` simultaneously on all `3`-way parities and all `3`-way
   marginal queries.
Note: this formalizes privacy, accuracy, and the `Õ(d^{3/4} / (ε α²))` sample-complexity guarantee
for Vadhan's Open Problem 7.9; polynomial-time complexity, SDP runtime, finite-precision sampling,
output bit-size, and query evaluation time remain outside the Lean formalization. -/
theorem theorem2_vadhan_7_9 {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {ε δ α β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hG : GrothendieckBound) (hTropp : TroppMGS) (hBorell : BorellTIS) :
    DPTheory.ApproxDP (boostingMech d 1 n hd le_rfl ε δ α β hα0) DPTheory.HammingAdj ε δ ∧
    ((2 * 10 ^ 8 * Real.sqrt (Real.log (1 / δ)) / (ε * α ^ 2)) *
        ((d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2 +
          (α * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (d : ℝ)))) *
            Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β))) ≤ (n : ℝ) →
      ∀ D : Fin n → (Fin d → Bool),
        1 - β ≤
          (boostingMech d 1 n hd le_rfl ε δ α β hα0 D).real
            { Tbar |
              (∀ U : ScopeSet d 3, |Tbar U - empiricalParity D U| ≤ α) ∧
              (∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ 3) (b : Fin d → Bool),
                |fourierMarginal Tbar S_q hS_q b - marginalQuery D S_q b| ≤ α) }) := by
  refine ⟨(boostingMech_approxDP hd le_rfl hn hε0 hε1 hδ0 hδ1 hα0 hα1 hβ0 hβ1).2, fun hn_ge D => ?_⟩
  set T := boostT d 1
  have hT1 : 1 ≤ T := boostT_ge_one hd le_rfl
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_le : (T : ℝ) ≤ 36 * Real.log (2 * (d : ℝ)) := by
    have h := (boostT_le_bound hd (r := 1) le_rfl).2
    norm_num at h
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := by
    apply Real.log_pos
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlogδ_pos : 0 < Real.log (1 / δ) := by
    apply Real.log_pos; rw [one_lt_div hδ0]; linarith
  have hlogδ'_le : Real.sqrt (Real.log (1 / (δ / 2))) ≤ Real.sqrt 2 * Real.sqrt (Real.log (1 / δ)) := by
    have h1 : Real.log (1 / (δ / 2)) = Real.log 2 + Real.log (1 / δ) := by
      rw [show (1 : ℝ) / (δ / 2) = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h2 : Real.log 2 < Real.log (1 / δ) := Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hδ0]; linarith)
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hT32_le : (T : ℝ) ^ ((3 : ℝ) / 2) ≤ 216 * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) := by
    have h1 : (T : ℝ) ^ ((3 : ℝ) / 2) ≤ (36 * Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hT_le (by norm_num)
    rw [Real.mul_rpow (by norm_num) hlog2d_pos.le] at h1
    have h36 : (36 : ℝ) ^ ((3 : ℝ) / 2) = 216 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h36] at h1
    exact h1
  have hT12_le : Real.sqrt (T : ℝ) ≤ 6 * Real.sqrt (Real.log (2 * (d : ℝ))) := by
    have h1 := Real.sqrt_le_sqrt hT_le
    have h36 : Real.sqrt 36 = 6 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num), h36] at h1
    exact h1
  have hlogβ_le : Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2))) ≤
      Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β)) := by
    refine Real.sqrt_le_sqrt (Real.log_le_log (by positivity) ?_)
    have hrew : 4 * (T : ℝ) / (β / 2) = 8 * (T : ℝ) / β := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hβ0.le
  have hC : 32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt 2 ≤ 35200 := by
    have hsq : (32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt 2) ^ 2 ≤ 35200 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (6 * 10 ^ 5), Real.sqrt_nonneg 2]
  have hW3 : boostW d 1 ≤ 20 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (Real.log (2 * (d : ℝ))) :=
    boostW_k3_le hd
  have hn_sharp :
      (32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α ^ 2)) *
        (boostW d 1 * (T : ℝ) ^ ((3 : ℝ) / 2) +
          (α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
            Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2)))) ≤ (n : ℝ) := by
    have hlog2 : Real.sqrt (Real.log (2 * (d : ℝ))) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) =
        (Real.log (2 * (d : ℝ))) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlog2d_pos]
      norm_num
    have hW_term : boostW d 1 * (T : ℝ) ^ ((3 : ℝ) / 2) ≤
        4320 * ((d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2) := by
      have hmul := mul_le_mul hW3 hT32_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      calc boostW d 1 * (T : ℝ) ^ ((3 : ℝ) / 2)
          ≤ (20 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (Real.log (2 * (d : ℝ)))) *
              (216 * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2)) := hmul
        _ = 4320 * ((d : ℝ) ^ ((3 : ℝ) / 4) *
              (Real.sqrt (Real.log (2 * (d : ℝ))) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2))) := by ring
        _ = 4320 * ((d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2) := by rw [hlog2]
    have hconf_term : (α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
          Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2))) ≤
        216 * ((α * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (d : ℝ)))) *
          Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β))) := by
      have ha : α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ) ≤
          216 * (α * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (d : ℝ)))) := by
        have h1 := mul_le_mul_of_nonneg_left hT32_le hα0.le
        linarith [Real.sqrt_nonneg (Real.log (2 * (d : ℝ)))]
      have hb := mul_le_mul ha hlogβ_le (Real.sqrt_nonneg _) (by positivity)
      linarith
    have hbr : boostW d 1 * (T : ℝ) ^ ((3 : ℝ) / 2) +
          (α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
            Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2))) ≤
        4320 * ((d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2 +
          (α * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (d : ℝ)))) *
            Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β))) := by
      have hnn : 0 ≤ (α * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (d : ℝ)))) *
            Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β)) := by positivity
      linarith
    have hpref : 32 * Real.sqrt (6 * 10 ^ 5) * Real.sqrt (Real.log (1 / (δ / 2))) / (ε * α ^ 2) ≤
        35200 * Real.sqrt (Real.log (1 / δ)) / (ε * α ^ 2) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hlogδ'_le (by positivity : 0 ≤ 32 * Real.sqrt (6 * 10 ^ 5))
      have h2 := mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg (Real.log (1 / δ)))
      linarith
    have hbr_nn : 0 ≤ boostW d 1 * (T : ℝ) ^ ((3 : ℝ) / 2) +
          (α * (T : ℝ) ^ ((3 : ℝ) / 2) + Real.sqrt (T : ℝ)) *
            Real.sqrt (Real.log (4 * (T : ℝ) / (β / 2))) :=
      add_nonneg (mul_nonneg (lt_trans (by norm_num) (boostW_gt_38 hd le_rfl)).le (by positivity)) (by positivity)
    have hprod := mul_le_mul hpref hbr hbr_nn (by positivity)
    have hnum : 35200 * (4320 : ℝ) ≤ 2 * 10 ^ 8 := by norm_num
    have hnn_rhs : 0 ≤ (Real.sqrt (Real.log (1 / δ)) / (ε * α ^ 2)) *
        ((d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2 +
          (α * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (d : ℝ)))) *
            Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β))) :=
      mul_nonneg (by positivity) (add_nonneg (by positivity)
        (mul_nonneg (add_nonneg (by positivity) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
    have hfinal : (35200 * Real.sqrt (Real.log (1 / δ)) / (ε * α ^ 2)) *
          (4320 * ((d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2 +
            (α * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (d : ℝ)))) *
              Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β)))) ≤
        (2 * 10 ^ 8 * Real.sqrt (Real.log (1 / δ)) / (ε * α ^ 2)) *
          ((d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2 +
            (α * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (d : ℝ)))) *
              Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β))) := by
      have hmul := mul_le_mul_of_nonneg_right hnum hnn_rhs
      refine le_trans (le_of_eq (by ring)) (le_trans hmul (le_of_eq (by ring)))
    exact le_trans (le_trans hprod hfinal) hn_ge
  have ⟨hn_priv, hn_acc⟩ := boost_thresholds_of_sharp_bound hd le_rfl hε0 hδ0 hδ1 hα0 hα1 hβ0 hβ1 hn_sharp
  have hacc := boostingMech_accuracy hd le_rfl hn hε0 hδ0 hδ1 hα0 hα1 hβ0 hβ1 hn_priv hn_acc hG hTropp hBorell D
  linarith

/-- **Sublinear sample size for the idealized private 3-way marginal mechanism**
(statistical guarantee for Vadhan's Open Problem 7.9, `n(d) = o(d)`):
for `ε = 1`, super-polynomially small `δ(d) = exp(-(ln d)²)`, polynomially small error
`α(d) = d^{-1/10}`, and failure probability `β(d) = d^{-2}`, there exists an explicit sample-size
schedule `n : ℕ → ℕ` such that:
1. For every `d ≥ 3`, `boostingMech` at sample size `n d` satisfies `(1, δ d)`-`DPTheory.ApproxDP`
   under `DPTheory.HammingAdj` AND achieves simultaneous `ℓ_∞` error `≤ α d` on all `3`-way
   marginals with probability at least `1 - β d`, AND
2. `n(d) / d → 0` as `d → ∞` (`n(d) = o(d)`).
Note: this formalizes privacy, accuracy, and sublinear `n(d) = o(d)` sample complexity for the
idealized measurable mechanism (`sosProj` via classical choice over a dense sequence);
polynomial-time complexity, SDP runtime, finite-precision sampling, output bit-size, and query
evaluation time remain outside the Lean formalization. -/
theorem theorem2_vadhan_7_9_sublinear_o_d
    (hG : GrothendieckBound) (hTropp : TroppMGS) (hBorell : BorellTIS) :
    let δ : ℕ → ℝ := fun d => Real.exp (-(Real.log (d : ℝ)) ^ 2)
    let α : ℕ → ℝ := fun d => (d : ℝ) ^ (-(1 : ℝ) / 10)
    let β : ℕ → ℝ := fun d => 1 / ((d : ℝ) ^ 2)
    ∃ n : ℕ → ℕ,
      (∀ (d : ℕ) (hd : 3 ≤ d),
        1 ≤ n d ∧
        let hα0 : 0 < α d := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < d)) _
        DPTheory.ApproxDP (boostingMech d 1 (n d) (by omega) le_rfl 1 (δ d) (α d) (β d) hα0)
          DPTheory.HammingAdj 1 (δ d) ∧
        ∀ D : Fin (n d) → (Fin d → Bool),
          1 - β d ≤
            (boostingMech d 1 (n d) (by omega) le_rfl 1 (δ d) (α d) (β d) hα0 D).real
              { Tbar |
                (∀ U : ScopeSet d 3, |Tbar U - empiricalParity D U| ≤ α d) ∧
                (∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ 3) (b : Fin d → Bool),
                  |fourierMarginal Tbar S_q hS_q b - marginalQuery D S_q b| ≤ α d) }) ∧
      Filter.Tendsto (fun d : ℕ => (n d : ℝ) / (d : ℝ)) Filter.atTop (nhds 0) := by
  intro δ α β
  -- Explicit sample-size schedule `n(d) = max 1 ⌈threshold(d)⌉`
  let thresh : ℕ → ℝ := fun d =>
    (2 * 10 ^ 8 * Real.sqrt (Real.log (1 / δ d)) / (1 * (α d) ^ 2)) *
      ((d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2 +
        (α d * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (d : ℝ)))) *
          Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β d)))
  refine ⟨fun d => max 1 (Nat.ceil (thresh d)), ?_, ?_⟩
  · intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hα0 : 0 < α d := Real.rpow_pos_of_pos hd_pos _
    have hα1 : α d ≤ 1 := by
      dsimp only [α]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hδ0 : 0 < δ d := Real.exp_pos _
    have hδ1 : δ d < 1 / 2 := by
      dsimp only [δ]
      have hlog3_gt1 : (1 : ℝ) < Real.log (d : ℝ) := by
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hlt : Real.exp 1 < (d : ℝ) := lt_of_lt_of_le he hd_ge3
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log (d : ℝ) := Real.log_lt_log (Real.exp_pos 1) hlt
      have hsq : Real.log 2 < (Real.log (d : ℝ)) ^ 2 := by
        have h1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
        nlinarith
      have hlt : -(Real.log (d : ℝ)) ^ 2 < Real.log (1 / 2) := by
        rw [one_div, Real.log_inv]; linarith
      calc Real.exp (-(Real.log (d : ℝ)) ^ 2) < Real.exp (Real.log (1 / 2)) := Real.exp_lt_exp.mpr hlt
        _ = 1 / 2 := Real.exp_log (by norm_num)
    have hβ0 : 0 < β d := by dsimp only [β]; positivity
    have hβ1 : β d < 1 / 2 := by
      dsimp only [β]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hn1 : 1 ≤ max 1 (Nat.ceil (thresh d)) := le_max_left _ _
    have hn_ge : thresh d ≤ ((max 1 (Nat.ceil (thresh d)) : ℕ) : ℝ) := by
      calc thresh d ≤ (Nat.ceil (thresh d) : ℝ) := Nat.le_ceil _
        _ ≤ ((max 1 (Nat.ceil (thresh d)) : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 _
    have hthm := theorem2_vadhan_7_9 (d := d) (n := max 1 (Nat.ceil (thresh d)))
      (by omega) hn1 zero_lt_one le_rfl hδ0 hδ1 hα0 hα1 hβ0 hβ1 hG hTropp hBorell
    exact ⟨hn1, hthm.1, hthm.2 hn_ge⟩
  · -- Prove `n(d) / d → 0` via elementary squeeze `0 ≤ n(d)/d ≤ C · d^{-1/50} + 2/d`
    have hlog_rpow : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 100 * x ^ ((1 : ℝ) / 100) := by
      intro x hx
      have hx_pos : 0 < x := by linarith
      have h1 : Real.log (x ^ ((1 : ℝ) / 100)) ≤ x ^ ((1 : ℝ) / 100) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
      rw [Real.log_rpow hx_pos] at h1
      linarith
    let U : ℕ → ℝ := fun d => 2 * 10 ^ 16 * (d : ℝ) ^ (-(1 : ℝ) / 50) + 2 / (d : ℝ)
    have hU_tendsto : Filter.Tendsto U Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun d : ℕ => (d : ℝ) ^ (-(1 : ℝ) / 50)) Filter.atTop (nhds 0) := by
        have hcomp := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 50)).comp
          tendsto_natCast_atTop_atTop
        simpa [Function.comp_def, show (-(1 : ℝ) / 50) = -((1 : ℝ) / 50) by ring] using hcomp
      have h2 : Filter.Tendsto (fun d : ℕ => (2 : ℝ) / (d : ℝ)) Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [U] using (h1.const_mul (2 * 10 ^ 16 : ℝ)).add h2
    refine squeeze_zero_norm' ?_ hU_tendsto
    rw [Filter.eventually_atTop]
    refine ⟨3, fun d hd => ?_⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
    have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := Real.log_pos (by linarith)
    have hlog2d_gt1 : (1 : ℝ) < Real.log (2 * (d : ℝ)) := by
      have h6 : (6 : ℝ) ≤ 2 * (d : ℝ) := by linarith
      have he : Real.exp 1 < 6 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (2 * (d : ℝ)) := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he h6)
    -- Bound `thresh d` by `10^10 * d^{19/20} * (ln(2d))^3`
    have hlogδ : Real.sqrt (Real.log (1 / δ d)) = Real.log (d : ℝ) := by
      dsimp only [δ]
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, Real.sqrt_sq hlogd_pos.le]
    have hα2 : 1 / (1 * (α d) ^ 2) = (d : ℝ) ^ ((1 : ℝ) / 5) := by
      dsimp only [α]
      rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, one_div, ← Real.rpow_neg hd_pos.le]
      norm_num
    have hlog_conf : Real.log (288 * Real.log (2 * (d : ℝ)) / β d) ≤ 10 * Real.log (2 * (d : ℝ)) := by
      dsimp only [β]
      have hrew : 288 * Real.log (2 * (d : ℝ)) / (1 / (d : ℝ) ^ 2) =
          288 * Real.log (2 * (d : ℝ)) * (d : ℝ) ^ 2 := by
        field_simp [hd_pos.ne']
      rw [hrew]
      have harg_le : 288 * Real.log (2 * (d : ℝ)) * (d : ℝ) ^ 2 ≤ (2 * (d : ℝ)) ^ 10 := by
        have hlog_le : Real.log (2 * (d : ℝ)) ≤ 2 * (d : ℝ) :=
          le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
        have h1 : 288 * Real.log (2 * (d : ℝ)) * (d : ℝ) ^ 2 ≤ 576 * (d : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 288 * (d : ℝ) ^ 2)
          linarith
        have h2 : 576 * (d : ℝ) ^ 3 ≤ 1024 * (d : ℝ) ^ 10 := by
          have hd3 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 10 :=
            pow_le_pow_right₀ (by linarith) (by omega)
          nlinarith [pow_pos hd_pos 3]
        have h3 : (2 * (d : ℝ)) ^ 10 = 1024 * (d : ℝ) ^ 10 := by ring
        linarith
      calc Real.log (288 * Real.log (2 * (d : ℝ)) * (d : ℝ) ^ 2)
          ≤ Real.log ((2 * (d : ℝ)) ^ 10) := Real.log_le_log (by positivity) harg_le
        _ = 10 * Real.log (2 * (d : ℝ)) := by rw [Real.log_pow]; norm_num
    have hsqrt_conf : Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β d)) ≤
        4 * Real.sqrt (Real.log (2 * (d : ℝ))) := by
      have h1 := Real.sqrt_le_sqrt hlog_conf
      rw [Real.sqrt_mul (by norm_num)] at h1
      have h10 : Real.sqrt 10 ≤ 4 := by
        have h4 : (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg (Real.log (2 * (d : ℝ)))]
    have hthresh_le : thresh d ≤ 2 * 10 ^ 9 * (d : ℝ) ^ ((19 : ℝ) / 20) * (Real.log (2 * (d : ℝ))) ^ 3 := by
      dsimp only [thresh]
      rw [hlogδ]
      have hlogd_le : Real.log (d : ℝ) ≤ Real.log (2 * (d : ℝ)) := Real.log_le_log hd_pos (by linarith)
      have hα1 : α d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have hα_nn : 0 ≤ α d := Real.rpow_nonneg hd_pos.le _
      have hd34_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
      have hlog2 : Real.sqrt (Real.log (2 * (d : ℝ))) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) =
          (Real.log (2 * (d : ℝ))) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlog2d_pos]; norm_num
      have hconf_le : (α d * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) +
            Real.sqrt (Real.log (2 * (d : ℝ)))) *
            Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β d)) ≤
          8 * (Real.log (2 * (d : ℝ))) ^ 2 := by
        have h1 : α d * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) ≤ (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) :=
          mul_le_of_le_one_left (Real.rpow_nonneg hlog2d_pos.le _) hα1
        have h2 : Real.sqrt (Real.log (2 * (d : ℝ))) ≤ (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hlog2d_gt1.le (by norm_num)
        have h3 : α d * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (d : ℝ))) ≤
            2 * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) := by linarith
        have h4 := mul_le_mul h3 hsqrt_conf (Real.sqrt_nonneg _) (by positivity)
        calc _ ≤ (2 * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2)) * (4 * Real.sqrt (Real.log (2 * (d : ℝ)))) := h4
          _ = 8 * (Real.sqrt (Real.log (2 * (d : ℝ))) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2)) := by ring
          _ = 8 * (Real.log (2 * (d : ℝ))) ^ 2 := by rw [hlog2]
      have hbr_le : (d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2 +
            (α d * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (d : ℝ)))) *
              Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β d)) ≤
          9 * ((d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2) := by
        have h8 : 8 * (Real.log (2 * (d : ℝ))) ^ 2 ≤ 8 * ((d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2) := by
          nlinarith [sq_nonneg (Real.log (2 * (d : ℝ)))]
        linarith
      have hdiv_eq : 2 * 10 ^ 8 * Real.log (d : ℝ) / (1 * (α d) ^ 2) =
          2 * 10 ^ 8 * Real.log (d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [div_eq_mul_one_div, hα2]
      rw [hdiv_eq]
      have hd19 : (d : ℝ) ^ ((1 : ℝ) / 5) * (d : ℝ) ^ ((3 : ℝ) / 4) = (d : ℝ) ^ ((19 : ℝ) / 20) := by
        rw [← Real.rpow_add hd_pos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hbr_le (by positivity : 0 ≤ 2 * 10 ^ 8 * Real.log (d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 5))
      have hlog3 : Real.log (d : ℝ) * (Real.log (2 * (d : ℝ))) ^ 2 ≤ (Real.log (2 * (d : ℝ))) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hlogd_le (sq_nonneg (Real.log (2 * (d : ℝ))))
        linarith
      calc _ ≤ (2 * 10 ^ 8 * Real.log (d : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 5)) *
              (9 * ((d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2)) := hmul
        _ = 18 * 10 ^ 8 * ((d : ℝ) ^ ((1 : ℝ) / 5) * (d : ℝ) ^ ((3 : ℝ) / 4)) *
              (Real.log (d : ℝ) * (Real.log (2 * (d : ℝ))) ^ 2) := by ring
        _ = 18 * 10 ^ 8 * (d : ℝ) ^ ((19 : ℝ) / 20) * (Real.log (d : ℝ) * (Real.log (2 * (d : ℝ))) ^ 2) := by rw [hd19]
        _ ≤ 18 * 10 ^ 8 * (d : ℝ) ^ ((19 : ℝ) / 20) * (Real.log (2 * (d : ℝ))) ^ 3 :=
            mul_le_mul_of_nonneg_left hlog3 (by positivity)
        _ ≤ 2 * 10 ^ 9 * (d : ℝ) ^ ((19 : ℝ) / 20) * (Real.log (2 * (d : ℝ))) ^ 3 := by
            nlinarith [Real.rpow_nonneg hd_pos.le ((19 : ℝ) / 20), pow_nonneg hlog2d_pos.le 3]
    have hlog3_rpow : (Real.log (2 * (d : ℝ))) ^ 3 ≤ 2 * 10 ^ 6 * (d : ℝ) ^ ((3 : ℝ) / 100) := by
      have h1 := hlog_rpow (2 * (d : ℝ)) (by linarith)
      have h3 : (Real.log (2 * (d : ℝ))) ^ 3 ≤ (100 * (2 * (d : ℝ)) ^ ((1 : ℝ) / 100)) ^ 3 :=
        pow_le_pow_left₀ hlog2d_pos.le h1 3
      rw [mul_pow, ← Real.rpow_natCast ((2 * (d : ℝ)) ^ ((1 : ℝ) / 100)) 3,
          ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hd_pos.le] at h3
      have hexp : (1 : ℝ) / 100 * ((3 : ℕ) : ℝ) = (3 : ℝ) / 100 := by norm_num
      rw [hexp] at h3
      have h2_le : (2 : ℝ) ^ ((3 : ℝ) / 100) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 : ℝ) / 100 ≤ 1)
      have hmul : (100 : ℝ) ^ 3 * ((2 : ℝ) ^ ((3 : ℝ) / 100) * (d : ℝ) ^ ((3 : ℝ) / 100)) ≤
          2 * 10 ^ 6 * (d : ℝ) ^ ((3 : ℝ) / 100) := by
        nlinarith [Real.rpow_nonneg hd_pos.le ((3 : ℝ) / 100)]
      exact h3.trans hmul
    have hceil_le : ((max 1 (Nat.ceil (thresh d)) : ℕ) : ℝ) ≤ thresh d + 2 := by
      have hthresh_nn : 0 ≤ thresh d := by
        dsimp only [thresh]
        have hlog1 : 0 ≤ Real.log (1 / δ d) := by
          dsimp only [δ]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]; positivity
        have hlog2 : 0 ≤ Real.log (288 * Real.log (2 * (d : ℝ)) / β d) := by
          dsimp only [β]
          apply Real.log_nonneg
          rw [le_div_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ 288 * Real.log (2 * (d : ℝ)) := by linarith
          nlinarith [show (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 by rw [div_le_one (by positivity)]; nlinarith]
        positivity
      have h1 : (Nat.ceil (thresh d) : ℝ) < thresh d + 1 := Nat.ceil_lt_add_one hthresh_nn
      rcases le_total 1 (Nat.ceil (thresh d)) with hle | hle
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hle]; push_cast; linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hdiv_le : ((max 1 (Nat.ceil (thresh d)) : ℕ) : ℝ) / (d : ℝ) ≤
        (2 * 10 ^ 9 * (d : ℝ) ^ ((19 : ℝ) / 20) * (2 * 10 ^ 6 * (d : ℝ) ^ ((3 : ℝ) / 100)) + 2) / (d : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hd_pos.le
      have h1 := mul_le_mul_of_nonneg_left hlog3_rpow (by positivity : 0 ≤ 2 * 10 ^ 9 * (d : ℝ) ^ ((19 : ℝ) / 20))
      linarith
    have hsimp : (2 * 10 ^ 9 * (d : ℝ) ^ ((19 : ℝ) / 20) * (2 * 10 ^ 6 * (d : ℝ) ^ ((3 : ℝ) / 100)) + 2) / (d : ℝ) =
        4 * 10 ^ 15 * (d : ℝ) ^ (-(1 : ℝ) / 50) + 2 / (d : ℝ) := by
      rw [add_div]
      congr 1
      have hpow : (d : ℝ) ^ ((19 : ℝ) / 20) * (d : ℝ) ^ ((3 : ℝ) / 100) / (d : ℝ) =
          (d : ℝ) ^ (-(1 : ℝ) / 50) := by
        rw [← Real.rpow_add hd_pos]
        conv_lhs => rhs; rw [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_sub hd_pos]
        norm_num
      calc 2 * 10 ^ 9 * (d : ℝ) ^ ((19 : ℝ) / 20) * (2 * 10 ^ 6 * (d : ℝ) ^ ((3 : ℝ) / 100)) / (d : ℝ)
          = 4 * 10 ^ 15 * ((d : ℝ) ^ ((19 : ℝ) / 20) * (d : ℝ) ^ ((3 : ℝ) / 100) / (d : ℝ)) := by ring
        _ = 4 * 10 ^ 15 * (d : ℝ) ^ (-(1 : ℝ) / 50) := by rw [hpow]
    rw [hsimp] at hdiv_le
    dsimp only [U]
    nlinarith [Real.rpow_nonneg hd_pos.le (-(1 : ℝ) / 50)]

end TheoremTwoDPBridge

/-! ### SpecAudit Witnesses & Negative Controls -/

section SpecAuditWitnesses

/-- **Small-dimension sanity check 1 (Theorem 1 `theorem1_k3_bound` + `InKSoS` Feasibility at `d = 2, k = 3`)**:
Constructs the concrete uniform probability distribution `W` on `ScopeSet 2 3` and the concrete
all-true dataset `D₀ : Fin 2 → (Fin 2 → Bool)`, proving unconditionally that `IsProbDist W` and
`InKSoS 2 3 2 (empiricalParity D₀)`, and directly instantiating `theorem1_k3_bound` at `d = 2`. -/
theorem witness_theorem1_k3_d2 (hG : GrothendieckBound) (hTropp : TroppMGS) :
    let W : ScopeSet 2 3 → ℝ := fun _ => (Fintype.card (ScopeSet 2 3) : ℝ)⁻¹
    let D₀ : Fin 2 → (Fin 2 → Bool) := fun _ _ => true
    IsProbDist W ∧
      InKSoS 2 3 2 (empiricalParity D₀) ∧
      ∫ g : ScopeSet 2 3 → ℝ, sosWidth (d := 2) (r := 1) W g
          ∂(stdGaussianMeasure (ScopeSet 2 3)) ≤
        20 * (2 : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (Real.log (2 * (2 : ℝ))) := by
  intro W D₀
  have hne : Nonempty (ScopeSet 2 3) := ⟨⟨{0}, by simp, by simp⟩⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (ScopeSet 2 3) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hW : IsProbDist W := by
    refine ⟨fun _ => inv_nonneg.mpr hcard_pos.le, ?_⟩
    simp only [W, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  have hfeas : InKSoS 2 3 2 (empiricalParity D₀) := inKSoS_empiricalParity (by omega) D₀
  have hthm1 := theorem1_k3_bound (d := 2) le_rfl hW hG hTropp
  exact ⟨hW, hfeas, by simpa using hthm1⟩

/-- **Small-dimension sanity check 2 (Corollary 1 `corollary1_k3_bound` at `d = 2, m = 25000, ε = 1, δ_fail = 1/2`)**:
Directly instantiates `corollary1_k3_bound` with concrete parameters `d = 2`, `m = 25000`, `ε = 1`,
`δ_fail = 1 / 2`, and the concrete clause family `e _ = ⟨{0, 1}, ...⟩`, proving all hypotheses
(including the sample-size threshold) are jointly satisfiable with zero existential hiding. -/
theorem witness_corollary1_k3_concrete (hG : GrothendieckBound) (hTropp : TroppMGS) :
    let e : Fin 25000 → ScopeSet 2 3 := fun _ => ⟨{0, 1}, by decide, by decide⟩
    (∀ ξ, xorVal (d := 2) (r := 1) e ξ ≤ xorAlg (d := 2) (r := 1) e ξ) ∧
      (1 - (1 / 2 : ℝ)) ≤
        (rademacherMeasure 25000).real { ξ | xorAlg (d := 2) (r := 1) e ξ ≤ 1 / 2 + (1 : ℝ) / 2 } := by
  intro e
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have h2_32 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
    calc (2 : ℝ) ^ ((3 : ℝ) / 2)
        ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hlog4 : Real.log (2 * (2 : ℝ)) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 2 by norm_num)
    linarith
  have hlog4_nn : 0 ≤ Real.log (2 * (2 : ℝ)) := Real.log_nonneg (by norm_num)
  have hlog2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 2) by norm_num)
    linarith
  have hm_ge :
      (400 * Real.pi * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log (2 * (2 : ℝ)) +
        4 * Real.log (1 / (1 / 2 : ℝ))) / (1 : ℝ) ^ 2 ≤ (25000 : ℝ) := by
    have hprod1 : 400 * Real.pi * (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 400 * 4 * 4 := by
      have h1 : 400 * Real.pi ≤ 400 * 4 := by linarith
      have h2 := mul_le_mul h1 h2_32 (by positivity) (by positivity)
      linarith
    have hprod2 : 400 * Real.pi * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log (2 * (2 : ℝ)) ≤
        400 * 4 * 4 * 3 := by
      have h3 := mul_le_mul hprod1 hlog4 hlog4_nn (by positivity)
      linarith
    norm_num at hprod2 ⊢
    linarith
  have hcor := corollary1_k3_bound (d := 2) (m := 25000) le_rfl (by omega) e
    (ε := 1) (δ_fail := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hm_ge) hG hTropp
  exact ⟨hcor.1, hcor.2.1⟩

/-- **Small-dimension sanity check 3 (Theorem 2 / Vadhan 7.9 `theorem2_vadhan_7_9` & Unconditional `ProbApproxDP`)**:
1. Unconditionally (with zero external hypotheses), `boostingMech` at `d = 2, n = 1, ε = 1, δ = 1/4, α = 1, β = 1/4`
   satisfies probability-guarded `DPTheory.ProbApproxDP _ DPTheory.HammingAdj 1 (1 / 4)`.
2. At concrete `n = 10 ^ 12`, all hypotheses of `theorem2_vadhan_7_9` (including the sample-size
   threshold) are satisfied, yielding simultaneous `(1, 1/4)`-`ProbApproxDP` and `(1, 1/4)`-accuracy
   on all `3`-way parities and marginals for every dataset `D : Fin (10 ^ 12) → (Fin 2 → Bool)`. -/
theorem witness_boostingMech_probApproxDP_unconditional :
    DPTheory.ProbApproxDP
      (boostingMech 2 1 1 le_rfl le_rfl 1 (1 / 4) 1 (1 / 4) zero_lt_one)
      DPTheory.HammingAdj 1 (1 / 4) := by
  have hdp := (boostingMech_approxDP (d := 2) (r := 1) (n := 1) le_rfl le_rfl le_rfl
    (ε := 1) (δ := 1 / 4) (α := 1) (β := 1 / 4)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num)).2
  exact ⟨fun D => instIsProbabilityMeasureBoostingMech 2 1 1 le_rfl le_rfl 1 (1 / 4) 1 (1 / 4) zero_lt_one D,
    by norm_num, by norm_num, hdp⟩

/-- Small-dimension sanity check at `d = 2`. There is no size-three scope, and the zero parity
vector meets the parity tolerance `α = 1`. For accuracy non-vacuity this check is superseded
by `witness_theorem1_k3_d3_nontrivial`. -/
theorem witness_theorem2_vadhan_7_9_concrete
    (hG : GrothendieckBound) (hTropp : TroppMGS) (hBorell : BorellTIS) :
    let n : ℕ := 10 ^ 12
    DPTheory.ProbApproxDP
      (boostingMech 2 1 n le_rfl le_rfl 1 (1 / 4) 1 (1 / 4) zero_lt_one)
      DPTheory.HammingAdj 1 (1 / 4) ∧
    ∀ D : Fin n → (Fin 2 → Bool),
      1 - (1 / 4 : ℝ) ≤
        (boostingMech 2 1 n le_rfl le_rfl 1 (1 / 4) 1 (1 / 4) zero_lt_one D).real
          { Tbar |
            (∀ U : ScopeSet 2 3, |Tbar U - empiricalParity D U| ≤ 1) ∧
            (∀ (S_q : Finset (Fin 2)) (hS_q : S_q.card ≤ 3) (b : Fin 2 → Bool),
              |fourierMarginal Tbar S_q hS_q b - marginalQuery D S_q b| ≤ 1) } := by
  intro n
  have hthm := theorem2_vadhan_7_9 (d := 2) (n := n) le_rfl (by omega)
    (ε := 1) (δ := 1 / 4) (α := 1) (β := 1 / 4)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) hG hTropp hBorell
  refine ⟨⟨fun D => instIsProbabilityMeasureBoostingMech 2 1 n le_rfl le_rfl 1 (1 / 4) 1 (1 / 4) zero_lt_one D,
    by norm_num, by norm_num, hthm.1⟩, hthm.2 ?_⟩
  have hlog4_le : Real.log (2 * (2 : ℝ)) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 2 by norm_num)
    linarith
  have hlog4_nn : 0 ≤ Real.log (2 * (2 : ℝ)) := Real.log_nonneg (by norm_num)
  have hlog4_pos : 0 < Real.log (2 * (2 : ℝ)) := Real.log_pos (by norm_num)
  have hsqrt_δ : Real.sqrt (Real.log (1 / (1 / 4 : ℝ))) ≤ 2 := by
    have h1 : Real.log (1 / (1 / 4 : ℝ)) ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 4) by norm_num)
      linarith
    calc Real.sqrt (Real.log (1 / (1 / 4 : ℝ)))
        ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h1
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2_34 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
    calc (2 : ℝ) ^ ((3 : ℝ) / 4)
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have hlog4_sq : (Real.log (2 * (2 : ℝ))) ^ 2 ≤ 9 := by nlinarith
  have hlog4_32 : (Real.log (2 * (2 : ℝ))) ^ ((3 : ℝ) / 2) ≤ 9 := by
    have hle1 : (Real.log (2 * (2 : ℝ))) ^ ((3 : ℝ) / 2) ≤ (3 : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hlog4_nn hlog4_le (by norm_num)
    have hle2 : (3 : ℝ) ^ ((3 : ℝ) / 2) ≤ (3 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h32 : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
    linarith
  have hsqrt_log4 : Real.sqrt (Real.log (2 * (2 : ℝ))) ≤ 2 := by
    calc Real.sqrt (Real.log (2 * (2 : ℝ)))
        ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_conf : Real.sqrt (Real.log (288 * Real.log (2 * (2 : ℝ)) / (1 / 4 : ℝ))) ≤ 60 := by
    have harg : 288 * Real.log (2 * (2 : ℝ)) / (1 / 4 : ℝ) ≤ 3600 := by
      have h1 : 288 * Real.log (2 * (2 : ℝ)) / (1 / 4 : ℝ) = 1152 * Real.log (2 * (2 : ℝ)) := by ring
      rw [h1]
      linarith
    have hlog_le : Real.log (288 * Real.log (2 * (2 : ℝ)) / (1 / 4 : ℝ)) ≤ 3600 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 288 * Real.log (2 * (2 : ℝ)) / (1 / 4 : ℝ) by positivity)
      linarith
    calc Real.sqrt (Real.log (288 * Real.log (2 * (2 : ℝ)) / (1 / 4 : ℝ)))
        ≤ Real.sqrt 3600 := Real.sqrt_le_sqrt hlog_le
      _ = 60 := by rw [show (3600 : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbr : (2 : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (2 : ℝ))) ^ 2 +
        (1 * (Real.log (2 * (2 : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (2 : ℝ)))) *
          Real.sqrt (Real.log (288 * Real.log (2 * (2 : ℝ)) / (1 / 4 : ℝ))) ≤ 1000 := by
    have hterm1 : (2 : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (2 : ℝ))) ^ 2 ≤ 2 * 9 :=
      mul_le_mul h2_34 hlog4_sq (sq_nonneg _) (by norm_num)
    have hterm2 : (1 * (Real.log (2 * (2 : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (2 : ℝ)))) *
          Real.sqrt (Real.log (288 * Real.log (2 * (2 : ℝ)) / (1 / 4 : ℝ))) ≤ (9 + 2) * 60 :=
      mul_le_mul (by linarith) hsqrt_conf (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hpref : 2 * 10 ^ 8 * Real.sqrt (Real.log (1 / (1 / 4 : ℝ))) / ((1 : ℝ) * (1 : ℝ) ^ 2) ≤ 4 * 10 ^ 8 := by
    have hsimp : 2 * 10 ^ 8 * Real.sqrt (Real.log (1 / (1 / 4 : ℝ))) / ((1 : ℝ) * (1 : ℝ) ^ 2) =
        2 * 10 ^ 8 * Real.sqrt (Real.log (1 / (1 / 4 : ℝ))) := by ring
    rw [hsimp]
    linarith
  have hprod := mul_le_mul hpref hbr
    (add_nonneg (by positivity) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))) (by positivity)
  have hcast : ((n : ℕ) : ℝ) = 10 ^ 12 := by norm_num [n]
  rw [hcast]
  have h12 : (4 * 10 ^ 8 : ℝ) * 1000 ≤ 10 ^ 12 := by norm_num
  simpa using hprod.trans h12

/-- **Anti-Gaming Negative Control 1 (Zero Measure Fails Probability-Guarded `ProbApproxDP` & `ProbZCDP`)**:
The constant zero measure `fun _ => 0` trivially satisfies raw `DPTheory.ApproxDP` for every
`ε, δ`, yet is rejected by `DPTheory.ProbApproxDP` and `DPTheory.ProbZCDP`. -/
theorem neg_ctrl_zero_measure_not_probApproxDP_or_probZCDP (ε δ ρ : ℝ) :
    let M0 : (Fin 1 → (Fin 2 → Bool)) → Measure (ScopeSet 2 3 → ℝ) := fun _ => 0
    DPTheory.ApproxDP M0 DPTheory.HammingAdj ε δ ∧
      ¬ DPTheory.ProbApproxDP M0 DPTheory.HammingAdj ε δ ∧
      ¬ DPTheory.ProbZCDP M0 DPTheory.HammingAdj ρ := by
  intro M0
  have hnot_prob : ¬ IsProbabilityMeasure (M0 (fun _ _ => false)) := by
    intro h
    have := h.measure_univ
    simp [M0] at this
  refine ⟨fun _ _ _ _ _ => by simp [M0], ?_, ?_⟩
  · intro h; exact hnot_prob (h.1 (fun _ _ => false))
  · intro h; exact hnot_prob (h.1 (fun _ _ => false))

/-- **Anti-Gaming Negative Control 2 (Unnoised Deterministic Empirical Parity Fails `ApproxDP` & `ProbApproxDP`)**:
The unnoised deterministic mechanism `M_det D = Measure.dirac (empiricalParity D)` outputs valid
probability measures on every dataset, yet fails `DPTheory.ApproxDP` (and `DPTheory.ProbApproxDP`)
under `DPTheory.HammingAdj` for every `ε : ℝ` and `δ < 1`. -/
theorem neg_ctrl_deterministic_empiricalParity_not_approxDP :
    let M_det : (Fin 1 → (Fin 2 → Bool)) → Measure (ScopeSet 2 3 → ℝ) :=
      fun D => Measure.dirac (empiricalParity (k := 3) D)
    ∀ (ε δ : ℝ), δ < 1 →
      ¬ DPTheory.ApproxDP M_det DPTheory.HammingAdj ε δ ∧
      ¬ DPTheory.ProbApproxDP M_det DPTheory.HammingAdj ε δ := by
  intro M_det ε δ hδ1
  let D₁ : Fin 1 → (Fin 2 → Bool) := fun _ _ => true
  let D₂ : Fin 1 → (Fin 2 → Bool) := fun _ _ => false
  have hadj : DPTheory.HammingAdj D₁ D₂ :=
    (hammingDist_le_card_fintype (x := D₁) (y := D₂)).trans (by simp)
  let U₀ : ScopeSet 2 3 := ⟨{0}, by simp, by simp⟩
  let E : Set (ScopeSet 2 3 → ℝ) := { Y | Y U₀ = 1 }
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (measurable_pi_apply U₀) measurable_const
  have h1_mem : empiricalParity (k := 3) D₁ ∈ E := by
    simp [E, empiricalParity, U₀, D₁, rowSign]
  have h2_not : empiricalParity (k := 3) D₂ ∉ E := by
    simp only [E, Set.mem_ofPred_eq, empiricalParity, U₀, D₂, rowSign]
    norm_num
  have hM1 : M_det D₁ E = 1 := by
    dsimp only [M_det]
    rw [Measure.dirac_apply' _ hE, Set.indicator_of_mem h1_mem]
    rfl
  have hM2 : M_det D₂ E = 0 := by
    dsimp only [M_det]
    rw [Measure.dirac_apply' _ hE, Set.indicator_of_notMem h2_not]
  have hnot_adp : ¬ DPTheory.ApproxDP M_det DPTheory.HammingAdj ε δ := by
    intro hdp
    have hineq := hdp D₁ D₂ hadj E hE
    rw [hM1, hM2, mul_zero, zero_add] at hineq
    have hlt : ENNReal.ofReal δ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hδ1
    exact not_le_of_gt hlt hineq
  exact ⟨hnot_adp, fun h => hnot_adp h.2.2.2⟩

/-- **Anti-Gaming Negative Control 3 (Out-of-Bounds Vector Rejected by `InKSoS`)**:
The constant vector `Y _ = 2` fails `InKSoS 2 3 2` because `inKSoS_abs_le_one` forces `|Y U| ≤ 1`,
certifying that `InKSoS` is non-vacuous and rejects invalid parity vectors. -/
theorem neg_ctrl_outOfBounds_not_inKSoS :
    ¬ InKSoS 2 3 2 (fun _ : ScopeSet 2 3 => (2 : ℝ)) := by
  intro hY
  let U₀ : ScopeSet 2 3 := ⟨{0}, by simp, by simp⟩
  have hle := inKSoS_abs_le_one (d := 2) (k := 3) (ℓ := 2) (by omega) hY U₀
  norm_num at hle

/-- A genuine three-way witness. The width distribution and every XOR clause use the full
scope. On the all-true dataset its empirical parity is one, so the zero vector fails the
same quarter-error test that the private mechanism passes with probability at least 3/4. -/
theorem witness_theorem1_k3_d3_nontrivial
    (hG : GrothendieckBound) (hTropp : TroppMGS) (hBorell : BorellTIS) :
    let U : ScopeSet 3 3 := ⟨Finset.univ, by simp⟩
    let W : ScopeSet 3 3 → ℝ := fun V => if V = U then 1 else 0
    let e : Fin 2000000 → ScopeSet 3 3 := fun _ => U
    let n : ℕ := 10 ^ 14
    let D₀ : Fin n → (Fin 3 → Bool) := fun _ _ => true
    let α : ℝ := 1 / 4
    let accurate := fun (D : Fin n → (Fin 3 → Bool)) (Y : ScopeSet 3 3 → ℝ) =>
      ∀ V, |Y V - empiricalParity D V| ≤ α
    let M := boostingMech 3 1 n (by decide) le_rfl 1 (1 / 4) α (1 / 4) (by norm_num [α])
    U.val.card = 3 ∧ IsProbDist W ∧ InKSoS 3 3 2 (empiricalParity D₀) ∧
    (∫ g : ScopeSet 3 3 → ℝ, sosWidth (d := 3) (r := 1) W g
        ∂(stdGaussianMeasure (ScopeSet 3 3))) ≤
      20 * (3 : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (Real.log (2 * 3)) ∧
    (∀ ξ, xorVal (d := 3) (r := 1) e ξ ≤ xorAlg (d := 3) (r := 1) e ξ) ∧
    1 - (1 / 4 : ℝ) ≤ (rademacherMeasure 2000000).real
      { ξ | xorAlg (d := 3) (r := 1) e ξ ≤ 1 / 2 + α / 2 } ∧
    α < 1 / 2 ∧ |(0 : ℝ) - empiricalParity D₀ U| = 1 ∧
    α < |(0 : ℝ) - empiricalParity D₀ U| ∧ ¬ accurate D₀ 0 ∧
    DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 (1 / 4) ∧
    ∀ D, 1 - (1 / 4 : ℝ) ≤ (M D).real
      { Y | accurate D Y ∧ ∀ (S : Finset (Fin 3)) (hS : S.card ≤ 3) (b : Fin 3 → Bool),
          |fourierMarginal Y S hS b - marginalQuery D S b| ≤ α } := by
  intro U W e n D₀ α accurate M
  have hn : 1 ≤ n := by norm_num [n]
  have hW : IsProbDist W := by
    refine ⟨fun V => ?_, by simp [W]⟩
    dsimp only [W]
    split <;> norm_num
  have herr : |(0 : ℝ) - empiricalParity D₀ U| = 1 := by
    norm_num [empiricalParity, D₀, rowSign, n]
  have hfail : α < |(0 : ℝ) - empiricalParity D₀ U| := by rw [herr]; norm_num [α]
  have hL : 0 < Real.log (2 * (3 : ℝ)) := Real.log_pos (by norm_num)
  have hL5 : Real.log (2 * (3 : ℝ)) ≤ 5 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 3 by norm_num)]
  have h4 : Real.log (1 / (1 / 4 : ℝ)) ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 4) by norm_num)]
  have hpow (x : ℝ) (hx : 1 ≤ x) : x ^ ((3 : ℝ) / 2) ≤ x ^ 2 := by
    calc
      _ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = _ := by norm_num
  have hcor := corollary1_k3_bound (d := 3) (m := 2000000) (by decide) (by decide) e
    (ε := α) (δ_fail := 1 / 4) (by norm_num [α]) (by norm_num) (by norm_num)
    (by
      push_cast
      calc
        _ ≤ (400 * 4 * (3 : ℝ) ^ 2 * 5 + 4 * 3) / α ^ 2 := by
          gcongr
          · exact Real.pi_le_four
          · exact hpow 3 (by norm_num)
        _ ≤ _ := by norm_num [α]) hG hTropp
  have hdp := theorem2_vadhan_7_9 (d := 3) (by decide) hn
    (ε := 1) (δ := 1 / 4) (α := α) (β := 1 / 4)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num [α]) (by norm_num [α]) (by norm_num) (by norm_num) hG hTropp hBorell
  refine ⟨by simp [U], hW, inKSoS_empiricalParity hn D₀,
    by simpa using theorem1_k3_bound (d := 3) (by decide) hW hG hTropp,
    hcor.1, hcor.2.1, by norm_num [α], herr, hfail, fun h => hfail.not_ge (h U),
    ⟨fun D => instIsProbabilityMeasureBoostingMech 3 1 n (by decide) le_rfl 1 (1 / 4)
      α (1 / 4) (by norm_num [α]) D, by norm_num, by norm_num, hdp.1⟩, hdp.2 ?_⟩
  have hd : (3 : ℝ) ^ ((3 : ℝ) / 4) ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num)
      (show (3 : ℝ) / 4 ≤ 1 by norm_num)
  have hLpow : Real.log (2 * (3 : ℝ)) ^ ((3 : ℝ) / 2) ≤ 5 ^ 2 :=
    (Real.rpow_le_rpow hL.le hL5 (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans (hpow 5 (by norm_num))
  have hconf : Real.sqrt (Real.log (288 * Real.log (2 * (3 : ℝ)) / (1 / 4))) ≤ 80 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_div_eq_mul_div, div_one]
    linarith
  have hδ : Real.sqrt (Real.log (1 / (1 / 4 : ℝ))) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hs : Real.sqrt (Real.log (2 * (3 : ℝ))) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hα : 0 < α := by norm_num [α]
  push_cast
  calc
    _ ≤ (2 * 10 ^ 8 * 2 / (1 * α ^ 2)) *
        (3 * 5 ^ 2 + (α * 5 ^ 2 + 3) * 80) := by gcongr
    _ ≤ _ := by norm_num [α, n]

end SpecAuditWitnesses

/-! ### Proofs of the three analytic bounds -/

section GaussianConcentration
open scoped Topology

open Filter

private noncomputable def normalDensity {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal 0 1 (x i)

private lemma normalDensity_nn {d : ℕ} (x : Fin d → ℝ) : 0 ≤ normalDensity x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

private lemma normalDensity_cont {d : ℕ} :
    Continuous (normalDensity (d := d)) := by
  unfold normalDensity gaussianPDFReal
  fun_prop

private lemma normalDensity_measure (d : ℕ) :
    stdGaussianMeasure (Fin d) =
      volume.withDensity (fun x => ENNReal.ofReal (normalDensity x)) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  have hi : Integrable (normalDensity (d := d)) volume :=
    Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ => gaussianPDFReal 0 1)
      fun _ => integrable_gaussianPDFReal _ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Eventually.of_forall normalDensity_nn), ← integral_indicator (MeasurableSet.univ_pi hs)]
  have he : (Set.univ.pi s).indicator normalDensity =
      fun x => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i) := by
    funext x
    by_cases h : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (h i trivial) _).symm
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [he]
  change ENNReal.ofReal (∫ x, ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i) ∂Measure.pi (fun _ : Fin d => volume)) = _
  rw [integral_fintype_prod_eq_prod (μ := fun _ => volume)
    (fun i => (s i).indicator (gaussianPDFReal 0 1)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg
      (Set.indicator_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _))]
  exact Finset.prod_congr rfl fun i _ => by
    rw [integral_indicator (hs i), gaussianReal_apply_eq_integral 0 one_ne_zero]

private lemma normalDensity_integral {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hi : Integrable f (stdGaussianMeasure (Fin d))) :
    Integrable (fun x => normalDensity x * f x) volume ∧
    (∫ x, normalDensity x * f x) = ∫ x, f x ∂stdGaussianMeasure (Fin d) := by
  rw [normalDensity_measure] at hi ⊢
  have hm := (normalDensity_cont (d := d)).measurable.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hm (by simp)] at hi
  rw [integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [ENNReal.toReal_ofReal (normalDensity_nn _), smul_eq_mul] at hi ⊢
  exact ⟨hi, trivial⟩

/-- Exhaust Euclidean coordinate space by compact balls to remove the support and
boundedness restrictions from the midpoint inequality. -/
private lemma midpoint_integral {d : ℕ} {f g h : (Fin d → ℝ) → ℝ}
    (fc : Continuous f) (gc : Continuous g) (hc : Continuous h)
    (fi : Integrable f volume) (gi : Integrable g volume) (hi : Integrable h volume)
    (fp : ∀ x, 0 ≤ f x) (gp : ∀ x, 0 ≤ g x) (hp : ∀ x, 0 ≤ h x)
    (mid : ∀ x y, Real.sqrt (f x * g y) ≤ h ((1 / 2 : ℝ) • (x + y))) :
    Real.sqrt ((∫ x, f x) * ∫ x, g x) ≤ ∫ x, h x := by
  let S (n : ℕ) := Metric.closedBall (0 : Fin d → ℝ) (n : ℝ)
  have sm (n) : MeasurableSet (S n) := Metric.isClosed_closedBall.measurableSet
  have lim {u : (Fin d → ℝ) → ℝ} (ui : Integrable u volume) :
      Tendsto (fun n => ∫ x in S n, u x) atTop (𝓝 (∫ x, u x)) := by
    have hu : ⋃ n, S n = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, S, Metric.mem_closedBall, Set.mem_univ, iff_true]
      exact exists_nat_ge _
    simpa only [hu, setIntegral_univ] using
      (tendsto_setIntegral_of_monotone sm
        (fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)) ui.integrableOn)
  apply le_of_tendsto (((lim fi).mul (lim gi)).sqrt)
  refine Eventually.of_forall fun n => ?_
  have cut {u : (Fin d → ℝ) → ℝ} (uc : Continuous u) :
      ∃ M, (∀ x, (S n).indicator u x ≤ M) ∧
        ∀ x, (∃ i, x i ∉ Set.Icc (-(n : ℝ)) n) → (S n).indicator u x = 0 := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (n : ℝ)).bddAbove_image
      uc.continuousOn
    refine ⟨max M 0, fun x => ?_, fun x hx => Set.indicator_of_notMem ?_ _⟩
    · by_cases hx : x ∈ S n
      · rw [Set.indicator_of_mem hx]
        exact le_max_of_le_left (hM (Set.mem_image_of_mem u hx))
      · rw [Set.indicator_of_notMem hx]
        exact le_max_right _ _
    · intro h
      obtain ⟨i, hi⟩ := hx
      unfold S at h
      rw [Metric.mem_closedBall, dist_zero_right] at h
      exact hi (abs_le.mp ((norm_le_pi_norm x i).trans h))
  obtain ⟨M, hM, fs⟩ := cut fc
  obtain ⟨N, hN, gs⟩ := cut gc
  have pl := HG08.prekopa_leindler_pi d (Nat.cast_nonneg n)
    (fc.measurable.indicator (sm n)) (gc.measurable.indicator (sm n)) hc.measurable
    (Set.indicator_nonneg fun x _ => fp x) (Set.indicator_nonneg fun x _ => gp x)
    hp hM hN fs gs (fun x y => by
      by_cases hx : x ∈ S n
      · by_cases hy : y ∈ S n
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
          exact mid x y
        · simpa [hy] using hp ((1 / 2 : ℝ) • (x + y))
      · simpa [hx] using hp ((1 / 2 : ℝ) • (x + y)))
  rw [integral_indicator (sm n), integral_indicator (sm n),
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp)] at pl
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hp)).mp pl

private lemma gaussianLip_cont {ι : Type} [Fintype ι] {F : (ι → ℝ) → ℝ} {L : ℝ}
    (lip : ∀ x y, |F x - F y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2)) : Continuous F := by
  refine continuous_iff_continuousAt.mpr fun y => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h : Continuous (fun x : ι → ℝ => L * Real.sqrt (∑ i, (x i - y i) ^ 2)) := by fun_prop
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun x => lip x y) ?_
  simpa using h.tendsto y

private lemma gaussianLip_exp {ι : Type} [Fintype ι] {F : (ι → ℝ) → ℝ} {L : ℝ}
    (hL : 0 < L) (lip : ∀ x y, |F x - F y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
    (t : ℝ) : Integrable (fun x => Real.exp (t * F x)) (stdGaussianMeasure ι) := by
  have fc := gaussianLip_cont lip
  let a := |t| * L
  have i1 : Integrable (fun x : ℝ => Real.exp (a * |x|)) (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a).add
      (integrable_exp_mul_gaussianReal (-a))).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply, neg_mul]
    simpa [abs_mul, abs_of_nonneg (show 0 ≤ a by unfold a; positivity)] using Real.exp_abs_le (a*x)
  have ip := Integrable.fintype_prod (μ := fun _ : ι => gaussianReal 0 1)
    (f := fun _ x => Real.exp (a * |x|)) (fun _ => i1)
  refine (ip.const_mul (Real.exp (t * F 0))).mono' (by fun_prop)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, ← Real.exp_add,
    Real.exp_le_exp, ← Finset.mul_sum]
  have hs : Real.sqrt (∑ i, x i ^ 2) ≤ ∑ i, |x i| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|)
      (fun i _ => abs_nonneg _)
  have hh := lip x 0
  simp only [Pi.zero_apply, sub_zero] at hh
  have he : t * (F x - F 0) ≤ |t| * (L * ∑ i, |x i|) := (le_abs_self (t * (F x - F 0))).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hs hL.le)) (abs_nonneg t))
  unfold a
  linarith

private lemma normalDensity_eq {d : ℕ} (x : Fin d → ℝ) :
    normalDensity x = (Real.sqrt (2 * Real.pi))⁻¹ ^ d *
      Real.exp (-(∑ i, x i ^ 2) / 2) := by
  simp [normalDensity, gaussianPDFReal, Finset.prod_mul_distrib, ← Real.exp_sum,
    ← Finset.sum_div]

/-- At the midpoint the quadratic Gaussian potential gains exactly one eighth of
the squared distance. Completing the square absorbs the Lipschitz increment. -/
private lemma gaussian_midpoint {d : ℕ} {F : (Fin d → ℝ) → ℝ} {L : ℝ}
    (lip : ∀ x y, |F x - F y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
    {t : ℝ} (ht : 0 ≤ t) (x y : Fin d → ℝ) :
    Real.sqrt ((normalDensity x * Real.exp (t * F x)) * normalDensity y) ≤
      Real.exp (t ^ 2 * L ^ 2 / 8) * (normalDensity ((1 / 2 : ℝ) • (x + y)) *
        Real.exp (t / 2 * F ((1 / 2 : ℝ) • (x + y)))) := by
  let z := (1 / 2 : ℝ) • (x + y)
  let q := ∑ i, (x i - z i) ^ 2
  have hp : (∑ i, x i ^ 2) + (∑ i, y i ^ 2) = 2 * (∑ i, z i ^ 2) + 2 * q := by
    unfold q
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [z, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  have hl := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (lip x z)) ht
  have hq : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by unfold q; positivity)
  have hb : (-(∑ i, x i ^ 2) / 2 + t * F x) + (-(∑ i, y i ^ 2) / 2) ≤
      2 * (t ^ 2 * L ^ 2 / 8 + (-(∑ i, z i ^ 2) / 2 + t / 2 * F z)) := by
    linarith [sq_nonneg (Real.sqrt q - t * L / 2)]
  refine Real.sqrt_le_iff.mpr ⟨by have := normalDensity_nn z; positivity, ?_⟩
  simp only [normalDensity_eq]
  let c := (Real.sqrt (2 * Real.pi))⁻¹ ^ d
  convert mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (sq_nonneg c) using 1
  · rw [Real.exp_add, Real.exp_add]
    unfold c
    ring
  · rw [two_mul (_ + _), Real.exp_add, Real.exp_add, Real.exp_add]
    unfold c z
    ring

private lemma cgf_half {d : ℕ} {F : (Fin d → ℝ) → ℝ} {L : ℝ} (hL : 0 < L)
    (lip : ∀ x y, |F x - F y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    cgf F (stdGaussianMeasure (Fin d)) t / 2 ≤
      t ^ 2 * L ^ 2 / 8 + cgf F (stdGaussianMeasure (Fin d)) (t / 2) := by
  have fc := gaussianLip_cont lip
  have dc := normalDensity_cont (d := d)
  have dn := normalDensity_nn (d := d)
  have a := normalDensity_integral (gaussianLip_exp hL lip t)
  have b := normalDensity_integral (gaussianLip_exp hL lip (t / 2))
  have g := normalDensity_integral (integrable_const (μ := stdGaussianMeasure (Fin d)) (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at g
  have h := midpoint_integral (by fun_prop) dc (by fun_prop) a.1 g.1
    (b.1.const_mul (Real.exp (t ^ 2 * L ^ 2 / 8)))
    (fun x => mul_nonneg (dn x) (Real.exp_pos _).le) dn
    (fun x => mul_nonneg (Real.exp_pos _).le (mul_nonneg (dn x) (Real.exp_pos _).le))
    (gaussian_midpoint lip ht)
  rw [g.2, mul_one, a.2, integral_const_mul, b.2] at h
  have p := mgf_pos (X := F) (gaussianLip_exp hL lip t)
  have p' := mgf_pos (X := F) (gaussianLip_exp hL lip (t / 2))
  unfold mgf at p'
  have hh := Real.log_le_log (Real.sqrt_pos.mpr p) h
  rw [Real.log_sqrt p.le, Real.log_mul (Real.exp_pos _).ne' p'.ne', Real.log_exp] at hh
  exact hh

/-- Iterate the midpoint inequality on dyadic scales. The slope at zero is the
mean, so the sum of all the quadratic errors is exactly the Gaussian proxy. -/
private lemma cgf_dyadic {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {L : ℝ}
    (hi : ∀ t : ℝ, Integrable (fun x => Real.exp (t * F x)) μ)
    (half : ∀ t : ℝ, 0 ≤ t → cgf F μ t / 2 ≤ t ^ 2 * L ^ 2 / 8 + cgf F μ (t / 2))
    {t : ℝ} (ht : 0 < t) :
    cgf F μ t ≤ t * (∫ x, F x ∂μ) + t ^ 2 * L ^ 2 / 2 := by
  have hu : integrableExpSet F μ = Set.univ := Set.eq_univ_of_forall hi
  have hz : (0 : ℝ) ∈ interior (integrableExpSet F μ) := by simp [hu]
  have hd : HasDerivAt (cgf F μ) (∫ x, F x ∂μ) 0 := by
    have hc : DifferentiableAt ℝ (cgf F μ) 0 :=
      (differentiableAt_mgf hz).log (mgf_pos (X := F) (hi 0)).ne'
    simpa [deriv_cgf_zero hz] using hc.hasDerivAt
  let u (n : ℕ) := t * (1 / 2 : ℝ) ^ n
  have up (n) : 0 < u n := by unfold u; positivity
  have ul : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul t
  have un : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ul, Eventually.of_forall fun n => (up n).ne'⟩
  have sl := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp un
  simp only [Function.comp_def, zero_add, cgf_zero, sub_zero, smul_eq_mul] at sl
  have lim := sl.sub ((ul.mul_const (L ^ 2)).div_const 2)
  simp only [zero_mul, zero_div, sub_zero] at lim
  have hb : t⁻¹ * cgf F μ t - t * L ^ 2 / 2 ≤ ∫ x, F x ∂μ := by
    apply ge_of_tendsto lim
    refine Eventually.of_forall fun n => ?_
    induction n with
    | zero => simp [u]
    | succ n ih =>
      apply ih.trans
      rw [show u (n+1) = u n / 2 by simp [u, pow_succ]; ring]
      have h := half (u n) (up n).le
      have := up n
      field_simp
      linarith
  field_simp at hb
  linarith

/-- Sharp one-sided Gaussian concentration for every finite coordinate type. -/
theorem borellTIS_unconditional : BorellTIS := by
  classical
  constructor
  intro ι _ F L s hL hs lip
  let μ := stdGaussianMeasure ι
  let e := Fintype.equivFin ι
  let P := fun x : Fin (Fintype.card ι) → ℝ => x ∘ e
  have pm : Measurable P := measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  have map : Measure.map P (stdGaussianMeasure (Fin (Fintype.card ι))) = μ :=
    map_precomp_stdGaussian e.injective
  have lip' (x y) : |(F ∘ P) x - (F ∘ P) y| ≤ L * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    have hh := lip (P x) (P y)
    rw [Fintype.sum_equiv e (fun i => (P x i - P y i) ^ 2) (fun j => (x j - y j) ^ 2) (fun i => rfl)] at hh
    exact hh
  have eq (t : ℝ) : cgf F μ t = cgf (F ∘ P) (stdGaussianMeasure (Fin (Fintype.card ι))) t := by
    have fc := gaussianLip_cont lip
    unfold cgf mgf
    rw [← map, integral_map pm.aemeasurable (by fun_prop)]
    rfl
  have half (t : ℝ) (ht : 0 ≤ t) :
      cgf F μ t / 2 ≤ t ^ 2 * L ^ 2 / 8 + cgf F μ (t / 2) := by
    rw [eq, eq]
    exact cgf_half hL lip' ht
  let t := s / L ^ 2
  have ht : 0 ≤ t := by unfold t; positivity
  have hb : cgf F μ t ≤ t * (∫ x, F x ∂μ) + t ^ 2 * L ^ 2 / 2 := by
    rcases ht.eq_or_lt with h | h
    · simp [← h]
    exact cgf_dyadic (gaussianLip_exp hL lip) half h
  change μ.real _ ≤ _
  simp only [ge_iff_le, le_sub_iff_add_le]
  refine (measure_ge_le_exp_mul_mgf (X := F) _ ht (gaussianLip_exp hL lip t)).trans ?_
  have hp := mgf_pos (X := F) (gaussianLip_exp hL lip t)
  rw [← Real.exp_log hp, ← Real.exp_add, Real.exp_le_exp]
  change -t * (s + ∫ x, F x ∂μ) + cgf F μ t ≤ _
  calc
    _ ≤ -t * (s + ∫ x, F x ∂μ) + (t * (∫ x, F x ∂μ) + t ^ 2 * L ^ 2 / 2) :=
      add_le_add_right hb _
    _ = _ := by unfold t; field_simp; ring

end GaussianConcentration

section HyperplaneRounding

open Real
open scoped Topology
open Filter

private noncomputable def proj {N : Type} [Fintype N] (u g : N → ℝ) :=
  ∑ i, u i * g i

private lemma proj_cont {N : Type} [Fintype N] (u : N → ℝ) : Continuous (proj u) := by
  unfold proj
  fun_prop

private lemma proj_char {N : Type} [Fintype N] (u : N → ℝ) :
    (∫ g, Complex.exp (↑(proj u g) * Complex.I) ∂stdGaussianMeasure N) =
      Complex.exp (-(↑(∑ i, u i ^ 2) : ℂ) / 2) := by
  unfold proj stdGaussianMeasure
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Complex.exp (↑(u i) * ↑x * Complex.I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  simp [← Complex.exp_sum, ← Finset.sum_div, neg_div]

private lemma proj_pair_char {N : Type} [Fintype N] {u v : N → ℝ}
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual ((stdGaussianMeasure N).map (fun g => (proj u g, proj v g))) L =
      Complex.exp (-Complex.ofReal ((L (1,0)) ^ 2 + (L (0,1)) ^ 2 +
        2 * L (1,0) * L (0,1) * proj u v) / 2) := by
  let a := L (1,0)
  let b := L (0,1)
  let w := fun i => a * u i + b * v i
  have hw (g) : L (proj u g, proj v g) = proj w g := by
    rw [show (proj u g, proj v g) = proj u g • ((1,0) : ℝ × ℝ) +
      proj v g • ((0,1) : ℝ × ℝ) by simp, map_add, map_smul, map_smul]
    simp only [proj, w, a, b, smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hw2 : ∑ i, w i ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * proj u v := by
    calc
      _ = a ^ 2 * (∑ i, u i ^ 2) + b ^ 2 * (∑ i, v i ^ 2) + 2 * a * b * proj u v := by
        simp only [proj, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold w
        ring
      _ = _ := by rw [hu, hv, mul_one, mul_one]
  rw [charFunDual_apply, integral_map ((proj_cont u).prodMk (proj_cont v)).aemeasurable
    (by fun_prop)]
  simp_rw [hw]
  rw [proj_char, hw2]

private noncomputable def side (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma side_meas : Measurable side :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

private lemma side_abs (x : ℝ) : |side x| = 1 := by unfold side; split <;> norm_num

private lemma side_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Integrable (fun x => side (a x) * side (b x)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (((side_meas.comp ha).mul (side_meas.comp hb)).aestronglyMeasurable)
  exact Eventually.of_forall fun x => by simp [Real.norm_eq_abs, side_abs]

private noncomputable def corr {N : Type} [Fintype N] (u v : N → ℝ) :=
  ∫ g, side (proj u g) * side (proj v g) ∂stdGaussianMeasure N

private lemma corr_eq {N M : Type} [Fintype N] [Fintype M] {u v : N → ℝ} {a b : M → ℝ}
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (h : proj u v = proj a b) : corr u v = corr a b := by
  have he : (stdGaussianMeasure N).map (fun g => (proj u g, proj v g)) =
      (stdGaussianMeasure M).map (fun g => (proj a g, proj b g)) := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [proj_pair_char hu hv, proj_pair_char ha hb, h]
  let f := fun p : ℝ × ℝ => side p.1 * side p.2
  have fm : Measurable f := (side_meas.comp measurable_fst).mul (side_meas.comp measurable_snd)
  have he' := congrArg (fun μ => ∫ p, f p ∂μ) he
  rw [integral_map ((proj_cont u).prodMk (proj_cont v)).aemeasurable fm.aestronglyMeasurable,
    integral_map ((proj_cont a).prodMk (proj_cont b)).aemeasurable fm.aestronglyMeasurable] at he'
  exact he'

private noncomputable def axis : Fin 2 → ℝ := ![1, 0]
private noncomputable def ray (t : ℝ) : Fin 2 → ℝ := ![cos t, sin t]
private noncomputable def angleCorr (t : ℝ) := corr axis (ray t)

private lemma axis_unit : ∑ i, axis i ^ 2 = 1 := by simp [axis, Fin.sum_univ_two]
private lemma ray_unit (t : ℝ) : ∑ i, ray t i ^ 2 = 1 := by
  simp [ray, Fin.sum_univ_two]

private lemma axis_ray (t : ℝ) : proj axis (ray t) = cos t := by
  simp [proj, axis, ray, Fin.sum_univ_two]

private lemma angleCorr_supp (t : ℝ) : angleCorr (π - t) = -angleCorr t := by
  have he : angleCorr (π - t) = corr (-axis) (ray t) := by
    refine corr_eq axis_unit (ray_unit _) (by simpa using axis_unit) (ray_unit _) ?_
    rw [axis_ray, cos_pi_sub]
    simp [proj, axis, ray, Fin.sum_univ_two]
  rw [he]
  unfold angleCorr corr
  rw [← integral_neg]
  have h : ∀ᵐ g ∂stdGaussianMeasure (Fin 2), g 0 ≠ 0 := by
    refine (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) 0).quasiMeasurePreserving.ae
      (p := fun x => x ≠ 0) ?_
    let := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [ae_iff]
    simp
  apply integral_congr_ae
  filter_upwards [h] with g hg
  have ha : side (proj (-axis) g) = -side (proj axis g) := by
    simp only [proj, Fin.sum_univ_two, Pi.neg_apply, axis, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_zero, zero_mul, add_zero, neg_mul, one_mul, side]
    rcases hg.lt_or_gt with h | h <;> split_ifs <;> norm_num <;> linarith
  rw [ha, neg_mul]

private lemma side_mid {a b c : ℝ} (h : a + c = b * 2) :
    side a * side c = side b * side a + side b * side c - 1 := by
  unfold side
  split_ifs <;> norm_num <;> linarith

private lemma angleCorr_double {t : ℝ} (ht : 0 ≤ t) (ht' : t < π / 2) :
    angleCorr (2*t) = 2 * angleCorr t - 1 := by
  have he : angleCorr (2*t) = corr (ray t) (ray (-t)) := by
    refine corr_eq axis_unit (ray_unit _) (ray_unit _) (ray_unit _) ?_
    rw [axis_ray, two_mul, cos_add]
    simp [proj, ray, Fin.sum_univ_two, sub_eq_add_neg]
  have he' : corr axis (ray (-t)) = angleCorr t := by
    refine corr_eq axis_unit (ray_unit _) axis_unit (ray_unit _) ?_
    rw [axis_ray, axis_ray, cos_neg]
  have mid (g : Fin 2 → ℝ) :
      side (proj (ray t) g) * side (proj (ray (-t)) g) =
      side (proj axis g) * side (proj (ray t) g) +
      side (proj axis g) * side (proj (ray (-t)) g) - 1 := by
    have hc := cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π / 2)) (π / 2) from
      ⟨by linarith [pi_pos], ht'⟩)
    have hs : side (cos t * proj axis g) = side (proj axis g) := by
      simp [side, mul_nonneg_iff_of_pos_left hc]
    rw [← hs]
    apply side_mid
    simp [proj, axis, ray, Fin.sum_univ_two]
    ring
  have hi (s) := side_int (μ := stdGaussianMeasure (Fin 2))
    (proj_cont axis).measurable (proj_cont (ray s)).measurable
  rw [he, two_mul, ← he']
  unfold corr
  simp_rw [mid]
  erw [integral_sub ((hi t).add (hi (-t))) (integrable_const _),
      integral_add (hi t) (hi (-t)), integral_const, probReal_univ, one_smul]
  exact congrArg (fun x => x + _ - 1) he'.symm

/-- Reflection and doubling determine the correlation uniquely. Each iteration
halves the maximum possible error from the linear function of the angle. -/
private lemma angleCorr_eq {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π) :
    angleCorr t = 1 - 2 * t / π := by
  let err := fun s => angleCorr s - (1 - 2 * s / π)
  have he (s) : err (π - s) = -err s := by
    unfold err
    rw [angleCorr_supp]
    field_simp
    ring
  have bound (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ π) :
      |err s| ≤ 2 * (1 / 2 : ℝ) ^ n := by
    induction n generalizing s with
    | zero =>
      have hc : |angleCorr s| ≤ 1 := by
        unfold angleCorr corr
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        simp [Real.norm_eq_abs, side_abs]
      have h0 : 0 ≤ 2 * s / π := by positivity
      have h1 : 2 * s / π ≤ 2 := (div_le_iff₀ pi_pos).mpr (by linarith)
      unfold err
      exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hc).1, (abs_le.mp hc).2])
    | succ n ih =>
      have lo (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
          |err x| ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) := by
        rcases hx'.eq_or_lt with h | h
        · have hz := he x
          rw [show π - x = x by linarith] at hz
          rw [show err x = 0 by linarith, abs_zero]
          positivity
        have hd : err (2 * x) = 2 * err x := by
          unfold err
          rw [angleCorr_double hx h]
          ring
        have hi := ih (2*x) (by linarith) (by linarith)
        rw [hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hi
        rw [pow_succ]
        linarith
      rcases le_total s (π / 2) with h | h
      · exact lo s hs h
      have hh := lo (π - s) (by linarith) (by linarith)
      rwa [he, abs_neg] at hh
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (2 : ℝ)
  rw [mul_zero] at hl
  have hz := le_of_tendsto_of_tendsto tendsto_const_nhds hl
    (Eventually.of_forall fun n => bound n t ht ht')
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

private lemma corr_sin {N : Type} [Fintype N] {u v : N → ℝ}
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1)
    {t : ℝ} (ht : |t| ≤ π / 2) (hp : proj u v = sin t) :
    corr u v = 2 * t / π := by
  have he : corr u v = angleCorr (π / 2 - t) := by
    refine corr_eq hu hv axis_unit (ray_unit _) ?_
    rw [axis_ray, cos_pi_div_two_sub, hp]
  rw [he, angleCorr_eq (by linarith [(abs_le.mp ht).2]) (by linarith [(abs_le.mp ht).1])]
  field_simp
  ring

private noncomputable def krivineC := log (1 + √2)

private lemma krivineC_bounds : 0.8813 < krivineC ∧ krivineC ≤ π / 2 := by
  unfold krivineC
  constructor
  · rw [← exp_lt_exp, exp_log (by positivity)]
    have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 0.8813)
      (by norm_num) (n := 8) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have hh : (1.4142 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  · have hh : √2 ≤ (1.5 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + √2), Real.pi_gt_three]

private lemma sinh_krivineC : sinh krivineC = 1 := by
  rw [krivineC, Real.sinh_log (by positivity)]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma psd_pow_entries {J : Type} (A : Matrix J J ℝ) (ha : A.PosSemidef)
    (n : ℕ) : (Matrix.of fun i j => A i j ^ (n + 1)).PosSemidef := by
  induction n with
  | zero => convert ha using 1; ext; simp
  | succ n ih =>
    convert ih.hadamard ha using 1
    ext i j
    simp [Matrix.hadamard_apply, pow_succ]

/-- Krivine's transformation at the Gram matrix level. The same-side blocks
sum to hyperbolic sine and the cross block sums to sine. -/
private lemma krivine_gram {J N : Type} [Fintype J] [Fintype N]
    (w : J → N → ℝ) (tag : J → Bool) (hw : ∀ i, ∑ k, w i k ^ 2 = 1) :
    ∃ B : J → J → ℝ, (∀ i, ∑ k, B i k ^ 2 = 1) ∧
      ∀ i j, tag i ≠ tag j → proj (B i) (B j) = sin (krivineC * proj (w i) (w j)) := by
  classical
  let A := Matrix.of fun i j => krivineC * proj (w i) (w j)
  have hc : 0 ≤ krivineC := by linarith [krivineC_bounds.1]
  have ha : A.PosSemidef := by
    convert (Matrix.posSemidef_self_mul_conjTranspose (Matrix.of w)).smul hc using 1
    ext i j
    simp [A, proj, Matrix.mul_apply]
  let M := Matrix.of fun i j => if tag i = tag j then sinh (A i j) else sin (A i j)
  let D (n : ℕ) := Matrix.of fun i (_ : Unit) => if tag i then (-1 : ℝ) ^ n else 1
  let T (n : ℕ) : Matrix J J ℝ := ((↑(2*n+1).factorial : ℝ)⁻¹) •
    ((D n * (D n)ᴴ) ⊙ (Matrix.of fun i j => A i j ^ (2*n+1)))
  have tm (n) : (T n).PosSemidef :=
    ((Matrix.posSemidef_self_mul_conjTranspose (D n)).hadamard
      (psd_pow_entries A ha (2*n))).smul (by positivity)
  have hm : M.PosSemidef := by
    refine PosSemidef.of_hasSum (L := .unconditional ℕ) (f := T) (Matrix.hasSum_iff.mpr fun i j => ?_) tm
    have hneg (n : ℕ) : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    cases hi : tag i <;> cases hj : tag j
    · simpa [T, M, D, Matrix.hadamard_apply, Matrix.mul_apply, hi, hj, div_eq_mul_inv, mul_comm]
        using Real.hasSum_sinh (A i j)
    · simpa [T, M, D, Matrix.hadamard_apply, Matrix.mul_apply, hi, hj, div_eq_mul_inv,
        mul_comm, mul_assoc, mul_left_comm] using Real.hasSum_sin (A i j)
    · simpa [T, M, D, Matrix.hadamard_apply, Matrix.mul_apply, hi, hj, div_eq_mul_inv,
        mul_comm, mul_assoc, mul_left_comm] using Real.hasSum_sin (A i j)
    · simpa [T, M, D, Matrix.hadamard_apply, Matrix.mul_apply, hi, hj, hneg, div_eq_mul_inv,
        mul_comm] using Real.hasSum_sinh (A i j)
  obtain ⟨B, hB⟩ := posSemidef_gram_factorization hm
  refine ⟨B, fun i => ?_, fun i j h => ?_⟩
  · have hh : proj (w i) (w i) = 1 := by simpa [proj, sq] using hw i
    simpa [M, A, hh, sinh_krivineC, sq] using (hB i i).symm
  · simpa [M, A, h, proj] using (hB i j).symm

/-- The real Grothendieck bound with Krivine's constant. -/
theorem grothendieckBound_unconditional : GrothendieckBound := by
  classical
  have hc : 0 < krivineC := by linarith [krivineC_bounds.1]
  let K := π / (2 * krivineC)
  have hk : 0 ≤ K := by unfold K; positivity
  have hk' : K < 1.783 := by
    unfold K
    rw [div_lt_iff₀ (by positivity)]
    linarith [krivineC_bounds.1, Real.pi_lt_d4]
  refine ⟨K, hk, hk', ?_⟩
  intro I J N _ _ _ A u v hu hv
  let w := Sum.elim u v
  let tag : I ⊕ J → Bool := Sum.elim (fun _ => false) (fun _ => true)
  obtain ⟨B, hB, hcross⟩ := krivine_gram w tag (by rintro (i | j); exact hu i; exact hv j)
  let a := fun i => B (Sum.inl i)
  let b := fun j => B (Sum.inr j)
  have eq (i j) : corr (a i) (b j) = 2 * (krivineC * proj (u i) (v j)) / π := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u i) (v j)
    rw [hu, hv] at h
    have hp : |proj (u i) (v j)| ≤ 1 := by unfold proj; rw [abs_le]; constructor <;> nlinarith
    refine corr_sin (hB _) (hB _) ?_ (hcross (Sum.inl i) (Sum.inr j) (by simp [tag]))
    rw [abs_mul, abs_of_pos hc]
    exact (mul_le_of_le_one_right hc.le hp).trans krivineC_bounds.2
  let μ := stdGaussianMeasure (I ⊕ J)
  let f := fun i j (g : I ⊕ J → ℝ) => A i j * (side (proj (a i) g) * side (proj (b j) g))
  have hi (i j) : Integrable (f i j) μ :=
    (side_int (proj_cont (a i)).measurable (proj_cont (b j)).measurable).const_mul _
  have hi' (i) : Integrable (fun g => ∑ j, f i j g) μ :=
    integrable_sum_finset Finset.univ fun j _ => hi i j
  obtain ⟨g, hg⟩ := exists_integral_le (integrable_sum_finset Finset.univ
    (fun i _ => hi' i))
  refine ⟨fun i => decide (0 ≤ proj (a i) g), fun j => decide (0 ≤ proj (b j) g), ?_⟩
  refine le_trans (b := K * (∫ g, ∑ i, ∑ j, f i j g ∂μ)) (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_left hg hk).trans (le_of_eq ?_))
  · rw [integral_sum_finset Finset.univ (fun i _ => hi' i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sum_finset Finset.univ (fun j _ => hi i j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f
    rw [integral_const_mul]
    change A i j * proj (u i) (v j) = K * (A i j * corr (a i) (b j))
    rw [eq]
    unfold K
    field_simp
  · simp [K, f, side]

end HyperplaneRounding

section GaussianTraceMoments

open scoped Matrix.Norms.L2Operator
open Filter

private lemma gaussian_ibp_real {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : Integrable f (gaussianReal 0 1)) (hf' : Integrable f' (gaussianReal 0 1))
    (hx : Integrable (fun x => x * f x) (gaussianReal 0 1)) :
    (∫ x, x * f x ∂gaussianReal 0 1) = ∫ x, f' x ∂gaussianReal 0 1 := by
  let p := gaussianPDFReal 0 1
  have hp (x : ℝ) : HasDerivAt p (-x * p x) x := by
    unfold p gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    convert (((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹) using 1; norm_num; ring
  have hi {u : ℝ → ℝ} (h : Integrable u (gaussianReal 0 1)) :
      Integrable (fun x => p x * u x) volume ∧
        (∫ x, p x * u x) = ∫ x, u x ∂gaussianReal 0 1 := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at h ⊢
    have hm := measurable_gaussianPDF 0 1
    have ht : ∀ᵐ x ∂volume, gaussianPDF 0 1 x < ∞ :=
      Eventually.of_forall fun x => ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff_integrable_smul' hm ht] at h
    rw [integral_withDensity_eq_integral_toReal_smul hm ht]
    simpa only [p, toReal_gaussianPDF, smul_eq_mul, and_true] using h
  have he : (∫ x, p x * f' x - p x * (x * f x)) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => p x * f x)
      (fun x => ?_) ((hi hf').1.sub (hi hx).1) (hi hf).1
    convert (hp x).mul (hd x) using 1
    ring
  rw [integral_sub (hi hf').1 (hi hx).1, (hi hf').2, (hi hx).2] at he
  exact (sub_eq_zero.mp he).symm

variable {ι : Type} [Fintype ι]

private lemma resample_gaussian [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2)
      ((stdGaussianMeasure ι).prod (gaussianReal 0 1)) (stdGaussianMeasure ι) := by
  have hm : Measurable (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases h : j = i
    · subst j; simpa using (measurable_snd (α := ι → ℝ) (β := ℝ))
    · simp only [Function.update_of_ne h]
      fun_prop
  refine ⟨hm, Eq.symm (Measure.pi_eq fun s hs => ?_)⟩
  let t := Function.update s i Set.univ
  have he : (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi t) ×ˢ s i := by
    ext ⟨g,x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    refine ⟨fun h => ⟨fun j => ?_, by simpa using h i⟩, fun h j => ?_⟩
    · by_cases e : j = i
      · simp [t, e]
      · simpa [t, e] using h j
    · by_cases e : j = i
      · simpa [e] using h.2
      · simpa [t, e] using h.1 j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, Measure.prod_prod,
    stdGaussianMeasure, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => gaussianReal 0 1 (s j)) (Finset.mem_univ i)]
  simp only [t, Function.update_self, measure_univ, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma gaussian_ibp [DecidableEq ι] (i : ι) {f f' : (ι → ℝ) → ℝ}
    (hd : ∀ g x, HasDerivAt (fun y => f (Function.update g i y)) (f' (Function.update g i x)) x)
    (hf : Integrable f (stdGaussianMeasure ι)) (hf' : Integrable f' (stdGaussianMeasure ι))
    (hx : Integrable (fun g => g i * f g) (stdGaussianMeasure ι)) :
    (∫ g, g i * f g ∂stdGaussianMeasure ι) = ∫ g, f' g ∂stdGaussianMeasure ι := by
  have mp := resample_gaussian i
  have hi := mp.integrable_comp_of_integrable hf
  have hi' := mp.integrable_comp_of_integrable hf'
  have hix := mp.integrable_comp_of_integrable hx
  have eq {u : (ι → ℝ) → ℝ} (hu : Integrable u (stdGaussianMeasure ι)) :
      (∫ g, u g ∂stdGaussianMeasure ι) =
        ∫ g, ∫ x, u (Function.update g i x) ∂gaussianReal 0 1 ∂stdGaussianMeasure ι := by
    have hm := hu.aestronglyMeasurable
    rw [← mp.map_eq] at hm
    conv_lhs => rw [← mp.map_eq, integral_map mp.measurable.aemeasurable hm]
    exact integral_prod _ (mp.integrable_comp_of_integrable hu)
  rw [eq hx, eq hf']
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae, hi'.prod_right_ae, hix.prod_right_ae] with g h h' hg
  simp only [Function.comp_apply, Function.update_self] at hg ⊢
  exact gaussian_ibp_real (hd g) h h' hg

variable {J : Type} [Fintype J] [DecidableEq J]

private noncomputable def seriesMat (B : ι → Matrix J J ℝ) (g : ι → ℝ) :=
  ∑ i, g i • B i

private noncomputable def trCL (J : Type) [Fintype J] [DecidableEq J] :=
  (Matrix.traceLinearMap J ℝ ℝ).toContinuousLinearMap

private lemma holder_half {p : ℝ≥0∞} (hp : p ≠ ∞) :
    ∃ q : ℝ≥0∞, q ≠ ∞ ∧ q.HolderTriple q p := by
  refine ⟨(p⁻¹ / 2)⁻¹, ?_, ⟨?_⟩⟩
  · simp [hp]
  · simp [ENNReal.add_halves]

private lemma coord_lp (i : ι) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun g : ι → ℝ => g i) p (stdGaussianMeasure ι) := by
  rw [← ENNReal.coe_toNNReal hp]
  exact (memLp_of_mem_interior_integrableExpSet (X := id)
    (μ := gaussianReal 0 1) (by simp) _).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)

private lemma series_lp (B : ι → Matrix J J ℝ) (n : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun g => seriesMat B g ^ n) p (stdGaussianMeasure ι) := by
  induction n generalizing p with
  | zero => simp only [pow_zero]; exact memLp_const _
  | succ n ih =>
    obtain ⟨q,hq,ht⟩ := holder_half hp
    have h : MemLp (seriesMat B) q (stdGaussianMeasure ι) :=
      memLp_finsetSum Finset.univ fun i _ =>
        (coord_lp i hq).smul (memLp_const (p := ∞) (B i))
    simp only [pow_succ]
    exact (ih hq).mul h

private noncomputable def trTerm (B : ι → Matrix J J ℝ) (n : ℕ) (i : ι) (g : ι → ℝ) :=
  Matrix.trace (B i * seriesMat B g ^ n)

private noncomputable def trDiff (B : ι → Matrix J J ℝ) (n : ℕ) (i : ι) (g : ι → ℝ) :=
  ∑ k ∈ Finset.range (n+1),
    Matrix.trace (B i * (seriesMat B g ^ (n-k) * B i * seriesMat B g ^ k))

private lemma trTerm_lp (B : ι → Matrix J J ℝ) (n : ℕ) (i : ι)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (trTerm B n i) p (stdGaussianMeasure ι) :=
  ((memLp_const (p := ∞) (B i)).mul (series_lp B n hp)).continuousLinearMap_comp (trCL J)

private lemma trDiff_int (B : ι → Matrix J J ℝ) (n : ℕ) (i : ι) :
    Integrable (trDiff B n i) (stdGaussianMeasure ι) := by
  refine integrable_sum_finset _ fun k _ => ?_
  have h := (series_lp B (n-k) (by simp : (2 : ℝ≥0∞) ≠ ∞)).mul (r := 2)
    (memLp_const (p := ∞) (B i))
  have h' := h.mul (r := 1) (series_lp B k (by simp : (2 : ℝ≥0∞) ≠ ∞))
  exact (((memLp_const (p := ∞) (B i)).mul (r := 1) h').continuousLinearMap_comp (trCL J)).integrable le_rfl

private lemma trTerm_deriv [DecidableEq ι] (B : ι → Matrix J J ℝ) (n : ℕ) (i : ι)
    (g : ι → ℝ) (x : ℝ) :
    HasDerivAt (fun y => trTerm B (n+1) i (Function.update g i y))
      (trDiff B n i (Function.update g i x)) x := by
  have hd : HasDerivAt (fun y => seriesMat B (Function.update g i y)) (B i) x := by
    have he (y : ℝ) : seriesMat B (Function.update g i y) =
        y • B i + ∑ j ∈ Finset.univ.erase i, g j • B j := by
      unfold seriesMat
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
    simp_rw [he]
    simpa using ((hasDerivAt_id' x).smul_const (B i)).add_const
      (∑ j ∈ Finset.univ.erase i, g j • B j)
  have h := (trCL J).hasFDerivAt.comp_hasDerivAt x ((hd.pow' (n+1)).const_mul (B i))
  change HasDerivAt _ (Matrix.trace (B i * ∑ k ∈ Finset.range (n+1),
    seriesMat B (Function.update g i x) ^ (n-k) * B i *
      seriesMat B (Function.update g i x) ^ k)) x at h
  rw [Finset.mul_sum, Matrix.trace_sum] at h
  exact h

private lemma conj_trace (U : unitary (Matrix J J ℝ)) (X : Matrix J J ℝ) :
    Matrix.trace (Unitary.conjStarAlgAut ℝ _ U X) = Matrix.trace X := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, U.property.1, one_mul]

private lemma conj_norm (U : unitary (Matrix J J ℝ)) (X : Matrix J J ℝ) :
    ‖Unitary.conjStarAlgAut ℝ _ U X‖ = ‖X‖ := by
  rw [Unitary.conjStarAlgAut_apply]
  exact (CStarRing.norm_mul_coe_unitary _ (star U)).trans (CStarRing.norm_coe_unitary_mul U X)

private lemma diagonalize {X : Matrix J J ℝ} (h : X.IsHermitian) :
    ∃ (U : unitary (Matrix J J ℝ)) (d : J → ℝ),
      Unitary.conjStarAlgAut ℝ _ U X = Matrix.diagonal d := by
  refine ⟨star h.eigenvectorUnitary, h.eigenvalues, ?_⟩
  rw [← Unitary.conjStarAlgAut_symm]
  apply (Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary).symm_apply_eq.mpr
  simpa using h.spectral_theorem

private lemma cross_power (a b : ℝ) {r s n : ℕ} (hrs : r+s = 2*n) :
    a ^ r * b ^ s + b ^ r * a ^ s ≤ a ^ (2*n) + b ^ (2*n) := by
  have hh : 0 ≤ (|a|^r - |b|^r) * (|a|^s - |b|^s) := by
    rcases le_total |a| |b| with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
      (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
  have eq (x : ℝ) : |x| ^ r * |x| ^ s = x ^ (2*n) := by
    rw [← pow_add, hrs, pow_mul, sq_abs, pow_mul]
  have h1 := le_abs_self (a ^ r * b ^ s)
  have h2 := le_abs_self (b ^ r * a ^ s)
  simp only [abs_mul, abs_pow] at h1 h2
  linarith [eq a, eq b]

private lemma trace_diag_cross (B : Matrix J J ℝ) (d : J → ℝ) (r s : ℕ) :
    Matrix.trace (B * (Matrix.diagonal d ^ r * B * Matrix.diagonal d ^ s)) =
      ∑ i, ∑ j, B i j * B j i * (d j ^ r * d i ^ s) := by
  rw [Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.pow_apply, Pi.pow_apply]
  ring

private lemma trace_cross {B X : Matrix J J ℝ} (hb : B.IsHermitian) (hx : X.IsHermitian)
    {r s n : ℕ} (hrs : r+s = 2*n) :
    Matrix.trace (B * (X ^ r * B * X ^ s)) ≤ Matrix.trace (B ^ 2 * X ^ (2*n)) := by
  obtain ⟨U,d,hd⟩ := diagonalize hx
  let C := Unitary.conjStarAlgAut ℝ _ U B
  have hc : star C = C := by
    unfold C
    rw [← map_star, show star B = B from hb]
  have hsym (i j) : C j i = C i j := by
    simpa [Matrix.star_apply] using congrArg (fun M : Matrix J J ℝ => M i j) hc
  rw [← conj_trace U, ← conj_trace U (B ^ 2 * X ^ (2*n))]
  simp only [map_mul, map_pow, hd]
  change Matrix.trace (C * (_ * C * _)) ≤ Matrix.trace (C ^ 2 * _)
  rw [trace_diag_cross, show C ^ 2 * Matrix.diagonal d ^ (2*n) =
    C * (Matrix.diagonal d ^ 0 * C * Matrix.diagonal d ^ (2*n)) by simp [sq, Matrix.mul_assoc],
    trace_diag_cross]
  let f (i j : J) := C i j * C j i * (d j ^ r * d i ^ s)
  let g (i j : J) := C i j * C j i * (d j ^ 0 * d i ^ (2*n))
  have symmSum (w : J → J → ℝ) :
      2 * (∑ i, ∑ j, w i j) = ∑ i, ∑ j, (w i j + w j i) := by
    simp only [Finset.sum_add_distrib, two_mul]
    rw [Finset.sum_comm (f := fun i j => w j i)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [symmSum f, symmSum g]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  unfold f g
  rw [hsym i j, pow_zero, pow_zero, one_mul, one_mul, ← mul_add, ← mul_add, add_comm (d i ^ (2*n))]
  exact mul_le_mul_of_nonneg_left (cross_power _ _ hrs) (mul_self_nonneg _)

private lemma trace_variance (V : Matrix J J ℝ) {X : Matrix J J ℝ} (hx : X.IsHermitian)
    (n : ℕ) :
    Matrix.trace (V * X ^ (2*n)) ≤ ‖V‖ * Matrix.trace (X ^ (2*n)) := by
  obtain ⟨U,d,hd⟩ := diagonalize hx
  rw [← conj_trace U, ← conj_trace U (X ^ (2*n)), ← conj_norm U V, map_mul, map_pow, hd,
    Matrix.diagonal_pow, Matrix.trace_diagonal, Finset.mul_sum, Matrix.trace]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Pi.pow_apply, pow_mul]
  have hentry := Matrix.norm_apply_le_l2_opNorm (Unitary.conjStarAlgAut ℝ _ U V) i i
  rw [Real.norm_eq_abs] at hentry
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hentry) (pow_nonneg (sq_nonneg _) _)

private lemma trDiff_le (B : ι → Matrix J J ℝ) (hb : ∀ i, (B i).IsHermitian)
    (n : ℕ) (g : ι → ℝ) :
    (∑ i, trDiff B (2*n) i g) ≤
      ((2*n : ℕ) + 1 : ℝ) * ‖∑ i, B i ^ 2‖ * Matrix.trace (seriesMat B g ^ (2*n)) := by
  have hx : (seriesMat B g).IsHermitian := by
    change star (∑ i, g i • B i) = _
    simp only [star_sum, star_smul, star_trivial, show ∀ i, star (B i) = B i from hb]
    rfl
  calc
    _ ≤ ∑ i, ∑ _k ∈ Finset.range (2*n+1), Matrix.trace (B i ^ 2 * seriesMat B g ^ (2*n)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k hk =>
        trace_cross (hb i) hx (Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ = ((2*n : ℕ) + 1 : ℝ) * Matrix.trace ((∑ i, B i ^ 2) * seriesMat B g ^ (2*n)) := by
      rw [Finset.sum_mul, Matrix.trace_sum]
      simp [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (trace_variance _ hx n) (by positivity)

private lemma trMoment_int (B : ι → Matrix J J ℝ) (n : ℕ) :
    Integrable (fun g => Matrix.trace (seriesMat B g ^ n)) (stdGaussianMeasure ι) :=
  ((series_lp B n ENNReal.one_ne_top).continuousLinearMap_comp (trCL J)).integrable le_rfl

/-- Gaussian integration by parts on each coordinate of the odd matrix power. -/
private lemma trMoment_step (B : ι → Matrix J J ℝ) (hb : ∀ i, (B i).IsHermitian)
    (n : ℕ) :
    (∫ g, Matrix.trace (seriesMat B g ^ (2*(n+1))) ∂stdGaussianMeasure ι) ≤
      ((2*n : ℕ) + 1 : ℝ) * ‖∑ i, B i ^ 2‖ *
        ∫ g, Matrix.trace (seriesMat B g ^ (2*n)) ∂stdGaussianMeasure ι := by
  classical
  have he (g) : Matrix.trace (seriesMat B g ^ (2*(n+1))) =
      ∑ i, g i * trTerm B (2*n+1) i g := by
    rw [show 2*(n+1) = (2*n+1)+1 by omega, pow_succ']
    unfold trTerm seriesMat
    rw [Finset.sum_mul, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hi (i : ι) : Integrable (fun g => g i * trTerm B (2*n+1) i g) (stdGaussianMeasure ι) :=
    ((coord_lp i (by simp : (2 : ℝ≥0∞) ≠ ∞)).mul (r := 1)
      (trTerm_lp B _ i (by simp : (2 : ℝ≥0∞) ≠ ∞))).integrable le_rfl
  have eq (i) := gaussian_ibp i (trTerm_deriv B (2*n) i)
    ((trTerm_lp B _ i ENNReal.one_ne_top).integrable le_rfl) (trDiff_int B _ i) (hi i)
  simp_rw [he]
  rw [integral_sum_finset Finset.univ (fun i _ => hi i)]
  simp_rw [eq]
  rw [← integral_sum_finset Finset.univ (fun i _ => trDiff_int B (2*n) i),
    ← integral_const_mul]
  exact integral_mono (integrable_sum_finset _ fun i _ => trDiff_int B _ i)
    ((trMoment_int B _).const_mul _) (trDiff_le B hb n)

private lemma trMoment_bound (B : ι → Matrix J J ℝ) (hb : ∀ i, (B i).IsHermitian)
    (n : ℕ) :
    (∫ g, Matrix.trace (seriesMat B g ^ (2*n)) ∂stdGaussianMeasure ι) ≤
      Fintype.card J * ((2*n).factorial : ℝ) * (‖∑ i, B i ^ 2‖ / 2) ^ n / n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (trMoment_step B hb n).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
    apply le_of_eq
    rw [show 2*(n+1) = (2*n+1)+1 by omega, Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n), Nat.factorial_succ n, pow_succ]
    push_cast
    field_simp
    ring

private lemma psd_pow_trace {X : Matrix J J ℝ} (hx : X.PosSemidef) (n : ℕ) (hn : n ≠ 0) :
    ‖X‖ ^ n ≤ Matrix.trace (X ^ n) := by
  let U := hx.isHermitian.eigenvectorUnitary
  let d := hx.isHermitian.eigenvalues
  have he : X = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal d) := by
    simpa [U,d] using hx.isHermitian.spectral_theorem
  have hd : ∀ i, 0 ≤ d i := hx.eigenvalues_nonneg
  rw [he, ← map_pow, conj_norm, conj_trace, Matrix.diagonal_pow, Matrix.trace_diagonal]
  have hs : 0 ≤ ∑ i, d i ^ n := Finset.sum_nonneg fun i _ => pow_nonneg (hd i) _
  let C := (∑ i, d i ^ n) ^ (1 / (n : ℝ))
  have cp : 0 ≤ C := by unfold C; positivity
  have ce : C ^ n = ∑ i, d i ^ n := by
    unfold C
    rw [← Real.rpow_mul_natCast hs, one_div, inv_mul_cancel₀ (by positivity),
      Real.rpow_one]
  change ‖Matrix.diagonal d‖ ^ n ≤ ∑ i, d i ^ n
  rw [← ce]
  refine pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_diagonal_le _ cp
    (fun i j h => Matrix.diagonal_apply_ne _ h) fun i => ?_) _
  rw [Matrix.diagonal_apply_eq]
  refine ⟨hd i, le_of_pow_le_pow_left₀ hn cp ?_⟩
  rw [ce]
  exact Finset.single_le_sum (fun j _ => pow_nonneg (hd j) n) (Finset.mem_univ i)

variable {K : Type} [Fintype K] [DecidableEq K]

private noncomputable def dilation (X : Matrix J K ℝ) : Matrix (J ⊕ K) (J ⊕ K) ℝ :=
  Matrix.fromBlocks 0 X Xᵀ 0

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
private lemma dilation_sym (X : Matrix J K ℝ) : (dilation X).IsHermitian := by
  unfold Matrix.IsHermitian dilation
  rw [Matrix.fromBlocks_conjTranspose]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma dilation_sq (X : Matrix J K ℝ) : dilation X ^ 2 =
    Matrix.fromBlocks (X * Xᵀ) 0 0 (Xᵀ * X) := by
  simp [dilation, sq, Matrix.fromBlocks_multiply]

private lemma dilation_trace (X : Matrix J K ℝ) (n : ℕ) (hn : n ≠ 0) :
    2 * ‖X‖ ^ (2*n) ≤ Matrix.trace (dilation X ^ (2*n)) := by
  have hl := psd_pow_trace (Matrix.posSemidef_self_mul_conjTranspose X) n hn
  have hr := psd_pow_trace (Matrix.posSemidef_conjTranspose_mul_self X) n hn
  have ht : Xᴴ = Xᵀ := by ext; simp
  rw [ht, l2_opNorm_mul_transpose] at hl
  rw [ht, l2_opNorm_transpose_mul] at hr
  rw [pow_mul, pow_mul, dilation_sq, Matrix.fromBlocks_diagonal_pow, Matrix.trace_fromBlocks,
    two_mul]
  exact add_le_add hl hr

private lemma dilation_variance (B : ι → Matrix J K ℝ) :
    ‖∑ i, dilation (B i) ^ 2‖ = matrixVarianceParam B := by
  have he : ∑ i, dilation (B i) ^ 2 =
      Matrix.fromBlocks (∑ i, B i * (B i)ᵀ) 0 0 (∑ i, (B i)ᵀ * B i) := by
    ext (i|i) (j|j) <;> simp [Matrix.sum_apply, dilation_sq]
  rw [he, l2_opNorm_fromBlocks_diag]
  rfl

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
private lemma dilation_series (B : ι → Matrix J K ℝ) (g : ι → ℝ) :
    seriesMat (fun i => dilation (B i)) g = dilation (∑ i, g i • B i) := by
  ext (i|i) (j|j) <;> simp [seriesMat, dilation, Matrix.sum_apply]

private lemma rect_moment (B : ι → Matrix J K ℝ)
    (hd : 2 ≤ Fintype.card J + Fintype.card K) (n : ℕ) :
    2 * (∫ g, ‖∑ i, g i • B i‖ ∂stdGaussianMeasure ι) ^ (2*n) ≤
      ((Fintype.card J : ℝ) + Fintype.card K) * ((2*n).factorial : ℝ) *
        (matrixVarianceParam B / 2) ^ n / n.factorial := by
  classical
  by_cases hn : n = 0
  · subst n
    simpa using (show (2 : ℝ) ≤ Fintype.card J + (Fintype.card K : ℝ) by exact_mod_cast hd)
  let A := fun i => dilation (B i)
  let f := fun g : ι → ℝ => ‖∑ i, g i • B i‖
  let R := fun g => Matrix.trace (seriesMat A g ^ (2*n))
  have hr : Integrable R (stdGaussianMeasure ι) := trMoment_int A _
  have hpt (g) : 2 * (f g) ^ (2*n) ≤ R g := by
    unfold R A f
    rw [dilation_series]
    exact dilation_trace _ n hn
  have hi : Integrable f (stdGaussianMeasure ι) :=
    (integrable_sum_finset_vec Finset.univ fun i _ =>
      (integrable_coord_stdGaussian i).smul_const (B i)).norm
  have hi' : Integrable (fun g => (f g) ^ (2*n)) (stdGaussianMeasure ι) := by
    refine hr.mono' (hi.aestronglyMeasurable.pow _) (Eventually.of_forall fun g => ?_)
    have hx : 0 ≤ f g := norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx _)]
    linarith [hpt g, pow_nonneg hx (2*n)]
  have hj := (convexOn_pow (𝕜 := ℝ) (2*n)).map_integral_le (by fun_prop) isClosed_Ici
    (Eventually.of_forall fun g => show 0 ≤ f g from norm_nonneg _) hi hi'
  have ht := trMoment_bound A (fun i => dilation_sym _) n
  rw [Fintype.card_sum, Nat.cast_add, show ‖∑ i, A i ^ 2‖ = _ from dilation_variance B] at ht
  refine (mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℝ) ≤ 2)).trans (le_trans ?_ ht)
  rw [← integral_const_mul]
  exact integral_mono (hi'.const_mul _) hr hpt

/-- Summing the even moments controls twice the hyperbolic cosine. This keeps
the full dimension factor, including when one rectangular index type is empty. -/
private lemma gaussian_series_scalar {m v d : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (mom : ∀ n : ℕ, 2 * m ^ (2*n) ≤
      d * ((2*n).factorial : ℝ) * (v / 2) ^ n / n.factorial) :
    m ≤ Real.sqrt (2 * v * Real.log d) := by
  rcases hv.eq_or_lt with h | h
  · subst v
    have hh := mom 1
    norm_num at hh ⊢
    nlinarith
  let t := m / v
  have hc : 2 * Real.cosh (t * m) ≤ d * Real.exp (t ^ 2 * (v / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    refine hasSum_le (fun n => ?_) ((Real.hasSum_cosh (t*m)).mul_left 2)
      ((NormedSpace.expSeries_div_hasSum_exp _).mul_left d)
    have ht : 0 ≤ t ^ (2*n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    calc
      _ = t ^ (2*n) / ((2*n).factorial : ℝ) * (2 * m ^ (2*n)) := by
        rw [mul_pow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mom n)
        (div_nonneg ht (by positivity : (0 : ℝ) ≤ (2*n).factorial))).trans (le_of_eq (by
          rw [mul_pow, ← pow_mul]
          field_simp))
  rw [Real.cosh_eq] at hc
  have he : Real.exp (t*m) ≤ Real.exp (Real.log d + t ^ 2 * (v / 2)) := by
    rw [Real.exp_add, Real.exp_log hd]
    linarith [Real.exp_pos (-(t*m))]
  rw [Real.exp_le_exp] at he
  unfold t at he
  field_simp at he
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Rectangular matrix Gaussian series with the exact logarithmic dimension term. -/
theorem troppMGS_unconditional : TroppMGS := by
  constructor
  intro ι J K _ _ _ _ _ hd B
  have hd' : (2 : ℝ) ≤ Fintype.card J + (Fintype.card K : ℝ) := by exact_mod_cast hd
  exact gaussian_series_scalar (by linarith : 0 < (Fintype.card J : ℝ) + Fintype.card K)
    (by unfold matrixVarianceParam; positivity) (rect_moment B hd)

end GaussianTraceMoments

/-! ### Unconditional statistical guarantees -/

/-- Uniform weighted SoS width for all odd degrees. -/
theorem theorem1_unconditional {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {W : ScopeSet d (2 * r + 1) → ℝ} (hW : IsProbDist W) :
    ∫ g : ScopeSet d (2 * r + 1) → ℝ, sosWidth W g
        ∂(stdGaussianMeasure (ScopeSet d (2 * r + 1))) ≤
      14 * (d : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) :=
  theorem1_uniform_weighted_sos_width hd hr hW
    grothendieckBound_unconditional troppMGS_unconditional

/-- Soundness and semi-random refutation for odd XOR. -/
theorem corollary1_semirandom_odd_k_xor_unconditional {d r m : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (e : Fin m → ScopeSet d (2 * r + 1))
    {ε δ_fail : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ_fail) (hδ1 : δ_fail < 1)
    (hm_ge :
      (196 * Real.pi * Real.sqrt (d : ℝ) * (hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ)) +
        4 * Real.log (1 / δ_fail)) / ε ^ 2 ≤ (m : ℝ)) :
    (∀ ξ, xorVal e ξ ≤ xorAlg e ξ) ∧
    1 - δ_fail ≤ (rademacherMeasure m).real { ξ | xorAlg e ξ ≤ 1 / 2 + ε / 2 } ∧
    ∀ algHat : (Fin m → Bool) → ℝ,
      (∀ ξ, xorAlg e ξ ≤ algHat ξ ∧ algHat ξ ≤ xorAlg e ξ + ε / 2) →
      (∀ ξ, xorVal e ξ ≤ algHat ξ) ∧
      1 - δ_fail ≤ (rademacherMeasure m).real { ξ | algHat ξ ≤ 1 / 2 + ε } :=
  corollary1_semirandom_odd_k_xor hd hr hm e hε hδ0 hδ1 hm_ge
    grothendieckBound_unconditional troppMGS_unconditional

/-- Privacy and simultaneous accuracy for odd-degree marginals. -/
theorem theorem2_odd_k_marginals_unconditional {d r n : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : 1 ≤ n)
    {ε δ α β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    let k := 2 * r + 1
    DPTheory.ApproxDP (boostingMech d r n hd hr ε δ α β hα0) DPTheory.HammingAdj ε δ ∧
    ((3 * 10 ^ 7 * Real.sqrt (Real.log (1 / δ)) / (ε * α ^ 2)) *
        (((k : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((hCard d r : ℝ) * Real.log (2 * (hCard d r : ℝ))) *
            (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2)) +
          (α * (k : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) +
            Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ)))) *
            Real.sqrt (Real.log (96 * (k : ℝ) * Real.log (2 * (d : ℝ)) / β))) ≤ (n : ℝ) →
      ∀ D : Fin n → (Fin d → Bool),
        1 - β ≤
          (boostingMech d r n hd hr ε δ α β hα0 D).real
            { Tbar |
              (∀ U : ScopeSet d k, |Tbar U - empiricalParity D U| ≤ α) ∧
              (∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ k) (b : Fin d → Bool),
                |fourierMarginal Tbar S_q hS_q b - marginalQuery D S_q b| ≤ α) }) :=
  theorem2_odd_k_marginals hd hr hn hε0 hε1 hδ0 hδ1 hα0 hα1 hβ0 hβ1
    grothendieckBound_unconditional troppMGS_unconditional borellTIS_unconditional

/-- Privacy and simultaneous accuracy for three-way marginals. -/
theorem theorem2_vadhan_7_9_unconditional {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {ε δ α β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    DPTheory.ApproxDP (boostingMech d 1 n hd le_rfl ε δ α β hα0) DPTheory.HammingAdj ε δ ∧
    ((2 * 10 ^ 8 * Real.sqrt (Real.log (1 / δ)) / (ε * α ^ 2)) *
        ((d : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (2 * (d : ℝ))) ^ 2 +
          (α * (Real.log (2 * (d : ℝ))) ^ ((3 : ℝ) / 2) + Real.sqrt (Real.log (2 * (d : ℝ)))) *
            Real.sqrt (Real.log (288 * Real.log (2 * (d : ℝ)) / β))) ≤ (n : ℝ) →
      ∀ D : Fin n → (Fin d → Bool),
        1 - β ≤
          (boostingMech d 1 n hd le_rfl ε δ α β hα0 D).real
            { Tbar |
              (∀ U : ScopeSet d 3, |Tbar U - empiricalParity D U| ≤ α) ∧
              (∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ 3) (b : Fin d → Bool),
                |fourierMarginal Tbar S_q hS_q b - marginalQuery D S_q b| ≤ α) }) :=
  theorem2_vadhan_7_9 hd hn hε0 hε1 hδ0 hδ1 hα0 hα1 hβ0 hβ1
    grothendieckBound_unconditional troppMGS_unconditional borellTIS_unconditional

/-- A sublinear sample schedule for the idealized private mechanism. -/
theorem theorem2_vadhan_7_9_sublinear_o_d_unconditional :
    let δ : ℕ → ℝ := fun d => Real.exp (-(Real.log (d : ℝ)) ^ 2)
    let α : ℕ → ℝ := fun d => (d : ℝ) ^ (-(1 : ℝ) / 10)
    let β : ℕ → ℝ := fun d => 1 / ((d : ℝ) ^ 2)
    ∃ n : ℕ → ℕ,
      (∀ (d : ℕ) (hd : 3 ≤ d),
        1 ≤ n d ∧
        let hα0 : 0 < α d := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < d)) _
        DPTheory.ApproxDP (boostingMech d 1 (n d) (by omega) le_rfl 1 (δ d) (α d) (β d) hα0)
          DPTheory.HammingAdj 1 (δ d) ∧
        ∀ D : Fin (n d) → (Fin d → Bool),
          1 - β d ≤
            (boostingMech d 1 (n d) (by omega) le_rfl 1 (δ d) (α d) (β d) hα0 D).real
              { Tbar |
                (∀ U : ScopeSet d 3, |Tbar U - empiricalParity D U| ≤ α d) ∧
                (∀ (S_q : Finset (Fin d)) (hS_q : S_q.card ≤ 3) (b : Fin d → Bool),
                  |fourierMarginal Tbar S_q hS_q b - marginalQuery D S_q b| ≤ α d) }) ∧
      Filter.Tendsto (fun d : ℕ => (n d : ℝ) / (d : ℝ)) Filter.atTop (nhds 0) :=
  theorem2_vadhan_7_9_sublinear_o_d
    grothendieckBound_unconditional troppMGS_unconditional borellTIS_unconditional

/-- The full three-way scope witnesses width, XOR refutation and private accuracy. -/
theorem witness_theorem1_k3_d3_nontrivial_unconditional :
    let U : ScopeSet 3 3 := ⟨Finset.univ, by simp⟩
    let W : ScopeSet 3 3 → ℝ := fun V => if V = U then 1 else 0
    let e : Fin 2000000 → ScopeSet 3 3 := fun _ => U
    let n : ℕ := 10 ^ 14
    let D₀ : Fin n → (Fin 3 → Bool) := fun _ _ => true
    let α : ℝ := 1 / 4
    let accurate := fun (D : Fin n → (Fin 3 → Bool)) (Y : ScopeSet 3 3 → ℝ) =>
      ∀ V, |Y V - empiricalParity D V| ≤ α
    let M := boostingMech 3 1 n (by decide) le_rfl 1 (1 / 4) α (1 / 4) (by norm_num [α])
    U.val.card = 3 ∧ IsProbDist W ∧ InKSoS 3 3 2 (empiricalParity D₀) ∧
    (∫ g : ScopeSet 3 3 → ℝ, sosWidth (d := 3) (r := 1) W g
        ∂(stdGaussianMeasure (ScopeSet 3 3))) ≤
      20 * (3 : ℝ) ^ ((3 : ℝ) / 4) * Real.sqrt (Real.log (2 * 3)) ∧
    (∀ ξ, xorVal (d := 3) (r := 1) e ξ ≤ xorAlg (d := 3) (r := 1) e ξ) ∧
    1 - (1 / 4 : ℝ) ≤ (rademacherMeasure 2000000).real
      { ξ | xorAlg (d := 3) (r := 1) e ξ ≤ 1 / 2 + α / 2 } ∧
    α < 1 / 2 ∧ |(0 : ℝ) - empiricalParity D₀ U| = 1 ∧
    α < |(0 : ℝ) - empiricalParity D₀ U| ∧ ¬ accurate D₀ 0 ∧
    DPTheory.ProbApproxDP M DPTheory.HammingAdj 1 (1 / 4) ∧
    ∀ D, 1 - (1 / 4 : ℝ) ≤ (M D).real
      { Y | accurate D Y ∧ ∀ (S : Finset (Fin 3)) (hS : S.card ≤ 3) (b : Fin 3 → Bool),
          |fourierMarginal Y S hS b - marginalQuery D S b| ≤ α } :=
  witness_theorem1_k3_d3_nontrivial
    grothendieckBound_unconditional troppMGS_unconditional borellTIS_unconditional

end DPTheory.Paper01

/-! ### Section 7: Selected Axiom Prints & Exhaustive Automated Allowlist Gate -/

#print axioms DPTheory.Paper01.grothendieckBound_unconditional
#print axioms DPTheory.Paper01.borellTIS_unconditional
#print axioms DPTheory.Paper01.theorem1_unconditional
#print axioms DPTheory.Paper01.corollary1_semirandom_odd_k_xor_unconditional
#print axioms DPTheory.Paper01.theorem2_odd_k_marginals_unconditional
#print axioms DPTheory.Paper01.theorem2_vadhan_7_9_unconditional
#print axioms DPTheory.Paper01.theorem2_vadhan_7_9_sublinear_o_d_unconditional
#print axioms DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial_unconditional
#print axioms DPTheory.Paper01.troppMGS_unconditional
#print axioms DPTheory.Paper01.gaussian_max_bound
#print axioms DPTheory.Paper01.encodeScope_injective
#print axioms DPTheory.Paper01.peelAB_expectation_bound
#print axioms DPTheory.Paper01.peelAC_expectation_bound
#print axioms DPTheory.Paper01.weighted_sos_cauchy_schwarz
#print axioms DPTheory.Paper01.step3_pointwise_Z_sq_bound
#print axioms DPTheory.Paper01.measurePreserving_rot45Vec_stdGaussian
#print axioms DPTheory.Paper01.Xmat_rotation_decoupling
#print axioms DPTheory.Paper01.step4_jensen_decoupling_bound
#print axioms DPTheory.Paper01.contraction1_row_variance
#print axioms DPTheory.Paper01.contraction2_col_variance
#print axioms DPTheory.Paper01.contraction3_mixed_col_norm
#print axioms DPTheory.Paper01.contraction4_mixed_row_norm
#print axioms DPTheory.Paper01.matrixVarianceParam_YmatJ_le
#print axioms DPTheory.Paper01.theorem1_uniform_weighted_sos_width
#print axioms DPTheory.Paper01.theorem1_k3_bound
#print axioms DPTheory.Paper01.xorVal_eq_max_sat_fraction
#print axioms DPTheory.Paper01.xorVal_le_xorAlg
#print axioms DPTheory.Paper01.integral_abs_gaussianReal
#print axioms DPTheory.Paper01.rademacher_to_gaussian_comparison
#print axioms DPTheory.Paper01.mcdiarmid_rademacher
#print axioms DPTheory.Paper01.corollary1_semirandom_odd_k_xor
#print axioms DPTheory.Paper01.corollary1_k3_bound
#print axioms DPTheory.Paper01.zcdp_to_approxDP
#print axioms DPTheory.Paper01.pureDP_to_zcdp_pmf
#print axioms DPTheory.Paper01.renyiDiv_pi_gaussianReal
#print axioms DPTheory.Paper01.rdp_adaptive_compProd
#print axioms DPTheory.Paper01.zcdp_adaptive_compProd
#print axioms DPTheory.Paper01.zcdp_pi_comp
#print axioms DPTheory.Paper01.zcdp_adaptive_pi
#print axioms DPTheory.Paper01.approxDP_of_tvProb
#print axioms DPTheory.Paper01.inKSoS_empiricalParity
#print axioms DPTheory.Paper01.marginalQuery_eq_fourier
#print axioms DPTheory.Paper01.queryDraw_pureDP_and_zcdp
#print axioms DPTheory.Paper01.weighted_gaussian_zcdp
#print axioms DPTheory.Paper01.theorem2_zcdp_budget_and_approxDP_conversion
#print axioms DPTheory.Paper01.weighted_sos_projection_optimality
#print axioms DPTheory.Paper01.empirical_ramp_loss_le_eighth
#print axioms DPTheory.Paper01.coordMedian_isMedian
#print axioms DPTheory.Paper01.theorem2_boosting_median_accuracy
#print axioms DPTheory.Paper01.boostingTranscript_zcdp
#print axioms DPTheory.Paper01.boostingMech_approxDP
#print axioms DPTheory.Paper01.step1_empirical_ramp_loss_tail
#print axioms DPTheory.Paper01.hoeffding_lemma_finite
#print axioms DPTheory.Paper01.mcdiarmid_pmf_pi
#print axioms DPTheory.Paper01.rademacher_contraction_sup_aux
#print axioms DPTheory.Paper01.step2_generalization_tail
#print axioms DPTheory.Paper01.boostingMech_accuracy
#print axioms DPTheory.Paper01.theorem2_odd_k_marginals
#print axioms DPTheory.Paper01.theorem2_vadhan_7_9
#print axioms DPTheory.Paper01.theorem2_vadhan_7_9_sublinear_o_d
#print axioms DPTheory.Paper01.witness_theorem1_k3_d2
#print axioms DPTheory.Paper01.witness_corollary1_k3_concrete
#print axioms DPTheory.Paper01.witness_boostingMech_probApproxDP_unconditional
#print axioms DPTheory.Paper01.witness_theorem2_vadhan_7_9_concrete
#print axioms DPTheory.Paper01.neg_ctrl_zero_measure_not_probApproxDP_or_probZCDP
#print axioms DPTheory.Paper01.neg_ctrl_deterministic_empiricalParity_not_approxDP
#print axioms DPTheory.Paper01.neg_ctrl_outOfBounds_not_inKSoS

#print axioms DPTheory.Paper01.witness_theorem1_k3_d3_nontrivial

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (c, ci) in env.constants.map₂.toList do
    if ci.isUnsafe then
      throwError "Audit gate failed: unsafe declaration {c}"
    if ci.isPartial then
      throwError "Audit gate failed: partial declaration {c}"
    if Lean.isExtern env c then
      throwError "Audit gate failed: extern declaration {c}"
    if (Lean.Compiler.getImplementedBy? env c).isSome then
      throwError "Audit gate failed: implemented_by declaration {c}"
    match ci with
    | .axiomInfo _ =>
      if !allowed.contains c then
        throwError "Audit gate failed: custom axiom {c}"
    | .opaqueInfo _ =>
      throwError "Audit gate failed: opaque or partial declaration {c}"
    | _ => pure ()
    let axioms ← liftCoreM <| Lean.collectAxioms c
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Audit gate failed: {c} depends on disallowed axiom {ax}"
    checked := checked + 1
  if checked == 0 then
    throwError "Audit gate failed: no declarations checked"
  logInfo m!"Paper01_TwoTroppSoS automated audit gate PASSED: {checked} declarations checked; zero unsafe/partial/opaque/extern/implemented_by; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
