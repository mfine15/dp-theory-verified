# Paper 17 · Hostile Round 1 Lean 4 audit

**MAJOR REVISION — 0 P0, 7 P1, 5 P2.** The module compiles cleanly. The strongest results include the adaptive scalar Gaussian privacy proof, the Gaussian limit experiment, and the static cloud bound. The paper's complete adaptive composition, statistical consistency and private minimax claims do not follow from the current Lean statements. In particular, the theorem named for minimax Wasserstein risk can be applied without providing any distribution or mechanism.

P0 denotes a trust failure, compilation failure, or demonstrated invalidation of a guarded headline result. P1 denotes a material missing implication or incorrect identification with the paper. P2 denotes a narrower domain, test, or exposition problem. Each numbered finding counts once. The two TeX-only corrections are included in P2. I found no contradiction or impossible universal premise making the entire development vacuous.

In this report L refers to [Paper17_SyntheticInference.lean](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/Paper17_SyntheticInference.lean) and T to [paper3_synthetic_inference.tex](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/paper3_synthetic_inference.tex). Numbers are one-based source lines.

## Build and independent trust check

- SHA-256 before `29b398ae9b5672f873904ea5eb9388cabcff00281152ce4d4fe330f76228e53a`
- SHA-256 after  `29b398ae9b5672f873904ea5eb9388cabcff00281152ce4d4fe330f76228e53a`
- Lean toolchain `leanprover/lean4:v4.37.0`. The requested command exited **0**, with **0 errors and 0 warnings**. Output comprised 27 axiom prints and the gate message, with some lines wrapped. No leanchecker. No existing Lean, Lake configuration or source edits.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/Paper17_SyntheticInference.lean
```

The last theorem begins at L7769. The namespace closes at L7775. Only axiom prints and the gate follow. The final gate command starts at L7808 and its log ends at L7871, followed only by whitespace. For the independent run I copied the complete file byte for byte to /tmp, checked the prefix with cmp, appended a second command after the gate, and compiled that file. I traversed the entire constant table, excluding constants with an imported module index. This differs from the internal map₂ traversal and uses no namespace filter or compiler exemptions. I checked every constant's safety, kind, extern and implementation metadata and collected its transitive axioms individually. The independent pass exited 0. Appendix B contains all 446 distinct names, including 169 with private prefixes. The count includes generated declarations.

| Transitive axiom set | Count |
|---|---:|
| Empty | 3 |
| propext | 94 |
| propext, Quot.sound | 2 |
| propext, Classical.choice, Quot.sound | 347 |

Zero unsafe, partial, opaque, implemented_by, extern or local axiom declarations. Zero dependencies on sorryAx or any other unapproved axiom. Source inspection also found no proof holes or native_decide. The audit checks the elaborated environment and dependencies, without claiming independent kernel replay.

## Material findings

### P1-1 · Theorem 1(1) stops before the mixed transcript

**L1195–1429, 1712–2493, 2696–2735 vs T283–305, 372–396, 418–516.** The privacy theorem takes scalar history-measurable queries and a universal pathwise budget. It does not construct the vector strategy release from clipped contributions, the public normalizer, participation and C. The telescoping and two sensitivity bounds prove separate numerical steps. There is no interleaved Select/Gate experiment, Blackwell simulation or tensor-product conclusion. The Poisson theorem proves one orientation of a single mixture bound, q f(t) + (1−q)(1−t), with no symmetric amplification operator, adaptive envelope reduction or composition. Hidden random allocation is absent.

For replace-one, two records can have different separated supports. At b=2 the supports {0} and {1} each qualify, while their union fails IsBMinSep. Apply the strategy bound separately to each record and use the triangle inequality after applying C, or impose a shared schedule. Prove the resulting budget for the actual transcript, then supply the selection and sampling composition theorems. Until then label these as component results.

### P1-2 · Theorem 1(3) changes the splitting law

**L2737–2934 vs T403–414, 548–555.** Replacement uses the first and last blocks of a fixed vector. Add/remove uses a deterministic predicate on values, which may depend on sensitive content. Probe C proves that a multiset of two identical values can never give a shard of size one. Independent Bernoulli assignment gives that event probability 2p(1−p) for 0 < p < 1. Calling the predicate coupled i.i.d. coins at L2849–2854 is incorrect for untagged duplicates.

The parallel privacy proofs work for their fixed splits. They require a continuous valid curve and private shard mechanisms, return the privacy guarantee for the final Y output, and do not explicitly release a pair (workload, answer). The postprocessing theorem correctly covers arbitrary measurable probability kernels. Neither a fixed public row count nor a random partition is constructed. Prove the random permutation mixture and occurrence-indexed Bernoulli coupling, including removal of the extra coin and averaging over shared randomness. Model the joint release where needed. Keep privacy under deterministic routing separate from statistical independence.

### P1-3 · Theorem 2 omits deterministic and multivariate steps beyond the disclosed limit bridge

**L45–51, 70–78, 3078–3147, 3412–3420, 3843–3854 vs T602–670, 673–790, 817–855, 957–974.** The scope claims an exact Taylor expansion and orthogonal score decomposition. The Taylor lemma assumes the unscaled remainder estimate in hrem, divides by √lMin and rearranges. It has no score, root, derivative or inverse Hessian. The covariance lemma defines the total by addition and subtracts a summand for arbitrary matrices. There is no construction of an orthogonal projection or proof of a vanishing cross covariance. The Z+U theorem inputs 2/n and 1/n by definition, without a fair-sign model or measured and unmeasured projections. The Hotelling F conclusion for B>p is absent even as a Gaussian limit identity.

The CLT/Slutsky omission is disclosed. These additional steps need proofs or their own exclusions. Build the actual score and remainder equations, derive covariance splitting and fair-sign moments, and connect studentPivot to the limit experiment. Add a separate multivariate theorem or explicitly restrict coverage to scalar contrasts.

### P1-4 · Proposition 1 proves continuity of a formula without the diagnostic

**L4470–4610 vs T1066–1125.** The Schur minimizer proof is real matrix algebra under symmetry, two-sided inverse and PSD assumptions. The consistency theorem assumes deterministic convergence of all three matrices, invertible limiting G and positive limiting trace M. It neither derives moment convergence from weak convergence and uniform integrability nor concludes convergence in probability of the L² infimum. The link from actual score moments to the objective and residual is absent. Probe F applies consistency with G=M=[1], C=[2]. The residual trace is −3 and Lean's real square root returns zero. This cannot be a joint moment matrix.

The singular example proves 1 ≤ 1+a₀² and pointwise cancellation for a single δ≠0. It constructs no convergent sequence of laws. The two Part (2) results respectively fit an affine function and retrieve y, xy from a vector. They do not exhibit normalized diagnostic values alongside nonzero missing variance, bias or mismatched covariance in the same model. Construct the moment matrices, establish block positivity and denominator conditions, prove the infimum identity and probabilistic passage, and give joint model witnesses.

### P1-5 · Lemma 1 assumes major statistical identities

**L5345–5427, 5622–5738 vs T1155–1238, 1334–1348.** The proof genuinely applies Hamming privacy to individual replacements, bounds differences by χ² and Cauchy–Schwarz, averages, and optimizes. Pairwise comparison before averaging is a valid alternative to bounding the divergence of a mixture. The risk and prior moments are tied to integrals and several integrability conditions are explicit. However s and ρ_pi are free functions. No density derivative identifies either score. The full weighted IBP equation hZ_ibp and the integrated ghost zero and second-moment estimates hghost_zero and hghost_sq are hypotheses. The latter already packages independence, replacement-law invariance and Fisher domination for the estimator. These go beyond the disclosed product IBP gap.

The one-dimensional normalization and smooth IBP calculations are useful. cosinePrior_fisherInfo_eq integrates the simplified sine-square expression only. cosinePriorScore is never used after its definition. Prove the score-density identity almost everywhere, the connection to J, and the ghost identities from primitive model assumptions. The prior endpoints have zero density, so use an interior identity and an a.e. argument. State the present theorem as conditional contraction until these steps are supplied.

### P1-6 · Theorem 3(1) has no minimax risk in its type

**L5622–5627, 5781–5798, 5881–5890, 6053–6246, 7643–7664 vs T1261–1276, 1332–1399.** The theorem takes arbitrary positive reals rⱼ, assumes hVT and hFVT, and concludes the constant-factor expression is bounded by √Σrⱼ. The arithmetic is substantive and matches the stated constant. No M, GDP predicate, sampling law, estimator, prior, expected W₁² or supremum occurs. classical_van_trees_of_cs likewise takes the decisive score inequality as input. Even granting product IBP, the reduction from output laws to estimator risks and the Bayes-to-worst-case comparison are missing.

Probe E uses d=n=μ=1, R=2π, r=1, with a strictly positive privacy numerator and no statistical objects. The shipped witness uses r=10 and its positive part vanishes. Neither application proves anything about a private release. Rename the arithmetic lemma, define the output kernel and risk with appropriate measurability and moment guards, instantiate both inequalities, and prove Σrⱼ ≤ sup E[W₁²] on the localized family. Treat infinite risk explicitly.

### P1-7 · Theorem 3(3) leaves the private estimator's utility uncontrolled

**L6611–6625, 6791–6800, 6812–6826, 6901–6909, 7224–7241 vs T1291–1311, 1435–1498.** Grönwall is a pathwise endpoint estimate with differentiability and continuity assumptions. The coupling, expectation, and marginal-law identification needed for the W₁ bound are absent. The Pythagorean lemma assumes the integrated cross term is zero. It does not derive this from conditional expectation. Probe D discharges it for any three functions under the zero measure, a valid integral identity with no statistical interpretation.

The clipped mean mechanism has genuine replace-one GDP with noise scale 2C/(nμ). The cloud theorem fixes an arbitrary deterministic μhat and integrates over particles only. It proves exact Gaussian W₁ and χ² formulas, derives coordinate second moments, proves integrability and obtains √(d/M)+‖μhat−μ‖. A shift arbitrarily far from the target qualifies. No theorem averages over data and private noise, controls clipping bias or proves the claimed localized rate or χ² convergence. At d=100 and M=10000, 0.1 plus an uncontrolled error does not certify error ≤5. Establish the private mean risk and integrate over the joint law. State the general flow coupling separately. Excluding external DP-SCO rates alone does not cover these omissions.

## Narrower findings

### P2-1 · Domain guards matter for totalized definitions

**L2959–2969, 3357–3363, 5781–5798.** Probe A proves wasserstein1 P 0 = 0 for every probability P in dimension one. Constant tests make the supremum unbounded, and real sSup returns zero. Even for probabilities, comparing a finite-first-moment law to an infinite-first-moment law with signed truncated norm tests gives an unbounded set by monotone convergence. The latter is a mathematical observation, separate from the compiled zero-measure test. Bochner integrals in meanVec and ipmLin can also default to zero outside their integrability domain. Require probability and finite first moments at the interface or use an extended distance. The Gaussian and finite-cloud uses checked here have the needed guards or proofs.

Probe G yields studentPivot=0 for two identical estimates of one, truth zero and contrast one, because the denominator vanishes. The fixed-bias theorem uses the undivided event |X| ≤ qD. Equivalence with a pivot event requires positive D. Guard finite-sample applications. The Gaussian proofs establish a.s. positivity for B≥2.

### P2-2 · Static barrier and discretization claims need exact boundaries

**L6253–6600, 7056–7065, 7224–7241 vs T1277–1289, 1314–1326.** The static result handles nonzero shifts and normalized nonnegative weights chosen as functions of the Gaussian cloud with integrable IPM. The projection bound is pointwise and the Gaussian maximum estimate handles M=1. It yields the correct exp(‖μ‖²/8)=exp(KL/4) threshold. Independent algorithm randomness is easy to accommodate by integrating the pointwise bound, but the stated theorem has no extra randomness. The W₂ equality is absent. Remark 4 gives a useful union-of-balls lower bound at each radius. The Gaussian centered-ball extremum, χ² CDF reduction and numerical floors are absent. State those boundaries or supply corollaries.

### P2-3 · Witness and control labels overstate what was tested

**L7283–7771.** The nine witnesses establish that particular applications elaborate. Several use constants, zero information or already simplified arithmetic. The fourth control tests exact total count, and the fifth tests a rescaled ensemble law. Neither directly implements its broader label. Add a nonconstant pure-DP channel, an informative contraction instance with rJ<1, an actual randomized split and a private risk witness. Keep the existing controls as regression tests.

### P2-4 · TeX squares a potentially negative lower bound

**T1225–1236 vs L5277–5311.** The displayed squared inequality for arbitrary nonnegative weights is false. With a constant channel, κ=0, standard normal prior and a constant estimator √3, r=4 and J=1. For a=λ=n=1 the unsquared inequality reads −1 ≤ 0 and the squared version reads 1 ≤ 0. Probe I verifies the numerical failure. Choose the positive-part weights before squaring, as Lean does. This fixes the source proof without changing the final bound.

### P2-5 · TeX reverses the IPM implication

**T1285 vs L5881.** Small W₁ implies small linear IPM. The converse in the parenthetical fails. For an example within the static experiment, take d=1, μ=1, and select the particle nearest to one. Its expected absolute distance to one tends to zero by full support and domination by |Z₁−1|. The output is a point mass. Its W₁ distance to N(1,1) is at least √(2/π)>1/2 for every realization. Reverse the implication in the text. The lower bound remains valid for either accuracy requirement.

## Proof checks that survived the audit

- **Gaussian curves and pure DP, L375–683, 819–1040, 1446–1699.** gaussianTradeoff is the actual testing tradeoff for shifted standard normals. The likelihood-ratio proof establishes the quantile formula on the interior, and separate endpoint proofs avoid inverse-CDF conventions there. The real and vector equal-variance results exclude zero variance and use absolute or Euclidean separation over standard deviation. Symmetry handles the orientation of FDP. The exact curve comparison is an iff for nonnegative μ. ProbPureDP.toProbFDP_gaussian uses symmetry of adjacency, normalized outputs and ε≥0 to give both the sharp and linear calibrations. The centering identities at L1162–1178 cover the two indicator endpoints and cancellation for replacements.
- **Adaptive proof, L1712–2493.** Recursive bind appends a genuine Gaussian coordinate with a measurable mean depending on the strict prefix. Probability is proved at L1771. At L1823, under the y-law, the x-law has density exp(M−V/2). M sums predictable standardized shifts times centered standardized innovations, V sums squared shifts. The positive sign in exp(itM+t²V/2) is correct. The induction extends prefixes by zero to inherit the budget, evaluates the last innovation's Gaussian characteristic function and bounds the complex modulus by exp(t²μ²/2). L2097–2194 checks integrability through the bind calculation. For μ>0 the pair-specific virtual coordinate adds exactly μ²−V to V. Characteristic-function uniqueness gives the padded M law N(0,μ²). The reverse likelihood statistic μ−M/μ, absolute continuity at test size zero, and projection to the original prefix handle the required direction. For μ=0 every prefix can be extended and each shift vanishes. No conditioning on a random terminal variance as if it were independent. GDP is a lower guarantee on the projected tradeoff, with possible slack.
- **BandMF, L1317–1438.** Disjoint active column supports remove cross terms. The column bound plus a single unit trajectory at any selected column gives sharpness for the stated separation class with a nonempty coordinate space and an available column. The b=2 example gets √2, including the off-diagonal entry. Invertibility is unnecessary for these norm identities. The filter and replacement Cauchy–Schwarz bounds give the correct factors under their inputs.
- **Limit experiment, L3152–3802.** cochran_mean_var_indep proves a product-law equality via joint characteristic functions of the mean and centered vector. The denominator law is defined as actual iid Gaussian sample variance. This is a legitimate construction of Student t. There is no separate identification with a library χ² density. ensemble_limit_pivot_law_eq proves the scaled noncentral law with ξ=δ/√(γ+1/B). Positivity and the strict centered-interval Gaussian inequality support the strict coverage arguments.
- **Parts (a)–(e), L3803–4466.** (a) is a centered scaled-law iff. (b) gives strict overcoverage for 0<λ≤1 and every q>0. (c) compares unscaled noncentral and central laws. It does not imply below-nominal coverage for all combinations of bias and missing variance, consistent with T736. The fixed-bias probability argument is valid for its shrinking-threshold event. (d) proves the rates, exact root and a.s. positivity of the squared-Gaussian limit, separating it from t by the half-line event. Remarks 2–3 prove rate calculations. (e) proves strict undercoverage for γ>1 and computes actual product-Gaussian OLS moments 3 and 1, including scale √(61/21). These are meaningful limit results subject to P1-3.
- **χ², L4744–5125.** The hockey-stick integral comparison and absolute continuity from test size zero establish divergence monotonicity in the required direction. chiSqDiv_le_exp_sq_sub_one_of_gdp bounds χ²(Q‖P) from T(P,Q)≥Gμ. Gaussian symmetry and the explicit shifted-normal divergence supply attainment separately. This substantiates the sharp coefficient without a named supremum equality.

## Compiled witness and negative-control ledger

| L | Witness actually checked |
|---:|---|
| 7283 | Two adaptive Boolean queries. The sign of round two uses history. The √2 budget works even ignoring adjacency, so the example does not test a varying spent budget. |
| 7314 | Reuses the two-row BandMF example. |
| 7326 | Data-independent N(0,1) at ε=1. Valid conversion, no sharpness test. |
| 7343 | Two data-dependent Gaussian stages on fixed 1+1 blocks followed by a two-output Gaussian kernel. No add/remove instance. |
| 7419 | B=20 specializations of all five parts, using q=2 where applicable. |
| 7445 | Genuine scalar Schur optimum one with a constant matrix sequence. |
| 7475 | Verifies the FVT assumptions in a 1D Gaussian model with constant channel and zero estimator. r=J=1 and κ=0 give 0≤0. |
| 7643 | Scalar r=10, J=1/4 arithmetic application. The privacy term is inactive. |
| 7668 | Combines private mean privacy, norm, KL and fixed-shift cloud bound. The example at L7224 also proves the conditional static lower bound, which this witness drops. |

| L | Negative control actually checked |
|---:|---|
| 7684 | Zero measure fails ProbFDP for every curve. |
| 7692 | Zero measure fails ProbPureDP for every ε. |
| 7701 | Revealing a Boolean record fails every finite nonnegative Gaussian budget via a separating test. |
| 7731 | Deterministic total multiset count distinguishes empty from singleton. No Bernoulli shard law. |
| 7759 | Strict undercoverage of the scaled B=20, γ=3 law for every positive cutoff. No single-table estimator. |
| 7769 | Centering leaves the Boolean endpoint difference unchanged. |

**Scope disposition, L35–99.** The empirical exclusion is clear. The CLT, external optimization and product IBP exclusions are warranted but incomplete. Revise the mapping to distinguish proved statements, conditional reductions, and omitted conclusions for each P1. A clean gate and 15 compiled examples do not establish correspondence to TeX.

## Appendix A · Reproducible independent checks

The following two code blocks are the actual successful audit suffix and standalone probe file. The temporary files can be regenerated from these blocks. The probes all compiled together with exit 0, zero errors and zero warnings. A, C, D, E, F, G and I are discussed above. B rejects a zero output even with empty adjacency. H accepts a genuine zero-round probability transcript. J excludes a zero private mean law. K forces a nonzero first shift to violate a zero budget.

From the project root, copy L to /tmp/P17Astra.lean and append this command after the last line.

```lean

open Lean Elab Command in
run_cmd do
  let e ← getEnv
  let mut n : Nat := 0
  for (k,v) in e.constants.toList do
    if (e.getModuleIdxFor? k).isSome then continue
    let a ← liftCoreM (Lean.collectAxioms k)
    logInfo m!"ASTRA {k} {a}"
    n := n+1
    if v.isUnsafe || v.isPartial || Lean.isExtern e k || (Lean.Compiler.getImplementedBy? e k).isSome || a.any (fun x => ! #[`propext, `Classical.choice, `Quot.sound].contains x) then throwError "bad {k}"
    match v with
    | .axiomInfo _ | .opaqueInfo _ => throwError "bad {k}"
    | _ => pure ()
  logInfo m!"TOTAL {n}"

```

Save the following as /tmp/P17Probes.lean.

```lean
import P17Astra
open MeasureTheory ProbabilityTheory DPTheory DPTheory.Paper17 Filter Set
open scoped Topology
-- A
example (P : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure P] : wasserstein1 P 0 = 0 := by
  unfold wasserstein1
  apply Real.sSup_of_not_bddAbove
  rintro ⟨b,hb⟩
  have hh : b + 1 ≤ b := by
    apply hb
    exact ⟨fun _ => b + 1, fun x y => by simpa using l2Norm_nonneg (x-y),
      integrable_const _, by simp, by simp⟩
  linarith
-- B
example (M : Bool → Measure ℝ) (h : ProbFDP M (fun _ _ => False) (gaussianTradeoff 2)) :
    M true ≠ 0 := by
  intro he
  have hp := (h.1 true).measure_univ
  simp [he] at hp
-- C
example (p : Unit → Bool) :
    ((() ::ₘ () ::ₘ (0 : Multiset Unit)).filter (fun x => p x)).card ≠ 1 := by
  cases h : p () <;> simp [h]
-- D
example (a b c : Unit → Fin 1 → ℝ) :
    ∫ x, l2NormSq (a x - c x) ∂(0 : Measure Unit) =
      (∫ x, l2NormSq (a x - b x) ∂(0 : Measure Unit)) +
      ∫ x, l2NormSq (b x - c x) ∂(0 : Measure Unit) :=
  flow_matching_pythagorean 0 a b c (by simp) (by simp) (by simp) (by simp)
-- E
example : (1 / (2 * Real.pi)) *
    min (2 * Real.pi) (Real.sqrt ((1 : ℝ) / 1) + 1 / (1 * Real.sqrt (Real.exp (1 ^ 2) - 1))) ≤
    Real.sqrt (∑ _j : Fin 1, (1 : ℝ)) := by
  have hJ : Real.pi ^ 2 * (1 : ℝ) / (2 * Real.pi) ^ 2 = 1 / 4 := by
    field_simp [Real.pi_ne_zero]; ring
  have h := theorem3_part1_minimax_W1_lower_bound (d := 1) (n := 1) le_rfl le_rfl
    (R_W := 2 * Real.pi) (by positivity) one_pos (r := fun _ => 1) (fun _ => one_pos)
    (fun _ => by simp only [Nat.cast_one]; rw [hJ]; norm_num)
    (by
      simp only [Fin.sum_univ_one, Nat.cast_one, one_pow, one_mul]
      rw [hJ, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1/2 : ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]
      norm_num
      linarith [Real.add_one_le_exp (1 : ℝ)])
  simpa using h
-- F
example : ∃ G C M : Matrix (Fin 1) (Fin 1) ℝ, G.det ≠ 0 ∧ 0 < M.trace ∧
    (M - C * G⁻¹ * C.transpose).trace < 0 ∧
    Tendsto (fun _ : ℕ => Real.sqrt ((M - C * G⁻¹ * C.transpose).trace / M.trace)) atTop (𝓝 0) := by
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C := (2 : ℝ) • G
  have hd : G.det ≠ 0 := by simp [G]
  have hp : 0 < G.trace := by simp [G,Matrix.trace]
  have hn : (G - C * G⁻¹ * C.transpose).trace < 0 := by
    norm_num [C,G,Matrix.trace,Matrix.mul_apply]
  refine ⟨G,C,G,hd,hp,hn,?_⟩
  have hc := prop1_part1_consistency (Gn := fun _ => G) (Cn := fun _ => C) (Mn := fun _ => G)
    hd hp tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  simpa only [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hn.le hp.le)] using hc
-- G
example : studentPivot (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) 0 (fun _ => 1) = 0 := by
  norm_num [studentPivot,quadForm,sBet,ensembleMean,dotProd,Fin.sum_univ_two]
-- H
example : ProbFDP (adaptiveGaussKernel 1 0 (α := Bool) (fun k => Fin.elim0 k))
    (fun _ _ => True) (gaussianTradeoff 0) := by
  apply theorem1_part1_adaptiveGaussFilter_probFDP one_pos le_rfl
  · intro k
    exact Fin.elim0 k
  · intros
    simp [adaptiveQuadVar]
-- I
example : ¬ ((1 - Real.sqrt (4 * 1)) ^ 2 ≤ (1 : ℝ)^2 * 0 * (1 * 4)) := by
  norm_num [show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
-- J
example (D : Fin 1 → Fin 1 → ℝ) : privateMeanMech 1 1 D ≠ 0 := by
  have hp := ((privateMeanMech_probFDP (n := 1) (d := 1) le_rfl one_pos one_pos).1 D).measure_univ
  intro he
  simp [he] at hp
-- K
example (q : ∀ k : Fin 1, Bool → (Fin k.1 → ℝ) → ℝ)
    (h : q 0 true (fun _ => 0) ≠ q 0 false (fun _ => 0)) :
    ¬ (∀ traj, adaptiveQuadVar 1 1 q true false traj ≤ 0 ^ 2) := by
  intro hb
  have hh := hb (fun _ => 0)
  have he : prefixHist (0 : Fin 1) (fun _ => 0) = (fun _ => 0) := rfl
  rw [adaptiveQuadVar,Fin.sum_univ_one,he,div_one,zero_pow two_ne_zero] at hh
  exact h (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))))
```

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean -R /tmp -o /tmp/P17Astra.olean /tmp/P17Astra.lean
lake env bash -c 'LEAN_PATH="/tmp:$LEAN_PATH" lean /tmp/P17Probes.lean'
```

## Appendix B · Independent declaration inventory

Each entry strips the common DPTheory.Paper17. prefix. Private entries additionally strip the temporary module prefix _private.P17Astra.0. Codes are 0 for no axioms, P for propext, Q for Quot.sound, and C for Classical.choice.

<details>
<summary>All 446 declarations and their axiom sets</summary>

```text
public  PCQ IsBBandedLowerTri
public  PCQ IsBMinSep
public  PCQ ProbFDP.postprocess_bind
public  PCQ ProbFDP.postprocess_map
public  PCQ ProbPureDP.toProbFDP_gaussian
public  PCQ abs_dotProd_le
public  PCQ abs_dotProd_le_l2Norm_mul
public  PCQ abs_integral_mul_le_sqrt_mul_sqrt
public  PCQ abs_integral_sub_le_sqrt_chiSq
public  PCQ ac_of_tradeoffFn_zero_ge_one
public  PCQ adaptiveGaussKernel
public  PCQ adaptiveGaussKernel._f
public  PCQ adaptiveGaussKernel._sunfold
public  PCQ adaptiveGaussKernel.eq_1
public  PCQ adaptiveGaussKernel.eq_2
public  PCQ adaptiveGaussKernel.eq_def
public  PCQ adaptiveGaussKernel.match_1
public  PCQ adaptiveGaussKernel.match_1.congr_eq_1
public  PCQ adaptiveGaussKernel.match_1.congr_eq_2
public  PCQ adaptiveGaussKernel_complex_martingale
public  PCQ adaptiveGaussKernel_complex_martingale._f
public  PCQ adaptiveGaussKernel_eq_withDensity
public  PCQ adaptiveGaussKernel_eq_withDensity._f
public  PCQ adaptiveMartingale
public  PCQ adaptiveMartingale.eq_1
public  PCQ adaptiveQuadVar
public  PCQ adaptiveQuadVar.eq_1
public  PCQ adaptiveQuadVar_nonneg
public  PCQ bandMF_b2_example
public  PCQ bandMF_norm_attained
public  PCQ bandMF_norm_sq_eq
public  PCQ bandMF_restrictedStrategyNorm_le
public  PCQ chiSqDiv_add_one_eq_two_mul_sq
public  PCQ chiSqDiv_gaussianReal_one
public  PCQ chiSqDiv_gaussianVec_one
public  PCQ chiSqDiv_le_exp_sq_sub_one_of_gdp
public  PCQ chiSqDiv_le_of_tradeoffFn_ge
public  PCQ classical_van_trees_of_cs
public  PCQ clipL2
public  PCQ clipL2.eq_1
public  PCQ clippedMean
public  PCQ clippedMean.eq_1
public  PCQ cochran_mean_var_indep
public  PCQ cochran_mean_var_indep._proof_1
public  PCQ coe_nnL2NormSq
public  PCQ coe_nnSq
public  PCQ colNormSq
public  PCQ colNormSq.eq_1
public  PCQ constant_centering_addRemove_at_most_2x
public  PCQ constant_centering_replace_zero_gain
public  PCQ continuousOn_gaussianTradeoff
public  PCQ cosinePriorDensity
public  PCQ cosinePriorDensity_endpoints
public  PCQ cosinePriorDensity_integral_eq_one
public  PCQ cosinePriorDensity_nonneg
public  PCQ cosinePriorScore
public  PCQ cosinePrior_fisherInfo_eq
public  PCQ cosinePrior_ibp
public  PCQ cov_U0_eq_Vtot_sub_SigmaPerp
public  PCQ disk_in_square_gaussian
public  PCQ dotProd
public  PCQ dotProd.eq_1
public  PCQ dotProd_comm
public  PCQ dotProd_self
public  PCQ dotProd_sq_le
public  PCQ ensembleMean
public  PCQ ensemble_limit_pivot_law_eq
public  PCQ example1_d100_separation
public  PCQ exp_div_one_add_exp_mem_Ioo
public  PCQ filter_budget_telescoping
public  PCQ flow_matching_pythagorean
public  PCQ gaussianReal_Iic_eq_stdNormalCDF
public  PCQ gaussianReal_abs_le
public  PCQ gaussianReal_ac_and_rnDeriv_one
public  PCQ gaussianReal_anderson_strict
public  PCQ gaussianReal_map_affine
public  PCQ gaussianTradeoff
public  PCQ gaussianTradeoff_antitone_mu
public  PCQ gaussianTradeoff_eq_cdf
public  PCQ gaussianTradeoff_le_epsDeltaSymTradeoff_iff
public  PCQ gaussianTradeoff_one_arg
public  PCQ gaussianTradeoff_one_sub_cdf
public  PCQ gaussianTradeoff_symm
public  PCQ gaussianTradeoff_zero_arg
public  PCQ gaussianVecMeasure
public  PCQ gaussianVecMeasure_ac_and_rnDeriv
public  PCQ gaussianVecMeasure_map_dotProd
public  PCQ gaussianVecMeasure_one_coord_integrable
public  PCQ gaussianVecMeasure_one_l2Norm_integrable
public  PCQ gaussianVecMeasure_one_meanVec
public  PCQ gaussianVecMeasure_one_translate
public  PCQ gaussianVecMech_probFDP
public  PCQ gaussian_max_exp_bound
public  PCQ gaussian_max_exp_bound._proof_2
public  PCQ gronwall_ode_transport_bound
public  PCQ h3_automatic_of_bounded_cond
public  PCQ hasDerivAt_stdNormalCDF
public  PCQ hockeyStick_properties
public  PCQ iidStdNormal
public  PCQ instIsProbabilityMeasureGaussianVecMeasure
public  PCQ instIsProbabilityMeasureIidStdNormal
public  PCQ instIsProbabilityMeasureJointLimitLaw
public  PCQ instIsProbabilityMeasureNonCentralT
public  PCQ instIsProbabilityMeasureSampleVarLaw
public  PCQ instIsProbabilityMeasureStudentT
public  PCQ integrable_id_gaussianReal_one
public  PCQ integral_dotProd_eq
public  PCQ integral_pow_four_stdNormal
public  PCQ integral_sq_stdNormal
public  PCQ integral_sqrt_le_sqrt_integral
public  PCQ integral_stdNormalPDF
public  PCQ ipmLin
public  PCQ ipmLin_eq_l2Norm_mean_diff
public  PCQ ipmLin_le_wasserstein1
public  PCQ isProb_map
public  PCQ isProbabilityMeasure_adaptiveGaussKernel
public  PCQ isProbabilityMeasure_adaptiveGaussKernel._f
public  PCQ isProbabilityMeasure_staticReweightMeasure
public  PCQ isValidTradeoff_gaussianTradeoff
public  PCQ jointLimitLaw
public  PCQ jointLimitLaw.eq_1
public  PCQ klDiv_gaussianReal_one
public  PCQ klDiv_gaussianVec_one
public  PCQ l2Norm
public  PCQ l2Norm.eq_1
public  PCQ l2NormSq
public  PCQ l2NormSq.eq_1
public  PCQ l2NormSq_eq_zero_iff
public  PCQ l2NormSq_neg
public  PCQ l2NormSq_nonneg
public  PCQ l2NormSq_smul
public  PCQ l2NormSq_zero
public  PCQ l2Norm_add_le
public  PCQ l2Norm_clipL2_le
public  PCQ l2Norm_eq_zero_iff
public  PCQ l2Norm_nonneg
public  PCQ l2Norm_smul
public  PCQ l2Norm_sq
public  PCQ l2Norm_sub_eq_norm_neg
public  PCQ l2Norm_sub_le
public  PCQ l2Norm_zero
public  PCQ lemma1_fvt_chiSq_contraction
public  PCQ lemma1_weight_optimization
public  PCQ lintegral_pi_prod
public  PCQ lintegral_posPart_sub_eq_half_sq
public  PCQ lintegral_rnDeriv_sq_eq_hockeyStick
public  PCQ lsObjective
public  PCQ matApply
public  PCQ matApply.eq_1
public  PCQ meanVec
public  PCQ meanVec.eq_1
public  PCQ measurable_adaptiveGaussStep
public  PCQ measurable_prefixHist
public  PCQ mech3LimitPivot
public  PCQ negative_addRemove_variable_size_fails_probFDP
public  PCQ negative_constant_centering_zero_replace_gain
public  PCQ negative_deterministic_not_probFDP_gaussian
public  PCQ negative_naive_single_table_ci_undercoverage
public  PCQ negative_zero_measure_not_probFDP
public  PCQ negative_zero_measure_not_probPureDP
public  PCQ nnL2NormSq
public  PCQ nnSq
public  PCQ nnSq._proof_1
public  PCQ nnSq_ne_zero
public  PCQ nonCentralTMeasure
public  PCQ nonCentralTMeasure_zero
public  PCQ pathwise_sensitivity_addRemove
public  PCQ pathwise_sensitivity_replace
public  PCQ pivotScale
public  PCQ pivotScale.eq_1
public  PCQ pivotScale_gt_one
public  PCQ pivotScale_lt_one
public  PCQ pivotScale_one
public  PCQ pivotScale_pos
public  PCQ poisson_subsample_tradeoff_ge
public  PCQ prefixHist
public  0   prefixHist._proof_1
public  PCQ prefixHist.eq_1
public  PCQ prefixHist_finSnoc_castSucc
public  PCQ prefixHist_finSnoc_last
public  PCQ privateMeanMech
public  PCQ privateMeanMech_probFDP
public  PCQ prop1_part1_consistency
public  PCQ prop1_part1_schur_minimizer
public  PCQ prop1_part1_singular_gram_counterexample
public  PCQ prop1_part2_collapsed_Z_plus_U
public  PCQ prop1_part2_heteroskedastic_OLS
public  PCQ pureDPToGDP
public  P   pureDPToGDP._proof_1
public  PCQ pureDPToGDP_le
public  PCQ pureDPToGDP_nonneg
public  PCQ quadForm
public  PCQ quadForm_sBet_eq_sampleVar
public  PCQ remark2_contrast_only_bias_insufficient
public  PCQ remark3_slow_derivative_drift
public  PCQ remark4_discrete_W1_ball_lower_bound
public  PCQ sBet
public  PCQ sBet_shift_invariant
public  PCQ sampleMean
public  PCQ sampleMean.eq_1
public  PCQ sampleVar
public  PCQ sampleVarLaw
public  PCQ sampleVarLaw_pos_ae
public  PCQ sampleVar_nonneg
public  PCQ sampleVar_pos_ae
public  PCQ sq_integral_le_integral_sq
public  PCQ staticReweightMeasure
public  PCQ staticReweightMeasure._proof_1
public  PCQ staticReweightMeasure_coord_integrable
public  PCQ stdNormalCDF
public  PCQ stdNormalCDF_continuous
public  PCQ stdNormalCDF_eq_setIntegral
public  PCQ stdNormalCDF_le_one
public  PCQ stdNormalCDF_lt_one
public  PCQ stdNormalCDF_neg
public  PCQ stdNormalCDF_nonneg
public  PCQ stdNormalCDF_pos
public  PCQ stdNormalCDF_stdNormalQuantile
public  PCQ stdNormalCDF_strictMono
public  PCQ stdNormalCDF_sub_eq_intervalIntegral
public  PCQ stdNormalCDF_surjOn_Ioo
public  PCQ stdNormalCDF_tendsto_atBot
public  PCQ stdNormalCDF_tendsto_atTop
public  PCQ stdNormalCDF_zero
public  PCQ stdNormalPDF
public  PCQ stdNormalPDF.eq_1
public  PCQ stdNormalPDF_continuous
public  PCQ stdNormalPDF_eq
public  PCQ stdNormalPDF_integrable
public  PCQ stdNormalPDF_neg
public  PCQ stdNormalPDF_pos
public  PCQ stdNormalQuantile
public  PCQ stdNormalQuantile_half
public  PCQ stdNormalQuantile_stdNormalCDF
public  PCQ stdNormalQuantile_strictMonoOn
public  PCQ stdNormalQuantile_symm
public  PCQ studentPivot
public  PCQ studentPivot_smul_pos
public  PCQ studentTMeasure
public  PCQ studentT_coverage_strictAnti_scale
public  PCQ studentized_taylor_remainder_bound
public  PCQ theorem1_part1_adaptiveGaussFilter_probFDP
public  PCQ theorem1_part3_sampleSplit_addRemove_probFDP
public  PCQ theorem1_part3_sampleSplit_replace_probFDP
public  PCQ theorem1_part3_zeroEpsEnsemble_probFDP
public  PCQ theorem2_part_a_exact_calibration_iff
public  PCQ theorem2_part_b_Z_plus_U_model
public  PCQ theorem2_part_b_mechanism1_overcoverage
public  PCQ theorem2_part_c_fixed_bias_collapse
public  PCQ theorem2_part_c_local_bias_undercoverage
public  PCQ theorem2_part_d_mech3_conditioning_blowup
public  PCQ theorem2_part_d_mech3_exact_root
public  PCQ theorem2_part_d_mech3_limit_ne_studentT
public  PCQ theorem2_part_e_heteroskedastic_OLS
public  PCQ theorem2_part_e_mechanism4_undercoverage
public  PCQ theorem3_part1_minimax_W1_lower_bound
public  PCQ theorem3_part2_static_reweighting_barrier
public  PCQ theorem3_part3_particles_ipm_upper
public  PCQ tradeoffFn_bind_ge_of_pointwise
public  PCQ tradeoffFn_eq_of_gaussian_llr
public  PCQ tradeoffFn_gaussianReal_eq
public  PCQ tradeoffFn_gaussianVecMeasure_eq
public  PCQ tradeoffSet_bddBelow'
public  PCQ tradeoffSet_nonempty'
public  PCQ transportedCloud
public  PCQ wasserstein1
public  PCQ wasserstein1_gaussianVec_one
public  PCQ witness_lemma1_fvt_chiSq_contraction
public  PCQ witness_prop1_schur_and_consistency
public  PCQ witness_theorem1_part1_adaptiveGaussFilter
public  PCQ witness_theorem1_part1_adaptiveGaussFilter._proof_2
public  PCQ witness_theorem1_part1_bandMF
public  PCQ witness_theorem1_part2_pureDPToGDP
public  PCQ witness_theorem1_part3_sampleSplit_and_zeroEpsEnsemble
public  PCQ witness_theorem2_parts_a_b_c_d_e
public  PCQ witness_theorem3_part1_minimax_W1
public  PCQ witness_theorem3_parts_2_3_and_example1
private PCQ adaptiveGaussKernel.match_1.eq_1
private PCQ adaptiveGaussKernel.match_1.eq_2
private PCQ adaptiveGaussKernel.match_1.splitter
private PCQ adaptiveGaussKernel_complex_martingale.match_1_1
private PCQ adaptiveGaussKernel_eq_withDensity.match_1_1
private PCQ bandMF_b2_example._proof_1_1
private PCQ bandMF_b2_example.match_1_2
private PCQ bandMF_norm_attained.match_1_1
private PCQ bandMF_norm_sq_eq._proof_1_1
private P   cochran_mean_var_indep._simp_1_10
private P   cochran_mean_var_indep._simp_1_4
private P   cochran_mean_var_indep._simp_1_5
private P   cochran_mean_var_indep._simp_1_6
private P   cochran_mean_var_indep._simp_1_7
private P   cochran_mean_var_indep._simp_1_8
private PCQ cochran_mean_var_indep._simp_1_9
private PCQ cochran_mean_var_indep.match_1_1
private P   cosinePriorDensity_integral_eq_one._simp_1_1
private P   cosinePriorDensity_integral_eq_one._simp_1_2
private P   cosinePriorDensity_integral_eq_one._simp_1_3
private P   cosinePriorDensity_integral_eq_one._simp_1_4
private P   cosinePriorDensity_integral_eq_one._simp_1_5
private PCQ cosinePriorDensity_integral_eq_one._simp_1_6
private P   cosinePriorDensity_integral_eq_one._simp_1_7
private PCQ cosinePriorDensity_integral_eq_one._simp_1_8
private P   cosinePrior_fisherInfo_eq._simp_1_1
private P   cosinePrior_fisherInfo_eq._simp_1_2
private P   cosinePrior_fisherInfo_eq._simp_1_3
private P   cosinePrior_fisherInfo_eq._simp_1_4
private P   cosinePrior_fisherInfo_eq._simp_1_5
private PCQ cosinePrior_fisherInfo_eq._simp_1_6
private P   cosinePrior_fisherInfo_eq._simp_1_7
private PCQ cosinePrior_fisherInfo_eq._simp_1_8
private P   cosinePrior_ibp._simp_1_1
private P   cosinePrior_ibp._simp_1_2
private P   cosinePrior_ibp._simp_1_3
private P   cosinePrior_ibp._simp_1_4
private P   cosinePrior_ibp._simp_1_5
private PCQ cosinePrior_ibp._simp_1_6
private P   cosinePrior_ibp._simp_1_7
private P   disk_in_square_gaussian._simp_1_3
private P   disk_in_square_gaussian._simp_1_4
private P   disk_in_square_gaussian._simp_1_5
private P   disk_in_square_gaussian._simp_1_6
private P   disk_in_square_gaussian._simp_1_7
private PCQ disk_in_square_gaussian._simp_1_8
private P   disk_in_square_gaussian._simp_1_9
private PCQ disk_in_square_gaussian.match_1_1
private PCQ ensemble_limit_pivot_law_eq._proof_1_1
private PCQ ensemble_limit_pivot_law_eq._simp_1_10
private P   ensemble_limit_pivot_law_eq._simp_1_11
private P   ensemble_limit_pivot_law_eq._simp_1_5
private P   ensemble_limit_pivot_law_eq._simp_1_6
private P   ensemble_limit_pivot_law_eq._simp_1_7
private P   ensemble_limit_pivot_law_eq._simp_1_8
private P   ensemble_limit_pivot_law_eq._simp_1_9
private PCQ ensemble_limit_pivot_law_eq.match_1_12
private PCQ ensemble_limit_pivot_law_eq.match_1_2
private PCQ filter_budget_telescoping._proof_1_1
private PCQ filter_budget_telescoping._proof_1_2
private PCQ filter_budget_telescoping._proof_1_3
private P   gaussianReal_Iic_eq_stdNormalCDF._simp_1_1
private P   gaussianReal_Iic_eq_stdNormalCDF._simp_1_2
private P   gaussianReal_Iic_eq_stdNormalCDF._simp_1_3
private PCQ gaussianReal_abs_le._simp_1_1
private PCQ gaussianReal_anderson_strict._simp_1_1
private P   gaussianReal_anderson_strict._simp_1_2
private PQ  gaussianVecMeasure_ac_and_rnDeriv._simp_1_1
private PCQ gaussianVecMeasure_ac_and_rnDeriv._simp_1_2
private PCQ gaussianVecMeasure_map_dotProd._simp_1_1
private PCQ gaussian_max_exp_bound._proof_1
private P   gronwall_ode_transport_bound._simp_1_1
private P   gronwall_ode_transport_bound._simp_1_2
private P   gronwall_ode_transport_bound._simp_1_3
private P   gronwall_ode_transport_bound._simp_1_4
private P   gronwall_ode_transport_bound._simp_1_5
private PCQ gronwall_ode_transport_bound._simp_1_6
private P   gronwall_ode_transport_bound._simp_1_7
private PCQ isProbabilityMeasure_adaptiveGaussKernel.match_1_1
private PCQ lemma1_fvt_chiSq_contraction._simp_1_1
private PCQ lemma1_fvt_chiSq_contraction._simp_1_2
private PCQ lemma1_fvt_chiSq_contraction._simp_1_3
private P   lemma1_weight_optimization._simp_1_1
private P   lemma1_weight_optimization._simp_1_2
private P   lemma1_weight_optimization._simp_1_3
private P   lemma1_weight_optimization._simp_1_4
private P   lemma1_weight_optimization._simp_1_5
private PCQ lemma1_weight_optimization._simp_1_6
private P   lemma1_weight_optimization._simp_1_7
private PCQ privateMeanMech_probFDP._proof_1_1
private PCQ privateMeanMech_probFDP._proof_1_4
private PCQ remark2_contrast_only_bias_insufficient._proof_1_1
private PCQ remark3_slow_derivative_drift._proof_1_1
private PCQ remark3_slow_derivative_drift._proof_1_2
private PCQ sampleVar_pos_ae._proof_1_1
private PCQ sampleVar_pos_ae._proof_1_2
private P   sampleVar_pos_ae._simp_1_3
private 0   sampleVar_pos_ae.match_1_4
private PQ  studentPivot_smul_pos._simp_1_1
private P   studentT_coverage_strictAnti_scale._simp_1_1
private P   studentT_coverage_strictAnti_scale._simp_1_2
private P   studentT_coverage_strictAnti_scale._simp_1_7
private P   studentT_coverage_strictAnti_scale._simp_1_8
private PCQ studentT_coverage_strictAnti_scale.match_1_3
private PCQ studentT_coverage_strictAnti_scale.match_1_5
private PCQ theorem1_part1_adaptiveGaussFilter_probFDP._proof_1_1
private PCQ theorem1_part1_adaptiveGaussFilter_probFDP._proof_1_2
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_1
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_2
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_3
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_4
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_5
private PCQ theorem1_part3_sampleSplit_replace_probFDP._proof_1_6
private PCQ theorem2_part_a_exact_calibration_iff._proof_1_1
private PCQ theorem2_part_b_Z_plus_U_model._proof_1_1
private PCQ theorem2_part_b_mechanism1_overcoverage._proof_1_1
private P   theorem2_part_c_fixed_bias_collapse._simp_1_1
private P   theorem2_part_c_fixed_bias_collapse._simp_1_2
private P   theorem2_part_c_fixed_bias_collapse._simp_1_3
private P   theorem2_part_c_local_bias_undercoverage._simp_1_1
private P   theorem2_part_c_local_bias_undercoverage._simp_1_2
private P   theorem2_part_c_local_bias_undercoverage._simp_1_3
private P   theorem2_part_c_local_bias_undercoverage._simp_1_4
private P   theorem2_part_c_local_bias_undercoverage._simp_1_5
private PCQ theorem2_part_c_local_bias_undercoverage._simp_1_6
private P   theorem2_part_c_local_bias_undercoverage._simp_1_7
private P   theorem2_part_c_local_bias_undercoverage._simp_1_8
private P   theorem2_part_c_local_bias_undercoverage._simp_1_9
private PCQ theorem2_part_d_mech3_conditioning_blowup._proof_1_1
private PCQ theorem2_part_d_mech3_limit_ne_studentT._proof_1_1
private PCQ theorem2_part_d_mech3_limit_ne_studentT._proof_1_2
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_10
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_11
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_12
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_13
private PCQ theorem2_part_d_mech3_limit_ne_studentT._simp_1_14
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_3
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_8
private P   theorem2_part_d_mech3_limit_ne_studentT._simp_1_9
private 0   theorem2_part_d_mech3_limit_ne_studentT.match_1_4
private PCQ theorem2_part_e_mechanism4_undercoverage._proof_1_1
private PCQ theorem3_part1_minimax_W1_lower_bound._proof_1_1
private PCQ theorem3_part1_minimax_W1_lower_bound._proof_1_2
private PCQ theorem3_part1_minimax_W1_lower_bound._simp_1_3
private P   theorem3_part3_particles_ipm_upper._simp_1_2
private P   theorem3_part3_particles_ipm_upper._simp_1_3
private P   theorem3_part3_particles_ipm_upper._simp_1_4
private P   theorem3_part3_particles_ipm_upper._simp_1_5
private P   theorem3_part3_particles_ipm_upper._simp_1_6
private PCQ theorem3_part3_particles_ipm_upper._simp_1_7
private P   theorem3_part3_particles_ipm_upper._simp_1_8
private P   tradeoffFn_gaussianReal_eq._simp_1_1
private P   tradeoffFn_gaussianReal_eq._simp_1_2
private P   tradeoffFn_gaussianReal_eq._simp_1_3
private P   tradeoffFn_gaussianReal_eq._simp_1_4
private P   tradeoffFn_gaussianReal_eq._simp_1_5
private PCQ tradeoffFn_gaussianReal_eq._simp_1_6
private P   tradeoffFn_gaussianReal_eq._simp_1_7
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_2
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_3
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_4
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_5
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_6
private PCQ tradeoffFn_gaussianVecMeasure_eq._simp_1_7
private P   tradeoffFn_gaussianVecMeasure_eq._simp_1_8
private PCQ wasserstein1_gaussianVec_one._simp_1_1
private PCQ witness_theorem1_part1_adaptiveGaussFilter._proof_1
private PCQ witness_theorem1_part1_adaptiveGaussFilter._proof_1_1
private PCQ witness_theorem3_part1_minimax_W1._simp_1_1
```

</details>
