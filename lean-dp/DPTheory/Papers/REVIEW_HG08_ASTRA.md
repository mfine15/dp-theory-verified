# HG08 Astra · Round 1 Lean 4 audit

**MAJOR REVISION — 2 P0, 4 P1, 2 P2.** The file proves useful geometry, adaptive Gaussian privacy, deterministic regret and testing inequalities. It contains neither side of the matching minimax theorem as a statement about expected excess. I would accept the verified lemmas at their actual types. I would reject a claim that Lean has certified Gap B from this artifact.

The reference is [SOLUTION.md §1](../../../dp-holy-grails/hg-08/astra/SOLUTION.md) lines 5–35. All Lean line numbers below refer to [HG08_LpSchattenSCO.lean](HG08_LpSchattenSCO.lean). This is a specification audit. The missing implications below do not disprove the mathematical paper. P0 blocks the headline theorem, P1 is a substantive missing implication or incorrect scope claim, and P2 concerns terminology or test coverage. Only the eight numbered findings count.

## What would pass

For admissible parameters and each loss family, exhibit a feasible probability-valued private algorithm and bound its expected excess under **that same law**, for each fixed sample in ERM and each i.i.d. population in SCO. Conversely, quantify over every feasible private algorithm and produce a hard instance with the lower expected excess. Use the paper's capped logarithms, product dimensions, statistical term, constants and regimes. An equivalent pair of quantified bounds would suffice without a literal infimum over algorithms.

The functions at 4301–4311 correctly encode the numerical expressions for P and N. Searching the code without comments and diagnostic commands finds `statRate` only at its definition. The uses of `minimaxPrivRate` concern real identities and two numeric tests. There is no risk functional or equivalent quantified pair of conclusions. This remains true if one grants every explicitly scoped-out estimate.

## Findings and section review

### Section 1 · Vector geometry passes at the stated mathematical types

* At 268–277 the norms use absolute powers, finite sums and a maximum. At 720 `clarkson_midpoint_vector` quantifies over both vectors for real p ≥ 2. At 826 and 1193 the smoothness and `half_lpNorm_sq_strongConvex` results cover even natural v ≥ 2 with the explicit dual map and correct quadratic remainder. Lines 1296–1313 choose twice the ceiling and its conjugate.
* At 1529–1539 `LiftedFeasibleSet` imposes the sum ball, all r-radii, the first Euclidean constraint and later infinity constraints. Convexity alone could hold for an empty set. At 1590–1608 `liftVector_mem_liftedFeasibleSet` proves both reconstruction and membership for **every** feasible vector, 1 ≤ h ≤ d, by sorting and flooring cutoffs. The proof covers nonzero vectors.
* At 1856–1925 the block norm includes its first-block term and `lifted_tail_interp_eq3` concerns differences of actual feasible lifts. At 2129–2133, 2181, 2212 and 2247–2277, clipping is coordinate truncation. `clipping_bias_eq4` bounds the signed discarded pairing for an arbitrary dual-unit gradient. Swapping the two feasible inputs gives the other sign. These are meaningful versions of (1), (3) and (4).

### Section 2 · Privacy and utility

**P0-1. No common FTRL mechanism and expected-risk proof** (paper §§4.2–4.3, lines 98–179).

* At 3018 `adaptivePi_gaussian_renyiDiv_le` proves adaptive composition given measurable means, positive variances and history-wise squared sensitivity. Lines 3094–3129 and 3231–3272 give actual block variances, clipped batch means and a Gaussian transcript. At 3275 and 3370 `blockFTRLTranscript_probZCDP` and `blockFTRLTranscript_probApproxDP` really prove probability-guarded privacy, with ρ = ε²/(8H) and H = log(1/δ) for the conversion. The data-dependent mean is measurable by hypothesis. This is substantive.
* The query is any history function with measurable composite means. The oracle has a norm bound with no underlying loss. There is no feasibility or argmin requirement, history-to-lift implementation, weighted output or center update in the transcript. The first probe uses a signed unit oracle, ten Boolean records per dataset, two rounds, ε = 1 and δ = 1/4000. Every query is outside the ball, yet the transcript is private and normalized. This is appropriate generality for a privacy lemma and rules out reading it as an optimizer specification.
* Lines 3394, 3527 and 3593 prove adaptive parallel composition and disjointness. `localizedFTRL_probApproxDP` accepts arbitrary Markov phase kernels and **assumes** their pointwise privacy for all j and histories. It never instantiates the single-phase theorem. An implementation needs measurable dependence on prior centers and a definition for unused indices where batch size is zero, or a restricted finite index.
* Lines 3611 and 3720 prove a pointwise linearization given a supporting inequality and actual penalty curvature. Lines 3859, 3881 and 4070 prove deterministic regret given sequences g and x, convex K, growth of Q, membership and both minimization properties. The right side still contains the observed squared gradient differences. Nothing identifies these sequences with transcript draws. No theorem proves the conditional second moments (5), noise cancellation, averaged-iterate comparison or mean squared proximity (6).
* At 4149 `sco_phase_telescoping_sum` sums a supplied increment bound on an arbitrary real sequence over j < J. At 4242 `erm_midpoint_stability_eq7` assumes the scalar midpoint inequality and derives only the first bound of (7). No neighboring minimizers, replacement identity, second calibrated inequality or final release error appear. At 4373 `lp_upper_calibration_bound` proves an identity and inequality for a, with no phase sum or loss. Line 4424 compares uncapped logs for n > 1. None of these proves an upper risk rate.

**Required repair.** Define the measurable optimizer, transcript and released point together. Instantiate privacy and deterministic regret on that construction. Derive the conditional bounds, replacement argument, release error and regime selection. Include explicit ERM and SCO output-law inequalities.

**P2-1. The “dual norm” is a majorant** (3643–3659). The displayed weighted sum omits the extra primal first-block quadratic term when computing the dual. For d = h = 1 the primal is √2 |x|, its dual is |g|/√2, and the defined function is |g|. The proved Hölder upper bound suffices for regret. Label it a dual upper bound, as in the paper before (5).

### Section 3 · Gibbs sampling

**P1-1. Gibbs generalization, utility and approximate privacy are separate implications** (paper §5, lines 181–213).

* 4460 and 4500 prove the scalar Fenchel optimization. 4638 `donsker_varadhan_klDiv` is a real variational inequality for probability measures, finite KL and a bounded measurable test. 4724 `kl_ge_two_kappa_pow` additionally requires a test realizing at least W and its centered MGF bound. The paper's supremum over Lipschitz tests needs an approximation or attainment argument.
* 4795 `gibbs_kl_generalization_bound` takes real numbers W, kl1 and kl2, both power lower bounds and the symmetric KL upper bound. It derives W ≤ 4N. No normalization cancellation for neighbors or expected generalization is proved. 4556 `section5_renyi_to_epsDelta` assumes the required Rényi bound itself. It does not derive that bound from (8).
* 4863 `gibbs_scaling_utility_bound` accepts arbitrary Z and a scalar E_V with the derivative and contraction premises. It never refers to `gibbsPartition` or an integral defining E_V. 4958 `pureDP_gibbs_saturation` really normalizes a bounded measurable potential over a positive finite base and proves pure and approximate privacy under pointwise sensitivity 2/n. Its last conjunct is the division identity D/k = 4D/(nε). There is no saturation-regime risk guarantee. The point-base probe below separates the two specifications.

**Required repair.** Instantiate the domain measure and regularized empirical potential, prove contraction and differentiation for its shifted partition, establish likelihood and symmetric KL bounds, and carry the resulting expectations through the actual sampling algorithm.

### Section 4 · Lower bounds

**P0-2. No lower bound on the risk of arbitrary private algorithms** (paper §§6–7, lines 215–296).

* At 5136 and 5209 `fingerprinting_identity_eq12` gives a genuine polynomial integral identity summed over coordinates with externally chosen counts and sign functions. A conditional expectation after deletion and clipping can in principle serve as g. No joint experiment relates those functions to one algorithm's output, masks, prototype scores or risk.
* At 5248, 5272, 5309 and 5334 the sparse vector Lipschitz bound, scaling, clipping cost and score bound are substantive deterministic facts. There is no low-excess-to-correlation theorem (11). The comparator, deviation estimates, objective identity, and expected correlation before clipping are missing even in vectors.
* At 5399 and 5650 `approxDP_group_score_transfer_eq13` **does** take arbitrary `ProbApproxDP` mechanisms. It derives both directions of group privacy for fixed S, S′ and a fixed score test. Its mean-zero, absolute moment and tail assumptions are on M(S′). In the paper those properties hold after integrating the replaced prototype's signs. For P = 0, one sign and private constant output V = 1, the positive sign has reference score 1 almost surely. The symmetric average is zero. Thus one cannot apply this wrapper sign by sign on output space. Build the joint sign/output laws, integrate the two event inequalities, derive the reference estimates by independence, and apply the two-law lemma at 5399. This is a missing bridge, not a counterexample to that lemma.
* 5677, 5686 and 5714 bound supplied scalar expressions. Neither a multiplicity distribution nor the binomial generating-function estimate for the actual group error is established. 5753 `scalar_erm_dp_lower_bound` is a real two-event testing lower bound, with no excess reduction. 5809 `nonprivate_lecam_affinity_bound` proves numerical inequalities for τ. It lacks conditional data laws, posterior or TV comparison and the statistical-risk conclusion.
* Lines 5875–5895 say no private algorithm beats the threshold. In the type of `fingerprinting_contradiction_core`, E_X is an arbitrary finite vector of reals. The premises already force 0.028D < ∑ E_X ≤ 0.011D for D > 0. This valid final contradiction cannot have a simultaneous witness. Its value for minimax depends entirely on deriving those premises from a putative successful algorithm. No proof does so. Neither this theorem nor its proof uses a mechanism, loss, privacy, sampling or the identity and transfer lemmas.

**Required repair.** Prove the joint-law estimates above, aggregate over repetitions, derive the contradiction from a low-risk assumption, and extract an actual hard population or dataset. Complete the separate nonprivate and small-case reductions.

**P1-2. The support-size hypothesis excludes legal paper parameters** (paper §7.1, lines 230–253). Both 5899 and 6680 require s between s★ = m²bH₀/E² and 2s★. The paper also takes a maximum with 10⁴⁸H₀/b. Set b = 1, d = n = E = 10⁴⁸, ε = 1, δ = 1/(400n). Then H₀ = 1, E is the vector upper breakpoint, s★ = 1 and the prescribed s is d. M = 10¹⁰ ≤ n, so no reset is involved. The premise d ≤ 2 fails. The formal lemmas correctly bound a restricted real product. They do not prove (10) for this construction, the transition to H₋, the rounded ERM γ, the other regimes or reset. Prove the larger distortion factor used in the paper and handle clipping, rounding and all parameter cases explicitly.

### Section 5 · Rectangular matrices

**P1-3. Spectral estimates stop short of the claimed matrix reduction.**

* At 5957–6044 the singular values come from the actual Gram matrix, with a Frobenius identity. The rank premise at 6065 counts nonzero singular values. A sparse-row mask still needs to imply this count. 6100 interpolates the singular list.
* At 6200–6216 `matrixSpectralLift` uses sorted left spectral projectors and reconstructs arbitrary rectangular inputs. 6330 gives the first Frobenius bound and tail Gram quadratic forms. It lacks the per-block Schatten-r radius required by K. The blocks of one lift use a common eigensystem of XXᵀ. This does not establish inequalities for sums or pairings across unrelated singular bases.
* At 6503–6549 `spectralClip` is genuine, its Gram formula is proved and `frobNormSq_spectralClip_le` bounds the actual clipped matrix. At 6570 `nuclearTail_sub_spectralClip_le` only bounds ∑ max(0, σᵢ(G) − t). **Its statement does not mention spectralClip.** Prove that this sum equals the nuclear norm of G − spectralClip t G, or directly bound the residual pairing. Also supply trace duality, matrix feasibility and bias, and a measurable matrix oracle and output construction.
* At 6592 `matrix_rate_breakpoint_intermediate` proves equality on the assumed middle interval, not a converse. At 6680 `matrix_fingerprinting_intermediate_rate_eq10` is real arithmetic with the restriction in P1-2. Neither result constructs a matrix experiment or transfers vector utility or lower bounds.

### Section 6 · All six witnesses and three controls

**P2-2. The examples test components only.** Keep these as smoke tests and add an actual history-dependent optimizer and release with nonzero clipping cost, admissible parameters, and a nontrivial excess bound.

| Lean lines | What the type and witness establish |
|---|---|
| 6747 `vector_lift_p3_witness` | Nonzero x and g, membership, reconstruction and a bias upper bound in dimension 8. No strictly positive lost pairing is required. |
| 6801 `vector_lift_p4_witness` | Constant half-vector in dimension 16, nonzero, feasible, reconstructed, with the tail estimate. |
| 6838 `minimax_rate_separation_p3_witness` | Middle expression (1/10)^(1/3) is below one. |
| 6850 `minimax_rate_separation_p4_witness` | Middle expression (1/10)^(1/4) is below one. Neither numerical example gives an achieved risk. At E = 1000, ε ≤ 1 forces n ≥ 1000, so H = 10 cannot be H₊ under the stated δ cap with d = 10000. |
| 6866 `blockFTRL_probApproxDP_witness` | Signed data-dependent gradients, constant zero queries, two rounds, mass one and both privacy guards. δ = exp(−2) exceeds 1/4000 for n = 10. Our probe fixes the privacy range while illustrating the query gap. |
| 6912 `matrix_spectral_lift_witness` | A non-diagonal 2 × 3 matrix has squared Frobenius norm and sum of squared singular values 5/8 and reconstructs. No clipping or matrix risk test. |
| 6932 `zero_measure_not_probApproxDP` | Raw ApproxDP admits zero. Guarded privacy excludes it on inhabited inputs. |
| 6944 `unnoised_ftrl_not_probApproxDP` | Publishing one exact two-bit mean fails for δ < 1. This is a deterministic statistic. |
| 6960 `unclipped_sensitivity_violates_zcdp` | Sensitivity two at variance 1/(2ρ) violates ρ-zCDP. This demonstrates undercalibration. It cannot establish that clipping is essential for all mechanisms. |

### Scope disclosure

**P1-4. The opening and scope section overstate certification** (22–29, 48–115, 122–169). They acknowledge matrix Clarkson and smoothness, Gaussian moments and nets, codebook coupling, Prékopa–Leindler, Part A and bit complexity. Those exclusions are material and appropriate. The disclosed coupling gap specifically precludes a finished fingerprinting proof. The list omits the optimizer and release construction, (6), the SCO replacement proof, the lack of actual Gibbs utility and the Le Cam risk reduction. The basic Gaussian moment is paper (2), while (5) is a conditional bound on the noisy oracle. The statement that the MGF is an explicit hypothesis to the Rényi conversion misidentifies the stronger Rényi premise at 4556. “Zero external mathematical Prop hypotheses” conflates kernel axiom hygiene with conditional results. No polynomial-time complexity theorem appears. The telescoping comment at 4146–4148 also gives different constants and indexing from its type.

Retitle as a formalization of selected lemmas toward HG08. List conditional inputs and absent conclusions explicitly. Reserve “matching minimax rates” and “resolving” for a result satisfying the acceptance criterion above. Documentation alone would resolve the scope issue but leave both P0 findings open for a breakthrough claim.

## Verification record

Lean 4.37.0. I ran the requested command in the supplied project, without leanchecker. Exit **0**, **0 errors**, **0 warnings**. The 57 lines of [compile output](/tmp/hg08_compile.log) comprise 56 axiom reports and the gate result. No edits to the target, lakefile, core or paper.

```bash
export PATH="$HOME/.elan/bin:$PATH" && cd /home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp && lake env lean DPTheory/Papers/HG08_LpSchattenSCO.lean
```

| Target SHA-256 | Digest |
|---|---|
| Before | `a73285556094e3729659e58f88a0790a403f0c2f203cd246e4be877aa021f886` |
| After | `a73285556094e3729659e58f88a0790a403f0c2f203cd246e4be877aa021f886` |

### Independent declaration audit

The last source command is the gate at 7045–7108, followed only by whitespace. The last theorem is at 6960. I appended a separate enumeration **after** the gate in a temporary copy with the original relative module path. Its first 7109 lines hash identically to the target. The [temporary checker](/tmp/hg08_astra_check/DPTheory/Papers/HG08_LpSchattenSCO.lean) enumerates the local environment map without a namespace filter, calls Lean.collectAxioms on every entry, rejects custom axioms, opaque constants and all flagged declarations with no exemptions, and prints each name and dependency set. This uses Lean's own dependency collector independently of the submitted gate. It is not a second kernel implementation.

[Enumeration log](/tmp/hg08_exact_sweep.log) exited 0. **489 distinct declarations** including generated helpers. Zero unsafe, partial, opaque, implemented_by, extern or local axioms. No sorryAx or other extra dependency. A separate source scan found no sorry, admit or native_decide. The allowed dependency subsets are itemized below. The 489 entries include definitions, proofs and generated helpers.

### Adversarial probes

[Eight Lean examples](/tmp/hg08_audit_probes.lean) compiled with exit 0 and no diagnostics against a temporary import built from the same byte-identical source prefix and independent diagnostic command. The first attempt at the auxiliary counter needed an explicit Nat type. The final sweep and probe file both passed. The target compiled independently without changes.

| Probe line | Result |
|---|---|
| 8 | All queries have norm above one while the Gaussian transcript has mass one and guarded privacy at δ = 1/4000. |
| 42 | On Unit even empty adjacency cannot make a zero measure probability-guarded. |
| 46 | On Fin 1 → Empty every input obligation is vacuous. This is a boundary of the input quantifier. There is no zero-output loophole for an actual dataset. |
| 50 | Truncation maps 1 to 1/2 at threshold 1/2 and a unit vector lifts and reconstructs. |
| 57 | Private Dirac output, nonzero fixed-sign reference mean, zero symmetric sign average. |
| 67 | Independent scalar arithmetic excludes the correlation threshold under the postulated bounds. |
| 72 | The actual support at the breakpoint violates the factor-two premise. |
| 77 | With base mass on true, V(false) = 0 and V(true) = 1, the Gibbs law is pure private while expected potential exceeds D/k = 1/2 at D = 1. This tests the general privacy signature. The paper's convex-volume construction needs additional hypotheses. |

Reproduction from the project directory, while the temporary files exist, uses the following commands.

```bash
lake env lean -R /tmp/hg08_astra_check /tmp/hg08_astra_check/DPTheory/Papers/HG08_LpSchattenSCO.lean
lake env lean -R /tmp/hg08_astra_check -o /tmp/hg08_astra_check/HGAudit.olean /tmp/hg08_astra_check/HGAudit.lean
lake env bash -c 'LEAN_PATH="/tmp/hg08_astra_check:$LEAN_PATH" lean /tmp/hg08_audit_probes.lean'
```

## Appendix · Complete local inventory

P denotes propext, C denotes Classical.choice and Q denotes Quot.sound. Each row gives the entire collected set for one declaration.

<details>
<summary>P · 113 declarations</summary>

```text
P DPTheory.HG08.blockWeight._proof_1
P DPTheory.HG08.dyadicBatchSize
P DPTheory.HG08.gradHalfLpSq._proof_1
P DPTheory.HG08.liftedPenalty._proof_1
P DPTheory.HG08.liftedPenalty._proof_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.abs_liftedIP_le_dualBlockNorm_mul._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.abs_liftedIP_le_dualBlockNorm_mul._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.abs_liftedIP_le_dualBlockNorm_mul._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.abs_liftedIP_le_dualBlockNorm_mul._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.abs_liftedIP_le_dualBlockNorm_mul._simp_1_6
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.abs_liftedIP_le_dualBlockNorm_mul._simp_1_8
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptivePi_gaussian_renyiDiv_le._simp_1_1
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptivePi_gaussian_renyiDiv_le._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptivePi_gaussian_renyiDiv_le._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptivePi_gaussian_renyiDiv_le._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptivePi_gaussian_renyiDiv_le._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptivePi_gaussian_renyiDiv_le._simp_1_7
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptive_disjoint_phases_probApproxDP._simp_1_1
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_1
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_10
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_11
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_12
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_15
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_7
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_8
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_9
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.blockClipped_sq_sensitivity_le._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dualExp_dualExp._simp_1_1
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dualExp_dualExp._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dualExp_dualExp._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dualExp_dualExp._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dualExp_dualExp._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dualExp_dualExp._simp_1_7
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.even_holder_term._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.even_holder_term._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.even_holder_term._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.even_holder_term._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.even_holder_term._simp_1_6
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.even_holder_term._simp_1_8
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.fenchel_power_sup_le._simp_1_1
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.fenchel_power_sup_le._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.fenchel_power_sup_le._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.fenchel_power_sup_le._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.fenchel_power_sup_le._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.fenchel_power_sup_le._simp_1_7
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_one_step_stability._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_one_step_stability._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_one_step_stability._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_one_step_stability._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_one_step_stability._simp_1_6
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_one_step_stability._simp_1_8
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_weighted_regret_bound._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_weighted_regret_bound._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_weighted_regret_bound._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_weighted_regret_bound._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_weighted_regret_bound._simp_1_6
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_weighted_regret_bound._simp_1_8
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.gramMatrix_spectralClip._simp_1_1
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.gramMatrix_spectralClip._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.gramMatrix_spectralClip._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.gramMatrix_spectralClip._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.gramMatrix_spectralClip._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.gramMatrix_spectralClip._simp_1_7
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_midpoint._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_midpoint._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_midpoint._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_midpoint._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_midpoint._simp_1_6
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_midpoint._simp_1_8
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_smooth._simp_1_11
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_smooth._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_smooth._simp_1_6
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_smooth._simp_1_7
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_smooth._simp_1_8
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_smooth._simp_1_9
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._simp_1_8
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftedPenalty_midpoint_growth._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftedPenalty_midpoint_growth._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftedPenalty_midpoint_growth._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftedPenalty_midpoint_growth._simp_1_6
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftedPenalty_midpoint_growth._simp_1_7
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftedPenalty_midpoint_growth._simp_1_9
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.lifted_tail_interp_eq3._simp_1_1
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.lifted_tail_interp_eq3._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.lpNorm_interp._simp_1_1
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.lpNorm_interp._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.lpNorm_interp._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.lpNorm_interp._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.lpNorm_interp._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.lpNorm_interp._simp_1_7
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_norm_bounds._simp_1_1
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.pureDP_gibbs_saturation._simp_1_1
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.pureDP_gibbs_saturation._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.pureDP_gibbs_saturation._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.pureDP_gibbs_saturation._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.pureDP_gibbs_saturation._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.pureDP_gibbs_saturation._simp_1_7
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.small_delta_log_equivalence._simp_1_1
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.small_delta_log_equivalence._simp_1_2
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.small_delta_log_equivalence._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.small_delta_log_equivalence._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.small_delta_log_equivalence._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.small_delta_log_equivalence._simp_1_7
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.sum_blockWeight_le_eight._simp_1_3
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.sum_blockWeight_le_eight._simp_1_4
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.sum_blockWeight_le_eight._simp_1_5
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.sum_blockWeight_le_eight._simp_1_6
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.sum_blockWeight_le_eight._simp_1_7
P _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.sum_blockWeight_le_eight._simp_1_9
```

</details>

<details>
<summary>PCQ · 372 declarations</summary>

```text
PCQ DPTheory.HG08.LiftedFeasibleSet
PCQ DPTheory.HG08.LiftedFeasibleSet._proof_1
PCQ DPTheory.HG08.LiftedVec
PCQ DPTheory.HG08.abs_clipScalar_le_min
PCQ DPTheory.HG08.abs_le_linfNorm
PCQ DPTheory.HG08.abs_liftedIP_le_dualBlockNorm_mul
PCQ DPTheory.HG08.abs_score_le_two_D
PCQ DPTheory.HG08.abs_sub_clipScalar_le
PCQ DPTheory.HG08.abs_vecIP_le_l1_mul_linf
PCQ DPTheory.HG08.abs_vecIP_le_lpNorm_mul
PCQ DPTheory.HG08.adaptivePi_gaussian_renyiDiv_le
PCQ DPTheory.HG08.adaptive_disjoint_phases_probApproxDP
PCQ DPTheory.HG08.approxDP_group_score_transfer_eq13
PCQ DPTheory.HG08.approxDP_score_transfer_eq13
PCQ DPTheory.HG08.auxR
PCQ DPTheory.HG08.auxR_gt_one
PCQ DPTheory.HG08.auxR_le_two
PCQ DPTheory.HG08.batchClippedGrad
PCQ DPTheory.HG08.blockClipThresh
PCQ DPTheory.HG08.blockClipThresh_pos
PCQ DPTheory.HG08.blockClipThresh_zero_eq_one
PCQ DPTheory.HG08.blockClipped_sq_sensitivity_le
PCQ DPTheory.HG08.blockFTRLTranscript
PCQ DPTheory.HG08.blockFTRLTranscript_probApproxDP
PCQ DPTheory.HG08.blockFTRLTranscript_probZCDP
PCQ DPTheory.HG08.blockFTRL_probApproxDP_witness
PCQ DPTheory.HG08.blockFTRL_probApproxDP_witness._proof_1
PCQ DPTheory.HG08.blockNoiseStd
PCQ DPTheory.HG08.blockNoiseStd_pos
PCQ DPTheory.HG08.blockNoiseVarVec
PCQ DPTheory.HG08.blockNoiseVarVec._proof_1
PCQ DPTheory.HG08.blockNoiseVarVec.eq_1
PCQ DPTheory.HG08.blockNoiseVarVec_ne_zero
PCQ DPTheory.HG08.blockNorm
PCQ DPTheory.HG08.blockNormSq
PCQ DPTheory.HG08.blockNormSq_le_nine_on_K
PCQ DPTheory.HG08.blockNormSq_nonneg
PCQ DPTheory.HG08.blockNorm_nonneg
PCQ DPTheory.HG08.blockNorm_sq
PCQ DPTheory.HG08.blockRadius
PCQ DPTheory.HG08.blockRadius_pos
PCQ DPTheory.HG08.blockSum
PCQ DPTheory.HG08.blockSum_add
PCQ DPTheory.HG08.blockSum_smul
PCQ DPTheory.HG08.blockTailSum
PCQ DPTheory.HG08.blockThresh
PCQ DPTheory.HG08.blockThresh_eq_pow_of_lt
PCQ DPTheory.HG08.blockThresh_ge_h
PCQ DPTheory.HG08.blockThresh_last_eq_dim
PCQ DPTheory.HG08.blockThresh_le_dim
PCQ DPTheory.HG08.blockThresh_le_two_pow_mul_prev
PCQ DPTheory.HG08.blockThresh_lt_dim_of_lt
PCQ DPTheory.HG08.blockThresh_pos
PCQ DPTheory.HG08.blockThresh_succ
PCQ DPTheory.HG08.blockThresh_zero
PCQ DPTheory.HG08.blockWeight
PCQ DPTheory.HG08.blockWeight_le_one
PCQ DPTheory.HG08.blockWeight_pos
PCQ DPTheory.HG08.clarkson_midpoint_vector
PCQ DPTheory.HG08.clipScalar
PCQ DPTheory.HG08.clipScalar_eq_self_of_abs_le
PCQ DPTheory.HG08.clipVec
PCQ DPTheory.HG08.clipping_bias_eq4
PCQ DPTheory.HG08.clipping_inner_product_cost
PCQ DPTheory.HG08.donsker_varadhan_klDiv
PCQ DPTheory.HG08.dualBlockNorm
PCQ DPTheory.HG08.dualBlockNormSq
PCQ DPTheory.HG08.dualExp
PCQ DPTheory.HG08.dualExp_dualExp
PCQ DPTheory.HG08.dualExp_le_two
PCQ DPTheory.HG08.dualExp_pos
PCQ DPTheory.HG08.dualExp_sub_one_div_dualExp
PCQ DPTheory.HG08.dualExp_sub_one_mul
PCQ DPTheory.HG08.dualMapLp
PCQ DPTheory.HG08.dualMapLp.eq_1
PCQ DPTheory.HG08.dualMapLp_norm_and_ip
PCQ DPTheory.HG08.dyadicBatch
PCQ DPTheory.HG08.dyadicBatch._proof_2
PCQ DPTheory.HG08.dyadicBatchOffset
PCQ DPTheory.HG08.dyadicBatchOffset.eq_1
PCQ DPTheory.HG08.dyadicBatchOffset_le
PCQ DPTheory.HG08.dyadicBatchOffset_succ
PCQ DPTheory.HG08.dyadicBatch_partition
PCQ DPTheory.HG08.epsDeltaClose_of_renyiDiv_le
PCQ DPTheory.HG08.erm_delta_sum_bound_t1
PCQ DPTheory.HG08.erm_delta_sum_bound_tgt1
PCQ DPTheory.HG08.erm_midpoint_stability_eq7
PCQ DPTheory.HG08.fenchel_power_sup_attained
PCQ DPTheory.HG08.fenchel_power_sup_le
PCQ DPTheory.HG08.fingerprinting_contradiction_core
PCQ DPTheory.HG08.fingerprinting_identity_1d
PCQ DPTheory.HG08.fingerprinting_identity_eq12
PCQ DPTheory.HG08.fingerprinting_intermediate_rate_eq10
PCQ DPTheory.HG08.flatBlockDim
PCQ DPTheory.HG08.frobNormSq
PCQ DPTheory.HG08.frobNormSq_nonneg
PCQ DPTheory.HG08.frobNormSq_spectralClip_le
PCQ DPTheory.HG08.frobNormSq_spectralProj_mul
PCQ DPTheory.HG08.ftrl_one_step_stability
PCQ DPTheory.HG08.ftrl_weighted_btl
PCQ DPTheory.HG08.ftrl_weighted_regret_bound
PCQ DPTheory.HG08.gaussianPi
PCQ DPTheory.HG08.gaussianPiKernel
PCQ DPTheory.HG08.gaussianPiKernel._proof_1
PCQ DPTheory.HG08.gaussianPiKernel.congr_simp
PCQ DPTheory.HG08.gaussianPiRatio
PCQ DPTheory.HG08.gaussianPi_eq_withDensity
PCQ DPTheory.HG08.gibbsMeasure
PCQ DPTheory.HG08.gibbsMeasure._proof_1
PCQ DPTheory.HG08.gibbsMeasure_isProbabilityMeasure
PCQ DPTheory.HG08.gibbsPartition
PCQ DPTheory.HG08.gibbsPartition_pos_and_integrable
PCQ DPTheory.HG08.gibbs_kl_generalization_bound
PCQ DPTheory.HG08.gibbs_scaling_utility_bound
PCQ DPTheory.HG08.gradHalfLpSq
PCQ DPTheory.HG08.gradHalfLpSq.eq_1
PCQ DPTheory.HG08.gramEigenvectorMat
PCQ DPTheory.HG08.gramEigenvectorMat_mul_transpose
PCQ DPTheory.HG08.gramMatrix
PCQ DPTheory.HG08.gramMatrix_eigenvalues_nonneg
PCQ DPTheory.HG08.gramMatrix_isHermitian
PCQ DPTheory.HG08.gramMatrix_posSemidef
PCQ DPTheory.HG08.gramMatrix_spectralClip
PCQ DPTheory.HG08.gramMatrix_spectralProj_mul
PCQ DPTheory.HG08.gramMatrix_spectral_decomp
PCQ DPTheory.HG08.half_lpNorm_sq_midpoint
PCQ DPTheory.HG08.half_lpNorm_sq_smooth
PCQ DPTheory.HG08.half_lpNorm_sq_strongConvex
PCQ DPTheory.HG08.hasDerivAt_rademacherProdWeight
PCQ DPTheory.HG08.hasDerivAt_rademacherWeight
PCQ DPTheory.HG08.instIsMarkovKernelGaussianPiKernel
PCQ DPTheory.HG08.instIsProbabilityMeasureGaussianPi
PCQ DPTheory.HG08.inv_add_inv_dualExp
PCQ DPTheory.HG08.kl_ge_two_kappa_pow
PCQ DPTheory.HG08.l1Norm_sub_clipVec_le
PCQ DPTheory.HG08.liftVector
PCQ DPTheory.HG08.liftVector_mem_liftedFeasibleSet
PCQ DPTheory.HG08.liftedFeasibleSet_convex
PCQ DPTheory.HG08.liftedIP
PCQ DPTheory.HG08.liftedPenalty
PCQ DPTheory.HG08.liftedPenalty_midpoint_growth
PCQ DPTheory.HG08.lifted_tail_interp_eq3
PCQ DPTheory.HG08.linfNorm
PCQ DPTheory.HG08.linfNorm_add_le
PCQ DPTheory.HG08.linfNorm_le_iff
PCQ DPTheory.HG08.linfNorm_le_lpNorm
PCQ DPTheory.HG08.linfNorm_nonneg
PCQ DPTheory.HG08.linfNorm_smul
PCQ DPTheory.HG08.linfNorm_sub_le
PCQ DPTheory.HG08.lintegral_gaussianPiRatio_rpow
PCQ DPTheory.HG08.localizedFTRL_probApproxDP
PCQ DPTheory.HG08.lpNorm
PCQ DPTheory.HG08.lpNorm.eq_1
PCQ DPTheory.HG08.lpNormPow
PCQ DPTheory.HG08.lpNormPow.eq_1
PCQ DPTheory.HG08.lpNormPow_eq_zero_iff
PCQ DPTheory.HG08.lpNormPow_nonneg
PCQ DPTheory.HG08.lpNormPow_smul
PCQ DPTheory.HG08.lpNormPow_two
PCQ DPTheory.HG08.lpNormPow_zero
PCQ DPTheory.HG08.lpNormSq_clipVec_le
PCQ DPTheory.HG08.lpNorm_add_le
PCQ DPTheory.HG08.lpNorm_eq_zero_iff
PCQ DPTheory.HG08.lpNorm_interp
PCQ DPTheory.HG08.lpNorm_le_card_rpow_mul
PCQ DPTheory.HG08.lpNorm_le_dim_rpow_mul
PCQ DPTheory.HG08.lpNorm_le_of_le
PCQ DPTheory.HG08.lpNorm_neg
PCQ DPTheory.HG08.lpNorm_nonneg
PCQ DPTheory.HG08.lpNorm_one_eq
PCQ DPTheory.HG08.lpNorm_rpow
PCQ DPTheory.HG08.lpNorm_smul
PCQ DPTheory.HG08.lpNorm_sub_le
PCQ DPTheory.HG08.lpNorm_sum_le
PCQ DPTheory.HG08.lpNorm_two_sq
PCQ DPTheory.HG08.lpNorm_zero
PCQ DPTheory.HG08.lp_upper_calibration_bound
PCQ DPTheory.HG08.matrixSpectralLift
PCQ DPTheory.HG08.matrixSpectralLift_norm_bounds
PCQ DPTheory.HG08.matrixSpectralLift_sum_eq
PCQ DPTheory.HG08.matrix_fingerprinting_intermediate_rate_eq10
PCQ DPTheory.HG08.matrix_rate_breakpoint_intermediate
PCQ DPTheory.HG08.matrix_spectral_lift_witness
PCQ DPTheory.HG08.measurable_gaussianPiRatio
PCQ DPTheory.HG08.measurable_gaussianPiRatio_joint
PCQ DPTheory.HG08.minimaxPrivRate
PCQ DPTheory.HG08.minimax_rate_separation_p3_witness
PCQ DPTheory.HG08.minimax_rate_separation_p4_witness
PCQ DPTheory.HG08.mul_deriv_rademacherWeight
PCQ DPTheory.HG08.nonprivate_lecam_affinity_bound
PCQ DPTheory.HG08.nuclearTail_sub_spectralClip_le
PCQ DPTheory.HG08.numBlockSteps
PCQ DPTheory.HG08.one_lt_dualExp
PCQ DPTheory.HG08.one_sub_sq_mul_rademacherProdWeight_deriv
PCQ DPTheory.HG08.preTruncation_linearization_bound
PCQ DPTheory.HG08.pureDP_gibbs_saturation
PCQ DPTheory.HG08.quadForm_gramMatrix_spectralProj_le
PCQ DPTheory.HG08.rademacherProdWeight
PCQ DPTheory.HG08.rademacherWeight
PCQ DPTheory.HG08.rademacherWeight.eq_1
PCQ DPTheory.HG08.scalar_erm_dp_lower_bound
PCQ DPTheory.HG08.scaled_clipped_l2_le_sqrt_dim
PCQ DPTheory.HG08.schattenInfNorm
PCQ DPTheory.HG08.schattenNorm
PCQ DPTheory.HG08.schattenNormPow_two_eq_frobNormSq
PCQ DPTheory.HG08.schattenNorm_interp
PCQ DPTheory.HG08.schattenNorm_q_le_of_rank_le
PCQ DPTheory.HG08.sco_delta_sum_bound
PCQ DPTheory.HG08.sco_phase_telescoping_sum
PCQ DPTheory.HG08.section5_renyi_to_epsDelta
PCQ DPTheory.HG08.signVal
PCQ DPTheory.HG08.signVal.eq_1
PCQ DPTheory.HG08.signVal_sq
PCQ DPTheory.HG08.singularVal
PCQ DPTheory.HG08.singularVal_nonneg
PCQ DPTheory.HG08.singularVal_sq
PCQ DPTheory.HG08.small_delta_log_equivalence
PCQ DPTheory.HG08.smoothV
PCQ DPTheory.HG08.smoothV_even
PCQ DPTheory.HG08.smoothV_ge_four
PCQ DPTheory.HG08.smoothV_ge_two_mul
PCQ DPTheory.HG08.sparsePrototype_lipschitz
PCQ DPTheory.HG08.sparsePrototype_lpNorm_q_le
PCQ DPTheory.HG08.spectralClip
PCQ DPTheory.HG08.spectralProj
PCQ DPTheory.HG08.spectralProj_transpose
PCQ DPTheory.HG08.statRate
PCQ DPTheory.HG08.sum_abs_mul_le_lpNorm_mul
PCQ DPTheory.HG08.sum_blockWeight_le_eight
PCQ DPTheory.HG08.totalBlockWeight
PCQ DPTheory.HG08.totalBlockWeight_pos
PCQ DPTheory.HG08.trace_gramMatrix_eq_frobNormSq
PCQ DPTheory.HG08.transpose_mul_gramEigenvectorMat
PCQ DPTheory.HG08.unclipped_sensitivity_violates_zcdp
PCQ DPTheory.HG08.unclipped_sensitivity_violates_zcdp._proof_1
PCQ DPTheory.HG08.unnoised_ftrl_not_probApproxDP
PCQ DPTheory.HG08.vecIP
PCQ DPTheory.HG08.vecIP.eq_1
PCQ DPTheory.HG08.vecIP_add_left
PCQ DPTheory.HG08.vecIP_add_right
PCQ DPTheory.HG08.vecIP_comm
PCQ DPTheory.HG08.vecIP_smul_left
PCQ DPTheory.HG08.vecIP_smul_right
PCQ DPTheory.HG08.vecIP_sub_left
PCQ DPTheory.HG08.vecIP_sub_right
PCQ DPTheory.HG08.vecIP_zero_left
PCQ DPTheory.HG08.vecIP_zero_right
PCQ DPTheory.HG08.vector_intermediate_regime_eq
PCQ DPTheory.HG08.vector_lift_p3_witness
PCQ DPTheory.HG08.vector_lift_p4_witness
PCQ DPTheory.HG08.vector_minimaxPrivRate_eq
PCQ DPTheory.HG08.zcdp_to_approxDP_at_H
PCQ DPTheory.HG08.zero_measure_not_probApproxDP
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.abs_liftedIP_le_dualBlockNorm_mul._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.abs_liftedIP_le_dualBlockNorm_mul._simp_1_7
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptivePi_gaussian_renyiDiv_le._simp_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptivePi_renyi_moment_le
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptivePi_succ_eq_map_snoc
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptive_disjoint_phases_probApproxDP._proof_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptive_disjoint_phases_probApproxDP._proof_1_3
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptive_disjoint_phases_probApproxDP._proof_1_4
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptive_disjoint_phases_probApproxDP._proof_1_5
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.adaptive_disjoint_phases_probApproxDP._proof_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13._simp_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.approxDP_score_transfer_eq13.match_1_13
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.auxR_gt_one._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.auxR_le_two._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.blockClipped_sq_sensitivity_le._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.blockClipped_sq_sensitivity_le._proof_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.blockClipped_sq_sensitivity_le._proof_1_3
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.blockFTRLTranscript_probZCDP._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.blockFTRL_probApproxDP_witness._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.blockFTRL_probApproxDP_witness._proof_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.blockNoiseStd_pos._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.blockNoiseStd_pos._proof_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.clipping_bias_eq4._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dualExp_dualExp._simp_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dualMapLp_norm_and_ip._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dualMapLp_norm_and_ip._proof_1_4
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dualMapLp_norm_and_ip._proof_1_5
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatch._proof_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatchOffset_le._proof_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatchOffset_le._proof_1_3
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatch_partition._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatch_partition._proof_1_10
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatch_partition._proof_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatch_partition._proof_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatch_partition._proof_1_7
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatch_partition._proof_1_8
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatch_partition._proof_1_9
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatch_partition._simp_1_3
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatch_partition._simp_1_4
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.dyadicBatch_partition._simp_1_5
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.even_holder_term
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.even_holder_term._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.even_holder_term._simp_1_7
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.even_pow_abs
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.exp_sub_exp_neg_le_ten_sqrt
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.fenchel_power_sup_le._simp_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.finSnocMeasurableEquiv
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.finSnocMeasurableEquiv._proof_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.finSnocMeasurableEquiv._proof_3
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_one_step_stability._proof_1_9
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_one_step_stability._simp_1_7
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_weighted_regret_bound._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_weighted_regret_bound._simp_1_7
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.gaussianPiKernel_apply
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.gaussianPiRatio_piFinSuccAbove_symm
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.gaussianPi_eq_map_succ
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.gibbs_scaling_utility_bound.match_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.gramMatrix_spectralClip._simp_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_midpoint._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_midpoint._simp_1_7
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_smooth._proof_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_smooth._proof_1_3
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_smooth._proof_1_4
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_smooth._simp_1_10
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.half_lpNorm_sq_strongConvex._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.hasDerivAt_finset_prod_rademacher
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.instIsMarkovKernelGaussianPiKernel._proof_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._proof_1_12
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._proof_1_13
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._proof_1_14
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._proof_1_15
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._proof_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._proof_1_3
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._proof_1_4
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._proof_1_5
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._proof_1_9
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._simp_1_10
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._simp_1_11
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._simp_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftVector_mem_liftedFeasibleSet._simp_1_7
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftedPenalty_midpoint_growth._abel_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftedPenalty_midpoint_growth._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftedPenalty_midpoint_growth._simp_1_8
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.linfNorm_smul._simp_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.lpNorm_interp._simp_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_norm_bounds._proof_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_norm_bounds._proof_1_7
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_norm_bounds._proof_1_8
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_norm_bounds._proof_1_9
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_norm_bounds._simp_1_3
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_norm_bounds._simp_1_4
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_norm_bounds._simp_1_5
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_norm_bounds._simp_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_sum_eq._proof_1_3
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_sum_eq._proof_1_4
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_sum_eq._proof_1_5
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_sum_eq._proof_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_sum_eq._proof_1_7
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_sum_eq._simp_1_8
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_sum_eq._simp_1_9
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.matrixSpectralLift_sum_eq.match_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.mul_sub_exp_add_one_le_klFun
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.nonprivate_lecam_affinity_bound._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.nonprivate_lecam_affinity_bound._proof_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.prod_withDensity_eq
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.pureDP_gibbs_saturation._simp_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.renyi_moment_step_compProd_map
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.rpow_add_le_add_rpow
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.schattenNorm_q_le_of_rank_le._simp_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.schattenNorm_q_le_of_rank_le._simp_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.schattenNorm_q_le_of_rank_le._simp_1_3
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.small_delta_log_equivalence._simp_1_6
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.smoothV_ge_four._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.sparsePrototype_lipschitz._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.sum_blockWeight_le_eight._proof_1_1
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.sum_blockWeight_le_eight._proof_1_10
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.sum_blockWeight_le_eight._proof_1_2
PCQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.sum_blockWeight_le_eight._simp_1_8
```

</details>

<details>
<summary>PQ · 4 declarations</summary>

```text
PQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.finSnocMeasurableEquiv._proof_1
PQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.ftrl_one_step_stability._simp_1_1
PQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftedPenalty_midpoint_growth._simp_1_10
PQ _private.DPTheory.Papers.HG08_LpSchattenSCO.0.DPTheory.HG08.liftedPenalty_midpoint_growth._simp_1_11
```

</details>
