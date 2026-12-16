# HG06 Round 1 adversarial Lean audit

**MAJOR REVISION · 1 P0 · 4 P1 · 3 P2**

The calibrated mechanism has a real, normalized worst-case privacy proof. I found no singular-input escape. The advertised approximate-DP preconditioning lower bound, however, assumes a scalar inequality already stronger than its conclusion. The pure-DP theorem changes the probability experiment. The paper’s end-to-end statistical and computational claims exceed what the file proves. These are findings about the formalization, not counterexamples to the paper’s mathematical results.

I compared the statements and definitions in [HG06_NonlinearGLM.lean](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/HG06_NonlinearGLM.lean) against [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-06/astra/SOLUTION.md). Line numbers below refer to the audited Lean file unless otherwise indicated. P0 means a claimed principal result is effectively assumed, P1 means a substantial theorem or integration gap, and P2 means a narrower scope or wording defect. The eight numbered findings are the complete count.

## Findings in priority order

### 1 · P0 · The approximate-DP obstruction is assumed in scalar form

At 6685–6699, `SpikedGaussianScoreAssumptions d r n g ε δ` has one field. Eliminate its existential variable. It is **equivalent** to

    d(45r/64 − r²/d) ≤ n(2εg√r + 2δg√(dr)).

The forward implication is transitivity. For the reverse implication set the supposed total score equal to the left endpoint. There is no random variable, probability law, projector, estimator, success event, privacy predicate or relation between g and the spike. With 2r ≤ d the left side already exceeds dr/5 for positive r. Dividing gives the claimed bound directly. This hypothesis can be inhabited solely by making n sufficiently large. It precludes the difficult small-n case before any estimator enters the statement.

Contrary to 6683–6693 and 117–121, this packages the *result* of applying success, the rotation identity, moment bounds **and DP**. Neither `approxDP_score_bound` nor `preconditioner_to_projector_overlap` is used in the theorem. The nonprivate d/(25g²) arm of paper Eq. (9) is also absent. The theorem is valid arithmetic. It provides no independent evidence for the claimed statistical obstruction.

**Required repair.** Quantify over a normalized private estimator and the spiked experiment, link g to s = 16C, and transport success through the projector map. If leaving rotation calculus external, assume an identity for actual scores and separate replacement moments. Derive both endpoints, including the DP upper bound, inside Lean. Otherwise rename this a scalar corollary and withdraw the claim to have formalized the obstruction.

### 2 · P1 · The pure-DP comparison uses a different experiment

At 6734–6754, `RandomProjectorOverlapTail` supplies measurability and two mass bounds for one event. In `preconditioner_pureDP_lower_bound` these are masses under M(D_target) and M(D_fixed) for two deterministic datasets. Group privacy and the logarithmic manipulation are genuine. No prior, random P, sampled input, preconditioner, projector-valued output or overlap appears.

Paper §8 controls success **averaged over P and samples**, and bounds the independent event averaged over P for each fixed Q. For a fixed P, a constant output Q=P has success one, so one cannot insert the prior tail pointwise. Even the two average bounds together need not produce a simultaneous witness for the intended events. For example, on two equally weighted parameters with disjoint success events, take target probabilities (1, 1/2), fixed probabilities (1/2, 0), and independent bound 1/4. The averages meet both thresholds and neither parameter does. This illustrates the quantifier issue, with no claim that these numbers model a private Gaussian estimator.

**Required repair.** Apply group privacy for each parameter and dataset to its event, then integrate both sides before inserting the success and independent bounds. Alternatively prove the joint-law comparison first. Use `ProbPureDP` for estimator semantics. Raw `PureDP` accepts zero, though the success premise here excludes the zero mechanism.

### 3 · P1 · Privacy holds across all datasets, with external implementation contracts

The scope claim at 99–104 is too strong. At 4564–4584, `glmMechanism_probApproxDP` takes numerical and link hypotheses **plus** two universal proofs about supplied functions on every X with q(X)<k. One controls coefficient error in the actual G metric by n⁻². The other controls certificate error at those approximate coefficients by ℓ. These are substantive obligations on arbitrary functions, distinct from public hyperparameter checks. They assume neither DP nor a good input distribution. Exact roots and exact Rayleigh values satisfy them, and the logistic witness discharges them.

The file does not present a single theorem taking the paper's parameters, performing Eq. (1) checks, choosing finite solver steps and a certified Rayleigh approximation, and returning a private mechanism including deterministic failure on failed **public** checks. The definition at 4531 only tests weighted positive definiteness and score positivity. Solver iteration is proved separately. No PSD bisection implementation or polynomial cost proof is supplied, even in exact arithmetic. The finite-bit exclusions at 122–127 are appropriate.

**Required repair.** Add a public-check wrapper and derive the budget and approximation contracts for its actual implementation. Exact Rayleigh values suffice for a mathematical privacy specialization. Document the additional algorithmic work for a polynomial-time claim. Keep the existing general composition theorem.

### 4 · P1 · The headline inequality does not imply the theorem’s prerequisites

At 5849–5863, `headline_sample_rate` bounds a scalar radius assuming four sample inequalities and upper bounds on D, V and U in terms of a free L. It does not construct L, control the n-dependent J and M, establish Eq. (1), or conclude anything about an output law. There is no iid success theorem or input-to-output measurability result for random data. The explicitly scoped concentration gap is legitimate. It does not explain the separate missing public arithmetic.

**Concrete separation.** Take d=1, α=ε=μ=K=M=1, Γ=B=0, identity link, δ=1/2, β=1/4, L=20, n=4,000,000,000. Paper definitions give D=5, H=8, J=40, V=11, U=43, k=54. All the displayed Lean rate hypotheses hold, including the privacy sample inequality at equality. But a=4√(11/n)≈0.00020976 exceeds μr₀/8=1/10240≈0.00009766. Thus the paper’s wrapper would always fail. This refutes an inference from this lemma alone, not the paper’s sufficiently-large-constant argument. Zero signal and noiseless responses permit M=1 here.

**Required repair.** Prove simultaneous sufficient bounds for calibration and accuracy, then compose with `accuracy_on_good_event` for the same mechanism. State the remaining iid probability and measurability work separately.

### 5 · P1 · No theorem transports the released law under feature transformations

Lines 5105–5112, 5209–5212 and 5256–5259 establish filter, Gram, Rayleigh, exact-root and prediction-metric transformations under invertible linear feature maps. The claim of complete equivariance at 76–77 goes further. There is no pushforward equality for `glmMechanism`, nor a transformation theorem for its arbitrary approximations. Bounded approximation errors alone do not ensure equivariance. For example, perturb the exact certificate by ℓ on just one member of a transformed pair. Both contracts can hold while the score changes in the unsaturated region.

**Required repair.** Fix an equivariant solver and certificate, prove their transformation rules, and use orthogonal Gaussian invariance to transport the noise law, preserving the failure atom. Otherwise restrict the claim to the named deterministic quantities. The radius algebra itself is free of a condition-number factor.

### 6 · P2 · The design-event inventory is inaccurate

Lines 112–116 attribute a clean-response bound to `GoodDesignEvent`. Its six fields at 5276–5286 contain no bound on |yᵢ| or |f(t*ᵢ)|. The event assumes a bound on the already clipped, regularized, weighted gradient. In particular changing a label above M to an arbitrarily larger value leaves that gradient and all other fields unchanged. Clean-response control is an upstream way of establishing the event. Describe it there. The conditional implication remains meaningful.

### 7 · P2 · The worst-case solver bound loses a factor in the summary

Line 75 reports M n^(3/2). At 4920–4923 the theorem states **2M n^(3/2)** under positive definiteness, n≥1 and the link contract, matching paper §6. Correct the summary or supply the stronger theorem.

### 8 · P2 · The forced gate is not globally pure private

Lines 69–70 need the paper’s both-positive qualifier. At 4489, zero score forces zero pass mass. A positive score has strictly positive pass mass, so a zero/positive comparison cannot satisfy a finite pure ratio on that event. The proof correctly uses a δ/32 transition there. The full theorem concludes (ε,δ), without exporting the tighter ideal (ε,δ/4) slack used for discretization in the paper.

## Statement-by-statement audit

### Sections 1–2 · Model, peeling and Gram stability

- `Dataset n d` is a full array of real feature/label pairs. `RowReplaceAdj` at 148 permits equality or agreement away from one index. It is symmetric and covers changes to both features and labels. The Hamming equivalence at 161 precludes a label-only restriction. The paper assumes n,d≥1. Privacy additionally requires 1≤k<n, so it does not cover n=1 without a wrapper.
- At 195–215, 460–466 and 847 the quadratic form, PSD difference order, spectral factors and sum of absolute Hermitian eigenvalues have the intended meanings. A square root of the quadratic form alone would be a poor norm for singular G. The relevant metric results use positive definiteness. The inverse-order and leverage lemmas at 725 and 813 work in that regime.
- `IsFeasible` at 1004 requires positive definiteness **and** the leverage bound. The totalized inverse on a singular matrix cannot admit it. `greatestFeasible` unions all feasible subsets. The empty-family union is empty, with feasibility asserted only given existence. `peelLoop_eq_greatestFeasible` at 1164 quantifies over every valid choice rule with n deletion steps. Validity at 1091 demands a true violator or exhaustion on a full-rank set. A finite search can meet it. Both fuel branches check rank. No circular requirement to return the greatest set.
- `filterScore_neighbor_diff_le_two` at 1324 uses a denominator condition through k and no full-rank premise. The minimum at 1278 includes 0 and k. The shift at 1189 and inclusion at 1223 have the correct direction. A change to or from rank deficiency remains covered.
- `avgWeight_neighbor_l1_bounds` at 1564 assumes both q<k and counts each version of the replaced row separately. It gives each directional unchanged-row sum ≤1 and total ≤4. The average covers exactly k through 2k−1. At 1484 and 1671 positive definiteness and cross-leverage follow on qualifying inputs. `weightedGram_nuclearNorm_le` at 1794 uses the relative perturbation in the first metric and bound 4ℓ. Its explicit positivity and Hermitian proofs are supplied in the release argument. `rayleighH_neighbor_diff_le` at 2203 gives 8ℓ for a common vector, with two qualified designs and d>0. The fallback value at 2011 is outside that result. Movement uses the separate Lipschitz estimate at 2301.

### Section 3 · Fit and certificate

- `LinkSpec` at 2371 requires normalization, monotonicity, Lipschitz control, a positive local secant bound, and window clipping protection. `gradF` at 2447 clips both response and link, and uses the same weighted G for the ridge divided by n. The formal optimizer is defined by a score root. There is no separate integral-objective minimization theorem. This score specification suffices for the stated release analysis.
- `solverStep_contraction` at 2484 compares two arbitrary points by factor 1−1/(2n). `exists_unique_gradF_eq_zero` at 2703 proves a unique root under n≥1, the link and G positive definite. The choice at 2786 is justified there. On a zero design the gradient is identically zero and uniqueness would be false. The mechanism never needs such uniqueness on failure.
- `self_bounding_gNorm_sq` at 2863 gives both quadratic inequalities from h(b)≥1/8, including b=0. At 2917 and 3071 the neighboring gradient and local monotonicity lemmas lead to `neighbor_minimizer_trapping` at 3182. It needs both designs qualified but only the first curvature certificate. It yields 192M√ℓ/μ and the ball radius. `neighbor_approx_and_certificate_sensitivity` at 3288 uses two root and approximation contracts, only the first approximate certificate above 1/6, and concludes 200M√ℓ/μ and 1024Mℓ/μ.
- `abs_safetyScore_sub_le_one` at 3416 drops both qualification premises. If q=k the score is zero, while the other side is bounded by the first score component. If both certificates are low, the positive parts vanish. Either high side can supply the one-sided estimate. No assumption that both tests pass.

### Section 4 · Worst-case privacy

**All datasets for fixed admissible functions and public parameters — yes. Zero external premises for the generic theorem — no.** The conclusion is the actual probability-guarded DP predicate, including its normalization conjunct. See [Defs.lean](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Defs.lean) lines 217–248. It quantifies over every measurable event, with both directions obtained by symmetry. It requires nonnegative budgets. The theorem permits δ≥1 as well, but works at nontrivial δ<1, including 1/10 in the probes.

`stdGaussian_map_orthogonal` at 3634 is equality of pushforwards of the actual product of unit Gaussians. `gaussianRelease` at 3933 maps that measure by the shifted scaled inverse square root. `gaussianRelease_epsDeltaClose` at 3952 proves directed (ε/2,δ/4) closeness under SPD, perturbation, whitened shift and budget hypotheses. These are discharged for the two-positive case inside the outer theorem. The Gaussian law is never required for a singular inverse.

`glmMechanism_isProbabilityMeasure` at 4544 needs ε>0 and no score accuracy or rank premise. The sum type distinguishes failure from a vector, including a zero vector. Its positive branch mixes failure and a mapped probability measure with complementary weights. The other branch is a unit Dirac mass. At 4732 onward the proof handles a zero-score side by near-failure bounds for arbitrary events, including those containing the failure atom. Thus rank failure, no feasible set, q=k, and a zero certificate score despite good rank cannot disappear through conditioning. Conversely q=0 alone need not force release.

### Section 5 · Computation and utility

`solverIter_le_inv_n_sq` at 4976 gives the n⁻² G-error from zero at any integer m≥2n log(4Mn⁴) for exact steps. The probe `solverContract` derives its rank premise from qualification. The equivariance statements have the scope in finding 5. `stdGaussian_eucNorm_tail` at 5290 gives exp(−H) for threshold 4√V, V≥3d+H and H>0. The β/64 specialization needs the explicit exponential calibration.

`accuracy_on_good_event` at 5351–5378 is a genuine bound for **the same named mechanism at the fixed input**. It derives q=0, every weight one, s=k/2 and bad mass ≤β/4. The bad event includes every failure and exactly the vectors whose prediction error exceeds Eq. (2). It includes both randomization stages. There is no success conditioning and the design event contains no conclusion about test success or output error. It assumes empirical Gram bounds, a window Gram lower bound, a uniform small-subset upper bound, a population-metric row bound and a gradient bound. Those are deterministic restrictions. The two approximation obligations here are local to D. Joint privacy would require the global obligations and noise calibration of Section 4. In particular accuracy alone allows any positive τ. `headline_sample_rate` is the separate algebraic result in finding 4.

### Section 6 · What survives of the lower bounds

`preconditioner_to_projector_overlap` at 6120 handles nonsymmetric invertible T. Its scale sandwich is a natural witness for bounded condition number. The matrix algebra at 6061 transfers it to the inverse product. The output at 6106 depends on that product and r, without access to P. The conclusion includes symmetry, idempotence, trace r and overlap ≥15r/16 at s=16C. This is a legitimate pointwise reduction. It does not construct measurable postprocessing for random invalid or tied outputs.

`approxDP_score_bound` at 6578 takes probability laws, closeness in both directions, 0≤ε≤1, a bounded measurable statistic with constant envelope and zero Q-mean. It proves the indicated integral bound. In paper Eq. (8), replacement centering holds after averaging the original row, while its envelope is random. Conditional output laws for fixed data need not be centered. A bridge could first retain the reference mean in a conditional inequality, then integrate and cancel it. This is part of the missing work in finding 1. The two final lower-bound statements are assessed in findings 1 and 2.

### Section 7 · All six controls

| Declaration | What the statement certifies |
|---|---|
| `zero_measure_not_probApproxDP` (6797) | Zero mass fails normalization at every budget, including trivial δ. |
| `unnoised_mle_not_probApproxDP` (6809) | A deterministic regularized identity-link fit fails for every δ<1 on 32 one-dimensional rows. This tests that particular fit. |
| `logistic_link_satisfies_LinkSpec` (6922) | Centered sigmoid, every B≥0, μ=exp(−(B+1))/4, M=1. The separate ridge cap still matters. |
| `large_condition_number_outlier_witness` (7098) | Explicit diagonal scaling, removal of a 10⁹ outlier at threshold 1/4, metric invariance and shift identity. This is a filter test, not a population accuracy experiment. |
| `end_to_end_mechanism_witness` (7354) | Exact logistic fit and certificate, n=20 million, d=2, ε=1, δ=0.1. Normalization and privacy hold globally and the balanced input gets score 20. The independent probe strengthens the gate claim to actual vector mass >1/2. These are privacy parameters, not a witness of Eq. (1) or iid utility. |
| `preconditioner_reduction_witness` (7378) | A concrete nonsymmetric T, rank-one projector and overlap ≥15/16. It validates the pointwise reduction only. |

The scope block correctly excludes the paper’s finite-bit simulation, logistic lower bound and range packing. The remaining qualifications needed for its claims are given above.

## Verification record

- Before SHA-256 `1b47c6467b5be506b650c8056194a084252b7ba3656d037ed954a370b002f2f2`
- After SHA-256  `1b47c6467b5be506b650c8056194a084252b7ba3656d037ed954a370b002f2f2`
- Lean v4.37.0. From the requested lean-dp directory with the elan path prepended, `lake env lean DPTheory/Papers/HG06_NonlinearGLM.lean` exited **0, 0 errors, 0 warnings**. The [compile log](/tmp/hg06_compile.log) contains two informational ring tactic suggestions, 34 printed axiom reports and the built-in gate. No leanchecker invocation. No protected files edited.
- I verified a byte-identical source prefix on a [temporary copy](/tmp/hg06_astra_sweep/HG06Audit.lean) and appended an independent command **after** the original gate. It lists every local environment entry without namespace, visibility or safety exemptions, checks declaration metadata and runs Lean.collectAxioms per name. The temporary module name changes the private-name prefix. The original gate begins at 7471 and its final log is the last line, 7534. There are no trailing declarations.
- [Complete inventory](/tmp/hg06_astra_sweep/declarations.tsv) has **478 unique names**, including 141 private-prefixed entries. Columns are name, unsafe, partial, opaque, axiom declaration, extern, implemented-by target and transitive axiom array. All five flags are false and all implementation targets absent. Axiom sets comprise 8 empty, 31 propext only, 7 propext plus Quot.sound, and 432 with all three allowed axioms. No sorryAx or extra axioms. The independent command uses the Lean environment and collector, not an independent kernel implementation.
- [Adversarial Lean probes](/tmp/hg06_audit_probes.lean) imported the temporary module. [Final log](/tmp/hg06_astra_sweep/probes.log) shows only permitted axioms. Exit **0**, no errors or warnings. Reproduce from lean-dp with the commands below.

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean -j2 -R /tmp/hg06_astra_sweep -o /tmp/hg06_astra_sweep/HG06Audit.olean /tmp/hg06_astra_sweep/HG06Audit.lean
lake env bash -c 'LEAN_PATH=/tmp/hg06_astra_sweep:$LEAN_PATH lean /tmp/hg06_audit_probes.lean'
```

The general `singular` probe proves all thresholds empty, q=k for k≤n, weighted G=0 and exact failure for **arbitrary** supplied functions when the full Gram is not positive definite. `realDP` independently instantiates the main theorem with the identity link, ℓ=10⁻⁴, k=1, ε=1, δ=0.1, D=8 and exact fit/certificate for all n≥100. `transitions` tests zero rows, one nonzero axis with a 10²⁰ label, and a second independent axis with a −10²⁰ label. It proves both singular outputs equal failure, the third raw Gram positive definite, and directed closeness including both directions across the rank change. Full raw rank here does not assert release. `pass_and_private` uses the separate nonlinear witness and proves q=0 and mass >1/2 on the measurable vector event. Other probes check zero mass in raw pure DP and its exclusion by success, the scalar equivalence, the rate counterexample and the finite-step solver obligation.

**Disposition.** Retain the calibrated worst-case privacy theorem, deterministic-event accuracy and pointwise reduction. Require revision before describing this file as an end-to-end formalization of the paper’s sample guarantee and both preconditioning lower bounds.
