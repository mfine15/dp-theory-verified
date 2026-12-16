# HG06 Round 2 Lean 4 sign-off

**ACCEPT (BREAKTHROUGH MACHINE-VERIFIED IN LEAN 4)**

**Scope of acceptance.** All eight Round-1 repairs pass for the formalization described at lines 121–165. No regression found. Lean proves worst-case privacy of a specific wrapped mechanism, its full output-law equivariance, its accuracy at an explicit sample size on a deterministic good event, and both preconditioning reductions under stated distributional hypotheses. **The unconditional iid guarantee and the Gaussian/Haar premises of the lower bounds remain outside this sign-off.** Calling the entire paper machine-verified would overstate the result.

I compared the [Lean source](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/HG06_NonlinearGLM.lean), [Round-1 report](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/DPTheory/Papers/REVIEW_HG06_ASTRA.md) and [paper](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-06/astra/SOLUTION.md). Line numbers below refer to the current Lean source. The review concerns mathematical statements and proof dependencies, without assessing novelty or priority.

## Verification record

- Before SHA-256 `e5860971fb88e9049051bd3cb2b97689fdca271320489c8b34fd8acace9a32b9`
- After SHA-256  `e5860971fb88e9049051bd3cb2b97689fdca271320489c8b34fd8acace9a32b9`
- Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`. The exact compile below exited **0 with 0 errors and 0 warnings**. The [log](/tmp/hg06r2_compile.log) contains two informational ring tactic suggestions, 47 printed axiom reports and the successful gate. No leanchecker invocation. I left the Lean sources, Lake configuration and prior report unchanged.
- The gate starts at 9132–9133. Its final log at 9196 ends the file. I compiled a [temporary copy](/tmp/hg06r2/DPTheory/Papers/HG06_NonlinearGLM.lean) with the same module name and verified byte equality of the entire original prefix. My [additional command](/tmp/hg06r2/sweep) runs **after** the original gate. It enumerates the local environment without namespace filters or exemptions, looks up each checked declaration, records metadata and calls Lean.collectAxioms. Independently, [importing all compiled declarations](/tmp/hg06r2/deps.lean) gave exactly the same set of names, including private declarations. This uses Lean's own axiom collector and kernel.
- The [inventory](/tmp/hg06r2/decl.tsv) has **561 unique names** including 158 private-prefixed names. There are 444 theorems, 105 definitions, four inductives, four constructors and four recursors. **Zero** unsafe, partial, opaque, implemented_by, extern or local axiom declarations, including generated helpers. No sorryAx. The first seven columns give name, kind, unsafe, partial, extern, implementation target and transitive axiom set. The last column uses the default value accessor, which omits theorem bodies. I used the [separate dependency inventory](/tmp/hg06r2/deps.tsv) with theorem values enabled for proof traversal.
- The [independent checks](/tmp/hg06r2/check.py) and [results](/tmp/hg06r2/check.log) give 8 declarations with no axioms, 44 with propext alone, 7 with propext and Quot.sound, and 502 with propext, Classical.choice and Quot.sound. All lie within the requested allowlist. The script also checks reachability of the critical proof steps below.
- For regression screening I matched the archived Round-1 source prefix to its reported hash and [compared named source headers](/tmp/hg06r2/regression.py). All 261 detected old names remain. The only four changed headers are the two experiment structures and two lower bounds. There are 51 additional detected names. This textual check supplements the compiled inventory and statement review. It does not certify equivalence of arbitrary proof bodies.

## Round-1 findings

### P0 · Approximate privacy and both arms of Eq. (9) — resolved

The former scalar sandwich is gone. At 8051–8088 the experiment has original data, replacement values, a projector, an estimator, a common projector map, actual scores and row envelopes. None of its fields takes a privacy budget, a DP proof or a success threshold. The assumptions include integrability, a Stein equality tied to the actual expected overlap, replacement centering and absolute moments, envelope moments and a nonprivate bound on the original score sum. The latter is substantial external mathematics. It bounds a random statistic, and needs the success reduction and Stein relation to imply a sample restriction.

At 8102–8126 the experiment is normalized, the estimator has ProbApproxDP under Hamming adjacency, success is averaged over the experiment and the rank satisfies 1 ≤ r ≤ d/2. The spike is 16C in PrecondSuccess and g = (16C − 1)/√(16C) throughout. At 7833–7880 the proof handles arbitrary invertible T with an existential scale. It derives positive definiteness of T⁻¹T⁻ᵀ before invoking the selector condition, so the implication cannot be bypassed on successful outputs. The selector must produce a rank-r orthogonal projector even for invalid outputs. IsTopProjector uses the sufficient spectral domination condition λᵣQ ⪯ M. It need not characterize the full eigenspace. The general transport lemma shares the spectral argument with the canonical-projector theorem at 7711.

The proof lower-bounds the measurable overlap integral by 45r/64, using nonnegative overlap off the success set. The Stein equality and r/d ≤ 1/2 give a score sum at least dr/5. At 7937–8028 the signed score comparison retains the replacement mean. At 8198–8251 both directions of DP apply to a one-row update with the **same original statistic**. Only after integration is the replacement mean removed. The resulting upper bound is 2ng√r(ε + δ√d). The compiled proof depends on both precondSuccess_implies_overlap and approxDP_score_bound_uncentered.

At 8252–8285 the independent nonprivate upper estimate gr√(nd) gives d/(25g²) ≤ n. The private comparison gives d√r/[10g(ε + δ√d)] ≤ n. Positive denominators are justified. Neither arm is silently dropped.

**Boundary.** The interface permits arbitrary row types and scores. It does not construct an iid spiked Gaussian law, prove independent replacement, define the paper's bilinear score from samples, or derive the moment and rotation facts for that law. Round 1 explicitly allowed these facts as external identities. The toy experiment below demonstrates both the generality of the interface and the necessity of the privacy step.

### P1-1 · Pure privacy and Eq. (10) — resolved

At 8290–8296 the tail concerns the prior for every fixed rank-r Q. At 8308–8422 ProbPureDP supplies normalization and group privacy. For each experiment outcome, the proof includes successful T in that outcome's overlap event, then uses a Hamming chain of length at most n to **one common fixed dataset**. It proves joint measurability of the overlap indicator and applies lintegral_lintegral_swap to the product with the fixed output law. Only then does it insert the fixed-Q tail and use unit mass. Thus 3/4 ≤ exp(nε) exp(−49dr/1024), giving exactly Eq. (10). No simultaneous deterministic witness or pointwise-in-P prior tail is assumed.

The theorem accepts r ≤ d whenever the tail holds. The paper supplies its argument in the narrower 2r ≤ d regime. Success is a lower integral in this theorem. The comparison needs monotonicity on the success side and measurability on the overlap side. A concrete sampling interpretation still requires the appropriate measurable experiment, selector and prior-tail proof. Neither lower bound constructs the measurable selector on ties.

### P1-2 · Self-contained privacy — resolved

Lines 6210–6286 implement the public parameters, all three Eq. (1) checks, validity conditions and ridge cap. Failed checks return a fixed failure atom. Passing checks use the zero-start solver for ⌈2n log(4Mn⁴)⌉ steps and evaluate exact rayleighH at its actual iterate. Lines 6398–6546 derive the budget and side conditions, obtain positive definiteness whenever q < k, use solverIter_le_inv_n_sq, and reduce the certificate error to zero. The wrapper theorems at 6524 and 6550 require only LinkSpec, ε > 0 and δ > 0. No user-supplied implementation obligations or good-design assumption survive. The general theorem at 4603 still correctly requires approximation contracts. The wrapper uses ideal real arithmetic. PSD bisection, computational complexity and finite-bit privacy are explicitly excluded.

### P1-3 · Sample size and the same output law — resolved for deterministic-event utility

At 6603 the simultaneous lemma includes the small-gradient check missed by the old scalar rate and controls the entire Eq. (2) radius. The Round-1 example with n = 4 billion already fails the new statistical floor of 30 billion even at L = 1. Lines 6820–6854 define a model-dependent constant and an explicit log factor, then take the ceiling of their product with (d/α² + d/(αε)) and the squared log factor. The proof bounds J at **that** sample size and discharges the simultaneous lemma. No free L or premise about J(n) remains. This proves sufficiency at the chosen n, without claiming monotonicity for every larger n.

At 7078–7170 one conjunction gives global quarter-budget privacy and an upper bound β/4 on the probability of failure **or** prediction error above α on each good dataset. Both clauses use the same wrappedGLMMechanism with the same parameters. The proof derives full retention and positive definiteness, instantiates the actual solver and certificate, and uses the radius inequality in the correct direction. The intermediate q, weight and score conclusions are available at 5619–5621. The wrapper theorem exports the probability conclusion.

M is a fixed input to requiredSampleSize. The construction works directly for fixed caps such as normalized logistic M = 1. For general unbounded responses the paper suggests an additional cap involving √J(n). A simultaneous statistical choice of that cap, iid concentration of the event, and input-to-output measurability remain external. The conditional theorem alone cannot supply the paper's unconditional 1 − β success probability.

### P1-4 · Full law equivariance — resolved

At 5365–5403 the step and zero-start iteration transform by A⁻ᵀ. The Gaussian proof at 5408–5453 constructs an orthogonal change of noise coordinates and uses stdGaussian_map_orthogonal. At 5458 the general theorem requires equivariant coefficients on positive-definite designs and invariant certificates. At 6564 the wrapper proves these obligations, including the singular fallback. The output map Sum.map id A⁻ᵀ preserves the failure atom, and failed public checks commute with the map. This is equality of measures for every invertible linear feature change x ↦ Ax. Arbitrary translations are outside the statement.

### P2-1 through P2-3 — all resolved

1. Lines 143–150 match 5526–5536. The six fields are two full-Gram bounds, a window lower bound, a small-subset upper bound, maximum row leverage and the clipped regularized weighted gradient at truth. Clean-response control is upstream.
2. The summary and theorem at 4982 agree on 2Mn√n under positive definiteness, n ≥ 1 and LinkSpec.
3. At 4527 zero score forces zero pass mass. Lines 4695–4712 use the pure ratio for both pass and fail only when both scores are positive. Otherwise each law is within δ/32 of the failure atom. The code at 4839–4846 conservatively combines two such bounds and weakens to δ/4. The general and wrapped quarter-budget results are exported at 4603 and 6524, with full-budget corollaries at 4850 and 6550.

## Adversarial Lean probes

The [probe source](/tmp/hg06_r2_probes.lean) compiled with **exit 0, zero errors and zero warnings**. All 11 [printed axiom sets](/tmp/hg06r2/probes.log) are allowed.

- **Actual release.** cleanGood proves all six fields for every positive n on repeated one-dimensional rows (1,0), Σ = 1 and truth zero. wrappedWitness takes the explicit required sample size for the centered logistic link, B = Γ = 0, μ = exp(−1)/4, K = M = α = ε = 1, δ = 1/2 and β = 1/4. It proves (1,1/8)-privacy globally and failure-or-error mass at most 1/16 on that dataset. This rules out an always-failing wrapper and an empty event. It strengthens the evidence from the source's older exact-fit witness. It is a deterministic dataset test.
- **Failure and centering.** failed forces the public rejection branch at β = 1. noGlobalPureGate proves the finite pure ratio fails across scores 1 and 0. uncenteredNonzero instantiates the new comparison with identical Dirac laws and constant score 1 at zero budget.
- **Separation from DP.** toy, goodT and toySuccess use one Boolean row, a point prior, d = 2, r = C = 1, P = diag(1,0) and T = diag(1,4). The original law puts unit mass on T and the replacement on zero. The selected projector changes axes. The score is its first diagonal entry. All score fields hold with original score 1 and replacement score 0, and the original preconditioner succeeds with probability one. At ε = 1/100 and δ = 0 the private arm demands n ≥ 16/3, false at n = 1. toyNotPrivate proves the privacy failure on the singleton {T}. This tests the score interface separately. The toy selector makes no global top-eigenspace claim.
- **Prior quantifiers.** noPointTail refutes a point prior by choosing Q = P. twoPoint proves a normalized equal mixture of complementary coordinate projectors satisfies the tail for **every** fixed rank-one Q in dimension two. The two overlaps sum to one, so at most one reaches 15/16. This demonstrates a nonempty tail interface without assuming a Haar construction.

These probes test the interfaces separately. They do not purport to instantiate every hypothesis of either lower bound on the paper's Gaussian model.

## Reproduction

Run from the audited lean-dp directory. The temporary directory contains the additional command, compiled module and links to the existing DPTheory build for import resolution.

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean DPTheory/Papers/HG06_NonlinearGLM.lean
T=/tmp/hg06r2/DPTheory/Papers/HG06_NonlinearGLM
lake env lean -R /tmp/hg06r2 -o "$T.olean" "$T.lean"
lake env bash -c 'LEAN_PATH=/tmp/hg06r2:$LEAN_PATH lean /tmp/hg06r2/deps.lean'
python3 /tmp/hg06r2/check.py
lake env bash -c 'LEAN_PATH=/tmp/hg06r2:$LEAN_PATH lean /tmp/hg06_r2_probes.lean'
sha256sum DPTheory/Papers/HG06_NonlinearGLM.lean
```
