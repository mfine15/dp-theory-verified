# Paper 1 · Round 2 Lean audit

**MINOR REVISION** · gpt-6.3-astra · 2026-12-16 · Lean 4.37.0

The statistical core passes. Both Round-1 P0 gaps and the four P1 items are closed within the declared scope. The same probability-valued adaptive mechanism now has an unconditional privacy proof and a simultaneous high-probability accuracy proof conditional on three correctly stated textbook results. The k = 3 schedule really is sublinear. I found no mathematical or kernel defect. Two issues remain for publication and integration. Qualify the claim of resolving Vadhan 7.9 and ensure the paper is checked in routine builds.

L denotes a line in Paper01_TwoTroppSoS.lean. I compared the current source with prob01_book.tex and the findings in REVIEW_Paper01_FABLE.md. I reviewed statements, definitions and selected proof paths, relying on Lean for the remaining proof details.

| Input | SHA-256 |
|---|---|
| Lean, 11,903 lines | `954b35c3f3724c5dd147f0db1d895efc966d2de68b7693e9dce3e199e95e63c5` |
| TeX, 1,267 lines | `e526e397ef84cf7eebe7863748db25390ab44fd94811eaac67ab9d029e6d2b69` |

## Trust base and adversarial tests

* `lake env lean DPTheory/Papers/Paper01_TwoTroppSoS.lean` exited **0**, with **0 errors and 0 warnings**. All 51 selected prints give exactly `[propext, Classical.choice, Quot.sound]`. The final command is the gate, ending at EOF on L11903. The source scan found no sorry, admit, native_decide, custom axiom, user unsafe/partial/opaque, extern, implemented_by, csimp, hidden control characters or option overrides. The diagnostic strings mention the banned constructs.
* I stopped a duplicate scratch build under memory pressure and repeated it serially with `-j1`. Reimporting its compiled module gave **919 kernel declarations** (771 theorems, 139 definitions and 9 other declarations). All passed independent kind, safety and implementation checks. Nine additional compiler symbol names are absent from kernel lookup. The module count matches the gate. A fresh traversal of types, theorem proofs, definition and opaque bodies and inductive constructors, without `collectAxioms`, reached **59,801 constants**. Its axiom union was exactly **{propext, Classical.choice, Quot.sound}**. No full-Mathlib kernel replay was run.
* A second dependency walk from the sublinear result reached 628 local constants, including the k = 3 theorem, privacy and accuracy theorems, transcript zCDP, product and adaptive composition through RDP, both tail theorems, median correctness and Theorem 1. This checks that the advertised bridges actually occur in the compiled dependency graph.
* The combined [scratch check and probes](/tmp/astra01/All.lean) exited 0. `testBorell` specializes the actual field to a single standard Gaussian, F(g) = g(()), L = 1, for every s ≥ 0. `testDirect` independently proves the identical bound P[G ≥ s] ≤ exp(−s²/2) by Chernoff at t = s and the proved Gaussian MGF, without BorellTIS.
* `guarded` derives the bundled `ProbApproxDP` certificate for all legal parameters and contradicts a zero measure at every dataset by evaluating the whole space. `noFake` tests the different failure mode of an always-zero **table**. With d = k = 3, ε = 1, δ = β = 1/4, α = 1/2, it constructs n from the exact headline threshold and instantiates the result on all-true rows. The full triple has parity 1. A Dirac mass at the zero table would give the joint success event mass 0 against a required ≥ 3/4. Lean rejects this possibility under the three named hypotheses. The test is symbolic and requires no numerical sampling.

## What still needs revision

**P2 • Claim scope, L11580–11607.** The phrase “Formal Sublinear … Asymptotic Resolution of Vadhan's Open Problem 7.9” still overstates the result. [Vadhan, Open Problem 7.9](https://systems.cs.columbia.edu/private-systems-class/papers/Vadhan2016TheComplexity.pdf#page=67) requires polynomial time. TeX L178–193 also specifies a Turing machine, output size and query time. The Lean proof chooses a dense sequence by classical choice and uses a least index near a real infimum (L8620–8669). That is a valid measurable estimator. No effective search, polynomial bound or finite sampler follows from it. Rename the docstring to “Sublinear sample size for the idealized private 3-way marginal mechanism” and qualify mentions of the open problem in the headline text as its statistical guarantee. The scope section already gets this distinction right. A claim of full computational resolution would require substantial additional work.

**P2 • Build coverage.** The default target is still `DPTheory`, which does not import this paper. L112–114 explicitly defers integration. Run the direct file check in CI or add a separate papers target. Importing the paper back into the root that it imports would introduce a cycle. This is a coverage gap, independent of the current proof.

## Textbook assumptions

* **BorellTIS (L201–211) passes.** For each finite index type in `Type`, for every real function on the finite real product, real L > 0 and s ≥ 0, the premise compares every pair using L times the square root of the sum of squared differences. This is Euclidean distance even though the default function-space norm differs. The law is the product of independent zero-mean, variance-one Gaussians. The event is F minus its own mean ≥ s. The exponent is −(s²)/(2L²). No missing variance, reversed inequality or missing factor of two. This is the general Lipschitz Gaussian concentration theorem, stronger in scope than the Gaussian-process supremum formulation often called Borell–TIS. The [Gaussian log-Sobolev and Herbst argument](https://elliotpaquette.github.io/high-dimensional-probability/lectures/11-gaussian-concentration.html) gives log MGF ≤ λ²L²/2. Choosing λ = s/L² gives precisely the one-sided bound. Continuity implies Borel measurability and |F(g)| ≤ |F(0)| + L‖g‖₂ ensures integrability. The empty product is a point mass. Constant maps and s = 0 are harmless, with RHS 1 at zero. No junk integral or infinite measure can satisfy the theorem spuriously.
* **TroppMGS (L163–170 and L188–199) passes.** The rectangular L2 operator norm, maximum of the two summed Gram norms, factor 2 and log of the sum of dimensions agree with [Tropp, Theorem 4.1.1](https://users.cms.caltech.edu/~jtropp/books/Tro14-Introduction-Matrix-FnTML-rev.pdf#page=48). The dimension guard allows an empty side only when the other has size at least two, in which case the series vanishes. The two calls are at L4623 and L4657.
* **GrothendieckBound (L171–186) passes.** A single nonnegative constant below 1.783 precedes all finite real matrices and unit-vector families. Independent Boolean signs encode both ±1 choices. Existence of a pair of signs suffices by finiteness and flipping one side handles absolute values. [Krivine's bound](https://arxiv.org/abs/1103.6161) is below that cutoff. Empty sums vanish. Both peels use the premise.
* These are mathematically valid hypotheses. The kernel checks implications from them. It does not construct proofs of the three global propositions.

## Privacy and adaptive composition

**P0-2 and P1-1 closed.** Raw RDP, ZCDP and ApproxDP in DPTheory do allow degenerate measures. The actual chain supplies the missing guards.

1. L7233–7295 proves the Rényi moment equivalence for probability laws, r > 1 and nonnegative budgets. It excludes a singular pair and an infinite moment, then rules out a zero moment via total mass one. L7353–7427 takes a probability first stage and Markov second stage, with a bound at every fixed first output. Absolute continuity composes. The joint Radon–Nikodym derivative factors almost everywhere. Integrating the conditional r-th moment gives a product of exponential bounds, hence addition of budgets. The countability condition supports the measurable derivative.
2. L7428–7540 specializes at each order, then inducts for independent products and adaptive histories using a measurable tuple equivalence. The empty transcript is a probability law. Products require probability components, adaptive steps require Markov kernels. There is no assumption of privacy for the resulting joint law.
3. L8732–9182 fixes T, S, σ₀ and the public threshold as in TeX L713–756. Comparison of integer n with the real threshold is equivalent to using its ceiling. At every history the score uses previous projected outputs, with the cap at T inactive for every executed round. The exponential PMF has exponent score/2. S conditionally independent draws precede independent Gaussian coordinates with variance σ₀²/Ŵ on active scopes. Inactive coordinates get independent standard noise and zero weight. L9091–9182 obtains ST·32T²/(α²n²) + T·2/(σ₀²n²) from the component lemmas. It discharges the budget lemma's formerly assumed transcript premise.
4. L9205–9270 returns a point mass at the all-zero table below threshold and a measurable pushforward otherwise. The transcript and output both have probability instances (L9082, L9214). The released synopsis precomputes the coordinate medians instead of returning the TeX list of projected vectors. Its query answers agree with the prescribed rule. The privacy theorem returns **ApproxDP at δ/2 and δ** under row substitution for every n ≥ 1, with no textbook hypotheses. The TV argument uses the identical transcript on both sides, which certifies no discretization.

## Accuracy and sample complexity

**P0-1, P1-2 and P1-3 closed for the statistical statement.**

* L9274–9574 proves the empirical tail for each fixed sample. The weighted width is 1-Lipschitz by feasibility and normalization. Two upper tails for the width at g and −g each cost β/(8T), at s = √(2 ln(8T/β)). Symmetry gives the same mean. Projection optimality and the width bound give empirical loss ≤ 1/8 outside probability β/(4T).
* L10167–10663 takes a supremum of population minus empirical loss over the entire feasible set, including the noisy data-dependent choice. The set is nonempty and bounded in the objective. Ghost sampling, sign symmetrization, contraction and the width estimate give mean ≤ 8√(π/2) Wₖ/(α√S). Changing one sample costs at most 1/S. Finite-PMF McDiarmid yields gap ≤ 1/8 outside probability β/(4T).
* L10664–11089 combines the tails conditionally for each fixed history. The adaptive union bound costs β/2 overall and needs no independence across rounds. The proof checks measurability of bad histories and of the simultaneous success set. The actual PMF is identified with the potential weights. The resulting 1/4 bound forces strictly fewer than half bad rounds per coordinate. L8188–8356 counts both sides of a median and proves continuity and the counts for the average of ranks ⌊(T+1)/2⌋ and ⌊T/2⌋+1. The error implication is proved and applied to this function. Fourier evaluation covers every pattern and subset of size at most k, including the empty subset.
* L11285 and L11446 combine privacy and simultaneous accuracy for the **same mechanism**. The implication from a sample threshold governs accuracy only. The constants are 3·10⁷ and 2·10⁸. The proof uses the sharper (αT^(3/2)+√T) confidence dependence, with fixed log multipliers absorbed by absolute constants. L11588 uses ε = 1, δ = exp(−ln²d), α = d^(−1/10), β = d^(−2), n = max(1, ⌈threshold⌉) and proves n(d)/d → 0. Guarantees start at d = 3. Vanishing error follows immediately from the displayed power, though a separate limit for α is absent.

## Regression checks and remaining Round-1 items

| Item | Result |
|---|---|
| Theorem 1 | L4833–4953 keeps arbitrary normalized nonnegative weights, √W scaling, degree 4r and constants 14 and 20. The encoded supremum is bounded and integrable. Only Grothendieck and Tropp are parameters. |
| Corollary 1 | L6411 and L6532 retain deterministic soundness, the ideal ε/2 margin and the upper approximation guarantee at ε. Thresholds have 196π√d h ln(2h) or 400π d^(3/2) ln(2d), plus 4 ln(1/δ_fail), all divided by ε². Arbitrary repeated scopes are allowed. A runtime-certified solver remains outside scope. |
| P1-4 | L92–114 discloses computational complexity, finite precision except TV transfer, Appendix C, pseudoexpectation equivalence, textbook assumptions and build integration. |
| P2-1 | Closed by the sharp confidence term above. |
| P2-2 | L5102–5134 gives the per-assignment identity and equality to the supremum of indicator averages over a finite nonempty assignment space, hence the maximum. |
| P2-3 | The obsolete Gaussian-mechanism use claim is gone. Product Rényi divergence uses the scalar Gaussian divergence. |
| P2-4 | The gate checks partial, unsafe, opaque, extern and implemented-by declarations and an axiom allowlist. It requires a positive count, so it would not itself detect deletion of a theorem. |
| P2-5 | Deferred as described above. |
| P2-6 | L6541–6544 includes the universal algHat clause in the k = 3 specialization. |
| P2-7 | The optimality and smoothness wording has been corrected. Some emphatic punctuation survives in proof comments. |
