# Referee report on Holy Grail 3, Neon

**Verdict — REPAIRABLE (MAJOR REVISION). Reject the present submission.** The pointwise projection inequality and the two principal width upper bounds survive scrutiny, the latter after a short replacement argument. A stated low-degree assertion is false. The privacy calibration, computational consequences, and claims of priority need substantial revision. I would invite a substantially different paper centered on the sharp single-shot obstruction below and the simplified proof for uniform triples.

This review covers the December 16, 2026 snapshot of [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/neon/SOLUTION.md) and [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/neon/verify.py). Line references below refer to that snapshot. Searches cover available indexed work as of that day. I cannot certify the remainder of December, unindexed papers, or priority by absence of search hits.

[Vadhan's published chapter, Open Problem 7.7.9, PDF p. 428](https://www.tcs.ifi.lmu.de/lehre/material/978-3-319-57048-8.pdf#page=428) asks for polynomial time, vanishing error on *all* triples and sublinear samples. The exact polynomial-time exponent is a stronger question. The manuscript attributes the former result to [Paper 1, Theorem 2 and its proof](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob01_book.tex:178). I checked the relevant local manuscript, not its publication status or a complete independent verification of that entire paper. Neither new width argument resolves the stronger question.

| Claim | Finding |
|---|---|
| 1 | Correct one-way detector at the actual noise. False DP necessity and false low-degree likelihood-ratio assertion. |
| 2 | Correct randomized test for a specified sparse projection problem. No dense-to-sparse implication, conventional certificate, or contradiction to Feige as claimed. |
| 3 | Repairable zCDP lower bound for parity coordinates. Its asserted tightness is false by a factor of order √d. |
| 4 | An elementary quantitative consequence of DP. The proposed computational barrier exceeds its quantifiers. |
| 5 | Correct upper bounds. Uniform constants need proof, supplied below. The main normalization and even-XOR result already occur in HKM. |
| 6 | Correct width after repair. Shared truncation invalidates independence. A three-point interpolation removes the entire overlap estimate. Earlier work already gives the exponent. |

## 1. Gaussian splitting and the low-degree counterexample

**Lines 72–107.** The rotation gives independent noises conditional on the spike. Conditioning on the estimator including its independent coins is legitimate. Clipping, the inner-product lower bound, and both tails give the displayed sum of the two error probabilities. This is an exact distributional simulation in a real Gaussian model. There is no reverse reduction from detection to denoising arbitrary mixtures of spikes. Nor does an arbitrary discontinuous black box automatically admit a zero-TV finite-bit implementation.

* The even-arity sensitivity calculation samples without replacement. At d=k=4, flipping two bits changes zero coordinates. Instead flip an independent fair subset. The expected number changed is M/2 for every nonempty arity, hence the supremum is at least M/2. This repairs zCDP.
* The claimed approximate-DP lower bound is false uniformly over the stated parameters. At fixed allowed δ, take σ=Δ₂/δ. By Pinsker, neighboring Gaussians have TV at most δ/2, hence satisfy (0,δ)-DP for arbitrarily small positive ε. Take n sufficiently large for even raw accuracy. The proposed necessary σ diverges as ε tends to zero. See [Balle–Wang, Theorem 8](https://arxiv.org/abs/1805.06530). The same error affects Theorem 3's unrestricted DP interpretation. Assume a specified calibration or use the exact Gaussian privacy profile.
* A lower bound on σ alone gives an **upper** bound on β and the wrong direction for substituting into the error exponent. A repair at a known lower scale σ₀≤σ is to split at β=√2/σ₀, multiply the first half by σ₀, then add independent noise of variance σ²−σ₀² to that half only. Test against the untouched second half at scale σ₀. State this change explicitly.

**Fatal counterexample to Corollary 1.1 as written.** In the actual unordered, square-free model take k=3, ℓ=1, m even of order ln d, D=m, β=d^(-3/4)(ln d)^(-1/8). This satisfies the asserted little-o hypothesis. The Gaussian Hermite expansion gives the degree-m contribution to squared LR norm as

    β^(2m) / m! × E_z (sum_{|U|=3} z_U)^m,

where z is uniform Rademacher and z_U is a parity. This follows by expanding the exponential likelihood of a shift in the orthogonal Hermite basis and averaging over two independent spikes, as in [Kunisky–Wein–Bandeira](https://arxiv.org/abs/1907.11636). All surviving ordered lists contribute +1. Put h=3m/2 distinct labels in the first m/2 triples, permute all h labels into the remaining triples, and divide by 6^m for within-triple permutations. This contributes at least

    β^(2m) (d)_h h! / (6^m m!) = exp[(1/4)m ln ln d + O(m)] → ∞,

with (d)_h falling factorial. Thus the claimed norm tends to infinity along this sequence. The scale must track the actual degree D, including logs. Further, clipping and thresholding are not polynomial operations. A small LR norm controls normalized polynomial mean separation, not arbitrary high-probability accuracy with uncontrolled tails. A recovery theorem or a moment-controlled polynomial test is needed. A tilde-order heuristic cannot rescue the explicit assertion.

## 2. Moreau and randomized XOR

**Lines 113–142.** The sign of the normal-cone inequality, the negative norm square and the factor √M are correct. A fixed maximizing assignment suffices for soundness. The half-normal mean, Lipschitz constant and 0.29²/2>1/32 check out. Completeness uses a union bound, since the norm and the projection event need not be independent. Exact cancellation by opposite rows for odd k requires even n, otherwise a residual of at most 1/n suffices.

The conclusion at line 127 needs all of the following restrictions.

1. Supply an efficient, uniformly constructible projection with the stated utility **for each H of the desired size**, fixed independently of signs. An RMS guarantee on all binomial(d,k) coordinates can ignore any o(binomial(d,k)) designated subset at vanishing RMS cost. A dense projection oracle need not project onto its coordinate shadow. The formal theorem sees only H, with no side channels. A larger joint projection needs its own dimension, radius, noise and utility accounting.
2. Keep the explicit small-error condition and failure probability. An arbitrary constant accuracy does not imply arbitrary refutation bias. A fixed γ is not an o(1) bias. The chosen M has to be in the range of the assumed utility theorem.
3. This is a two-sided randomized gap test. Indeed on a satisfiable instance, z near zero gives U near zero since 0 belongs to the polytope, so false refutation has strictly positive probability. The usual certificate must be valid on every input. Nor is sub-d^(3/2) XOR refutation at superlinear density the [constant-density random 3-SAT hypothesis of Feige, discussed here](https://www.cs.cmu.edu/~odonnell/papers/nae-3sat-sdp-threshold.pdf). No reduction bridging those problems is given.

## 3. Simplex code, joint privacy, and a sharper obstruction

**Lines 150–201.** The slice PSD argument, factor six, additive-table automorphisms, empirical second moments, Hoeffding union bound and Fano decoding are correct. Lower moments vanish in the population or a full block, generally not in an iid empirical sample. Odd triple signs determine the entire row when d≥4, since ratios recover pair signs and a triple fixes the global sign. The entropy is d ln 2. The weaker inequality used is harmless.

The claimed decomposition of the joint privacy cost into separate maxima is invalid. With equal variances at d=31 the maximum combined number of changed coordinates is 4526 versus 4766 for the sum of maxima. Instead put a_s=binomial(d,s)/(2σ_s²). The exact joint zCDP cost is the maximum over flip sets of (2/n²) times the sum of inverse variances on changed coordinates. Random fair flips give Σa_s≤ρn²/2. Flipping everything gives a₃≤ρn²/4. These two inequalities **directly** give both information bounds, including Σa_s/n+a₃/(d−2) in Part 2. For general d use the smaller code on d′ active coordinates, pad with fixed columns and subtract deterministic offsets. Terms with one or two active columns have second moment 1/n, and only fully active planted triples contribute extra energy. State explicit constants for the code dimensions or redo the estimates using the ambient binomial counts.

Finite testing cannot prove the entropy inequalities on an infinite range. For r=5,6,7 the normalized Fano quantities are 0.38160, 0.45014, 0.49607. For r≥8 use H≥d ln d−d−r² ln 2. The resulting normalized lower bound exceeds 0.52 at r=8 and increases since 1/ln d and r²/(d ln d) decrease. The advertised constants for code dimensions follow.

### A stronger theorem for exactly the stated parity experiment

In fact the sharp asymptotic sample size at constant parity error 1/5 is **Θ(d^(3/2) √(ln d/ρ))** in the stated ρ range. No computation assumption is needed. This replaces the claimed tight rate.

* By Part 1, n=Ω(√(d/ln d)). Let B=2^b be the largest power of two ≤n, p=min(d,B/8+3). Then ln p=Ω(ln d). Work on the first p columns. For a hidden triple J among them assign the three nonzero labels e₁,e₂,e₁+e₂. Give the other active columns distinct labels in e₃+span(e₄,…,e_b). Give the remaining columns label zero.
* Take one row of characters for each u in the full binary b-dimensional space. All active labels are distinct and nonzero. The only zero-sum triple of active labels is J. An odd number of coset labels leaves the third bit set, and two coset labels cannot cancel a nonzero first-plane label. Triples involving padded columns have moments independent of J. Append n−B identical all-positive rows to every dataset.
* The first two channels are identical across J. The third mean is a common vector plus (B/n) times a single coordinate unit vector indexed by J. Since B/n>1/2, sup error 1/5 decodes J. Against the common Gaussian reference, the average KL is at most 1/(2σ₃²)≤ρn²/(4 binomial(d,3)). Fano requires at least (5/6)ln binomial(p,3)−ln 2=Ω(ln d). This proves the lower bound for arbitrary n, including n smaller than d. Ordinary Gaussian release with a constant fraction of the budget on each arity and a union bound matches it.

This also gives a simpler proof of the proposed asymptotic lower bound. It is **specific to parity loss**. Cell errors of α imply parity errors at most 8α. For a triple with zero lower moments, the difference between parity 0 and 1 is only 1/8 per cell. The manuscript's 1/5 cell interpretation does not follow. Vanishing cell error does eventually suffice. Excluding one independent, isotropic, arity-wise Gaussian transcript does not prove that adaptive boosting is necessary among all mechanisms.

## 4. PMW does not prove a computational meta-barrier

**Lines 207–219.** Fix the auxiliary value in each neighboring comparison. Let c be the probability of naming any index on the actual database, and f the **sum** over i of the probabilities of naming i in the corresponding replacement experiment. The entire valid conclusion is

    c ≤ exp(ε) f + nδ.

If completeness on every accurate output is at least c₀ with the requisite quantifiers over the tracer's coins, and utility fails with probability β, then (1−β)c₀≤exp(ε)f+nδ. If soundness is a per-index bound s, replace f by ns. Specify these experiments explicitly. The current theorem permits δ=.01 and n=10⁶, giving additive slack 10⁴. Even with negligible δ the inequality allows a multiplicative advantage. The paper never defines “non-trivial advantage,” and random guessing and a leave-one-out experiment are different baselines.

For fixed high confidence, use an explicit offline PMW theorem or derive the bound by private selection and composition. State β and any logarithmic dependence. A final feasible histogram is unnecessary for the argument. [Hardt–Rothblum](https://www.microsoft.com/en-us/research/publication/a-multiplicative-weights-mechanism-for-privacy-preserving-data-analysis/) supplies the underlying method. The observation excludes information-theoretic tracing contradictions that would also apply to this exponential-time algorithm under the requisite numerical gap. It says nothing about a black-box reduction whose security premise covers only efficient pirates. [BUV14](https://arxiv.org/abs/1311.3158) gives information-theoretic lower bounds with privacy and accuracy restrictions. [Ullman 2013](https://arxiv.org/abs/1207.6945) uses computational traitor tracing for arbitrary input queries. A polynomial-time reduction can use an oracle without inspecting its code and still need that oracle to run in polynomial time. The assertion that all computational lower bounds must be white-box is unsupported. Likewise an insufficient PMW upper bound does not establish PMW failure.

## 5. Even and rectangular Kikuchi bounds

**Lines 227–266.** I find no missing overlap or factor two. For fixed U the map S↦S△U is a partial permutation. Counting **ordered** entries gives exactly C(2j,j) C(d−2j,ℓ−j) for even arity and C(2j−1,j−1) C(d−2j+1,ℓ−j+1) for the rectangle. Here C is the binomial coefficient. The trace identity uses the same convention. Independent Gaussian coefficients kill all cross terms in the variance proxy even when two scopes meet. In the rectangular case the common floor P/N₁ gives traces 2P and (1+N₂/N₁)P. The block PSD inequality follows by congruence with the two weighted square roots and a scalar rescaling. Both Grams are diagonal and bounded by N₁/P. The optimized trace factor times the rectangular Gaussian bound gives exactly the printed constant. Skip zero-weight arities before normalizing. Cauchy–Schwarz costs at most √k.

**Uniformity repair.** Line 255 proves only an O_j estimate. Here is a uniform replacement. Put x=ℓ/d≤1/2, z=i/ℓ, and

    R = C(d,ℓ) / [C(2j,j) C(d−2j,ℓ−j)].

In R x^j C(2j,j), pair consecutive numerator factors of (d)_(2j) against (ℓ)_j(d−ℓ)_j. For i=0,…,j−1 each resulting factor is at most

    (1−2zx)² / [(1−z)(1−(1+z)x)] ≤ max{1/(1−z), 2}.

The quotient is convex in x (quadratic over positive affine), so its maximum is at 0 or 1/2. The log of the right side increases in z. Since i/ℓ≤i/j, its sum is bounded by the left Riemann sum estimate j times the integral over [0,1], namely j(ln 2+1/2). Finally C(2j,j)≥4^j/(2j+1), giving

    R ≤ (2j+1)(√e/2)^j (d/ℓ)^j = O((d/ℓ)^j)

with an absolute constant. Pascal comparison uses (d+1)/(ℓ+1)≤d/ℓ. This closes the growing-arity upper-bound gap without an exponential loss.

**DP transfer.** [Paper 1's sufficient sample size](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob01_book.tex:983) has leading factor W T^(3/2), T=O(k log d). Its finite-precision construction must replace the fixed moment dimension by the sum through ℓ+1. The identity moment matrix remains strictly feasible in the affine slice, and the dimension is d^O(ℓ). Include public input bit lengths or a rounding convention. For fixed k=4 the leading term is

    d (ln d)² √ln(1/δ) / [√ℓ ε α²].

At ℓ=ceil(ln⁶ d), this is o(d) provided √ln(1/δ)/(εα²)=o(ln d) and the confidence term is o(d). For instance δ=d^(-3), β=d^(-2), ε=1, α=(ln d)^(-1/8) give O(d/(ln d)^(1/4)). With Paper 1's δ=exp(−ln² d) the displayed sufficient bound at this level is already order d for constant accuracy. Increase the log power if needed. The executive summary suppresses an essential factor. The level is admissible eventually, not for the verifier's first two examples. A level just above √d need not beat d^(3/4) after logs. A runtime bound d^O(ℓ) alone is subexponential in d only for ℓ=o(d/ln d), and the half-dimensional endpoint uses exponentially many indices.

**XOR and previous work.** For m independent signs, the normalized bias supremum has mean at most √(π/2) W_even/√m by Gaussian comparison with weights equal to empirical frequencies. At the printed threshold this is ≤ε/√2. Changing a sign costs ≤2/m, so a further ε costs at most exp(−mε²/2) failure. Bias ≤2ε yields value ≤1/2+ε with room for numerical slack. This works with repeats and fresh signs. The numerical upper bound survives.

Priority does not. [Hsieh–Kothari–Mohanty, Remark 4.2, Lemma 4.4 and the even proof of Theorem 4.1](https://arxiv.org/pdf/2207.10850) already use degree plus average degree, two inverse square roots, trace twice the total degree, and **ε⁻² for even arity**. Dividing their degree by m gives exactly V and the same floor. Rational weights amount to multiplicities with independent Gaussian copies, and real weights follow by continuity. The explicit constants, rectangular presentation and DP application are the plausible incremental contributions. The rectangular result is also closely related to adding one dummy coordinate to an even scope.

[KMOW17, Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/1701.04521) give a degree lower bound of order d/Δ^(2/(k−2)) up to logs and arity constants for random k-XOR of density Δ, k≥3. [Paper 1's obstruction](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob01_book.tex:1125) is explicitly fixed-degree. For fixed k≥3 invert KMOW with a polylog margin so the degree covers 2ℓ, average over scopes, then use Gaussian signs and Jensen. At ℓ near linear up to polylogs, a distribution on Θ_k(d) disjoint scopes gives Ω_k(√d) directly. This also handles k=2. Do not claim matching uniformly in growing k. At k=d even and ℓ=d/2 there is just one scope and the width is √(2/π), whereas the proposed lower scale grows exponentially.

## 6. Matrix Chernoff, overlaps and a shorter proof

**Lines 270–337.** The range is empty at d=2500 since its upper endpoint is 1.88878. This is a parenthetical arithmetic error. The following audit applies whenever the level exists.

1. SoS Cauchy–Schwarz uses only monomials of degree ≤2 on each side. Using d instead of d−2 is safe. The diagonal has expectation d. Each ordered single-overlap pair contributes once via the shared middle index of G_a². Subtracting its diagonal is correct. The decoupling is a Jensen upper bound after subtracting an independent centered copy. Rotation gives both product orders with coefficient one.
2. In the quartic lift each disjoint ordered pair has exactly four choices of split endpoints and C(d−4,ℓ−2) fillers. The moment block has trace N. The symmetric bilinear matrix counts both orders via the sum, so the decoupling factor two is right.
3. For S minus T equal to {u}, T minus S equal to {v}, and w outside both, the path labels are ({u,w},{v,w}). For w inside both, the order is **({v,w},{u,w})**. The manuscript's “forces” sentence is false for this second case, particularly for s≠t. The actual F product uses the right order. Diagonal paths are counted once in A(s)A(t), once in each oriented subtraction and once in the positive correction. Thus 1−1−1+1=0. The matrix identity survives.
4. The PSD Chernoff lemma follows from the trace-mgf inequality, operator monotonicity of log and trace-exponential monotonicity. There is no need to assume operator monotonicity of exp. For the main term put v=ℓd and L²=6v ln(2N). Truncation by a scalar indicator gives E[Ã²]≼E[A²]≼vI. Each left summand Σ_P B_P Ã² B_P has cap vL² and mean ≤v²I. The right Gram is bounded by vΣ_a Ã_a² with the same cap and mean after scaling. Independence across a holds because triples were assigned to their least index. Each expected norm is at most (e−1)dv²+vL² ln N. The stated range absorbs the second term. The Gaussian tail integral includes the boundary term L Pr(norm>L), yielding at most 2L(2N)^(-2) per truncated factor. Independence of s and t justifies the remainder estimate. The outer rectangular Gaussian series and Jensen yield O(ℓ d^(3/2) √ln(2N)).
5. The E norm estimate counts each row ℓ times. F=E transpose. The two appearances of a coefficient in the directed sum cost a factor two by the displayed PSD inequality. The left Gram count is at most ℓd² across pivots for each orientation. The right inner counts are at most d and ℓ respectively. **The independence assertion after truncation is false.** For fixed a and w<w′ the two full-row caps share t_{a,{w,w′}}². In a split retaining smaller endpoints, choose both w,w′ with a smaller neighbor. Each retained block is zero exactly when its full cap fails, almost surely. Conditional on the common square, the cap successes are independent with the same nonconstant decreasing probability p. Their covariance is Var(p)>0. Thus the Chernoff step as written is invalid. One fix is to dominate each split outer product by its version truncated on that half alone, applying the factor-two PSD inequality before summing. The half-caps use disjoint variables within each orientation. A cleaner fix follows.

### Remove all overlap estimates by interpolation

Let H=Σ_a A_a(s)A_a(t). Its support has symmetric-difference sizes 0,2,4. For u in [0,1], let D be the diagonal of products of independent signs of mean √u over the elements of each row set. Define Φ_u(H)=E[DHD]. This is an operator-norm contraction, including on nonsymmetric matrices. Entrywise the multiplier is u^(|S△T|/2), with the diagonal unchanged. Consequently

    K₄_raw = 2H − 4 Φ_(1/2)(H) + 2 Φ_0(H),
    ||K₄_raw|| ≤ 8 ||H||.

The scalar multipliers are 0,0,1 at the three distances. The unique intermediate set for disjoint pairs proves exact equality. No truncation of E or F, independence across w, or diagonal tail argument remains. This repair retains the stated logarithm.

For Q₂ repeat the main product estimate in dimension d with v=d and L²=6d ln(2d). Both expected Gram norms are O(d³+d² ln² d)=O(d³), and the summed tail contribution is O(ln d). Removing a diagonal costs at most a factor two in norm. Multiply by d/C(d,3) and by trace d, then include both product orders. The result is O(√(d ln d)). For Q₄ the factors d/C(d,3) and N/P_split are Θ(d^(-2)) and Θ(d²/ℓ²). Thus E Z²=O(d+d^(3/2)√(ln(ed/ℓ)/ℓ)). Since actual assignments average to zero, Z≥0. Jensen gives exactly the claimed width. At ℓ of order √d/ln d the width is O(d^(5/8)√ln d).

**Application scope.** The width is for triples only. For all marginal cells, split the privacy budget over arities, project the lower two separately using the elementary linear width and Theorem 5 for pairs, then combine by Fourier inversion. Averaging over triples counts each lower scope equally. Alternatively explicitly weight all blocks. Unweighted average loss on the concatenated parity vector alone could hide large pair errors. State expected RMS or a fixed success probability, include the projection tolerance and specify a rounded Gaussian implementation for a bit-time claim. There is a plateau between the two supplied level regimes if one reuses the smaller level. The cap crossover is a limitation of this analysis. The trace heuristic in §5.3 is not a theorem excluding all diagonal strategies.

### The exponent was available earlier

[Cohen-Addad et al., Theorem 2.2](https://arxiv.org/pdf/2406.04868) give the polynomial-time average squared error baseline. The crucial omitted comparison is [Bhattiprolu–Guruswami–Lee, Theorem 1.2, Remark 1.3 and Appendix A, Theorem A.5](https://arxiv.org/pdf/1605.00903). Their sphere SoS bound for order three at even degree q≤d already has scale Õ(d^(3/4) q^(-1/4)). Here is why the model difference does not protect the exponent.

Map a Boolean pseudoexpectation to the unit sphere by x=y/√d. Keep one ordered representative per distinct triple of an iid ordered Rademacher tensor. Deleting other entries cannot increase the *expected* supremum by conditional Jensen. The normalization costs d^(3/2)/√C(d,3)=O(1). The sphere maximum is O(√d) with high probability by a constant net and subgaussian tails. To pass from high probability to expectation for the Boolean restricted supremum before deletion, bounded differences have squared sum O(1) at this normalization, so the mean is within O(1) of a median. Conditional on Gaussian magnitudes, Rademacher contraction costs at most the maximum magnitude, O(√ln d) in expectation. Hence even the sign theorem supplies the same exponents up to logs, including q near √d. The new proof may improve logs or simplicity. It is not the first route to d^(5/8).

Also compare [Raghavendra–Rao–Schramm](https://arxiv.org/abs/1605.00058), [Kothari–Xu, Theorems 1.9 and 1.11](https://arxiv.org/pdf/2510.03061) for sharp odd Gaussian Kikuchi bounds in their restricted level range, and [Schmidhuber–Hastings, July 2026](https://arxiv.org/abs/2607.29672) for sharp fully random XOR with SoS certificates. Fully random scopes do not imply arbitrary weights. [November 2026 work on semirandom recovery, Corollary 1.3](https://arxiv.org/pdf/2611.08114) still uses an ε⁻⁴ dependence in that corollary. I found no basis to claim the full odd arbitrary-weight problem solved here, or to certify an exhaustive negative literature claim.

## Reproducibility and disposition

I ran `python3 verify.py` in the manuscript directory. It exited 0 with all six modules passing. [Captured output](/tmp/astra_neon/neon_verify_output.log). The modules test 1, 2, 3, 5, 6 and arithmetic, omitting 4. Test 6 substitutes expressions for the proposed exponents. At d=10⁴ and 10⁶ its chosen level exceeds d/2. A finite list of Fano checks does not prove the universal claim. Numerical matrix agreement does not establish independence.

I separately ran [adversarial.py](/tmp/astra_neon/adversarial.py) using only the Python standard library, without importing the submitted verifier. [Results](/tmp/astra_neon/results.txt) include 228 exact rational Gram cases, 143,450 even ratios, 222,389 ordered path checks including the interpolation mask, 120 isolated-triple datasets with common padding, repeated-edge cube tests, and an LR log lower bound above 616 at d=2^2000. The cap simulation is a discrete illustration. The Gaussian covariance proof is above. The T4 arithmetic illustrates vacuity only. These finite checks supplement the proofs.

Protected inputs, SHA-256 before and after review:

- SOLUTION.md — `78015fddae98f3a864fb6fbcb7bebf2e2c18c4921827248fc1eb90d277460fcd`
- verify.py — `04bb76bcac97acad068c5630d2d91ad2f19d865f45b238b4e6c6ef266a4161e8`

**Required revision.** Delete the false low-degree corollary, exact equivalence, Feige implication, necessity of boosting, and universal computational meta-barrier. State precise privacy, query and loss models. Replace the joint-accounting and overlap arguments. Reposition the width results against HKM and BGL. The strongest defensible contributions are much narrower than the six advertised breakthroughs.
