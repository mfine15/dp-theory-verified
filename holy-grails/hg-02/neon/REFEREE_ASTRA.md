# Referee report on Holy Grail 2 Neon

**Verdict — REPAIRABLE (MAJOR REVISION). Reject the present submission.**  
16 December 2026. All line numbers refer to the read-only versions identified below.

The most promising contribution is Theorem 1. Its geometric argument works for arbitrary nonsymmetric translations in arbitrary finite dimension. The Gaussian comparison in Theorem 2 and the adaptive simulator in Theorem 4 survive. I found an explicit counterexample to the universal strict comparison, a false asymptotic claim for the published closed form, a defective change-point proof, and extensive prior art for results presented as breakthroughs. The last-iterate schedule is feasible, but its convex specialization already occurs verbatim in mathematical substance in Paper 12. None of these objections destroys the main Gaussian inequalities. They do destroy the five-new-exact-theorems framing.

| Claim | Finding |
|---|---|
| 1, lines 74–140 | Sound after a short repair to the treatment of unbounded mixtures |
| 2, lines 146–189 | Part 1 false as quantified. Gaussian parts valid, with prior art for the forward inequality |
| 3, lines 195–239 | Reduction and switch valid with qualifications, both anticipated. Beacon separation provable. Change-point rate repairable |
| 4, lines 245–290 | Valid Blackwell upper bound. Tightness false in general. Printed closed form has the wrong claimed limiting ratio |
| 5, lines 296–346 | Energy bound survives. Missing hypotheses and Gaussian trade-off proof. Comparisons and novelty overstated |

## 1. Gaussian mixture asymmetry

**The tail argument on line 89 is invalid.** Normalized truncations are not monotone measures. Lower semicontinuity of both sides of inequalities does not preserve their order, and does not prove trade-off scale monotonicity. Delete the approximation. After rescaling, for every complex vector \(z\),
\[
 |\exp(\langle u,z\rangle-\|u\|^2/2)|\le \exp(\|\Re z\|^2/2).
\]
This locally uniform bound gives an entire likelihood ratio, positive on real space. Its logarithm is finite and real analytic there. The ratio cannot be constant unless the mixing law is concentrated at zero, for example by taking its Laplacian at zero. Nonconstant analytic functions have null level sets. Alternatively choose a direction with nonzero projected shifts of positive probability. The ratio is strictly convex along every parallel line, hence each level meets each such line in at most two points. Fubini suffices. This also covers support confined to an affine subspace. Continuity, connected image, full Gaussian support and no endpoint atoms justify the stated CDF and inverse domains.

I checked the remaining links separately.

* Convex sublevel containment has the right orientation for Ehrhard. Restrict to probabilities strictly between zero and one. The inverse of the increasing concave transform is convex. Probability integral transformation gives equality in law under the null. Tilting this scalar law by its likelihood ratio gives exactly the alternative law needed by Neyman–Pearson.
* A supporting affine minorant produces a Gaussian subdensity of total mass \(c\le1\). Both tail inequalities are necessary. Their interval and concavity of \(I\) give the derivative bound exactly as claimed. No smoothness of the rearranged log ratio beyond continuity enters.
* The reversal of order under \(u=\Phi^{-1}(1-\alpha)\), inverse-curve identity, crossing at the fixed point, and the two choices of test in lines 126–130 all check out. There is no illicit reflection symmetry of the mixing law.
* Both weights in the Tonelli representation are correct, including the negative-tail exponent. Compare integrands before subtraction if a moment is infinite. In fact mass \(p>0\) in a radius-\(R\) ball lower-bounds the ratio by \(p e^{-R\|y\|-R^2/2}\), so all reverse moments are finite.

This is the result I would lead with. The proof uses a substantial external inequality. Delete “every step proved from scratch.” [Schuchardt and Kalinin, §4 and Appendix A.4.2](https://arxiv.org/pdf/2601.21636) distinguish exact remove accounting from reverse bounds and empirical dominance. I found no proof there of the general trade-off inequality. This is evidence for significance, not a guarantee of priority.

## 2. Random allocation and Poisson

**Counterexample to Theorem 2(1).** On atoms \((n,+),(n,-)\), \(n\ge1\), assign null probabilities \(c(4^{-n},2^{-n})\) and alternative probabilities \(c(2^{-n},4^{-n})\), with \(c=3/4\). The sign swap exchanges the laws. Both have full support and satisfy exactly the stipulated inversion symmetry. The null likelihood ratio takes values \(2^n,2^{-n}\). Thus
\[
 E_P L^\alpha=c\sum_{n\ge1}(2^{(\alpha-2)n}+2^{-(\alpha+1)n})=\infty
 \quad(\alpha\ge2).
\]
Allocation has ratio at least \(L_1/m\). Poisson has ratio at least \((1-1/m)^{m-1} L_1/m\). Both divergences are infinite for every allowed \(m,E\). Strict inequality fails even at order two. Products with a degree-one term and a nonintegrable power need not have an expectation.

**Minimal repair.** Require \(E_PL^\alpha<\infty\) at the order claimed, or allow equality at infinity. Odd moments have the factor \(1-L^{1-r}\) on \(L>1\), with the correct sign. Every factor of the falling factorial comparison is nonnegative for total degree at most \(\alpha\). Above it the allocation coefficient vanishes. The \((2,2)\) witness is strict also for orders two and three. No small-noise or odd-order Gaussian exception emerged. Tensorization and Theorem 1 give strict ordering of **maxima**, without claiming a separate ordering of the two reverse divergences.

The formal EGF coefficient is correct. The lognormal MGF diverges at every positive argument. Work modulo \(x^{\alpha+1}\) before expectation. Count real operations separately from numerical precision. The verifier uses ordinary floats and can overflow even forming \(E L^3=e^{1200}\) at \(\sigma=.05\). Further, the proposed complexity can be improved. For \(F=\sum f_i x^i, f_0=1\) and \(G=F^m=\sum g_i x^i\), use \(FG'=mF'G\) to get
\[
 n g_n=\sum_{i=1}^n((m+1)i-n)f_i g_{n-i}.
\]
This costs \(O(\alpha^2)\) field operations, with potential cancellation. It is not a floating-point stability guarantee.

The finite-mixture TV limits hold by disjoint small balls about the finitely many centers. Line 156 reverses Blackwell terminology. TV rules out Poisson dominating allocation at low noise. Strict forward Rényi rules out allocation dominating Poisson. Together they imply incomparability. To identify the displayed pairs with adaptive worst cases under zero-out, explicitly simulate the common records' independent assignments, multiply each scalar observation by the predictable target vector and supplement covariance by \(\sigma^2(I-ww^\top)\). Common queries zero and target one attain the pair on a rich enough universe. A statement about fixed pairs alone is not a proof of this reduction.

**Priority.** [Che and Xu, Theorem 3.2 and Corollaries 3.7–3.8](https://arxiv.org/pdf/2609.01944) already prove matched-rate integer forward Gaussian dominance, including per-epoch allocation and more general negative dependence. They also address noninteger reversal below 3/2 at large batch count, relevant to line 396. [Feldman and Shenfeld, Theorem 4.8](https://arxiv.org/pdf/2502.08202) give the exact partition formula. [Schuchardt and Kalinin, §4](https://arxiv.org/pdf/2601.21636) give polynomial dynamic programming. Compare the strictness, finite-moment generalization and reverse-direction result specifically. A forward moment comparison does not subsume an approximate-DP comparison.

## 3. Shuffling

### Reduction and switch

Counting labeled copies gives exactly \(b^{m-1}\) preimages, also when values repeat. The side information is common randomness for a fixed neighboring pair. But reservoirs change across epochs. Line 212 silently calls these one fixed dataset. Use persistent surrogate labels \(1,\ldots,m-1\) and a distinguished label or its neighbor. A randomized small-instance analyst samples the full common cores and reservoirs, maps label \(i\) in epoch \(e\) to reservoir entry \(i\), and reconstructs the original history recursively by adding the core contributions. The analyst must retain its coins. Specify this augmented experiment and enough labels, or state the conditional mixture and resulting worst-case divergence bound. Blackwell order is on pairs of laws, not unnamed classes of analysts. In the homogeneous case the triangular translation is invertible when the analyst is transformed along with the transcript.

[Chua et al., Definition 2.3 and Conjecture 3.2](https://arxiv.org/pdf/2403.17673) use ordered zero-out domination. One strict forward violation suffices. The prefix signed density, likelihood ratio, translations and two derivative thresholds in lines 215–230 are correct. A tie is a single point at zero perturbation. The prefix at zero is negative and some prefix is positive. This alone yields the open switching region, including \(m=2\) where the claimed negative limit is actually zero. A measurable explicit policy can compare the two conditional integrals directly. For multiple epochs the printed comparator is single-epoch. Ignoring later observations suffices for that statement, not for a comparison to a tensor-powered comparator. Line 231 claims a continuum result from an integrated grid experiment that does not even check pointwise signs.

**Priority is decisive here.** [Feldman and Shenfeld, footnote 2 and Appendix F](https://arxiv.org/pdf/2611.37850) already reveal all but one representative per batch and compose across epochs. [Mausberg](https://doi.org/10.5281/zenodo.23244258) provides a heterogeneous adaptive accountant and counterexample. [Shmalo's repository, analytic note §5](https://github.com/yspennstate/shuffled-ablq-dominating-pair/blob/main/reviews/2026-10-22/ANALYTIC_PROOF.md) explicitly gives the all-noise, all-finite-privacy-parameter extension, distinguished there from the reviewed core. More damaging, [Adaptive Queries Beat the Conjectured Worst Case of Shuffled DP-SGD](https://doi.org/10.5281/zenodo.24451490), Theorem 1, uses the same small-positive prefix region. Corollary 4 treats the maximum of both directions, Theorem 10 the batch reduction, and Proposition 11 exact homogeneous one-epoch optimization. Calling this literature a numerical two-batch example is untenable. These are public preprints or notes, with no assumption of peer review.

### Beacon

The rotated means are correct. Monte Carlo is unnecessary. For two batches the first coordinate alone gives the antipodal experiment. Its sum is sufficient since the contrast is an independent symmetric mixture under either hypothesis. Thus the exact hockey stick at unit noise and epsilon one is
\(\Phi(0)-e\Phi(-\sqrt2)=0.2862082119\).
Given first-coordinate outputs \(x\), the beacon densities mix the same two distinct Gaussian components with weights proportional to \(e^{x_j}\) versus \(e^{-x_j}\). At \(x_1+x_2=1\) with unequal coordinates the marginal signed difference vanishes while the conditional densities differ. The full signed density takes both signs on open beacon sets, persisting for an open neighborhood of \(x\). Integrating the positive part before marginalizing is strictly better. This proves separation. Independent quadrature gives about 0.3602132409. The reported numbers are estimates. At \(m=1\) there is equality.

### Revealed relative order

At distance \(h\ge1\) the stated score difference has mean \(-(2h-1)\) and variance \((4h-2)\sigma^2\), from two endpoints and \(h-1\) doubled terms. The quoted drift and variance are wrong. A window misses with positive probability, so its unconditional shift is its coverage probability. A posterior-weighted statistic shifts by posterior collision probability on average.

A repair uses the index maximizing the first-coordinate prefix sum, allowing the empty prefix. Relative to the prefix just before or just after the hit, each outward walk has increments \(N(-1,\sigma^2)\). At distance \(n\) its chance of exceeding \(-n/2\) is at most \(e^{-n/(8\sigma^2)}\). Otherwise the chance of ever regaining zero is at most \(e^{-n/\sigma^2}\) by the exponential martingale with exponent \(2/\sigma^2\). Union bound the two sides. With \(n=\lceil32\sigma^2\rceil\), a radius \(n+1\) window covers the hit with probability above 0.9. Pad boundaries with fresh noise. Testing the second-coordinate sum at 1/2 gives advantage at least
\[
 .9\left[2\Phi\left(1/(2\sigma\sqrt{2n+3})\right)-1\right]
 =\Omega(\min\{1,\sigma^{-2}\}).
\]
This blocks decay in \(m\) at fixed noise for the stronger experiment. The analyst uses the order **before** choosing queries. Conditioning internally, preserving order-independent policies, is not equivalent to this revelation. No impossibility for every conditioning proof follows. The summary's high-noise \(o(1/\sigma)\) exclusion does not follow either.

## 4. Adaptive homogeneous-background split

**No adaptive counterexample.** The kernel consumes only the current two scalars, the public query rule, prior simulated outputs and fresh randomness. It does not observe the hidden hit or hypothesis. Conditional on the hit vector and past, the new scalar innovations are independent Gaussians. The residual itself is generally **dependent** on the past, contrary to line 270. Use the measurable PSD square root of the residual covariance times a fresh independent standard vector. Conditional mean and covariance then match exactly, even for collinear unit vectors and singular residuals. Induction works across epoch boundaries. The midpoint/half-difference argument for replace-one is sufficient by the parallelogram identity. Reflection of all second-channel outputs exchanges its hypotheses.

The common first-channel marginal permits conditioning on the whole beacon sequence. Apply Theorem 1 to the joint conditional Gaussian mixture and average hockey sticks or raw Rényi moments with the correct reference measures. Do not average log divergences. The softmax posterior, diagonal and off-diagonal second moments, size-biased identity and Jensen bound are valid.

**False fixed-batch asymptotic for the printed closed form.** Lines 254–257 prove a bound with denominator \(m-1\). With the specified split its ratio to RA at fixed \(m\) tends to \(m/(m-1)\). For \(m=2\) it tends to two. The exact split-pair moment can have the desired asymptotic. The displayed relaxation loses it.

**Repair.** Condition on \(J=1\), put \(a=\sigma_1^2\), and apply AM–GM to **all** softmax terms. Then
\[
 E\sum_j\pi_j^2=E[\pi_1\mid J=1]
 \le m^{-1} E[e^{(U_1-\bar U)/a}\mid J=1]
 = m^{-1}\exp\{3(1-1/m)/(2a)\}.
\]
The contrast has mean \(1-1/m\) and variance \(a(1-1/m)\). Cap by one. With \(a=\sigma>1\) this proves the desired uniform leading constant. Cap the divergence separately by \(E/\sigma^2\) via revelation of hits. The old cap by one alone gives \(E/\sigma_2^2\), strictly worse. At \(m=1\) that is the exact split-pair cost versus actual worst-case \(E/\sigma^2\). Even for \(m>1\), sending \(\sigma_2\) to zero makes the split cost unbounded by collision probability at least \(1/m\). Thus “tight” on line 18 and “all bounds reduce to exact identities” in §5 are false. A constant-factor statement in order two is not an epsilon guarantee at a specified delta.

The specific two-scalar kernel is worth retaining. [Feldman and Shenfeld, Theorem 3.1, §3.2 and Theorem 4.1](https://arxiv.org/pdf/2611.37850) distinguish a general envelope from its high-noise optimal-rate theorem. The threshold is not a validity restriction on all their accounting. [Mausberg](https://doi.org/10.5281/zenodo.23244258) already gives a composable pair, and [the December 11 preprint](https://evidencepress.org/releases/shuffled-gaussian-adaptive-queries/) reports finite bounds and forward asymptotics even for heterogeneous adaptive inputs under specified scalings. These do not imply this particular Gaussian split. Narrow priority claims accordingly.

## 5. Last iterate

**Hypotheses.** Require a common data-independent initialization, fresh independent permutations and noises, positive step size, and a uniform bound on the difference of adjacent gradients at each point. Otherwise even identical zero gradients allow different initial states to leak with claimed sensitivity zero. A zero-gradient null loss cannot be strongly convex on a nontrivial domain. A uniform gradient norm bound and positive strong convexity also imply diameter at most \(2G/\mu\). Unbounded-domain replace-one remains meaningful with bounded *differences*, for example quadratics with common curvature and distinct linear terms. The verifier's quadratic uses exactly that model. It is not a strongly convex zero-out example. Use a separate public regularizer if that is the intended model.

For lower-dimensional closed convex sets, pass to the affine hull and project gradients and noise onto its direction space. Ambient gradient contraction on the set alone need not hold. On a line in the plane, the restriction of \(\mu x^2/2+cxy\) to \(y=0\) has strong convexity \(\mu\) but the ambient gradient step has norm factor \(\sqrt{(1-\eta\mu)^2+\eta^2 c^2}\). Projection discards the normal component. In the hull the standard smooth strongly convex contraction follows on the relative interior and extends by continuity. The step-size upper bound alone permits \(\rho=0\) when \(L=\mu\). Explicitly exclude or handle that endpoint.

**A proof of the missing trade-off step.** Line 321 is an assertion with generic citations. Here is a direct conditional Blackwell proof for both metrics. Work in rescaled units for a fixed permutation. Maintain a reference state \(X\) and output state \(Y\), initially equal. Let \(a=T_D(X), b=T_{D'}(Y)\) be the two pre-noise updates. Set \(h\) to the projection of \(a-b\) onto the radius-\(s_t\) ball. Feed the kernel independent scalars \(Z_t\) with means \(s_t\) or zero and variance \(\sigma^2\). Put \(v=h/s_t\) (zero for zero budget) and
\[
 N=vZ_t+\sigma(I-vv^\top)^{1/2}G_t
\]
with fresh standard Gaussian vectors. Update \(Y=\Pi(b+N)\), \(X=\Pi(a+N-h)\) using the rescaled projection. Under zero means, \(Y\) is the true neighbor trajectory. Under shifted means, \(X\) is the true original trajectory. Pathwise the distance after projection is at most \((\|a-b\|-s_t)_+\le z_t\). Thus outputting only \(Y_T\) is exact under both hypotheses since \(z_T=0\). The input Gaussian pair has separation \(\|s\|_2/\sigma\) and is symmetric. This proves both inequalities without inferring GDP from Rényi bounds. It also permits using contraction on just the non-null side and same-point sensitivity at hits when available.

**Schedule.** Every component clears at or after its own hit. Multiplying the recurrence by \(\rho^{-t}\) makes partial payments nonnegative portions of the total discounted stock. Next-epoch supports are disjoint. The pre-window component overlaps each carryover with remaining offset \((E-1-e)m\), producing exactly \(B_{K-1}\). Only the penultimate carryover intersects the final-hit component. The factor two and both powers of \(\rho\) in the final cross terms check out. \(K=1\) has no carryovers and \(K=E\) has no initial stock. The energy is generally **bounded** by the formula, with equality for all prior hits at epoch ends. Joint convexity before taking logs and minimization over deterministic windows are valid.

**Scope and priority.**

* [Paper 12, Appendix on random reshuffling, lines 980–1016](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob14_book.tex:980) already derives precisely \((B+1)/n+1/r_B\) for \(B\ge2\), including the deferred first epoch and overlap cost. Substitute \(B=E,n=m,r_B=r+1\). Its later bounded-domain results do not limit this intermediate schedule. [Its unbounded theorem](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob14_book.tex:275) gives the matching linear-loss slope. Treat this as internal prior work, without presuming public priority.
* [Altschuler–Talwar, §5.1, Remark 5.3 and Proposition 5.6](https://arxiv.org/pdf/2205.13710) explicitly discuss removing diameter for approximate DP and exponential contraction. [Feldman et al.](https://arxiv.org/abs/1808.06651) supply shifted Rényi PABI. [Kong–Ribero](https://arxiv.org/abs/2407.05237) address cyclic nonconvex updates. A potentially distinct result here is the explicit contracted reshuffling bound for all orders and hockey sticks.
* For fixed \(0<\rho<1\), already \(K=1\) gives bounded carryover by \(B_{E-1}\le1/(1-\rho^m)\). The bound converges for that choice. A converging upper bound alone does not establish convergence of actual divergences. For fixed noise, sensitivity and order, the final term is bounded by \(\rho^{2r}\) and its exponential excess has bounded sum, giving \(O(1/m)\) after averaging. This is not uniform as \(\rho\uparrow1\) or noise vanishes.
* Strict improvement over cyclic PABI fails as an unconditional comparison of bounds. For \(E=m=2,\rho=.99,\alpha=2,\Delta=\sigma=1\), both window choices give 2.25039634. For fixed cyclic visits two steps apart, clear the first over two steps starting at its hit and the last immediately. This gives at most \(1+\rho^2/(1+\rho^2)=1.49497500\) for either phase. This compares guarantees, not actual losses.
* The convex logarithmic boundary estimate requires fixed \(c=\alpha(\alpha-1)\Delta^2/(2\sigma^2)\) or explicit dependence on it. The sum has a late-hit term at least \(e^c/m\). Large epoch count alone never makes the exact Poisson slope equal to the displayed coefficient. At order two and unit sensitivity the ratio is \(m^2\sigma^2\log(1+(e^{1/\sigma^2}-1)/m^2)\), about 13.36 at \(m=100,\sigma=.5\), independent of epochs. Say high noise or specify constants. Likewise the transcript claim that linear RDP implies square-root epsilon indefinitely fails even for repeated Gaussian shifts at fixed delta.
* The quadratic identity on line 397 applies to an unconstrained common scalar contraction for one epoch. At a last-step hit the squared separation is \(\Delta^2/(\sigma^2 W(m-1;\rho))\), which stays positive at fixed \(\rho<1\). The average over hit positions gives the claimed factor, not the last position itself. The double-well test has a forced first hit and finite horizon. It proves no universal necessity of transcript accounting in deep learning.

## Verification and integrity

I ran `python3 verify.py` twice, with a directly captured exit status of 0 on replay. The tests pass. Lines 370–419 test an integrated two-step rule. Lines 421–491 use Monte Carlo, including a threshold selected on the evaluation data. Lines 559–610 compare marginal moments for a scalar zero-residual example. Lines 708–737 put every prior hit last, forcing equality. The “exact” quadratic divergence uses truncated midpoint integration. These tests are useful regressions, not certificates.

Independent programs in [stress.py](/tmp/neon_ast/stress.py) and [extra.py](/tmp/neon_ast/extra.py) use no manuscript imports. Run with `/tmp/neon_ast_env/bin/python`. See [stress log](/tmp/neon_ast/stress.log), [extra log](/tmp/neon_ast/extra.log) and [verifier replay](/tmp/neon_ast/replay.log). Temporary files may be reclaimed.

* Separate scrambled Sobol samples of size \(2^{18}\) per law in dimensions 2, 5 and 12 used highly unequal weights and included rank-deficient shifts. Minimum sampled increment of the scale in increasing normal quantile was 0.00464. No reversal in the sampled hockey sticks or order 1.5. Small empirical gaps have sampling uncertainty.
* Raw multinomial enumeration in log space tested 144 combinations including orders 3, 5, 7, 9, 11 and noise .03 to 30. Minimum Poisson-minus-allocation divergence was about \(1.08\times10^{-8}\). Four-index factorial enumeration through order 12 passed. Truncating the symmetric counterexample at 5, 10 and 20 gave increasing second moments 3.95, 7.61 and 15.11.
* Labeled enumeration gave 2,520 partitions of multiplicity 8 and 1,680 of multiplicity 9. Gaussian root integration at 100 decimal digits gave positive switch gains in 60 cases. Beacon quadrature at 80 and 160 nodes agreed to 12 decimals. Prefix localization at noise 2 gave estimated padded-window advantages .0447, .0442 and .0444 at 100, 800 and 3,200 batches.
* Three-dimensional adaptive simulations over three epochs for both adjacencies and both hypotheses used 20,000 paths each. Maximum absolute past-sign/residual empirical cross moment was .0189. The printed closed-form ratios at noise \(10^8\) were 2.00000002, 1.50000004 and 1.01010104 for 2, 3 and 100 batches.
* Exhausting all hit sequences, windows, \(1\le m,E\le5\) and \(\rho\in\{.05,.65,.99,1\}\) gave 107,364 schedules. Every prefix, terminal and energy test passed within \(10^{-11}\).

The literature audit covers primary papers, public preprints and the local Paper 12 source available through December 16, 2026. Priority cannot be certified by negative search results. The cited overlaps alone require rewriting the contribution claims.

Both source files were read only. The original captured SHA-256 values and the final values agree. A shared temporary checksum list was overwritten during review, so I rechecked directly against the initial captured output using a separate manifest.

| File | Before and after SHA-256 |
|---|---|
| [SOLUTION.md](./SOLUTION.md) | `842410f082bfd813f3ad711ef7b9b5c88c1fd28cd413a157c2e9057009a3f6ab` |
| [verify.py](./verify.py) | `35d373ab24171e5225e92b3f98ab31c68968597da346ebfdcdffcc4c3c5e0408` |

**Publication recommendation.** Recenter on the universal Gaussian comparison, strict finite-moment refinement, and a sharpened homogeneous simulator. Credit the existing disproof, batch reduction, and convex schedule. Present the contracted last-iterate result separately with a full Gaussian simulation proof. General exact heterogeneous adaptive shuffling remains unresolved by this submission.
