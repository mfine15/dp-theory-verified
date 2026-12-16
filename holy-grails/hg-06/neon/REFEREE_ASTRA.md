# Hostile referee report on Neon GS-ISSP

**Verdict — REPAIRABLE (MAJOR REVISION). Reject the present submission.**

I found a replacement pair that breaks the implemented privacy guarantee by an order-one probability gap, a counterexample to Theorem 3 as quantified, and two invalid steps in Lemma 3. I can repair both Lemma 3 steps within the stated constants. I found no counterexample to the **ideal**, exact-optimizer, continuous-noise privacy theorem once undefined branches are completed. The linear dimension dependence for fixed model parameters and fixed confidence is credible. The paper has yet to construct the claimed strictly polynomial-time, exactly equivariant implementation with proved worst-case privacy. Those distinctions determine my verdict.

## 1. A concrete privacy failure in the artifact

Consider the event that the output is a vector. Take binary logistic regression, replacement adjacency, public
\(d=1,n=12{,}000{,}000,\varepsilon=1,\delta=0.1,\beta=0.05\).
On D every feature is 1 and the labels alternate 0 and 1. On D' replace just the last feature by \(a=10^{20}\), preserving its label. Use the actual cap in [verify.py:796](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-06/neon/verify.py:796), giving \(\tau=158.369196\), \(\nu_0=0.0936870\). Even the stronger manuscript prerequisite holds. Give the implementation fresh ideal randomness and interpret any failed solve as rejection, two concessions in its favor.

* On D the scatter is 1, the curvature margin is 1, the MLE is 0 and the Fisher margin is 1/4. The first rejection probability is \(\tfrac12\exp[-0.5n/(51\tau)]\). The second conditional rejection probability is \(\tfrac12\exp[-(0.25-2\nu_0)n/(405\tau)]<4.1\cdot10^{-6}\). The probability of a vector exceeds 0.999995.
* On D' let \(S_0=(n-1+a^2)/n\). In the scalar MM iteration, before the cutoff, ordinary rows have weight 1 and
  \[
  S_{j+1}=(n-1)/n+(\tau/n)S_j(1-\tau S_j/(4a^2)).
  \]
  The Cholesky pivot in the whitened coordinates is \(S_{j+1}/S_0\). At step 4 it is \(3.034\cdot10^{-20}\). The absolute cutoff at verify.py lines 89 and 305–307 returns zero margin. This failure occurs even with exact evaluation of the cutoff. The true scatter is between \((n-1)/n\) and \((n-1)/(n-\tau)\), with true margin at least \(1-\tau/n\) by the contribution of the ordinary rows.
* The clamped margin jump is **3,343 times** the claimed sensitivity, rounded. The probability of a vector on D' is at most the first pass probability \(\tfrac12\exp[-0.25n/(51\tau)]<e^{-372}\). Thus \(0.999995>e\,e^{-372}+0.1\). No subsequent gate can fix this. A 0.01 increase in constants is immaterial.

This is an analytic calculation using row multiplicities. I also ran the original scatter routine at reduced \(n=20{,}000\) and obtained margins 1 and 0 in 1 and 8 iterations. I did not allocate twelve million rows. The large example is far from the cutoff ambiguity and the calculation does not depend on floating-point cancellation. A second cutoff at line 314 causes similar trouble in higher dimensions. Even scaling a good one-dimensional design to \(10^{-10}\) makes the initial Cholesky test fail, disproving exact scale equivariance of this code.

Other discrepancies matter. The default RNG is freshly seeded with 0 per invocation (line 789), so the default function is deterministic. A failed scatter followed by a lucky Gate 1 pass can send None into Cholesky. The code uses a different cap, omits the second public prerequisite, and exposes status strings. Test 4 sets \(n=800,\tau=6,\nu_0=.01\), whereas Lemma 3 requires at least \(240(1.5)6/800=2.7\), above every logistic margin. Test 9 uses \(\varepsilon=1500\) outside the theorem. All nine tests passed on rerun. They provide no answer to this counterexample. A simulation may use seeded randomness but should not be presented as a DP implementation.

## 2. Exact sensitivity and composition

### Lemmas 1 and 2 survive

Along the specified geodesic, \((t')^2\le tt''\). The negative sign of \(\varphi''\) gives precisely the claimed lower bound \((w+sw')t''\). The splice is twice continuously differentiable. The two log-slope controls hold across the splice. Zero rows contribute zero, so ratios involving zero must be omitted. Strict convexity on every nonconstant geodesic follows for spanning data since some transformed row lies outside the kernel of the direction. At any stationary point the weighted second moment is the identity in normalized coordinates, forcing spanning.

For the neighbor, the initial directional derivative costs at most \(2\tau/n\). The radial second derivative up to radius 1/8 is at least \(e^{-3/8}\gamma-\tau/n>\gamma/2\). A compact ball and the positive outward derivative force an interior stationary point. This also proves spanning for the neighbor and removes any ambiguity about uniqueness from radial versus full strong convexity. The distance bound \(4\tau/(n\gamma)\) follows. Congruence by Q has squared singular values between \(e^{-r}\) and \(e^r\). Combined with the two powers from the slope and the replacement term this gives the stated losses 13 and 17. Starting at the larger margin suffices for global clamped sensitivity.

There is **no unconditional distance assertion** when both margins are small or a minimizer is missing. For singular data a null direction makes the objective unbounded below. Even spanning data can fail. In dimension one, with m nonzero rows, the asymptotic coefficient of log precision is \(m\tau/n-1\). At equality there is a finite unattained infimum since \(h<1\) at every finite argument. Section 6 should distinguish this boundary. Neither pathology defeats the clamped proof.

### Lemma 3 contains an invalid Cauchy–Schwarz step

At lines 221–235 the score tested against a unit vector contains \(\alpha_i\sqrt{w_i}\,v^T z_i\). The identity \(\sum w_i(v^Tz_i)^2/n=1\) leaves **unweighted** \(\sum\alpha_i^2/n\). The paper puts the weight in both factors. For a huge row the capped length approaches \(\sqrt\tau\) while its weight tends to zero. A weighted coefficient bound alone cannot justify the step.

Here is a replacement proof. Set \(\alpha_k=0\) for common-row sums. Keep the factor \(w_i(u)\) in the first integral estimate and use \(w_i(u)\le e^r w_i(0)\). Then
\[
\frac1n\sum\alpha_i^2
\le\frac{1.09e^r}{4\tau}\int_0^1\mathrm{tr}(V^2e^{uV})\,du
\le\frac{1.09e^{1/4}}{4\tau}r^2
<0.35r^2/\tau .
\]
The root is below \(9.47\sqrt\tau/n\). Thus \(2.1G+9.47G+1.16(9.47)K\le12(G+K)\). The published 24 for the Fisher displacement survives. The second cancellation, with leverage weights, already works.

### The Frobenius estimate survives a second correction

For any contraction U, \(\|UDU^T\|_F\le\|UD\|_F\|U^T\|_{op}\le(\sum_i D_{ii}^2\|u_i\|^2)^{1/2}\) for diagonal D. No orthogonal projection hypothesis is needed. The useful step is pairing the squared predictor changes with the curvature weights. This gives exactly \(\Delta\theta^T H_1\Delta\theta\) after extracting one maximum leverage. There is no hidden trace d. The fixed-parameter term uses the other cancellation and \(|q'|\le2.2L+1.1MK\). The moving-parameter term has coefficient \(1.16\sqrt{1.52\cdot720}<39\).

Line 259 incorrectly identifies \(B=H^{-1/2}H_1^{1/2}\) with the symmetric square root of \(I+E_1\) inside a congruence. In general only \(BB^T=I+E_1\) holds. The correct expression is \(E_1+BWB^T\), bounded by \(\|E_1\|_F+1.25\|W\|_F\). The constant 60 survives. In Step 5 the last displayed equality should be an inequality. The bound 90 holds.

Use the primed labels throughout the new dataset, including k. Curvature identically zero is allowed. Grönwall implies each curvature is either everywhere positive or identically zero, so omit the latter columns before forming ratios. Take positive upper bounds for the model constants to avoid vacuous divisions. Handle zero gradient directly. The radius argument gives existence and uniqueness on the good neighbor even against separation. The Rayleigh quotient in part (b) controls stationary points with large margin. Clamping hides every stationary point discarded outside \(K/\nu_0\). **A Newton iterate leaving a ball certifies no such thing.** Even an exact minimizer outside the ball implies only a small margin. For example, with all scalar features 1 and a fraction 0.9 positive labels, the finite optimum is \(\log 9\) with positive curvature 0.09.

### Lemma 4 and Theorem 1

The sign of the log determinant, the centered quadratic MGF for mixed signs, and the normalization of the mean shift check out. Apply the one-sided lemma anew in each direction. The good transcript is shared, so the two conditional Gaussians have the same scalar multiplier. The cutoff comparison \(6\log(8/\delta)\ge5\log(16/\delta)\) holds with equality at 1/4. Integrate the Gaussian additive error against the first dataset's gate law before changing measure. The bad passing mass is at most \(e^{\varepsilon_2}\delta/16\), hence the claimed \(3\delta/8\) budget suffices. The small-scatter case is covered by its rare pass.

Specify a total mechanism. Output bottom on unavailable scatter, missing stationary point or unusable Hessian even if both noisy tests pass. Such branches are outside the good passing transcript. The theorem concerns the final output only. Public fixed n is essential to this proof. Add/remove changes the cap, prerequisite, scales and normalization. The parenthetical claim in §3 needs a separate reduction such as fixed public slots padded with zero features.

## 3. Polynomial time and the computational model

Theorem 2 at line 333 asserts the hard part. Descent, local convergence and compactness do not supply a worst-case stopping rule. Arbitrary QSC functions have no evaluation oracle or bit complexity assumption. A tiny residual has no uniform inverse without a curvature certificate. Even rescaling a feature rescales parameter error arbitrarily. Absolute errors in the original coordinates cannot be charged uniformly. The code uses fixed limits of 300 and 80 and accepts some residuals up to \(10^{-5}\). These differ from \((nd)^{-10}\).

**A useful route for the scatter solver.** Write \(F(S)=n^{-1}\sum w(x_i^T S^{-1}x_i/\tau)x_ix_i^T\), and let \(S_*\) be a good fixed point. F is order preserving. For \(c\ge1\), \(w(s/c)\) as a function of c is a concave quadratic followed by a flat segment. Its tangent at 1 has slope \(w(s)-h'(s)\). Thus
\[
S_*\preceq S_t\preceq c S_*\quad\Longrightarrow\quad
S_*\preceq S_{t+1}\preceq [1+(1-\gamma)(c-1)]S_* .
\]
Initialization dominates \(S_*\). For \(\gamma\ge1/4\), rows with \(s>4\) contribute at most \(I/15\) to normalized curvature since \(h'/w=1/(4s-1)\). The remaining rows span and have weights at least 15/64. A rational basis from them gives a lower eigenvalue bound via determinants, so the logarithm of the initial ratio is polynomial in the input size. This proves an exact-arithmetic iteration bound on good rational instances. For arbitrary inputs require a residual and a lower curvature certificate. A small normalized gradient and positive approximate curvature give a nearby true optimum by the same outward derivative argument as Lemma 2. Prove completeness above the clamp, soundness near it and bounded work below it. A bit-dependent timeout must not introduce coordinate-dependent outputs.

**For the GLM**, in exact whitened coordinates projected gradient on the larger ball gives objective gap at most \(LR^2/(2t)\) from zero, \(R=2K/\nu_0\). On good instances QSC supplies curvature at least \(\nu_0/2\) within radius \(\min\{R/2,\log 2/(M\sqrt\tau)\}\) of the optimum. A gap below half the local quadratic growth at that radius places the iterate in the ball by convexity. Then ordinary gradient descent contracts locally. A converse residual plus curvature test can certify a nearby solution. This suggests polynomial work for fixed model constants. The manuscript still owes stability under approximate whitening, certificate thresholds and a uniform bound on the resulting output laws.

For example, if the ideal law is \((\varepsilon,3\delta/8)\)-DP, uniform TV error \(\rho\) costs \((1+e^\varepsilon)\rho\). A fixed inverse polynomial in n cannot automatically pay for arbitrary small delta. Direct sensitivity accounting could avoid this issue. A finite-bit sampler has TV distance one from a continuous Gaussian, so compare to a **common rounded** ideal law if using TV. Ordinary rounding loses exact equivariance. A finite-string output alphabet cannot represent every nonzero vector's orbit under all real scalings. Specify an ideal real-arithmetic and sampling model or weaken the implementation claim. The exact ideal symmetry is linear equivariance in law under GL(d), with no translation theorem.

## 4. Utility and a counterexample to the displayed sample bound

The truncated lower-isometry idea works. Take \(T=C K_{sg}\sqrt{\log(e+L K_{sg}^2/\nu^*)}\) to avoid the printed zero truncation at \(K_{sg}=1,L=\nu^*\). On the covariance event the empirical truncated average is Lipschitz in the direction with constant \(2LT\sqrt{3/2}\) by Cauchy–Schwarz. A net of mesh \(c\nu^*/(LT)\) capped at 1/2 costs \(O(d\log(2+LT/\nu^*))\) in the exponent. The Markov subtraction at the stated r is \(3\nu^*/64\). No uniform maximum over predictors, extra d, or population condition number is necessary. Keep the separate covariance cost and the \(L^2T^4/(\nu^*)^2\) net cost explicitly. The printed \(L^2/(\nu^*)^3\) need not dominate it under arbitrary loss scaling. Use a sufficiently large cap constant. The given Gaussian 8 does not follow from the loose factor-two inverse covariance event alone.

**Theorem 3 is false for its full confidence range.** Fix d, alpha, delta and the model, for example isotropic Gaussian logistic regression at zero signal. Set \(\beta=e^{-m},\varepsilon=e^{-\sqrt m}, n=\lceil m^{3/2}/\varepsilon\rceil\). Then \(\tau=\Theta(m)\). For any fixed C the displayed hypothesis eventually holds, including the stated burn-in independent of epsilon up to ordinary logarithms. The privacy terms there are only \(O((\sqrt m+m)/\varepsilon)\). Yet even the **best** margin 1 gives Gate 1 rejection probability at least
\[
\tfrac12\exp[-n\varepsilon/(102\tau)]=\exp[-\Theta(\sqrt m)]>\beta .
\]
This counterexample applies to the ideal algorithm. It is independent of the verifier failure.

For repair include \(\tau\log(c/\beta)/\varepsilon\) for Gate 1 and \((L+M(G+K))\tau[\log(c/\delta)+\log(c/\beta)]/(\nu^*\varepsilon)\) for Gate 2. Replace the Gaussian factor \(\sqrt d\) by \(\sqrt d+\sqrt{2\log(c/\beta)}\). Allocate failure probability separately to covariance, score, curvature, both gates and Gaussian noise. The proof currently spends an extra quarter. Fixed-confidence linear dimension scaling survives, including the separate \(d\log(1/\delta)/\varepsilon\) gate cost. Bounded SNR implies the quoted polynomial curvature control for Gaussian design. For general sub-Gaussian designs retain the explicit curvature assumption.

## 5. Independent adversarial search

[Script](/tmp/neon_astra_attack.py) and [output](/tmp/neon_astra_attack.log) are in temporary storage. From the neon directory run `OPENBLAS_NUM_THREADS=1 /tmp/neon-astrav/bin/python -B /tmp/neon_astra_attack.py`. I used seed 8806, d=3, n=16 million represented by integer multiplicities, epsilon 1, delta 0.1, beta 0.05, cap 180.67065 and threshold 0.080160. Five greedy searches mutated shared rows, labels and either alternative replacement, including norms up to \(10^{20}\). Scatter was solved independently from identity, logistic scores by Newton, and relative spectra by generalized symmetric eigensolvers. Only the separate reduced-size cutoff reproduction calls the submitted code.

Of 3,000 proposals, 2,934 passed solver and hypothesis checks. Maxima across eligible proposals divided by the theoretical bounds were

| Quantity | Maximum ratio |
|---|---:|
| Riemannian scatter distance | 0.352898 |
| Gate 1 | 0.057020 |
| Fisher displacement | 0.065672 |
| Relative Hessian Frobenius norm | 0.005909 |
| Clamped Gate 2 | 0.003394 |

No eligible numerical violation. These are local searches in low dimension, with rejected fits excluded. Singular and nonattainment cases require the analytic arguments above. The implementation counterexample concerns a different map.

## 6. Literature and priority

All seven requested identifiers resolve with the stated titles and authors. Scope matters.

* [Brown, Hopkins and Smith](https://arxiv.org/abs/2301.12250), [COLT 2023](https://proceedings.mlr.press/v195/brown23a.html), supports the mean and spectral covariance comparison. Stable internal geometry followed by calibrated noise is prior work.
* [Narayanan, Theorem 4.1](https://arxiv.org/pdf/2310.06289#page=8), [IEEE TIT](https://doi.org/10.1109/TIT.2024.3511624), imposes sufficiently small constant accuracy, epsilon at most 1 and \(\delta\le\varepsilon^2/d^2\). The unqualified impossibility claim over the manuscript's whole delta range is false. At constant delta sample a uniform fraction at most delta and release the ordinary covariance of that subsample. Coupling indices proves (0,delta)-DP and constant spectral accuracy takes order d Gaussian samples for fixed delta.
* [Brown et al.](https://arxiv.org/abs/2404.15409), [COLT 2024](https://proceedings.mlr.press/v247/brown24b.html), is the direct ISSP precedent for OLS with leverage and residual control.
* [Anderson et al.](https://arxiv.org/abs/2503.24321), [STOC 2025](https://acm-stoc.org/stoc2025/accepted-papers.html), supports the Gaussian regression and mean comparison. Keep the scale and parameter bounds of [Theorem 5.1](https://arxiv.org/pdf/2503.24321#page=26) for pure DP. The pure and approximate regimes have different guarantees.
* [Asi, Duchi and Talwar](https://arxiv.org/abs/2503.17252) supplies individual-estimand certificates and QSC logistic examples. This does not establish a simultaneous full-vector theorem.
* [d’Orsi and Novikov](https://arxiv.org/abs/2510.26717) lists ALT 2026. Its large-sample optimality for p at least 2 and smaller-sample Frobenius result should be distinguished.
* [d’Orsi, Novikov and McKelvie](https://arxiv.org/abs/2612.11336) lists NeurIPS 2026 and covers **all** Schatten p from 1 through infinity across regimes. Empirical bounded-input matrix release differs from unknown population scatter.

I also checked the records for [Arora et al.](https://arxiv.org/abs/2205.03014), [Hopkins et al.](https://arxiv.org/abs/2212.05015), [Alabi et al.](https://arxiv.org/abs/2212.08018) and [Chen et al.](https://arxiv.org/abs/2603.18254). They concern different guarantees. Add [Dümbgen and Tyler](https://arxiv.org/abs/1607.05455) for geodesic scatter theory and [Milionis et al.](https://arxiv.org/abs/2202.11199) for private Gaussian binary regression up to scaling. My search found no matching theorem for the entire claimed class. This is insufficient to certify priority.

**The novelty argument has a more basic weakness.** For the headline population metric one can use covariance \(\sigma_S^2 M(X)\) for parameter noise. Indeed \(H\succeq\kappa S\) converts the proved displacement to \(24(G+K)\sqrt\tau/(\kappa n)\) in S norm. Use that sensitivity with the same shared lower confidence bound. The relative precision Frobenius change is at most \(e^r r\) directly from Lemma 2, and the prerequisite is ample for Lemma 4. On clean data this gives the same order of population error. Even the Gate 2 proof needs only operator stability, obtainable for the moving part directly by QSC and maximum capped leverage. The fuller Hessian analysis is valuable for local Fisher adaptation. The manuscript should explain that benefit and compare against this simpler baseline before declaring the Hessian shift an unavoidable barrier.

## 7. Integrity and decision

I reran the original suite with bytecode writing disabled. [Original test log](/tmp/neon-astra-original.log). SHA-256 values before and after review matched.

| File | SHA-256 |
|---|---|
| SOLUTION.md | `8150604e45023a49d2f34b24c02b121e8a15453e4da15585fee75b495dd38eb8` |
| verify.py | `05d4b8b12f8664c0b7627e9f2412f033a8ce7d5abed6b30674254252ff8bd85a` |

I would reconsider a revision with a total certified algorithm, an explicit computational model, a privacy proof for the actual stopping and sampling rules, repaired confidence dependence, and the two local proof corrections. The current evidence supports a promising ideal mechanism. It does not justify the advertised completed breakthrough.
