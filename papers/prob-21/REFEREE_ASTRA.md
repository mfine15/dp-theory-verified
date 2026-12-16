# Independent referee report on Problem 21

**Verdict — MAJOR REVISION**

The detection and estimation algorithms deserve to survive. I found no cross-round privacy leak. The growing support argument works for arbitrary spikes. The new dense iteration, repaired score calculation and normalized tournament also work. Two lower-bound statements fail as written. They matter because the paper claims to close computational thresholds. I would keep the upper bounds and narrow the claims of optimality.

I read all four files, checked the source theorems and ran the supplied verifier. Line references below use the reviewed SOLUTION.md and verify.py.

## What blocks acceptance

### 1. Theorem 3(c) overstates computational hardness (lines 3, 19, 28, 285–286)

There is a counterexample to the unrestricted polynomial-time claim. Take $s=\lfloor d^{1/3}\rfloor$, $\theta=e^{-d}$ and $n=\lceil C s\log d/\theta^2\rceil$. Enumerate all supports and maximize the empirical Rayleigh quotient on each. A union bound over constant-radius nets on these supports gives uniform restricted covariance error below $\theta/10$ for large $C$. This solves detection. The maximizing vector also has squared overlap at least $0.8$, sufficient for the claimed recovery target. The search costs $2^d\operatorname{poly}(n,d)$ or less, polynomial in the input size here. Yet $n\theta^2/s^2=O(\log d/d^{1/3})$, below any inverse polylog threshold. A uniform algorithm can cap the enumeration at $n$ supports and return a default answer otherwise. Restrict the asymptotic regime before claiming hardness.

Even in polynomial regimes the citations need work.

* [Brennan–Bresler, §2, Theorem 1.2 and Corollary 8.1](https://arxiv.org/pdf/1902.07380) distinguish fixed and composite spike strengths. Corollary 8.1 requires $d\ge n$, $k\ll\sqrt n$, and $\theta\ll k/\sqrt{n\log n}$ for CBSPCA. The broader FCSPCA result also allows a range of strengths. A uniform guarantee over that range can suffice. Pointwise hardness for an algorithm given the exact strength needs a reduction. Quote the precise parameter sequences, conjecture and error criterion. For recovery, test the returned direction on $O(\theta^{-2})$ fresh samples. Under the null its projected variance is one. Under successful recovery it is at least $1+3\theta/4$. Budget the added samples and error.
* [Ding–Kunisky–Wein–Bandeira, Theorem 2.14 and §1](https://arxiv.org/pdf/1907.11635) bound the low-degree likelihood norm for a specified prior. This does not rule out all polynomial-time algorithms, arbitrary thresholds of polynomial statistics, or recovery without a further argument. A bounded norm alone need not exclude constant advantage. State the exact notion of separation being ruled out.

A direct calculation salvages a useful restricted statement. Use uniform size-$s$ supports and independent signs of magnitude $1/\sqrt s$. For degree $D$ the squared norm after removing the constant is
\[
 \sum_{m=1}^{\lfloor D/2\rfloor}
 \frac{(n/2)_m}{m!}\theta^{2m}\mathbb E\langle v,v'\rangle^{2m}.
\]
Here $(x)_m$ is the rising factorial. This follows by expanding $(1-z^2\langle v,v'\rangle^2)^{-n/2}$ in the spike strength $z$ via Gaussian Hermite moments. At $\theta=1$ use the finite coefficients by continuity, without assuming a square-integrable full likelihood. Given overlap size $H$, the sign sum has moment at most $(2m)^m H^m$. Hypergeometric factorial moments are bounded by $(s^2/d)^j$ at order $j$, so $\|H\|_m\le C(s^2/d+m)$ by Poisson moment comparison. Thus term $m$ is at most
\[
 [C(n+m)\theta^2(1/d+m/s^2)]^m.
\]
For $n\theta^2 D^2/\min(s^2,d)=o(1)$ the sum is $o(1)$. This excludes a mean shift comparable to the null standard deviation for any such polynomial. It says nothing directly about applying an arbitrary nonlinear decision rule. Label this evidence separately from the planted-clique claim.

### 2. Theorem 3(a)'s exponentially small delta extension is false (lines 277–278, 327–329)

The proof uses pure DP only. Exponential decay in dimension alone cannot work for unrestricted $\varepsilon$. Set $s=d$, constant allowed $\alpha$, $\theta=1$, $\delta=e^{-Cd}$ and $\varepsilon=\delta^2$. Choose $m=O(d/\alpha^2)$ rows uniformly without replacement from $n=\lceil m/\delta\rceil$ and run ordinary PCA on them. Expected squared loss is at most $\alpha^2$ for a large constant by the Gaussian covariance bound and eigengap one. Coupling the selected indices gives $(0,m/n)$-DP, since a changed row affects the answer only when sampled. This uses $O(d/\delta)$ rows at fixed accuracy against the claimed $\Omega(d/\delta^2)$. This counterexample concerns the second bullet read with its own stated hypothesis. It does not satisfy the first bullet's stronger condition.

Delete the parenthesis or supply a separate group-privacy argument. For a packing of size $M$, coupling at Hamming distance $h$ costs additive $\delta(e^{h\varepsilon}-1)/(e^\varepsilon-1)$. A sufficient condition is $\delta\le c\varepsilon/M$ for $h\varepsilon\le(\log M)/2$, with constants adjusted for small packings. If both bullets' hypotheses were intended jointly, say so and prove the implication.

### 3. Qualify matching claims and prior work

* Lines 28, 46–48 and 279. Tight estimation rates require $s\ge2$, the small-error range and an explicit delta condition. For $s=1$ the anchor identifies the direction exactly up to sign on success. There is no inverse-accuracy power cost. Theorem 2 itself remains a valid upper bound. The risk conversion in line 279 goes from the upper bound to expected loss. For the converse at constant failure, repeat on independent blocks and choose an output with a strict majority of neighbors within $2\alpha$ in projector distance. A good majority gives error at most $3\alpha$. With $O(\log(1/\alpha))$ blocks the failure is at most $\alpha^2$, so expected squared loss is at most $10\alpha^2$. Apply the lower bound at $\sqrt{10}\alpha$ within range and keep the logarithmic loss. Parallel composition preserves privacy. The upper conversion also changes both privacy logarithms.
* [Kumar–Pandey–Sarkar–Tian, Models 1–2, Problem 2, Theorems 3 and 7](https://arxiv.org/pdf/2606.21951) and the [COLT program](https://learningtheory.org/colt2026/program.html) support the main comparison. Each covariance row has at most $s$ nonzeros, $\sigma^2\asymp\lambda_1=1+\theta$, $\gamma=\theta/(1+\theta)$ and $\Delta=\alpha^2$. This gives the stated $\widetilde O(s^4/(\theta^2\alpha^2\varepsilon^3))$ and the exponential-time privacy term $\widetilde O(s^2/(\theta\alpha^2\varepsilon))$.
* Lines 61 and 279 misapply [KPST, Construction 2 and Theorem 6](https://arxiv.org/pdf/2606.21951). The covariance is an inverse-Wishart draw centered around a spike. Its other eigenvalues generally differ. Padding with independent coordinates leaves this defect. The lower bound transfers to a broader known-support model, not directly to this exact family. Their delta restriction is $\delta\le\varepsilon^2/d^2$. Compare also [Cai–Xia–Zha, §4.2](https://arxiv.org/pdf/2401.03820) for rank-one spiked lower bounds with restrictive delta. Correct the title of [2603.02607](https://arxiv.org/abs/2603.02607) at line 423.

## Proof checks

### Theorem 1 (lines 92–149)

**Valid detector, incorrect identification at $s=1$.** For $d=n=2$, $\theta=1$, $\beta=0.1$, take rows $\sqrt{2B}e_1,\sqrt{2B}e_2$. Neither clips radially. The best vertex gives $B/2$, while $M=I/2$ gives $B$. Maximizing a concave function over a simplex can favor an interior point. Lines 96–98, 111, 360 and 392 should define a separate vertex statistic for this branch or solve the LP. The vertex statistic needs no change to the sample bound.

* For fixed feasible $M$, one row contributes in $[0,B]$. Maximization preserves the $B/n$ bound. The deterministic approximation adds at most $2B/(10n)$ across neighbors. Laplace scale $1.2B/(n\varepsilon)$ suffices on every dataset. Use the convention that clipping zero returns zero.
* For $s\ge2$ the trace-slice ball is correct. To justify polynomial runtime directly, optimize the concave function on that slice with a separation oracle for PSD and entrywise norm. Its Frobenius Lipschitz constant is at most $R_0^2$, and the domain has outer radius at most two. Alternatively add $t_i\ge-2$ to bound the lifted program and center at $t_i=-1$, $M=I/d$, $A_{jk}=|M_{jk}|+1/(4d^2)$. This gives inverse-polynomial slack. Specify real arithmetic and ideal noise, or account for input length and private sampling in a bit model. Radial clipping alone cannot bound the cost of reading arbitrary real inputs.
* Under the null, the minimum of the operator and entrywise expectation bounds controls the excess. Whichever branch is cheaper also controls its linear Bernstein term since $\theta\le1$. At $d=1$ use $\mathbb E T\le1$ directly, since $\mathbb E|\hat\Sigma-1|$ does not vanish. McDiarmid adds $B\sqrt{\log(3/\beta)/(2n)}$, Laplace adds $1.2B\log(3/\beta)/(n\varepsilon)$, and the solver adds $B/(10n)$. All four fit $\theta/10$ each. There is no hidden $s^2\log(1/\beta)$.
* Under the spike, integrate $\Pr(Z^2>t)\le e^{-t/(2(1+\theta))}$ from $B$ to infinity. The loss is at most $\theta/8$. At $\theta=1$, $B=4\log32$ and $\log(e/\theta)=1$. The three remaining losses fit $3\theta/8$. Radial failure, Hoeffding and noise cost $5\beta/8$ jointly. For robustness reserve strict slack by increasing $C$ and retain the privacy and confidence terms if claiming the private result.
* For the pure confidence lower bound, couple each row maximally and apply joint convexity of KL to the output distributions. Group privacy bounds that KL by $n\varepsilon\,\mathrm{TV}(P_0,P_v)$. The binary decision requires $\Omega(\log(1/\beta))$. Ordinary data processing gives the other $\theta^{-2}$ term. The known-direction argument alone cannot supply the statistical $s$ term in Table 1. Cite or prove the unknown-direction detection lower bound separately.

### Theorem 2 and Corollary 2.1 (lines 157–236)

**Pass.** The schedule leaves some indices unused. Each changed index belongs to at most one batch. Conditional on the previous outputs, the changed batch has a fixed input direction. All future outputs are a randomized function of its private release and unchanged rows. This also holds if the changed batch is the anchor. The zCDP claim for later rounds is conditional on the anchor, not a stronger guarantee for changes to anchor rows.

Gumbel ranking implements sampling without replacement by sequential exponential mechanisms. The support costs $k\varepsilon_{\rm peel}^2/2=\varepsilon^2/(32\log(1/\delta))$ in zCDP. For each fixed support the value release costs the same or less. Conversion gives below $0.6\varepsilon$. The anchor uses pure DP. In the pure variant the scale is $8B_t k_t/(m_t\varepsilon)$ and the radial Gamma law is correct.

On the anchor event, two score errors of at most $\theta/(4s)$ suffice. In later batches use Bernstein on the raw products and intersect with no clipping. Never condition the raw Gaussian law on no clipping. Padding the support with zeros proves that the largest $k$ coordinates carry norm at least $\sqrt{k/s}$. Each swap loses at most $2\tau/(\theta\gamma)$ in magnitude. The Euclidean loss bound then follows without a flatness assumption. The ratio $\sqrt{k_t}/\gamma_t\le4\sqrt s$ controls both types of private noise. Statistical error needs $m_t\gtrsim s\log((T+2)d/\beta)/(\theta^2\gamma_t^2)$. The decaying share pays this cost and the uniform share pays the privacy cost. The correlation factor $15/28>1/2$ closes both branches. At $s=1$, line 219's $4^{-t}\ge2/s$ fails and $\log s=0$. Use $4^{-t}\ge1/s$ and $T=O(1+\log s)$. The existing $\alpha^{-1}$ absorbs the constant.

Reorient the target once more at refinement. Each missed index has a selected zero as witness. The missing mass and released-vector error sum to at most $\alpha/2$ after rescaling. Normalization doubles that bound at most. Failure is below $0.55\beta$. The displayed logarithms in line 176 suffice. Suppressing them yields
\[
 \widetilde O(s^2/\theta^2+s/(\theta^2\alpha^2)+s/(\theta\alpha\varepsilon)).
\]
Pure privacy replaces the last numerator by $s^{3/2}$ since $k_t\sqrt s/\gamma_t\le4s^{3/2}$. The $\sqrt s$ improvement concerns the baseline privacy term at constant accuracy. The statistical term can mask it. Linear selection gives near-linear runtime. Use a default output if any required batch would be empty.

### Corollary 2.2 (lines 240–264)

**Pass for fixed failure probability, uniformly in $0<\theta\le1$.** I checked the first round separately because its directional signal can be only order $\theta/\sqrt d$.

1. Lines 247–252. The two initial bad events cost at most $(1/12+1/16)\beta_0$. The lower bound on initial correlation has a constant depending on fixed $\beta_0$. The specified $R$ gives enough multiplications by $3/2$ to reach $1/3$, plus one step.
2. Lines 253–256. Clipping the row and the scalar separately bounds each vector by $R_{\rm row}B_{\rm sc}$ even on arbitrary inputs. Subtracting the fixed direction costs nothing. The replacement bound is twice this norm divided by $m$. Gaussian noise gives $\rho\le\varepsilon^2/(8\log(1/\delta))$ and converted privacy at most $(1/(8\ln2)+1/\sqrt2)\varepsilon<0.888\varepsilon$. Disjoint adaptive batches require no factor $R$ in privacy.
3. Lines 257–259. Write $L=\log(32Rn/\beta_0)$. Each row clips radially with probability at most $e^{-L}$ and its scalar clips with probability at most $2e^{-L}$. Since the dense quarter has at most $n/4$ rows, total clipping failure is at most $3\beta_0/(128R)$. Analyze raw errors conditional only on the past. For $z=X^\top w$, $q=w^\top\Sigma w$, $a=\Sigma w/q$, write $X=az+Y$. Then $Y$ is independent of $z$, $\|a\|\le2$, and $\operatorname{Cov}(Y)\preceq2I$. The raw error is
\[
 a(\textstyle\sum z_i^2/m-q)+m^{-1}\textstyle\sum z_iY_i.
\]
The first term follows from chi-square concentration. Conditional on the scalars the second is Gaussian with covariance at most $2\sum z_i^2 I/m^2$. For $m\gtrsim\log(R/\beta_0)$ this gives the stated total norm and directional bounds. Allocate $\beta_0/(32R)$ jointly to the statistical bounds by increasing constants. The two Gaussian noise bounds use at most $3\beta_0/(32R)$. The printed rounded sum $1/6+1/16+1/8$ exceeds $1/3$. Using the actual clipping bound above gives $1/6+3/128+1/8<1/3$.
4. Lines 260–262. Directional error is $\widetilde O(m^{-1/2}+\sqrt{d\log(1/\delta)}/(m\varepsilon))$. Total error has another factor $\sqrt d$. The claimed batch size makes these at most $\theta\gamma_{\min}/8$ and $\theta/4$ respectively. No inverse exponential enters. With absolute correlations the update is bounded below by $(7/8)x/(x+1/4)$. It grows by at least $3/2$ below $1/3$ and stays above $1/2$ thereafter.
5. Line 264. Only the cheaper warm start must succeed. The other must always return a unit vector. Conditional on both, the fresh scores have sensitivity $B_{\rm sel}/m_{\rm sel}$ each. Two errors of $\theta/16$ leave squared correlation at least $1/8$. The final independent batch tolerates starting correlation $1/\sqrt8$ by increasing constants. Reserve $\beta_0/3$ for refinement, $\beta_0/6$ for selection and at most $\beta_0/3$ for the needed candidate. Parallel composition applies again across all four parts. The sparse warm start's additive privacy term fits inside the common refinement cost. The claimed minimum follows. At $s=\Theta(d)$ line 242 need not give an asymptotic improvement.

### Theorem 3(a) score and pure packing (lines 290–329)

**The repaired score argument passes.** Orienting the estimate works even for negative inner product. It cannot be below $-1/2$ in this chart, so Euclidean distance is at most twice the sine loss. Projection is nonexpansive. The prior has information $\pi^2/\gamma^2$ and radius at most $1/2$ including $\alpha=1/(16\pi)$. The derivative is tangent to the sphere. Integration by parts subtracts at most $(s-1)/4$ and gives the stated $3(s-1)/4$.

Write $b=\theta/\sqrt{1+\theta}$. Condition on the parameter, data and estimator randomness for the fresh observation. It is independent of the data **given the parameter**, not independent of the parameter as line 305 says. Then $A'_i=b\|w\|Y_1Y_2$ with independent standard normals. Its second moment is at most $8b^2\alpha^2$. The two signed DP comparisons follow by fixing both rows and applying privacy to the same output event, then integrating and using exchangeability. Line 310 includes both residual tails. The fresh clipped mean is actually zero by symmetry.

The deterministic norm bound permits $T=2\sqrt2 b\log(1/\delta)$ without $\alpha$. The chi-square tail gives $\delta^2$ and DP transfers it to at most $5\delta$. For the in-sample score, bound the adaptive direction pointwise by $\sqrt2\|P_{V_\perp}X_i\|$. The projection and spike component are conditionally independent, giving $2b^2(s-1)$ for the second-moment upper bound even for $\theta>1$. The four contributions are bounded by
\[
 b[5\varepsilon\alpha+4\sqrt2\,\delta\log(1/\delta)+2\sqrt2\,\alpha\delta+\sqrt{10s\delta}].
\]
The first bullet's hypothesis suffices. For $\delta=0$ take the limit or use the separate pure argument.

The Gaussian KL and Pinsker constants are correct. To make the packing explicit, attach a common first coordinate $\sqrt{1-64\alpha^2}$ to $8\alpha$ times a constant-distance packing of signed $(s-1)$-sparse unit vectors in $d-1$ dimensions. Use support codes for sparse supports and sign codes when $s$ is comparable to $d$. Euclidean separation at least $1/2$ before scaling gives sine separation greater than $3\alpha$ afterwards. Markov and nearest decoding give constant success. KL Fano and pure group privacy give the two terms. Use a two-point argument for bounded packing entropy. The extension to approximate privacy still needs the correction above.

### Theorem 3(b) (lines 280–284, 333–350)

**Pass.** A per-support quarter-net controls the null restricted quadratic supremum using absolute values. For concrete exponential-time detection one can maximize the capped statistic over a fixed finer constant net, avoiding exact continuous optimization. A nearby direction retains at least $15/16$ of the spike, leaving slack with slightly smaller concentration errors.

For estimation, projective sine distance is a metric on lines. The net size bound holds. Every candidate has a distant opponent since $s\ge2$. Restrict the maximum in line 345 to eligible pairs. The product identity and mean are correct. Independence of the two factors is unnecessary. The integrated tail is $\theta\alpha/32$, and Cauchy–Schwarz gives second moment at most 12. Bernstein plus the pair union bound fits the displayed sample size. The minimum preserves sensitivity $2B/n$. The good score is at least $\theta\alpha/16$ and bad scores are at most $-3\theta\alpha/8$. The mechanism loses at most $\theta\alpha/4$ at the specified constant. State the proof's accuracy range explicitly or run it at a smaller fixed tolerance for larger targets.

### Frontier A (lines 372–379)

**Correct comparison of the two displayed rates at constant accuracy.** Put $r=\varepsilon/\theta$. After multiplying by $\theta^2$ the ratio is
\[
 \frac{\min(s^2,d+d/r)+s/r}{d+s/r}.
\]
For $\sqrt d\ll s\ll d$ it diverges exactly when $sr\to\infty$ and $r\to0$, ignoring logs. The exact switch is $d/(s^2-d)$, asymptotic to $d/s^2$. Both branches and the examples $d^{1/5}$ and $d^{1/3}$ check out. Near either sparsity endpoint the ratio can stay bounded. Slowly diverging ratios may disappear within hidden logs. With varying accuracy the common terms become $s/\alpha^2+s/(\alpha r)$ and can erase the gap. Call this the gap between the presented bounds, conditional on the computational benchmark. The calculation cannot establish that every point remains open in the literature.

## Reproduction and independent stress test

I ran the requested command in the problem directory.

~~~sh
uv run --with numpy --with scipy python3 verify.py
~~~

Exit code 0, all assertions passed, no warnings. I reproduced the reported bias ratio 0.2466, zero detection errors in 40 trials, the five shape checks, the dense ratios 6498.7–7645.0 and tournament loss 0.0554. Section 7 and the revision notes overstate what this demonstrates.

* **Tests 1b–c.** The smoothed solver has no certificate of objective accuracy. I ran the following independent check using its default settings. Here $\theta=1$, $\beta=0.1$, $d=s=2$ and radial clipping changes nothing. $I/2$ achieves $B$ on every row, proving optimality.

~~~python
import math, numpy as np
from verify import solve_truncated_sdp
B = 4 * math.log(32)
X = np.repeat(np.eye(2) * math.sqrt(2*B), [4000, 1000], axis=0)
value, _ = solve_truncated_sdp(X, 2, B)
print(B - value, B / (10*len(X)))
~~~

I obtained 0.00241626 versus 0.000277259 allowed, a factor of 8.71. This invalidates the solver guarantee for the code. It does not show an actual privacy violation or invalidate the ideal algorithm. Test 1b at $s=1$ checks the vertex rule only.

* **Tests 2c–e.** Test 2c uses actual rows. Lines 538 and 600 simulate independent diagonal chi-squares, missing covariance $2\theta^2v_j^2v_k^2/m$ between distinct raw diagonal estimates. Lines 546 and 663 use the unclipped power statistic. Test 2e runs only the dense candidate, with the whole supplied budget. It omits clipping, selection and final refinement. Line 607 reports oracle mass on the selected support, while GSPPM reports an estimated direction. The comparison does not show an end-to-end crossover. GSPPM never used fewer samples in the reported grid. At $s=256$ on flat spikes the approximate-DP numbers were 7.43 billion versus 4.82 billion. A fitted slope from four noisy searches is descriptive only.
* **Tests 3b–f.** Test 3b estimates the expectation of a pointwise upper bound. Test 3e checks KL at lines 819–821, not TV. Its old-tail calculation shows a loose bound, not a measured DP failure. Test 3f checks an algebraic upper-bound expression rather than integrating the actual bias. The eight angles per plane at lines 871–880 give covering radius $\sin(\pi/16)\approx0.195$, above $\alpha/8=0.03125$. Even the best candidate for this truth misses the required radius. Use at least 51 equally spaced angles over $[0,\pi)$ and deduplicate axes. Tests 3c and 4 are numerical examples, not hardness proofs.

Finally, Table 1's non-PCA rows should not be called verified on this evidence. For example, line 69's zero-centered clipping cannot handle unrestricted Gaussian means. A coordinate whose mean tends to infinity saturates. Pure DP uniform fixed-error estimation over an unbounded mean space is impossible at fixed sample size by group privacy and infinitely many disjoint success balls. State a radius or localization hypothesis. I did not perform a separate literature survey of the regression and mean rows.

**Recommendation.** Retain the new algorithms and proofs. Narrow the hardness theorem, remove or repair the approximate packing extension, correct the prior-work transfer and describe the simulations as checks. These changes preserve the main upper bounds.
