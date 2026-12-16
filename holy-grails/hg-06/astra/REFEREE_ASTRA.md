# Referee report on Holy Grail 6, Astra submission

**BREAKTHROUGH CONFIRMED (ACCEPT)** · 16 December 2026

**The near-linear sample claim survives.** I found no fatal counterexample or missing mathematical lemma in the stated central, approximate-DP theorem. The key contribution is a one-sided certificate for a nonlinear fit with a moving ridge penalty. It controls both the incoming and outgoing rows under fixed-size replacement adjacency. The proof of the noise comparison uses a nuclear norm bound on the relative precision change. Both points matter. I can make the gate attain its full claimed sensitivity, change the precision in 64 independent directions with one replacement, and destroy privacy in two ablations. None breaks the submitted mechanism.

This verdict concerns the regular GLM question in [Problem 32, §1.4 and L305](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-open-problems-batch2/prob-32/SOLUTION.md:305). It covers prediction-norm parameter recovery with high probability, hence small population excess on the same event. It does **not** establish unconditional expected risk, singular-population utility, pure privacy, computational practicality, or universal priority. The result appears new in the literature I could check through **16 December 2026**.

I read all 283 lines of [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-06/astra/SOLUTION.md) and 377 lines of [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-06/astra/verify.py). L numbers below refer to the former unless specified. The two files were left untouched. Reproduction details and hashes appear at the end.

## 1. Worst-case privacy audit

Throughout, hold the public inputs fixed. The public failure branch is harmless. Otherwise (1) implies $k\ell\le1/4096$, $\ell\le\varepsilon/(16384D)$ and $k<n$. The following arguments use no distributional property of a row.

### The unstable statistic is never tested directly (L67–120)

I tried rank loss, a huge new direction, an exact threshold tie and a cascade in which many old rows leave together. An unfiltered test of maximum leverage would fail. Here any feasible full-rank subset survives every peeling step by inverse monotonicity. Hence the final set is maximal by inclusion and contains every other feasible set. Peeling to rank failure means no such subset existed. Equality is retained.

For a replacement at $p$, deleting the old row from a feasible set costs at most $t_jG_{S_j}$. Since $t_j<1$, even its removal leaves full rank. The survivors qualify at $t_j/(1-t_j)=t_{j+1}$ regardless of the incoming row, which can be ignored in the feasibility witness. Thus $S_j\setminus\{p\}\subseteq S'_{j+1}$. A minimizing $j$ for $q<k$ has $j\le k-1$. The shift costs one and the missing row costs one. Reversal gives $|\Delta q|\le2$, including the capped case. An actually singular dataset and its neighbor cannot give a high pass probability. In fact if the common rows have deficient rank, any full-rank subset would require the unique completing row, whose leverage is one.

When both $q<k$, the core $S_k$ misses fewer than $k$ indices. Relative to $G_{S_{2k}}$, their total contribution is at most $k\ell/4$. Thus every retained atom has own leverage at most $(\ell/4)/(1-k\ell/4)<\ell/2$. For a common index the shifted inclusions telescope to
\[
  w_i-w_i'\le (1_{S'_{2k}}(i)-1_{S'_k}(i))/k.
\]
Summing positive losses costs at most one, with the same bound in reverse. Counting the two versions of $p$ separately costs at most two more. In particular this counts a label-only change correctly.

Bounding positive and negative Gram changes first in their own metrics gives $G'\succeq(1-2\ell)G$ and $G\succeq(1-2\ell)G'$. Only **after** this step do we charge incoming rows to $G$. On the union each leverage in either metric is at most $\ell$. Thus
\[
 \big\|G^{-1/2}(G'-G)G^{-1/2}\big\|_*
 \le\sum_i|w_i-w_i'|\,\|G^{-1/2}x_i\|^2\le4\ell .
\]
This handles unrestricted rank of the change and implies the Frobenius bound. At fixed $v$ exactly the same accounting works with multipliers $m(x_i^\top v)\in[0,1]$. Changing the numerator costs $4\ell$ and changing the denominator costs another $4\ell$ because $W'\preceq G'$. No eigengap or stability of a minimizing direction is needed.

### The make-or-break step is the incoming ridge term (L122–145)

A clipped label alone does not bound $x_{\rm new}^\top b/n$. The fit can be huge on adversarial datasets. Orient from the side with $\bar h>1/6$. The solver and eigenvalue errors cost at most $\ell+4\sqrt\ell/n^2\le5\ell$, so $h(b)\ge1/8$. Using **the fitted vector itself** in the Rayleigh inequality gives
\[
 \|b\|_G^2/8\le b^\top W(b)b\le n(B+1)^2 .
\]
Every union atom now obeys $|x_i^\top b|/n\le\sqrt{8\ell}(B+1)/\sqrt n\le M$. The changing ridge is exactly another weighted row score. Including it gives $\|\nabla F'(b)\|_{G^{-1}}\le4(2M+M)\sqrt\ell$.

In the radius $1/(4\sqrt\ell)$ ball around $b$, each *neighboring* predictor with positive mask at $b$ stays in $[-B-3/4,B+3/4]$. The public cap preserves the scalar secant bound there. The other rows contribute nonnegatively. Consequently the neighbor has strong monotonicity at least $\mu W'(b)\succeq(\mu/16)G$ throughout the ball. Since $192M\ell/\mu<1/4$, its radial gradient is strictly outward at the boundary. Convexity forces $b'$ inside. There is no assumption that the neighbor already passes.

The exact displacement is at most $192M\sqrt\ell/\mu$ in $G$ norm. Metric transfer adds at most $3n^{-2}$ for both approximate solves. For the certificates the bound is
\[
  2(5\ell)+4\sqrt\ell\,(192M\sqrt\ell/\mu)+8\ell
      \le786M\ell/\mu<1024M\ell/\mu .
\]
This works even if the two approximate answers make adversarially opposite errors. Taking a positive part, rescaling and taking the minimum with $s_1$ preserves the asserted unit sensitivity. If both certificates are low, both scores vanish. If a design fails, the other score is at most one by the design cap alone. This is a computable lower certificate for safety. There is no hidden search for exact Hamming distance to an unsafe database.

### Gate, failure atom and anisotropic Gaussian (L147–155)

For two positive scores the pass and fail probabilities separately obey the $e^{\varepsilon/2}$ ratio. If one score is zero the other passes with probability at most $e^{-D}/2\le\delta/32$. The deterministic rejection at zero precludes a global pure-DP test, and the proof correctly pays for this branch.

The released covariance is $\tau^2G^{-1}$. It uses the filtered **design**, with no curvature matrix in the noise. Under the first distribution the log density ratio is
\[
 -\tfrac12\log\det(I+E)+\tfrac12 Z^\top EZ+Z^\top(I+E)u+
 \tfrac12u^\top(I+E)u,
 \quad E=G^{-1/2}G'G^{-1/2}-I,\quad
 u=G^{1/2}(\bar b-\bar b')/\tau .
\]
I checked the determinant sign, the direction of the precision ratio and the cross term. In an eigenbasis $|Z^\top EZ|/\|E\|_*$ is dominated by a convex combination of squared standard normals when $E\ne0$. Its mgf at $1/4$ is at most $\sqrt2$ by Jensen. This avoids a union bound over $d$ and an operator-norm-only estimate. With $\|u\|\le\varepsilon/(32\sqrt D)$, the four contributions in absolute value total at most
\[
 (4+8D)\ell+\varepsilon/8+\varepsilon^2/(1024D)<\varepsilon/2
\]
outside mass $\sqrt2e^{-D}+2e^{-2D}<\delta/4$. Reverse the pair and repeat in the other metric. Multiplying the conditional event inequality by the first pass probability only decreases its additive error. The failure atom uses the binary ratio separately. This establishes the claimed ideal slack.

## 2. Independent attack and controls

I wrote and ran [astra42ff_attack.py](/tmp/astra42ff_attack.py) with [captured output](/tmp/astra42ff_attack.log). It imports no submission code. The seeded search mutates common multiplicities, two threshold groups, near-saturation mass, target mask level, and the features and labels of the two versions of one row. It hill-climbs weight movement, relative nuclear norm, gate movement, certificate movement, center movement and a Gaussian privacy-loss bound in separate runs. Integer Gram determinants implement 2D peeling. A separate 52-digit decimal Newton solve evaluates the clipped-label logistic optimum, with both signs of the allowed center and certificate errors also probed. Newton is an audit tool here. No Newton transcript is released.

The 2D run uses $n=2^{44}$ compressed rows, $K=M=\varepsilon=1$, $\delta=2^{-20}$, $\beta=1/4$, $\Gamma=\mu=0.1$, $B=0.5$, $k=130$ and $\ell=4.2200554\cdot10^{-10}$. These pass (1). Zero rows fill unused slots. The search made **7,280 pair evaluations**, including revisits. In 6,615 both designs qualified, 5,777 moved shared weights, and 665 had a design failure. For 224 evaluations I also tested the exact filter under a shear of size $2^{60}$. Among the three fit/error scenarios per qualifying pair, 1,087 had exactly one zero score.

| Quantity | Largest observed value | Claimed ceiling |
|---|---:|---:|
| Absolute change in $q$ | 2 | 2 |
| Absolute change in $s$ | 1 | 1 |
| Total union weight movement | 2.99231 | 4 |
| Nuclear change divided by $4\ell$ | 0.093510 | 1 |
| Frobenius change divided by $4\ell$ | 0.068644 | 1 |
| Certificate change divided by $1024M\ell/\mu$ when one side passes the certificate | 0.000835084 | 1 |
| Center movement divided by $200M\sqrt\ell/\mu$ from a positive side | 0.0112595 | 1 |
| Binary privacy loss divided by $\varepsilon/2$ on positive pairs | 1 | 1 |
| Gaussian loss upper bound on $\|Z\|\le8$, divided by $\varepsilon/2$ | 0.00114917 | 1 |
| Pass probability at a zero boundary divided by $\delta/32$ | 0.000633362 | 1 |

The last Gaussian check bounds all directions in the 2D ball using the actual determinant, operator norm and displacement. Its complement has mass $e^{-32}$. Table entries are rounded. The search probes specific error directions and does not enumerate all malicious datasets or implement the bit sampler. The analytical bounds above carry the universal guarantee.

**Tight gate example.** Put $A=\lceil8/\ell\rceil$. Use $A-j$ unit rows on the first axis, $A+200$ on the second, zero filler and zero responses. Replace one first-axis row by a massive outlier, which peels. The minimum feasible index rises by one and the missing count rises by one. For $j=0$ the scores go from 65 to 64. For $j=128$ they go from 1 to 0. The latter pair would invalidate a pure ratio across forced rejection. The approximate-DP budget covers it.

**Full-rank covariance attack.** In dimension 64 use $n=2^{46}$, $a=8/\ell$, $m=\lceil a\rceil+300$, $m$ unit rows per axis and one marked row per axis with squared length $c=(m+1/128)/(a-k-1)$. Replace $(1/8,\ldots,1/8)$ by zero. The marked rows all cross the threshold together at $k$ versus $k+1$. The two averaged Grams are $(m+c)I+pp^\top$ and $(m+c-c/k)I$. Exact rational leverage comparisons give $q=q'=64$, and zero labels give $s=s'=33$. The relative change from the second Gram has rank 64. Its nuclear, Frobenius and operator norms divided by $\ell$ are 0.18654, 0.12619 and 0.12596. The rank-one shortcut would be false.

**Ablations actually fail.** With an unfiltered Gram, a single huge coordinate can shrink a marginal standard deviation by $10^6$ with the center held at zero. The interval of radius $0.001$ old standard deviations gives conditional probability difference $P(E)-eQ(E)>0.9978$ in the narrow-to-wide orientation. Without the curvature gate, on an otherwise safe axis with $A$ identical positive logistic labels versus one flip, the center moves about **75,997 noise standard deviations**. Both fitted masks are zero. With the submitted gate both reject.

## 3. Utility, dimension and computation

**Model match (L25–61).** The reference problem assumes fixed whitened tail constant, bounded prediction-norm signal, globally bounded upper slope, conditional sub-Gaussian residuals and a positive lower slope only on a central window enlarged by one. The submission's centering and division by a public $A$ preserve the predictor and supply precisely these normalized hypotheses. A bounded global mean function is unnecessary. For centered logistic regression the entire response and link fit inside $M=1$ once $(B+1)/\sqrt n\le1$. A valid lower slope is $e^{-(B+1)}/4$. The constants can deteriorate exponentially with signal size. This is a fixed-regularity result. If the public window, cap or lower slope is chosen from the private data without protection the proof does not apply.

**Uniform curvature (L159–180).** I checked the net and subset arguments because the optimizer is selected after seeing the sample.

* Tail integration gives $\mathbb E(u^\top z)^4\le16K^4$. Cauchy–Schwarz and the tail assumption on the true logit lose at most $1/4$ of any directional second moment. For the full and restricted empirical matrices, the centered moment series gives $64K^4\lambda^2$ as a log-mgf bound at the stated $\lambda$. At deviation $1/8$ the exponent is $-n/(16384K^4)$. A $1/4$-net costs a factor two in deviation, yielding (7).
* For any set of at most $q_0n$ rows the fixed-direction exponential bound at $1/(4K^2)$ and subset entropy leave exponent at most $-n/(128K^2)$ before the net. This is uniform even over subsets defined by the fitted predictor. The full row maximum gives leverage at most $32K^2U/(3n)<\ell/8$. No weights change on the good event.
* For every $v$ within $r_0$ in prediction norm, at most $20nr_0^2\le q_0n$ rows move more than $1/4$ in predictor. Thus the retained masked Gram dominates $(1/2-1/8)n\Sigma$ and $h(v)\ge3/10$. The same rows have slope at least $\mu$ on the whole segment. The conditional gradient bound uses the **unclipped** noise before intersecting with the response event. No conditioning on that event is needed. The ridge bias is at most $5\Gamma/(4n)$, below $2\Gamma/n$.
* The radial derivative forces the minimizer inside, with error at most $8a/(3\mu)$. The certificate is at least $7/24$ after tolerance, so the score reaches $k/2$. Laplace failure is at most $e^{-H}/2$. On (7), the noise has prediction error at most $8\tau\sqrt{V/n}$ on the stated Gaussian event. The union budget leaves room for simulation error. The excess bound follows from the upper slope and conditional centering for a fresh observation.

**No missing power of $d$.** The release standard deviation in the design metric is proportional to $M\sqrt{UD/n}/(\mu\varepsilon)$ for fixed $K$. Converting this to prediction error costs $\sqrt{V/n}$, yielding $\sqrt{UVD}/(n\varepsilon)$ times model factors and $M$. The public filter condition costs $524288 K^2 U kM/\mu$ samples, with $k$ linear in $1/\varepsilon$. For fixed regularity, $M=O(\sqrt J)$ suffices. Substituting the proposed $L^3$ sample choice absorbs $\log n$. No $d^{3/2}$, $d^2$, inverse minimum eigenvalue, Euclidean parameter radius or $\log\kappa$ appears in the sample argument. As usual, choosing $\delta$ or $\beta$ exponentially small in $d$ can itself introduce powers of $d$ through the displayed logs.

**Ill-conditioning versus singularity.** The proof in whitened coordinates is uniform over all SPD second moments. The solver update, masks and unrounded noise laws transform by congruence and inverse transpose. As a check I evaluated a fixed pass-branch noise vector on a balanced two-axis logistic example at $\kappa=1,2^{100},2^{1000},2^{10000}$. All prediction errors were $3.2288288329\cdot10^{-6}$, although the second coefficient grows as $\sqrt\kappa$. This is a deterministic rescaling check, not a population simulation. At exact singularity the mechanism always fails on that support. This is outside the hypothesis $\Sigma\succ0$. A claim including singular support would be false for this code.

**Optimization and bit model (L182–203).** No sensitivity lemma is needed for intermediate updates because they remain internal. In $G^{1/2}$ coordinates every secant matrix lies between $I/n$ and $(1+1/n)I$. The half-step has contraction at most $1-1/(2n)$. The initial error after $T$ contractions is at most $2Mn^{3/2}/(4Mn^4)=1/(2n^{5/2})$. The accumulated step error is at most $2n/(4n^3)=1/(2n^2)$. Even on hostile input this meets the tolerance. The clipped scalar errors and coordinate rounding each contribute at most $\sqrt n/(16n^4)$ per update. Testing generalized eigenvalues by rational PSD decisions avoids subtracting ill-conditioned floating-point eigenvalues.

I checked the proposed simulation separately. The public stochastic rounding mesh is essential. A discrete law cannot approximate a continuous Gaussian in TV. Here the reference is **already rounded**. For the finite sampler, charge $\rho/4$ for the gate, $\rho/8$ for tails, $\rho/16$ for all inverse-CDF disagreements, $\rho/16$ for displacing the inputs to stochastic rounding and $\rho/8$ for dyadic rounding coins. This totals $5\rho/8<\rho$. The CDF union bound can count all thresholds even though a run visits only logarithmically many. The precision cost is logarithmic in the grid cardinality. Exact rational determinants, factor bounds and bisection need polynomial bit lengths. The TV transfer adds $(1+e^\varepsilon)\rho$ to the ideal $\delta/4$. The internal grid may depend on the input because every law is compared to the same public postprocessing of the ideal mechanism.

The exact-real claim assumes ideal draws and link evaluation. The Turing claim is for encoded data, a public encoding magnitude bound of polynomial bit length and an efficient precision oracle. It includes rational logistic inputs. It does not justify naively quantizing an arbitrary continuous ill-conditioned design, or a bit runtime uniform in the size of the input numbers. This distinction is already acknowledged in §6 and should be visible in the abstract. A public encoding bound sets output precision, with no sample penalty. Naive double precision would be especially unsafe at the peeling boundary.

**Practical objection.** Even dropping $2\Gamma/n$, the second check demands $n\ge V(32/(\mu r_0))^2$. For the 2D parameters above this is **2,348,810,240,000**. At the attack size the prescribed finite solver uses **6,262,818,231,812,096** full-gradient steps. These numbers do not invalidate polynomial time. They rule out treating the submission as usable DP software.

## 4. Independent lower-bound checks

**Row replacement and logistic regression (L205–226).** Condition on the parameter and both datasets while using the original row in both statistics. Integrating forward DP for the positive part and reverse DP for the negative part gives (8) after averaging. The replacement statistic is centered only after averaging, which suffices. Rotation of the spherical prior differentiates the density, leaving the estimator kernel fixed. The skew sums give $-(d-1)v$ and $I-vv^\top$. With $R=4\alpha\le1$, projection gives mean alignment at least $5/16$. The independent replacement score has first absolute moment at most $R$ and the pointwise envelope averages at most $R\sqrt d$. The unprivatized expected sum is at most $R\sqrt{nd}$. Both displayed bounds follow. The retained Gaussian second moment in the excess-risk argument is at least $1-2\sqrt{6e^{-8}}>1/2$ uniformly in direction. Local integration and convexity extend this to the stated truncated quadratic. This matches the main rate at constant success and $\delta\le\varepsilon/\sqrt d$, for sufficiently small error.

**Fixed-factor preconditioning (L228–266).** I specifically tried to exploit the unspecified overall scale and a nonsymmetric $T$. If $\lambda I\preceq T\Sigma_PT^\top\preceq C\lambda I$, then for $M=T^{-1}T^{-\top}$ one has $\Sigma_P/(C\lambda)\preceq M\preceq\Sigma_P/\lambda$. Thus the scale cancels in the top-space reduction. With $s=16C$, min–max gives $M\succeq asQ$. The compression to $P^\perp$ has rank at most $r$ for the compressed **projector** and eigenvalues at most $C/s$. This yields $\operatorname{tr}(PQ)\ge15r/16$ without estimating $a$ or needing a gap among the top $r$ eigenvalues.

For the uniform random rank-$r$ prior, $\sum_A[A,[A,P]]=-2dP+2rI$. Each cross rotation gives twice the corresponding projector entry times the signed Gaussian score; the factor two cancels the generator's two. In the block basis the identity becomes
\[
 d\,\mathbb E[\operatorname{tr}(PQ)-r^2/d]
   =g\sum_i\mathbb E[z_{0i}^\top Q_{01}z_{1i}]\ge dr/5 .
\]
The lower alignment uses $45/64-1/2=13/64>1/5$. Under replacement the two Gaussian blocks are independent of $Q'$ given $P$, so the score's second moment is at most $g^2r$. The envelope costs $g\sqrt{dr}$. In (8) this gives exactly $d\sqrt r/[10g(\varepsilon+\delta\sqrt d)]$. For the sampling term the Frobenius pairing gives $g\sqrt r\sqrt{nr(d-r)}$, implying the claimed weaker $d/(25g^2)$. For pure DP the rotated mgf bound integrates to $\log\mathbb E e^{tX}\le rt^2/d$. Substituting $u=7r/16$ into the tail exponent gives $49dr/1024$. Group privacy to one fixed dataset proves (10).

Taking $r=\lfloor d/2\rfloor$ yields the asserted $\Omega_C(d^{3/2}/\varepsilon)$ for small $\delta$ and $\Omega_C(d^2/\varepsilon)$ for pure DP, even at input condition number $16C$. For relative error $\alpha\le1/16$, the alternate spike has gap $16\alpha$, perturbation at most $2\alpha$, and leakage norm at most $2/14$. This reduction also checks out. These statements concern an invertible, released full-space preconditioner. They put no restriction on internally applying a private-data-dependent metric to a single noisy vector.

**Range (L268–282).** The packing radius and the induced angular error give disjoint success events. Iterated approximate privacy contributes $\delta(e^{n\varepsilon}-1)/(e^\varepsilon-1)$, consistent with the necessary sample floor for uniform success. In one dimension the dyadic intervals are disjoint. There is no contradiction between the approximate upper bound and the pure range obstruction.

## 5. Priority and literature

I searched arXiv full-text results, general web results and conference proceedings for private GLMs, unbounded logistic regression, affine invariance, down-sensitivity, adaptive curvature, leverage filtering and spiked covariance through the review date. The filter, PTR architecture, data-dependent Gaussian output and score method all have substantial prior art. A claim to have originated any of those ideas would be untenable.

| Source | What it establishes and why it matters |
|---|---|
| [Brown, Hopkins & Smith, v3, Thms. 3–4, 8, 43](https://arxiv.org/pdf/2301.12250) | Fast covariance-aware mean estimation and stable filtering. Relative spectral covariance has a $d^{3/2}$ privacy term, Frobenius a $d^2$ term. Much of §4.1 is inherited. |
| [Brown, Hayase, Hopkins, Kong, Liu, Oh, Perdomo & Smith, Thms. 5 and 9](https://arxiv.org/pdf/2404.15409) | Closest algorithmic ancestor. Stable leverage filtering, residual control and anisotropic perturbation for least squares. Theorem 5 also has $d\log^2(1/\delta)/\varepsilon^2$ overhead. This paper does not prove the nonlinear result. The author list in the review prompt is incorrect. |
| [Liu, Kong & Oh, HPTR, Thm. 3 and §4](https://arxiv.org/pdf/2111.06578) | Near-linear statistical guarantee for sub-Gaussian linear regression using resilience and HPTR. No polynomial-time solution here for the nonlinear fit. This citation belongs in §1. |
| [Rubinstein, Ge & Hopkins, COLT 2026, Thms. 4 and 30](https://proceedings.mlr.press/v336/rubinstein26a.html) | Important omission. STAR addresses the extra inverse-privacy overhead in Gaussian linear regression. The general subsample-test-aggregate theorem requires a suitable stable test, learner and aggregation analysis. Its Gaussian linear application supplies no direct nonlinear fit guarantee. |
| [Anderson, Bakshi, Majid & Tiegel, Thm. 1.4 and Remark 1.5](https://arxiv.org/pdf/2503.24321) | Robust Gaussian-design least squares, with a displayed $d^2/\alpha^2$ term. The SQ discussion uses robustness or very high confidence and, under approximate DP, very small $\delta$. It does not impose that cost at ordinary confidence in this theorem. |
| [Cai, Wang & Zhang, §3.1, D1–D2 and G1–G2](https://arxiv.org/pdf/2011.03900) | Near-optimal private GLM rates and score attacks already exist. Their low-dimensional analysis requires bounded row norm and bounded covariance spectrum, with a bounded mean function. |
| [Milionis et al., Informal Thm. 2](https://arxiv.org/pdf/2202.11199) | Binary regression with Gaussian covariates, recovery up to a multiplicative factor, and a $d^{3/2}$ privacy term. Both scale recovery and general design matter here. |
| [Asi, Duchi & Talwar, §§2–3](https://arxiv.org/pdf/2503.17252) | Private stability certificates for individual functionals, including quasi-self-concordant logistic examples. Strong conceptual precedent for local curvature analysis. Repeating a scalar release for all coordinates at a common privacy budget does not automatically give this rate or geometry. |
| [Chen et al., v2, §§1–2 and 6](https://arxiv.org/pdf/2502.13115) and [Cao, Bi & Zhang](https://arxiv.org/abs/2602.22282) | Ill-conditioned linear regression and bounded generalized-linear bandit models in the former. The latter uses public second moments to transform GLM data. Neither supplies the unknown-design theorem here. |
| [Shen, Tong & Wang, v3, Thm. 1 and §4](https://arxiv.org/pdf/2605.03264), [Redberg, Zhu & Wang](https://arxiv.org/abs/2301.00301), [Shenfeld, Tsfadia & Ligett](https://arxiv.org/abs/2610.40654) | Efficient safety scores, generalized PTR and private filtering are established approaches. In particular Shen et al.'s OLS Assumption 2 specifies a well-conditioned Gaussian design. The safety-score abstraction alone does not furnish the moving-ridge or changing-metric proof. |
| [Roth & Avella Medina, Assumptions 4.8–4.9, Lemma 4.10](https://arxiv.org/pdf/2611.26515) | Recent noisy-SGD GLM guarantees use a compact domain, bounded features and a covariance lower bound. Their error contains explicit Euclidean geometry factors. |
| [Narayanan, Thm. 4.1](https://arxiv.org/pdf/2310.06289), [Portella & Harvey](https://arxiv.org/abs/2404.17714) | The Gaussian covariance difficulty and small-relative-error dimension exponent are established. Narayanan restricts the relative error to a sufficiently small constant or below. A condition guarantee up to arbitrary fixed factor and unknown scaling needs an additional argument. |
| [Cai, Xia & Zha, §4.2](https://arxiv.org/pdf/2401.03820), [Düngler & Sanyal, Thm. 8](https://arxiv.org/pdf/2611.12419), [d'Orsi, Novikov & McKelvie](https://arxiv.org/abs/2612.11336) | Spiked projector rates already appear in the first work with restrictive $\delta$ in its lower bound. The second explicitly cites that result. The December paper treats pure-DP empirical covariance in Schatten norms. The submitted direct overlap proof has value for its success criterion, explicit $\delta$ and unknown-scale reduction. |

**Novelty judgment.** The plausible new result is the combination of full prediction-norm coefficient recovery, arbitrary unknown SPD second moment, sub-Gaussian whitened features, only a local lower slope and near-linear sample complexity in polynomial time. The key device is the masked design measured against the stable Gram, simultaneously proving local curvature and limiting the ridge score on an incoming row. I found no earlier theorem with all these properties. This is a positive priority assessment subject to indexing and search limitations, not proof that no independent or unpublished result exists.

## 6. Reproduction and publication advice

I ran both commands with assertions enabled in the submission directory.

~~~sh
python3 -B verify.py
python3 /tmp/astra42ff_attack.py
~~~

The supplied suite passed, including 4,200 small filter pairs (1,828 jointly safe), a 137-row cascade, scalar threshold checks, nonorthogonal ridge updates, logistic roots and projector identities. Its L55–112 test the filter mostly in one dimension. L171–241 exercise special logistic designs and scalar Gaussian bounds. L264–349 check useful algebra and small ridge problems. The suite does not implement the full mechanism, test the general precision sampler or prove DP. My attack script also omits a full sampler. The negative controls concern modified mechanisms.

| File | SHA-256 before and after review |
|---|---|
| [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-06/astra/SOLUTION.md) | 3388f80ecd4c72359dd8907633c91a58e8b189f2cfb9c93a236c749911afc219 |
| [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-06/astra/verify.py) | 1b8fd6fe3524e3f8123a4587c4cc3f6b41a40976a208930b0bfe34d82ff1684b |

The [independent script](/tmp/astra42ff_attack.py) has SHA-256 3b2a0ee8d36f98cfea347cb505fa581338f2da5b3c9e8ad7e35b907f51e15455. The [run log](/tmp/astra42ff_attack.log) and script are temporary artifacts. The report records the substantive examples so the conclusions remain inspectable if those files expire.

I recommend adding the missing closest references, especially STAR, HPTR and the individual-parameter certificates. Put the efficient-link and encoding qualifications in the theorem summary. Include the tight zero-score transition and a full-rank covariance example in the regression suite. None of these editorial or testing requests requires changing the estimator, privacy budget or sample rate.

**Final decision — ACCEPT for the stated approximate-DP regular GLM problem.** The proof survives arbitrary one-row replacements, and the proposed full-covariance route is separately ruled out in the stated privacy regimes.
