# Private GLMs without releasing the design

Research note, 16 December 2026. Central DP, replacement of one full row, fixed public sample size.

**Verdict.** I get a positive result for branch A, the design-adaptive GLM question in Problem 32, §1.4. For fixed regularity constants, arbitrary positive definite unknown design second moment $\Sigma$, and sub-Gaussian whitened features, the polynomial-time estimator below attains
\[
 \|\widehat\theta-\theta_*\|_\Sigma\le\alpha,\qquad
 n=\widetilde O\left(\frac d{\alpha^2}+\frac d{\alpha\varepsilon}\right)
\]
under $(\varepsilon,\delta)$-DP, $0<\delta<1$. This implies $O(\alpha^2)$ excess population loss. The logs include privacy and failure parameters. There is no condition number or Euclidean parameter radius in the sample bound. A logistic lower bound matches the dimension, accuracy and $\varepsilon$ powers in the usual small-$\delta$ regime. I give explicit sufficient inequalities, including where the local slope enters. I do **not** obtain pure DP.

The full-covariance premise is false. I give an independent argument covering even a preconditioner that need only achieve any fixed final condition number, with unknown overall scaling. It costs $\Omega(d^{3/2}/\varepsilon)$ for small $\delta$ and $\Omega(d^2/\varepsilon)$ under pure privacy. This is a statistical obstruction. The GLM estimator avoids that output entirely.

**Key step.** After averaging leverage filters, fit a mildly regularized convex loss with bounded scalar score. Test whether rows with *moderate fitted predictors* still span every direction quantitatively. This one test certifies both local curvature and a bound on the fitted vector in the private design norm. The second fact controls the change of the design-dependent ridge penalty, including the predictor on an incoming row. A margin between the test window and the boundary of known curvature makes the argument work from just one side of a neighboring pair. A soft window then makes the test itself stable. No uniform bound on the third derivative, private iterative optimization transcript, or whitening release is needed.

## 1. Literature audit

I checked arXiv records and relevant theorem statements by web search. Priority remains unverified.

* [Brown, Hopkins and Smith, 2301.12250, v3](https://arxiv.org/abs/2301.12250) give fast affine-invariant mean estimation and spectral covariance estimation at different dimension exponents. The maximal low-leverage sets, shifted thresholds and averaging below adapt that line of work. [Brown et al., 2404.15409](https://arxiv.org/abs/2404.15409) already achieve condition-independent private least squares using stable estimators and residual control. Linear regression alone would miss the nonlinear question.
* [Narayanan, 2310.06289](https://arxiv.org/abs/2310.06289) already proves the approximate-DP Gaussian spectral lower bound for sufficiently small constant or smaller error. [Portella and Harvey, 2404.17714, Thm. 1.1](https://arxiv.org/pdf/2404.17714) treat squared Frobenius error with improved parameter coverage. Related spiked-model work includes [Cai, Xia and Zha, 2401.03820](https://arxiv.org/abs/2401.03820) and [Düngler and Sanyal, 2611.12419](https://arxiv.org/abs/2611.12419). Section 8 gives a direct high-probability-to-overlap argument and explicit $\delta$ dependence. [d'Orsi, Novikov and McKelvie, 2612.11336](https://arxiv.org/abs/2612.11336) study pure-DP empirical covariance release in Schatten norms. One must keep the domain, normalization and population loss straight.
* [Hopkins, Kamath and Majid, 2111.12981](https://arxiv.org/abs/2111.12981) address pure-DP bounded-covariance mean estimation. [Anderson, Bakshi, Majid and Tiegel, 2503.24321, Thm. 1.4](https://arxiv.org/pdf/2503.24321) give polynomial-time private robust Gaussian-design regression. Their displayed sufficient sample bound includes a $d^2/\alpha^2$ term in addition to the linear-in-$d$ privacy term. Their robustness/SQ discussion does not imply a computational impossibility for ordinary constant-success private GLM estimation.
* [Cai, Wang and Zhang, 2011.03900](https://arxiv.org/abs/2011.03900) develop private GLM gradient methods and score lower bounds. [Milionis et al., AISTATS 2022](https://proceedings.mlr.press/v151/milionis22a.html) study unbounded covariates including binary regression. [Chen et al., 2502.13115, v2](https://arxiv.org/pdf/2502.13115) treat ill-conditioned linear regression and bounded generalized linear bandit models. [Roth and Avella Medina, 2611.26515](https://arxiv.org/abs/2611.26515) analyze noisy SGD under population strong convexity on a compact domain. [Shen, Tong and Wang, 2605.03264, v3](https://arxiv.org/abs/2605.03264) develop a general safety-score framework including linear and kernel regression. I did not locate the combination of arbitrary unknown SPD design, unbounded sub-Gaussian features, only local link curvature, full coefficient recovery in prediction norm and the near-linear sample bound below. The proposed contribution is the particular fit, certificate and proof built on those techniques.

## 2. Model and explicit theorem

Write $\|v\|_G^2=v^\top Gv$. All logs are natural except explicit base two. Let $d,n\ge1$, $0<\varepsilon\le1$, $0<\delta<1$, $0<\beta\le1/4$. For utility the rows $(x,y)$ are iid, $z=\Sigma^{-1/2}x$, $\Sigma=\mathbb E xx^\top\succ0$, and for all unit $u$,
\[
 \Pr(|u^\top z|>t)\le 2e^{-t^2/(2K^2)}\quad(t\ge0),\qquad K\ge1.
\]
Let $t_*=x^\top\theta_*$, $\|\theta_*\|_\Sigma\le\Gamma$. In normalized units assume
\[
 y=f(t_*)+\xi,\qquad \mathbb E[e^{s\xi}\mid x]\le e^{s^2/2}\quad(s\in\mathbb R).
\]
Here $f(0)=0$, $f$ is nondecreasing and 1-Lipschitz on the real line. Its secant slopes on $[-B-1,B+1]$ are at least $\mu\in(0,1]$, where $B\ge0$ satisfies
$\Pr(|t_*|>B)\le 1/(256K^4)$. For instance take $B=K\Gamma\sqrt{2\log(512K^4)}$ if the slope bound is available there. Public upper/lower bounds suffice. For a canonical GLM subtract $\psi'(0)$ from both response and mean and divide by $A\ge\max(1,L_\psi,\sigma)$, where $\psi''\le L_\psi$ and the residual has conditional sub-Gaussian proxy $\sigma^2$. Then $\mu=\mu_0/A$. The original expected loss $\psi(t)-Yt$ has excess at most $L_\psi\|\theta-\theta_*\|_\Sigma^2/2$ by conditioning, cancellation of the linear term and integration of the slope bound. Replace $\alpha$ by $\alpha\min(1,\sqrt{2/L_\psi})$ if necessary for excess $\alpha^2$. For logistic regression use $f(t)=(1+e^{-t})^{-1}-1/2$, $A=1$, and $\mu=e^{-(B+1)}/4$ or any smaller positive bound. Centered Bernoulli noise obeys the mgf assumption since the second derivative of its log mgf is a tilted Bernoulli variance at most $1/4$ and the first derivative at zero vanishes.

Use public parameters
\[
\begin{aligned}
 D&=\lceil\log_2(16/\delta)\rceil,\quad H=\lceil\log_2(64/\beta)\rceil,\quad
 J=\lceil\log_2(64n/\beta)\rceil,\quad V=3d+H,\quad U=3d+J,\\
 k&=\lceil 2+4(D+H)/\varepsilon\rceil,\quad
 \ell=128K^2 U/n,\quad q_0=1/(65536K^4),\quad r_0=\sqrt{q_0}/5,\\
 a&=4\sqrt{V/n}+2\Gamma/n,\qquad
 \tau=6400\,M\sqrt{\ell D}/(\mu\varepsilon).
\end{aligned}
\]
Choose $M\ge\max(1,(B+1)/\sqrt n,\sup_{|t|\le B+1}|f(t)|)$ large enough that with probability at least $1-\beta/16$ all clean $|y_i|,|f(t_{*i})|\le M$. The supremum can always be replaced by $B+1$. One sufficient extra bound is $(K\Gamma+1)\sqrt{2J}$, by two tail bounds and a union bound (zero signal is immediate). For normalized logistic one needs no extra bound. The link-window cap and $M\ge(B+1)/\sqrt n$ are required for privacy. The high-probability response bound is needed only for utility. Privacy holds for any rows in $\mathbb R^d\times\mathbb R$ irrespective of these probability assumptions.

**Theorem 1.** With the public checks
\[
 n\ge16384K^4 V,\qquad a\le\mu r_0/8,\qquad
 k M\ell/\mu\le1/4096, \tag{1}
\]
the algorithm below is $(\varepsilon,\delta)$-DP and with probability $\ge1-\beta$ returns a vector with
\[
 \|\widehat\theta-\theta_*\|_\Sigma
 \le 3a/\mu+3/n^2+8\tau\sqrt{V/n}. \tag{2}
\]
If any check fails return $\bot$ deterministically. For $0<\alpha\le1$, fixed model constants and the indicated $M$, it suffices to take the RHS at most $\alpha$. In particular the last term equals $51200\sqrt{128}\,KM\sqrt{UVD}/(\mu n\varepsilon)$, and the last check in (1) requires $n\ge 524288 K^2 U kM/\mu$. These are explicit, possibly conservative, sample inequalities. To see the headline rate, for example set $L=\log(128d/(\alpha\varepsilon\delta\beta))$ and take $n=\lceil C(d/\alpha^2+d/(\alpha\varepsilon))L^3\rceil$. Then $J=O(L+\log C)$, $U,V=O(d(L+\log C))$, $M=O(\sqrt{L+\log C})$ for the minimal indicated choices, and $k=O(L/\varepsilon)$. A sufficiently large model-dependent $C$ satisfies all inequalities. This does not claim optimal log factors or uniformity as the link saturates.

## 3. Mechanism

Use **sums** for all Gram matrices in the fit. The mechanism uses the following internal quantities only.

1. For $j=0,\ldots,2k$ set $t_j=(8/\ell-j)^{-1}$. Starting from all indices, delete any row with $x_i^\top G_S^{-1}x_i>t_j$, where $G_S=\sum_{i\in S}x_ix_i^\top$ for the currently retained set. Stop when no deletion is required. If the Gram ever lacks full rank set the result to the empty set. Denote the result by $S_j$.
2. Put $q=\min(k,\min_{0\le j\le k}(j+n-|S_j|))$, $s_1=(k-q)/2$. If $q=k$ set $s=0$ and skip the fit. Otherwise put
\[
 w_i=k^{-1}\sum_{j=k}^{2k-1}1_{\{i\in S_j\}},\qquad G=\sum_i w_i x_ix_i^\top.
\]
3. With $c_M$ scalar clipping to $[-M,M]$, let $b$ minimize
\[
 F(v)=\sum_i w_i\left[\int_0^{x_i^\top v}c_M(f(t))\,dt-c_M(y_i)x_i^\top v\right]
 +\frac1{2n}\|v\|_G^2 .
\]
Compute $\bar b$ with $\|\bar b-b\|_G\le n^{-2}$. Define the mask
\[
 m(t)=\min(1,\max(0,4(B+1/2-|t|))),\quad
 W(v)=\sum_i w_i m(x_i^\top v)x_ix_i^\top,\quad
 h(v)=\inf_{u\ne0}\frac{u^\top W(v)u}{u^\top Gu}.
\]
Compute $\bar h$ to additive $\ell$ at $\bar b$. Set
\[
 s=\min\left(s_1,\frac{(\bar h-1/6)_+}{1024M\ell/\mu}\right).
\]
4. If $s=0$ output $\bot$. Otherwise pass if $s+\operatorname{Lap}(2/\varepsilon)>1+2D/\varepsilon$, where Laplace uses the scale parameter. On failure return $\bot$. On pass return
\[
                 \bar b+\tau G^{-1/2}Z,\qquad Z\sim N(0,I_d)
\]
independent of the test. Any factor with product with its transpose $G^{-1}$ works. Section 6 gives polynomial-time details including a discrete implementation. No other private statistics are output.

## 4. Privacy on all inputs

### 4.1 Leverage filter

Call a full-rank set feasible if its own leverages are at most the specified threshold. A deletion can never remove a member of any feasible subset still contained in the set. Indeed on a smaller full-rank subset the inverse Gram is larger in PSD order, by conjugating by the larger Gram's inverse square root and inverting eigenvalues. Rank failure likewise excludes a feasible subset. Thus the algorithm returns the greatest feasible subset if one exists, independently of ties, and $S_j$ are nested.

Use primes for a neighbor differing at index $p$. For $j<2k$,
\[
 S_j\setminus\{p\}\subseteq S'_{j+1}.
\]
If $p\in S_j$, its outer product is at most $t_jG_{S_j}$ by Cauchy–Schwarz. Removing it preserves full rank and increases leverages by at most $(1-t_j)^{-1}$, giving $t_j/(1-t_j)=t_{j+1}$. If it is absent or the set empty the inclusion is immediate. Consequently $|q-q'|\le2$ by shifting a minimizing index when $q<k$ and interchanging inputs. In particular $s_1$ is globally 1-Lipschitz.

Suppose **both** $q,q'<k$. Then $S_k$ is full rank and misses fewer than $k$ indices, since $k<n$ by (1), and similarly on the neighbor. Thus $G\succeq G_{S_k}$. Because $t_{2k}\le\ell/4$ and at most $k$ rows are added,
$G_{S_k}\succeq(1-k\ell/4)G_{S_{2k}}$. Every positive-weight row has leverage at most $\ell/2$ under its own $G$. On unchanged indices,
\[
 w_i-w_i'\le (1_{i\in S'_{2k}}-1_{i\in S'_k})/k.
\]
The sum of positive differences there is at most 1, and so is the reverse sum. Treat the two versions of row $p$ as distinct atoms with zero opposite weight. Discard atoms with zero weight on both sides. On this union of rows, $\sum|w_i-w_i'|\le4$. Hence $G-G'\preceq2\ell G$ and $G'-G\preceq2\ell G'$, by bounding just positive contributions each way. Every row of positive weight on either side has leverage at most $\ell$ in **both** metrics, since $(1-2\ell)^{-1}\le2$. Thus
\[
 \left\|G^{-1/2}(G'-G)G^{-1/2}\right\|_*\le4\ell,\quad
 -4\ell G\preceq W'(v)-W(v)\preceq4\ell G . \tag{3}
\]
Here the star is the sum of singular values, and the rank-one norm equals the leverage. The second bound uses the same fixed $v$ on both sides. Comparing the Rayleigh quotients with denominators $u^\top Gu,u^\top G'u$, and using $0\le W'\le G'$ in PSD order, gives $|h'(v)-h(v)|\le8\ell$. For one dataset,
\[
 |h(u)-h(v)|\le4\sqrt\ell\,\|u-v\|_G,\qquad
 |\bar h-h(b)|\le5\ell, \tag{4}
\]
since every predictor on a retained row moves by at most $\sqrt\ell\,\|u-v\|_G$ and $n^{-2}\le\sqrt\ell$. These single-input bounds also hold with just $q<k$.

### 4.2 One-sided fit stability

The ridge gives existence and uniqueness by coercivity and strict convexity in the $G$ metric. Suppose $q,q'<k$ and $\bar h>1/6$ on the first input. Then $h(b)\ge1/8$ by (1),(4). In particular
\[
 \|b\|_G^2/8\le b^\top W(b)b\le n(B+1)^2 .
\]
This controls even a new retained row since $|x_i^\top b|/n\le\sqrt{8\ell}(B+1)/\sqrt n\le M$ on the union. Combining this ridge contribution with the clipped score and $\nabla F(b)=0$ yields
\[
 \|\nabla F'(b)\|_{G^{-1}}\le 4(2M+M)\sqrt\ell=12M\sqrt\ell . \tag{5}
\]
Here $F'$ denotes the neighboring objective. To count the ridge exactly, write the gradient as the weighted sum of $x_i$ times $c_M(f(x_i^\top v))-c_M(y_i)+x_i^\top v/n$.

By the public choice of $M$ the clipped link retains its slope in the test window. In the ball $\|v-b\|_G\le1/(4\sqrt\ell)$, every neighboring retained predictor with $m(x_i^\top b)>0$ has absolute value at most $B+3/4$. Thus between any two points in that ball the neighboring gradient is strongly monotone with matrix at least
$\mu W'(b)\succeq\mu(1/8-4\ell)G\succeq(\mu/16)G$.
Indeed take its difference dotted with the point difference and apply the scalar secant bound on these rows, and nonnegativity on the rest. On the boundary the outward radial derivative is positive by (5) and $192M\ell/\mu<1/4$. A minimizer outside would contradict convexity along its ray. Applying the same inequality at the minimizer gives
\[
 \|b'-b\|_G\le192M\sqrt\ell/\mu,\qquad
 \|\bar b'-\bar b\|_G\le200M\sqrt\ell/\mu. \tag{6}
\]
The two approximation errors contribute at most $3n^{-2}$ using (3). Equations (3)–(6) give
$|\bar h'-\bar h|\le 10\ell+8\ell+768M\ell/\mu\le1024M\ell/\mu$,
using the unprimed movement bound followed by the fixed-vector comparison.

If neither approximate certificate exceeds $1/6$, both scores vanish. If either exceeds it, orient the argument from that side. The positive part, minimum and truncation in the algorithm therefore give $|s-s'|\le1$ when both designs qualify. If one fails, its $s_1=0$ and the other score is at most 1. This proves global sensitivity including transitions to singular inputs. If both scores are positive (6) holds in either orientation.

### 4.3 The private release

When both scores are positive, the noisy binary test is pure $\varepsilon/2$-DP by the Laplace density ratio and the triangle inequality. For the conditional vector release let $E=G^{-1/2}G'G^{-1/2}-I$, $u=G^{1/2}(\bar b-\bar b')/\tau$. The log density ratio under the first distribution is
\[
 -\tfrac12\log\det(I+E)+\tfrac12Z^\top EZ+Z^\top(I+E)u+\tfrac12 u^\top(I+E)u.
\]
Here $\|E\|_*\le4\ell$, $\|u\|\le\varepsilon/(32\sqrt D)$. The absolute first term is at most $4\ell$ since $|\log(1+t)|\le2|t|$ for $|t|\le1/2$. In an eigenbasis of $E$, $|Z^\top EZ|$ is bounded by $4\ell$ times a convex combination of squared standard normals (the zero case is immediate). Its normalized combination has exponential moment at $1/4$ at most $\sqrt2$ by convexity and the Gaussian integral. Hence the second term is at most $8D\ell$ except with probability $\sqrt2e^{-D}$. The linear term has standard deviation at most $2\|u\|$ and is at most $\varepsilon/8$ except with probability at most $2e^{-2D}$, using the normal mgf and a $2\sqrt D$ threshold. The last term is at most $\varepsilon^2/(1024D)$. Their sum is below $\varepsilon/2$ by (1) and $k\ge4D/\varepsilon$. The exceptional mass is below $\delta/4$. Integrating the density inequality and repeating in reverse proves $(\varepsilon/2,\delta/4)$ pairwise privacy for the conditional release. Multiply its event bound by the first pass probability, then apply the test ratio to the pass and failure terms separately. This gives $(\varepsilon,\delta/4)$.

If one score is zero the other is at most 1, so the two output laws differ in total variation by at most $e^{-D}/2\le\delta/32$. This includes the case where a fit could not even be computed. Thus the ideal-randomness algorithm has slack for discretization. In particular the test is not assumed to be pure private across the forced-zero boundary.

## 5. Accuracy

The following details justify uniformity over directions selected using the data. A Euclidean unit sphere has an $\eta$-net of size at most $(1+2/\eta)^d$. To see this, take a maximal set of separated points and compare disjoint radius-$\eta/2$ balls with the radius-$1+\eta/2$ ball. Taking the nearest net point costs a factor $(1-\eta)^{-1}$ for linear functionals and $(1-2\eta)^{-1}$ for symmetric quadratic forms in absolute value, by subtracting the two forms and bounding each difference term by $\eta$ times the operator norm. We use $1/2$ and $1/4$ respectively.

For a fixed direction, $T=(u^\top z)^2$ has $\mathbb E T^p\le2(2K^2)^p p!$ for positive integers by integrating its tail. This also bounds the moments after multiplying by any indicator. For either such variable $Y$, centering gives $\mathbb E|Y-\mathbb EY|^p\le2(4K^2)^p p!$ by convexity. Summing the exponential series from degree two gives log mgf at most $64K^4\lambda^2$ for $|\lambda|\le1/(8K^2)$. Markov's inequality at $\lambda=\pm1/(1024K^4)$ bounds an empirical deviation above $1/8$ in absolute value by $2e^{-n/(16384K^4)}$. The population matrix restricted to $|t_*|\le B$ is at least $(3/4)I$ in whitened coordinates, since the omitted directional second moment is at most $\sqrt{16K^4/(256K^4)}=1/4$. A union bound over the two matrices and a $1/4$-net gives, except with probability $4\cdot9^d e^{-n/(16384K^4)}\le\beta/16$,
\[
 \tfrac34 I\preceq n^{-1}\sum z_i z_i^\top\preceq\tfrac54 I,\qquad
 n^{-1}\sum_{|t_{*i}|\le B}z_i z_i^\top\succeq\tfrac12 I . \tag{7}
\]

We also need every subset of at most $q_0n$ rows to have whitened outer-product sum at most $nI/8$. The tail integral gives $\mathbb E\exp(T/(4K^2))\le3$. On a fixed subset and net direction the chance of a sum above $n/16$ is at most $3^{q_0n}e^{-n/(64K^2)}$. There are at most $(e/q_0)^{q_0n}$ subsets by expanding $(1+q_0)^n$ and lower bounding their weights by $q_0^{q_0n}$. As $q_0\log(3e/q_0)\le1/(128K^2)$ (use $\log K\le K^2$), the net failure probability is at most $9^d e^{-n/(128K^2)}\le\beta/16$.

A $1/2$-net and a union bound give $\max_i\|z_i\|\le2K\sqrt{2U}$ except with probability $2n5^d e^{-U}\le\beta/16$. By (7) the full design leverages are at most $32K^2 U/(3n)\le\ell/8$. All filters retain everything, $q=0$, $G=\sum x_i x_i^\top$. With the response event in §2 the normalized empirical gradient at truth, in whitened coordinates, is
\[
 n^{-1}\Sigma^{-1/2}\nabla F(\theta_*)=
 -n^{-1}\sum_i z_i\xi_i+n^{-2}\sum_i z_i z_i^\top\Sigma^{1/2}\theta_*.
\]
For the unclipped noise sum divided by $n$, conditional on designs satisfying (7), the directional mgf proxy variance is at most $5/(4n)$ by conditional independence. A $1/2$-net at threshold $2\sqrt{V/n}$ thus gives norm at most $4\sqrt{V/n}$ except with probability $2\cdot5^d e^{-8V/5}\le\beta/16$. This calculation does not condition on response clipping. The displayed gradient has norm at most $a$ on the intersection.

At any $v$ with $\|v-\theta_*\|_\Sigma\le r_0$, at most $20nr_0^2\le q_0n$ rows have $|x_i^\top(v-\theta_*)|>1/4$, by (7). On all other rows with $|t_{*i}|\le B$ the mask is one. Hence $W(v)\succeq(3/8)n\Sigma$ by (7) and the subset bound, so $h(v)\ge3/10$. Along the segment from truth to this $v$ these same rows retain link slope $\mu$ or greater. The outward gradient dotted with $v-\theta_*$ divided by $n$ is at least
$(3\mu/8)\|v-\theta_*\|_\Sigma^2-a\|v-\theta_*\|_\Sigma$.
Consequently the minimizer is inside by (1) and has error at most $8a/(3\mu)$.

Now $\bar h\ge3/10-5\ell\ge7/24$, so (1) gives $s=k/2$. Failure of the test has probability at most $e^{-H}/2$ by its threshold. Independently $\|Z\|\le4\sqrt V$ except with probability $2\cdot5^d e^{-2V}$ by the same net argument. Equation (7) changes $G$-norm to $\Sigma$-norm at cost at most $2/\sqrt n$. This gives (2) including allowance $1/n^2$ for output rounding. Summing the displayed failure budgets, including the response event, leaves more than $\beta/4$ to spare.

## 6. Computation and precision

**Arithmetic model.** Assume an efficiently evaluable link, as for logistic. The leverage peeling uses at most $n+1$ factorizations per threshold. Rank and inequalities can use exact rational arithmetic on rational inputs. By (1), $k<n$. The quadratic penalty makes a simple fixed-iteration solver sufficient, even on malicious data. In $G^{1/2}$ coordinates the gradient difference between two points equals a symmetric matrix times their difference, with eigenvalues in $[1/n,1+1/n]$. Indeed sum the weighted outer products times the scalar clipped secant slopes in $[0,1]$ and add $I/n$. Therefore the update
\[
 v\leftarrow v-\tfrac12 G^{-1}\nabla F(v)
\]
contracts $G$-distance to $b$ by at most $1-1/(2n)$. Also $\|b\|_G\le n\|\nabla F(0)\|_{G^{-1}}\le 2Mn^{3/2}$, since $\|G^{-1/2}\sum w_i x_i c_i\|\le(\sum w_i c_i^2)^{1/2}$ by duality. From zero, $T=\lceil 2n\log(4Mn^4)\rceil$ steps or any larger integer suffice even with per-step $G$-error $1/(4n^3)$, by the geometric series. The mask and bisection on $[0,1]$ with the test $W(\bar b)-tG\succeq0$ give $\bar h$ to the stated precision. These bounds require no iterative search with unknown convergence on bad data. In the exact-real model with ideal Gaussian and Laplace draws the arithmetic count is polynomial. The law for exact arithmetic and unrounded output is equivariant under any invertible feature transformation with the corresponding inverse transpose on coefficients, as all filter comparisons, scalar predictors and gradient updates transform accordingly.

**Finite bit version.** Here are further details to distinguish this from a claim that naive floating point is private. Take rational inputs and public parameters with polynomial bit descriptions, including a public bound $2^b$ on coordinate magnitudes of encoded features. Use valid rational bounds for model constants, an efficient absolute-precision oracle for $f$ on rationals, and rational normalized data (or compute the clipped normalized scalar coefficients to the precision below). Public tests with radicals can be made by squaring with sign checks. Replace the iteration count by $2n\lceil\log_2(4Mn^4)\rceil$. The thresholds, weights and Gram matrices are rational. Exact elimination with polynomial bit length follows by clearing denominators and expressing Schur complements as ratios of minors, whose lengths are polynomial by the determinant expansion. PSD testing uses positive diagonal pivots, rejecting negative diagonal entries or a nonzero row with diagonal zero, which violates PSD by its two-coordinate quadratic form. A zero row can be dropped. This handles equality exactly.

To implement each step compute clipped link and label scalars to absolute error at most $1/(16n^4)$ each. The induced update error in $G$-norm is at most $\sqrt n/(16n^4)$ by the preceding duality bound. Round each updated coordinate with absolute error at most $1/(16 n^4 d\,2^b)$, contributing at most $\sqrt n/(16n^4)$ by bounding every row dot product. This stays within the stated step budget. Integers in iterates remain polynomial in bit length by the contraction bound and the polynomial bit bound on $G^{-1}$. In particular no exact transcendental comparison at the mask is required. For sigmoid evaluation at $p$ bits, use limiting values beyond $|t|>p+3$ and otherwise expand $e^{-|t|}$ to absolute error $2^{-p-3}$ and use the stable rational sigmoid formula. Taylor remainder on polynomial-size arguments is exponentially small with polynomially many terms, since $m!\ge(m/e)^m$ by integrating $\log x$.

For completeness the release can be discretized **after** the ideal mechanism and then simulated uniformly in total variation, as follows. Use a public dyadic mesh $\eta\le1/(n^2 d\,2^b)$ with the largest such dyadic power of two. Round each coordinate independently to its adjacent mesh points with probabilities giving its original expectation, fixing $\bot$. This is postprocessing and adds prediction error at most $1/n^2$ for a population in the stated encoding domain. This finite-domain accuracy statement concerns the encoded distribution itself. No rounding of an arbitrary continuous statistical experiment is implicit. For $X\sim N(0,\Sigma)$ with $\|\Sigma\|_{\mathrm{op}}\le 2^{2b_0}$, a Gaussian tail bound and a union bound over $nd$ coordinates show that choosing $b=b_0+O(\log(nd/\beta))$ makes truncation to $[-2^b,2^b]^d$ leave all $n$ samples unchanged with probability at least $1-\beta$.

Put $\rho=\min(\beta,\delta)/32$. Use the same deterministic approximations $\bar b,\bar h$ for the reference and the implementation. The following implementation differs from that rounded reference law by at most $\rho$ on every input.

* Compute the binary gate probability (a piecewise exponential of a rational) to error $\rho/8$ and sample it to additional error $\rho/8$ using dyadic probabilities. Large negative exponentials can be replaced by zero below the target precision.
* Factor $\tau^2G^{-1}=CC^\top$ via rational unit triangular elimination and square roots of positive diagonal entries. The squared scale is rational. A bound $F_0\ge1$ on absolute entries of $C$ with polynomial bit length follows from the trace, e.g. $1+\tau^2\operatorname{tr}(G^{-1})$. Choose integer $R=\lceil\log_2(32d/\rho)\rceil+2$, and a power of two $h_0\le\min(1,\rho\eta/[16d^2(F_0+R+1)])$ within a factor two of this minimum. Approximate factor entries to $h_0$ by bisection. Couple each normal to its floor on a mesh $h_0$ clipped to $[-R,R]$. The probability any normal exceeds this range is at most $2d e^{-R^2/2}\le\rho/8$.
* To simulate this scalar grid distribution, binary-search its CDF with a dyadic uniform. Set $e_0=\rho/(64d)$ and use absolute precision $e_0/(2R/h_0+2)$ for both the CDF and the uniform. Reuse one uniform per coordinate and couple to the exact search with the underlying continuous uniform. A disagreement requires the continuous uniform to be within twice that precision of some exact CDF threshold. Union over all possible thresholds bounds any disagreement by $4d e_0\le\rho/16$. The number of precision bits and search depth stay polynomial. At an interior grid index the CDF is the normal CDF at the next mesh point, with endpoints adjusted for clipping. Evaluate it as $1/2$ plus the signed integral from zero of the normal density. Integrate the Taylor polynomial of $\exp(-t^2/2)$ termwise on $[-R,R]$, whose integrand error is at most $(R^2/2)^{j+1}/(j+1)!$ at degree $j$ in $t^2$. Polynomial degree in $R$ and precision bits suffices. (For fixed-point evaluation of $\Phi$, allow $\Theta(R^2)=\Theta(\log^2(d/\min(\beta,\delta)))$ guard bits for cancellation, since the absolute Taylor terms of the integrand sum to $e^{R^2/2}$ at the endpoints.) For normalization one can compute $\pi$ via $16\arctan(1/5)-4\arctan(1/239)$ (tangent addition gives $\tan(4\arctan(1/5))=120/119$, then subtraction gives 1 in the first quadrant), using the integrated geometric series, and take a square root by bisection.
* Off these exceptional events the displacement in any coordinate before final rounding is at most $d h_0(F_0+R+1)$. Stochastic rounding laws at two inputs have total variation at most their distance divided by $\eta$, by linear interpolation on each cell and the triangle inequality. Thus the product rounding laws differ by at most $\rho/16$. Simulate their probabilities within $\rho/(8d)$ per coordinate with dyadic uniforms. The summed budgets are less than $\rho$.

The implementation has fixed polynomial upper bounds in input lengths, $n,d$ and log precision, since no step enumerates the mesh. The link evaluation assumption is necessary for arbitrary abstract functions. Total variation adds at most $(1+e^\varepsilon)\rho$ to the ideal $\delta/4$ and at most $\rho$ to failure, both within budget. The public encoding bound sets arithmetic and output precision. It never replaces a lower eigenvalue bound in the statistical analysis. A finite-bit implementation need not retain exact equivariance.

## 7. Matching logistic obstruction

This and the next section use a common elementary score argument. Suppose a statistic of the output and row $i$ is $Z_i$ with $|Z_i|\le L_i$ uniformly over outputs for that row. Replace the row by an independent copy but evaluate the same statistic on the **original** row, getting $Z_i'$. If $\mathbb E Z_i'=0$, then
\[
 \mathbb E Z_i\le 2\varepsilon\,\mathbb E|Z_i'|+2\delta\,\mathbb E L_i. \tag{8}
\]
Indeed condition on both datasets and the parameter. Integrate DP over level sets of the positive part up to $L_i$, and use reverse DP for the negative part to lower bound its expectation by $e^{-\varepsilon}(\mathbb E[(Z_i')_-]-\delta L_i)$ with conditional expectations. Average and use $e^\varepsilon-1\le2\varepsilon$ and $1-e^{-\varepsilon}\le\varepsilon$.

For $d\ge2$ let $v$ be a uniform unit vector (normalize a standard Gaussian), $\theta_*=Rv$ with $R=4\alpha\le1$, $x\sim N(0,I)$, and $y$ Bernoulli of mean $p=(1+\exp(-Rx^\top v))^{-1}$. Suppose success within $\alpha$ in coefficient norm has probability at least $3/4$ for every $v$. Divide the output by $R$ and project radially onto the unit ball, obtaining $w$ with failures $\bot$ mapped to zero. Projection does not increase distance to $v$ by expansion of the squared distance. Thus
$\mathbb E\,v^\top w\ge(3/4)(3/4)-1/4=5/16$.

Here are details of the rotation calculation. For each coordinate skew matrix $A=e_ie_j^\top-e_je_i^\top$, $i<j$, let $\partial_A$ differentiate along $v\mapsto e^{tA}v$ at zero, holding data and output fixed. Integrating a derivative over the invariant prior gives zero by a change of variables. Apply this to $(\partial_A v)^\top w$ times the sample density, integrate data and the estimator kernel, and sum over $A$. Differentiation under the integral is justified by bounded outputs, bounded Bernoulli derivatives times a polynomial in the feature norms and a Gaussian envelope. The estimator kernel itself is never differentiated. The identities $\sum_A A^2=-(d-1)I$ and $\sum_A(Av)(Av)^\top=I-vv^\top$ follow entrywise. The Bernoulli log-density derivative is $R(y-p)x^\top Av$. Therefore
\[
 (d-1)\mathbb E\,v^\top w=\sum_{i=1}^n\mathbb E Z_i,\qquad
 Z_i=R(y_i-p_i)x_i^\top(I-vv^\top)w.
\]
After replacement, $w'$ is independent of the original row given $v$, so $\mathbb E Z_i'=0$, $\mathbb E|Z_i'|\le R$ by the Gaussian second moment, and $L_i=R\|x_i\|$ has expectation at most $R\sqrt d$. Also the original sum has expectation at most $R\sqrt{nd}$ by Cauchy–Schwarz on the norm of the sum of independent centered score vectors given $v$. Consequently
\[
 n\ge\max\left\{\frac{25(d-1)^2}{256 R^2 d},
                  \frac{5(d-1)}{32R(\varepsilon+\delta\sqrt d)}\right\}.
\]
This gives $\Omega(d/\alpha^2+d/(\alpha\varepsilon))$ for $\delta\le\varepsilon/\sqrt d$. These Gaussian logistic instances have fixed model constants. For excess loss, on $|x^\top\theta_*|\le4$, $|x^\top u|\le4$ with $u$ any unit direction, the retained second moment of $x^\top u$ is at least $1-2\sqrt{6e^{-8}}>1/2$ by Cauchy–Schwarz, Gaussian fourth moment 3 and the Gaussian tail. Along distance $s\le1/4$ the logit lies in $[-5,5]$, with slope at least $m_0=e^{-5}/4$. Integrating twice and using monotonicity of convex excess along each ray gives excess at least $(m_0/4)\min(s^2,1/16)$ for any distance $s$. Thus the same rates apply to sufficiently small root excess loss by constant rescaling. The lower bound addresses fixed success probability.

## 8. Why covariance release cannot do this

Let $1\le r\le d/2$, let $P$ project onto the span of $r$ independent standard Gaussian vectors (full rank almost surely by continuous densities), and give the estimator $n$ iid samples from $N(0,\Sigma_P)$ where $\Sigma_P=I+(s-1)P$, $s>1$. The rank, spike size and zero mean may be public. Put $g=(s-1)/\sqrt s$. Suppose postprocessing yields a rank-$r$ orthogonal projector $Q$ such that
\[
 \Pr\{\operatorname{tr}(PQ)\ge15r/16\}\ge3/4.
\]
Success averaged over this prior suffices. Then
\[
 n\ge\max\left\{\frac{d}{25g^2},
     \frac{d\sqrt r}{10g(\varepsilon+\delta\sqrt d)}\right\}. \tag{9}
\]
For pure DP there is also
\[
 n\varepsilon\ge 49dr/1024+\log(3/4). \tag{10}
\]

**Proof.** Write $a_P=\operatorname{tr}(PQ)$ and $\partial_A P=[A,P]$ for rotation by conjugation. The generator sum satisfies
$\sum_A\partial_A^2 P=-2dP+2rI$.
Indeed $\sum_A A P A=P-\operatorname{tr}(P)I$ for symmetric $P$ by entries, and expand the double commutator. Apply the same invariant-prior derivative argument as in §7 to $\partial_A a_P$ times the sample density. The determinant is constant and $\Sigma_P^{-1}=I-(1-1/s)P$, giving per-row log derivative $(1-1/s)x^\top[A,P]x/2$. Integrability follows from the Gaussian envelope with variance $s$ times a quadratic polynomial for fixed $s,n,d$. To sum products of derivatives, express them in an orthonormal basis adapted to $P$. The sum is invariant under that change because the skews form an orthonormal basis in the inner product $\operatorname{tr}(A^\top B)/2$ on skew matrices, and both factors are linear in $A$. Only cross-block rotations contribute. In coordinates $x=(\sqrt s\,z_1,z_0)$ the two $z$ blocks are independent standard normals of dimensions $r,d-r$, and $Q_{01}$ denotes the bottom-left block. Each cross rotation gives a product $2g (Q_{01})_{ji}z_{0j}z_{1i}$ with the signs canceling. Thus
\[
 \sum_i\mathbb E Z_i=d\,\mathbb E(a_P-r^2/d)\ge dr/5,\qquad
 Z_i=g z_{0i}^\top Q_{01} z_{1i}.
\]
Here $(3/4)(15/16)-1/2=13/64>1/5$. After replacing a row the centered bilinear form has second moment at most $g^2 r$ since $\|Q_{01}\|_F^2\le r$. The pointwise envelope is $g\|z_{0i}\|\|z_{1i}\|$ of expectation at most $g\sqrt{dr}$. Apply (8). For the nonprivate part, Cauchy–Schwarz gives an upper bound $g\sqrt r\sqrt{nr(d-r)}$ on the expected sum by pairing $Q_{01}$ with the sum of independent mean-zero outer products. This proves (9).

For fixed $Q$ independent of $P$, put $X=a_P-r^2/d$. Invariance applied to $e^{tX}\partial_A X$ gives
\[
 2d\,\mathbb E[Xe^{tX}]
 =t\,\mathbb E[e^{tX}\sum_A(\partial_A X)^2]
 \le4rt\,\mathbb E e^{tX}\qquad(t\ge0),
\]
since the same cross-block calculation gives $4\|Q_{01}\|_F^2$. Integrating the log mgf yields $\mathbb E e^{tX}\le e^{rt^2/d}$. Markov at $t=du/(2r)$ bounds $\Pr(X\ge u)\le e^{-du^2/(4r)}$. For the desired event $u\ge7r/16$. Compare every input by at most $n$ row replacements to one fixed dataset, whose output is independent of $P$. Iterated pure DP multiplies the independent success probability by at most $e^{n\varepsilon}$. This proves (10).

**Reductions.** Take $r=\lfloor d/2\rfloor$. Use deterministic tie breaking and any fixed projector for invalid outputs.

* Suppose the guarantee is only that an invertible output $T$ has $\operatorname{cond}(T\Sigma_PT^\top)\le C$, $C\ge1$, with probability $3/4$. Equivalently $M=T^{-1}T^{-\top}$ satisfies $a\Sigma_P\preceq M\preceq a C\Sigma_P$ for some unknown $a>0$, by conjugating the eigenvalue sandwich and rearranging. Set $s=16C$. The top $r$ eigenvalues of $M$ are at least $as$ because its quadratic form on the range of $P$ is at least $as$ on unit vectors (otherwise intersect that range with the lower eigenspace). For the top projector $Q$, $M\succeq asQ$. Compress to the orthogonal complement of $P$ to get $(I-P)Q(I-P)\preceq (C/s)(I-P)$. Its rank is at most $r$, hence $\operatorname{tr}((I-P)Q)\le r/16$. This proves the claimed obstruction for any fixed $C$, even when the hard input condition number is only $16C$.
* Suppose instead $(1-\alpha)\Sigma_P\preceq M\preceq(1+\alpha)\Sigma_P$, $0<\alpha\le1/16$. Take $s=1+16\alpha$. The additive operator error is at most $\alpha s\le2\alpha$. For a unit top-$r$ eigenvector $u$ with eigenvalue $\lambda\ge s-2\alpha$, projecting $(M-\Sigma_P)u$ onto the low block gives $(\lambda-1)\|(I-P)u\|\le2\alpha$. Hence the leakage per eigenvector is at most $1/49$ squared, enough for (9). With $g\le16\alpha$ this gives $\Omega(d/\alpha^2+d^{3/2}/(\alpha\varepsilon))$ when $\delta\le\varepsilon/\sqrt d$. The same proof covers absolute operator error $\alpha$ on this bounded family.

This proof needs neither a computational conjecture nor robustness against sample corruptions. Equation (10) is a dimension obstruction at constant accuracy, without a claim of sharp small-error dependence for pure privacy.

## 9. Range dependence and boundaries

For clarity, even logistic regression cannot have a finite **pure**-DP sample bound uniform over arbitrary design scales. Here is a quantitative version for prediction norm. In $d\ge2$ let $\Sigma_v=I-(1-1/\kappa)vv^\top$, $\theta_v=\sqrt\kappa\,v$ for a unit vector $v$, and take Gaussian features. All logits are standard normal and the regularity constants are fixed. If $\|b-\theta_v\|_{\Sigma_v}\le1/4$, then $v^\top b\ge3\sqrt\kappa/4$ and $\|(I-vv^\top)b\|\le1/4$. Thus $b/\|b\|$ is within $2/(3\sqrt\kappa)$ of $v$, since the distance between two unit vectors with positive inner product is at most twice the sine of their angle. Pack the radius-$1/2$ ball of $\mathbb R^{d-1}$ by a maximal set of points separated by $2/\sqrt\kappa$. By maximality, balls of radius $2/\sqrt\kappa$ centered at the chosen points cover the original ball. Volume gives at least $(\sqrt\kappa/4)^{d-1}$ points. Lift by appending $\sqrt{1-\|u\|^2}$, which cannot decrease pairwise distances. The corresponding success events are disjoint.

Under pure DP, comparing each experiment to a fixed dataset and summing as in (10) gives
$n\varepsilon\ge(d-1)\log(\sqrt\kappa/4)+\log(3/4)$.
For approximate DP, iteration gives success bounded by $e^{n\varepsilon}$ times the fixed-input event probability plus $\delta(e^{n\varepsilon}-1)/(e^\varepsilon-1)$. Send the packing size to infinity at fixed $n$ to get the necessary
$n\ge\log(1+3(e^\varepsilon-1)/(4\delta))/\varepsilon$
for uniform success. In $d=1$ the same limiting argument uses $x\sim N(0,4^{-j})$, $\theta=2^j$ with pairwise disjoint intervals $[3/4,5/4]2^j$. The distinction in one dimension is between unknown *scale* and condition number, which is always one there.

**Edge-case audit and remaining frontier.**

* Privacy means $\Pr(M(D)\in E)\le e^\varepsilon\Pr(M(D')\in E)+\delta$ for every measurable event, both neighbor orientations, including the failure atom. All public constants and the link are fixed before inspecting data. The test addresses private covariates and labels together. The analysis assumes the stated deterministic link properties and valid clipping window, even on malicious data. Distributional assumptions enter only the utility calculation. A rank-deficient feature matrix returns failure. Singular population support, add/remove adjacency, timing side channels and adversarial-corruption guarantees are outside this theorem.
* No spectral estimate, filter, confidence region, optimizer path or condition estimate is released. The public signal bound controls $\|\theta_*\|_\Sigma$ and allows unbounded Euclidean length. For logistic regression the worst-case lower slope can decay exponentially in $B$. The upper bound can accordingly become very large. The proof does not cover unrestricted Poisson regression with unbounded link slope or arbitrary vanishing curvature. The explicit test constants are conservative and the polynomial solver may be impractical.
* Branch A for regular, efficiently evaluable GLMs has a proof here. A full fixed-factor spectral preconditioner at the proposed rate is ruled out. Branch B remains unresolved here for the meaningful **bounded-range**, pure-DP, near-linear-sample nonlinear or general sub-Gaussian regression problem allowing the necessary range term. Nothing here separates SQ or SoS from arbitrary polynomial algorithms for that task. Nor does this settle optimal dependence on all regularity constants, extreme confidence, or $\delta$.
* The companion verification suite is a deterministic check of selected formulas and constructions. It uses exact rationals for filtering, window transitions, matrix identities and selected ridge fits, high-precision scalar logistic roots and seeded Gaussian checks. It exercises multiplicities at the actual sample checks without allocating the repeated data. The hard-filter, raw-Gram, clipping and saturation controls deliberately remove safeguards. The privacy guarantee rests on the analytical proof. The suite omits the general bit sampler. Independent review of the proposed result and priority is still warranted.
