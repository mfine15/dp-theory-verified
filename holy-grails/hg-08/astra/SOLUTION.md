# HG 08 — blockwise gradient clipping for general convex losses

**Verdict, 16 December 2026.** I obtain matching information-theoretic rates for Part B for every fixed $2<p<\infty$ in the usual small-$\delta$ range, including the power of the logarithm. This covers population and empirical excess, vectors and rectangular matrices. The bounds below are my derivation, subject to independent review. There is a residual logarithmic interval for larger $\delta$, and I do not establish constants uniform in growing $p$ in the intermediate range. I do **not** solve Part A. Section 8 transfers a logarithmic lower bound to that problem.

## 1. Statement

Use replacement adjacency on ordered data sets of size $n\ge1$. Privacy means $P_S(B)\le e^\varepsilon P_{S'}(B)+\delta$ for every measurable event, both orders. Assume $0<\varepsilon\le1$, $0<\delta\le1/(400n)$. Use either vectors with $m=d,b=1$, or real $m\times b$ matrices, $1\le m\le b$. Put $D=mb$, $E=n\varepsilon$, $q=p/(p-1)$. Write $|\cdot|_v$ for the $\ell_v$ norm or the Schatten $v$ norm, respectively, including $|\cdot|_2$ for Frobenius. The domain is $|x|_p\le R$ and each loss is convex and $L$-Lipschitz there. Minimax risks mean worst-case expected excess over the best feasible point, optimized over private algorithms, on i.i.d. samples for population risk and arbitrary fixed samples for empirical risk. Center each loss at zero. Assume measurable losses and measurable subgradient selection. Rescale to $L=R=1$ throughout, multiplying the answers by $LR$ (zero if either vanishes).

Define
\[
 N=\min\{m^{1/2-1/p}/\sqrt n,n^{-1/p}\},\qquad
 H_+=\min\{D,\log(1/\delta)\},\quad H_-=\min\{D,\log(1/(n\delta))\},
\]
\[
 P(H)=\min\left\{1,\ (DH/E^2)^{1/p},\
 m^{1/q}\sqrt{bH}/E,\ D^{1/q}H^{1/p}/E\right\}.
\]
**Theorem.** For $2\le p<\infty$, with $S=N$ for SCO and $S=0$ for ERM,
\[
 c\min(1,S+P(H_-))\ \le\ \mathcal R/(LR)\
 \le\ C\min(1,S+p^2 P(H_+)).
\]
Here $c,C$ are numerical. The factor $p^2$ can be omitted when a linear-in-$1/E$ branch or the cap attains the upper minimum in $P$. The lower bound uses only linear losses. The upper bound allows arbitrary nonsmooth convex losses, ideal real arithmetic and exact convex subproblem solutions. This is not a bit-complexity claim.

For vectors this simplifies to
\[
 P(H)=\begin{cases}
 1&E\le\sqrt{dH},\\
 (dH/E^2)^{1/p}&\sqrt{dH}\le E\le d,\\
 d^{1-1/p}H^{1/p}/E&E\ge d .
 \end{cases}
\]
For matrices the second breakpoint is $E_0=D\min(1,\sqrt{H/b})$. Below it the middle power applies after capping, above it take the smaller linear term. These follow by equating branches. For $\delta\le n^{-1-\eta}$ with fixed $\eta>0$, $H_+\le(1+1/\eta)H_-$, giving $\Theta_{p,\eta}$ without dimension or sample logarithms outside the formula. For $\delta$ near $1/(400n)$ the two logarithms can still differ by order $\log n$. Even there the polynomial gap disappears.

**What changes the rate.** Split the *decision*, using a convex lift based on ranks, and query a different clipped gradient in each block. The discarded part is cheap against that block's bounded largest entry or singular value. The retained part has low Gaussian sensitivity. Using the full dual error against every block would lose the gain. For SCO, compare successive exact empirical minimizers on fresh data. The released estimates need only track these minimizers in an auxiliary norm. A separate power penalty provides statistical stability on the tail. No integrability of the clipped gradient field is assumed.

## 2. Source audit

I inspected [Problem 28](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-open-problems-batch2/prob-28/SOLUTION.md) (especially Table 2, Proposition 5.3, Theorems 4–5 and Corollary 6.2) and [Paper 11](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob13_book.tex) (abstract, comparison, barriers and open gaps). The former's named Gap A is for $p\le2$. Its Gap B is the general convex intermediate exponent for vectors and matrices. For $p>2$ there is also a low-dimensional logarithm question. The local general SCO and ERM powers of $D/E^2$ are $1/(3p)$ and $1/(2p)$. Its vector hybrid Gibbs argument already gives the low-dimensional upper power $1/p$ of the log. I use that idea also on matrices.

Web and arXiv checks through the date above included the following primary sources.

* [Bassily, Guzmán and Nandi](https://arxiv.org/abs/2103.01278) give the Euclidean calibration baseline for $p>2$. [Gopi, Lee, Liu, Shen and Tian](https://arxiv.org/abs/2207.08347) develop regularized sampling in general norms including Schatten spaces. [Voitovych et al.](https://arxiv.org/abs/2502.17384) obtain the sparse fingerprinting lower bound for vectors. [Steinke and Ullman](https://arxiv.org/abs/1501.06095) use group privacy for sharp empirical marginals. Section 7 uses a random finite population, with a separate argument for fixed empirical multiplicities.
* [Arora et al., ICML 2023](https://proceedings.mlr.press/v202/arora23a.html) obtain smooth empirical stationarity $\widetilde O((\sqrt d/E)^{2/3})$ and population $\widetilde O(n^{-1/3}+(\sqrt d/E)^{1/2})$. The empirical $2/3$ does not require Lipschitz Hessians. [Lowy, Ullman and Wright](https://arxiv.org/abs/2402.11173) address warm starts and additional assumptions. [Second-Order Convergence in Private Stochastic Non-Convex Optimization](https://proceedings.neurips.cc/paper_files/paper/2025/hash/a9ed43fa31dc8b4a7d7a673d713dcb5f-Abstract-Conference.html) and [the 2026 stochastic minimax paper](https://arxiv.org/abs/2602.01339) concern second-order guarantees. [The 2026 DP-DRO paper](https://arxiv.org/abs/2602.16155) treats a different objective. I found no matching general smooth-only minimax theorem or prior general convex block bound in the searches. This is a bounded literature check, with no priority claim.

## 3. Geometry used in the proof

Here are details to make the reductions self-contained. Duality $|\langle X,Y\rangle|\le |X|_u|Y|_{u'}$ follows by singular expansions. The absolute products of the two left and right change-of-basis entries form a substochastic matrix by Cauchy–Schwarz on each row and column. Apply scalar Hölder with those weights. Aligned singular directions give equality for the optimizing dual vector. This also proves triangle inequalities by duality. Interpolation and comparisons of norms follow from scalar Hölder on the singular list. Vectors can be treated as diagonal matrices in these deterministic facts.

For $p\ge2$,
\[
 |(X+Y)/2|_p^p+|(X-Y)/2|_p^p\le (|X|_p^p+|Y|_p^p)/2. \tag{1}
\]
Indeed $\operatorname{tr} A^s$ on positive matrices is convex for $s\ge1$, by diagonalizing the mixture and applying scalar Jensen to diagonal entries in that basis. It is also superadditive. For $C=A+B$, restrict to its support, $U=C^{-1/2}AC^{-1/2}$. The spectra of $A$ and $U^{1/2}CU^{1/2}$ agree, including zeros. In an eigenbasis of the latter, each diagonal entry is a weighted average of eigenvalues of $C$ with missing mass at zero, since $U\le I$. Jensen gives $\operatorname{tr}A^s\le\operatorname{tr}UC^s$. Add the bound for $I-U$. Apply these facts to the two Gram matrices on the left with $s=p/2$, using the parallelogram identity.

Let $v=2\lceil p\rceil$, $r=v/(v-1)$. Then $|x|_r^2/2$ lies above each supporting tangent by at least $|x-y|_r^2/[2(v-1)]$. To see this, first $|z|_v^2/2$ has directional second derivative at most $(v-1)|h|_v^2$. For symmetric matrices differentiate $\operatorname{tr}(z+th)^v$ twice at zero. Each of the $v(v-1)$ trace terms is bounded above by $\operatorname{tr}(|z|^{v-2}h^2)$, by diagonalizing $z$ and bounding $|\lambda_i|^a|\lambda_j|^{v-2-a}$ by weighted arithmetic means of the endpoint powers against $h_{ij}^2$. This trace is at most $|z|_v^{v-2}|h|_v^2$ by duality. The second derivative from the concave outer power $2/v$ adds a nonpositive term. Rectangular matrices follow by symmetric dilation with off-diagonal blocks $z,z^\top$, whose norm gains $2^{1/v}$ on both sides. Integrate along the line, using continuity of the first derivative at zero. Finally $|x|_r^2/2=\sup_z\{\langle x,z\rangle-|z|_v^2/2\}$. Perturb a maximizer at $y$ by an arbitrary increment and optimize the quadratic lower estimate to get the claimed tangent inequality. The maximizer is unique by strict convexity (1).

For an array $G$ of independent standard normals,
\[
 \mathbb E |G|_v^2\le C p\,m^{2/v} b. \tag{2}
\]
For vectors use Jensen and $\mathbb E|g|^v=(v-1)!!\le v^{v/2}$ by integration by parts. For matrices $|G|_v\le m^{1/v}|G|_\infty$. A maximal $1/4$-separated set on each unit sphere has size at most $9^{\text{dimension}}$ by packing radius-$1/8$ balls, and is a net. Approximating both vectors loses at most half the operator norm. Thus $\Pr(|G|_\infty>t)\le 2\cdot9^{m+b} e^{-t^2/8}$ by the normal MGF. Integrating above $10\sqrt b$ gives the result. The same tail holds for independent centered entries bounded in $[-1,1]$ since convexity bounds their MGF by $\cosh(t)\le e^{t^2/2}$.

## 4. Intermediate upper bound

Only use this construction when the middle power is minimal, $H=H_+<D$, $E\le E_0$. Put
\[
 h=E/(p\sqrt{bH}),\qquad a=(m/h^2)^{1/p}=p^{2/p}(DH/E^2)^{1/p}.
\]
Here $h\le m$, $h\le n$, $p^{2/p}\le3$. If $a\ge1$ use zero. Otherwise $h>\sqrt m\ge1$ and $n\ge2$. The population sampling term in this range is absorbed since $a^p\ge1/h\ge1/n$.

### 4.1 Lift and penalty

Start with $k_0=h$ and repeatedly set $k_{i+1}=\min(m,2^p k_i)$ until $m$. Use variables $x_i$ with $x=\sum x_i$, requiring $|x|_p\le1$. For each $k=k_i$ impose
\[
 |x_i|_r\le R_i=k^{1/r-1/p},\quad
 |x_0|_2\le h^{1/2-1/p},\quad
 |x_i|_\infty\le 2k^{-1/p}\ (i>0).
\]
Call the compact convex lift $K$. Every feasible point lifts by partitioning ordered magnitudes or singular values at $\lfloor k_i\rfloor$. The next magnitude after $\lfloor k_{i-1}\rfloor$ is at most $k_{i-1}^{-1/p}$. Thus no support or singular basis has to be learned privately. Set
\[
 w_i=(k_i/m)^{1/(4p)},\quad W=\sum w_i\le 8,\qquad
 B(u)^2=\sum_i w_i |u_i|_r^2/R_i^2+|u_0|_2^2/h^{1-2/p}.
\]
The geometric bound counts the last possibly short step separately. In particular $B(x)^2\le9$ on $K$. Write $U(u)=\sum_{i>0}u_i$. For differences $u$ of feasible lifts,
\[
 |U(u)|_p^p\le 32^p(m/h) B(u)^r. \tag{3}
\]
Indeed $|u_i|_p\le |u_i|_\infty^{1-r/p}|u_i|_r^{r/p}\le4(B(u)/\sqrt{w_i})^{r/p}$ for $i>0$. With $z=\log(m/h)/p$, summing costs at most $4(1+z/\log 2)\exp(rz/(8p))\le32 e^z$ since $r\le p$.

For phase $j\ge0$, center $c\in K$, use
\[
 Q_j(x)=a256^j B(x-c)^2+
 a4^j(h/m)32^{-p}|U(x-c)|_p^p .
\]
This is strongly convex in $B$ with tangent gap at least $\lambda_j B(x-y)^2/2$, $\lambda_j=a256^j/(v-1)$, by Section 3. Its second term supplies additional midpoint curvature by (1).

### 4.2 Private oracle and optimization

Take $N_j=\lfloor n/2^{j+1}\rfloor$ fresh records for $0\le j\le J=\lfloor\log_2 n\rfloor-1$, so $N_j\ge n/2^{j+2}$. For a single ERM phase use all $n$ records at $j=0$. Let $f_j$ denote the batch empirical loss evaluated at the sum. At a public transcript point, take an individual supporting gradient $g$ of dual norm at most one. Such a support exists also at the boundary, by taking a subsequential limit from interior points, or by the convex Lipschitz extension $\inf_y(f(y)+|x-y|_p)$ over the ball (convexity follows by mixing witnesses).

For block $i$ truncate each magnitude or singular value of $g$ at
\[
 t_i=\min\{1,(2^jh/k_i)^{2/q}\}.
\]
Average those truncated gradients within the batch, then add independent normal entries of standard deviation
\[
 \sigma_i=4 t_i^{1-q/2}\sqrt{T H W/w_i}/(N_j\varepsilon),\qquad
 T=\lceil p m^2/a^2\rceil .
\]
Call the resulting product vector $g_t$ at iteration $t=1,\ldots,T$. Each record's truncated squared Euclidean norm is at most $t_i^{2-q}$. Thus squared sensitivity in noise units summed across blocks is at most $\varepsilon^2/(4TH)$. For clarity, two equal-covariance normal densities with mean distance $s$ in noise units have log likelihood ratio under the first distributed as $s^2/2+sZ$ for standard normal $Z$. Conditional MGF bounds therefore multiply over the adaptive transcript. Its privacy loss exceeds $\varepsilon^2/(8H)+\varepsilon/\sqrt2<\varepsilon$ with probability at most $e^{-H}=\delta$ by the exponential Markov inequality. Integrating likelihoods proves privacy. A changed record affects only one fresh batch directly. Conditional on the common past, later batches use identical data and postprocess that phase, giving the same guarantee overall.

For any comparator $y\in K$, the bias in the linearization at $x$ is at most
\[
 \sum_{i:t_i<1}4 k_i^{-1/p} t_i^{1-q}
 \le 4 a\,2^{-2j/p}\sum_i(k_i/m)^{1/p}
 \le 32 a\,2^{-2j/p}. \tag{4}
\]
In fact the removed nuclear or $\ell_1$ norm is at most $t_i^{1-q}$, while block zero is never truncated. This estimate uses the original subgradient inequality before truncation.

The dual norm satisfies $B_*^2(g)\le\sum_i R_i^2 |g_i|_v^2/w_i$ by Hölder. Conditional second moments obey
\[
 \mathbb E B_*^2(g_t)\le C T a^2 16^j/p=:V_j. \tag{5}
\]
For the signal use $|g_i|_v\le1$ before noise and $\sum R_i^2/w_i\le8m^2$ since $2/r-2/p-1/(4p)\ge1/(4p)$. For noise use (2), $n\varepsilon=ph\sqrt{bH}$ and
\[
 R_i m^{1/v} t_i^{1-q/2}/h
 \le 2^{j(1-2/p)}a(k_i/m)^{1/p-1/v}.
\]
Squaring and dividing by $w_i^2$ leaves exponent $2/p-2/v-1/(2p)\ge1/(2p)$. The batch cost contributes $4^{j+2}$, so (5) follows.

At time $t$ minimize $Q_j(x)+\langle \bar g_{t-1},x\rangle$ on $K$, where $\bar g_{t-1}$ averages earlier vectors with weights $s=1,\ldots,t-1$ (zero initially). Release their weighted iterate average $c_j=\sum t x_t/\sum t$. Let $y_j$ minimize $f_j+Q_j$ exactly, for analysis only. Conditional on the batch and center,
\[
 \mathbb E[(f_j+Q_j)(c_j)-(f_j+Q_j)(y_j)]\le C a 2^{-2j/p},
 \qquad
 \mathbb E B(c_j-y_j)^2\le C p\,256^{-j}2^{-2j/p}. \tag{6}
\]
To prove it set $\ell_t(x)=\langle g_t,x\rangle+Q_j(x)$. Since $x_{t+1}$ minimizes the weighted sum through $t$, induction gives $\sum t\ell_t(x_{t+1})\le\sum t\ell_t(y_j)$ by comparing the previous sum at $x_{t+1}$. Optimality at $x_t$ bounds $\ell_t(x_t)-\ell_t(x_{t+1})$ above by $\langle g_t-\bar g_{t-1},x_t-x_{t+1}\rangle$. Adding the two strong growth inequalities for successive minimizers yields
\[
 B(x_t-x_{t+1})\le 2 B_*(g_t-\bar g_{t-1})/((t+1)\lambda_j).
\]
Here constrained minimality implies quadratic growth by comparing with a segment toward the competitor and taking its initial slope. By (5) and Jensen the expected squared dual difference is at most $4V_j$. Dividing the regret by $\sum t$ costs at most $16 V_j/(\lambda_j T)\le C a16^{-j}$. Conditional noise against $x_t-y_j$ has zero mean. Apply (4) and Jensen, then strong growth for $f_j+Q_j$ to obtain (6). At $j=0,c=0$, the comparator penalty is at most $9a+a\,9^{r/2}$ by (3), proving the ERM assertion.

### 4.3 Population conversion

Use center $c_{-1}=0$, then $c=c_{j-1}$ for phase $j$. For any fixed center, neighboring exact solutions differ by $u$, with $d_0=|u_0|_2$, $d_1=|U(u)|_p$. Write
\[
 A_j=a256^j/h^{1-2/p},\qquad C_j=a4^j(h/m)32^{-p}.
\]
Adding the two objective comparisons at the midpoint and using (1) gives
\[
 A_j d_0^2+2^{2-p} C_j d_1^p\le 2(d_0+d_1)/N_j .
\]
Indeed each solution beats the midpoint, so each objective difference to its competitor is at least twice the midpoint deficit. The changed loss is Lipschitz and $|u_0|_p\le d_0$. Considering the larger distance gives
\[
 d_0+d_1\le 8/(N_j A_j)+ 2(2^p/(N_j C_j))^{1/(p-1)}
 \le C a(128^{-j}+2^{-j/(p-1)}). \tag{7}
\]
For the last inequality use $h\le n$, $h^{-1/p}\le a$, $m/h=a^p h$, and $64^{p/(p-1)}\le64^2$. Replace each record by an independent copy. Exchanging that copy with the original shows that the expected population minus empirical loss at $y_j$ is at most (7), conditionally on the past.

For any comparator $y_{j-1}$ determined by previous batches and randomness (start at a fixed lift of a population optimum), optimality and independence therefore imply
\[
 \mathbb E[F(y_j)-F(y_{j-1})]\le
 C a(128^{-j}+2^{-j/(p-1)})+\mathbb E Q_j(y_{j-1}),
\]
where $F$ uses the sum of the blocks. At $j=0$ the penalty is $O(a)$. For $j\ge1$, (3), (6) and Jensen bound it by
\[
 a256^j C p\,256^{-(j-1)}2^{-2(j-1)/p}
 +a4^j(Cp\,256^{-(j-1)})^{r/2}\le C'pa .
\]
Retaining the decay from (6) is important here. The first term sums to $O(p^2 a)$ since $\sum_{j\ge0}2^{-2j/p}\le1+p/(2\log 2)$. The second sums to $O(pa)$ since $r\ge1$. The sum of (7) is $O(pa)$.

Finally $2^J>n/4$, so $\mathbb E B(c_J-y_J)^2\le Cp n^{-8}$. The expected change in population risk on releasing $c_J$ is bounded by
\[
 h^{1/2-1/p}C\sqrt p\,n^{-4}
 +32(m/h)^{1/p}(Cp n^{-8})^{r/(2p)}
 \le C' \sqrt p\, a ,
\]
using (3), $h\le n$ and $a^p=m/h^2$. This proves the claimed intermediate bound. No uniform convergence over the lifted parameter space was used.

## 5. Linear branches and very small delta

Here is a short sampling proof, also covering $n<m$. For $s=2$ or $p$, set $R_s=m^{1/s-1/p}$, so $|x|_s\le R_s$ and losses are 1-Lipschitz in $|\cdot|_s$. Use
\[
 B_s=D^{1-1/s}H^{1/s}R_s/E,\qquad
 l=\begin{cases}2&n\ge m,\\p&n<m,\end{cases}
 \quad N=R_l n^{-1/l}.
\]
For $H=\log(1/\delta)\le D$, draw from density proportional to $e^{-k V}$ on the domain with
\[
 V=\widehat F+B_s |x|_s^s/R_s^s+N |x|_l^l/R_l^l,\qquad k=D/(1000 B_s).
\]
Omit the $N$ term for ERM. For $H_+=D$ one may instead omit the $B_s$ term and use $k=E/4$, giving pure privacy by oscillation of the changed loss ($\le4/n$). Its cost $4D/E$ matches $P(D)$ after capping.

For completeness, a density proportional to $e^{-U}$ on a compact convex body with midpoint deficit $\kappa|x-y|_s^s$ satisfies for every 1-Lipschitz $g$ and real $t$,
\[
 \log\mathbb E e^{t(g-\mathbb E g)}
 \le \sup_{z\ge0}(|t|z-2\kappa z^s)
 =|t|^{s'}/[s'(2s\kappa)^{s'-1}],\quad s'=s/(s-1). \tag{8}
\]
Indeed, set $C$ to that supremum. The geometric mean of $e^{-U+tg-C/2}$ at $x$ and $e^{-U-tg-C/2}$ at $y$ is bounded by $e^{-U((x+y)/2)}$. Integrating the midpoint inequality gives the product of the first two integrals at most the square of the third. For an elementary justification in one dimension, normalize the first two densities to integrate to one, dividing the third by the geometric mean of their masses. Match equal quantiles by $y=T(x)$ so $T'=f(x)/g_0(T(x))$ for the two normalized densities $f,g_0$. Substitute $(x+T(x))/2$ in the third integral and use $(1+T')/2\ge\sqrt{T'}$ to get at least $\int f=1$. In higher dimensions apply the one-dimensional statement on fibers and induct on the marginal midpoint inequality. The densities here are positive continuous in the interior with interval fibers and bounded support, with marginal continuity in the interior by dominated convergence (convex slice boundaries have measure zero). Endpoints do not affect the integrals. Jensen on the negative tilt now gives (8).

Take neighboring sampling laws $\pi,\pi'$ and apply (8) under $\pi'$ to half the difference of the changed losses with the appropriate sign. By (1), $\kappa=k B_s/(2^s R_s^s)$. Jensen in the likelihood denominator gives for $\alpha>1$
\[
 \log\mathbb E_{\pi'}(d\pi/d\pi')^\alpha
 \le 8 \alpha^{s'} k R_s^{s'}/(n^{s'} B_s^{s'-1})
 =8\alpha^{s'}\varepsilon^{s'}/(1000 H^{s'-1}).
\]
At $\alpha=1+2H/\varepsilon\le3H/\varepsilon$ this is at most $H$. Markov under $\pi$ gives privacy loss above $\varepsilon$ with probability at most $e^{-H}$. Both orders are valid.

For utility, subtract $\min V$ and write $Z(k)=\int e^{-k V}$. Contracting the domain toward a minimizer by a factor $t\in(0,1)$ yields $Z(k)\ge t^D Z(kt)$. Taking the left derivative at one gives $k\mathbb E V\le D$. Restore the minimum and compare to a feasible optimum. The added penalty costs at most $B_s+N$.

For SCO define $W$ as the supremum of differences of expectations of 1-Lipschitz tests in $|\cdot|_l$ under neighboring laws. Jensen under $\pi$ applied to the exponential tilted by $d\pi'/d\pi$ and (8) imply $\mathrm{KL}(\pi\|\pi')\ge2\kappa W^l$ by optimizing the tilt, now $\kappa=kN/(2^l R_l^l)$. The sum of both KL divergences is at most $2k W/n$ by cancellation of the normalizers. Thus $W\le(2^l R_l^l/(nN))^{1/(l-1)}\le4N$. The independent replacement identity of Section 4 bounds expected generalization by $W$. Selecting the better $s$ gives both linear branches. Output zero whenever the trivial bound is better.

## 6. Nonprivate lower bound

Let $k=\min(n,m)$ and draw a uniform sign vector $\theta$ of length $k$. Each datum selects a uniform diagonal coordinate $i\le k$ (ordinary coordinate for vectors) and returns sign $Y$ with mean $\tau\theta_i$, $\tau=\sqrt{k/n}/10$. Use loss $-Yx_i$. The optimum value is $-\tau k^{-1/p}$ by equal signed magnitudes. Indeed diagonal projection contracts every Schatten norm by averaging matched sign flips on rows and columns, killing off-diagonal entries (use independent extra signs on surplus columns).

Let $b_i$ be the posterior mean of $\theta_i$. Its expected absolute value is the total variation distance between data laws conditioned on the two signs, by the density formula. Even revealing all other signs, one observation has affinity (integral of the square root of the product of densities) $1-(1-\sqrt{1-\tau^2})/k\ge1-\tau^2/k$. Affinities multiply, and Cauchy–Schwarz on the difference of squares bounds total variation by the square root of one minus squared affinity. Hence $\mathbb E|b_i|\le\sqrt{2n\tau^2/k}<1/6$. The best posterior gain is at most $\tau\mathbb E|b|_q/k\le\tau k^{-1/p}(1/6)^{1/q}$. This proves $\Omega(N)$ for every algorithm.


## 7. A logarithmic sparse lower bound for SCO and ERM

This section gives the same lower rate for the two experiments without subtracting a statistical error from an empirical bound. The numerical constants are deliberately very conservative.

### 7.1 Parameters and small cases

There is always a scalar lower bound $c\min(1,1/E)$ on the first coordinate. For SCO use a sign $\pm$ fixed by the distribution and a signed unit linear datum with probability $\rho=.01\min(1,1/E)$, zero otherwise. Conditional on $K$ active positions, the two datasets differ in $K$ entries. Iterating privacy gives multiplicative factor $e^{K\varepsilon}$ and additive $\delta\sum_{l=0}^{K-1}e^{l\varepsilon}$. With probability at least $.99$, $K\varepsilon\le1$ by Markov, and then the additive error is at most $en\delta$. For ERM use $\min(n,\lfloor1/\varepsilon\rfloor)$ active positions and the same two signs. In either case testing by the output coordinate sign has sum of error probabilities at least $(1-en\delta)/e$ on these positions, by the privacy inequality for the positive decision. Each mistake loses at least the active fraction (population probability for SCO). This covers $D<10^{48}$ or $n<10^8$ up to universal constants, since $P\le\min(1,D/E)$ and $E\le n$.

Otherwise let
\[
 H_0=\min(H_-,D/10^{48}),\quad
 s=\left\lceil\min\left(m,\max\left(1,10^{48}H_0/b,m^2 b H_0/E^2\right)\right)\right\rceil,\quad
 M=\left\lceil10^{-14}D/\sqrt{s b H_0}\right\rceil .
\]
If $M>n$, reset $s=m,M=n$. Write $u=sb$, and
\[
 \gamma_0=10^{-22}\min(1,(D/E)\sqrt{H_0/u}).
\]
For SCO use $\gamma=\gamma_0$. For ERM let $t=\max(1,\lfloor n\gamma_0/M\rfloor)$ and $\gamma=tM/n$, so $\gamma_0/2\le\gamma\le1$.

Here are useful checks. We have $1\le H_0\le D/10^{48}$, $u\ge10^{48}H_0$, and
\[
 M\ge10^8D/u,\qquad M\le 2\cdot10^{-14}D/\sqrt{uH_0}
 \tag{9}
\]
in the ordinary case. The first inequality uses $10^{-14}\sqrt{u/H_0}\ge10^{10}$, the second uses $D/\sqrt{uH_0}\ge10^{24}$. In the reset case the first still holds. For the second, observe that if $s<m$ before reset then $m^2 b H_0/E^2\le s$, so $D/\sqrt{sbH_0}\le E/H_0$ and $M\le2\cdot10^{-14}E/H_0<n$. Thus a reset actually requires $s=m$ already, proving the second bound there too. In that case $E\le n<2\cdot10^{-14}\sqrt{D/H_0}$ and $\gamma_0=10^{-22}$.

In all cases
\[
 \gamma(s/m)^{1/p}\ge c P(H_-). \tag{10}
\]
To see this first use $H_0$ and omit $10^{48}$ in the definition of $s$ and ignore rounding. The resulting real $s_*$ is $m$ in the capped range, $m^2 b H_0/E^2$ in the intermediate range, and $\max(1,H_0/b)$ in the linear range. Substitution gives $P(H_0)$ exactly for the product without $10^{-22}$. Enlarging $s_*$ by at most $2\cdot10^{48}$ loses at most its square root as a factor. Also $P(H_0)\ge10^{-24}P(H_-)$ by comparing powers. These very small constants have no dependence on $p$ or the parameters.

### 7.2 Random population and utility implication

Let $P$ have independent uniform $[-1,1]$ entries in the ambient array. Conditional on $P$, generate $M$ independent prototypes $Z_l$. Each selects $s$ distinct uniform rows (coordinates for vectors) and fills those entries by independent signs of means $P_{ij}$, setting other entries to zero. Let $I_l$ denote the selected entries. Put $\widetilde Z_l=Z_l$ if $|Z_l|_\infty\le40\sqrt b$, and zero otherwise. The active loss is
\[
 -\langle \widetilde Z_l,x\rangle/(40\sqrt b\,s^{1/q}).
\]
It is 1-Lipschitz by rank or support. In SCO, condition on the codebook and draw each sample independently, zero with probability $1-\gamma$, otherwise a uniform prototype. In ERM include exactly $t$ copies of each prototype and pad with zeros. In both cases the *target objective* uses the uniform prototype average times $\gamma$, even though only SCO samples from it.

Set $W=m^{1/p}\sqrt b\,\hat x$ for the output and $A=m\sum_l\widetilde Z_l/(sM)$. Then $|W|_2\le\sqrt D$ and the objective at the output is
\[
 -\frac{\gamma}{40}(s/m)^{1/p}\langle A,W\rangle/D.
\]
Without deletion, $A$ has conditional mean $P$ and mean squared Frobenius deviation at most $(m/s)^2u/M\le10^{-8}D$ by (9). Unconditionally the selected signs of a single prototype are independent unbiased signs. The net bound in Section 3 gives deletion probability at most $2\cdot9^{2b}e^{-200b}$ in matrices and zero for vectors. The expected normalized Frobenius cost of deletion is at most $\sqrt{m/s}$ times that probability, below $10^{-8}$ since $m\le b$ for matrices. Hence $\mathbb E|A-P|_2/\sqrt D\le.00011$.

A feasible comparator in scaled coordinates is $W=P/20$ on $|P|_\infty\le20\sqrt b$ and zero otherwise, by the rank bound. Its expected normalized inner product with $P$ is at least $(1/3-10^{-8})/20$ by the same net estimate. Therefore if expected excess is below $.001\gamma(s/m)^{1/p}/40$, comparison and the two deviation costs give $\mathbb E\langle P,W\rangle>.015D$. Clip each entry of $W$ to $[-1000,1000]$ to form $V$. This costs at most $|W|_2^2/1000$ in inner product with $P$. Thus
\[
 2\mathbb E\langle P,V\rangle>.028D. \tag{11}
\]

### 7.3 Tracing with random or deterministic repetitions

Define $X_l=\langle V,(Z_l-P)_{I_l}\rangle$, with zeros outside the mask. Then
\[
 \sum_l\mathbb E X_l=2\mathbb E\langle P,V\rangle. \tag{12}
\]
Indeed condition on masks, sample indices, other parameter entries and integrate out signs and algorithm randomness. For a given entry with parameter $z$, differentiating its expected output entry multiplies the sign likelihood by $\sum_{l:\text{entry selected}}(Z_{l,\text{entry}}-z)/(1-z^2)$. The expectation is a polynomial in $z$ because the sign array is finite. Integrate its derivative against $(1-z^2)/2$ on $[-1,1]$ and integrate by parts. The zero boundary term gives (12). The deletion and output clipping are parameter-independent functions of the realized data.

Fix a prototype, condition on the parameters, masks, all other prototypes and the sample indices, and let $K$ be its multiplicity. Replace all its occurrences by zero. Under this reference experiment $X_l$ has mean zero and two one-sided tails bounded by $\exp(-z^2/(2\sigma^2))$ for $z\ge0$, with $\sigma=1000\sqrt u$. Indeed the reference output is independent of the selected signs. Each centered sign has log MGF with second derivative equal to the variance of a tilted sign, at most one, so integrate twice and multiply. Always $|X_l|\le2D$ by Cauchy–Schwarz. With $x=K\varepsilon$, $\Delta_K=\delta\sum_{i=0}^{K-1}e^{i\varepsilon}$, the actual conditional expectation satisfies
\[
 \mathbb E X_l\le 10\sigma\sqrt x+4D\Delta_K . \tag{13}
\]
Both event inequalities transfer after averaging over the prototype signs, since for fixed signs the score event is a fixed test. For $0\le x\le1$ transfer the positive part forward and the negative part backwards. The reference expectations agree and are at most $\sigma$ by the variance bound. Thus the cost is at most $(e^x-e^{-x})\sigma+4D\Delta_K$. For $x>1$ integrate the positive tail only up to the bound $2D$, splitting at $2\sigma\sqrt x$. Beyond the split the exponential term is at most $e^{-z^2/(4\sigma^2)}$, whose integral is at most $2\sigma$. This proves (13).

In both models $\sum_l\mathbb E K_l=n\gamma$. Thus the first terms of (13) sum to at most $10^4\sqrt{u M E\gamma}$. When $\gamma\le\gamma_0$, (9) makes this at most $10^4\sqrt{2\cdot10^{-36}}D$. For ERM with $t=1$ it is at most $10^4\sqrt u\,M\le2\cdot10^{-10}D$. These cover all possibilities.

For ERM with $t=1$, $\sum_l\Delta_{K_l}=M\delta\le1/400$. For $t>1$, $t\varepsilon\le10^{-8}H_0$ by the unrounded lower bound on $M$ (reset implies $t=1$). The sum is at most $n\gamma_0\delta e^{10^{-8}H_0}\le10^{-22}$. For SCO each $K$ is binomial with success probability $\gamma_0/M$. The binomial generating function gives
\[
 \sum_l\mathbb E\Delta_{K_l}
 \le n\gamma_0\delta\exp(2 E\gamma_0/M)
 \le n\gamma_0\delta\exp(2+2\cdot10^{-8}H_0)\le 10^{-20}.
\]
Here bound the sum for $K$ by $K e^{(K-1)\varepsilon}\delta$ when positive, use $e^\varepsilon-1\le2\varepsilon$, and in the reset case $M=n$. Consequently (13) sums to less than $.011D$, contradicting (11)–(12). By averaging there is a fixed population or dataset incurring the claimed loss. Combine (10) with Section 6 via the maximum of the two lower bounds.

## 8. Part A and limits

A consequence for the unconstrained initial-gap problem is a lower bound with $H_-$. Use the Euclidean vector case $p=2$ of Section 7. For data $|g|_2\le1$ define
\[
 f(w;g)=\tfrac12\left(\psi(|w|_2)-\langle g,w\rangle\right),\qquad
 \psi(r)=\begin{cases}r^2/2&r\le1,\\ r-1/2&r>1.\end{cases}
\]
The gradient is $(\Pi_{B_2}w-g)/2$. The projection is nonexpansive by adding the two nearest-point variational inequalities and applying Cauchy–Schwarz. Each loss is 1-Lipschitz, $1/2$-smooth and the initial gap at zero is at most $1/4$ for every mean $\mu$, since the optimum is attained at $\mu$. There is no Lipschitz Hessian at the join. Normalize the projected output to a maximizing unit vector, choosing zero at zero. Its excess in maximizing the true mean inner product is at most twice the distance from the projected output to the mean, by comparing the two linear optima. That is at most four times the gradient norm. This works unchanged with the empirical mean. Consequently the expected stationarity lower bounds at unit parameters are
\[
 \Omega(\min(1,\sqrt{dH_-}/E))\quad\text{for ERM},\qquad
 \Omega(\min(1,n^{-1/2}+\sqrt{dH_-}/E))\quad\text{for SCO}.
\]
This is a transfer from a convex subclass. It leaves the polynomial exponents open. In particular a universal lower bound of order $(\sqrt d/E)^{1/2}$ would conflict with known upper bounds in some regimes. In the $\Delta$-only model the supplied Paper 11 also gives population alternatives $\widetilde O(\sqrt{d/n}+(\sqrt d/E)^{2/3})$ and $\widetilde O(n^{-1/2}+(\sqrt d/n)^{2/5}+(\sqrt d/E)^{2/3})$ at unit parameters. I have not independently certified all of Paper 11. Oracle-complexity lower bounds alone do not control arbitrary data-access algorithms.

### Edge and scope audit

* $n<m$ selects $n^{-1/p}$, $n\ge m$ selects the Euclidean statistical term. Low-dimensional privacy $E\ge E_0$ forces $n\ge m$. The intermediate argument only needs $n\ge h$ and hence works on either side. $E\le\sqrt{DH}$ uses the trivial cap for that choice of log. At equality the two adjoining expressions agree.
* $m=1$ makes every matrix norm Euclidean, and the linear Euclidean branch meets the cap at $\sqrt{bH}$. $m=b=1$ gives $H_\pm=1$. At $p=2$ the privacy terms coincide before capping. At $p=\infty$ the vector answer follows separately from the pure sampling branch with quadratic statistics when $n\ge d$ and zero otherwise, and the lower argument with $q=1$ and exponent $1/p=0$. The finite-$p$ proof does not give a dimension-free constant by taking a limit of $p^2$.
* For $\log(1/\delta)\ge D$ the upper switches to pure privacy. For $\log(1/(n\delta))\ge D$ the lower also saturates. For larger $\delta$ than the theorem allows, or $\varepsilon>1$, no matching assertion is made. Neither the $p<2$ questions in Problem 28 nor the nonconvex polynomial gaps have been closed here.
* The companion [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-08/astra/verify.py) checks identities, inequalities and small instances. Numerical tests do not certify universal privacy or replace the proofs.

