# Causal discrepancy, reconstruction trees, and a fourth-root barrier

Research note, 16 December 2026. **Partial resolution.** The input domain is part of the theorem.

* For a fixed causal matrix, on the full binary cube at constant privacy, or on a translation-rich domain with general event or user directions, the usual two ellipsoid objectives work against **all** mechanisms. No extra causal factor is needed. A single overlap argument works even for constant failure probability.
* On the binary cube at shrinking privacy, I get a weighted squared-error characterization by a convex program with a bias term. For simultaneous error I give a sharp family of separations, even against all mechanisms with affine mean. A sparse promise can give a polynomial separation at constant privacy.
* For arbitrary finite causal problems I give an exact recursive cone criterion for simultaneous success, and a factor-two criterion for moment risks. These use only the adjacency graph, the filtration and pairwise answer distances. They are exponential or worse. They give a formal structural test, **not** an efficient discrepancy theory.
* For event-level turnstile distinct counting I prove a fourth-root ceiling on **all normalized secants around each stream**, and a separate ceiling on approximate affine cube reductions. The full finite criterion lies between the fourth and third roots up to logs. I cannot close this gap. A local ellipsoid chosen with knowledge of the private stream does not certify privacy.

I make no priority claim for the arguments below. Section 8 distinguishes external results from the proofs here.

## 1. Models and geometry

Write the whole vector of true answers as $f(x)\in\mathbb R^m$, with a public release time for each scalar row. Its past depends only on the past of the input. All mechanisms have arbitrary state, can use bias, and are required to be causal only for upper bounds unless specified. There is no state leakage. For every directed neighbor pair, transcript laws satisfy $P_x(S)\le e^\varepsilon P_y(S)+\delta$ on every measurable set. The edge relation is symmetric. Default accuracy and privacy use streams fixed in advance. Section 2 gives the adaptive Gaussian guarantee and Section 5 discusses adaptive finite games.

For error $e=Y-f(x)$ and nonnegative weights $w$ summing to one use

$$
R_w=\sup_x(\mathbb E\sum_i w_i e_i^2)^{1/2},\quad
R_* = \sup_{x,i}(\mathbb E e_i^2)^{1/2},\quad
R_\infty=\sup_x(\mathbb E\max_i |e_i|^2)^{1/2}.
$$

Uniform weights give RMSE. Multiply by $\sqrt m$ for root expected total squared error. The simultaneous radius $r_\beta$ requires $\Pr(\max_i|e_i|\le r)\ge1-\beta$ on every stream. Expected norm and root second moment are different. Constant-success lower bounds imply expected-norm lower bounds by Markov. All optima below are infima. Ignore zero-weight rows in objectives, retaining their release dates if needed.

For a matrix $B$ of answer directions $b_j$ put
$$
G_w(B)^2=\inf_{C\succeq b_j b_j^\top\ \forall j}\sum_i w_i C_{ii},
\qquad G_*(B)^2=\inf_{C\succeq b_j b_j^\top\ \forall j}\max_i C_{ii}.
$$
Require $C\succeq0$. These are normalized $\gamma_F$ for uniform weights and $\gamma_2$, respectively. Indeed $C=LL^\top$ dominates $bb^\top$ iff $b=Lr$ with $\|r\|_2\le1$. In an eigenbasis of C, b must vanish in its kernel and the sum of squared coordinates divided by the positive eigenvalues must be at most one, by Cauchy–Schwarz and its equality case. Thus these are factorizations with right columns of norm at most one and weighted RMS or maximum left row norm. This proves convexity by orthogonally concatenating two factorizations, scaling both sides by square roots of mixing weights. Restriction decreases the costs for retained rows with their original weights. A useful lower bound on $a\times b$ matrices is
$$
G_*\ge G_{\rm unif}\ge \|B\|_{\rm nuc}/\sqrt{ab}.
$$
Indeed pairing $LR$ with the partial isometry from the SVD costs at most $\|L\|_F\|R\|_F$ by Cauchy–Schwarz. In particular a square Hadamard matrix of order n has both costs $\sqrt n$ by taking $R=I$. Sylvester matrices exist for every power of two by replacing H by $[H,H;H,-H]$ starting at 1.

## 2. A common covariance theorem

**Lemma (overlap).** Let $a=e^\varepsilon$. Neighbor laws have common submeasure $P\wedge Q$ of mass at least $h=2(1-\delta)/(1+a)$. Take densities relative to their sum, let S be where the first is larger and add the two privacy inequalities on S and its complement in opposite directions. This gives $1+\mathrm{TV}\le a(1-\mathrm{TV})+2\delta$. Restrict the submeasure to outputs good on both inputs, each with failure at most $\beta$. Its mass is at least $h-2\beta$. If $C_x$ is the **uncentered** second moment of error times the good indicator, then
$$
2(C_x+C_y)\succeq(h-2\beta)(f(x)-f(y))(f(x)-f(y))^\top. \tag{1}
$$
This follows by integrating $(u-v)^2\le2u^2+2v^2$ in each test direction. For moment risk use all outputs and $\beta=0$.

**Theorem 1.** Suppose for each j there is a distribution on oriented neighboring pairs with constant answer difference $b_j$, and their endpoint marginals averaged together equal a common distribution $\pi$. Then
$$
R_w\ge\tfrac12\sqrt h\,G_w(B),\quad
R_\infty\ge R_*\ge\tfrac12\sqrt h\,G_*(B),\quad
r_\beta\ge\tfrac12\sqrt{(h-2\beta)_+}\,G_*(B).
$$
Average (1). The same $4\mathbb E_\pi C_x$ dominates every scaled outer product. For a high-probability weighted Euclidean radius the same assertion holds with $G_w$. For variable differences replace each outer product by its pair expectation. Marginal domination by $K\pi$ costs $\sqrt K$. This lemma uses no linearity, unbiasedness, causality or density of the mechanism on Euclidean space.

**Full cube.** For $f(x)=Ax$, $x\in\{0,1\}^n$, independently uniform other bits and a flip at j give the same uniform endpoint law. Take $B=A$. The same lower bound holds on $[0,1]^n$ under single-coordinate changes of size at most one. For any full product of two possible user histories per named user with additive contributions, columns are the two-trajectory differences. More choices per user need not give a common endpoint law across all directions.

**Translation-rich version.** Take any finite set D of legal add/remove directions, including whole user histories. Assume every finite box of nonnegative integer combinations of these directions can be placed by a common translation in the domain, with each unit step legal. This includes $\mathbb Z^n$ for integer directions and $\mathbb R^n$ for real directions, as well as unconstrained histogram additions. Take $B=AD$ (directions as columns). For $0\le\varepsilon\le1$, $0\le\delta\le1/10$, $s=\varepsilon+\delta>0$, all the lower bounds hold with a constant times $G/s$ for $\beta\le1/20$. Indeed take $k=\max(1,\lfloor 1/(4s)\rfloor)$, so $k\gtrsim1/s$. Composition along a length-k path gives parameters $k\varepsilon\le1$ and $\delta\sum_{j<k} e^{j\varepsilon}\le 1/4\cdot e^{1/4}$ for $k>1$ and at most $1/10$ for $k=1$. The overlap still exceeds $2\beta$ by a constant. Use uniform coefficient vectors in $\{0,\ldots,2k-1\}^{|D|}$, pairing the lower half with the upper half in coordinate j. Pushforward handles collisions. Differences are $k b_j$. With both parameters zero take arbitrary k. For arbitrary bounded D the finite-subset result extends by compactness of bounded-diagonal PSD matrices (positive weights, or the retained submatrix). For weighted objectives one can extend a retained factorization to ignored rows with arbitrarily small extra cost by adding a small full-dimensional slack to the right map and scaling the old right map down, for bounded **input** directions and linear A. Equivalently release constants on ignored rows.

**Upper bound and causality.** Use D containing all legal differences, or whose symmetric convex hull contains them. For the cube take the coordinate basis. Draw a single Gaussian with covariance $\sigma^2 C$ independently and release $Ax+$ its corresponding rows on schedule. For $0<\varepsilon\le1,0<\delta<1/2$ one may take
$$
\sigma=\min\{4\sqrt{\log(2/\delta)}/\varepsilon,\ 1/\delta\}.
$$
For the second choice the TV between two standard normal translates at distance d is at most $d/\sqrt{2\pi}$ by integrating the derivative along their shift. For the first choice the privacy loss under the first law has mean $d^2/2$ and variance $d^2$ with $d\le1/\sigma$ after whitening on the support. The Gaussian tail bound $\Pr(Z>u)\le e^{-u^2/2}$ follows by exponential Markov and completing the square. Thus loss exceeds $\varepsilon$ with probability at most $\delta$, sufficient by integration. The second choice also works for $\varepsilon=0$. This gives
$$
R_w\le\sigma G_w,\quad R_*\le\sigma G_*,\quad
R_\infty\le\sigma G_*\sqrt{2\log(2m)+2},\quad
r_\beta\le\sigma G_*\sqrt{2\log(2m/\beta)}
$$
as achievable limits, optimizing separately. Integrate the union tail above $2\log(2m)$ for the third inequality.

In particular the requested polylog equivalence holds for fixed positive $\varepsilon\le1$ on full binary streams and for variable privacy on translation-rich streams when $\log(1/\delta)$ is polylogarithmic in problem size. The assertion concerns a **known** matrix with any number of rows per date. For event columns one can even make both factors causal. Gram–Schmidt the left row vectors in release order, dropping dependencies. A new basis coordinate first appears at its creation time, and every future input column is orthogonal to the span already created because A vanishes there. Project right columns into this basis. Neither cost increases. No memory bound follows.

**Lemma (adaptive Gaussian privacy).** Let $w(x)$ be any fixed measurable causal vector map, possibly nonlinear. Each row is determined by the input available at its release. Fix $C=LL^\top$ with L lower triangular and positive diagonal. Given the common transcript at strictly earlier dates, a strategy chooses the next two inputs, with final streams adjacent or equal on every path. Fix its coins. Suppose for every common transcript y,
$$
\|L^{-1}(w(x^0(y))-w(x^1(y)))\|_2\le1.
$$
Then releasing $w(x)+\sigma LZ$ on schedule with independent standard normal innovations $Z_i$ is $(\varepsilon,\delta)$-private against this strategy with either calibration above.

**Proof.** In world b recover $z^b(y)=L^{-1}(y-w(x^b(y)))/\sigma$ one coordinate at a time. Given $y_{<i}$, the conditional mean is $w_i(x^b(y))+\sigma\sum_{j<i}L_{ij}z_j^b(y)$ and the standard deviation is $\sigma L_{ii}$. Thus the joint density is the product of standard normal densities at $z_i^b$ divided by $\prod_i\sigma L_{ii}$, even for discontinuous strategies. Under world zero, $z^0=Z$ and
$$
\log(p_0/p_1)=\sum_i d_i Z_i+\tfrac12\sum_i d_i^2,\qquad
d=z^1-z^0=L^{-1}(w(x^0(Y))-w(x^1(Y)))/\sigma.
$$
Triangularity makes $d_i$ predictable, and $V=\sum_i d_i^2\le\sigma^{-2}$ pathwise. Conditioning successively on the past shows that the partial products of $\exp(\lambda d_i Z_i-\lambda^2 d_i^2/2)$ form a mean-one martingale. Consequently $\Pr(\sum_i d_i Z_i>u)\le e^{-\sigma^2u^2/2}$ for $u>0$. At the first scale $V/2\le\varepsilon/2$, so the probability of loss above $\varepsilon$ is at most $\delta$. Under world one, $\log(p_0/p_1)=\sum_i d_i Z_i-V/2$, so the identity at $\lambda=2$ gives $\mathbb E_1[(p_0/p_1)^2]\le e^{1/\sigma^2}$. At the second scale TV is at most $\sqrt{e^{\delta^2}-1}/2\le\delta$ by Cauchy–Schwarz. Reverse worlds and average over strategy coins. The error relative to w is pathwise the original noise vector.

For $w(x)=Ax$ the ellipsoid condition gives the hypothesis. For singular C use $C+\tau I$ with $\tau>0$, preserving domination and approaching the stated costs as $\tau\downarrow0$. This argument assumes a fixed workload.

**Checks.** For prefixes $P_n$, pad to $2^h$ and represent each prefix by at most $h+1$ disjoint dyadic intervals, each input belonging to $h+1$ nodes. This gives $G_*\le h+1$. The inverse is the first-difference matrix D. The tridiagonal $D^\top D$ has diagonal $2,\ldots,2,1$ and off-diagonal $-1$. Substitution of $v_j=\sin(j\theta)$ with $v_0=0,v_{n+1}=v_n$ gives $\theta=(2k-1)\pi/(2n+1)$ for $1\le k\le n$, all distinct eigenvalues $4\sin^2(\theta/2)$. The nuclear bound gives $G_{\rm unif}\gtrsim\log(1+n)$ by the harmonic sum. For windows of width b between 1 and n, use blocks of b, a suffix and a prefix, for $O(\log(1+b))$. First b rows and columns give the maximum lower bound. Restrict to each complete diagonal block separately in any normalized factorization and sum squared row costs for the RMS lower bound (complete blocks cover at least half the rows). Direct sums have maximum $G_*$ and weighted quadratic mean $G_w$ of the corresponding block costs by restriction and orthogonal concatenation. This proves rates for the geometry, not exact DP constants.

**Where hypotheses matter.** If the whole input is in the Euclidean unit ball and adjacency allows any pair at distance at most one, $A=I_n$ admits zero release at RMSE $1/\sqrt n$, whereas the ellipsoid for all unit shifts has RMSE one. In fact (1) at 0 and a basis vector gives matching order. For an unbounded Euclidean domain with unit-ball adjacency the ellipsoid is $AA^\top$ since domination in each test direction is exactly $v^\top C v\ge\|A^\top v\|^2$. If one user owns all bits and any two histories are adjacent, (1) and the trivial fixed center give the answer diameter up to constants for either norm. For the identity on the cube, the difference set contains all signs, with both G costs $\sqrt n$ (average the squared whitened lengths, or restrict to Hadamard orders), while the midpoint has simultaneous error $1/2$. For sparse binary inputs of weight at most one and a Hadamard workload released at the end, every column is legal from zero but zero release costs one, sharp by (1). Exact additive data-independent noise still costs $\Omega(\sqrt n)$ in RMSE by (1) because its error second moment is common.

Pure DP has a different obstruction. On $\mathbb Z^m$ take identity release and all integer unit-cube shifts in $\ell_\infty$. The G costs are $\sqrt m$ (use $C=mI$ and $\mathrm{tr}(C^{-1})\le1$ by averaging signs). At points $k\{\pm1\}^m$ balls of simultaneous radius less than k are disjoint, and each requires probability at least $(1-\beta)e^{-k\varepsilon}$ at zero. Taking $k=\lfloor m/(2\varepsilon)\rfloor$ contradicts total mass for large m. Noise of density proportional to $e^{-\varepsilon\|z\|_\infty}$ is private by the triangle inequality and has mean radius $m/\varepsilon$ and second moment $m(m+1)/\varepsilon^2$ by integrating cube shells. Hence the approximate theorem cannot simply drop $\delta$.

## 3. Shrinking privacy on the full binary cube

Here is a stronger squared-error result. Define $W=\mathrm{diag}(w)$ and
$$
D_w(E)^2=\max_{Q\succeq0,\ \mathrm{diag}(Q)=1}\mathrm{tr}(W E Q E^\top),\qquad
J_s(A)=\inf_{B\ \mathrm{causal}}\max\{G_w(B)/s,D_w(A-B)\}.
$$
Causality means the same public future zeros, without any further sparsity constraints. This is a convex optimization, with a semidefinite maximization for the bias. It upper bounds the weighted norm of $Eu$ on all signs u by rank-one Q and hence on the cube by convexity.

**Theorem 2.** For $0<\varepsilon\le1$, $0<\delta\le1/10$, on the full bit cube, take the infimum **over causal $(\varepsilon,\delta)$-private mechanisms** with the given release schedule. Then
$$
c J_{\varepsilon+\sqrt\delta}(A)\le \inf R_w\le
(1/2+\varepsilon\sigma)J_\varepsilon(A).
$$
Thus for $\delta\le\varepsilon^2$ this characterizes the risk up to the Gaussian calibration. The lower bound includes pure privacy. For the upper bound release $A\mathbf1/2+B(x-\mathbf1/2)$ plus Gaussian noise for B. The bias is bounded pathwise, even under adaptive inputs.

**Offline corollary.** Both inequalities hold over offline mechanisms with $J_s^{\rm offline}$ defined by allowing arbitrary B throughout. The proof then omits the future-zero restriction, and the offline release uses the full fixed input.

**Proof of lower bound.** Delete zero-weight rows. For any neighboring laws P and P' of a scalar observation with means u and v, write $H^2=\int(\sqrt p-\sqrt{p'})^2$. On $p\ge p'$ split the root difference at $e^{\varepsilon/2}\sqrt{p'}$ using positive parts. Squaring gives an integral at most $2(e^{\varepsilon/2}-1)^2+2\delta$ there since $(\sqrt b-\sqrt a)^2\le b-a$ for $b\ge a$ and $\int(p-e^\varepsilon p')_+\le\delta$. Reverse on the other half. Subtract the midpoint of the means and use Cauchy–Schwarz on the density difference factored into root difference and sum to get
$$
(u-v)^2\le 2H^2(\mathrm{Var}_P+\mathrm{Var}_{P'}+(u-v)^2/2).
$$
For $H^2\le1/2$ absorb the last term. Otherwise $\tau=\varepsilon+\sqrt\delta$ is bounded below, and common mass h applied to deviations from the two means gives the same conclusion
$$
(u-v)^2\le C\tau^2(\mathrm{Var}_P+\mathrm{Var}_{P'}). \tag{2}
$$

Fix any correlation matrix $Q=VV^\top$ with unit rows $v_j$. Draw a standard Gaussian vector g of the corresponding dimension, then conditionally independent bits X with probabilities $p_j=p(v_jg)$ for logistic $p(t)=(1+e^{-t})^{-1}$. Let $c_0=\mathbb E p'(Z)>0$ for a standard scalar normal. Write $\mu(x)=\mathbb E[Y\mid x]$, $S=\mathbb E\mathrm{Cov}(Y\mid X)$, and define
$$
B_{:j}=c_0^{-1}\mathbb E_{g,X_{-j}}[p'_j(\mu(X_{-j},1)-\mu(X_{-j},0))].
$$
The jth bit is set in its own position. Causality forces the required zeros. In direction u, Jensen with weights $p'_j/c_0$, then (2) and $p'_j=p_j(1-p_j)\le\min(p_j,1-p_j)$ give
$$
(u^\top B_{:j})^2\le C\tau^2 u^\top S u/c_0.
$$
Since $\mathrm{tr}(WS)\le R_w^2$, $G_w(B)\le C'\tau R_w$. Gaussian integration by parts gives
$$
c_0(B-A)V=\mathbb E[(Y-AX)g^\top].
$$
Indeed differentiate the finite product expectation of $\mu(X)-AX$ in each Gaussian coordinate, differentiating one bit probability at a time. Integrating against the normal density moves the derivative onto that density with vanishing boundary terms since the conditional means are bounded on a finite cube. The Gaussian coordinates are orthonormal in mean square, so the weighted squared Frobenius norm on the right is at most $R_w^2$ by orthogonal projection. Thus for **each** Q some B in the same compact convex cost ball makes $\mathrm{tr}(W(A-B)Q(A-B)^\top)\le R_w^2/c_0^2$.

For completeness, one B works simultaneously. If the sublevel sets had empty intersection, compactness yields a finite offending list of Q's. The attainable vectors of losses on this list plus the positive orthant form a closed convex upward set by convexity and compactness. Its nearest point to the constant target vector strictly separates that target by the vector from target to nearest point (differentiate squared distance along segments). The separating normal has nonnegative entries by upward closure. Normalize to sum one. The mixture of the offending Q's then contradicts the preceding single-Q assertion. Compactness of the cost ball follows from positive weights and bounded PSD diagonals. This proves the theorem. The same proof applies to $[0,1]^n$ by restriction and the same upper bound. It does **not** interchange adversarial row weights and adversarial inputs for simultaneous loss.

**Why the distinction matters.** For uniform weights, $s=1/\sqrt n$ and $n=2,4$, we have $J_s^{\rm causal}(P_n)>J_s^{\rm offline}(P_n)$. To see this take
$$
M_2=\begin{pmatrix}1&-1\\1&1\end{pmatrix},\qquad
M_4=\begin{pmatrix}1&-1&0&0\\1&1&-2&0\\1&1&1&-1\\1&1&1&1\end{pmatrix}.
$$
The maximum absolute row sums of $M_n M_n^\top$ are $d=2,6$ respectively, so $\|M_n\|_{op}^2\le d$. For causal B, $\langle M_n,B\rangle=\mathbf1^\top B\mathbf1$. If its objective is t, the nuclear inequality gives $|\langle M_n,B\rangle|\le\sqrt d\,n s t$, and testing $Q=\mathbf1\mathbf1^\top$ gives $|\mathbf1^\top(P_n-B)\mathbf1|\le nt$. Thus $t\ge(n+1)/(2(1+s\sqrt d))$, giving $3/4$ and $5/(2+\sqrt6)$ respectively.

Offline take $B=uv^\top$ with $(u,v)=((1,1)/2,(1,1))$ or $((2,5,6,7)/10,(1,1,1,2/5))$ respectively. Since $\|v\|_\infty\le1$, the squared factor cost after division by s is at most $\|u\|^2$. With $E=P_n-B$, the squared bias cost is at most $\sum_{ij}|(E^\top E)_{ij}|/n$ since $|Q_{ij}|\le1$. The two squared objectives are therefore at most $1/2$ and $1.1386$ respectively, strictly below the squared causal bounds. These examples separate the programs without asserting a gap of the same size for optimal private risks.

## 4. A sharp nonlinear separation for simultaneous error

Let $A=H_n$ be Sylvester, all n rows due when the last bit arrives. Equivalently use the square $2n\times2n$ strictly lower-triangular workload with H as its bottom-left block and zeros elsewhere. Output zeros for the first n times, privately generate all answers at time n and reveal them in order, ignoring the last n inputs. The lower bound restricts those inputs to zero. Take $1/n\le\varepsilon\le1$, $0<\delta\le\min(1/10,\varepsilon^2)$ with $\log(1/\delta)=O(\log n)$. Then
$$
\inf R_\infty=\widetilde\Theta(\sqrt{n/\varepsilon}),\qquad
\inf_{\mathbb E Y\ \mathrm{affine}} R_\infty
=\widetilde\Theta(\min(n,\sqrt n/\varepsilon)).
$$
Both lower bounds already hold for $R_*$, including $\Omega(\min(n,\sqrt n/\varepsilon))$ for affine means. At $\varepsilon=n^{-1/2}$ the ratio is $n^{1/4}$ up to logs. These are moment claims.

**Lower bounds.** Restrict to k rows F, with $k=\lceil n\varepsilon\rceil$. In the proof of Theorem 2 take $V=F^\top/\sqrt k$. If $R=R_*$, the resulting matrix B on these rows has $G_{\rm unif}(B)\le C\varepsilon R$ and $\|(F-B)V\|_F\le C\sqrt k R$. Taking traces gives
$$
kn\le |\langle B,F\rangle|+C k^{3/2}R\le C n\sqrt{k}\varepsilon R+C k^{3/2}R.
$$
Here $\|F\|_{op}=\sqrt n$ and the nuclear inequality from Section 1 applies. This yields the stated general lower bound. If the mean is affine with slope B then the logistic matrix equals B for every V. Each row of $H-B$ has $\ell_1$ norm at most $2R$ by varying bits between the two extremes of the bias. Use all rows to get $n^2\le C n^{3/2}\varepsilon R+2nR$. Returning the public midpoint or the exact Gaussian mechanism gives matching affine upper bounds up to logs.

**Nonlinear upper bound.** Write $z=H(x-\mathbf1/2)$, so $\sum z_i^2=n^2/4$. Select k rows without replacement using probabilities proportional to $\exp(\eta|z_i|/2)$ among remaining rows, then report those coordinates with independent Laplace noise of scale $1/\eta$ and set others to zero. Add the public center. Each of these k choices and k scalar reports is conditionally pure $\eta$-private by sensitivity one and the ratio of normalizers, or the Laplace density ratio. For $N=2k$ take $\eta=\varepsilon/(10\sqrt{N\log(2/\delta)})$. Each conditional privacy loss lies in $[-\eta,\eta]$, with conditional mean at most $\eta(e^\eta-1)\le2\eta^2$ by adding the reverse nonnegative divergence (nonnegativity follows from $\log t\le t-1$). The centered conditional exponential moment is at most $e^{\lambda^2\eta^2/2}$ since the second derivative of its log is a tilted variance bounded by $\eta^2$ for an interval of length $2\eta$. Iteration and exponential Markov give total loss at most $2N\eta^2+\eta\sqrt{2N\log(1/\delta)}\le\varepsilon$ except with probability $\delta$, in either order.

With probability $1-\xi$ each choice is within $2\log(2nk/\xi)/\eta$ of the remaining maximum by summing the exponential weights, and all noises have magnitude at most $\log(2k/\xi)/\eta$. Any unselected absolute value exceeds the minimum selected one by at most that selection tolerance. The minimum selected is at most $n/(2\sqrt k)$. Clip estimates to $[-n/2,n/2]$ before restoring the center, and take $\xi=n^{-4}$ for $n\ge2$. The bad event adds at most $n^2\xi$ to the second moment. This proves the upper bound. At $\varepsilon=1/n$ peeling gives $O(n\log^{3/2}n)$, and the public midpoint $H\mathbf1/2$ alone gives error at most $n/2$. Selection needs all n relevant bits before the first nonconstant release. It cannot privately revise past releases.

## 5. A universal finite reconstruction criterion

Here is one answer to the computability part of the question. It avoids discretizing the entire transcript space or assuming a factorization. It is still an information-theoretic feasibility test of very high complexity.

Let X be a finite set of complete legal streams, E its directed adjacency graph. Serialize simultaneous scalar releases in public order, with no new input between them. Inputs at a date may depend only on outputs at strictly earlier dates. The entire input for that date is fixed before the first serialized row, and all its rows share the same $U_t$. Let $U_t$ be the subspace of vectors on X constant on equal input prefixes available at row t. Put
$$
d_t(x,y)=|f_t(x)-f_t(y)|,\qquad H_e(p)=(p_x-a p_y)_+\quad(e=(x,y)),\quad a=e^\varepsilon.
$$
For radius r, a t-clique is any subset with all internal $d_t\le2r$, including the empty set. Define cones of triples $(p,s,b)$ with nonnegative coordinates indexed by X, X, E. For $S\subseteq X$ let
$$
K_{m+1}(S)=\{(p,s,b):0\le s\le\mathbf1_S\odot p,\ b\ge H(p)\}.
$$
Recursively define by Minkowski sum, imposing the subspace **on each summand**,
$$
K_t(S)=\sum_{C\ \mathrm{a}\ t\text{-clique}}
\{(p,s,b)\in K_{t+1}(S\cap C):p\in U_t\}.
$$
The causal reconstruction radius is the least r such that
$$
(\mathbf1,(1-\beta)\mathbf1,\delta\mathbf1)\in K_1(X). \tag{3}
$$

**Theorem 3.** This radius equals the minimax simultaneous $r_\beta$ exactly. There are finitely many candidate radii, zero and half the pairwise distances. The recursion uses polyhedral cones, with exact finite linear feasibility for rational data and rational a. Arbitrary real parameters require a real comparison oracle or appropriate effective representations. One elimination procedure substitutes equalities and pairs every lower and upper bound on the next variable, retaining inequalities independent of that variable. Hence no LP algorithm is assumed for computability.

**Proof.** Map each real output to the set of streams whose row answer lies within r of it. This public finite label is a clique. A label prefix has probability vector in $U_t$ by causality. At a leaf the probability mass of streams still successful is the corresponding restriction of p. Discrete DP is equivalent to the sum of positive likelihood differences being at most $\delta$ per directed edge, by taking exactly the positive leaves. Summing from leaves proves (3), discarding surplus success and adding unused privacy budget. Conversely unpack the sums. At a node with positive mass on the true stream, sample a child in proportion to its mass divided by the parent mass there. The ratio is determined by the available input prefix. Zero-mass histories can use arbitrary defaults. At each child output the midpoint of the extremes in C, arbitrary for the empty set. The diameter test gives accuracy on C. The labeled transcript is private by the leaf budgets, so its decoded transcript is private. This proves both directions, including situations where early compatible choices constrain later branches.

**Moment version.** At t branch over representatives $z\in X$ with distance vector $d_t(\cdot,z)$. Accumulate a per-stream cost vector q, initially zero, by adding $w_t d_t^2$ or taking the maximum with $d_t^2$. Replace S by q, and leaf success by a cost upper allowance $s\ge p\odot q$, testing root allowance $R^2\mathbf1$. The optimum is between the true moment optimum and twice it in root units. Indeed round each output to its nearest possible row value, breaking ties publicly. Its distance to the true answer at most doubles, and the reverse direction uses the representative directly. For $R_*$ keep separate row allowances. For expected norms take square roots at leaves. For an exact additive approximation allow a mesh on each row range after clipping, which never increases error. The root risk changes by at most the mesh size by the triangle inequality. These tests also handle disconnected promises, zero sensitivity and pure DP.

**Dual obstruction.** For scalar high-probability accuracy one may certify failure without specifying any mechanism. Use the positive polar $K^+=\{v:v\cdot u\ge0\ \forall u\in K\}$. A negative pairing with the target in (3) by a root polar vector is necessary and sufficient for infeasibility, by nearest-point separation as in Section 3 (for a cone the nearest-point normal pairs to zero with the nearest point). To compute it, intersect the polars of the summands, since one may set all the others to zero. For each summand use the retained linear inequalities after elimination. Their nonnegative span gives its polar: that span is a closed polyhedral cone by the same elimination, and separation would otherwise supply a point satisfying the inequalities with negative pairing. This is an exact hereditary obstruction indexed by nested cliques. In particular at fixed parameters eventual membership at some $C\log^k(2T)$ is equivalent to polylog radius, while negative certificates at $cT^b$ for all large T force polynomial error. There can be intermediate rates, for example by scaling the Hadamard family. This criterion does not predict an exponent without controlling the recursion.

**Adaptive finite games.** Use nonnegative leaf masses $p_{x,y}$, one distribution per stream on finite public output transcripts. Write $p_{x,h}$ for the sum over leaves extending prefix h. Require $p_{\cdot,y_{\le t}}\in U_t$ and $p_{\cdot,\varnothing}=\mathbf1$. Enumerate deterministic strategies respecting the date rule above on every path. For each pair strategy the completed streams $x^0(y),x^1(y)$ must be adjacent or equal on every y. Impose
$$
\sum_y (p_{x^0(y),y}-a p_{x^1(y),y})_+\le\delta
$$
and its reverse. Equal streams contribute zero since $a\ge1$. For each legal single strategy test failure or cost by summing $p_{x(y),y}$ times the loss on $(x(y),y)$. These are finite linear constraints after adding slack variables for positive parts. Random strategies are mixtures after fixing their coins.

For implementation, $U_{t-1}\subseteq U_t$ (take $U_0$ to be the constants), so both terms of $p_{x,y_{\le t}}/p_{x,y_{<t}}$ are available at row t. Sample by this ratio at positive parent mass, using a fixed default otherwise. Along each path the ratios telescope to $p_{x(y),y}$, with zero-mass branches unreachable. Equivalently, sum the adaptive leaf masses backwards. At any parent all child continuations agree on the input through the next row by non-anticipation. Thus each child mass can be evaluated on the same completion x by membership in $U_t$, and summing gives the parent mass. Induction to the root gives $\sum_y p_{x(y),y}=1$.

For real answers let $C(Y)$ be the rowwise clique labels and $p_{x,c}=\Pr_x(C(Y)=c)$ under fixed input. Simulate a label strategy by rounding internally. Fix c and couple the interaction and the fixed stream $x(c)$ with the same mechanism randomness. Until the first label mismatch with c, both executions receive identical inputs, hence have identical exact outputs and hidden states by induction. They either first mismatch together or both finish in the fiber $C^{-1}(c)$. Integrating over the randomness gives $\Pr_{\rm interaction}(C(Y)=c)=p_{x(c),c}$ in each world. This integrates over all real histories in the fiber without assuming the state is determined by its labels. Privacy passes to the labels and clique membership records success exactly. Conversely a strategy seeing decoded midpoints can be simulated from the labels, preserving privacy and at least the certified success. The same simulation gives the factor two for moment rounding. Ordinary (3) alone tests oblivious streams.

**Limits of computability.** A finite table or effective finite description matters. For an arbitrary program on an unbounded alphabet there cannot even be a general zero-error decision procedure. At one time make all nonnegative integers adjacent and output whether a given program halts within the input number of steps, with input zero assigned zero. With $\delta<1$ exact release is possible iff the program never halts. A halting decider would give the usual contradiction by running a program on its own code that loops iff the decider predicts halting. A finite-alphabet LP is not automatically an algorithm for all infinite alphabets.

**Exact finite reduction for anonymous streams.** If at most one name occurs per slot, the task, legality and adjacency are invariant under renaming, and outputs are numeric and unchanged by renaming, an arbitrary universe of size at least $2T$ gives exactly the finite optimum on $2T$ names. Restriction proves one direction. For the other, feed the finite mechanism a uniformly random injective naming, assigning a fresh unused label uniformly at each first occurrence. For a fixed neighboring pair one can first sample a uniform injection on their union, which has size at most $2T$. Both marginals agree with online naming and the two renamed streams remain adjacent. Integrate their DP inequalities and the accuracy guarantees. In an adaptive pair game, sample a uniform permutation of the $2T$ labels, assigning successive labels to newly seen names in the union of the two proposed streams at each common history in a fixed order. With permutation fixed, this defines a legal finite adversary. In each world the visible input labels used by the internal mechanism have exactly the lazy injection law. Indeed, labels assigned only to the other world have never affected any mechanism output in this world, and conditional on the assignments actually used, the remaining permutation positions are exchangeable. Induction on the history proves the marginal statement. The numeric answers do not reveal a separate renaming channel. This reduction applies to the distinct-count criterion below.

## 6. Turnstile tests and two fourth-root barriers

One slot holds a no-op or a signed unit update to one item. Multiplicity starts at zero. Presence is either $1[c>0]$ or $1[c\ne0]$. Release the sum of presences at every step. Event adjacency toggles one event against a no-op. Replacement costs at most two such edits on the unrestricted domain. Item adjacency permits deleting all occurrences of one item, with replacement handled by constants. The following approximate-privacy rates refer to fixed $0<\varepsilon\le1$, $\delta=T^{-3}$, $\beta=1/100$ and sufficiently many items. They hold for the criterion (3) and, using polynomially smaller failure probabilities on upper bounds and clipping to $[0,T]$, for $R_\infty$.

**Known rates.** The following self-contained arguments recover the event $\Omega(T^{1/4})$ obstruction and $\widetilde O(\sqrt w)$ maximum-flippancy bound of [Jain et al. (2306.06723)](https://arxiv.org/abs/2306.06723) and the worst-case item rates $\widetilde\Theta(T^{1/3})$ for approximate privacy and $\widetilde\Theta(\sqrt T)$ for pure privacy from the total-flippancy analysis of [Henzinger, Sricharan and Steiner (2408.11637)](https://arxiv.org/abs/2408.11637). The approximate item upper bound also gives the event $\widetilde O(T^{1/3})$ bound. Here the cap uses a public bound when exploiting w. Theorems 4 and 5 below address limitations of lower-bound methods separately.

**Upper bound.** For an integer $b\ge1$ stop updating each item's reported presence after its first b flips. At most $T/b$ items can be wrong. Form dyadic interval sums of changes in the reported count. A change to one item's trajectory changes the increments by total absolute mass at most $2b$, and each dyadic interval sum by at most two by telescoping. Thus the squared sensitivity over a level is at most $4b$. Over $h+1$ levels it is at most $4b(h+1)$ for $h=\lceil\log_2 T\rceil$. Use independent Gaussians of scale $2\sigma\sqrt{b(h+1)}$ on completed nodes and reconstruct each prefix. Each uses at most $h+1$ noises, giving simultaneous radius
$$
T/b+2\sigma\sqrt b(h+1)\sqrt{2\log(2T/\beta)}.
$$
This works under either adjacency. For adaptive inputs apply the Section 2 lemma with the nonlinear causal map of completed capped node sums and $L=2\sqrt{b(h+1)}I$. The sensitivity calculation holds on every common path, giving whitened norm at most one. A strategy observing only reconstructed prefixes can be simulated from the noisy nodes by computing those prefixes before the next input. Pick $b=\lceil T^{2/3}\rceil$. If maximum flips per item are bounded by w use $b=w$ and omit the bias (zero if $w=0$). Insertion-only gives $w=1$. The argument extends to any sum of independent per-item binary states driven by their own updates, changing at most one state per step. No sorting or future knowledge is required.

**Event lower bound.** Use n private slots with bit j inserting j or doing nothing. In n public rounds add one temporary copy of each item with $H_{ij}=-1$ and undo all temporary additions after the checkpoint, padding with no-ops to fixed lengths. At the checkpoints the answer is a public offset plus $F x$, $F=(H+\mathbf1\mathbf1^\top)/2$. The streams are strict turnstile even after a bit flip. Since $H=2F-\mathbf1\mathbf1^\top$, $G_*(F)\ge(\sqrt n-1)/2$ by the triangle inequality (concatenate normalized factorizations with squared right weights proportional to their costs). Theorem 1 applies. With $n+2n^2\le T$ maximal among powers of two this gives $\Omega(T^{1/4})$. Using n also at most $\lfloor(w-1)/2\rfloor$ yields $\Omega(\min(\sqrt w,T^{1/4}))$ up to constants for large w; a single bit suffices for bounded positive w. This matches the upper bound up to logs through $w\asymp\sqrt T$.

**Item lower bound.** Take n users, d checkpoints. User i holds a row of d independent conditional Bernoulli bits with column probabilities $p_j$ independent uniform on $[0,1]$. At checkpoint j insert users whose bit is one then undo after measurement, using two n-slot blocks. Erasing a row is an item edit. Suppose estimates $Y_j$ clipped to $[0,n]$ are within $n/100$ simultaneously with failure at most $1/100$. Set $Z_i=\sum_j (X_{ij}-p_j)Y_j$. For one column let $g(p)=\mathbb E[Y_j\mid p_j=p]$. Differentiating the finite Bernoulli probabilities gives conditional expected total column score $p(1-p)g'(p)$. Integrating by parts gives $\int_0^1(2p-1)g(p)dp\ge n/6-2n/100\ge n/8$, since $|g(p)-np|\le2n/100$. Thus $\sum_i\mathbb E Z_i\ge nd/8$. On the row-erased input the positive part of the score has expectation at most $n\sqrt d$ by conditional independence of the erased row from the answers given p and the other rows, and its conditional variance bound $n^2d$. Apply DP to the positive part for each fixed data matrix and p, integrating threshold events up to nd. Then $\mathbb E Z_i\le e^\varepsilon n\sqrt d+\delta nd$. Choose $d=\lceil 4096 n^2\rceil$ and the largest n fitting $2nd\le T$. This contradicts the total lower bound for large T. Hence item-level radius is $\widetilde\Theta(T^{1/3})$. For pure item privacy use d of order n, every row identical to one of $2^d$ strings, and compare to the empty stream at distance n. Balls of radius below $n/2$ are disjoint, requiring $2^d(1-\beta)e^{-n\varepsilon}\le1$, impossible for $d=2n$. A matching pure upper bound up to log factors follows by sampling the true count at multiples of $\lceil\sqrt T\rceil$ with independent Laplace noise of scale number-of-samples divided by $\varepsilon$, holding the last value (initial zero). The sampled vector has that many units of $\ell_1$ sensitivity, drift is at most the spacing, and the maximum noise obeys the union tail. This upper bound also applies to event privacy.

### 6.1 A local secant barrier stronger than single-edit sensitivity

For a fixed stream x form the matrix $S_x$ of columns
$$
(f(y)-f(x))/k(x,y),\qquad y\ne x,
$$
where k counts unit event deletions and insertions at their original slots (a substitution costs two). Equivalently one can use Hamming distance at a factor of two. For a strict promise the intrinsic graph distance satisfies $d_{\rm strict}(x,y)\ge k(x,y)$, so replacing k by that distance only contracts columns and preserves the upper bound. The lower bound uses strict neighbors with $d_{\rm strict}=k=1$. The columns include all long-range comparisons.

**Theorem 4.** For either presence convention,
$$
\Omega(T^{1/4})\le\sup_x G_*(S_x)\le O(T^{1/4}\log(2T)).
$$
The lower bound uses enough items. No privacy hypothesis is needed.

Moreover the witnessing PSD matrices for the different x can be chosen to agree on every common prefix, including all cross moments within that prefix.

**Proof.** Fix x and a positive integer L. Promote each item to heavy status on its $(L+1)$st update in x. Let H be the upper bound $\lfloor T/L\rfloor$ on the number ever promoted. Use promotion order as a public indexing convention for vector coordinates. For each item u put $c_t=c_t(x,u)$, $d_t=c_t(y,u)-c_t$, $d_0=0$. Total variation $\sum_{u,t}|d_t-d_{t-1}|\le k$. First use threshold presence. For positive offsets use, for each integer $r\ge1$, the product
$$
1[d_t\ge r]1[c_t=1-r].
$$
For negative offsets subtract $1[d_t\le-r]1[c_t=r]$. Summing telescopes the exact presence difference. Each level indicator in d has disjoint runs (maximal time intervals of ones). Across both signs and all items the total number of runs is at most k, since every start crosses a distinct unit of variation at that time. Every used r is at most k.

Split each run at the promotion time of its item into its light and heavy portions, possibly empty. Each side has at most k pieces and retains its original level. Use a dyadic tree on padded time, depth h. Each interval splits into at most $2(h+1)$ disjoint nodes by taking maximal contained nodes (at most two per level since interiors pair up). A point belongs to $h+1$ nodes.

* Light terms use one common ordinary dyadic dictionary, with left row norm $\sqrt{h+1}$. On one run the extra mask in c is a union of at most $L+1$ subintervals because the item has at most L updates before promotion. The coefficient norm per run is at most $\sqrt{2(L+1)(h+1)}$. Sum by the triangle inequality and divide by k. This bound allows different items' intervals to coincide.
* Heavy coordinates are indexed by promotion rank $p\in\{1,\ldots,H\}$, sign, level $r\in\{1,\ldots,T+1\}$ and dyadic node, independently of universe size. Since $|c_t|\le T$, larger r have identically zero c-mask and their right coefficients may be omitted. A left row is zero for items not yet promoted, and otherwise is the node membership multiplied by the c-mask and $1/\sqrt r$. At each time and item at most one signed level is eligible, hence squared left norm at most $H(h+1)$. Use signed right coefficients $\sqrt r/k$ on the dyadic cover of each run. **No coordinate repeats** within one column, since runs for the same item, sign and r are disjoint. The squared right norm is at most $2(h+1)\sum_{\rm runs}r/k^2\le2(h+1)$.

For an explicit common normalization, let $l_t$ and $q_t$ be the light and heavy left rows and concatenate $\sqrt{2}\,(\sqrt{2(L+1)(h+1)}\,l_t,\sqrt{2(h+1)}\,q_t)$. Divide the corresponding right blocks by their multipliers, obtaining column norms at most one. These left rows depend only on the prefix of x, so their Gram matrix has the asserted prefix consistency. The resulting maximum row norm is $O((\sqrt{L+1}+\sqrt H)(h+1))$. For nonzero presence add the threshold arguments for c and $-c$. Concatenate the two orthogonal left copies multiplied by $\sqrt2$, and the right copies divided by $\sqrt2$. If each left norm is at most B, the combined norm is at most $2B$, and the combined right norm is at most one. Take $L=\lceil\sqrt T\rceil$. For the reverse inequality take the all-zero private bits in the public Hadamard schedule above and its single-bit neighbors. Their checkpoint submatrix is F. This completes the proof.

**Consequence for lower-bound methods.** At each x there is a PSD $C_x$ of maximum diagonal $O(\sqrt T\log^2(2T))$ dominating every normalized secant outer product. Thus even the simultaneous system of necessary pair constraints (1), including group versions divided by $k^2$ or unnormalized with overlap $h_k=2/(1+e^{k\varepsilon})$ at fixed positive privacy (multiply by the finite $\sup_k k^2 h_k$), admits moments at that scale. Nonzero group deltas only weaken those constraints. Joint averaging, arbitrary priors, and PSD tests of **these constraints alone** cannot prove a polynomially larger exponent. This is a feasibility statement for a relaxation. Neither a shared noise law nor compatibility of neighboring data-dependent Gaussians follows.

**Opposite extreme, common error moments.** If the uncentered error second moment is identical across all streams, (1) forces $R_*\gtrsim\sqrt T$ at fixed privacy even with one item. Put a private insertion or no-op in slot one. In successive public pairs insert and undo a temporary copy, or use two no-ops. At first slots of pairs the neighbor difference is an arbitrary zero-one vector. Varying the public schedule produces the columns of F of order proportional to T. The common moment thus dominates all their outer products up to constants. The nuclear lower bound also gives the uniform RMSE claim since the checkpoint rows occupy a constant fraction of time. Independent Gaussian noise of scale $\sigma\sqrt T$ on every coordinate attains this up to logs, since total Euclidean sensitivity is at most $\sqrt T$. A common error law similarly gives the high-probability lower bound by truncating on the common error event. This exhibits a polynomial gap between the prefix-consistent moment relaxation and requiring a single error law. The b-truncation mechanism already beats the latter.

### 6.2 A barrier for nearly affine private encodings

**Theorem 5.** Let $g:\{0,1\}^n\to\mathbb R^T$ be scalar per time with single-bit sensitivity s in every row and $|g_t(x)-g_{t-1}(x)|\le v$ for all x. Suppose $\|g(x)-a-Ax\|_\infty\le\eta$ uniformly. For $1\le L\le T$,
$$
G_*(A)\le s\sqrt{\lceil T/L\rceil}+O(\sqrt{s(vL+\eta)}+\eta).
$$
In particular for constant s,v a full-trajectory near-affine cube embedding has $G_*\lesssim T^{1/4}+\eta$. This also applies to an arbitrary subset of checkpoint rows with approximation only there, taking the first retained checkpoint in each nonempty time block.

**Proof.** Let $B_{tj}=2\mathbb E[g_t(X)(2X_j-1)]$ under uniform independent bits. Entries are at most s in magnitude by conditioning. Row errors $\|B_t-A_t\|_2\le2\eta$ by orthonormality of the signs. For two retained times within one block, $\|A_t-A_u\|_1\le2(vL+2\eta)$ by taking the range over the cube. For $b=B_t-B_u$,
$$
\|b\|_2^2\le\|b\|_\infty\|A_t-A_u\|_1+4\eta\|b\|_2
\le4s(vL+2\eta)+4\eta\|b\|_2.
$$
The anchor rows of B repeated throughout each block cost at most $s\sqrt{\lceil T/L\rceil}$ by factoring through block indicators. The residual B and the error $A-B$ factor through the identity using their row norms. Solve the quadratic and add the costs. This proof allows arbitrary encoding into streams provided each bit flip produces neighboring legal streams and the original statistic obeys the speed bound. It excludes large G witnesses of this form. It does not exclude nonlinear reductions or approximate embeddings with only distributional guarantees.

## 7. Additional controls

* **Same global directions, different difficulty.** Take the hard private bits from Section 6 with answer vector Fx after the private phase, and zeros before it. In an easy problem a public header selects j and the only relevant private bit is $x_j$, with answer $F_{:j}x_j$. Include the same header in the hard problem but ignore it. Adjacency fixes the header. The union of nonzero directed differences is identical. The easy midpoint costs at most $1/2$ while the hard task costs $\Omega(\sqrt n)$. The same example works with the actual public temporary-copy schedule by making the easy answers the effect of just the selected bit and using the post-private phase only. Thus the global sensitivity body alone cannot characterize nonlinear or public-context tasks.
* **Single-neighbor geometry can also fail.** Encode each private bit as 000 or 111, allowing at most one partially filled block, whose intermediate forms are 100 and 110. Use induced one-bit adjacency, and output H applied to the majority-decoded bits at the end. At an endpoint all incident differences vanish. At a partial block only this block can change, so the incident matrix has $G_*\le1$. Yet endpoints are joined along each logical cube edge by three steps. Apply Theorem 1 to endpoint laws with $(3\varepsilon,(1+e^\varepsilon+e^{2\varepsilon})\delta)$ to obtain $\Omega(\sqrt n)$ at fixed privacy and small enough failure (e.g. $\varepsilon\le1,\beta=1/100,\delta=o(1)$). This example concerns immediate neighbors, not the all-secant invariant.
* **Thresholds and monotonicity.** A binary trajectory has midpoint error $1/2$, and a single edge differing at any time gives the corresponding constant-success lower bound for $2\beta<h$. Thresholding released noisy prefixes instead gives exact bits at all times with margin exceeding the prefix noise bound. Merely requiring nondecreasing answers over time is insufficient. Add the public clock t to distinct count, which moves by at most one per update, and subtract it from the estimates. This preserves privacy and error exactly. Time monotonicity differs from monotonicity in a database partial order.
* **Graphs.** Signed edge multiplicities give linear degrees and fixed cuts. A unit event changes at most two degree coordinates, so a dyadic time tree with a degree vector at each node has right column norm at most $\sqrt{2(h+1)}$ and row norm at most $\sqrt{h+1}$. For a fixed cut replace two by one. Multiple cuts use the stacked workload of Section 2. On simple graphs with a promise, a lower bound requires a legal subdomain. For example take a matching and simultaneous final cuts selecting arbitrary subsets of matching edges via one endpoint each. The F construction yields the same $\Omega(\sqrt n)$ for n selected cuts even with insertion-only binary inputs. If edges are counted by presence in a multigraph, one fixed cut is precisely distinct counting on crossing edges, and degree at a star center realizes the reverse reduction. Node adjacency changes the direction set.
* **Flippancy versus sparsity.** The b-truncation proof depends on the number of state changes. Theorem 4 uses activity in the reference stream, including updates that do not flip presence. Replacing activity by flip count in that argument would not control arbitrary level masks.

## 8. Literature check and scope

I checked live arXiv records and targeted web searches, including late-2026 terms, on 16 December 2026. A search can miss concurrent work. The rates above have their own proofs. The following contextual statements refer to the linked records, not to independent proofs of those papers.

* [Dwork, Naor, Pitassi and Rothblum (STOC 2010)](https://doi.org/10.1145/1806689.1806787) and [Chan, Shi and Song (TISSEC 2011)](https://doi.org/10.1145/2043621.2043626) laid the foundations for continual observation and tree-based counting. [Fichtenberger, Henzinger and Upadhyay (2202.11205)](https://arxiv.org/abs/2202.11205) give explicit lower-triangular counting factorizations and fine-grained error bounds.
* [Dagan and Kur (2012.03817)](https://arxiv.org/abs/2012.03817) obtain bounded-noise simultaneous guarantees for adaptive sensitive queries. For the private top-k peeling used in Section 4 see [Durfee and Rogers](https://arxiv.org/abs/1905.04273). The item lower bound in Section 6 uses a fingerprinting score in the tradition of [Bun, Ullman and Vadhan (STOC 2014)](https://arxiv.org/abs/1311.3158) and [Steinke and Ullman (1501.06095)](https://arxiv.org/abs/1501.06095).
* [Nikolov, Talwar and Zhang](https://arxiv.org/abs/1212.0297) treat histogram queries with mean squared error and separately handle sparse databases by regression. [Matoušek, Nikolov and Talwar](https://arxiv.org/abs/1408.1376) give the logarithmic comparisons between $\gamma_2$ and $\mathrm{herdisc}(A)=\max_J\min_{z\in\{\pm1\}^J}\|A_{:J}z\|_\infty$. This connects Theorem 1 to ordinary hereditary discrepancy for maximum error. Uniform squared loss needs its own weighting. For example, one nonzero entry in an m-row matrix gives $G_*=1$ and uniform cost $1/\sqrt m$.
* [Edmonds, Nikolov and Ullman](https://arxiv.org/abs/1911.08339) distinguish central high-accuracy and noninteractive local query release. [Liu, Upadhyay and Zou](https://arxiv.org/abs/2406.02140) study matrix optimality in power losses for $p\ge2$. Neither an unrestricted histogram theorem nor a fixed-p comparison automatically gives a binary shrinking-privacy simultaneous theorem.
* [Denisov, McMahan, Rush, Smith and Thakurta](https://arxiv.org/abs/2202.08312) study matrix mechanisms on adaptive streams. [Henzinger, Upadhyay and Upadhyay](https://arxiv.org/abs/2211.05006) analyze continual counting and explicit factorizations. Henzinger, Kalinin and Upadhyay study [binned group algebra](https://arxiv.org/abs/2504.04398) and [normalized square roots](https://arxiv.org/abs/2509.14334), the latter sharpening both norm estimates around $(\log n)/\pi$. [Arkhipov and Kalinin](https://arxiv.org/abs/2607.08963) improve pure-privacy upper constants. I do not attribute exact general-mechanism constants to a factorization computation.
* [Bairaktari, Dahl and Larsen](https://arxiv.org/abs/2607.00876) prove binary counting lower bounds for maximum error at fixed parameters. [Harrison and Leeman](https://arxiv.org/abs/2609.17650) give tight asymptotic counting lower bounds over privacy regimes for maximum error and both squared-error objectives. Section 2 only reproduces the order of the factorization norms, leaving logarithmic slack for general mechanisms. [Nikolov and Tang](https://arxiv.org/abs/2611.05602) address **adaptive incoming linear queries** and online factorization, a different information pattern from a fixed public workload with adaptively chosen data.
* [Jain, Raskhodnikova, Sivakumar and Smith](https://arxiv.org/abs/2112.00828) show polynomial gaps between batch and continual problems. [Bun, Gaboardi and Wagaman](https://arxiv.org/abs/2603.11029) separate oblivious and adaptive continual privacy. [Cohen et al.](https://arxiv.org/abs/2611.39725) separate continual DP from an extra retroactivity requirement. None of those stronger notions is implicit in the finite oblivious recursion.
* [Jain, Kalemaj, Raskhodnikova, Sivakumar and Smith](https://arxiv.org/abs/2306.06723) give the event fourth-root obstruction and flippancy results. [Henzinger, Sricharan and Steiner](https://arxiv.org/abs/2408.11637) give tight total-flippancy rates (in particular worst-case item error $\widetilde\Theta(T^{1/3})$ under approximate privacy) and analyze a restricted class of event algorithms inheriting item hardness. [Cummings et al.](https://arxiv.org/abs/2505.23682) address sublinear space. [Aamand, Chen and Silwal](https://arxiv.org/abs/2602.10360) allow multiplicative as well as additive error. I found no verified closure of the unrestricted purely additive event gap.

Local context consulted in the project includes the turnstile chapter (two-phase and small-universe reductions), the streaming-factorization chapter (state restrictions), and the continual-counting constants note. I did not use any unpublished claim there as a lemma. The all-secant argument is about a covariance relaxation around a fixed stream, distinct from giving a private algorithm for a public second phase.

## 9. Remaining questions and reproducibility

The main missing step is a tractable invariant that predicts the nonlinear exponent. In particular, (3) gives a finite exact test but no asymptotic evaluation beyond the bounds proved for distinct counting. All-secant domination does not coordinate the laws across different base streams. The binary squared-loss result leaves slack for $\delta\gg\varepsilon^2$. The Hadamard example resolves a particular separation, not the general shrinking-privacy simultaneous problem by a small convex program. Unrestricted user histories on bounded products, pure privacy, streaming state limits and general adaptive nonlinear upper bounds require separate treatment.

Run **python3 verify.py** in this directory. The checks are finite examples and numerical identities, not evidence for the missing asymptotic steps.
