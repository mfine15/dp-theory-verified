# Independent referee report

**Verdict — MINOR REVISION.** I would accept the main results after the corrections below. I would remove the claimed projection lower bounds unless the authors supply separate proofs.

I read all four files. Line numbers refer to the revised [SOLUTION.md](./SOLUTION.md) and [verify.py](./verify.py), with SHA-256 prefixes `9d281313d256` and `f6b1dc11e92c`. I independently derived the bounds and ran separate tests.

**Semi-random 3-XOR verdict.** Yes, degree 4 certifies signed objective at most $\varepsilon m$ with the claimed probability and order of clause count. This holds for every fixed list of scopes, including repeats, with independent fresh signs per occurrence. One must reserve slack for numerical optimization. The runtime in the statement omits reading an arbitrarily long list. I found no counterexample to the mathematical bound.

**Privacy verdict.** The sample bound works. The proof needs a correction for interleaved releases and an explicit computational model. The result answers [Vadhan's Problem 7.9, p. 67](https://systems.cs.columbia.edu/private-systems-class/papers/Vadhan2016TheComplexity.pdf#page=67). For example, take constant $\varepsilon$, $\beta=d^{-2}$, $\delta=\exp(-\log^2 d)$ and $\alpha=d^{-1/10}$. The resulting sample count is $d^{0.95}$ times polylogarithmic factors.

## Soundness by result

| Claim | Judgment | What needs attention |
|---|---|---|
| Lemma 1, lines 114–218 | Sound | Both vertex peels are empty. Specify the maximizing pseudoexpectation at line 217. |
| Theorem 1, lines 46–48, 79–108 | Sound | The last bucket overlaps the tail. A sorted-magnitudes argument below avoids both. |
| Corollary 1, lines 50–57, 224–240 | Probability and degree correct | Include input time and numerical slack. Limit the optimality claim to the model supported by a lower bound. |
| Theorem 2, lines 59–62, 246–295 | Rate and existence correct | Compose the actual transcript. Qualify the sublinear example, small samples, and finite precision. |
| Lemma 2 and Theorem 3.1, lines 301–349 | Sound | Specify disjoint priority in the two pair peels. No loss from overlapping tuples. |
| Theorem 3.2, lines 68, 350 | Sound with the same runtime correction | Both stated powers of $k$ and both exponential factors suffice. |
| Theorem 3.3, lines 69–71, 351 | Sound with the same privacy clarifications | The dependence on $T$ gives the displayed powers of $k$. |
| Section 6, lines 355–363 | Unsupported in part | A width argument alone gives no projection risk lower bound. The identity example has a stronger competing projection candidate. |
| Section 7, lines 377–383 | Overstates the tests | A feasible primal point can score below the Boolean optimum. I reproduced this failure. |

## 1. The weighted width proof

**Decoupling and weights.** Singleton moments have modulus at most one. Pair moments admit unit Gram vectors. The triangular coefficient matrix is allowed in rectangular Grothendieck, giving the stated $O(\sqrt d)$ bound. Each unordered triple survives coloring with probability $2/9$ and then has a unique orientation. Taking the supremum inside the coloring expectation gives an upper bound. The partition and all subsequent supports can be fixed independently of the signs.

Lines 96–97 do not form a partition. For $d=3$, a triple of mass $1/250$ lies in both sets. Put the remaining mass on a singleton. Intersect every bucket with the complement of the tail, or set the cutoff to $2^{-R}$. The tail estimate, Cauchy–Schwarz across bucket masses, and Jensen over threshold counts then work. Tonelli applies since zero moments are feasible. The Gaussian tail satisfies $2\Phi(-t)\le e^{-t^2/2}$ for $t\ge0$, so $C_g\le\sqrt\pi<2$.

A shorter proof also works for every odd $k$. For a fixed coloring, sort all $N$ active absolute Gaussian coefficients as $a_1\ge\cdots\ge a_N$, with $a_{N+1}=0$. Condition on their magnitudes. The signs remain independent. Apply the simple-graph lemma to each prefix, then use
$$
\sum_{i=1}^N(a_i-a_{i+1})\sqrt i
=\sum_{i=1}^N a_i(\sqrt i-\sqrt{i-1})
\le \|a\|_2\sqrt{1+\ln N}.
$$
Here $\mathbb E\|a\|_2\le1$ and $N\le d^k$. Empty supports contribute zero. This proves the same $O(\sqrt{k\log d})$ loss for arbitrarily skewed weights, including atoms and zeros.

**Peeling.** Write $h=d^r$, so $D=m/(h\sqrt d)$. The trivial bound works through $m=h\sqrt d$. There are fewer than $h\sqrt d$ heavy pairs of each type. Assign overlaps to the first type. Gram vectors of degrees $r+1$ and $r$ exist since $r+1\le2r$. Grothendieck and the sub-Gaussian maximum over at most $2^{h\sqrt d+h}$ assignments give $O(\sqrt{mh\sqrt d})$ per type. The proof for a fixed heavy vertex and its summation are valid but unnecessary. In the remainder,
$$
\deg(b)=\sum_a\Delta_{AB}(a,b)\le |A|D\le dD=m/d^{r-1/2}\le L.
$$
The same holds for $c$. Thus $V_2,V_3$ are always empty. Lines 120, 143, 372 and the revision notes overstate minimality. A large $(b,c)$ codegree or a dense single $a$ slice causes no additional assumption.

**Squaring.** For a nonempty bucket write $s=s_j$, $u=m_j$. Dyadic degrees give $\sum_a\deg(a)^2\le4u^2/s$. Positivity of $\sum_a(t y_a-p_a)^2$ uses degree at most $4r$. This bounds the square of the scalar pseudoexpectation. All ordered pairs of incident edges occur once in the four cases. For line 217 choose a maximizing lift for each sign realization, or replace every $Q_i$ by its uniform upper bound first. The sum before bounding is nonnegative, even though individual cross terms can be negative.

The diagonal contributes $su$. For the single coincidences, each $(a,b)$ uses disjoint signs. On a support of size $v$, the matrix is a signed conjugate of $J_v-I_v$. Its norm is $(v-1)_+$ and its expected square has diagonal $v-1$ on that support and zeros elsewhere. Thus the variance is at most $DL=m^2/d^{r+1}$. Multiplication by $s h$ after Bernstein gives the two terms on line 332. Exchanging $B,C$ proves the other case. No independence between the four cases is required.

**Ordered pairs and the block certificate.** Distinct tuples may share variables. Their labels still determine distinct scopes because the parts are disjoint. In $BB^\top$ the two column labels differ. The only surviving pairing matches first rows to first rows and second rows to second rows. Reversing the row pair leaves four distinct signs. The transpose argument uses the distinct row labels. The deterministic masks can only reduce diagonal counts. This proves the two untruncated second-moment bounds on lines 193–195 and 338. The entries of the Kronecker matrix themselves need no independence.

Some ordered pairs reduce to identical Boolean monomials. Substitution into a PSD quadratic form remains a sum of squares even with repeated coordinates. Each coordinate has degree at most $2r$ and its square reduces to one within degree $4r$. The scaling $\lambda=\sqrt{|C_q|/|R_p|}$ gives exactly $\sqrt{|R_p||C_q|}$, with zero blocks trivial. The certificate uses the original block throughout.

**Truncation and reconstruction.** Fix a deterministic block. Write $X=P_R(A\otimes A)P_C^\top$ for one slice, $G=\{\|A\|\le R_0\}$, $U=X1_G$, $H=X1_{G^c}$. The slice has row and column absolute sums at most $\min(D,h)$. Therefore $\|X\|\le\|A\|^2\le\min(D,h)^2$. This includes $D>d$ for triples. The two-case Bernstein exponent is at least $10\ln(2h)$. Also $2(\sqrt{40}+20)^2<1400$, which verifies the rounded constant using the unrounded coefficient.

The crucial inequalities hold for each slice, in both orientations:
$$
\mathbb E[(U-\mathbb EU)(U-\mathbb EU)^\top]
=\mathbb E[XX^\top1_G]-(\mathbb EU)(\mathbb EU)^\top
\preceq\mathbb E[XX^\top].
$$
There is no division by $\Pr(G)$. Conditioning could create correlations. For a full $2\times2$ sign slice the unrestricted off-pair second moment is $2I$. Conditioning on norm below $1.5$ gives diagonal 2 and off-diagonal $-2$. This would invalidate a conditional factorization. The manuscript uses the valid inequality above.

In fact $\mathbb EU=0$ here. Flipping one row changes the sign of a chosen entry of $X$ and preserves $G$. Even without this extra symmetry, $\mathbb EX=0$ gives
$$
X-(U-\mathbb EU)=H-\mathbb EH.
$$
The expected error after summing is at most $2s h^2(2h)^{-9}\le d^{-6}$. The centered matrices remain independent across slices. All these operations bound the expected norm of the original matrix. They never change the polynomial certified by SoS.

**Summation.** With $\Lambda=u^2/(sh^2)$, each variance profile has total mass at most $4u^2/s$. Thus the row and column counts are at most $8h^2 2^{-p}$ and $8h^2 2^{-q}$. Write $b=r\log(2d)$. There are $O(b)$ levels per side. The variance contribution contains $2^{\max(p,q)/2-(p+q)/2}=2^{-\min(p,q)/2}$. Summing by the minimum costs $O(b)$. The norm contribution costs a constant geometric sum. Including the factor $s$ gives
$$
O(\sqrt{s}\,h u b^{3/2}+s h^2D b^3)=O(m h\sqrt d\, b^3).
$$
Taking a square root and summing $O(b)$ degree buckets gives $O(\sqrt m\,d^{k/4} b^{5/2})$. Coloring loses at most $e^k$ and weights cost $O(\sqrt{k\log d})$. Lower even degrees use equal-size flattening. Lower odd degrees use restriction to $4t$. Their sum is geometrically bounded by the top estimate. This verifies $k^3 e^k$. The square-free subset basis makes $I_N$ strictly feasible even for $2r>d$.

## 2. Refutation, normalization and novelty

Let $Z$ be the signed SDP maximum. For simple inputs the survival probability is $p=k!/k^k$. Jensen gives $p^{-1}\mathbb E\sqrt{|E(S)|}\le\sqrt{m/p}$, yielding $3/\sqrt2$ for triples. For repeated scopes, convexity in the independent Gaussian magnitudes gives the factor $\sqrt{\pi/2}$. Aggregated Gaussians have variance $k_U$ independently across scopes. Division by $\sqrt m$ produces exactly $W_U=k_U/m$. Reusing one sign for all copies would break this step.

Let $A$ denote the corresponding coefficient in $\mathbb EZ\le A\sqrt m$. McDiarmid gives $Z\le(A+\sqrt{2\ln(1/\delta_{\rm fail})})\sqrt m$ except with the stated failure probability. Taking
$$
m\ge (2A^2+4\ln(1/\delta_{\rm fail}))/\varepsilon^2
$$
forces $Z\le\varepsilon m$. This leaves $\varepsilon/2$ slack in $1/2+Z/(2m)$ for certified optimization. For a numerical bound on the signed average itself, spend half the tolerance at each step. Squaring $A$ gives $k^5e^k\log^5 d$ for simple inputs and $k^6 e^{2k}\log^6 d$ with repeats, each times $d^{k/2}$. No extra inverse power of $\varepsilon$ occurs.

**Runtime correction.** For $d=3$ and one repeated scope, $Z=|\sum_i\xi_i|$. A deterministic algorithm inspecting $o(m)$ signs cannot distinguish all pluses from a balanced completion of its observations. Lines 53, 68 and 225 omit this cost. Allow one pass over all clauses, then $d^{O(k)}\operatorname{poly}(\log m,\log(1/\varepsilon))$ time on aggregated counts. Strict feasibility and bounded entries suffice for certified additive optimization. An additive value estimate plus its error bound gives a sound upper endpoint.

**Prior work.** I found no earlier result among the papers checked giving this tradeoff for arbitrary scopes and varying $\varepsilon$ at fixed degree. This is a meaningful improvement at the polynomial-time endpoint. It leaves the growing-level tradeoff open.

- [AGK, SODA **2021**](https://epubs.siam.org/doi/10.1137/1.9781611976465.28), [Theorems 4.1–4.2, 5.2 and Lemmas 5.4, 5.13–14](https://arxiv.org/pdf/2009.08032). Their bounded-degree result pays a factor proportional to the degree cap, itself $O(\varepsilon^{-2})$, on top of $\varepsilon^{-2}$. The proof also requires enough clauses in pieces as small as $\varepsilon m/2$. This costs a fifth power. Line 240 misses this second source. Here the random slice norm replaces the deterministic quadratic cap, and every piece is charged to the original $m$.
- [GKM, STOC 2022, Theorems 5.1, 5.4 and §5.2](https://arxiv.org/pdf/2109.04415). Their regular bipartite theorem has a $\sqrt p/\varepsilon^3$ term for $p$ groups, suppressing dimension and logs. Substituting the group sizes gives an $\varepsilon^{-4}$ requirement on a piece. They apply it down to pieces of size $\varepsilon m$. Their proof uses Kikuchi matrices. The claim that both earlier proofs implement the identical block argument is too strong.
- [HKM, SODA 2023, Remark 4.2 and proof of Lemma 4.5](https://arxiv.org/pdf/2207.10850#page=19). The question is explicit. Their deletion parameter $\eta$ and group threshold $\tau_t$ both scale as $\varepsilon^{-2}$. The bound on the squared-objective cross term scales as $\sqrt{\eta/(m\tau_t)}$ times dimension and log factors. The two powers cancel inside the ratio. Requiring the result to be $O(\varepsilon^2)$ costs $\varepsilon^{-4}$. Here the variance and norm terms after squaring are linear in $m$, giving $1/m$ after normalization.
- I also checked [larger fields](https://arxiv.org/abs/2508.18185), [Sherali–Adams, Theorem 4.2](https://arxiv.org/pdf/2608.18048), [random-scope Kikuchi](https://arxiv.org/abs/2607.29672), and [semirandom planted recovery, Fact 2.4 and Remark 3.3](https://arxiv.org/pdf/2611.08114). These have different hypotheses, degree dependence, or weaker rates. This search cannot establish priority conclusively.

Line 25 should specify equivalence to bounds for **this same SoS relaxation**. A different algorithm's success need not control SoS. For the reverse direction, a fixed-success-probability SoS bound for arbitrary multiplicities and all tolerances implies an expectation bound by lower-tail bounded differences. Approximate $W$ by frequencies as $m\to\infty$ and apply the multivariate CLT to grouped signs divided by $\sqrt m$. For fixed $d$, their $\ell_1$ norms have bounded second moments, giving uniform integrability. Lower degrees are separate.

For a matching worst-case multiset obstruction at fixed odd $k$, [KMOW, Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/1701.04521) gives $M=\tilde\Omega(d^{k/2})$ scopes where fixed-degree SoS fits random signs with high probability, by averaging over scopes. Repeat each scope an odd $t$ times. The majority signs are independent fair signs. A lift fitting them scores $\sum_{i=1}^M|\sum_{j=1}^t\xi_{ij}|=\Omega(M\sqrt t)$ with high probability by Khintchine and concentration across groups. The normalized bias is $\Omega(1/\sqrt t)$. This supports the exponent for fixed-degree SoS on multisets. It gives no unconditional lower bound for general polynomial-time algorithms or the corresponding simple-graph product lower bound.

## 3. Privacy, accuracy and implementation

**Privacy.** Fix the past transcript, including a deterministic rule for solving the projection. The ramp sensitivity is $8/(\alpha n)$. Both numerator and normalizer contribute to the draw ratio, giving $e_d=8T/(\alpha n)$. For fixed sampled indices the whitened vector has sensitivity at most $2/(\sigma_0 n)$, including when the support is tiny. These are valid conditional kernels.

Lines 265–271 should not claim that each extracted subsequence alone satisfies its own budget. Later draws depend on earlier Gaussian releases, and later Gaussian supports reveal sampling information. One can track two sets of conditional privacy-loss increments in the full filtration. A shorter independent repair uses [Bun–Steinke, Propositions 1.3–1.4 and Lemmas 2.3, 2.5](https://arxiv.org/pdf/1605.02065). Adaptive composition on the actual transcript gives
$$
\rho\le ST e_d^2/2+T(2/(\sigma_0 n))^2/2
\le \frac{\varepsilon^2}{64\ln(2/\delta)}+
\frac{\varepsilon^2}{128\ln(4/\delta)\ln(5T/\delta)}.
$$
The second inequality uses the sampling condition in line 267. Hence $\rho+2\sqrt{\rho\ln(2/\delta)}<\varepsilon$. This proves $(\varepsilon,\delta/2)$ privacy with the same parameters and leaves room for finite sampling error. Below the public sample threshold, return a constant synopsis if privacy is promised for every $n$.

**Accuracy.** The empirical moment vector is feasible by averaging rank-one lifts. Comparing the objective with that vector gives line 277 with the stated additive tolerance. The two support functions handle even parities without central symmetry. Each is 1-Lipschitz. The two Gaussian tails cost $\beta/(2T)$ in total. The weighted empirical MSE bound $\alpha^2/1024$ gives mean ramp loss at most $1/8$.

The uniform deviation proof works conditionally on the past. Centering the ramp costs at most $1/(2\sqrt S)$. Symmetrization, absolute contraction, Gaussian comparison and the two support functions give $32\sqrt{\pi/2}$ times width divided by $\alpha\sqrt S$. Repeated indices have variance $\widehat W_U/S$ after averaging. A sample change alters the uncentered supremum by at most $1/S$. Thus McDiarmid and the chosen $S$ suffice, taking $C_1\ge1$ without loss. The median argument also covers even $T$. The exponent gap exceeds $1/11$.

For width bound $H$, the two sample requirements up to constants are
$$
\frac{T^{3/2}\sqrt{\ln(2/\delta)}}{\varepsilon\alpha}
\left(\frac H\alpha+\sqrt{\ln(4T/\beta)}\right),
\qquad
\frac{\sqrt{T\ln(4/\delta)\ln(5T/\delta)}}{\varepsilon\alpha^2}
\left(H+\sqrt{\ln(4T/\beta)}\right).
$$
Substitution gives lines 61 and 70, including $L_{\delta,k}$ for constant $\delta$. The third term dominates both confidence contributions. Line 62 needs a qualification on $\beta$. For $\beta=\exp(-d^4)$ its displayed sufficient sample bound already exceeds $d$ even with constant privacy parameters. Require that third term after division be $o(d)$, or give the concrete parameters above.

**Computation.** The identity lift has unit spectral margin in the affine space. Coordinates indexed by equal symmetric differences give an inverse-polynomial inner radius and polynomial outer radius in the matrix dimension. A convex quadratic objective admits polynomial-time additive optimization for bounded rational inputs. The projected vector can be made feasible by preserving the equalities and mixing a sufficiently accurate approximate matrix with the identity. Include coefficient bit lengths. Fixed ADMM iteration counts provide no such guarantee.

For a Turing-model statement, budget $\beta/2$ for the ideal analysis. Round and cap the *released* Gaussian coordinates before solving and use those outputs in all later updates. A per-coordinate grid of spacing $\alpha^2/10^6$ perturbs a difference of two weighted objectives by at most four spacings, since the weights sum to one. Tighten solver tolerance by a factor of two. Choose the cap by a union bound using coordinate standard deviation at most $\sigma_0\sqrt S$, with overflow probability below $\beta/4$. These changes are post-processing within each round. Approximate the finite categorical and discretized normal kernels to total transcript variation $\tau\le\min(\beta/4,\delta/[2(1+e^\varepsilon)])$ by allocating error per draw and coordinate. Binary search on a dyadic grid with finite-precision CDF evaluations suffices. The privacy loss in $\delta$ is at most $(1+e^\varepsilon)\tau$. State the output size in words and include public parameter encoding lengths in bit complexity. The sample hypothesis bounds the required inverse accuracy and logarithmic privacy precision. Precomputing medians also avoids storing every round in the final synopsis.

**DP novelty.** [Dwork–Nikolov–Talwar, Theorems 1.1–1.2](https://arxiv.org/pdf/1308.1385) already handle arbitrary distributions and boosting. Their worst-case count error has a $\sqrt n\,d^{\lceil k/2\rceil/4}$ factor. [Cohen-Addad et al., Theorems 2.2, A.4–A.5 and Fact B.16](https://arxiv.org/pdf/2406.04868) give average error and use i.i.d. tensors. The arbitrary-weight width supplies the missing step for worst-coordinate accuracy. I found no prior solution in the sources checked. Polynomial time in the histogram universe size, e.g. [this pure-DP result, Theorem 2](https://arxiv.org/pdf/2611.04721), can still cost exponential time in the number of attributes.

## 4. Remove or narrow the claimed barriers

Line 358 needs a Boolean, square-free, uniform-weight lower bound with the stated logarithmic precision. [Hopkins et al., Theorem 6.6](https://arxiv.org/pdf/1710.05017#page=32) states a sphere constraint and an exponent loss. The sparse XOR lower bound above gives a worst-weight obstruction. Neither citation alone supplies the claimed uniform Boolean result. Even a matching global width lower bound would only limit this analysis without a risk argument. At line 362, the stated upper bound on width cannot be read as a lower bound. Also the subset basis saturates at $2^d$ for large $k$.

Line 360 fails as a universal example. At $d=100,\alpha=0.1$, taking all 100 eigenvectors gives $Y=I$ and both quantities vanish. Further, a database realizing $I_d$ needs at least $d$ rows by rank. More fundamentally, a high-scoring point at radius $\alpha$ does not show the projection chooses that radius.

Here is a competing calculation in the experiment's symmetric noise model. Set $\widetilde G=(\sigma_0/\sqrt d)W$ for a standard GOE matrix with off-diagonal variance $1/d$. Adding its diagonal changes no objective difference. Let $\hat Y$ maximize $2\langle\widetilde G,Y-I\rangle-\|Y-I\|_F^2/d^2$ over the elliptope. Fix a small fraction $q>0$. Diagonally normalize the projector on the top $\lfloor qd\rfloor$ eigenvectors to obtain $Y_q$. By the Haar diagonal concentration and semicircle argument in [Montanari–Sen, equations 139–146](https://arxiv.org/pdf/1504.05910#page=30), with high probability its operator norm is $O_q(1)$ and $\langle W,Y_q\rangle/d\ge\lambda_q-o(1)$, where the upper $q$ semicircle quantile $\lambda_q\to2$ as $q\downarrow0$. Every feasible $Y$ has trace $d$, so $\langle W,Y\rangle/d\le2+o(1)$. Optimality therefore gives
$$
\|\hat Y-I\|_F^2/d^2
\le O_q(1/d)+2\sigma_0\sqrt d\,(2-\lambda_q+o(1)).
$$
For $d\alpha^2\to\infty$ and $\sigma_0\sqrt d=O(\alpha^2)$, take $d\to\infty$ then $q\downarrow0$. The squared error is $o_{\Pr}(\alpha^2)$ at this center. This does not establish a better worst-case exponent. It shows why the specific witness cannot prove the asserted constant-scale lower bound.

## 5. Reproduction and attempts to falsify the proof

I ran `uv run --with numpy --with scipy python3 verify.py`. All five suites passed with exit code 0. I also ran [independent.py](/tmp/astra-ref-prob01/independent.py) and [checks.py](/tmp/astra-ref-prob01/checks.py) with the same environment from the manuscript directory. The scripts are temporary. The first uses the supplied solver only for its final regression probes.

- I enumerated all 511 nonempty $3\times3$ supports, every signing and two ordered-pair masks, totaling 39,364 cases. I used overlapping tuple labels and a deliberately low norm cutoff of 2.2. It split the signings on 88 supports. Both second-moment inequalities held. An asymmetric event forced a nonzero mean of norm 0.25. Centering and reconstruction still worked.
- I generated 90 graphs on 24 actual vertices in three equal parts. They mixed dense slices, stars and random matchings. I enumerated assignments on two parts and optimized the remaining signs exactly. All graphs retained edges. The largest Boolean optimum divided by the full spectral upper bound was 0.563. The optimum exceeded the residue-only bound in all 90. [Test 2](./verify.py#L258) returns zero on fully peeled graphs and [sums only residual buckets](./verify.py#L362). It uses $d$ vertices per part. The reported range on line 380 excludes zeros and cannot describe a certificate for the full instance.
- I computed exact random-walk distributions on three independent scopes, including multiplicities $(1,1,10000)$. The expected maximum was 81.7865 against the Gaussian comparison bound 102. I also tested 1,000 skewed weight vectors with zeros, all pairs of replacement rows in a four-attribute example, and 1,280 privacy parameter combinations with illustrative constants. No tested inequality failed. Finite experiments cannot verify an asymptotic rate.
- With $d=6$, the sole coefficient $c_{012}=10000$, $\rho=1$ and 400 iterations, [the linear solver](./verify.py#L486) returned about $2.84\cdot10^{-24}$. The exact Boolean and SDP maxima are both 10,000. This is a valid signed multiset objective. At $d=5$, uniform query weights and all noisy targets equal to one, [the projection routine](./verify.py#L438) returned weighted loss 0.07173 after 350 iterations at $\rho=2$. The optimum is zero. At $\alpha=0.25$ the requested tolerance is $6.25\cdot10^{-6}$. These gaps disprove the descriptions of the numerical routines as exact. Use dual bounds or label the outputs as feasible heuristics.
- [Test 3c](./verify.py#L590) uses four times the specified per-round privacy parameter for its chosen $T$. Its 0.678 parity error exceeds the target 0.25. [Test 5a](./verify.py#L690) checks three draws and never asserts a scaling law. [Test 5b](./verify.py#L738) estimates one orientation by Monte Carlo. The overlap argument succeeds analytically. These tests are useful for debugging and should be described accordingly.

**Recommendation.** Retain the weighted-width, refutation and private-release results. Correct the runtime and privacy wording, narrow the novelty claims, and remove the unsupported necessity statements. None of these changes requires a new spectral estimate.
