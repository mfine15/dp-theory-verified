# One shuffled message for a Euclidean sum

Research note, 16 December 2026. **Part B, matching rates in specified models.** This is a proof proposal, without independent peer review. The claim of novelty is limited to the refinements below. In the high-dimensional example the multi-message protocol uses order $d$ messages per user. The scalar polynomial gap and the fixed-dimensional power of n were already known.

## 1. Statement

Inputs are arbitrary deterministic $x_i$ in the closed Euclidean unit ball of $\mathbb R^d$. Risk is worst-case expected squared Euclidean error for **the sum**. Divide every rate by $n^2$ for the empirical mean. We allow bias, arbitrary measurable analysis and unbounded message length. Users have independent private randomness conditional on an input-independent public seed $W$. Shuffle DP means replacement DP for the public seed **and the whole shuffled multiset**. A uniformly permuted list is equivalent. Messages and seeds are standard Borel. An absent single message can be padded with a distinguished symbol because $n$ is known. There is one simultaneous round, no shared secret, and no dropout requirement.

In the common model all users apply the same kernel conditional on $W$. The heterogeneous model allows a user index in that kernel. Let $S$ and $S_{\rm het}$ denote the respective one-message minimax risks. Write $M$ for multi-message risk with unrestricted finite cap and $C$ for central risk. Throughout, $n$ is sufficiently large, $d\ge1$, logs are natural, and $0\le\delta\le n^{-2}$. Put
\[
 L=\log(1/\delta),\quad H=\min(n,L),\quad T=n/H
\]
with $L=\infty$ at zero. Constants in $\asymp$ are universal unless qualified.

**Theorem 1.** For $0<\varepsilon\le1$, put $A=T\varepsilon^2$, $b=\log(1+A)$. Then
\[
 \boxed{\quad S\asymp
 \begin{cases}
 n(1+A)^{-2/(d+2)} & d<b,\\
 n\min\{n,d/b\}&d\ge b .
 \end{cases}\quad} \tag{1}
\]
The second line also holds for $S_{\rm het}$ when $A\ge1$. Both lines hold for $S_{\rm het}$ at $\delta=0$ (here $T=1$ and $A=\varepsilon^2\le1$, so $b=\log(1+\varepsilon^2)\le\log 2<1\le d$, making the $d<b$ branch vacuous and leaving $S_{\rm het}\asymp S\asymp n\min\{n,d/\varepsilon^2\}$). At $\varepsilon=0$ the rate is $n^2$.

**Theorem 2.** For $0<\varepsilon\le1$ and $0<\delta\le n^{-2}$,
\[
 \boxed{ M\asymp C\asymp \min\{n^2,\ d\min(d,L)/\varepsilon^2\}. } \tag{2}
\]
The upper bound uses a common kernel and $O(d(1+(L+\log d)/\log n))$ messages per user, each of $O(\log(nd)+L)$ bits. The central result includes $\delta=0$. We do not use a statistical simulation to claim pure shuffle privacy.

**Consequences.** At fixed positive $\varepsilon\le1$ and $\delta=n^{-p}$ for fixed $p\ge2$, the scalar one-message RMSE is $\asymp n^{1/6}(\log n)^{1/3}$ versus constant multi-message RMSE. At $d=\lceil\log n\rceil$ the **heterogeneous** one-message MSE is $\asymp n$ versus $\asymp\log^2 n$, a tight RMSE ratio $\asymp\sqrt n/\log n$. For $\log n\le d\le n$ the same ratio holds. Both risks saturate eventually, so a universal polynomial separation across all privacy and dimension regimes would be false.

**Theorem 3 (larger budgets).** For $\varepsilon>1$ put $b=\varepsilon+\log T$.

* For $d\ge b$, $S_{\rm het}\asymp S\asymp n\min(n,d/b)$.
* For pure DP and $d<b$, $S_{\rm het}\asymp S\asymp n e^{-2\varepsilon/(d+2)}$.
* For approximate DP, $1<\varepsilon\le\log T$ and $d<b$, set $z=(e^{-\varepsilon}/(1+\varepsilon))^{d/(d+2)}$. Then
\[
 S\asymp n(z/T)^{2/(d+2)}. \tag{3}
\]
This last line uses a second smoothing scale. No uniform low-dimensional approximate formula is asserted for $\varepsilon>\log T$. For any fixed bounded interval $1\le\varepsilon\le E$ the rate of (1) at 1 holds for the common model with constants depending on $E$ (including when $T<e^E$, by the packing argument in Section 5.1 and the bounds in Sections 6–7).

## 2. Positioning and audit of prior work

Web and arXiv checks through the stated date located these relevant results. Searches cannot establish priority or exclude simultaneous work.

* Balle, Bell, Gascón and Nissim, [The Privacy Blanket of the Shuffle Model](https://arxiv.org/abs/1903.02837), establish the scalar single-message power and an upper bound with logarithmic privacy dependence. The posterior reduction below follows that tradition.
* Asi, Feldman, Nelson, Nguyen, Talwar and Zhou, [Private Vector Mean Estimation in the Shuffle Model: Optimal Rates Require Many Messages](https://proceedings.mlr.press/v235/asi24a.html), [arXiv text, Theorems 1.3–1.4 and Appendix B](https://arxiv.org/pdf/2404.10201), already give the fixed-dimensional exponent and important message bounds. Their displayed upper bound uses $O_\delta$, and their displayed lower bound has a factor $d$. One should **not** extrapolate that display to uniform growing $d$ on the unit ball. Appendix B computes distances on the unit-side cube, whose Euclidean radius grows as $\sqrt d$. Scaling squared error to a unit ball costs order $d$. Independently, the construction in Section 6 gives $O(n)$ at $d=\lceil\log n\rceil$ and polynomially small delta, excluding a uniform $\Omega(d n^{d/(d+2)})$ in that normalization. Even clipping at $n^2$ would not fix this example.
* Takagi and Liew, [Analysis of Shuffling Beyond Pure Local Differential Privacy](https://arxiv.org/abs/2601.19154) and [Shuffling-Aware Optimization for Private Vector Mean Estimation](https://proceedings.mlr.press/v306/takagi26a.html), study the shuffle index and asymptotic optimality for unbiased mechanisms. Feldman and Shenfeld, [Privacy Amplification by Shuffling via Random Allocation among Clones](https://arxiv.org/abs/2611.37850), give a recent amplification analysis. Here the converse starts directly from finite-sample hockey-stick DP for an arbitrary analyzer, allowing kernels to change with $n,d$. We claim rates, not leading asymptotic constants.
* The comparisons adapt the fingerprinting idea of Steinke and Ullman, [Between Pure and Approximate Differential Privacy](https://arxiv.org/abs/1501.06095), and anonymous additive sharing as in Balle et al., [Private Summation in the Multi-Message Shuffle Model](https://arxiv.org/abs/2002.00817). For pure multi-message results see Ghazi, Kumar and Manurangsi, [Pure-DP Aggregation in the Shuffle Model: Error-Optimal and Communication-Efficient](https://arxiv.org/abs/2305.17634). The comparator is included to fix the normalization and make the separation self-contained.
* Related lower-bound techniques for multi-message shuffle DP and information-constrained estimation appear in Chen, Ghazi, Kumar and Manurangsi, [On Distributed Differential Privacy and Counting Distinct Elements](https://arxiv.org/abs/2009.09604) (ITCS 2021), Balcer, Cheu, Joseph and Mao, [Connecting Robust Shuffle Privacy and Pan-Privacy](https://arxiv.org/abs/2004.09481) (SODA 2021), Cheu and Ullman, [The Limits of Pan Privacy and Shuffle Privacy for Learning and Estimation](https://arxiv.org/abs/2009.08000) (STOC 2021), and Acharya, Canonne, Sun and Tyagi, [Unified Lower Bounds for Interactive High-Dimensional Estimation under Information Constraints](https://arxiv.org/abs/2010.06562). A direct single-message union bound yields a density ceiling of order $ne^\varepsilon$, which alone loses the sharp $T\varepsilon^2$ scale; Section 3 instead tests a product of report scores. For interactive local models (adaptively selected batches or repeated public-blackboard rounds, which do not follow from anonymous one-round aggregation), see Joseph, Mao, Neel and Roth (FOCS 2019), Joseph, Mao and Roth, [Exponential Separations in Local Differential Privacy](https://arxiv.org/abs/1907.00813) (SODA 2020), and the separate shuffle regression work [On the Limits of Sparse Linear Model with Shuffled Differential Privacy](https://arxiv.org/abs/2610.32822). No Part A theorem is claimed.

## 3. A converse for a common kernel

Write $D_a(P,Q)=\int(dP-a\,dQ)_+$, the largest excess over events, with $a=e^\varepsilon$. DP bounds both directions by $\delta$. For any fixed adjacent inputs the conditional excesses given $W$, summed over directions, have expectation at most $2\delta$. This follows by integrating the positive parts of the joint densities using the common seed marginal. Densities used below can be taken jointly measurable by taking ratios on increasing finite generating partitions and passing to their martingale limits. Only finitely many inputs are needed in the Radon–Nikodym channel bounds of Sections 3–5.

Fix a background input $y$ and an alternative $x$. At a seed write $Q=R_y$, $P=R_x$. Compare $Q^n$ to a uniformly placed $P$ among $n-1$ copies of $Q$. Denote the sum of conditional excesses by $s$. For $0<\varepsilon\le1$ we may raise $\varepsilon$ to $\max(\varepsilon,\sqrt H/n)$ for the lower bound. This replaces $A$ by $\max(A,1/n)$, which does not change (1) up to constants. In this section use the raised parameter.

**Lemma.** For each $x$ there are probability kernels $P'_x$ such that
\[
 \mathbb E_W {\rm TV}(P_x,P'_x)\le 6\delta,\qquad
 \mathbb E_W\chi^2(P'_x\|Q)\le C_0 A. \tag{4}
\]
Here and below numbered constants are absolute. We give details including the exceptional seeds.

First suppose $s\le\varepsilon$. Clip $P$ to $B Q$, $B=1+32n\varepsilon$, including removal of singular mass. For the set $F$ where the ceiling is exceeded, let $p=P(F),q=Q(F)$. Independently retain hits with probability $\lambda=\min(1,1/(2nq))$, interpreted as 1 at zero. The probability of any retained hit increases by
\[
 \lambda(p-q)(1-\lambda q)^{n-1}
 \le (a-1)n\lambda q+s.
\]
The power is at least $1/2$ and $a-1\le2\varepsilon$. If $\lambda<1$, the left side exceeds $8\varepsilon$ and the right side is at most $2\varepsilon$. Thus $\lambda=1$ and $p-Bq\le2s$. Redistribute this removed mass onto $Q$ to get $P'$ with density $r\le B+1$ and TV cost at most $2s$. Conditional shuffle excesses for this new pair are each at most $(1+2e)s$ by TV. Under $Q^n$ the new likelihood ratio is $1+Z$, with
\[
 Z=n^{-1}\sum_j(r(Y_j)-1),\quad \sigma^2=\mathbb E Z^2=\chi^2(P'\|Q)/n.
\]
Each summand including $1/n$ is bounded in absolute value by $34\varepsilon$. Independence and centering give
$\mathbb E Z^4\le3\sigma^4+(34\varepsilon)^2\sigma^2$
by expanding and retaining equal indices and pairs. Also $\mathbb E|Z|\le 2(a-1+(1+2e)s)=O(\varepsilon)$. Hölder gives
$\sigma^3\le\mathbb E|Z|(\mathbb E Z^4)^{1/2}$, so $\sigma=O(\varepsilon)$.

On seeds with $s\le\delta^{3/5}$ as well, the two nonnegative variables $V_+=(Z-(a-1))_+$ and $V_-=(-Z-(1-a^{-1}))_+$ have first moments at most $(1+2e)s$ and fourth moments $O(\varepsilon^4)$. Hence $\|V_\pm\|_2=O(\varepsilon(s/\varepsilon)^{1/3})$ by interpolation. For either sign take $h=(\pm(r-1))_+$, $D=Qh^2$, where $Qh$ denotes integration. If $D>0$, set $u=\sqrt{H/(100nD)}$ and test with
\[
 F_*=\prod_j\frac{1+u h(Y_j)}{1+u Qh}.
\]
It has mean 1 and second moment at most $e^{H/100}$ under $Q^n$. Independence yields
\[
 \frac{uD}{1+uQh}=\mathbb E[\pm Z F_*]
 \le 2\varepsilon+\|V_\pm\|_2 e^{H/200}=O(\varepsilon).
\]
Indeed $\delta^{3/5}/\varepsilon\le\delta^{1/10}$ since $\varepsilon\ge1/n\ge\sqrt\delta$. Also $u Qh\le1/10$. Thus $D=O(n\varepsilon^2/H)$ for both signs. The remaining seeds with $\delta^{3/5}<s\le\varepsilon$ have probability at most $2\delta^{2/5}$ and use the crude $O(n\varepsilon^2)$ bound, enough since $H\delta^{2/5}=O(1)$. When $\delta=0$ the exceptional set is null.

For $s>\varepsilon$ a different choice is needed. The same thinning argument with $\varepsilon$ replaced **in the ceiling only** by $s$ gives removed mass at most $2s$ at ceiling $1+32ns$ and redistributed density at most $2+32ns$. Hence $\chi^2\le 1+32ns\le33ns$. Its expectation is $O(n\delta)$, at most $O(A)$ since $A\ge1/n$. Total expected TV is at most $4\delta$. This proves (4).

**Pure privacy for heterogeneous users.** For any changed user, test DP with the bounded nonnegative symmetric function $\prod_j(1+u1_F(Y_j))$ for each positive integer $u$. Conditional independence cancels all unchanged positive factors, and $u\to\infty$ gives $P_i(F)\le e^\varepsilon Q_i(F)$ for almost every seed. For a finite hard family take a common full-measure set over a countable generating algebra, then use monotone classes. Thus pure shuffle implies local privacy here, even without symmetry. It gives (4) directly for $\varepsilon\le1$ by the two-sided density bounds, and $P_i\le e^\varepsilon Q_i$ for all budgets.


## 4. Heterogeneous information bound

This section covers $A\ge1$ for small budgets and every $\varepsilon>1$. Write $Q_i$ for user $i$'s kernel at input 0, $Q=n^{-1}\sum Q_j$, and $P$ for that user's kernel at $x$. These laws depend on $W$. Clip $P$ at $anQ$, obtaining a subprobability $P^0$ of mass $1-\rho$. The expected $\rho$ is at most $\delta$ by applying DP to the event that **some** report lies in the seed-dependent excess set. The null probability is at most the sum of its probabilities under all $Q_j$. Put $P'=P^0+\rho Q$. This costs at most $\delta$ in expected TV.

For $h=d(P^0-aQ_i)_+/dQ$ set $v=\|h\|_{L^2(Q)}$ and $g=h/v$ (zero when $v=0$). Let $u=\sqrt{H/(100n)}$. Test with
\[
 F_*=\frac{\prod_j(1+u g(Y_j))}{\prod_{j\ne i}(1+u Q_jg)}.
\]
Use the subprobability alternative with changed law $P^0$. Its excess against the null is still at most $\delta$ jointly with the seed. Moreover, conditional on $W$, the unchanged normalizers cancel to give $\int F_*\,d{\rm null}(\cdot\mid W)=1+uQ_ig\le 1+u\sqrt{nQ(g^2)}\le 1+\sqrt{H}/10<\infty$ uniformly in $W$ (since $Q_i\le nQ$), so the difference $\int F_*\,d{\rm alt}^0-a\int F_*\,d{\rm null}$ is unconditionally finite even when $v(W)\to0$ makes $g$ unbounded across seeds. For any nonnegative test $F$ with finite null and alternative integrals, the alternative integral minus $a$ times the null integral is at most $\sqrt{\delta\int F^2\,d{\rm alt}}$, by Cauchy–Schwarz against the positive excess measure. The unchanged factors in the second moment cost at most $\exp(u^2 n)$ since $\sum Q_j g^2\le n$. The changed one costs at most $2(1+an u^2)$. Therefore
\[
 u\mathbb E_W v\le a-1+\delta+
 \sqrt{2\delta e^{H/100}(1+aH/100)}. \tag{5}
\]
Here the first moments cancel the unchanged normalizers exactly. For $\varepsilon\le1$, $A\ge1$ implies $\varepsilon\ge\sqrt{H/n}$ so the right side is $O(\varepsilon)$. For $\varepsilon>1$ it is $O(a)$.

With $B_i=(Q_i+Q)/2$, the density bound $P'\le aQ_i+(h+1)Q$ gives $\|dP'/dB_i\|_{L^2(B_i)}\le\sqrt2(a+v+1)$. Jensen under $P'$ bounds KL by twice the log of this norm. A second Jensen over seeds in (5) gives
\[
 \mathbb E_W {\rm KL}(P'\|B_i)\le C_1 b. \tag{6}
\]
In the common case for small budgets use (4) instead, with $B_i=Q$ and $\mathbb E{\rm KL}\le\log(1+C_0 A)$. In the pure case the local bounds give (6) directly. These constructions use the same reference for every input of a given user. For any fixed finite input prior, the mutual information between one input and its labeled report conditional on $W$, averaged over $W$, is at most $C_1b$. Indeed the average KL to the reference equals mutual information plus the KL of the marginal to the reference. For independent inputs, all modified reports together with $W$ differ from the original labeled experiment by at most $6n\delta$ in TV by coupling. We transfer bounded tests, never a large squared loss via this TV estimate.

## 5. Statistical lower bounds

### 5.1. The high-dimensional branch

First, at $d\ge c_* b$ for any fixed $c_*>0$ we have a lower bound $\Omega_{c_*}(n)$ under (6). Pack the unit ball at separation $\eta$ with at least $\eta^{-d}$ points by a maximal packing and volume covering. Take $\eta$ a sufficiently small fixed constant depending on $c_*,C_1$. Under the uniform prior on this packing, decoding one input from its own labeled modified report and $W$ has error at least $1/2$. Indeed for $m$ labels the conditional entropy is at most $\log 2+p_{\rm err}\log m$ by splitting on correctness, while it is at least $\log m-C_1 b$. The original report has error at least $1/2-6\delta$. Nearest-point decoding turns this into a squared loss lower bound $(\eta/2)^2(1/2-6\delta)$. With i.i.d. inputs, given all labeled reports and $W$ the posteriors factor. The conditional mean minimizes squared error by expanding the square. For the sum its risk is the sum of the individual posterior variances in trace, proving the claim even with labels.

For $d$ much larger than $b$ we need more. Take $\theta$ uniform on $\{\pm1\}^d$, and independent samples of $X=U/\sqrt d$ with independent signs of means $\alpha\theta_j$, $0<\alpha\le1/2$. For one modified report at fixed seed denote its law by $m_\theta$ and its posterior sign means by $v_j$. Flipping bit $j$ changes the likelihood by
\[
 \frac{dm_{\theta^{\oplus j}}}{dm_\theta}-1
 =\frac{-2\alpha\theta_j}{1-\alpha^2}(v_j-\alpha\theta_j).
\]
This follows by conditioning the input likelihood ratio. The KL of a posterior to the product prior is at least the sum of the marginal KLs (the difference is KL to the product of posterior marginals). Binary KL is at least twice the squared change of success probability by second derivative $1/[p(1-p)]\ge4$. Hence
\[
 \sum_j\mathbb E_W\chi^2(m_{\theta^{\oplus j}}\|m_\theta)
 \le16\alpha^2 C_1 b .
\]
KL is bounded by chi-square by $\log t\le t-1$, and conditional product KL adds over users. Thus the average TV across oriented edges of the modified experiment is at most $\sqrt{8n\alpha^2 C_1 b/d}$. Here TV squared is bounded by half KL by projecting to a maximizing event and using the binary bound (conditioning decomposes KL into event KL plus nonnegative terms). Take $\alpha^2=c\min(1,d/(nb))$ with small enough absolute $c$ that this TV is at most $1/4$. Original average TV increases by at most $12n\delta=o(1)$. Testing each bit on paired neighbors therefore makes at least $d/4$ expected sign mistakes on average, since the two error probabilities sum to at least one minus TV. The population mean risk is at least $\alpha^2/4$.

The empirical mean is within root mean squared distance $1/\sqrt n$ of the population mean by independence. The triangle inequality in $L^2$ thus gives sum MSE $\gtrsim n\min(n,d/b)$ when $d/b$ exceeds a sufficiently large constant. Below that constant the preceding packing lower bound suffices. This proves the high-dimensional claims. At $\varepsilon=0$ one may also directly compare opposite constant data sets. Group TV is at most $n\delta$ by telescoping, so distinguishing the two sums costs order $n^2$ squared error even centrally.

### 5.2. The low-dimensional branch at small or pure budgets

Use (4) for a common kernel, with background $y=0$. For any seed-dependent event $F$,
\[
 \Pr_{W,P_x}(F)\le6\delta+\sqrt{(1+C_0A)\Pr_{W,Q}(F)}.
\]
Under pure privacy use instead $\Pr_{W,P_x}(F)\le e^\varepsilon\Pr_{W,Q}(F)$ for each kernel. Write $K=1+A$ in the first case and $K=e^\varepsilon$ in the pure case. Pack a ball of radius $1/8$ centered at $e_1/2$ at separation $3r$, with $r=c K^{-1/(d+2)}$, $c<1/48$. There are at least $(24r)^{-d}$ points. Use prior mass $1/2$ at 0 and the rest uniformly over these points. For any estimator of one input from its report and seed, either the average probability of error at least $r$ on the packing is at least $1/4$, or at least half the points have success at least $1/2$. In the latter case each corresponding disjoint radius-$r$ decision region has probability $\gtrsim1/K$ at 0. Every such decision costs a constant squared error at 0. Thus the prior risk is at least a constant times $\min(r^2,(24r)^{-d}/K)\gtrsim r^2$. The posterior argument in 5.1 multiplies by $n$. This proves the small-budget and pure lower bounds.

## 6. Matching one-message constructions

All reports in the constructions are independent given the inputs. We sum unbiased decodings unless zero output with risk at most $n^2$ is better. The following elementary privacy calculation will be used repeatedly.

Suppose every report law contains a common component $\beta U$ and has density $f_x$ relative to $U$. Expose which of the other $n-1$ users used that component and all their remaining reports, leaving $m$ blanket reports and one changed report in random order. The exposure is input-independent with respect to the change. Conditional on it, the density against $U^{m+1}$ is the empirical average $\bar f_x$. Except with probability $\exp(-(n-1)\beta/8)$, $m\ge(n-1)\beta/2$. For $0<\varepsilon\le1$, if $0\le f_x\le K$ and $n\beta\varepsilon^2/K\ge C_2 L$, the mechanism is $(\varepsilon,\delta)$-private. In fact, for either candidate input the average of its density on the $m$ blanket draws is within $\varepsilon/8$ of 1 except with probability $2\exp(-c m\varepsilon^2/K)$. The extra draw changes the average by at most $2K/(m+1)$ on that event. Both densities then lie in $[1-\varepsilon/4,1+\varepsilon/4]$ with total failure at most $\delta$ under either changed law, and the ratio is at most $e^\varepsilon$. If $|f_x-1|\le\lambda\le1/2$, $\beta=1/2$ suffices and the condition becomes $n\varepsilon^2/\lambda^2\ge C_2 L$ provided $n\ge C_2 L$ and $\lambda\ge\varepsilon/4$. For smaller $\lambda$ the local density ratio alone suffices. These concentration estimates follow by the chord inequality $\mathbb E e^{t V}\le 1+(e^t-1)\mathbb EV$ on $[0,1]$. Optimizing Markov's inequality for sums of independent copies gives exponent $-m\mu (s\log s-s+1)$ at $s$ times the mean $\mu$, above for $s>1$ and below for $s<1$. Use $s\log s-s+1\ge(s-1)^2/4$ on $[0,2]$, and rescale $f/K$ or $(f-1+\lambda)/(2\lambda)$ as appropriate.

**Direction reports.** For uniform sphere measure $U_0$ let $c_d=\mathbb E|V_1|$ for $V\sim U_0$. Then $c_d\ge1/\sqrt{3d}$. Indeed $\mathbb EV_1^2=1/d$ and $\mathbb EV_1^4=3/(d(d+2))$ by rotation (expand the fourth power of $(V_1+V_2)/\sqrt2$ and then $(\sum V_i^2)^2$), also valid in dimension one. Interpolation gives the claim. A draw of density $1+\lambda\|x\|\operatorname{sign}\langle x,V\rangle$ has mean $\lambda c_d x$ by reflection, taking sign at zero to be 0. Decode by division by $\lambda c_d$.

For $A$ at most a large fixed constant $A_0$, take $\lambda=c\sqrt A$ with sufficiently small fixed $c$. When $T<C_2$ use local privacy by choosing $c\le1/(4\sqrt{C_2})$. Otherwise $H=L$ and the preceding calculation applies. The sum risk is $O(nd/A)$. If $d<b$ in this bounded-$A$ case, then $d/A\le1$ and $(1+A)^{-2/(d+2)}\ge(1+A_0)^{-2/3}$, so this also suffices for the first line. For $A>A_0$, take $k=\lfloor\frac12\log_2 A\rfloor$ independent direction draws at $\lambda=1$ as **one tuple**, replaced with probability $1/2$ by $k$ uniform directions. Use twice their average divided by $c_d$. For one decoded tuple the trace variance is $\|x\|^2+2(2/c_d^2-\|x\|^2)/k$. Indeed the conditional means are $2x,0$ with equal weights, and the two conditional trace variances are $4(1/c_d^2-\|x\|^2)/k$ and $4/(k c_d^2)$. Thus the risk is $O(n(1+d/k))$, and $\beta=1/2,K\le2^k+1$ meet the condition by taking $A_0$ large. This proves the high branch and works to constant factors whenever $d\ge c_* b$ for fixed $c_*>0$. For pure $\varepsilon>1$ the same tuples at $k=\max(1,\lfloor\varepsilon/(2\log 2)\rfloor)$ have density ratio at most $1+2^k$; for bounded budgets where this exceeds $e^\varepsilon$, simply use the direction at $\lambda=1/4$. Thus for larger approximate budgets use the better of the pure method and the approximate method at 1, since $\max(\varepsilon,\log(1+T))\asymp\varepsilon+\log T$.

**Small-ball reports.** For $d<b$ and $\varepsilon\le1$ let $r=C_3(1+A)^{-1/(d+2)}$. If $r>1/2$, the direction construction suffices because the target is then at least a fixed multiple of $n$. Otherwise report a uniform point in $B(x,r)$ with probability $1-r^2$, and a uniform point in $B(0,2)$ with probability $\beta=r^2$. Decode by dividing by $1-\beta$. The risk is $O(n r^2)$ including the variance of the random switch. Relative to the large ball $K\le1+(2/r)^d$. Since $A r^{d+2}/2^d$ is at least $(1-e^{-1})C_3^{d+2}/2^d$ and can be made arbitrarily large with $C_3$ and $H=L$ here, privacy follows. For pure $\varepsilon>1$ replace $1+A$ by $e^\varepsilon$ and use the local ratio $1+(2/r)^d/r^2\le e^\varepsilon$ in the small-radius case. This finishes (1) and the pure formula.


## 7. A second scale when the approximate budget grows

Assume $1<\varepsilon\le\log T$, so $H=L$. In addition to $z$ in (3) write
\[
 R=(z/T)^{1/(d+2)},\quad g=z^{2/d},\quad s_0=(TR^2)^{-1/d}.
\]
Useful identities are
\[
 TR^{d+2}=z,\qquad R^2/s_0^2=g,\qquad
 (1+\varepsilon)e^\varepsilon g z=1 .
\]
In particular,
$TR^2=T^{d/(d+2)}(e^{-\varepsilon}/(1+\varepsilon))^{2d/(d+2)^2}\ge T^{d^2/(d+2)^2}/(1+\log T)$.
For bounded $T$ the directional upper and Section 5.1 packing lower apply with fixed constants, because $b$ is bounded and $R$ bounded below. For bounded $\varepsilon$ and unbounded $T$ the small-budget upper at 1 suffices, and the following lower works unchanged.

### Lower bound

Take a prior with equal weight at $c=0$ and on each of two uniform balls of radius $1/8$ centered at $\pm e_1/2$ (weight $1/3$ each). Let $a_0,b_0$ be independent draws from the positive and negative balls respectively. Consider an arbitrary decoder of one input from $W$ and a report. Suppose its prior MSE is at most $\kappa R^2$ for a sufficiently small absolute $\kappa$. Set $v=1/100$, let $A_0,B_0$ be the disjoint decoder regions within $vR$ of $a_0$ and $vs_0$ of $b_0$ respectively, and write $P_a,P_b,Q$ for the conditional report laws at $a_0,b_0,c$. Take $T$ sufficiently large that $s_0\le1$. Unlike Sections 3–5, this argument uses no Radon–Nikodym derivatives: joint measurability of the kernel $(W,x)\mapsto R_x$ and the decoder on standard Borel spaces ensures that the ball probabilities below and the indicator-based test function are jointly measurable in $(W,a_0,b_0)$ and the messages, so we integrate the DP inequality directly over the continuous balls (alternatively, one could discretize them onto a finite net).

For a set of triples $(W,a_0,b_0)$ of probability at least $1/2$ we have simultaneously
\[
 P_a(A_0)\ge 3/4,\quad P_b(B_0^c)\le C_4\kappa g,\quad
 P_b(A_0),Q(A_0)\le C_4\kappa R^2(8vR)^d,\quad
 Q(B_0)\le C_4\kappa R^2(8vs_0)^d .
\]
Indeed the first two failure probabilities of decoding have expected values at most $3\kappa/v^2$ and $3\kappa g/v^2$. For the last three quantities, the decoded point must first be a constant distance from the true input, with probability $O(\kappa R^2)$. The independent target center then hits a neighborhood of that point with probability at most the indicated volume ratio. Apply Markov to each, with a large constant, and a union bound. The decoder may be taken deterministic since we need only the posterior mean.

On those triples put $u=100 e^\varepsilon g$ and $h=1+u1_{A_0}-1_{B_0}$. Here $u\ge 1$ since $e^\varepsilon g\ge e^{\varepsilon/3}/(1+\varepsilon)^{2/3}$, and $e^\varepsilon R^{d+2}\le1$ by $T\ge e^\varepsilon$. Thus
\[
 P_a h-e^\varepsilon P_b h
 \ge (3/4)u-e^\varepsilon(C_4\kappa g+u C_4\kappa R^{d+2})\ge u/2.
\]
Compare one $a_0$ with one $b_0$ among $n-1$ copies of $c$. Test using
$F= \prod_j h(Y_j)/[(1+u)(Qh)^{n-1}]$
on the good triples and zero elsewhere. Its joint expectation difference (alternative minus $e^\varepsilon$ times null) is at least $1/8$. The joint excess is at most $\delta$ since we integrate the DP inequality over the two independently sampled inputs and include the seed.

Here a second moment would lose a factor exponential in $\varepsilon$. Use $\eta=16/(1+\varepsilon)$ and $p=1+\eta$. With $q_A=Q(A_0),q_B=Q(B_0)$, we have $Qh\ge1/2$ and
\[
 \log\frac{Qh^p}{(Qh)^p}
 \le C_5\eta\{q_B+(1+\varepsilon)u q_A\}.
\]
Indeed $(Qh)^p\ge1+p(u q_A-q_B)$ by convexity. Subtract this tangent from $Qh^p$ to get $\eta q_B+q_A((1+u)^p-1-pu)$. The bracket is at most $C\eta(1+\varepsilon)u$ by $e^t-1\le te^t$ and $\log(1+u)\le C(1+\varepsilon)$. Use $\log t\le t-1$ and $(Qh)^p\ge 2^{-17}$. The changed factor costs at most 1 after normalization. The identities above give $n q_B\le C_4\kappa L$ and $n(1+\varepsilon)u q_A\le100 C_4\kappa L$. Hence $\mathbb E_{\rm alt} F^p\le \exp(\eta L/2)$ by taking $\kappa$ small. Hölder against the excess measure bounds the expectation difference by $\delta^{\eta/p}(\mathbb E_{\rm alt}F^p)^{1/p}\le\exp(-8L/(17+\varepsilon))<1/8$ for sufficiently large $n$, using $L\ge2\log n$ and $\varepsilon\le\log n$. This contradiction proves the per-input risk bound, and posterior factorization gives $n$ times that bound.

### Upper bound

It is enough to treat arbitrarily large $\varepsilon$ beyond a fixed threshold and $d<c_*\log T$ for sufficiently small absolute $c_*$. In the complementary dimension range $R$ is bounded below, $d<b\le2\log T$, and the direction estimator at 1 suffices. For bounded $\varepsilon$, $z$ is bounded below by a fixed constant.

Take $\beta=D^2 R^2$, $r=D R$ with a large absolute $D$, and
\[
 s=\max\{r,\ 2(C_6/(T\beta))^{1/d}\},\qquad \gamma=\beta/(4s^2).
\]
Choose $C_6$ large first, then $D>2C_6$ large, then $c_*$ small and the budget threshold large. Since $d<c_*\log T$ and $T\ge e^\varepsilon$ is large, $R\le T^{-1/(d+2)}$ makes $r=DR\le 1/2$ and $\beta=r^2\le 1/4$; moreover, $T\beta=D^2TR^2$ satisfies $\frac1d\log(T\beta)\ge\frac{2\log D}{d}+\frac{\frac19\log T-\log(1+\log T)}{d}>\frac{\log C_6}{d}+\log 2$ uniformly over $1\le d<c_*\log T$, so $2(C_6/(T\beta))^{1/d}<1$ and hence $s\le1$. Also $s\le\max(D,2C_6)s_0=Ds_0$ because $R\le s_0$ and $D>2C_6$, whence $\gamma=D^2R^2/(4s^2)\ge R^2/(4s_0^2)=g/4$. Send a uniform point from $B(0,2)$, $B(x,s)$ or $B(x,r)$ with probabilities $\beta,\gamma,1-\beta-\gamma$ respectively. Dividing by $1-\beta$ gives an unbiased report of MSE $O_D(R^2)$, since $\gamma s^2=\beta/4$.

Relative to the blanket $U$ on $B(0,2)$ the density is at most $K=2(2/r)^d$. With the exposure of Section 6, except with probability at most $\delta/4$ there are $m\ge n\beta/4$ blankets for sufficiently large $T$. For the denominator law at $y$, at least $m(s/2)^d/2$ blanket points fall in $B(y,s)$ except with probability at most $\delta/4$, by $m(s/2)^d\ge C_6 L/4$. Thus $\bar f_y\ge\gamma/4$. For the numerator put $J=e^\varepsilon\gamma/8$. For large enough $\varepsilon$, $\log J\ge c(1+\varepsilon)$, since $e^\varepsilon g\ge e^{\varepsilon/3}/(1+\varepsilon)^{2/3}$. The upper-tail estimate of Section 6 bounds the probability that the blanket average exceeds $J$ by $\exp(-c m J(1+\varepsilon)/K)$. Moreover
\[
 m J(1+\varepsilon)/K\ \ge\
 c L D^2 (D/2)^d
\]
by $T R^{d+2} e^\varepsilon g(1+\varepsilon)=1$. This can be made as large a multiple of $L$ as needed, uniformly in $d$. It implies $K/(m+1)\le J$ as $L\ge2\log n$ and $\varepsilon\le\log n$. Including the changed point, $\bar f_x\le2J$ except with probability at most $\delta/4$. The likelihood ratio is at most $e^\varepsilon$ on the good event under the changed law. The argument works in either direction, proving (3).


## 8. Central and multi-message comparison

### Central lower bound

For a path of $t$ replacements, iterating the DP inequality gives multiplicative factor $e^{t\varepsilon}$ and additive error $\Delta_t\le t e^{t\varepsilon}\delta$. We need only $t\le n$, $t\varepsilon\le L/8$ when $\delta>0$.

For $d\le C_7 L$ with $C_7$ a sufficiently large absolute constant, pack the unit ball at separation $1/32$ with at least $32^d$ centers. Use $t=\min(n,\max(1,\lfloor d/(16C_7\varepsilon)\rfloor))$ copies of one center and zeros elsewhere. Then $t\varepsilon\le d$ and, for large $n$, $t\varepsilon\le L/8$ if finite. Average success in disjoint sum balls of radius $t/100$ is at most $e^d/32^d+\Delta_t$ by comparison to all zeros. This yields $\Omega(\min(n^2,d^2/\varepsilon^2))$ with an absolute constant, enough in this range.

For $d>C_7 L$, take
\[
 t=\min(n,\lfloor L/(8\varepsilon)\rfloor),\qquad
 m=\min(\lfloor n/t\rfloor,\lfloor c_8\sqrt{d/L}\rfloor)
\]
where $c_8=1/100$ and $C_7$ is large enough that the latter floor is at least 1. Draw independent $p_j$ uniformly on $[-1,1]$ and $m$ independent sign vectors $U_i$ conditional on $p$, with independent coordinates of means $p_j$. Repeat each $U_i/\sqrt d$ exactly $t$ times and pad with zeros. Then $mt\gtrsim\min(n,\sqrt{d L}/\varepsilon)$. Multiply the sum estimate by $\sqrt d/(mt)$ and clip coordinatewise to $[-1,1]$, calling this $V$. If the worst MSE is below $(mt)^2/400$, then $\mathbb E\|V-\bar U\|^2<d/400$, where $\bar U$ averages the $m$ signs.

The expected total score satisfies
\[
 \mathbb E\sum_i\langle U_i-p,V\rangle=2\mathbb E\langle p,V\rangle
 \ge 2d/3-2d/20>d/2.
\]
To see equality, differentiate the finite sign likelihood with respect to $p_j$. Its log derivative is $\sum_i(U_{ij}-p_j)/(1-p_j^2)$. Integrate the derivative of $\mathbb E[V_j\mid p]$ against $(1-p_j^2)/2$ on $[-1,1]$ by parts, with zero boundary term. The inequality uses $\mathbb E\langle p,\bar U\rangle=d/3$ and Cauchy–Schwarz.

Replace block $i$ by zeros. Its omitted signs are independent of the new $V$ given $p$. Their score exceeds $4\sqrt{dL}$ with probability at most $e^{-8L}$, since each independent centered term has log moment generating function bounded by $\lambda^2 V_j^2/2$ (its second derivative is a tilted variance at most $V_j^2$). Compare the events by group DP for each fixed realization of signs and $p$. As every score is at most $2d$, the original expected total is at most
\[
 4m\sqrt{dL}+2dm(e^{L/8-8L}+\Delta_t)<d/2 .
\]
Indeed $mt\le n$ and $n e^{-7L/8}=o(1)$. This contradiction proves the central lower bound. Every private shuffle release is also a central mechanism.

### Noise and discretization

For $d\le L$ add independent Laplace coordinates of scale $2\sqrt d/\varepsilon$ to the sum. The density ratio is at most $e^\varepsilon$ by the $\ell_1$ sensitivity $2\sqrt d$, and total MSE is $8d^2/\varepsilon^2$. For $d>L$, use independent centered normal coordinates of standard deviation $16\sqrt L/\varepsilon$. Under the original output law the log likelihood ratio is normal of mean $\|\Delta\|^2/(2\sigma^2)$ and standard deviation $\|\Delta\|/\sigma$ for sum change $\Delta$. With $\|\Delta\|\le2$, $\varepsilon\le1$, the probability of exceeding $\varepsilon$ is below $\delta/4$ by the Gaussian bound $\Pr(G>u)\le e^{-u^2/2}$ from its moment generating function. Use zero output when the target noise rate is above $n^2$.

For approximate shuffle, each user adds an independent share of the noise. Gaussian shares have variance $\sigma^2/n$. Laplace shares are differences of two independent Gamma variables of shape $1/n$ and scale equal to the Laplace scale. Indeed convolution adds shapes by substituting $u=x/s$ in the convolution integral at sum $s$ (the normalizing constant follows from total mass). Shape one gives exponentials, whose difference has the Laplace density by integrating over the smaller variable. All coordinates and all shares are independent. Additionally give each user independent Gaussian noise of covariance $I/(nd)$, at cost 1 in total MSE. Each rounds their noisy input to the nearest grid point of mesh $h=1/\lceil10^4 n^2 d/\delta\rceil$ in each coordinate and works modulo $8n$ in real units. This is the finite group of order $q=8n/h$ per coordinate.

The distribution of this grid sum is within TV $\delta/100$ of rounding the continuous noisy sum once and then reducing modulo $8n$. Indeed condition on everything except the first user's additional Gaussian. The total rounding error of the other users has norm at most $nh\sqrt d/2$. By grid translation invariance the two conditional distributions are common postprocessings of Gaussians differing by that shift. For equal covariance $\tau^2 I$ the KL is squared shift divided by $2\tau^2$ by expanding the densities, so TV is at most shift norm divided by $2\tau$, here $\tau=1/\sqrt{nd}$. This proves the claimed bound. The actual grid sum has noise plus rounding error of norm at most the noise norm plus $1/2$. Decode each coordinate by its representative in $[-4n,4n)$ clipped to $[-n,n]$. If it wrapped, the pre-wrap absolute error was at least $3n$ and the decoded error is at most $2n$. If it did not wrap, clipping cannot increase error. Thus risk is still of the claimed order.

### Anonymous sharing with an explicit finite cap

For each coordinate independently, each user splits their group element uniformly into $k$ ordered additive shares summing to it. Send each share separately tagged by coordinate and column. The observer sees independently shuffled columns, up to input-independent presentation order. The sum is recovered exactly in the group. We prove that the entire view is within TV $\delta/100$ of a simulation from the grid sum alone.

For a fixed vector of $n$ group inputs of total $s$ in one coordinate, compare the shuffled array law to the uniform law on arrays with total $s$. For fixed column permutations its density is $q^{n-1}$ times the indicator of the prescribed row sums in that alignment. Squaring the mixture and integrating introduces two independent alignments. Make a bipartite graph of the two sets of rows, an edge for each shared array position. This is $k$ independent uniform perfect matchings. If it has $c$ connected components, compatible prescribed sums on both sides have $q^{nk-2n+c}$ solutions. Indeed in each component assign the non-tree edges arbitrarily and solve the tree edges by deleting leaves, with the last constraint forced by equality of the two totals. Incompatible sums have no solutions. Hence the second moment is at most $\mathbb E q^{c-1}$.

Align the first column by relabeling, so components correspond to invariant blocks of the remaining permutations. A partition into $\ell$ ordered nonempty blocks of sizes $s_i$ has multinomial $N=n!/\prod_i s_i!$ possible assignments and probability $N^{-(k-1)}$ of invariance for each. Counting the actual components among these partitions gives
\[
 \chi^2\le\mathbb E(q^{c-1}-1)
 \le\sum_{\ell=2}^n q^{\ell-1}
 \sum_{s_1+\cdots+s_\ell=n,\ s_i>0}N^{-(k-2)}
 \le\sum_{j=1}^{n-1}(qn\,n^{-(k-2)/2})^j .
\]
Indeed the smallest multinomial occurs at one large block and singletons by moving mass to the largest block. The product of the largest $j=\ell-1$ integers up to $n$ is at least $n^{j/2}$ by pairing its ends, and there are at most $n^j$ compositions. Take
\[
 k=2+\left\lceil2\log_n\big(10^5 q n d^2/\delta^2\big)\right\rceil .
\]
The geometric bound and $\mathrm{TV}\le\frac12\sqrt{\chi^2}$ give at most $\delta/(100d)$ per coordinate. This holds conditionally on every set of share inputs before splitting. Simulate independent uniform arrays at the prescribed coordinate totals and mix. Product TV and then averaging give the required bound. The two TV costs together are at most $\delta/50$ from a postprocessing of the central noisy mechanism. Thus shuffle excess is at most $\delta/4+(1+e)\delta/50<\delta$. Since $\log q=O(L+\log(nd))$, the claimed communication follows. No secret shared randomness or extra round was used.

## 9. Boundaries and verification

* Small $\varepsilon$ includes the saturation range. When $T\varepsilon^2\ll1$, (1) is $\asymp\min(n^2,d H/\varepsilon^2)$. When $L>n$ one-message amplification no longer changes this order. The central comparison still uses $L$, not $H$. When both risks are saturated the ratio has constant order.
* For pure DP the one-message result includes arbitrary user-dependent kernels. For fixed $0<\varepsilon\le1$ it gives sum MSE $\asymp n\min(n,d/\varepsilon^2)$ versus central $\asymp\min(n^2,d^2/\varepsilon^2)$. Section 8 proves no pure multi-message upper bound. Its TV error is real.
* For bounded $\varepsilon>1$ and bounded $T$, Section 4 gives a bounded information cost and Section 5.1 gives the missing constant-order per-user lower bound when $d<b$. For unbounded $\varepsilon>\log T$ and $d<b$ in approximate privacy, the pure construction is an upper bound. A weaker common-model lower bound $c n(ne^\varepsilon)^{-2/(d+2)}$ follows from the same packing at scale $(ne^\varepsilon)^{-1/(d+2)}$ and the event-of-any-hit bound $P_x(F)\le ne^\varepsilon Q(F)+\delta$ averaged over seeds. For $d\ge\log n$ this lower bound already matches the pure upper bound in the common model, since $n^{-2/(d+2)}\ge e^{-2}$. We leave the general gap open. The central and multi-message comparison (2) is only claimed for $\varepsilon\le1$.
* In approximate privacy, the decoder-region argument needs the same kernel for all users. An accurate labeled decoder for user $i$ need not decode a message from user $j$. Also (5) controls excess above $aQ_i$ relative to a pooled law, so it does not yield vanishing information for heterogeneous users when $A\to0$. We leave those cases open, along with larger deltas, exact constants, and optimal intermediate message counts. The separation is for empirical Euclidean means. It gives no general histogram, selection, population estimation, sequential LDP or blackboard hierarchy theorem.
* [verify.py](verify.py) is a deterministic standard-library check of finite identities, examples and counterexamples. Numerical checks do not certify a universal proof. The main steps to scrutinize independently are the clipping and normalized product test, the fractional moment in Section 7 and the conditional simulation in Section 8.

