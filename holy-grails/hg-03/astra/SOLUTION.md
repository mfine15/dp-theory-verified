# Three barriers for private marginal release

Research note, 16 December 2026. **The unrestricted polynomial-time exponent remains open.** I found a matching exponent obstruction for a specified implementation of the sampled SoS algorithm, an actual risk obstruction for its weighted subroutine, and an independent lower bound for adaptive noisy statistical queries. The distinctions between these results matter.

* **Sampled SoS with boosting.** At any fixed SoS degree, the minimum-answer-norm version of Paper 1's loop needs $\widetilde\Omega(d^{k/4})$ rows under its privacy accounting. The dimension exponent also follows without the public sample check if the second batch of indices must itself be private for each fixed history (§3). Below the threshold the median fails on a database of identical rows with probability tending to one, even with noiseless sampled answers. This applies also to ridge regularization on the released coordinates. It allows **raw-data-dependent** reweighting as in the paper.
* **Weighted projection.** For some weights every exact fixed-degree SoS projection degenerates to coordinatewise clipping on $\widetilde\Omega(d^{k/2})$ coordinates. There is a DP lower bound even if only the projected output has to be private. With standard Gaussian perturbations the weighted squared error stays large even for approximate optimizers and strictly positive weights. These are estimator statements beyond a lower bound on Gaussian width.
* **Adaptive noisy parity SQ access.** With a pathwise squared precision budget $B=O(1/\log d)$ on Gaussian observations of parity **sums**, even arbitrary adaptive parity queries of unbounded arity and unlimited postprocessing require $\widetilde\Omega(d^{k/2})$ rows at constant accuracy. Here the next query may depend on the transcript only. This stronger exponent is specific to the access restriction. Paper 1's private query selection violates it. A simpler nonadaptive version allows arbitrary row features.

I give direct proofs below. I make no priority claim. Nothing here rules out a different polynomial-time mechanism, or even a more informative completion rule in the sampled SDP.

## What I checked

* [Vadhan, The Complexity of Differential Privacy, §7, Problem 7.9](https://systems.cs.columbia.edu/private-systems-class/papers/Vadhan2016TheComplexity.pdf#page=67) asks for vanishing error at $n=o(d)$ for triples. The exponent optimization is stronger. [Hardt and Rothblum](https://www.microsoft.com/en-us/research/publication/a-multiplicative-weights-mechanism-for-privacy-preserving-data-analysis/) give the private multiplicative weights benchmark with dependence on universe size in the running time. [Ullman and Vadhan, Theorem 1.1](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/ullman-vadhan2020_article_pcpsandthehardnessofgenerating.pdf#page=3) actually rule out efficient **synthetic** release to a sufficiently small constant error for every polynomial database size under one-way functions in their setting. Describing this as just a near-linear threshold misses its scope.
* [Dwork, Nikolov and Talwar](https://arxiv.org/abs/1308.1385) use convex relaxations and private boosting. [Cohen-Addad, d'Orsi, Epasto, Mirrokni and Zhong](https://arxiv.org/abs/2406.04868) analyze perturb-and-project for average error. [Lebeda, Nikolov and Tang](https://arxiv.org/abs/2512.21499) optimize weighted Gaussian factorizations for marginal workloads. Linear reconstruction variance optimality alone does not address arbitrary adaptive postprocessing.
* I read the supplied [Paper 1](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob01_book.tex), in particular lines 136–195, 233–254, 699–808, 828–880, 979–998 and 1124 onward. I treat it as a supplied manuscript. Its stated triple width is $14d^{1/4}\sqrt{(d+1)\ln(2d+2)}$, with a worst-coordinate sample bound of order $d^{3/4}$ up to logs and accuracy/privacy factors. Its appendix explicitly limits the lower bound to global width and multihypergraph refutation. I use its algorithm and accounting below, without claiming an independent verification of its entire upper-bound proof.
* [Kothari, Mori, O'Donnell and Witmer](https://arxiv.org/abs/1701.04521) establish random-CSP SoS lower bounds. [Hsieh, Kothari and Mohanty](https://arxiv.org/abs/2207.10850) connect reweighted Kikuchi matrices and short even covers. [Schmidhuber and Hastings, July 2026](https://arxiv.org/abs/2607.29672) report the normalized random $k$-XOR scale $m\gtrsim \rho^{-2}d^{k/2}/\ell^{k/2-1}$ in time $d^{O(\ell)}$. Their [lower-bound discussion](https://arxiv.org/pdf/2607.29672#page=5) specifies low-degree tests and bounded recovery estimators. [Basu, Lin and Manohar, November 2026](https://arxiv.org/abs/2611.08114) give a refutation-to-recovery result for semirandom planted CSPs. Neither direction gives a reduction from unrestricted private release. Even formally taking square roots of the random clause scale to reach $d^{1/2}$ at fixed bias would require $\ell$ of order $d$ for every $k>2$. This calculation is a diagnostic only.
* Public searches through the date above included arXiv, private release, adaptive measurements, planted CSPs and SoS. I found no verified public resolution of the stronger question. Search coverage is incomplete, especially for recent preprints.

## 1. A sparse extension lemma

Use replacement adjacency at fixed public $n$. An $(\varepsilon,\delta)$-private kernel satisfies $P(E)\le e^\varepsilon Q(E)+\delta$ for every event and every ordered pair of neighboring output laws. Write $\mathrm{TV}(P,Q)=\sup_E|P(E)-Q(E)|$. Applying a data-independent kernel cannot increase TV or violate this DP inequality, by integrating the event probabilities in $[0,1]$ over their level sets.

Use the Boolean group of subsets of $[d]$ with addition $\oplus$ given by symmetric difference. Write $\chi_U(x)=\prod_{i\in U}x_i$ on sign rows and $\mu_U=n^{-1}\sum_i\chi_U(x_i)$. Put $\mathcal Q=\{U:1\le |U|\le k\}$, $q=|\mathcal Q|$. Throughout this section $3\le k\le d$, $k\le2\ell$, $\ell\le d$. The degree-$2\ell$ relaxation $K$ consists of answers $y_U$ extending to moments $y_\varnothing=1$, $|U|\le 2\ell$, with
\[
 (y_{I\oplus J})_{|I|,|J|\le\ell}\succeq 0.
\]
Every such moment is in $[-1,1]$ by two-by-two minors. True distributions give feasible Gram matrices. Matrix order is $\sum_{j=0}^\ell\binom dj$. The Fourier inversion used for pattern answers is
\[
 p_{U,b}=2^{-|U|}\sum_{V\subseteq U}\chi_V(b)\mu_V.
\]
This follows by expanding the product of match indicators. Conversely $\mu_U=\sum_b\chi_U(b)p_{U,b}$, so simultaneous pattern error $\alpha$ implies parity error at most $2^{|U|}\alpha$, including for inconsistent estimates. Inversion followed by this latter transform returns the original parity coordinate.

### Deterministic lemma

For a family of distinct sampled scopes $F$ let $\partial A=\bigoplus_{e\in A} e$ for $A\subseteq F$. Suppose for an integer $L\ge1$ that

1. no nonempty $A$ of size at most $2L$ has empty boundary,
2. no $A$ with $L<|A|\le2L$ has $|\partial A|\le2\ell$.

Let $R(F)=\{\partial A\in\mathcal Q: |A|\le L\}$. Every $z\in[-1,1]^F$ has an extension in $K$ supported on $R(F)$ in the answer coordinates.

**Proof.** First take $z$ sign-valued. Give each $U$ of size at most $2\ell$ the value $\prod_{e\in A}z_e$ if it has a representation $\partial A=U$ with $|A|\le L$, and zero otherwise. The representation is unique by condition 1, including for the empty set. Declare $I\sim J$ if $I\oplus J$ has such a representation. The relation is reflexive and symmetric. Two successive representations combine by symmetric difference to one of size at most $2L$, with boundary of size at most $2\ell$. Condition 2 reduces its size to at most $L$. This proves transitivity and multiplicativity of matrix entries along two successive related pairs. Each equivalence block is a sign vector times its transpose, by choosing a representative in that block. Cross-block entries vanish. This proves positivity and the singleton representations give the specified values on $F$. For general $z$, average independent signs with means $z_e$. Equivalently use the same product formula. Convexity preserves positivity. $\square$

The conclusion is simultaneous over all labels, including adversarial noisy labels. There is no need to enumerate the representations in the release algorithm. This equivalence-class pseudoexpectation on expanding/high-girth XOR systems follows the classical Positivstellensatz/Lasserre construction of Grigoriev (2001) and Schoenebeck (FOCS 2008) (cf. Kothari, Mori, O'Donnell and Witmer, STOC 2017), adapted here to simultaneous continuous labels in $[-1,1]^F$ with sparse support $R(F)$.

### Random support with explicit slack

Fix $k$, set $p=k/2-1>0$, and take
\[
 L=\lceil(2\ell+4)\log_2 d\rceil,\quad C_k=e\,4^k k^{3k/2},\qquad
 m=\left\lfloor\frac{d^{k/2}}{4C_k(2L)^p}\right\rfloor .
\]
Sample $m$ times independently uniformly from $\mathcal Q$, and delete repeats. The bounds below also hold if the sampling space is just the $k$-sets. For $1\le s\le2L$ the expected number of $s$-subsets of sample positions having boundary size at most $r$ is at most
\[
 d^{r/2}\left(C_k m s^p/d^{k/2}\right)^s
 \le d^{r/2}\left[\tfrac14(s/(2L))^p\right]^s. \tag{1}
\]
Indeed encode a scope by up to $k$ occupied slots in increasing order. Choose occupied slots and designate one occurrence of each odd-multiplicity variable, in at most $4^{ks}$ ways together. Pair all remaining identical occurrences, in at most $(ks)^{ks/2}$ ways by successively pairing the first available occurrence. With $a$ occupied slots and $j\le r$ designated, there are at most $d^{(a+j)/2}$ labelings. Divide by the sampling-space size to the power $s$, at least $(d/k)^{ks}$, using $\binom dk=\prod_{i=0}^{k-1}(d-i)/(k-i)\ge(d/k)^k$, and multiply by $\binom ms\le(em/s)^s$ (integrate $\log x$ to bound $s!$). The overcount permits smaller arities.

After deduplication violations of condition 1 require at least three scopes. Summing (1) with $r=0$ from $s=3$ gives at most $D_p L^{-3p}$, where $D_p=\sum_{s\ge3}4^{-s}(s/2)^{3p}<\infty$ by geometric decay. Condition 2 fails with probability at most $d^\ell 4^{-L}/3$. Also $\mathbb E|R(F)|\le d^{k/2}/3$ by summing (1) with $r=k$ from 1 to $L$. These last counts can be used whether or not the two conditions hold. All good properties, including any upper bound on $|R|$, pass to subfamilies. For fixed $\ell$ the bounds hold simultaneously for $O_k(\log d)$ batches with probability $1-o(1)$ for conditions 1 and 2, since $3p>1$. For a single batch the probability of any duplicate is at most $m(m-1)/(2\binom dk)=o(1)$.

This also gives the degree tradeoff $m=\Theta_k(d^{k/2}/(\ell\log d)^p)$ whenever the quantity inside the floor tends to infinity. The argument does not remove that logarithm.

## 2. A lower bound on the boosted release itself

Let $T=O_k(\log d)$, $T\ge1$, and $S\le m/4$ per round, with fixed $k,\ell$. Initialize scores at zero. In each round sample $S$ indices independently with replacement with weights proportional to $\exp(\eta s_U)$, $\eta\ge0$. Use the cumulative Paper 1 ramp scores, adding
\[
 \operatorname{clip}_{[0,1]}((|y_U-\mu_U|-\alpha/2)/(\alpha/4))
\]
after each round. Take $0<\alpha\le2^{-k-1}$. On the sampled support $F$, fit **any** perturbed measurements by weighted squared error $f$ with positive weights. Output coordinatewise medians followed by Fourier inversion. Consider any of the following rules for the fitted answer vector on **all** of $\mathcal Q$.

* Among exact minimizers in $K$, minimize the squared Euclidean norm of the answer vector.
* Minimize $f(y)+\lambda\|y\|_2^2$ in $K$ within additive $\lambda$, for any $\lambda>0$, returning a feasible point.
* More generally, whenever the deterministic lemma holds, return a vector with $\|y\|_2^2\le C(|R(F)|+1)$ for some fixed $C\ge1$.

The first two rules satisfy the third with $C=1$. The optimum on the sampled coordinates is the vector of clipped observations, using weighted means first if there are repeats. The sparse extension of that vector attains the unconstrained box minimum $f_*$ with squared norm at most $|R|$. Comparing objectives and using $f(y)\ge f_*$ proves both assertions. Taking $\lambda=\alpha^2/(400q)$ gives $f(y)-f_*\le\lambda(q+1)\le\alpha^2/200$, within Paper 1's tolerance, on good supports. On any support the same gap bound holds relative to the constrained optimum by comparison with an exact $K$-minimizer. The regularizer is only on released moments, not all entries of the lifted matrix. It uses no extra database access. It adds one convex quadratic to the same SDP, with gradient $2\lambda y$ and inverse tolerance $400q/\alpha^2$. The lower bound is independent of the runtime or arithmetic used to attain this tolerance.

**Theorem.** For sufficiently large $d$ (explicitly, whenever $m\ge4$ and $\binom dk > q/8$), on $n$ copies of any one sign row this procedure has some $k$-way pattern error strictly greater than $2^{-k-1}$ except with probability at most the quantity in (2), which is $o(1)$ as $d\to\infty$. The result holds for arbitrary perturbations, including zero.

**Proof.** Generate a stream of uniform proposals per round and accept each proposal $U$ with probability $\exp(\eta(s_U-(t-1)))$ in round $t$. This produces exactly the stated sampling law by conditioning on acceptance. In each round generate the first $m$ proposals with independent uniform numbers in $[0,1)$, listing the indices with $s_U=t-1$ first. Use separate coins for acceptance. Conditional on the past the proposals are i.i.d. uniform on $\mathcal Q$. Except with probability at most
\[
 T\left(D_p L^{-3p}+d^\ell 4^{-L}/3+
 \frac{32 C T(d^{k/2}/3+1)}q+\frac4m\right)=o(1), \tag{2}
\]
all proposal batches satisfy the deterministic conditions, $C(|R|+1)\le q/(32T)$ by Markov's inequality, and at least $m/4$ proposal numbers in each batch are at most $1/2$ by Chebyshev's inequality (using $m\ge4$, with $m\to\infty$ as $d\to\infty$).

Inductively each past fit has at most $q/(8T)$ coordinates of magnitude at least $1/2$, by its squared norm. Outside their union, $|\mu_U|=1$ makes every past loss exactly 1. Hence at least $7q/8$ indices are accepted with probability one. Every proposal number at most $1/2$ therefore gives automatic acceptance. Thus the first $m$ proposals suffice. The accepted support inherits both conditions and the bound on $|R|$, establishing the induction.

At most $q/8$ indices ever have magnitude at least $1/2$. Since $\binom dk > q/8$ (for fixed $k$ the $k$-sets constitute a $1-O_k(1/d)$ fraction of $\mathcal Q$), some $k$-set has every prediction strictly inside $(-1/2,1/2)$. This includes both middle order statistics if $T$ is even. The median misses its parity by more than $1/2$, proving the pattern claim. $\square$

**Privacy and sample translation.** In Paper 1 the public check requires
\[
 n\ge\frac{32\sqrt S\,T^{3/2}\sqrt{\ln(2/\delta)}}{\varepsilon\alpha}.
\]
Below the check the zero parity vector already fails on this input. With $T=\lceil11\ln q\rceil$ the theorem therefore requires, for success bounded away from zero,
\[
 n>\frac{16\sqrt m\,T^{3/2}\sqrt{\ln(2/\delta)}}{\varepsilon\alpha}
 =\Omega_{k,\ell}\left(\frac{d^{k/4}(\log d)^{3/2-p/2}\sqrt{\ln(2/\delta)}}{\varepsilon\alpha}\right). \tag{3}
\]
Here the strict inequality is necessary eventually for a uniform positive success guarantee. For triples the logarithmic exponent before the privacy factor is $5/4$. The numerical check is a sufficient privacy calibration imposed by this model. I have **not** proved that every private way of sampling the indices needs this check. For clarity, its algebra at $\eta=1/2$ is as follows. A replacement changes a ramp by at most $8/(\alpha n)$ at fixed transcript, so each draw has log likelihood ratio bounded in magnitude by $8T/(\alpha n)$ including normalization. The sum of half the squared bounds is $32ST^3/(\alpha^2 n^2)$. The weighted Gaussian releases with $\sigma_0=8\sqrt{T\ln(2/\delta)}/(\varepsilon n)$ have total half squared whitened sensitivity at most $2T/(\sigma_0^2 n^2)$. Each term is at most $\varepsilon^2/(32\ln(2/\delta))$ at the check. For this privacy calculation the fitting rule uses only the transcript.

To check composition directly, write $L$ for a conditional privacy loss under the first input, $|L|\le c$ for one draw. Then $\mathbb E e^{-L}=1$, and the second derivative of $\psi(t)=\ln\mathbb E e^{tL}$ is a tilted variance bounded by $c^2$ since $|L|\le c$. Taylor's inequality at $-1$ gives $\mathbb E L\le c^2/2$, and at $\lambda>0$ gives $\psi(\lambda)\le(\lambda+\lambda^2)c^2/2$. For a Gaussian step the same inequality holds with $c$ the whitened sensitivity by the normal mgf. Iterate conditionally and put $\rho$ equal to the sum of the half squares. Exponential Markov with $\lambda=\sqrt{\ln(2/\delta)/\rho}$ bounds total privacy loss by $\rho+2\sqrt{\rho\ln(2/\delta)}$ except with probability $\delta/2$. For $\varepsilon\le1,\delta<1/2$ this is at most $\varepsilon^2/(16\ln4)+\varepsilon/2<\varepsilon$. Integrating the likelihood ratio proves $(\varepsilon,\delta/2)$-DP for the ideal transcript.

**Why the qualification matters.** With noiseless labels on identical rows, solving the sampled XOR equations by binary elimination and using the resulting real assignment gives another exact minimizer. Even strictly interior full-rank feasible completions avoid the noiseless identical-row failure: for any identical-row database with parity vector $\mu\in\{\pm1\}^{\mathcal Q}$, mixing its rank-one moment matrix with the identity gives the strictly interior full-rank feasible point $y=(1-\theta)\mu$ (e.g., $(1-\theta)\mathbf{1}$ on all-positive rows), which for small $\theta>0$ satisfies $f(y)\le\theta^2\sum_{e\in F}w_e\le\alpha^2/200$ and achieves maximum parity error $\theta$ across all of $\mathcal Q$ while violating Rule 3 since $\|y\|_2^2=(1-\theta)^2 q$. If only one triple was sampled with value $+1$, both the all-positive row (or $(1-\theta)\mathbf{1}$) and the sparse extension fit essentially perfectly while making radically different predictions elsewhere. In particular, Paper 1's Turing-machine solver—the rational ellipsoid method with $LDL^\top$ separation and radial shrinkage toward the origin (lines 1068–1086)—is **not** proven to satisfy Rule 3: its guarantee is only exact feasibility and additive $\alpha^2/200$ suboptimality, with no answer-norm bound. The theorem covers the stated completion rules and does not cover every approximate solver permitted by the manuscript. The original prescribed $S$ is above our obstructed range. The result concerns attempts to reduce it.

## 3. Weighted projection, with and without internal privacy

Choose $F$ of $M=m$ distinct $k$-sets as in §1, possible for all sufficiently large $d$ at fixed degree. With weights uniform on $F$, **every** exact projection onto $K$ has the same observed coordinates, the clipped inputs. Its normalized Gaussian width on $F$ is exactly $\sqrt{2M/\pi}$ by maximizing each coordinate independently and integrating the half-normal density. More strongly, the next bound and the positive-weight example concern the actual estimates.

### Even privacy after clipping can be expensive

Suppose the observed answers on $F$ are independent conditional on each fixed database, as for independent perturbations and exact weighted projection. Suppose these answers are recoverable from the final release, which is $(\varepsilon,\delta)$-DP, $0<\varepsilon\le1$, $0\le\delta\le1/8$. No privacy of intermediate values is needed. If all $k$-way pattern answers induce these parities with simultaneous pattern error at most $a/2^k$, $0<a\le1/4$, with probability at least $3/4$ on every database, then
\[
 2an+2\ \ge\ \frac{\sqrt{M/2}}{8\sqrt{\varepsilon^2+\delta}}. \tag{4}
\]
This gives $\Omega(\sqrt M/(a\varepsilon))$ for $\delta\le\varepsilon^2$ at large $M$. The same proof works directly for parity accuracy $a$.

**Proof.** A random sign row has negative parity on half of $F$ in expectation, so fix one negative on $J\subseteq F$, $|J|\ge M/2$. Vary the number of copies of this row among all-positive rows. The parity on $J$ varies together in steps $2/n$ from 1 to $-1$. Use endpoints with counts $\lfloor n(1-2a)/2\rfloor$ and $\lceil n(1+2a)/2\rceil$. Signs of the released parities on $J$ thus have positive probabilities differing by at least $1/2$ per coordinate between endpoints, with at most $2an+2$ neighboring steps. Use a fixed convention at zero.

For two neighboring sign-output laws $P,Q$, let $H^2=\sum(\sqrt P-\sqrt Q)^2$ and $A=\sum\sqrt{PQ}=1-H^2/2$. Where $P\ge Q$ use
\[
 \sqrt P-\sqrt Q\le \sqrt{(P-e^\varepsilon Q)_+}+(e^{\varepsilon/2}-1)\sqrt Q.
\]
Square with factor two and do the reverse on the complementary region. Each positive excess sums to at most $\delta$ by applying DP to its support, the smaller masses sum to at most 1, and $e^{\varepsilon/2}-1\le\varepsilon$. Thus $H^2\le4\delta+2\varepsilon^2$. Also $A\ge\sum\min(P,Q)=1-\mathrm{TV}(P,Q)\ge 1/4$. Indeed the event $P>Q$ and its complement in the reverse direction give $\mathrm{TV}\le(e^\varepsilon-1+2\delta)/(e^\varepsilon+1)<3/4$. Independence gives $A=\prod_j A_j$. Therefore
\[
 \sum_j H_j^2\le-2\ln A\le 2(1-A)/A\le4H^2.
\]
By Cauchy–Schwarz each probability change is at most $H_j$ in absolute value. The vector of positive probabilities moves by at most $4\sqrt{\varepsilon^2+\delta}$ in Euclidean norm in one step. The endpoint distance is at least $\sqrt{M/2}/2$. This proves (4). $\square$

### Removing the numerical sample check under conditional privacy

There is a second way to combine the boosted failure theorem with privacy. Require the **joint batch of $S$ indices** at round two, at $\eta=1/2$, to be $(\varepsilon,\delta)$-DP as a kernel of the database for every fixed feasible past prediction, with $\varepsilon\le1,\delta\le1/8$. This is a compositional privacy requirement. It allows any accounting method and no public check. Under this condition, whenever $q>9$ (in particular for all $d\ge4,k\ge3$) and $0<\alpha\le1/16$,
\[
  \alpha n/2+1\ \ge\
  \frac{(2/9)(1-e^{-1/2})\sqrt S}{4\sqrt{\varepsilon^2+\delta}}. \tag{5}
\]
Thus for $T\ge2$, $\delta\le1/8$, and sufficiently large $d$ (so $m\ge4$, $\binom dk>q/8$, and $q>9$), $S>m/4$ from §2 forces $\widetilde\Omega(d^{k/4}/(\alpha\varepsilon))$ rows for $\delta\le\varepsilon^2$ even without Paper 1's numerical calibration.

**Proof.** Some row $x$ has negative parity on a fraction $u\in[1/3,2/3]$ of all $q$ indices for $q>9$. The indicators under random $x$ have mean $1/2$ and are pairwise independent by orthogonality of distinct nonconstant parities. The variance of the fraction is $1/(4q)$, so Chebyshev gives the claim. Call that set $J$. For $n\ge2$ compare databases with $j_0=\lfloor n/2\rfloor$ and $j_1=j_0-\lceil\alpha n/2\rceil$ copies of $x$ among all-positive rows. Here $j_1\ge0$ since $\alpha\le1/16$. For $n=1$ take $j_0=1,j_1=0$. Fix the past prediction at the true vector for the first endpoint, feasible in $K$. Initial losses are zero. At the second endpoint the parity on $J$ changes by at least $\alpha$ in absolute value, with no change elsewhere. All its losses are now 1. Each draw's probability of $J$ changes from $u$ to $e^{1/2}u/(1-u+e^{1/2}u)$, a difference at least $(2/9)(1-e^{-1/2})$. Map the batch to its $S$ membership bits. They are conditionally independent, so the one-step probability-vector bound in (4)'s proof applies. Summing over at most $\alpha n/2+1$ replacements gives (5).

For $n\alpha\ge4$ even a history with $\|y\|_\infty\le\alpha/8$ works. On $J$ the first endpoint has $0\le\mu_U\le1/n$ and the second $\mu_U\ge\alpha$. The complement has $\mu_U=1$ at both, so its loss is always 1. The probability of $J$ then changes from $u/(u+e^{1/2}(1-u))$ to $u$, with the same lower bound. Such histories have positive probability for exact minimum-norm fitting with continuous nondegenerate Gaussian perturbations. For instance the first batch can repeat one index and its noisy measurement can be arbitrarily close to zero. A vector with only that small coordinate nonzero is feasible by the true row density $1+z\chi_U$ relative to uniform, hence the minimum-norm fit uses it. This observation addresses reachability. **Privacy only of the final release does not imply conditional privacy on a rare history.** $\square$

### Approximate optimization and positive weights

Give $F$ total mass $1-\gamma$ uniformly and its complement in $\mathcal Q$ mass $\gamma$ uniformly, with $0\le\gamma\le 10^{-8}/(q(1+\sigma^2))$. For each positive weight $w_U$ observe $b_U=\mu_U+\sigma g_U/\sqrt{w_U}$ with independent standard normals. Suppose $\sigma\sqrt M\ge2$. On all-positive rows, every feasible additive $1/100$ approximate minimizer of $\sum w_U(y_U-b_U)^2$ has weighted squared parity error at least $1/32$ with probability at least $0.9$ for all sufficiently large $M$.

Indeed set $z_U=\operatorname{clip}_{[-1,1]} b_U$ on $F$. With probability at least $1-25/M$, at least $M/5$ of these coordinates are nonpositive. Each probability is at least $1/2-1/(2\sqrt{2\pi})>0.3$, and the count has variance at most $M/4$. Compare with a sparse extension of $z$. On $F$ the objective excess dominates $\sum_F w_U(y_U-z_U)^2$ by the scalar clipping inequality. Off $F$ the absolute difference between objectives of any two feasible vectors is bounded by $4\gamma+4\sigma\sum_{U\notin F}\sqrt{w_U}|g_U|$ (the noiseless squared errors lie in $[0,4]$). Its expectation is at most $4\gamma+4\sigma\sqrt{q\gamma}<0.00041$, so the bound is at most $0.01$ except with probability $0.041$. Hence $\sum_F w_U(y_U-z_U)^2\le0.02$. By the reverse triangle inequality the weighted error norm on $F$ is at least $\sqrt{(1-\gamma)/5}-\sqrt{0.02}>1/\sqrt{32}$. This proves the claim. It applies to Paper 1's scale $\sigma=\sigma_0$ when $n\le4\sqrt{MT\ln(2/\delta)}/\varepsilon$.

The small weights are intentionally adversarial. This conclusion is about a learner required to handle **every** weighting. It does not show the actual boosting run visits one of these weight vectors.

## 4. A separate adaptive statistical-query barrier

Here is an access-model lower bound independent of SoS. Fix a collection $\mathcal H$ of $N$ distinct nonempty parities, for example $N=\binom dk$. A finite adaptive analyst queries any subsets $U_t$ with real coefficients $a_t$, observing
\[
 Y_t=a_t\sum_{i=1}^n\chi_{U_t}(x_i)+G_t,\qquad G_t\ \text{i.i.d. standard normal}.
\]
Choices use only earlier observations and independent coins, with a fixed finite upper bound on the number of steps. Require $\sum_t a_t^2\le B$ on every path. Zero coefficients pad early stopping. Allowing the empty subset $U_t=\varnothing$ (where $\chi_\varnothing\equiv 1$) is harmless: its response $a_t n+G_t$ is data-independent and can be simulated publicly at zero budget cost, and even if kept in the transcript the reference-experiment proof below still holds verbatim (since $1+\chi_\varnothing(x)\xi_t=1+\xi_t$ preserves both the martingale property and the Walsh-envelope mass bound). Fix coins first, then average the resulting bounds. Analysts and final postprocessing can be computationally unbounded. The bound also applies to observations of row functions with Walsh coefficients $c_U$ at cost $(\sum_U |c_U|)^2$ per unit-variance observation of their sum. Indeed query each nonzero parity with $a_U=\sqrt{|c_U|\sum|c|}$ and combine with coefficients $c_U/a_U$. These have squared sum 1. Constants can be added publicly and a zero function needs no observations.

For $h\in\mathcal H$ and $s\in\{\pm1\}$ let $P_{h,s}$ be uniform on rows with $\chi_h=s$, with density $1+s\chi_h$ relative to uniform. Write $\mathsf T_{h,s}$ for the transcript on $n$ i.i.d. such rows, $\mathsf T_0$ for uniform rows. Put $b=B(1+B)$. For any $A>0$ and $0<u<1$,
\[
 \frac1N\sum_h\operatorname{TV}(\mathsf T_{h,s},\mathsf T_0)
 \le u+n\left[
 \sqrt{\frac{2(e^{2Ab}-1)}{uN}}
 +\sqrt{216b\,\exp(b+2Ab-A/18)}\right]. \tag{6}
\]
In particular take $A=72\ln N$, $u=1/16$ for $N\ge2$ and $0<b\le C/\ln N$ for any fixed $C$. Success probability at least $3/4$ on every database for parity error strictly below 1 requires
\[
 n=\Omega_C\big(\sqrt{N/(b\ln N)}\big).
\]
To see this, for each $h$ the two signs must be distinguished with TV at least $1/2$. By triangle inequality the sum of the two left sides of (6) is at least $1/2$. Use $e^x-1\le xe^x$ and $e^{-A/18}=N^{-4}$ in (6). For $b=0$ the observations contain no information. For pattern error below $2^{-k}$ use Fourier conversion. With $B$ of order $\varepsilon^2/\ln(1/\delta)$ and $\ln(1/\delta)\gtrsim\ln N$, this is within a factor $O(\sqrt{\ln N})$ of $\sqrt{N/B}$. Even a large fixed constant $C$ only affects the implied constant.

**Regime cliff at $b=1/36$.** In the second term of (6), the exponent $b+A(2b-1/18)$ is nonnegative for every $A>0$ once $b\ge1/36$, making (6) completely vacuous at and above $b=1/36$. Even for fixed $0<b<1/36$, balancing the two terms at $A=18\ln N$ gives only $n=\Omega(N^{1/2-18b})$, which loses a polynomial factor $N^{18b}$ as $b\uparrow 1/36$ (and becomes trivial at moderate finite $N$ well before $1/36$). Preserving the $\widetilde\Omega(\sqrt{N/b})$ scaling requires $b\le C/\ln N$. Under the Gaussian privacy calibration below, this naturally covers standard DP with negligible $\delta\le d^{-\Omega(k)}$ (where $B=\varepsilon^2/(32\ln(1/\delta))=O(\varepsilon^2/\ln N)$), but does **not** cover constant $\delta$ at $\varepsilon=\Theta(1)$; by contrast, the nonadaptive bound of §5 holds for any constant $B_0=O(1)$.

**Relation to classical SQ bounds.** Statistical-query hardness of parities dates to Kearns (1998); Kasiviswanathan, Lee, Nissim, Raskhodnikova and Smith (FOCS 2008 / SICOMP 2011) established the equivalence between statistical queries and local differential privacy; and Feldman, Grigorescu, Reyzin, Vempala and Xiao (JACM 2017) developed statistical-query dimension lower bounds for adaptive statistical algorithms. Those classical frameworks model queries via adversarial tolerance around a population expectation. The model here instead studies adaptive Gaussian (and, below, arbitrary pure-private) sum-query channels on $n$ empirical rows with a pathwise squared precision budget $B$ and unbounded parity arity, directly tracking multi-step parity-XOR leakage across adaptive queries via the Walsh envelope.

**Accuracy dependence.** For simultaneous parity tolerance $0<a<1$, let $r=\lfloor an\rfloor+1$ and plant only $r$ rows, padding with $n-r$ known all-positive rows. Subtract the known contribution at each step, restoring it when feeding the response to the original analyst. This simulates the original transcript using only the $r$ rows, without changing its cost or choices. At the target coordinate subtract $(n-r)/n$ from the estimate. The two centered means are exactly $\pm r/n$, distinguishable since $r/n>a$. Consequently
\[
 an+1\ge r=\Omega_C\big(\sqrt{N/(b\ln N)}\big).
\]
For $N=\binom dk$ take $a=2^k\alpha<1$. This avoids a concentration assumption on empirical means, even when $a$ tends to zero.

**Privacy calibration.** For adjacent databases the difference $\Delta_t$ in conditional means on a common history satisfies $\sum\Delta_t^2\le4B$. Under the first database the log likelihood ratio is $\sum(\Delta_t G_t+\Delta_t^2/2)$. Conditional normal moment generating functions give expectation one for $\exp(\lambda\sum\Delta_tG_t-\lambda^2\sum\Delta_t^2/2)$ by iteration. Thus the log ratio exceeds $2B+\sqrt{8B\ln(1/\delta)}$ with probability at most $\delta$ by exponential Markov optimization. Integrating on the complementary event proves DP with this epsilon. For $0<\varepsilon\le1,\delta\le1/2$, $B=\varepsilon^2/(32\ln(1/\delta))$ suffices. This is a sufficient budget, not a necessity deduced from DP. The Gaussian part alone of the manuscript's transcript spends $\sum_t 1/(n^2\sigma_0^2)=\varepsilon^2/(64\ln(2/\delta))$, since each round's weights sum to one. Its index sampler uses additional raw data, exactly the access forbidden here.

### A martingale estimate with no dimension factor

Let $M_t$ start at zero and have conditionally centered increments with conditional mgf bounded by $\exp(\lambda^2 v_t/2)$ for all real $\lambda$, with predictable nonnegative $v_t$. Put $V=\sum v_t$, $M^*=\max_t|M_t|$. For $A>0$, finite horizons and integrable $V$,
\[
 \mathbb E\max_t(M_t^2-A\sum_{i\le t}v_i)_+
 \le108 e^{-A/18}\mathbb EV. \tag{7}
\]
To prove this, fix $z>0$. If some time $t$ has $|M_t|>3z$ and $\sum_{i\le t}v_i\le9z^2/A$, either a jump exceeds $z$ in absolute value with $v_t\le9z^2/A$, or the first passage above $z$ in magnitude lands at magnitude at most $2z$ and is followed by a displacement exceeding $z$. The first event has probability at most $\sum_t\mathbb E[2e^{-z^2/(2v_t)}{\bf1}_{v_t\le9z^2/A}]$ with zero summands at $v_t=0$. The second, with remaining variance proxy at most $9z^2/A$, has probability at most $2e^{-A/18}\Pr(M^*>z)$. Indeed from the stopping time restart the exponential supermartingale $\exp(\lambda M-\lambda^2 V_{\rm partial}/2)$ on the increments and stop at first crossing, using each sign and $\lambda=A/(9z)$. Expected stopped value is at most one by iterated conditioning at bounded times.

Integrate these bounds against $18z\,dz$. The first gives $36e^{-A/18}\mathbb EV$, and the second gives $18e^{-A/18}\mathbb E(M^*)^2\le72 e^{-A/18}\mathbb EV$. For the latter inequality, first passage and conditional Jensen give $t\Pr(M^*>t)\le\mathbb E[|M_{\rm end}|{\bf1}_{M^*>t}]$. Integration and Cauchy–Schwarz give $\mathbb E(M^*)^2\le4\mathbb E M_{\rm end}^2\le4\mathbb EV$ by orthogonality and the mgf bound. For each path the integration set is the union over $t$ of the intervals from $\sqrt{A\sum_{i\le t}v_i}/3$ to $|M_t|/3$, ignoring empty intervals. Its measure under $18z\,dz$ dominates the largest individual measure, giving (7). $\square$

### Proof of (6)

**One changed row.** Fix the other $n-1$ rows arbitrarily. At each step subtract their predictable contribution to $Y_t$, giving a residual $w_t$. Introduce a reference experiment in which the missing row contributes an independent fair sign times $a_t$ at each step. Conditional on the past, $w_t$ has the symmetric mixture of normals of means $\pm a_t$ and variance one. The conditional density for an actual missing row $x$ relative to this mixture is
\[
 1+\chi_{U_t}(x)\xi_t,\qquad \xi_t=\tanh(a_t w_t).
\]
This follows by dividing the two normal densities by their average. The $\xi_t$ are conditionally centered with mgf bounded by $\exp(\lambda^2 c_t/2)$, $c_t=a_t^2(1+a_t^2)$. Indeed symmetry reduces the mgf to a hyperbolic cosine, $|\tanh z|\le |z|$, and $\mathbb E\cosh(\lambda a_tw_t)=e^{\lambda^2a_t^2/2}\cosh(\lambda a_t^2)$ conditionally. Use $\cosh v\le e^{v^2/2}$ by the power series. In particular $\sum c_t\le b$.

Let $H_t(V)$ be the Walsh coefficient at $V$ of $\prod_{i\le t}(1+\chi_{U_i}(x)\xi_i)$ as a function of $x$ for a fixed transcript. Since parity multiplication is XOR,
\[
 H_0(V)={\bf1}_{V=\varnothing},\qquad
 H_t(V)=H_{t-1}(V)+\xi_t H_{t-1}(V\oplus U_t).
\]
Thus $H_t(V)-H_0(V)$ is a martingale under the reference experiment. The densities for uniform and $P_{h,s}$ replacement rows are respectively $H_{\rm end}(\varnothing)$ and $H_{\rm end}(\varnothing)+sH_{\rm end}(h)$. Their TV distance is $\mathbb E|H_{\rm end}(h)|/2$ under the reference. All these statements remain valid when a transcript-based stopping rule pads subsequent observations with $a_t=0$.

**An envelope computable from the analyst's choices.** Write $P_t$ for the permutation $V\mapsto V\oplus U_t$ acting on arrays. With componentwise squares let
\[
 R(V)=\max_t\left(|H_t(V)-H_0(V)|^2-
 A\sum_{i\le t} c_i (P_i H_{i-1}^2)(V)\right)_+ .
\]
From (7),
\[
 \mathbb E\|R\|_1\le108 e^{-A/18}b e^b .
\]
For the last factor, $\|H_t\|_2^2/\prod_{i\le t}(1+c_i)$ is a nonnegative supermartingale starting at one by expanding the square. The product is bounded by $e^b$. For any nonnegative supermartingale $Z$ starting at one, $\mathbb E\sum_i c_i Z_{i-1}\le b$ by telescoping the expected decreases of $(b-\sum_{j\le i}c_j)Z_i$. Applying this with the displayed supermartingale gives $\mathbb E\sum_i c_i\|H_{i-1}\|_2^2\le b e^b$, the required sum of variance proxies over all $V$.

Define an array $D_0=2{\bf1}_{\varnothing}$ and update
\[
 D_t=(I+2A c_t P_t)D_{t-1}.
\]
It is nonnegative, nondecreasing entrywise, and computable **before** the current response. For every path $\sum_{V\ne\varnothing}D_{\rm end}(V)\le2(e^{2Ab}-1)$ since each update multiplies total mass by $1+2A c_t$. Also
\[
 H_t^2\le D_t+E_t,\qquad E_0=2R,\quad E_t=(I+2A c_tP_t)E_{t-1}.
\]
Indeed $H_t^2\le2H_0^2+2R+2A\sum_{i\le t}c_i P_iH_{i-1}^2$ follows directly from the definition of $R$. Induction using the summed update proves the comparison, and $\|E_t\|_1\le2e^{2Ab}\|R\|_1$. These error arrays are for analysis only.

**Stopping and hybridization.** For a fixed $h$ stop **before** the first response that would put $D_t(h)$ above $K_0=2(e^{2Ab}-1)/(uN)$, recording that a stop occurred. The same public rule is used on both inputs. Thus for the stopped experiment
\[
 \mathbb E|H_{\rm end}(h)|\le \sqrt{K_0}+
 \sqrt{216b\exp(b+2Ab-A/18)}.
\]
Use the pointwise comparison and Jensen on the error array. Replace one row at a time between uniform and $P_{h,s}$. Conditional on the other rows in each comparison their laws are identical on the two sides. The preceding TV bound holds uniformly in their values. Averaging and adding shows stopped TV is bounded by $n/2$ times the last displayed right side.

On the full uniform transcript, at most $uN$ targets ever overflow, by monotonicity and the total mass bound (for $b=0$ none do). Hence the average null stop probability is at most $u$. For any transcript event the difference on paths without stopping is bounded by stopped TV. The difference on stopped paths is bounded by the larger stop probability, which is at most the null stop probability plus stopped TV. This proves (6). In particular we never presume the residuals are visible to the analyst, or that adaptive queries are independent of the hidden target. $\square$

### Extension to arbitrary pure-private channels of one parity sum

The argument does not require continuous observations. At each step permit any kernel of the chosen parity sum alone with likelihood ratios between $e^{-\eta_t}$ and $e^{\eta_t}$ for sums differing by two, conditional on the past. Assume a predictable bound $\sum_t\tanh^2(\eta_t/2)\le b$ pathwise. Then (6) holds with this $b$.

In the one-row comparison let $K_+,K_-$ be the conditional laws for the two possible missing signs. Use their average as reference and $\xi_t=(dK_+-dK_-)/(dK_++dK_-)$, expressed with densities relative to their sum. Then the likelihood factor is still $1+\chi_{U_t}(x)\xi_t$. This variable $\xi_t$ has conditional mean zero and absolute value at most $\tanh(\eta_t/2)$ by the ratio bound. If a centered variable lies in $[-c,c]$, the second derivative of its log mgf is a tilted variance at most $c^2$, hence its mgf is bounded by $e^{\lambda^2 c^2/2}$. The proof now applies unchanged with $c_t=\tanh^2(\eta_t/2)$. Constant parity queries may simply be simulated publicly. For example adaptive pure-private steps with $\sum_t\eta_t^2\le\varepsilon^2/(8\ln(2/\delta))$ satisfy the composition estimate in §2 and have $b\le\varepsilon^2/(32\ln(2/\delta))$. This extension still excludes a step whose output distribution jointly depends on many parity sums, as in exponential reweighting.

## 5. Nonadaptive measurements of arbitrary features

There is a shorter unrestricted-feature argument for a single Gaussian vector. Suppose the only data access is $Y=\sum_i f(x_i)+G$ with $G$ standard normal in any finite dimension, and $\|f(x)-f(x_*)\|^2\le B_0$ for all rows, with fixed anchor $x_*$. Subtract $nf(x_*)$ to center $f$. Public random choices independent of the data are allowed with a uniform bound. Arbitrary covariance with a fixed whitening map works as well if there is no data in zero-noise directions.

With respect to standard Gaussian measure the one-row density is $r_x(y)=\exp(\langle f(x),y\rangle-\|f(x)\|^2/2)$. For uniform $x$,
\[
 \sum_h\int(\mathbb E_x\chi_h(x)r_x(y))^2\,d\Phi(y)
 \le\mathbb E_x\int(r_x-1)^2\,d\Phi\le e^{B_0}-1.
\]
The first inequality is Pythagoras for the orthonormal nonconstant parities. The second follows by Gaussian integration. The density difference between $P_{h,+}$ and $P_{h,-}$ is twice that coefficient. Cauchy–Schwarz bounds the average one-row TV by $\sqrt{(e^{B_0}-1)/N}$. Adding the other rows independently contracts TV by averaging translations. Replace the rows successively and use the triangle inequality. If every sign is learned with probability at least $3/4$, necessarily $n\ge\sqrt N/(2\sqrt{e^{B_0}-1})$. For parity tolerance $a\in(0,1)$ the same padding argument gives $an+1\ge\sqrt N/(2\sqrt{e^{B_0}-1})$. When $B_0=0$ the two output laws are identical so the task is impossible. This handles arbitrary postprocessing but fixed measurements. For the adaptive case the ability to keep a nonnegative envelope of controlled mass in §4 used the parity permutation structure.

## 6. Concrete matrix checks and remaining work

The small instance in the suite uses one Boolean variable per edge of the Petersen graph (15 variables), with one XOR on the three edges incident to each vertex. The graph is the outer five-cycle, five spokes, and the step-two inner five-cycle. It has no triangles or four-cycles. A cycle using both layers needs at least two spokes and the two layers have disjoint adjacency on the five indices, ruling out lengths three and four. Thus any $1\le s\le4$ vertices span at most $s-1$ edges and have at least $3s-2(s-1)=s+2$ boundary edges. For $L=\ell=2$ both deterministic conditions hold. Multiplying all ten true equations cancels every variable, so an odd number of negative labels is impossible. Yet the degree-four extension fits exactly. The suite checks the resulting $121$ by $121$ matrix by rational Schur complements.

For the elementary Kikuchi lift tested there, take row sets of size $j$ and column sets of size $j+(k\bmod 2)$, with entries $\chi_{I\oplus J}(x)$ when $|I\oplus J|=k$, zero otherwise. For admissible layer sizes each row has $\binom j{\lfloor k/2\rfloor}\binom{d-j}{\lceil k/2\rceil}$ nonzeros by choosing deletions and insertions. Each edge occurs $\binom k{\lfloor k/2\rfloor}\binom{d-k}{j-\lfloor k/2\rfloor}$ times by choosing which changed elements belong to the row and then the common elements. Multiplication by the planted column character vector gives the row degree times the planted row character vector. Same-layer lifts vanish for odd $k$ since the symmetric difference then has even size. These checks do not simulate the normalized sparse hierarchy of the 2026 paper.

* The three lower bounds concern different models. The first is tight in the dimension exponent for the specified fixed-degree boosted implementation under the stated calibration. The second applies to all completions on an adversarial support. The third is sharp up to logs in its own access model also for vanishing accuracy with the padding argument. In the Gaussian model measuring all $N$ parities equally gives standard deviation $\sqrt{N/B}/n$ on averages, so failure for tolerance $a$ is at most $2N\exp(-a^2 n^2 B/(2N))$ by the Gaussian mgf and a union bound. Include lower arities by replacing $N$ with $q$.
* Nothing forces a general DP transcript to be a bounded-precision Gaussian statistical-query transcript. A data-dependent score sampler can directly see a large empirical parity while choosing an index. The hard distributions in §4 deliberately have a deterministic planted parity on **every** row. Directly reading the rows makes this an easy search. Calling this computational hardness would be erroneous.
* For growing $\ell$, (1) still holds. In the range $\ell=d^{o(1)}$ the obstruction in (3) still has exponent $k/4-o(1)$ for $T=O_k(\log d)$ with the stated logarithmic choice of rounds. Merely writing the standard moment matrix takes at least $\binom d\ell$ entries, superpolynomial for growing $\ell\le d/2$ by the binomial bound, and for larger $\ell$ its order already includes the middle layer. This says nothing about implicit algorithms. All arity asymptotics here keep $k$ fixed.
* The privacy requirement (public check or conditional batch privacy), the completion rule, the raw-loss saturation and the median decoder are substantive hypotheses in §2 and its sample translations. A lower bound against all algorithms would need to control data-dependent selection and completion together, or derive a reduction that can actually construct the input database for the private algorithm. I have neither such a reduction nor a sub-$d^{3/4}$ algorithm for general triples.

The accompanying [verification suite](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/verify.py) checks finite identities and counterexamples. These checks complement the arguments and cannot certify asymptotic lower bounds.
