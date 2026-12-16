# Rare transcripts in multi-epoch Gaussian reshuffling

Research note, 16 December 2026. **Partial solution.** I obtain sharp *relative* asymptotics for worst-case transcript Rényi DP through orders proportional to log batch count, and a different sharp formula for hockey sticks at positive multiples of log batch count. The latter counts how many epochs carry the privacy loss. I also give finite inequalities and an exhaustive finite recursion with error control in §6. I do **not** have a finite extremizing pair, a tight practical finite accountant, or a tight result for the final iterate alone. This is a new derivation to the best of my search, without independent review or a priority claim.

## Scope and main results

There are $n$ **batches per epoch**, $b$ records per batch and $E$ fresh independent uniform permutations of $bn$ labeled records. For each batch a function from records into the Euclidean unit ball can be chosen from the entire released prefix and independent coins. Release its sum plus independent $N(0,\sigma^2 I)$ noise. The input to the policy excludes hidden indices, permutations and raw records. Fixed public rescalings are harmless. This covers the noisy clipped-gradient transcript, including adaptive training. Zero-out ($+$) compares one real record with a zero-contribution placeholder. Reverse ($-$) switches numerator and denominator. Replacement ($R$) permits arbitrary versions of one record. All common records stay fixed. For an ordered pair $(P,Q)$ write
\[
 L=dP/dQ,\quad H(t)=E_Q(L-t)_+=E_P(1-t/L)_+,\quad
 D_\alpha=(\alpha-1)^{-1}\log E_Q L^\alpha.
\]
Worst cases take the supremum over admissible data and queries. The results are dimension-free, even for $b$ and dimension growing with $n$. Lower bounds use scalar **linear losses** with constant bounded gradients. Thus the matching asymptotic lower bounds apply even to transcript DP-SGD on smooth convex bounded-gradient losses. Unprojected iterates with known nonzero step sizes reveal those noisy gradients by differencing. The lower bounds need no adaptive query power. Upper bounds transfer to the final model by postprocessing, lower bounds generally do not.

Put $u=1/\sigma$, $\ell=\log n$, $m=n-1$. In all asymptotic statements $0<u<\infty$ is **fixed** and $n\to\infty$. Let $Z$ be standard normal and define the following random variables under the **numerator's target-slot law**.
\[
 F_+=\frac{\exp(2u Z+2u^2)}{m+\exp(u Z+3u^2/2)},\qquad
 F_-=\frac{\exp(u Z+u^2/2)}{n},\qquad
 F_R=\frac{\exp(2u Z+2u^2)}{n}.
\]
Define $J_d=E F_d^{\alpha-1}$, $G_d(t)=E(1-t/F_d)_+$ and
\[
 V_+=V_-=e^{4u^2}+e^{u^2}-2e^{2u^2},\qquad V_R=e^{4u^2}-1,\qquad V_P=e^{u^2}-1.
\]
The term $m+\exp(u Z+3u^2/2)$ is essential. On an exceptional release, the neighboring dataset can explain it both with an ordinary label and with the null itself.

**Theorem 1 (Rényi).** Uniformly for $1+\xi\le\alpha\le C\ell$ for any fixed $\xi,C>0$, and **any** integer $E\ge1$, the worst zero-out RDP (maximum of both directions), also the worst forward RDP alone, is
\[
 \boxed{\quad \frac E{\alpha-1}\log\left[1+(1+o(1))
 \left(\binom\alpha2\frac{V_+}n+\mathbf1_{\alpha\ge4} J_+\right)\right].\quad} \tag{1}
\]
For replacement substitute $V_R,J_R$. For matched Poisson zero-out (independent inclusion probability $1/n$, $nE$ noisy sums), the worst RDP (two-sided maximum, also forward alone) is
\[
 \boxed{\quad \frac{nE}{\alpha-1}\log\left[1+(1+o(1))
 \left(\binom\alpha2\frac{V_P}{n^2}+\mathbf1_{\alpha\ge4} J_-/n\right)\right].\quad} \tag{2}
\]
The cutoff 4 is convenience for negligible terms. The $o(1)$ is inside the logarithm on the **excess over one**. In particular these are relative equivalents for RDP even when the answer tends to zero. The reverse shuffle direction separately has the upper bound with $V_-,J_-$, without a claim that one instance attains both terms there; reverse matched Poisson alone lacks the $J_-/n$ tail term (its likelihood ratio satisfies $L\ge1-1/n$, leaving only the central $\binom\alpha2 V_P/n^2$ excess).

**Corollary (all orders in relative divergence).** Drop the $o(1)$ in (1)–(2) and use the continuous limit at order one. The ratio of each resulting expression to the respective worst divergence tends to one **uniformly for all finite real $\alpha\ge1$ and all integers $E\ge1$**, including KL. For orders beyond $O(\log n)$ this only asserts relative accuracy of the divergence, a weaker statement than relative accuracy of the raw moment excess. See the end of §4.

**Theorem 2 (large privacy thresholds).** Fix $0<r_0\le r\le r_1<\infty$, $t=n^r$ and $1\le E\le n^{1-\eta}$ with fixed $0<\eta\le1$. Write $a_n=\exp(3\ell^{3/4}/2)$, and for independent copies define
\[
 I_{d,k}(t)=E\left[\left(1-\frac{t}{\prod_{i=1}^k F_{d,i}}\right)_+
                   \prod_{i=1}^k\mathbf1_{F_{d,i}>a_n}\right].
\]
For each direction $d=+,-,R$, the supremum of $H(t)$ is
\[
 \boxed{\quad (1+o(1))\sum_{k=1}^{\min(E,K)}{E\choose k} I_{d,k}(t).\quad} \tag{3}
\]
Matched Poisson forward, also its two-sided maximum, has
\[
 \boxed{\quad (1+o(1))\sum_{k=1}^{\min(nE,K)}{nE\choose k} n^{-k} I_{-,k}(t).\quad} \tag{4}
\]
Here $K$ is any sufficiently large **constant**, with an explicit conservative choice below. Every integral uses independent scalar normals and can be evaluated by convolution of truncated log distributions. The truncation separates exceptional from typical passes. The cut $a_n=\exp(3\ell^{3/4}/2)$ is asymptotically canonical: by strict convexity of the rate functions $A_d$ below, the saddle for each $I_{d,k}(t)$ lies strictly in the interior $x_i=r/k>0$, so replacing $a_n$ by any cut with $\log a_n\in(\omega(\ell^{1/2}),o(\ell))$ (indeed any $a_n\ge1$ with $\log a_n=o(\ell)$) changes each $I_{d,k}(t)$, and hence (3)–(4), only by $1+o(1)$. It is not a finite certificate. For $E=1$ the shuffled answer is simply $(1+o(1))G_d(t)$. A fixed $E$ can constrain the number of large jumps for shuffling even when Poisson has many opportunities.

### Reading the gap

For fixed order the shuffle/Poisson zero-out RDP ratio tends to $V_+/V_P$. For $\alpha=c\ell$, the limits of $\log J_d/\ell^2$ are
\[
 \begin{split}
 j_R(c)&=2u^2c^2-c,\qquad j_-(c)=u^2c^2/2-c,\\
 j_+(c)&=\begin{cases}
 2u^2c^2-c& c\le 1/(2u^2),\\
 c-1/(2u^2)&1/(2u^2)\le c\le 1/u^2,\\
 u^2c^2/2& c\ge 1/u^2 .
 \end{cases}
 \end{split}
\]
Indeed set $uZ=x\ell$ and maximize $c(2x-\max(1,x))-x^2/(2u^2)$ for $+$, or integrate the lognormal moments directly for the others. The maximization follows by restricting to a compact interval, bounding by the maximum and integrating a neighborhood of the maximizer, with a quadratic Gaussian tail outside. Consequently for $1/(2u^2)<c<2/u^2$, reshuffling costs order $E\log n$ while Poisson costs order $E\log n/n$. At the first boundary, $J_R=1$ but
\[
 \log J_+\sim-\frac{(\log\ell)^2}{2u^2}.
\]
In fact exponential tilting gives
\[
 J_+=J_R E(1-1/n+\exp(uZ+2u^2\alpha-u^2/2-\ell))^{1-\alpha}.
\]
At $\alpha=\ell/(2u^2)$ restrict below $uZ=-(1+\rho)\log\ell$ for a lower bound. Above $-(1-\rho)\log\ell$ the integrand is at most $\exp(-\Omega(\ell^\rho))$ for $0<\rho<1$. Use the Gaussian tail on the complement, then send $\rho\downarrow0$. This explains why keeping just the largest Gaussian shift misses even the critical scale.

Equations (3)–(4) also imply a simple logarithmic rate. For fixed $k$, $-\log I_{d,k}(n^r)/\ell^2\to k\,A_d(r/k)$, where
\[
 A_+(x)=\max\{(1+x)^2/(8u^2),x^2/(2u^2)\},\quad
 A_R(x)=(1+x)^2/(8u^2),\quad A_-(x)=(1+x)^2/(2u^2).
\]
To see this, positive limiting $\log F/\ell=x$ costs $A_d(x)$ by the same normal scaling. At $x=0$ take the right limit because of the cut. Minimize the sum at equal shares by convexity, and for the lower bound increase each share by an arbitrarily small positive amount so the hinge tends to one. Polynomial multiplicities do not affect this rate. Minimize over available $k$. For example at $r=2$, forward zero-out costs $2/u^2$ on this negative-log scale for one epoch and $1/u^2$ for two or more, via two exceptional epochs. These are rates for failure probabilities at a specified threshold, not RDP values.

## Literature audit and attribution

* [Chua, Ghazi, Kamath, Kumar, Manurangsi, Sinha and Zhang, How Private are DP-SGD Implementations?](https://arxiv.org/abs/2403.17673) and [Scalable DP-SGD: Shuffling vs. Poisson Subsampling](https://arxiv.org/abs/2411.04205) supply the separation and reference example. [Balls-and-Bins Sampling for DP-SGD](https://arxiv.org/abs/2412.16802) allocates records independently, a different experiment from equal-size shuffling.
* [Feldman and Shenfeld, Privacy amplification by random allocation](https://arxiv.org/abs/2502.08202), [Efficient privacy loss accounting for subsampling and random allocation](https://arxiv.org/abs/2602.17284), [Gaussian Approximation for Composition and Subsampling of Differentially Private Algorithms](https://arxiv.org/abs/2610.33333) and especially their November 27 [Privacy Amplification by Shuffling via Random Allocation among Clones](https://arxiv.org/abs/2611.37850) already give strong accounting tools including composable upper bounds for fresh shuffles. The conjectured Gaussian example is a lower bound there. [Takagi and Liew](https://arxiv.org/abs/2601.19154) study blanket asymptotics. [van Dijk and Ertan](https://arxiv.org/abs/2605.06259) give trade-off bounds for random allocation (v3, October 2, revises the title) and discuss sublinear epoch counts.
* [Mausberg, Certified Accounting for Adaptive Shuffled Gaussian Training](https://sammausberg.com/research/papers/adaptive-shuffled-gaussian-accounting) reports certified finite brackets and a counterexample to the conjectured adaptive dominating pair. It would be wrong to assume that pair dominates a single pass and tensor it.
* [Shvets, Uniform Rényi Privacy Amplification by Shuffling](https://doi.org/10.5281/zenodo.24088069) (v2, November 9, 2026; cited in the Evidence Press preprint below) proves uniform Rényi amplification bounds by shuffling for a common non-adaptive channel under local Rényi/$\chi^2$ budgets, fixed order $\alpha>1$, and replacement adjacency. It does not address adaptive heterogeneous multi-epoch Gaussian transcripts, growing orders $\alpha=O(\log n)$ with the ghost-versus-ordinary denominator $F_+$, or multiple-large-epoch hockey-stick thresholds $\varepsilon=r\log n$.
* The closest work I found is the December 11 unrefereed [Evidence Press candidate, Asymptotic worst cases and finite certificates for shuffled Gaussian mechanisms with adaptive queries](https://www.evidencepress.org/releases/shuffled-gaussian-adaptive-queries/) ([paper](https://github.com/ipitchford/shuffled-gaussian-adaptive-queries/releases/download/v0.1.0-candidate/shuffled-gaussian-adaptive-queries-0.1.0-candidate.pdf)). Its Theorems 2.1, 2.3 and 2.4 already address fixed positive epsilon rare events, vanishing noise regimes, and fixed-noise many-pass GDP plus moderate deviations. I use its representative reduction, exchange identity, time-ordered remainder and variance optimization (Lemmas 3.1–3.3 and 7.1–7.2), reproved below. The new steps here are the simultaneous mass allocation on the two explanations of a large observation, its moment and hinge estimates, and the resulting logarithmic-order and multiple-large-epoch equivalents. Fixed-$\varepsilon$ asymptotics alone cannot be integrated as if uniform in the tails.
* The supplied Paper 12 ([local source](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob14_book.tex), especially the reshuffling appendix) treats hidden-state iteration. Here we pay for all releases. No mixing or contraction assumption is used.

The search covered arXiv and public preprints visible on the date above. It cannot certify completeness. The proofs below do not require accepting the conclusions of any unreviewed preprint.

## Proofs

### 1. Conditional experiment and elementary estimates

Condition on independent coins. In each pass choose $n-1$ ordinary representatives uniformly, add the target, assign these $n$ labels uniformly to the batches, and independently split the remaining labels uniformly into $b-1$ fillers per batch. Each ordered batch partition has $b^{n-1}$ compatible representative choices, hence this is uniform. Reveal the filler allocation and representative set for upper bounds. At a fixed transcript the fillers are common known translations, which can be subtracted successively. Every conditional estimate below is uniform in the prior transcript and this side information. Mixing contracts convex likelihood functionals by conditional Jensen. Equivalently do all passes in the enhanced experiment, keeping the permutations hidden.

Use noise units. At a fixed prefix denote the normalized Gaussian densities of the two targets by $a_j,b_j$ and of ordinary label $i$ by $p_{i,j}$. Here $b_j$ is a density. For assignment $\pi$ let $r$ be the target slot and abbreviate $p_j=p_{\pi(j),j}$ off $r$. Use tildes for joint laws of assignment and outputs. Define
\[
 A=m^{-1}\sum_{j\ne r}a_j/p_j,\quad B=m^{-1}\sum_{j\ne r}b_j/p_j,\quad S=A-B.
\]
For transcript tests $f$,
\[
 E_{\tilde P} Bf=E_{\tilde Q}Af. \tag{5}
\]
Indeed multiply each joint numerator density by $b_j/p_j$ and swap the labels at $r,j$. This gives the joint denominator density of the new assignment times $a_r/p_{\pi(j),r}$. The marked swap is bijective. Adaptivity causes no extra factors since all prefixes stay fixed.

Write $v=2u$, $M=e^{v^2}$. Under a slot's own law every Gaussian ratio with mean displacement $w$ has law $\exp(wZ-w^2/2)$, $0\le w\le v$. Its $q$-moment is $\exp(q(q-1)w^2/2)$. Under **any** admissible slot law the log ratio has normal noise of standard deviation at most $v$ and mean at most $v^2/2$ by the difference of squared distances. Thus a ratio exceeds $h>1$ with conditional probability at most
\[
 p_h=\exp[-(\log h-v^2/2)_+^2/(2v^2)] .
\]
This follows from the Gaussian exponential moment and Markov. It applies also when a slot is drawn under the other target. By conditioning in time order it multiplies for any specified set of slots. Under either joint law,
\[
 \Pr(B<1-\delta)\le p_B=\exp[-m\delta^2/(2M)],\quad 0<\delta<1, \tag{6}
\]
since $e^{-t x}\le1-tx+t^2x^2/2$ for $x,t\ge0$ and conditional means are one. This remains valid with target-slot law changed arbitrarily.

Here and below, for centered increments bounded in absolute value by $D$ with conditional second moments summing to at most $W$ (deterministic individual bounds suffice), either tail at $s$ is bounded by
$\exp[-s^2/(2(W+Ds/3))]$.
Indeed $j!\ge2\cdot3^{j-2}$ for $j\ge2$ gives the conditional exponential bound $\exp(t^2 E[X^2\mid past]/(2(1-tD/3)))$ by series expansion, then use $t=s/(W+Ds/3)$ and iterate. For $0<z<1/2$, on the event $L>1+z$, (5) with that event gives
\[
 P(L>1+z)\le (4/z)\{p_B(z/4)+E_{\tilde Q}(A-1-z/4)_+\}. \tag{7}
\]
In fact $(1-z/4)-(1+z/4)/(1+z)\ge z/4$ in that range. Cap each ratio in $A$ at $n^{1/4}$, apply the centered bound with $W=mM,D=n^{1/4}$ and add back discarded means at most $\sqrt{M p_{n^{1/4}}}$. The capped positive part costs at most $n^{1/4}$ times the tail at $mz/4$. Swap the laws for the lower tail, and use $dP=L\,dQ$ on that side. Consequently for any fixed $0<\beta\le1/4$ under both laws
\[
 \Pr(|\log L|>n^{-\beta})\le e^{-c_*\ell^2},\qquad
 c_*=\frac{1}{1000(1+v^2)} \tag{8}
\]
for sufficiently large $n$ (use $z=n^{-\beta}/2$). All fixed positive and negative moments of $L$ are bounded under either law by revealing the permutation and applying Jensen to the single target ratio, or swapping the laws. Thus polynomial factors and fixed moments on (8) are negligible by Cauchy–Schwarz.


### 2. Central variance, including the covariance

For $n\ge2$,
\[
 E_Q(L-1)^2\le V_d/m+O(\sqrt{\log(en)}\,n^{-3/2}). \tag{9}
\]
Here is a self-contained second-moment version of the time-ordered argument credited above. By (5)
\[
 (P-Q)f=E_{\tilde Q}Sf-(E_{\tilde P}-E_{\tilde Q})(B-1)f .
\]
Let $d_j=(a_j-b_j)/p_j$, $h_j=b_j/p_j-1$, $H_0=\sum_{i\ne r}h_i$, $g_{rj}=p_{\pi(j),r}/b_r$ and $d'_1=(a_1-b_1)/b_1$. The last difference equals $E_{\tilde Q}Df$ with
\[
 mD=\mathbf1_{r=1}d'_1 H_0+
 \sum_{j>r}\frac{d_j}{j-1}\{g_{rj}(H_0-h_j)+1-g_{rj}\}.
\]
Indeed in that signed integral, for original target $j>1$ average over the $j-1$ earlier slots $r$ and swap. The density difference becomes $d_j g_{rj}$ times the new denominator density. The original sum of centered ratios becomes $H_0-h_j+1/g_{rj}-1$. The case $j=1$ needs no swap.

Conditional on a permutation, $d_j,h_j$ are martingale differences at ordinary slots. For such differences $X_i$, $\|\sum X_i\|_4\le 3(\sum\|X_i\|_4^2)^{1/2}$ follows by expanding the fourth power at each step. With maximum prefix norm $R$ and $T^2=\sum\|X_i\|_4^2$ this gives $R^4\le6R^2T^2+4RT^3+T^4$, implying the bound. All fixed slot norms here are bounded by the Gaussian moments and Hölder. Since $g_{rj}$ is known before $j$, the fourth norms of $H_0$ and $\sum_{j>r}d_jg_{rj}/(j-1)$ are $O(\sqrt n)$ and $O(1/\sqrt r)$ respectively. The other summands cost $O(1+\log(n/r))$ in second norm by the triangle inequality. Hence
\[
 \|mD\|_{2\mid r}\le C_u(\mathbf1_{r=1}\sqrt n+\sqrt{n/r}+1+\log(n/r)).
\]
Average the squares over $r$ to get $\|D\|_2=O(\sqrt{\log(en)}/n)$. Projecting $S-D$ onto outputs only contracts its norm.

For completeness let $a,b',x$ now denote slot means in noise units. The conditional variance of $d_j$ is
$e^A+e^B-2e^C$ with $A=\|a-x\|^2,B=\|b'-x\|^2,C=(a-x)\cdot(b'-x)$ by Gaussian integration. With a zero mean, set $p=\|a\|,q=\|x\|,z=-a\cdot x$ after interchanging targets if needed. The expression is $e^{q^2}(e^{p^2+2z}+1-2e^z)$, convex in $e^z$. The endpoint $z=pq$ wins by $4e^{q^2}\sinh(pq)(e^{p^2}\cosh(pq)-1)\ge0$. There the bracket is $(e^{pq}-1)^2+(e^{p^2}-1)e^{2pq}$, increasing to the stated maximum including the prefactor.

For replacement put $U=4u^2$, $s=U-A,t'=U-B,w=U-s-t',z=\sqrt{st'}$. Then $C\ge w/2$ by diameter. Also $\|a+x\|\le\sqrt s,\|b'+x\|\le\sqrt{t'}$ by the parallelogram identity, giving $C\ge w-z$. The desired inequality after rearranging is
\[
 (e^s-1)(e^{t'}-1)\ge 1+e^{-w}-2e^{C-w}.
\]
For $w\ge2z$ the right side is at most $(1-e^{-z})^2\le st'\le(e^s-1)(e^{t'}-1)$. For $0\le w\le2z$ use $1+e^{-w}-2e^{C-w}\le(1-e^{-w/2})^2\le st'\le(e^s-1)(e^{t'}-1)$. For $w<0$, since $0<-w/2<-w=s+t'-U\le\min(s,t')$, the same square bound compares directly to the left side: $1+e^{-w}-2e^{C-w}\le(e^{-w/2}-1)^2\le(e^s-1)(e^{t'}-1)$. Orthogonality now gives $\|S\|_2^2\le V_d/m$, proving (9).

In the scalar $+$ instance take target $+u$, null 0 and all ordinary means $-u$. In $R$ use $+u$ versus $-u$ with ordinary $-u$. Under the all-ordinary product law the two densities are averages $\bar X,\bar Y$ of the target-to-ordinary ratios. Then $E(\bar X-\bar Y)^2=V_d/n$ and
$E[(\bar X-\bar Y)^2/\bar Y]=V_d/n+O(n^{-3/2})$ by Cauchy–Schwarz, the fourth-norm estimate and Jensen for inverse moments of $\bar Y$. Switching the zero-out pair gives the reverse variance lower bound as well.

### 3. Finite allocation inequality

This is the central new argument. For $n\ge2$ choose $h>1,0<\gamma<1/3,0<\delta<1$. Set
\[
 c_0=(1-2\gamma)(1-\delta),\quad
 c_k=(1-\delta)\min\{\gamma,(1-2\gamma)/(k+1)\}\ (1\le k\le m),
 \quad q_k={m\choose k}p_h^k,\quad s_0=h/[\gamma(1-\delta)] .
\]
Here $q_0=1$. Let $U_d$ have the target-to-alternative ratio under the numerator, maximized at distance $w=u$ for zero-out or $2u$ for replacement, i.e. $\exp(wZ+w^2/2)$. For any nonnegative nondecreasing function $\psi$ on positive arguments such that $l\psi(l)$ is convex and $\psi(1/y)$ is convex in $y$, we have (for the continuous functions used below)
\[
 \boxed{
 E_P\psi(L)\le p_B E\psi(U_d/\gamma)+
 \psi(s_0)+\frac{1}{1-\delta}\sum_{k=0}^m q_k E\psi(F_d/c_k).
 } \tag{10}
\]
Examples are $\psi(l)=(1-t/l)_+$ and $\psi(l)=(l-T)_+^\alpha/l$ for $\alpha>1,T\ge0$. In the second case $\psi(1/y)=y(1/y-T)_+^\alpha$ is a convex perspective. In particular (10) is useful above $s_0$. No assertion that its right side integrates to a probability law is needed.

**Proof.** Split each numerator assignment at fixed output into submasses. Allocate disjoint portions of denominator assignments to them. Whenever total allocated denominator is at most the available mass, the sum of numerator submasses times $\psi$ of their individual ratios bounds $P(y)\psi(L(y))$ by Jensen in the reciprocal ratio and monotonicity. Everything below is pointwise before integration.

* If $B<1-\delta$, pair the whole assignment with fraction $\gamma$ of the same denominator assignment. This costs the first term by (6) and target-slot integration. More explicitly, pre-target and post-target ordinary factors in the exponential Markov proof of (6) each satisfy the same conditional bound. At the target insert $\psi((a_r/b_r)/\gamma)$ with conditional expectation bounded by $E\psi(U_d/\gamma)$. This latter bound follows by increasing Gaussian displacement via an independent mean-one multiplicative factor in $b_r/a_r$ and using convexity.
* Otherwise split the numerator over ordinary marks $j$ in proportions $\beta_j=(b_j/p_j)/(mB)$. Call an ordinary slot huge if $a_j/p_j>h$. Let $k$ count huge slots in this **original** assignment. In the **swapped** assignment the ratio at $r$ is $X=a_r/p_{\pi(j),r}$. If $X\le h$, use $\gamma/m$ of the swapped denominator. The submass ratio is $X/(\gamma B)\le s_0$. All such edges together use at most fraction $\gamma$ of each denominator by the marked bijection.
* If $X>h$, use fraction $\beta_j e_k$ of the same assignment with $e_0=1-2\gamma$, $e_k=\gamma$ for $k\ge1$. Also use $(1-2\gamma)/k'$ of the swapped denominator where $k'$ is its number of huge slots. Here $1\le k'\le k+1$. The reciprocal submass ratio equals
\[
 e_k\, b_r/a_r + (1-2\gamma)mB/(k'X)
 \ \ge\ c_k (b_r+m p_{\pi(j),r})/a_r .
\]
A denominator with no huge slots cannot receive any of the latter swapped claims. One with $k'>0$ receives at most $k'$ of them and at most fraction $\gamma$ from the same assignment (including the disjoint bad-$B$ case). Together with the small edges this never exceeds one. In particular the huge mark $j$ might itself disappear upon exchange. Using $k+1$ handles this.

Bound $\beta_j\le (b_j/p_j)/(m(1-\delta))$. This changes the $j$th ordinary conditional law to $b_j$ for integration. Drop restrictions except for the presence of $k$ huge slots, union bounded by specified subsets of size $k$. Each specified slot costs $p_h$ even under the changed law. The test at $r$ costs at most $E\psi(F_d/c_k)$ as proved next. All bounds multiply by backward conditioning, since the test at $r$ and the specified exceedances occur at distinct slots. Sum over $j,k$.

**Target-slot optimization.** Under $a$ the reciprocal $(b+m p)/a$ is a sum of two mean-one lognormal ratios with weights $1,m$. The log covariance is the Gram matrix of $b'-a,x-a$. For a convex function of this sum, increasing any entries of the log covariance while keeping a valid covariance increases its expectation if *all* entries move weakly upwards. Indeed interpolate linearly between the matrices. For a smooth convex $\phi$ of the sum, differentiation of the Gaussian integral gives
\[
 \tfrac12\sum_{ij}\dot C_{ij} E[\phi''(\textstyle\sum W_i)W_iW_j],
\]
where $W_i$ are the weighted exponentials with means fixed by subtracting half the diagonal. To verify the formula, for a nonsingular centered Gaussian density differentiate its determinant and quadratic form to obtain $\partial_s f=\frac12\sum\dot C_{ij}\partial_{ij}f$, integrate by parts twice, and cancel first derivatives with the mean corrections. Add a vanishing independent variance for singular endpoints. For the decreasing convex tests here one can approximate from below by maxima of finitely many supporting lines and zero, and smooth those maxima by convolution with a smooth nonnegative compactly supported mollifier (making the first and second derivatives globally bounded, so boundary terms in integration by parts vanish cleanly against the nonsingular Gaussian density despite exponential growth of $W_i$), then pass to the limit by monotone convergence. This also covers any continuous test as in (10).

For $+$ the entries are bounded by $u^2,4u^2,2u^2$ for the diagonals and cross term, simultaneously attained by $a=u,b'=0,x=-u$. For $-$ take $a=0,b'=x=-u$, and for $R$ take $a=u,b'=x=-u$. These yield exactly $F_d$ under $a$, proving (10).

**Finite use.** For example take the minimum of (10) for hinge tests, one, the revealed-target Gaussian hinge, and
\[
 c^{-1} E(\bar W_a-ct)_+ + E(1-\bar W_b/c)_+\qquad(c>0). \tag{11}
\]
Here $\bar W_a,\bar W_b$ are each means of $m$ iid mean-one lognormals of log standard deviation $(2u,u)$ for $+$, $(u,2u)$ for $-$, $(2u,2u)$ for $R$. Formula (11) follows from (5) after adding and subtracting $E_{\tilde P}Bf/c$ for an indicator test. Each convex mean bound follows by backward conditioning, multiplying the current ratio by an independent lognormal to fill its missing log variance and using Jensen. One may use different parameters at each threshold. All scalar expectations in (10) are one-dimensional. For the simultaneous $E$-pass bound one simple method uses any finite grid $0=t_0<\cdots<t_N$, upper calls $h_i$ with $h_0=1$, and the greatest convex polygon below these constraints on the interval (lower convex hull of the points). This lies above every true call by convexity. Include the bound one and the Gaussian call, and keep $h_i\ge(1-t_i)_+$. Before taking the hull replace each $h_i$ by $\min_{j\le i}h_j$ using monotonicity. The polygon then has slopes between $-1$ and zero by the lower bound $(1-t)_+$ and minimality of the last ordinate. Extend it flat after $t_N$. The resulting convex call is an actual dominating experiment allowing singular mass. Its denominator puts mass equal to each slope increase at the corresponding knot, starting at slope $-1$ and ending at zero. Multiply each such mass by its knot for the numerator, adding the flat tail as numerator-only mass. These masses sum to one on each side by integrating slopes. Product composition follows by backward conditioning since for a fixed other factor the hinge is again a scaled hinge, with the numerator-only branch paying its mass. Equivalently under $P$ compose reciprocal ratios (zero on singular branches) with payoff $(1-t\prod L_i^{-1})_+$. This is an upper accountant, possibly loose. For RDP one can instead integrate the minimum call bound including the Gaussian cap via
$E_Q L^\alpha=\alpha(\alpha-1)\int_0^\infty t^{\alpha-2}H(t)\,dt$ by direct integration. A flat positive tail alone would give infinite moments.


### 4. Rényi tails and proof of Theorem 1

Use $h=\exp(\ell^{3/4})$, $\gamma=\delta=\ell^{-4}$ for sufficiently large $n$. Write $a_n=h^{3/2}, T=h^2$. Uniformly for $p=\alpha-1\le C\ell$,
\[
 (1-\delta)^{-1}\sum_{k=0}^m q_k c_k^{-p}=1+o(1).
\]
Indeed $\log q_k\le -\Omega_u(k\ell^{3/2})$ for $k\ge1$ whereas $p\log(1/c_k)=O_C(\ell(\log\ell+\log(k+1)))$. The bad-$B$ term for the power tests costs at most $p_B\gamma^{-p}\exp(p(p+1)v^2/2)$, negligible even compared to $e^{-D\ell^2}$ for any fixed $D$. Apply (10) with $\psi(l)=(l-a_n)_+^\alpha/l$. Since $s_0<a_n$ and $(1-a_n/T)^{-\alpha}=1+o(1)$,
\[
 E_Q[L^\alpha;L>T]\le(1+o(1))J_d+o(n^{-D}). \tag{12}
\]
For $\alpha<4$ instead use bounded eighth moments and (8) to discard the whole tail. For $|\log L|\le n^{-1/4}$, Taylor expansion at one gives a quadratic term $\binom\alpha2 (L-1)^2$ with relative remainder $O((1+\alpha)n^{-1/4})$, by bounding the second derivative on the interval. Integrate constant and linear terms globally (their omitted tails are negligible). The remaining part below $T$ contributes $o(n^{-D})$ by (8) since $T^\alpha=e^{o(\ell^2)}$. Thus (9) and (12) give the asserted one-pass upper excess. Furthermore $J_-\le J_+$: under $a=u$, $F_+=(a/b)/(1+m p_{\rm ord}/b)$, where $a/b$ increases and $p_{\rm ord}/b$ decreases in the observation. The positive powers of both factors are comonotone (expand the product of differences on independent copies), and $E_a p_{\rm ord}/b=e^{-u^2}$. Jensen gives at least $E_a(a/b)^p/n^p=J_-$. This proves the two-sided upper claim.

For the matching lower bound use the scalar examples in §2. Under $P$ condition on the true target slot. Its two ratios to ordinary are $X,Y$, and $F=X/(m+Y)$. Other slots are independent and their $Y$-sum is at most $m(1+\delta)$ with probability $1-O(1/(m\delta^2))$ by the variance bound. Then $L\ge F/(1+\delta)$. Hence the part above $T$ contributes at least $(1-o(1))E[F^p;F>2T]$. For $\alpha\ge4$, the omitted part with $X\le n^{1/2}$ contributes at most $(n^{1/2}/m)^p=o(1/n)$. For larger $X$ and $F\le2T$ the bound is $(2T)^p p_{n^{1/2}}=o(n^{-D})$. Together with the central lower bound this proves equality to the precision claimed. The reversed central example interchanges the two targets, whereas the reversed tail maximizer has real target equal to the ordinary records. This is why the theorem does not add their lower bounds for reverse RDP.

Uniform conditional bounds multiply for likelihood moments by iterated expectation under $Q$. The scalar examples give independent epochs and exact multiplication. Passing to logarithms preserves the relative statement since $\log(1+(1+\epsilon)x)/\log(1+x)$ lies between $1$ and $1+\epsilon$ in either order for $x>0,\epsilon>-1$ by concavity. This handles arbitrarily fast growth in $E$.

For Poisson reveal the independent selections of all common records and subtract their contributions. One step is dominated by
$Q=N(0,1)$, $P=(1-1/n)Q+N(u,1)/n$, since any smaller shift is obtained by scaling and independent Gaussian completion, followed by rotation and independent orthogonal noise. This also establishes domination for adaptive products by conditioning on each history and simulating it from fresh scalar outputs. Common zero gradients attain the experiment. Write $W=e^{uZ-u^2/2}$ under $Q$ and $L=1+(W-1)/n$. Its variance is $V_P/n^2$. On $|\log L|>n^{-1/4}$ the Gaussian tail gives (8) under either law. The same Taylor calculation works. On $L>T$,
$L^\alpha=(1+o(1))(W/n)^\alpha$ uniformly, and $E_Q(W/n)^\alpha=J_-/n$. The omitted portion with $W\le\sqrt n$ is $O(n^{-4})$ for $\alpha\ge4$ by bounding $(W/n)^\alpha\le(W/n)^4$ there and taking expectation ($E_Q[(W/n)^4]=n^{-4}e^{6u^2}=O_u(n^{-4})$). On $\sqrt n<W$ and $L\le T$ use the same tail bound as above. For reverse use $E_Q L^{1-\alpha}$, with identical quadratic term and $L\ge1-1/n$ ruling out a large inverse tail. This proves (2).


**Proof of the corollary.** For $1<\alpha\le2$, integrate the centered function
$[l^\alpha-1-\alpha(l-1)]/(\alpha-1)$ instead. It and its limit $l\log l-l+1$ are bounded by a constant times $1+l^3$ on $l\ge0$, by the mean value theorem in $\alpha$. Its second derivative near one is $\alpha l^{\alpha-2}$, so (8)–(9) give the same leading coefficient after division by $\alpha-1$, uniformly up to the KL limit. For Poisson reverse apply this argument with the inverse likelihood under the other law. Its variance is $E_Q[(L-1)^2/L]=V_P/n^2+O(n^{-3})$ by $L\ge1/2$ and the third absolute moment. For KL the chain rule follows by summing conditional log likelihoods.

For $\alpha/\ell\to\infty$, revealing assignments bounds the per-pass shuffle divergence by $\alpha w^2/2$, and the scalar examples give at least $\log J_d/(\alpha-1)$ for $d=+,R$. Indeed under $P$ keep the numerator's target term alone and average the ordinary denominator terms by Jensen on the inverse power. For $+$ use $J_+\ge J_-$, giving a loss at most $\ell$ below the revealed bound. Also $F_+\le a/b$ under the scalar target law, and $J_R$ is explicit. Thus the formulas themselves have the same leading term. For Poisson per step the corresponding lower moment is $E_Q(W/n)^\alpha=J_-/n$, within $\alpha\ell/(\alpha-1)$ in divergence of its revealed upper bound. These errors are relatively negligible. Any sequence violating uniform relative convergence would have a subsequence with $\alpha/\ell$ bounded or tending to infinity, both excluded by the preceding results (with $E\ge1$ factoring out identically from both the exact multi-epoch worst divergence and the formulas in all three regimes).

### 5. From a single extreme to a product of extremes

Here are details for relative errors in (3). An additive $o(1)$ error could be much larger than the entire answer. Keep $h,\delta,\gamma,a_n,T$ from §4 and write $\psi_t(l)=(1-t/l)_+$. For a single pass, uniformly for **all** $t>0$ and all histories, for any fixed $D>0$,
\[
 E_P[\psi_t(L);L>T]
 \le (1+o(1))E[\psi_t(F_d);F_d>a_n]+e^{-D\ell^2}. \tag{13}
\]

Each $\log F_d(z)$ has derivative between $u$ and $2u$. For $s\ge a_n$ and $0<c\le1$, changing variable $z\mapsto z+\Delta$ with $\Delta=\log(1/c)/u$ gives
\[
 G_d(cs)\le e^{A\ell\Delta+\Delta^2/2}G_d(s)+\Pr(Z>A\ell).
\]
Indeed restrict the original argument to $z\le A\ell$, shift to increase $F$ by at least $1/c$ and bound the ratio of normal densities. Choose $A$ large compared with $\sqrt{2D}$. For $c=c_0$ the prefactor tends to one. For $c=c_k$, $k\ge1$, its log is $O_{A,u}(\ell(\log\ell+\log(k+1)))$ since $k\le n$. Multiplying by $q_k$ and summing kills these terms. For $L>T$,
$\psi_t(L)\le(1-a_n/T)^{-1}\psi_{\max(t,a_n)}(L)$.
Apply (10) at $s=\max(t,a_n)$, where the small term vanishes. The bad-$B$ cost is negligible. Finally $G_d(s)\le E[\psi_t(F_d);F_d>a_n]$, proving (13). Increasing $A$ absorbs constant factors in the additive error.

Work under $P$ and put $Y=\log L$, $z=n^{-\eta/4}$. For $Y^\circ=Y\mathbf1_{|Y|\le z}$ one has
\[
 |E_P Y^\circ|+ E_P[(Y^\circ)^2]=O_u(1/n).
\]
For the second moment use (9) on this region. For the first use $E_P(1-e^{-Y})=0$, a quadratic Taylor bound on the region and (8) under both laws on its complement. Thus the sum of all truncated logs has absolute value $\le\ell^{-3}$ except with probability $o(e^{-D\ell^2})$ for any fixed $D$ by the centered bound of §1, since total second moment is $O(n^{-\eta})$ and increments are bounded by $2z$ after centering. The probability of at least $K+1$ exceptions $|Y|>z$ is at most $\binom E{K+1}e^{-(K+1)c_*\ell^2}$ by time conditioning. Use for example
\[
 D_0=10+(r_1+3)^2(1+u^{-2}),\quad D=4D_0,\qquad
 K=\left\lceil 2D/c_*\right\rceil .
\]
This choice is intentionally excessive. One term $I_{d,1}(t)$ is at least $e^{-D_0\ell^2}$ eventually: take $Z$ between $(r_1+2)\ell/u$ and that value plus one, using the explicit formulas. This also covers (4) since $nE/n=E$. Polynomial factors for fixed $K$ are harmless.

Except on these negligible events, let $k$ count the passes with $L>T$ and $j$ the additional exceptions with $|\log L|>z$ but $L\le T$. For fixed indices of each type, bound each additional exceptional log above by $\log T$, use its conditional probability bound $e^{-c_*\ell^2}$, and at each of the $k$ selected indices apply (13), integrating backwards. The resulting bound for fixed indices, up to $O_K(e^{-D\ell^2})$, is
\[
 e^{-jc_*\ell^2}(1+o(1)) I_{d,k}(t\exp(-\ell^{-3}) T^{-j}).
\]
Indeed after bounding the truncated sum, drop all constraints on unselected passes. Integrating one selected factor leaves a nonnegative mixture of hinges in the preceding factors with thresholds divided by the integrated value. These measures have mass at most one before the $1+o(1)$ factors. For $k=0$ the payoff is zero eventually since $K\log T=o(\ell)$.

For $1\le k\le K$ and $b_0\ge0$, shift the first normal by $b_0/u$ as in (13). All cuts are preserved, so
\[
 I_{d,k}(te^{-b_0})\le
 \exp(A\ell b_0/u+b_0^2/(2u^2)) I_{d,k}(t)+\Pr(Z>A\ell).
\]
This is $1+o(1)$ in the multiplicative factor when $b_0=\ell^{-3}$, and $\exp(o(\ell^2))$ when $b_0=\ell^{-3}+j\log T$. The latter loss is absorbed by the additional exceptional probability even after choosing its indices in at most $E^j$ ways. Summing proves the upper bound. The same shift argument with the larger threshold in place of $t$ gives the lower comparison for increasing the threshold by $e^{O_K(\ell^{-3})}$, with negligible additive error.

For the lower bound choose the scalar extremizer for $F_d$ from §3, independently across passes. For any specified $k$ passes with $F_d>a_n$ at the true target slot, the sum of ordinary alternative ratios in each selected pass is $\le m(1+\delta)$ with probability $1-o(1)$ independently of the selected target values. Thus $L\ge F_d/(1+\delta)$. In all unselected passes require $F_d\le a_n$ and total log likelihood $\ge-\ell^{-3}$. This has probability $1-o(1)$ by (8), the truncated sum estimate and the Gaussian bound for $F_d>a_n$ (it requires $Z=\Omega_u(\ell)$). These events are disjoint for different choices of selected passes in the latent experiment. Their total contribution is at least
\[
 (1-o(1))\sum_{k=1}^{\min(E,K)} {E\choose k}
 I_{d,k}(te^{\ell^{-3}}(1+\delta)^k).
\]
Apply the shift estimate just proved. This proves (3). In particular $E$ need not converge, and all losses are controlled relative to the sum, without selecting a unique minimizing $k$.

For (4) use the $nE$ scalar Poisson steps. Per step the central second moment and truncated mean bounds are $O(n^{-2})$, (8) holds and the total is again $O(n^{-\eta})$. Under $P$ on $L>T$ the density is at most $(1+1/(T-1))$ times the shifted component weighted by $1/n$, and $L\le (W/n)(1+1/(T-1))$. Under that component $W/n$ has law $F_-$. To avoid even a tiny displacement of the cut use $\psi_{\max(t,a_n)}$ as in (13), then shift with $c=(1+1/(T-1))^{-1}$. This gives (13) with the main term multiplied by $1/n$. The count of configurations is still polynomial for fixed $K$ and $nE\le n^2$. The lower bound selects the shifted component with $F_->a_n$ at the chosen steps, which costs $n^{-k}$, and uses $L\ge W/n$. For the reverse Poisson direction the sum under the absent law of $-\log L$ has upper increments $\le2/n$ for $n\ge2$ and mean and second moment $O(n^{-2})$ per step. This follows from Taylor for $-\log l$ on $l\ge1/2$ and the Lipschitz bound there. The one-sided centered exponential bound still holds with an upper bound only, using $e^x\le1+x+x^2/2$ for $x\le0$. Hence the reverse tail at $r\ell$ is $o(e^{-D\ell^2})$ for every fixed $D$. This completes the proof.


## 6. An exact finite characterization by exhaustive control

For clarity, there is also a way to compute the **exact supremum to arbitrary additive accuracy** at fixed finite parameters, if one is willing to pay an enormous cost. This statement concerns the full class of adaptive bounded record queries defined at the start. It does not assert that a particular smooth objective can implement every decision tree. This is a general finite-experiment construction, included for completeness without claiming novelty for Bellman recursion. For comparison, the anonymous [Adaptive queries beat the conjectured worst case of shuffled DP-SGD](https://doi.org/10.5281/zenodo.24451490) gives a much more efficient one-real-state recursion under the identical-other-records restriction (Prop. 11 in the v2.2 PDF), as well as a last-round solution. Here no such restriction is made.

Use the original $N=bn$ labels without revealing fillers. Take distinct record values for the common labels and the two versions of the target. A null has fixed response zero. This single data pair supports every table of admissible per-label responses in the worst-case problem. Repetitions could only restrict the tables. At each step it suffices to use dimension $d=\min(d_{\rm ambient},N+1)$, dropping the minimum for unrestricted dimension. Indeed all means lie in the span of the at most $N+1$ record vectors, with coordinates chosen measurably by Gram–Schmidt in label order, skipping zeros. One may simulate orthogonal pure noise from independent coins and reconstruct the ambient history for the policy. Conditioning on those coins bounds privacy by the deterministic supremum in reduced dimension. Embedding gives the other inequality.

Choose a finite net of Euclidean radius $\rho$ of the radius-$u$ ball in noise units, including zero. Rounding each coordinate toward zero on a mesh $\rho/\sqrt d$ works. Partition $[-B,B]^d$ into cells of side at most $s$ and include one outside cell, with $B>bu$. For a table $g$ of net vectors write $K_i(C\mid S,g)$ for the Gaussian probability of cell $C$ given batch $S$ under version $i=0,1$ (numerator first). This is a product of normal CDF differences, or one minus the sum of those products. Maintain two unnormalized mass arrays $x_i(U)$ over remaining labeled sets $U$. Start both with mass one on the full set. For cell $C$ update
\[
 x'_i(V)=\sum_{U,S:\ S\subseteq U,\ |S|=b,\ U\setminus S=V}
 x_i(U)\binom{|U|}{b}^{-1} K_i(C\mid S,g).
\]
After a pass move the empty-set masses to the full set for the next. With $j$ releases left, compute
\[
 B_j(x)=\max_g\sum_C B_{j-1}(x'(x,g,C)),\qquad
 B_0(x)=(p-tq)_+,\quad p=\sum_U x_0(U),\quad q=\sum_U x_1(U).
\]
For raw Rényi moments replace the terminal function by $p^\alpha q^{1-\alpha}$ (zero on a jointly null leaf). The recursion is exact for quantized policies by induction, since conditional remaining orders are uniform and decisions may depend on the complete cell path. All maxima are finite and implementable by a table of queries. Multiplying one-epoch optimal raw Rényi moments to the power $E$ is also exact for the supremum by conditional expectation and repeating the optimizing one-pass strategy. This latter argument works without quantization by taking a sequence approaching the supremum. Hockey sticks require the continuation payoff in general.

The quantized value is a lower bound since a policy can quantize internally and the analyst may discard fine outputs. For the other direction, a continuous policy can be simulated from quantized cells by generating a uniform point inside each received cell, and a fixed fallback point outside $[-B,B]^d$ on overflow. Choose the rounded table from this simulated history. The resulting transcript is postprocessing of the cell transcript with independent coins exposed if desired. Fixing every simulation coin in advance gives a deterministic cell policy. Under each dataset the simulated law has total variation error at most
\[
 e=\min\{1,nE[ b\rho/\sqrt{2\pi}+ds/2+2d e^{-(B-bu)^2/2}]\}.
\]
Indeed two unit-variance Gaussians at distance $r$ differ in TV by $2\Phi(r/2)-1\le r/\sqrt{2\pi}$, integrating on the separating half-space. Rounding the mean changes it by at most $b\rho$. Replacing a density on an interval by its average costs in $L^1$ at most $s$ times the integral of the absolute derivative, by pairwise integration of the fundamental theorem of calculus. Apply coordinate averaging successively inside the box, using $L^1$ contraction and $\int|\partial_i f|\le1$ for a standard-covariance normal; converting $L^1$ to TV multiplies the resulting $ds$ bound by $1/2$, giving $ds/2$. Because the fallback point lies outside $[-B,B]^d$, the overflow contribution stays disjoint from the box and adds at most the overflow probability, bounded by $2d e^{-(B-bu)^2/2}$ via the union bound. Sum the conditional TV errors over time by telescoping at common histories, first holding the hidden schedule fixed. Thus add $(1+t)e$ to the computed lower call for an upper bound.

For moments integrate the same **per-policy** comparison up to $T_0>1$. The integrated slack is
\[
 e[\alpha T_0^{\alpha-1}+(\alpha-1)T_0^\alpha].
\]
The remaining tail is at most $\exp(E\alpha(\alpha+1)w^2/2)/T_0$ by bounding it by $E_Q[L^\alpha;L>T_0]$ and revealing the schedule for the order-$\alpha+1$ moment, where $w=u$ or $2u$ as in §3. For each policy the simulator is the same at every threshold, so this integrates against its own moment before taking any supremum. First increase $T_0$, then make $e$ arbitrarily small. For computable inputs the finite recursion itself can be enclosed by interval refinement of normal integrals and finite maxima, with positive probabilities on nonempty cells. This proves effective convergence, without interchanging integration with a pointwise supremum. The exponent in the cost makes this a characterization for small instances, not a practical implementation prescription.

## Edge cases and remaining frontier

* **One batch.** Skip all $m$-denominators. The exact supremum is Gaussian with displacement $\sqrt E\,w$, giving $D_\alpha=E\alpha w^2/2$ and $H(e^\varepsilon)=\Phi(\sqrt E\,w/2-\varepsilon/(\sqrt E\,w))-e^\varepsilon\Phi(-\sqrt E\,w/2-\varepsilon/(\sqrt E\,w))$. At each step a full displacement can simulate any smaller conditional one by an affine Gaussian map. Fixed antipodes (or unit versus null) attain it. For $n=2$ the ordinary mark is unique. All finite arguments with $m$ work. No large-$n$ formula claims small relative error there.
* **Epoch counts.** $E=1$ is included. Zero releases give $D_\alpha=0,H(t)=(1-t)_+$. The moment theorem permits arbitrary $E$. The multiple-jump theorem requires the stated polynomial slack below $n$. Reusing a permutation changes conditional laws. For the replacement scalar example with reuse, average each position over epochs to obtain an equivalent one-shift mixture with $u$ replaced by $\sqrt E\,u$ (the orthogonal residuals are independent pure noise). Revealing positions also changes the problem.
* **Noise.** All fixed positive noise levels are allowed. The estimates are very nonuniform as $\sigma\downarrow0$, and also do not assert joint limits with $\sigma\to\infty$. At fixed finite size the revealed-position Gaussian bound tends to zero divergence as $\sigma\to\infty$. At zero noise the scalar sums can distinguish with certainty, yielding infinite worst RDP for a nonempty shuffled experiment. As noise tends to zero, the same separating sum makes fixed-threshold hockey sticks tend to one. For small $u$, $V_+=u^2+O(u^4)$ and $V_R=4u^2+O(u^4)$. If clipping is zero there is no record effect. For clip radius $C_g$ and absolute noise SD $s_g$ on the sum use $u=C_g/s_g$.
* **Adjacency and schedules.** Zero-out implements add/remove only with a public fixed schedule and a null placeholder. Literal deletion that changes the released length can give $H=1$ already by testing length. Random batch sizes, denominators, last-batch conventions and leaked indices require their own analyses. Poisson here always emits $nE$ noisy sums even for an empty batch. Formula (2) is not a replacement-adjacency Poisson claim.
* **Optimization restrictions.** Linear losses are convex, smooth and globally bounded in gradient, with no minimizer required. If a public strongly convex quadratic regularizer is applied separately, its known gradient can be subtracted from the transcript and the examples persist in that model. A globally strongly convex differentiable loss on all Euclidean space cannot have globally bounded gradients: strong monotonicity gives gradient differences at least the strong-convexity parameter times distance. Clipping a strongly convex per-record gradient, projections, hidden state and final-only release need separate lower bounds.
* **Still open here.** A compact finite extremizer or efficient sharp accountant for heterogeneous adaptive shuffling, the identical-record question at general finite sizes, explicit useful relative errors in (1)–(4), the joint transition to many passes for growing thresholds, and final-iterate contraction bounds matching reshuffling lower bounds are unresolved by this note. A pointwise worst call need not come from one admissible policy for all thresholds.


## Verification record

Run [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-02/astra/verify.py) with Python 3 and assertions enabled. It uses only the standard library, a fixed seed and no network. The synchronous command `python3 -B verify.py` returned **exit 0**. These are floating-point diagnostics and algebra checks, not interval certificates or an independent proof review.

* The marked-swap checks enumerate assignments for $n=2,\ldots,5$ at heterogeneous adaptive histories, test (5), the signed remainder and pointwise allocation budgets, and cover 6,518 cases where a huge mark disappears upon exchange. A two-cell, three-action-per-record restriction of §6 agrees with all 729 one-pass binary decision trees, and its two-pass optimal order-two moment is the square of the one-pass value.
* For $n=2,u=0.8,\varepsilon=0.55$ the reference pair gives one- and two-pass hockey sticks about 0.12606 and 0.23987 by Gaussian quadrature, the latter versus 0.23994 from 50,000 simulated two-epoch SGD runs. The two-pass $D_2$ is about 1.13629. A separate three-epoch log-cosh training simulation marginalizes every hidden permutation at each pass. Two estimators at threshold 1.25 give 0.30326 and 0.30335.
* The suite checks critical tilting against direct quadrature, the one- and two-large-epoch integrals, and exact integer moment recurrences for replacement **on the scalar instance** and the Poisson dominating pair. In particular with $u=0.625$ the exact replacement-example moment excess divided by the prediction is about **1.54** at $n=64,\alpha=5$ and **1.00146** at $n=65536,\alpha=14$. This is a material warning against treating (1) as a finite upper bound.
* Negative controls include reuse of one permutation, revealing positions, multiplying failure probabilities, and reversing the forward example. At $n=2,u=1,t=100$ the latter gives roughly $4.6\cdot10^{-9}$ versus $1.34\cdot10^{-7}$ from the alternative reverse example. The direction matters.
* Hardened checks in `verify.py` center `tilted_logJ` around the exact concave saddle so orders above $\alpha=\ell/(2u^2)$ do not clip or underflow (checked across all three phases of $j_+(c)$ at $\ell=100,400$), and additionally verify the 3D variance ceiling across all three replacement regimes, 2D target-slot log-covariance optimization on hinge and power tests, integrated Eq. (10) via exact $n!$ permutation marginalization at $n=3$, and $n=3$ Bellman control against all $3^7=2,187$ adaptive decision trees.

No test extrapolates the simulation to all adaptive queries. The finite inequalities and the uniformity statements depend on the proofs above.

