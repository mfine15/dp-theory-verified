# Expected error through the heavy-user transition

**Partial result, not a solution of HG-09.** I get a sharp rate for a bounded consensus experiment, and for the limiting two-tier statistical problem with arbitrarily many ordinary users in each fixed dimension. I also get an all-prefix lower bound for arbitrary public profiles. The exponent in the middle regime differs from both the pure-DP exponent and the probability of failing a private stability test. The answer for expected distance differs from that for constant success probability.

I use replacement of one whole user, $0<\varepsilon\le1$, $E=e^\varepsilon$, $\Delta=\delta/(E-1)$, $H=\log(1/\Delta)\ge10$ (infinity for pure DP). All logs are natural. Constants below are absolute unless subscripted. Very large fixed constants in the constructive proof are for clarity. This is an asymptotic result.

## 1. Statements

Put $T=K\varepsilon$. For $T\le2H$ write
$$
 z=T/2,\qquad L=\min(T,H)-z,\qquad F=T-\min(T,H),\qquad z=L+F.
$$
Define
$$
 A_d(T,H)=
 \begin{cases}
 e^{-F-L}\sqrt{1+L}&d=1,\\
 e^{-F-2L/(d+1)}&d\ge2.
 \end{cases}
$$
In particular for $d\ge2$ this is $e^{-T/(d+1)}$ to $H$, then $e^{-[dT-(d-1)H]/(d+1)}$ to $2H$. There is **no unspecified constant in these exponents**.

**Theorem 1 (consensus).** Each of $K$ users supplies a vector in the Euclidean unit ball. Privacy holds on the entire product. Utility is measured on inputs $(v,\ldots,v)$ by worst expected Euclidean distance to $v$.

* For $0\le T\le 2H-10$ the minimax error is $\Theta(A_d(T,H))$, with absolute constants. The upper bound holds to $2H$.
* For finite $H$ and $T\ge 2H+C$ exact recovery is possible. Here and below $C$ may be taken as $31$ for the additive threshold. The gap in the location of the zero-error threshold is $O(1/\varepsilon)$ users, not a constant factor in the number of users. I do **not** locate the last integer.
* The upper construction tolerates all reports within $r>0$ of $v$. Its bound to $2H$ is $C_0(A_d+d r)$ for $d\ge2$, and $C_0(A_1+r[1+\log_+(1/r)])$ for $d=1$. Above the stated exact threshold it is $C_0 d r$ in all dimensions. The construction uses expected polynomially many real arithmetic and elementary random sampling operations (no bit-complexity claim).

For $2H<T<2H+31$, keeping only the first $K'=\lfloor 2H/\varepsilon\rfloor$ users gives consensus error $O(e^{-H})$ by the upper bound above, since $2H-1<K'\varepsilon\le2H$.

**Theorem 2 (statistical implications).** Let $R^*(\mathbf m)$ be minimax expected Euclidean error for the population mean of an arbitrary law on the Euclidean unit ball, independent samples, public positive integer multiplicities in decreasing order. For **every** $K$ including zero with $K\varepsilon\le2H-10$,
$$
 R^*(\mathbf m)\ \ge\
 \frac{c A_d(K\varepsilon,H)}
 {1+\sqrt d\ \min_{I\sqcup J=\{K+1,\ldots,n\}}
       (\sqrt{\sum_I m_i}+\varepsilon\sum_J\sqrt{m_i})}.                 \tag{1}
$$
One can maximize over $K$. In particular no regularity or restriction on the first $K$ multiplicities is used. This is a lower bound, not a proposed matching formula in growing dimension.

For $K\ge1$ users with $m_i\ge M$ and $N\ge0$ further users with $m_i=1$, put
$$
 B=\min(1,N^{-1/2}+1/(\varepsilon N)),\quad B=1\ \text{if }N=0.
$$
For $T\le 2H-10$,
$$
 c_d B A_d\ \le\ R^*(\mathbf m)\ \le\
 C_d\{B A_d + b[1+\mathbf1_{d=1}\log_+(B/b)]\},\qquad
 b=\sqrt{(1+\log(K/A_d))/M}.                                      \tag{2}
$$
Thus the **limiting floor as $M\to\infty$** is determined up to dimension-dependent constants, uniformly in $K,N,\varepsilon,\delta$. The same match holds for finite $M$ once the second term is at most the first. No $\log M$ or $\log(1/A_d)$ loss multiplies the floor. Above $2H+C$ the risk tends to zero, with upper bound $O(d\sqrt{(1+\log(KM))/M})$. For $N=0$ the consensus rate has dimension-free constants in the limit. The model with all $m_i=1$ also has the usual sampling obstruction. Formula (2) makes no optimality claim for its finite-$M$ remainder.

For example, with $d=2$, $T=3H/2$ and $M$ sufficiently large, the error is of order $B e^{-2H/3}$. A pure-DP construction with the same users has floor of order $B e^{-H/2}$, a test with failure of order $e^{H-T}$ also gives $B e^{-H/2}$ if it falls back to the tail, and ignoring the heavy users gives order $B$. Here the improvement over both exponential rates grows unboundedly.

**How the proof works.** Take a small success ball around a random distant target. The original data have to put very little mass there, both because errors cost distance and because many such balls fit. The alternative data have to put very little mass outside. Using both event inequalities along a path relates these two small quantities by a product. In the upper bound, a small amount of density is already available near potential clusters before a majority can be certified. Once a majority exists the mechanism can increase the mass of a centered kernel, then decrease its radius. Approximate DP allows a second, much narrower kernel to acquire mass. The remaining broad mass decays at nearly the full privacy exponent. This last decaying mass times its radius determines the intermediate regime.

## 2. Literature check and scope

I inspected [Problem 35, especially §§2.4–2.5, 3.2 and 5.2](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-open-problems-batch2/prob-35/SOLUTION.md). Its cap $1024\log(16/\delta)/\varepsilon$ and the smaller number dropped in its lower bounds can straddle a very large tier. Its §5.2 grid example is an upper bound. The Gaussian pure-DP statement with truly unbounded location in §2.5 is vacuous for fixed finite uniform error, as explained below.

I searched the web and arXiv on 2026-12-16 for instance optimality, heterogeneous user-level mean estimation, deterministic or identical data, and sharp private selection. Relevant records I could verify include the following.

* [Asi and Duchi](https://arxiv.org/abs/2005.10630) develop local and instance-specific optimality. [Huang, Liang and Yi](https://arxiv.org/abs/2106.00463) study instance-optimal empirical mean estimation. [Durfee](https://arxiv.org/abs/2505.02798) connects piecewise Laplace noise with inverse sensitivity. [Takakura, Nov 2026](https://arxiv.org/abs/2611.25425) studies empirical moments under add-remove pure DP. These benchmark and adjacency choices matter.
* [Cummings, Feldman, McMillan and Talwar](https://arxiv.org/abs/2307.15835) study heterogeneous counts and distributions. [Zhao et al.](https://arxiv.org/abs/2405.13453) give a Huber approach including unbalanced users. [Esfandiari, Mirrokni and Narayanan](https://arxiv.org/abs/2110.11876) establish the few-user scale. [Agarwal et al.](https://arxiv.org/abs/2405.20405) study person-level mean estimation. [Lowy, Nov 2026](https://arxiv.org/abs/2611.28460) treats heavy-tailed user-level estimation and optimization.
* The scalar probability recursion is closely related to [Desfontaines et al., partition selection](https://arxiv.org/abs/2006.03684) and [binary graph colorings](https://arxiv.org/abs/2102.05172). [Boedihardjo, Strohmer and Vershynin](https://arxiv.org/abs/2405.00329) study geometric privacy-utility tradeoffs.

I did not find the rate in §1 in these searches. Index coverage, especially in December, is not a priority guarantee. The proposed contributions here are the multiradius lower bound, the construction that attains the exponents with replacement privacy, and the statistical transfers. No result from those sources is needed in the proofs.

## 3. Lower bound via probabilities at two ends of a path

For an event, along a path of $K$ replacements write its probabilities $p_i$. Both $p_{i+1}+\Delta\le E(p_i+\Delta)$ and $1-p_i+\Delta\le E(1-p_{i+1}+\Delta)$ hold. These inequalities survive averaging over a random path and event chosen before the mechanism coins. If $p_0\le1/4$, then
$$
 1-p_K+\Delta\ \ge\ c_*\min\{1,e^{-T}/(p_0+\Delta)\},\qquad c_*=1/(4e). \tag{3}
$$
Indeed, either $p_K\le1/2$ or at the first crossing $i$ of $1/2$, $E^i(p_0+\Delta)\ge1/2$ and $1-p_{i-1}\ge1/2$. Apply the complement inequality from $i-1$ to $K$. Interpret division by zero as infinity. When $p_K>1/2$ the uncapped product bound $(p_0+\Delta)(1-p_K+\Delta)\ge c_*e^{-T}$ holds.

For consensus take the initial data all zero and the final data all $v$, where $v$ is uniform on the annulus $1/2\le\|v\|\le1$. Use events of output distance at most $\rho$ to $v$, $0<\rho\le1/8$. If the risk is $a$, the initial output has norm at least $3/8$ on the event, and each such output covers at most $2\rho^d$ of the annulus by volume. Thus $p_0\le 6a\rho^d$. At the final end $\int_0^{1/8}(1-p_K(\rho))\,d\rho\le a$ by integrating tail probabilities.

Here is the slightly more general calculation needed later. Suppose
$$
 p_0(\rho)\le 20a\rho^d+\Delta,\qquad
 \int_0^{1/8}(1-p_K(\rho))\,d\rho\le 2a,
$$
and $1-p_K$ is nonincreasing. We prove $a\gtrsim A_d$. Assume $a\le c A_d$ for a sufficiently small absolute $c$ so $p_0\le1/4$.
Set $\rho=e^{-2L/(d+1)}/16$. For $d\ge2$, or $d=1$ with $L\le20$ (absorb $\sqrt{21}$), we have $a\le c' e^{-F}16\rho$. Thus $20 a\rho^d\le 20c'e^{-F-2L}$. If $T\le H$, $F=0$ and $\Delta\le e^{-T}$. Otherwise $\Delta=e^{-F-2L}$ and $2L\ge10$. Hence (3) gives $1-p_K\ge(c_*/3-e^{-10})e^{-F}$, contradicting $1-p_K\le2a/\rho$.

For $d=1,L>20$ integrate (3) over $[e^{-L/2},1/8]$. Since $\Delta\le e^{-z-L}$, the denominator is at most $22e^{-z}\sqrt{1+L}\rho$, and $e^{-z}/(22\sqrt{1+L}\rho)<1$. Integration gives
$$
 2a+\Delta/8\ \ge\ \frac{c_* e^{-z}}{22\sqrt{1+L}}(L/2-\log 8).
$$
This forces the claimed square root. A single packing scale loses it.

### Arbitrary tail users

Fix a partition $I,J$ as in (1). Set $S=\sum_I m_i$, $Q=\sum_J\sqrt{m_i}$ and $R=10^{-3}/(1+\sqrt d(\sqrt S+\varepsilon Q))$. To keep coordinate biases legal, take $v$ uniform in the cube $[-1/\sqrt d,1/\sqrt d]^d$ outside the concentric half-sized cube, further requiring $\|v\|\ge1/4$. The retained volume fraction is bounded below by $1/5$. Indeed the ball of radius $1/4$ occupies at most $(\sqrt{2\pi e}/8)^d$ of the cube by integrating $e^{-d\|x\|^2/2}$ over the unit ball to bound its volume, and for $d=1$ the smaller cube already contains that ball. A ball of radius $\rho/10$ covers at most $5(\sqrt{2\pi e}\rho/20)^d$ of the retained set.

For each $v$ use independent signs divided by $\sqrt d$, with sign means $\sqrt d R v_j$, giving mean $Rv$. Relative to the unbiased law, the likelihood ratio for $m$ samples has second moment $\prod_j(1+d R^2 v_j^2)^m\le e^{m d R^2}$. By Cauchy-Schwarz, total variation is at most $\frac12\sqrt{e^{mdR^2}-1}$, hence at most $\sqrt{md} R$ using the trivial bound one for $mdR^2\ge1$. The joint laws of users $I$ therefore have overlap at least $.999$. In both endpoints draw these users from the normalized pointwise minimum of their two laws. Expectations of nonnegative quantities increase by at most $1/.999$ compared to either law.

Keep $J$ drawn from the alternative at both endpoints. For a fixed output event, changing the distribution of one user by TV $t$ increases its probability $p$ to at most $p+t((E-1)p+\delta)$. Indeed the oscillation of the conditional probability function is at most $(E-1)$ times its minimum plus $\delta$ and the mean dominates the minimum. Thus $p+\Delta$ grows by at most $\exp((E-1)t)$. Over $J$ the product is at most $e^{.002}$, by $E-1\le2\varepsilon$.

Change the first $K$ users from independent null to independent alternative data one at a time. Use events of output distance at most $R\rho/10$ to $Rv$. At the initial endpoint compare $J$ back to null as above and dominate the overlap law by the null. The event forces output norm $\ge R/5$. Average over $v$ using the volume bound. At the final endpoint dominate the overlap law by the alternative. With $a=10\,\mathrm{risk}/R$ these are precisely the two relaxed inequalities above (even the coefficient of $\Delta$ is below $.003$). This proves (1), including $K=0$. For empty tail the deterministic consensus subfamily directly gives the stronger dimension-free assertion. For (2) put all ordinary users in $I$ or all in $J$ and use the better choice.

## 4. Building blocks for the upper bound

We give details because a factor two in a privacy exponent changes the rate. Reports $x_i$ may be arbitrary in the unit ball. Write $a$ for the largest minimum degree of an induced nonempty subgraph of the graph $\|x_i-x_j\|\le2r$, **counting self**. Deleting a replaced vertex from a witness loses at most one degree (singleton case immediate). Consequently $a$ has sensitivity one. Repeatedly remove a minimum-degree vertex and record the greatest such degree. This computes $a$, since at the first removal from any witness all its members are still present. On coherent inputs $a=K$.

When $\varepsilon(a-K/2)\ge1$ let $c_D$ be the weighted average of reports with weights
$$
 \min(1,\varepsilon(\deg_i-K/2)_+).
$$
A witness gives weight one to at least $a$ points. Positive-weight points share a neighbor pairwise, so are within $4r$. For adjacent data where both centers are in use, the two witnesses of size $>K/2+0$ intersect in an unchanged vertex when both have size at least $K/2+1$. Every active point is within $4r$ of this vertex on its side. Centering there, the unchanged weights change by at most $\varepsilon$ each, the replaced terms have combined norm at most $8r$, and the total weight changes by at most $K\varepsilon+1$. Subtract the ratios using denominator at least $K/2$ and centered mean norm at most $4r$. This gives
$$
 \|c_D-c_{D'}\|\le 100\varepsilon r
$$
since $K\varepsilon\ge2$ when in use. No global sensitivity of the center is asserted.

Let $k_{s,p}(y-c)$ be the normalized density proportional to $s^{-d}(1+\|y-c\|/s)^{-pd}$ on $\mathbb R^d$, $p=2,3$. Its log changes by at most $pd\|\Delta c\|/s$ for translation, and $(p-1)d|\Delta\log s|$ for scaling, by differentiating. Its radius divided by $s$ has density proportional to $t^{d-1}(1+t)^{-pd}$. Substituting $u=t/(1+t)$ gives beta parameters $d,(p-1)d$, so the mean radius is $sd/((p-1)d-1)$ when finite (integrate by parts). For $p=2,d=1$ the mean truncated at 2 is $s\log(1+2/s)$. In particular projection to the unit ball costs at most a constant times
$$
 D_d(s)=\min(1,s[1+\mathbf1_{d=1}\log_+(1/s)])
$$
in expected displacement for $p=2$, and $O(\min(1,s))$ for $p=3$. Here the center is in the ball. Projection cannot increase distance to any point in the ball by the elementary nearest-point inequality.

### Two small subprobability densities

Use $\lambda=1/500$, $W=100000$, $P=10^6$. In the main construction $L\ge10d$. For $T<20$ the constant zero estimator suffices up to an absolute factor, and $K=0$ needs no construction. Let $A=A_d$ and
$$
 s_* = 16(e^{-z}/A)^{1/d},\quad
 s_b=s_* e^{-b/d}+P d r(1+F),\quad s_f=P d r.
$$
Start with $r>0$ and write $s_0:=s_b|_{b=0}=s_*+Pdr(1+F)$. For the broad component take $\phi_i=k_{s_0,2}(\cdot-x_i)$ and $b_0(y)=\sup_{\|x\|\le1} k_{s_0,2}(y-x)$, obtained by using distance to the ball. For a density family define $j(y,t)=\#\{i:\phi_i(y)\ge t\}$. Define
$$
 B_0(y)=\lambda\int_0^{b_0(y)}
   \exp[-\max(0,z-\varepsilon j(y,t),\varepsilon a-z-W-5)]\,dt.       \tag{4}
$$
This density changes pointwise by a factor at most $E$, since each entry in the maximum changes by at most $\varepsilon$.

To check mass, $k_{s,2}(0)\operatorname{vol}(B_2^d(1))\le(4/s)^d$ by integrating over radius $s$. If $u(t)$ is the radius of a superlevel ball of this density, $\int\operatorname{vol}(B_2^d(1))u(t)^d\,dt=1$ over $0<t<k_{s,2}(0)$. Replacing $u$ by $1+u$ and using the triangle inequality for the $L^d$ norm gives $\int b_0\le(1+4/s_0)^d$. Thus $e^{-z}\int b_0\le A$ since $(A e^z)^{1/d}\ge 4/3$ when $L\ge10d$ (for $d\ge2$ its log is $(d-1)L/[d(d+1)]$). For $j$ up to $K/2$ convexity bounds the integrand by $e^{-z}+2j/K$, also true beyond. Hence $\int B_0\le3\lambda$.

When $H<T$ use also a fine component with $\phi_i=k_{s_f,3}(\cdot-x_i)$ and its own $j$,
$$
 B_1(y)=\lambda\int_0^\infty
 \min\{\exp(\min(0,\varepsilon j(y,t)-H))-e^{-H},\ e^{\varepsilon a-H}\}\,dt .                \tag{5}
$$
An increase by one in $j$ gives at most $E$ times the old integrand plus $(E-1)e^{-H}=\delta$. The second entry in the minimum changes by a factor at most $E$, so additive excess is needed only for a count increase. Such increases are supported under the incoming report's density, of integral one. Therefore the integrated positive excess over $E B_1'$ is at most $\lambda\delta$ in either direction. Convexity up to $H/\varepsilon$ bounds the bracket by $\varepsilon j/H$ everywhere, so $\int B_1\le\lambda T/H\le2\lambda$. For $H\ge T$ omit (5).

Write $B_D=B_0+B_1$, $Z=\int B_D$. For these coefficients, including the fine-only case $H<T\le2H$, $Z\le.01$, $|Z-Z'|\le.021\varepsilon$ by the two privacy bounds and $H\ge10$. This slack is important.


## 5. Completing the distribution

The rest of the law consists of a fallback atom at zero of mass $u$, a broad kernel $k_{s_b,2}(\cdot-c_D)$ of mass $w$, and a fine kernel $k_{s_f,3}(\cdot-c_D)$ of mass $f$. A zero coefficient requires no center. Use
$$
 x=\varepsilon a-z,\quad t(q)=[(q-2)/W]_0^1,\quad
 g(q)=\tfrac12\exp[-.8\min(2,(q-W-2)_+)-(q-W-4)_+]
$$
where $b$ is the public function of the score specified in step 4 below, and brackets clamp to $[0,1]$. Set
$$
 u=(1-t(x))(1-Z)+t(x)g(x),\qquad m=1-Z-u.
$$
If $H\ge T$, use $w=m,f=0$. Otherwise let
$$
 q=x-L-W-6,\qquad
 g_2(q)=\tfrac12\exp[-.8\min(2,(q-W-2)_+)-(1-.1/(1+F))(q-W-4)_+],
$$
$$
 w=(1-t(q))m+t(q)g_2(q),\qquad f=m-w.                              \tag{6}
$$
In the second transition $u\le e^{-5.6}/2$ whenever $q\ge2$ (indeed $x\ge L+W+8$), so $m>.98$. These are nonnegative masses summing with $Z$ to one. The second activation uses $\varepsilon a=H+W+6+q$ since $H=z+L$ there.

### Privacy details

We check both orientations before projection. All comparisons below concern neighboring reports, including arbitrary outliers.

1. The atom $u$ changes by a factor at most $E$. Up to $x=W+2$ it is at least $.5$ and changes by at most $(.021+1/W)\varepsilon$. Beyond that it is $g$. For an edge crossing the join, interpolate $x,Z$ linearly along the edge. On the first part the log derivative in absolute value is at most $.043\varepsilon$ per unit of interpolation, and on the second at most $\varepsilon$. The same interpolation convention applies to scalar coefficients below.
2. Broad kernel translation costs at most $.001\varepsilon/(1+F)$ in log density whenever both centers are in use. During scale shrinkage, the total translation and scaling cost is at most $\varepsilon$. In fact use translation at the larger scale $s_{\rm big}$ and note that
$$
 d|\log(s_b/s_{b'})|\le \varepsilon(1-Pdr(1+F)/s_{\rm big})
$$
by the derivative bound on the interval. This leaves enough room for $200d\varepsilon r/s_{\rm big}$. Fine translation costs at most $.001\varepsilon$.
3. **Activation at zero.** For the first ramp on an edge meeting $2<x<W+2$, with $x,x'\le W+2$, we have $w=t(x)(.5-Z)$. For the second ramp with $q,q'\le W+2$, $f=t(q)(m-.5)$, where $m-.5\ge.48$ on active sides and $|m-m'|\le.027\varepsilon$ there, also for the adjacent side within one of activation. Indeed $u$ there is at most $e^{-4.6}/2$. In either case the rising mass $v$ obeys
$$
 v\le(1+.06\varepsilon)v'+\varepsilon/W .
$$
The corresponding kernel has constant scale and translation cost at most $.001\varepsilon$. Even if $v'=0$, the possible positive excess of the newly weighted kernel over $E$ times its neighbor is at most $(\varepsilon/W)$ times the current kernel.
   
   This excess is paid **pointwise** by a common part of (4) or (5). In the first ramp the witness on either side has at least $K/2$ points, each within $4r$ of the active center on its own side. For the other side relative to the current center use an unchanged witness intersection vertex and distance $8r$ (on a crossing from zero, the other score is still at least $z+1$ in privacy units). At every $y$, all these reports have densities at least half the current kernel by the translation estimate. On the vertical interval from zero to half the current density both integrands in (4) equal one, since $x,x'\le W+2$. Similarly in the second ramp both counts on this interval are at least $H/\varepsilon$, and both brackets in (5) equal $1-e^{-H}$. Thus the common subdensity is at least $\lambda/3$ times the current kernel. Its slack $(E-1)\lambda/3$ exceeds $\varepsilon/W$. Removing this common interval from the seed comparison leaves the same pointwise multiplicative bound on the remaining part of (4), and at most the original integrated additive excess on the remaining part of (5). No conditioning on passing a private test is used.
4. **Scale schedule and remaining edges.** On the score lattice $x=\varepsilon a-z$, start $b=0$ at the lowest score. Give a step $x\to x+\varepsilon$ a nonzero increment only if $x\ge W+6$ and $x+\varepsilon\le L$. There set
$$
 D(x)=.25(e^{-(x-W-5)/2}+e^{x+\varepsilon-L}),\qquad
 b(x+\varepsilon)-b(x)=\varepsilon(1-D(x)).
$$
   In particular at unanimity $L-W-20\le b\le L$, by summing the two geometric series ($\varepsilon/(1-e^{-\varepsilon/2})\le3$). The scale has stopped changing well before the second activation.

   Here is a check of the budget on each such step. Put $v=x-W-5\ge1$. In (4) the $j=0$ floor $e^{-z}$ is constant. The excess above this floor is at most $e^{-v}\varepsilon j/(z-v)$ by the chord bound up to the cap, where $z-v\ge W+5$. For a change of $v$ alone, the integrand can vary only where $\varepsilon j\ge z-v-\varepsilon$ and there by at most $\varepsilon e^{-v}$. The volume of this region is at most $2z/(z-v-\varepsilon)$ by integrating $j$. For a change of $j$ alone the absolute difference is at most $\varepsilon e^{-v}$ on the union of the two changed report subgraphs of volume at most two. Therefore
$$
 |\Delta Z_0|\le \lambda\varepsilon e^{-v}(2+2z/(z-v-\varepsilon))
 \le .012\varepsilon e^{-v/2}.
$$
   In (5), if present, the cap and chord up to $j=a$ give mass at most $\lambda (K/a)e^{x-L}$ (for $j\le a$ use convexity of $e^{\varepsilon j-H}-e^{-H}$). At both endpoints $a\ge K/2$. Since $H\ge L$ and $x\ge W+6$ on this step, $e^{-H}\le e^{-L}\le e^{-W-6}e^{x+\varepsilon-L}$. Thus the privacy inequality, $E-1\le 2\varepsilon$ and $\delta\le2\varepsilon e^{-H}$ give
$$
 |\Delta Z_1|\le 2\lambda(E-1)e^{x+\varepsilon-L}+\lambda\delta
 \le \lambda(4+2e^{-W-6})\varepsilon e^{x+\varepsilon-L}
 \le .009\varepsilon e^{x+\varepsilon-L}.
$$
   The atom varies by at most $.04\varepsilon e^{-v}$ from its formula. Thus $|\log m-\log m'|\le D(x)\varepsilon$, as $m\ge.49$. Here $w=m$. The kernel scaling bound in step 2 now has $\varepsilon(1-D(x))$ instead of $\varepsilon$, and translation at the larger scale fits in the unused fraction from the additive $Pdr(1+F)$ since $1-D\ge.5$. This proves the product comparison. When scores agree the same bounds on the coefficients hold even though the centers and $Z$ may differ.

   On edges without scale change, after the first ramp and before the second, $m\ge.49$ and its log derivative in the linear interpolation convention is bounded by $(.021+.4)\varepsilon/.49<.86\varepsilon$. In the second ramp $w$ interpolates between $m$ and $.5$, with absolute derivative at most $.028\varepsilon$ and value at least $.5$. After it $w=g_2$ leaves at least $.1\varepsilon/(1+F)$ for translation. The fine mass after the second ramp is at least $.48$ with absolute derivative at most $(.027+.4)\varepsilon$. A ramp ending inside an edge causes no issue. Within one unit of the end on the ramp side the rising mass is at least $.47$ and absolute derivative at most $.028\varepsilon$, so the same strict log bounds apply on both pieces. This covers the edges omitted by the activation calculation. Edges where a coefficient vanishes at both ends need no kernel comparison.

Combining positive excesses proves $(\varepsilon,\delta)$-DP since the only additive cost here is $\lambda\delta$. All masses refer to a single draw. We have not composed a release of $a$ with a conditional release.

### Utility

At $a=K$ the uniform floor in (4) has mass $\le\lambda A$. The chord bound alone for the rest gives a factor $2z/(z-v)$ times $e^{-v}$ with $v=(z-W-5)_+$. To remove the polynomial factor **on coherent inputs**, use that the part with $j>0$ lies under $\max_i\phi_i$, whose integral is at most two since all centers are within $r$ of $v$ and $2dr/s_0\le.001$. The same observation for (5) dominates it by a constant times the fine density centered at the true vector. The fallback mass is $O(e^{-z})$, with constants including $e^{W+5}$. Both $e^{-z}\le A$ and $w\le C_0 e^{-F}$ hold, the latter by (6) at $q=F-W-6$ when applicable. The center is within $r$ of the truth.

For $d\ge2$,
$$
 e^{-F}s_*e^{-L/d}=16A.
$$
For $d=1$ the left hand side equals $16 A/(1+L)$ and the extra log in $D_1(s_*e^{-L})$ is $O(1+L)$. Use $b\ge L-W-20$ and $(1+F)e^{-F}\le1$ to get the robust bounds of Theorem 1 (split the two scale summands using monotonicity and $D_d(2s)\le2D_d(s)$). The fine kernel has a finite mean in every dimension.

### Short remaining interval and exact release

For $L<10d$ and $T\le H$, $A$ is bounded below by an absolute constant, so output zero. For $L<10d$ and $H<T\le2H$, use only (5), the atom and the fine kernel. Set $x=\varepsilon a-H$ and
$$
 u=(1-t(x))(1-Z)+t(x)g(x),\qquad f=1-Z-u .
$$
Here $H\ge T/2$. The first-ramp proof with (5) paying for activation gives privacy directly, with constant fine scale. At coherence $u=O(e^{-F})=O(A)$ and (5) is concentrated as before. This completes the upper bound through $2H$.

For $T\ge 2H+31$ the following faster activation gives a much smaller additive threshold. Use just $K'=\lceil(2H+30)/\varepsilon\rceil$ reports and recompute the graph. Use only (5) with $H$ unchanged but **local coefficient $\lambda=.008$**. Then $K'\varepsilon/H\le5.1$, $Z\le.0408$, and $|Z-Z'|\le.083\varepsilon$ by (5). Use the same fine scale. Put $x=\varepsilon(a-K'/2)$, $x_0=2+2\log101$, and
$$
 t_*(x)=\min(1,.01(e^{(x-2)_+/2}-1)),\quad
 h_*=(x-x_0)_+,\quad
 g_*=\tfrac12\exp[-.6\min(2,h_*)-(h_*-2)_+].
$$
Set
$$
 u=(1-t_*)(1-Z)+t_*[(1+\Delta/2)g_*-\Delta/4]_+,\qquad f=1-Z-u.
$$
Before $x_0$ the bracket equals $.5$, and afterwards $t_*=1$. Along a linearly interpolated edge the atom has $|(\log(u+\Delta/4))'|\le\varepsilon$, since before $x_0$ its absolute derivative is at most $(.083+.505/2)\varepsilon$ and $u\ge.5$, and after that the shifted value is a clipped exponential. This spends $\delta/4$ on the atom.

Before $x_0$, $f=t_*(.5-Z)$ satisfies $|f'|\le\varepsilon(.69 f+.0025)$ by $|t_*'|\le\varepsilon(.5t_*+.005)$. After $x_0$, $f\ge.459$ and $|f'|\le(.083+.301)\varepsilon$. Thus throughout, $|f'|\le\varepsilon(.9 f+.0025)$. If $f>0$ then $x>2$ and $x'\ge x-\varepsilon>1$. In particular, on an activation edge with endpoint masses $f'=0<f$, the center $c_{D'}$ is still well-defined as a reference for the comparison, even though no kernel is sampled there. Interpolate the log kernel linearly between the two endpoint log densities at each $y$. Its derivative has magnitude at most $.001\varepsilon$. The product of mass and kernel thus has derivative bounded above by $\varepsilon$ times itself plus $.0025\varepsilon$ times the larger endpoint kernel. Integrating with the factor $e^{-\varepsilon t}$ over interpolation time $0\le t\le1$ bounds the excess by $.0025(E-1)$ times that larger density. The common-layer proof in step 3 applies at every such edge since both witnesses exceed $H/\varepsilon$ and the new (5) gives at least $.008(1-e^{-H})/2$ times the larger endpoint kernel in common. This covers the excess. Total additive cost is at most $(.008+1/4)\delta$. At coherence $x\ge H+15$, so $(1+\Delta/2)g_*<\Delta/4$ and the atom vanishes.

For exact consensus ($r=0$) take $r\downarrow0$ with reports held fixed. The graph eventually becomes equality classes and the center, when used, is the unique strict majority value. The broad term has a positive limiting scale. The fine kernels converge to atoms, and the layer integral (5) converges weakly to the sum over distinct reports of atoms weighted by $\lambda$ times its bracket evaluated at the class size. Indeed the integral on overlaps of distinct centers is bounded by a fixed finite sum of pairwise minimum-density integrals, tending to zero by disjoint fixed neighborhoods and vanishing tails. For (4) convergence follows by integration of its finite layers, dominated by an integrable envelope since scales stay in a compact positive interval. Thus the limits define a measurable mechanism (equality classes are measurable). Privacy passes to the limit by first testing bounded continuous functions in $[0,1]$, then approximating closed sets by continuous distance cutoffs and using inner regularity of finite Borel measures in Euclidean space. Equivalently for the fine-only algorithm one may work with counting measure on the finite union of the two sets of reports. At consensus above the threshold all mass is on the true value.

### Sampling without evaluating $Z$

Let $p_m(y,t)$ denote the integrand of branch $m$ in (4) or (5), including $\lambda$ and extended by zero outside its domain. For (4) use the unnormalized proposal $q_0(y,t)=\lambda(e^{-z}\mathbf1_{0<t<b_0(y)}+2j/K)$, and for (5) use $q_1(y,t)=\lambda\varepsilon j/H$ (with the applicable $\lambda$). Each count $j$ uses its own kernel scale. Write $Q_m=\iint q_m(y,t)\,dy\,dt$, setting $Q_m=0$ for an omitted branch. Then $Q=Q_0+Q_1$ is at most $.01$ except for the faster exact-release branch, where the bound is $.0408$. For $Q>0$ sample a **disjoint mixture** on $(m,y,t)$. Choose $m\in\{0,1\}$ with probability $Q_m/Q$, draw $(y,t)$ from $q_m/Q_m$, and set
$$
 \widehat Z=Q\,\frac{p_m(y,t)}{q_m(y,t)}.
$$
Since $p_m\le q_m$, we have $0\le\widehat Z\le Q$, and for any measurable $S$,
$\mathbb E[\widehat Z\mathbf1_{\{y\in S\}}]=\sum_m\int_S\int p_m(y,t)\,dt\,dy=\int_S B_D(y)\,dy$. Use probability $\widehat Z$ to return that $y$, and use the remaining **unconditional** probabilities $u,w,f$ evaluated at $\widehat Z$ to sample the other components. The formulas are affine in $Z$ on the corresponding proposal interval for fixed scores. Taking expectations gives exactly the desired law. An empty proposal needs no seed. At $r=0$ the fine proposals are instead atoms with weights proportional to class sizes.

The $j$ proposals choose a uniform report, draw its kernel and then a uniform height below that density. For the $b_0$ proposal draw $y$ proportionally to $b_0$, then take $t$ uniform on $(0,b_0(y))$. Inside the unit ball the density is constant, so use a uniform direction and independent radius $R=U^{1/d}$ with $U$ uniform on $(0,1)$. Outside, with radial excess $v>0$ the radial law is proportional to $(1+v)^{d-1}(1+v/s_0)^{-2d}$. Expand the first factor by the binomial theorem. Each term $v^i$ integrates to $s_0^{i+1} i!(2d-i-2)!/(2d-1)!$ by the same beta integral. This gives both normalization and a positive finite mixture sampler. Integer beta draws use order statistics of independent uniforms (count points below the proposed quantile), directions use normalized standard Gaussians by rotation invariance. This and the graph algorithm take polynomial work in $K,d$ under the stated real arithmetic convention.


## 6. Replacing the public radius by an ordinary-user estimate

Here is a transfer that avoids paying a growing tail confidence factor on the error floor. Constants in this section may depend on $d$.

If $B=1$ use anchor $h=0$. Otherwise use the ordinary sample mean plus independent coordinate Laplace noise of scale $2\sqrt d/(\varepsilon N)$ and project onto the unit ball. The joint density ratio is at most $E$ by the $\ell_1$ sensitivity $2\sqrt d/N$. Put $U=\|\mu-h\|/B$. All fixed moments of $U$ are bounded by constants depending only on the moment and $d$. Indeed for a bounded scalar $Y\in[-1,1]$ the second derivative of $\log\mathbb E e^{tY}$ is a tilted variance at most one. Integrating twice and applying the exponential Markov inequality gives coordinate mean tails $2e^{-Ns^2/2}$ at distance $s$. Union bound and integration of these tails and the Laplace tails prove the assertion. Conditional on $h$, use only heavy users in the remaining private mechanism. Replacement of an ordinary user affects only the anchor distribution, followed by postprocessing with fixed heavy data. Replacement of a heavy user is private conditional on every anchor. Thus there is no split of $\varepsilon$.

Set $A=A_d$ and $b$ as in (2). If $b\ge c_d B$ for a sufficiently small fixed $c_d$, returning $h$ suffices. Otherwise map the first $M$ samples' mean of each heavy user to
$$
 x_i=\Phi((\bar X_i-h)/B),\qquad \Phi(v)=(1-(1+\|v\|)^{-2})v/\|v\|
$$
with value zero at zero. This radial map is 2-Lipschitz by its radial and tangential derivatives. Set $y_*=\Phi((\mu-h)/B)$, $\eta=1-\|y_*\|=(1+U)^{-2}$. Since $A_1(T,H)=e^{-z}\sqrt{1+L}\le e^{-L}\sqrt{1+L}\le1$ and $A_d\le1$ also for $d\ge2$, $\log(K/A_d)\ge0$ for $K\ge1$. The same coordinate tail argument gives, for some constant $C_d$, probability at least $1-A^2$ that all reports are within $r=C_d b/B$ of $y_*$. This holds conditional on the anchor, and we can arrange $r<1/10$ by the initial branch. Use the robust consensus algorithm **before projecting its output**. Decode raw output $y$ by
$$
 G_A(y)=
 \begin{cases}
 \min(A^{-1},4/\sqrt r,(1-\|y\|)^{-1/2}-1)\,y/\|y\|&0<\|y\|<1,\\
 0&\text{otherwise}.
 \end{cases}
$$
Return the projection of $h+B G_A(y)$ to the unit ball. On the failure event the conditional expected contribution is at most $B A^2(U+1/A)$. The $A^{-1}$ cap alone introduces at the target an error at most $B(U-1/A)_+\le BA U^2$.

We justify the good-event calculation explicitly. If $r>\eta/4$, the $4/\sqrt r$ cap controls the error near the singular boundary. In this case $1+U>1/(2\sqrt r)$, and the total decoded error divided by $B$ is at most $U+4/\sqrt r\le C r(1+U)^3$. If $r\le\eta/4$ the $4/\sqrt r$ cap does not affect the target. On the ball of radius $\eta/2$ about $y_*$ the capped decoder is $O(\eta^{-3/2})$-Lipschitz by differentiation and projection. There the expected error relative to the decoded target is bounded by the previous truncated-displacement calculation times $O(\eta^{-3/2})$, because projection leaves that entire neighborhood unchanged. Equivalently $\min(2,\|y-y_*\|)$ obeys the same kernel bounds before projection.

Outside this neighborhood the norm of the decoder is bounded by the integrable function $\mathbf1_{\|y\|<1}(1-\|y\|)^{-1/2}$, whose integral is finite by polar coordinates. Any kernel centered within $r$ of $y_*$ has there density at most $C_d\eta^{-3d}\min(s,1)$, by the explicit power law and distance at least $\eta/4$. The probability of the outside region is bounded by $C\eta^{-1}$ times the expected truncated displacement. The same density bound applies up to constants to the parts of (4) and (5) with $j>0$, using their domination by the centered kernels on coherence and the factor $O(e^{-z})$ in (4). For the floor of (4), inside the unit ball its density is at most $C_d e^{-z}s_0^{-d}\le C_d A$ and its total mass is at most $\lambda A$. The zero atom costs at most $U$ times its probability. Combining these bounds, the conditional good-event contribution divided by $B$ is at most
$$
 C_d (1+U)^{6d+4}
 \{A+r[1+\mathbf1_{d=1}\log_+(1/r)]\}.
$$
This includes the constant-output and fine-only branches by their bounds in §5. Taking moments gives (2). With no anchor needed one can simply use the robust consensus algorithm on the original reports. For the post-threshold assertion take $r=C\sqrt{(1+\log(KM))/M}$ in the original coordinates. To see the dimension-free concentration used here, the expected norm of the mean error is at most $1/\sqrt M$ by the second moment. Reveal samples successively in the conditional expectation of that norm. Each martingale increment has conditional range length at most $2/M$ by coupling the remaining samples. The same tilted-variance bound as above, conditionally and rescaled, gives upper tail $e^{-Ms^2/2}$ above the expectation. Union bound over $K$ and projection bound the failure contribution by $O(1/M)$.

**Another all-profile bound.** For any nonempty prefix with $T\le2H$, (2)'s upper bound holds with $M=m_{(K)}$ and the following substitution for arbitrary remaining users:
$$
 B=\min\left(1,\min_{w\ge0,\ \sum_{i>K}w_i=1}
 \left[\sqrt{\sum_{i>K}w_i^2/m_i}+\max_{i>K}w_i/\varepsilon\right]\right),
$$
with $B=1$ for an empty tail. Indeed the weighted sum of user means has coordinate moment generating function after centering bounded by $\exp(t^2\sum w_i^2/m_i/2)$ by independence and the scalar variance calculation above. Its $\ell_1$ replacement sensitivity is at most $2\sqrt d\max w_i$. Independent Laplace coordinates of scale $2\sqrt d\max w_i/\varepsilon$ therefore give all the required anchor moments. Nothing else in the transfer changes. The best prefix and weights are public choices. This upper bound can miss the gain from several informative tiers because the tail estimate pays for replacing the full range of each user mean.

## 7. Edge cases, limitations and checks

* **Unbounded range.** With pure DP and finite $n$, any fixed database's law dominates $e^{-n\varepsilon}$ times every other output law. Infinitely many disjoint fixed-radius success balls with uniformly positive success are impossible, including after averaging over Gaussian samples. For approximate DP on unbounded location, uniform finite expected loss is impossible whenever starting from zero probability and iterating $p\mapsto\min(Ep+\delta,1-(1-p-\delta)/E,1)$ for $n$ steps gives less than one. Indeed arbitrarily distant growing disjoint balls can have initial probability tending to zero, while a uniform mean-loss bound forces success tending to one. The recursion follows from both event inequalities and is continuous. The consensus exact-release branch uses equality or distances only and can return an unprojected majority value on exact unbounded consensus. These statements do not establish finite expected error on noisy unbounded inputs.
* **Sensitivity.** The count in (4) or (5) can move both up and down on different pieces of the same neighboring pair. Dividing $e^{\varepsilon j}$ by its data-dependent integral without adjustment is unsafe. For example counts $(3,0)$ and $(2,1)$ at $\varepsilon=1$ give second-label probabilities in ratio $(e^3+1)/(e+1)>e$. The center itself need not have finite global sensitivity on unrestricted inputs. Activation, the score cap in (5), and control of the varying coefficient during scale shrinkage are part of the proof.
* **Dimensions and end points.** Dimension one needs the integral over radii. Pure privacy uses $F=0,L=T/2$ with no (5). The case $T=H$ uses the pure branch. If $T$ approaches $2H$ within an additive constant the positive lower bound need not persist. The construction deliberately uses loose additive constants, and can be numerically unhelpful at practical privacy levels. All clocks in the proof refer to the public number of selected users and the private score used internally. No private multiplicity inference is proved.
* **Open.** I have not matched (1) for general multilevel tails, removed the dimension loss in the statistical transfer, determined the final additive transition window, or matched the statistical remainder when $M$ is moderate. I do not have a unified exact local benchmark for general linear queries, covariance, or optimization. In particular comparisons with an empirical instance optimum should not identify it with minimax expected loss on the consensus subset.
* **Verification.** [verify.py](./verify.py) checks finite cases and scalar envelopes including multidimensional center sensitivity, the disjoint sampler, continuous one-dimensional quadrature across activation and exact-release transitions, and negative controls. The synchronous run of `python3 -B verify.py` exited 0, including 33,264 graph edges and 16,074 pairs of full discrete output laws. Numerical checks do not prove continuous DP. Constants so large that endpoint probabilities would underflow are handled using local coordinates, symbolic cancellations or logs.

