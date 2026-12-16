# Hostile referee report on HG 08, Astra

**16 December 2026 · BREAKTHROUGH CONFIRMED (ACCEPT)** for the stated Part B theorem.

I found no counterexample or missing rate factor in the fixed-$p$ proof, including for rectangular real Schatten balls. The two hardest steps survive independently. The biased oracle only needs to support comparisons on the lifted feasible set. The population lower bound counts each independently generated prototype exactly once in the score and charges its actual multiplicity to privacy. Interchanging either pair of roles would invalidate the proof.

**Qualification for any announcement.** The model in [lines 7–33](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-08/astra/SOLUTION.md#1-statement) is fixed public $n$, replacement privacy, $0<\varepsilon\le1$, $0<\delta\le1/(400n)$, expected excess, and information-theoretic algorithms. The matching assertion uses in addition $\delta\le n^{-1-\eta}$, fixed $\eta>0$. It is asymptotically valid under that latter condition alone. Part A remains open. Its empirical logarithm has prior art. No proof of computational efficiency, uniform constants for growing $p$, or absolute priority follows from this review.

## 1. What closed relative to Problem 28

Use $E=n\varepsilon$, $D=mb$, $q=p/(p-1)$, with $(m,b)=(d,1)$ for vectors and $m\le b$ for matrices after transposition. Let $H=\min(D,\log(1/\delta))$. In the matching regime the privacy cost, normalized by $LR$, is

\[
 \begin{cases}
 1 & E\le\sqrt{DH},\\
 (DH/E^2)^{1/p} & \sqrt{DH}\le E\le E_0,\\
 \min\{m^{1/q}\sqrt{bH},D^{1/q}H^{1/p}\}/E & E\ge E_0,
 \end{cases}
 \quad E_0=D\min\{1,\sqrt{H/b}\}.
\]

Add $\min(m^{1/2-1/p}/\sqrt n,n^{-1/p})$ for SCO only, then cap at one. The ratio of the first linear numerator to the second is $(H/b)^{1/2-1/p}$. Equating each to the middle branch gives the advertised two possible crossovers. In particular $E_0=d$ for vectors, and $E_0=\sqrt{bH}$ for a single matrix row. The middle interval can collapse. At $H=D$ the pure cost $D/E$ wins after capping. At $p=2$ all three uncapped expressions coincide. The replacement of $H$ in the lower bound by $H_-=\min(D,\log(1/(n\delta)))$ costs at most $(1+1/\eta)^{1/2}$ here. It can cost a diverging factor near $\delta=1/(400n)$.

I compared the audited [Problem 28](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-open-problems-batch2/prob-28/SOLUTION.md) at Table 2, Proposition 5.3, Theorem 4, Proposition 4.1, Theorem 5 and Corollary 6.2. Its linear lower construction already uses sparse rows and spectral control. Its general-loss upper proof pays a dual norm error on each noisy batch gradient, leading to powers $1/(3p)$ for SCO and $1/(2p)$ for ERM up to logs. Its vector low-dimensional Gibbs logarithm $1/p$ is already present. The advances here are the general-loss exponent $1/p$ without extra polylogs, the matching small-$\delta$ lower logarithms, and the two competing rectangular linear terms. This result leaves the $p<2$ questions alone.

## 2. Upper bound attacks

### Geometry, convex lift and bias (lines 46–119)

* The substochastic change-of-basis proof is valid for two independent singular frames. For (1), the sum of the two left Gram matrices is $(X^*X+Y^*Y)/2$. Trace superadditivity followed by trace convexity has the correct direction. Restriction to the support of $A+B$ legitimizes the inverse. The argument never assumes operator convexity of large powers.
* For even $v=2\lceil p\rceil$, differentiating the trace polynomial gives $v(v-1)$ terms. In the eigenbasis the endpoint weighted means sum against $h_{ij}^2=h_{ji}^2$ to the same trace bound. The factor $1/v$ from differentiating the outer half squared norm leaves $v-1$. The dilation's norm factors cancel. At zero integrate across the point by continuity. Conjugacy with $r=v/(v-1)$ gives the required $1/(v-1)$ curvature in $r$. The Gaussian moment bound uses scalar moments for vectors and an operator-norm net with $m+b\le2b$ for matrices. Using the latter for vectors with $b=1$ would fail.
* The sorted partition proves **existence** of a lift. Subsequent iterates need no common support, disjoint rows or simultaneous diagonalization. Each block contains at most $k_i$ singular values in the witness and the first omitted magnitude is at most $(\lfloor k_i\rfloor+1)^{-1/p}$. Even a short final step respects the factor two. The actual constraints are convex. Counting the final level separately gives $W\le1+(1-2^{-1/4})^{-1}<8$.
* For a feasible difference, interpolation in each tail block cancels the entire power of $k_i$ between the box and the $r$ radius. The sum costs at most $4(1+z/\log 2)e^{rz/(8p)}$ for $z=\log(m/h)/p$. Since $r\le p$, this is at most $32e^z$. Raising to $p$ gives (3), with $B^r$, exactly what the second-moment argument later needs.
* **Unbiasedness is false.** A unit spike clipped at $t<1$ loses $1-t$. For a nonsmooth example take $f(x)=|\langle g,x\rangle-c|$ at a point with positive residual. Its supporting gradient is $g$. Take $g$ a coordinate spike or rank-one dyad. This also defeats any argument demanding uniformly small full dual error. The paper instead uses the original supporting plane at $\sum_i x_i$. That single subgradient must be selected per record from that record and the common transcript, before forming all its blocks. A bounded support exists by the indicated extension even at the boundary, where arbitrary relative subgradients may be unbounded.

Write $C_t$ for magnitude or singular-value clipping. For $\|g\|_q\le1$ one has
\[
 \|C_tg\|_2^2\le t^{2-q},\qquad \|g-C_tg\|_1\le t^{1-q}.
\]
Both follow termwise by comparison with the $q$-power. Here the matrix 1-norm means nuclear norm. Against $x_i-y_i$ the second bound costs at most $4k_i^{-1/p}t_i^{1-q}$. For $t_i<1$ this equals $4a\,2^{-2j/p}(k_i/m)^{1/p}$. The first block never loses anything. Summing proves (4) even for a comparator depending on the entire batch. Thus for **any** convex loss the original loss difference is bounded above by the clipped linear comparison plus (4). No separability, gradient unbiasedness, or potential for the clipped field is needed.

### Worst-case privacy (lines 100–111)

At a fixed transcript the iterate, center and all unaffected record evaluations agree. The joint squared distance of the means in noise units is at most
\[
 \sum_i \frac{4t_i^{2-q}}{N_j^2\sigma_i^2}
 =\frac{\varepsilon^2}{4TH}.
\]
This uses a triangle inequality between unrelated clipped arrays. Rotation of singular vectors or tied singular values creates no extra sensitivity. The factor two for replacement is essential. For a conditional distance $s_t$, the privacy loss under the first law has conditional log MGF $(\lambda+\lambda^2)s_t^2/2$. Iterating conditional expectations gives the deterministic total variance budget $V=\varepsilon^2/(4H)$. The upper tail at $V/2+\sqrt{2VH}<\varepsilon$ is at most $e^{-H}$. Here $H$ is the uncapped logarithm, since this branch requires $H<D$. Reverse the pair for the other direction. Later disjoint batches are a common randomized postprocessing kernel with their records fixed. No phase budget is missing. The analysis-only exact $y_j$ must never be passed to the next phase.

**Add/remove is a real scope boundary.** With fixed public capacity and an empty slot represented by zero loss, a single change is a replacement. For unordered datasets one can randomly permute padded records, coupling a neighboring pair by the same permutation after aligning common records. Do not silently recompute $n$, phase assignments, or branch choices after an insertion. For example, in one-dimensional pure-branch ERM the transition from deterministic zero to a continuous Gibbs draw as size grows gives an event $\{0\}$ with probabilities one and zero. This defeats the naive size-dependent extension. The submitted fixed-size theorem is unaffected.

### Optimization and localization (lines 121–179)

I checked the following possible losses of a dimension, phase, or $p$ factor.

1. Dropping the extra head term when upper bounding $B_*^2$ is safe. The signal sum is at most $8m^2$ and $Ta^2/p\ge m^2$. With $t_i^{1-q/2}\le(2^jh/k_i)^{1-2/p}$ the noise term simplifies to
   \[
   R_i m^{1/v}t_i^{1-q/2}/h
   \le 2^{j(1-2/p)}a(k_i/m)^{1/p-1/v}.
   \]
   After squaring there are two factors of $w_i^{-1}$, one from the dual bound and one from calibration. The exponent left is at least $1/(2p)$. Its geometric sum is bounded independently of $p$. The batch cost is at most $4^{j+2}$, the threshold contributes at most $4^j$, and the Gaussian moment uses one of the two powers of $p$ in $E^2$. This gives (5).
2. The normalized linear term changes by $2(g_t-\bar g_{t-1})/(t+1)$. Two constrained growth bounds give the stated step inequality, including $t=1$ when $x_1=c$. Be-the-leader on the realized sequence works with adaptive gradients. Comparing $\ell_t(x_t)$ to $\ell_t(x_{t+1})$ cancels the penalty by optimality at $x_t$. Jensen bounds the expected squared dual difference by $4V_j$. The normalized cost is at most $16V_j/(\lambda_j T)=O(a16^{-j})$. Conditional on the batch, center and earlier noises, $x_t-y_j$ is fixed. Only the added Gaussian has to be centered. Convex averaging, (4) and growth give both parts of (6). The initial ERM comparison pays at most $a(9+9^{r/2})$.
3. For neighboring exact minimizers the two midpoint deficits each count twice. The head contributes $A_jd_0^2$ in total, the tail $2^{2-p}C_jd_1^p$. All unchanged losses cancel, leaving at most $2(d_0+d_1)/N_j$. Taking the larger distance gives precisely the first bound of (7). For the second, $h^{1-2/p}/(na)\le a$, and $C_j=4^j32^{-p}/(a^{p-1}h)$. Hence the tail costs $O(a\,2^{-j/(p-1)})$ with a numerical constant. There is no exponential-in-$p$ residue.
4. Conditional on the past, $y_{j-1}$ is independent of the fresh data, even though it and the center are correlated. The independent-replacement identity applies to $y_j$. Telescoping the **exact** solutions charges $Q_j(y_{j-1})$. From (6) the first part sums like $256Cpa\sum_{i\ge0}2^{-2i/p}=O(p^2a)$. The other uses (3), concavity of $t^{r/2}$, and ratio $4/256^{r/2}\le1/4$. The $32^p$ cancels. Omitting the bias decay in (6) would leave a spurious $\log n$.
5. The last batch can have one record. Since $2^J>n/4$, its squared tracking error is $O(pn^{-8})$. Dividing the final tail cost by $a$ leaves $32h^{1/p}(Cp n^{-8})^{r/(2p)}=O(\sqrt p)$. The head also fits since $h\le n$ and $a\ge h^{-1/p}$. If $a\ge1$ the fallback is legitimate because $p^{2/p}$ is bounded. None of these steps uses $n\ge m$.

### Gibbs branches and the previous bias failure (lines 181–213)

The midpoint integration proof gives (8) with the factor $2\kappa$ in the conjugate. Specifically the two $-C/2$ tilts cost $C$ in their log product, and Jensen handles the negative tilt. With $s'=s/(s-1)$ and the half-difference of losses the exact coefficient multiplying $\alpha^{s'} kR_s^{s'}/(n^{s'}B_s^{s'-1})$ is $2^{s'+1}/(s's^{s'-1})\le8$. Substitution uses $B_s^{s'}=D H^{s'-1}R_s^{s'}/E^{s'}$. At $\alpha=1+2H/\varepsilon$, the log moment is at most $72H/1000$. The tail uses **$\alpha-1$** under the first law. For pure privacy the oscillation at most $4/n$ suffices.

Contracting toward the minimum gives $Z(k)\ge t^D Z(kt)$ with equality at one, so the left derivative has the sign required for $\mathbb E[V-\min V]\le D/k$. The KL variational inequality against (8) gives $2\kappa W^l\le\mathrm{KL}$, and the symmetrized KL is at most $2kW/n$. Thus $W\le2^{l/(l-1)}N\le4N$. This is dimension-free in the chosen metric.

The [Round 1 failure](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-open-problems-batch2/prob-28/REVISION_NOTES.md) would reappear if the statistical power penalty were always active. Here the statistical cost is exactly bounded by $N$ since the radius normalization is inside each power. For $n\ge m$ only the quadratic statistical term remains. For $n<m$ it is the power term. The privacy power term costs at most $B_p$ whenever used. The low-dimensional regime forces $n\ge E_0\ge m$, while in the intermediate branch $a^p=m/h^2\ge1/n$ absorbs the statistical scale. For ERM there is no statistical penalty. I find no hidden $\mu_p$ bias.

## 3. Lower bound attacks

**Nonprivate and small cases (lines 215–228).** Averaging matched row/column sign flips gives diagonal contraction also on rectangles. With the other signs revealed the one-observation affinity is $1-(1-\sqrt{1-\tau^2})/k$. The product affinity and Cauchy–Schwarz give $\mathbb E|b_i|\le\sqrt{2n\tau^2/k}<1/6$. Using $|b_i|^q\le|b_i|$ and Jensen leaves a constant fraction of $\tau k^{-1/p}$, which is exactly $N/10$. For the scalar privacy test, condition on active positions under the common coupling. The bad probability for $K\varepsilon>1$ is at most $.01$ in SCO. Otherwise the additive error is at most $en\delta$, and summing testing errors costs at most a factor $e$ in the lower bound. ERM's active fraction is at least half the required scale. Since $P\le\min(1,D/E)$ and $E\le n$, either bounded $D$ or bounded $n$ permits the stated enormous constant loss.

**Parameters (9)–(10), lines 230–253.** These constants are extremely poor but consistent.

* $u=sb\in[10^{48}H_0,D]$. Before reset, the unrounded $M$ is at least $10^{10}D/u$ and at least $10^{10}$, so rounding up costs less than two. If $s<m$ then $u\ge D^2H_0/E^2$, hence $M\le2\cdot10^{-14}E/H_0<n$. A reset can only occur at $s=m$. It preserves the upper bound by decreasing $M$, and $M=n\ge10^8$ gives the lower bound there. Reset implies $\gamma_0=10^{-22}$.
* For ERM $t=1$ always fits since $M\le n$. For $t>1$, $tM/n\le\gamma_0$, and rounding or forcing one copy always keeps at least $\gamma_0/2$.
* Without enlargement, $s_*=\min(m,\max(1,H_0/b,m^2bH_0/E^2))$. Put $g(s)=\min(1,(D/E)\sqrt{H_0/(sb)})(s/m)^{1/p}$. Direct substitution gives $g(s_*)=P(H_0)$ in all three regions. The ratio $s/s_*$ is between 1 and $2\cdot10^{48}$. Increasing $s$ by a factor $c$ loses at most $\sqrt c$. Since $H_0/H_-\ge10^{-48}$ and every log exponent is at most $1/2$, (10) holds even with constant $10^{-71}$ before the utility comparison.

**Hard losses and utility (lines 255–272).** The dual norm is controlled for every realization. A retained matrix has rank at most $s$ and operator norm at most $40\sqrt b$, hence Schatten-$q$ norm at most $40\sqrt b\,s^{1/q}$. A deleted matrix is zero. For vectors the corresponding norm before normalization is exactly $s^{1/q}$. An all-ones $s$-by-$b$ block is a useful check on the deletion rule, since its operator norm is $\sqrt{sb}$. In fact for $q\le2$ Frobenius interpolation alone would give $\|Z\|_{S_q}\le s^{1/q-1/2}\sqrt{sb}$, so deletion is conservative.

For any feasible output $\|W\|_F\le m^{1/p}\sqrt b\,m^{1/2-1/p}=\sqrt D$. Substituting $A,W$ into the display at line 265 gives exactly the normalized linear objective. Before deletion the conditional variance divided by $D$ is at most $m/(sM)\le10^{-8}$. After averaging over $P$, signs within a single mask are independent symmetric signs. No independence across prototypes after mixing is required for the deletion estimate. The normalized deletion cost is at most $\sqrt{m/s}\,2\cdot9^{2b}e^{-200b}$ for matrices. This is safe because $m\le b$. Vectors never delete. This proves the claimed $.00011$ bound without falsely invoking a centered conditional net estimate at a biased $P$.

On the good event the scaled comparator $P/20$ corresponds to a feasible point by the same rank bound. On its complement the normalized squared Frobenius loss is at most the bad probability. Thus the guaranteed correlation fraction before entry clipping exceeds
\[
 (1/3-10^{-8})/20-.001-2(.00011)>.015.
\]
Even a data-dependent output incurs only the stated deviation cost by deterministic Cauchy–Schwarz. Clipping $W$ costs at most $D/1000$ using $|P_{ij}|\le1$. This proves (11). The clipped matrix need not itself be a feasible decision, since it is only a tracing statistic.

**Score identity and privacy (lines 274–296).** Conditional on masks and sampling indices, the latent coordinate $z$ enters the algorithm's output law only through independent prototype signs. For its expected output entry $f(z)$ the likelihood derivative gives $(1-z^2)f'(z)$ equal to the expected output entry times the sum of centered signs. This is a polynomial identity on the interior and integration by parts against $dz/2$ gives $2\mathbb E[zf(z)]$. Each latent sign occurs once even for $K=0$ or $K>1$. Dependence of deletion on other entries causes no derivative of its own. This proves (12).

After zeroing the $K$ occurrences, conditional independence holds given parameters, masks, other prototypes and indices. Reference variance is at most $10^6u$, and the two tails follow by the tilted sign variance bound. The actual and reference scores both satisfy $|X|\le2\sqrt{Du}\le2D$. Fix signs first to transfer the score test and then average. For $x=K\varepsilon\le1$, transfer the positive part forward and the negative part backwards to obtain
\[
 (e^x-e^{-x})\sigma+2D(1+e^{-x})\Delta_K
 \le10\sigma\sqrt x+4D\Delta_K.
\]
For $x>1$ integrate only the positive tail. The split at $2\sigma\sqrt x$ costs at most this threshold plus $\sqrt\pi\,\sigma+2D\Delta_K$, even if the split exceeds the support. Thus (13) is valid. Reference centering alone would not have handled the small-$x$ case without the reverse inequality.

The main sum is at most $10^4\sqrt{uME\gamma}$ by Cauchy–Schwarz. For $\gamma\le\gamma_0$ use $E\gamma\le10^{-22}D\sqrt{H_0/u}$ and (9) to get $uME\gamma\le2\cdot10^{-36}D^2$. With one ERM copy instead use $\varepsilon\le1$ to get at most $10^4\sqrt u\,M\le2\cdot10^{-10}D$ after the square root and prefactor.

The $\delta$ accounting is the critical check.

* At $t=1$ the additive score cost is at most $4DM\delta\le.01D$. This case **need not be negligible**. It fits the available $.028D$.
* At $t>1$, reset is impossible. The unrounded lower bound on $M$ gives $t\varepsilon\le E\gamma_0/M\le10^{-8}H_0$. Thus $M\Delta_t\le n\gamma_0\delta\,e^{10^{-8}H_0}\le10^{-22}$.
* For SCO, $K\sim\operatorname{Bin}(n,\gamma_0/M)$ marginally. With $\rho=\gamma_0/M$ the exact sum is
  \[
  M\delta\,\frac{(1+\rho(e^\varepsilon-1))^n-1}{e^\varepsilon-1}
  \le n\gamma_0\delta\,\exp(2E\gamma_0/M).
  \]
  The exponent is at most $2\cdot10^{-8}H_0$ outside reset, and at most $2$ inside. Since $n\delta\le e^{-H_0}$ the bound $10^{-20}$ is safe. Multinomial dependence is irrelevant to a sum of expectations.

The total is below $.011D$, a strict contradiction. A fixed codebook determines a fixed population from which the actual data are i.i.d. The mixture over codebooks is used only to exhibit one difficult population. ERM instead uses a fixed padded sample. There is no statistical subtraction in either argument. Taking the maximum with the nonprivate lower bound loses at most a factor of two.

## 4. Part A and novelty audit

The transfer in lines 298–310 is correct for **expected Euclidean gradient norm** under the unconstrained initial-gap assumptions in [Paper 11](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob13_book.tex). Put $u=\Pi_{B_2}w$. Then $\nabla F(w)=(u-\mu)/2$, Lipschitz constant of the gradient is at most $1/2$, the loss is 1-Lipschitz and the initial gap is $\|\mu\|_2^2/4$. These statements hold for every empirical mean too. If $v$ maximizes $\langle u,v\rangle$ on the unit ball (zero is allowed for $u=0$), then
\[
 \|\mu\|_2-\langle\mu,v\rangle\le2\|\mu-u\|_2=4\|\nabla F(w)\|_2.
\]
This is pointwise postprocessing. No conditioning on a successful output or Lipschitz Hessian is needed. It gives the two displayed rates with the log capped at dimension. It does not yield a polynomial improvement or a minimax characterization for the nonconvex class.

**Prior-art correction.** [Arora et al., ICML 2023, Theorem 4.3, pp. 6–7](https://proceedings.mlr.press/v202/arora23a/arora23a.pdf#page=6) explicitly state a Huber-based *empirical* $\sqrt{d\log(1/\delta)}/E$ lower bound after capping the risk, with a population implication up to logs. Credit this overlap, particularly when $\log(1/\delta)\le d$ and $\delta\le n^{-1-\eta}$. I would not import their uncapped logarithm outside its safe dimensional range. The candidate's direct pointwise argument avoids conditioning a DP algorithm on an output event. [Bassily et al., Appendix C](https://arxiv.org/pdf/1908.09970#page=17) use an empirical-distribution reduction with logarithmic privacy loss as written. [Lowy, Ullman and Wright](https://arxiv.org/abs/2402.11173) provide warm-start results and model-specific improvements. [The 2026 minimax paper](https://arxiv.org/abs/2602.01339) and [the DRO paper](https://arxiv.org/abs/2602.16155) have different objectives or extra assumptions.

**Independent check on the population logarithm.** Even its priority should be described cautiously. Here is a short alternative reduction for the asymptotic small-$\delta$ regime. Feed an $n$-sample SCO algorithm i.i.d. draws from the empirical distribution of $8n$ records. The population target is the empirical one. For neighboring source databases, draw a common reference sample from the $8n-1$ unchanged indices. Independently mark each of the $n$ slots with probability $1/(8n)$, replacing marked slots by the differing record on either side. For an event let $P,P',Q$ denote the two actual probabilities and the reference probability. With $K$ the independent binomial number of marks, group privacy gives
\[
 P\le A Q+C,\quad P'\ge BQ-C,\quad
 A=\mathbb E e^{K\varepsilon},\quad B=\mathbb E e^{-K\varepsilon},\quad C=\mathbb E\Delta_K .
\]
Then $\log(A/B)\le(e^\varepsilon-1)/8+(1-e^{-\varepsilon})/7<0.36\varepsilon$, and $C\le(\delta/8)\exp((e^\varepsilon-1)/8)$. Thus $(1+A/B)C<\delta$ and the induced ERM algorithm is $(\varepsilon,\delta)$-DP in both orders. The factor eight only changes rates by constants, and the theorem's small-$\delta$ condition for $8n$ holds eventually under the fixed-$\eta$ restriction. This cross-check uses a common independent reference and a larger source dataset. It does not claim that arbitrary bootstrapping preserves privacy for free. It also shows why the log transfer alone is a weak basis for a priority claim.

### Other literature checked

* [Bassily, Guzmán and Nandi](https://arxiv.org/pdf/2103.01278#page=4) discuss $p>2$ via Euclidean methods and the low-dimensional regime. [Gopi, Lee, Liu, Shen and Tian, Corollary 5(3)](https://arxiv.org/pdf/2207.08347#page=19) already cover rectangular matrices for both risks, with Frobenius calibration $m^{1/2-1/p}\sqrt{D\log(1/\delta)}/E$. The [COLT sampler paper](https://arxiv.org/abs/2302.06085) is distinct. None of these gives the lifted intermediate bound I reviewed.
* [Ganesh, Thakurta and Upadhyay, Theorem 4.1](https://arxiv.org/pdf/2204.01585#page=16) give the pure Euclidean regularized sampling benchmark. [Su, Zhao and Wang](https://arxiv.org/abs/2303.18047) treat Gaussian width in the constrained Euclidean case, unconstrained problems and heavy tails. The sampling idea itself is established.
* [Voitovych et al., Theorem 2.8](https://arxiv.org/pdf/2502.17384#page=43) already prove the three vector lower branches without this log dependence. [Steinke and Ullman](https://arxiv.org/pdf/1501.06095#page=5) already repeat rows to exploit group privacy. The joint sparse rectangular construction with calibrated masks and the blockwise upper bound are the material distinctions.
* Late-2026 searches included DP-SCO, general norms, Schatten loss, clipping, fingerprinting and private stationarity. [Afzali, Ashtiani and Smith, October](https://arxiv.org/abs/2610.24477) study black-box evaluation and quasi-concave optimization. [Lowy, November](https://arxiv.org/abs/2611.28460) studies user-level heavy tails. [d'Orsi, Novikov and McKelvie, December](https://arxiv.org/abs/2612.11336) settle pure-private covariance estimation in Schatten norms. None establishes this general-loss approximate-DP theorem. This is a bounded search of available records through the review date, with no assurance of exhaustive indexing or priority.

## 5. Independent adversarial checks

I read every line of [the submission](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-08/astra/SOLUTION.md) (1–318) and [the companion code](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-08/astra/verify.py) (1–313). Running the latter with assertions enabled passed all nine tests. Lines 46–70 test branch algebra, 72–123 sorted lifts and a missing-box control, 124–164 phase scales, 165–187 a scalar toy solver, 188–211 a two-sign identity and binomial derivative, 213–242 float parameter checks, 243–256 Huber, 257–285 two-row geometry, and 286–308 tilts. The scalar toy has no actual tail clipping. The rectangular test uses singular lists and the sparse tests largely use floating-point scale checks. These are useful diagnostics with limited coverage.

I ran additional Python experiments under [the temporary review directory](/tmp/hg8review.7uq2US) using seeds 515549 and 763312, Python 3.11, NumPy 2.4.6, CVXPY 1.9.4, Clarabel 0.11.1, SciPy 1.17.1 and mpmath 1.4.1. All five requested values $2.1,3,4,8,20$ were included. Files under this directory are temporary. The results below are sufficient to interpret the review without retaining that environment.

| Attack | Observed result |
|---|---|
| [Nonlinear lifted solver](/tmp/hg8review.7uq2US/ftrl.py), [full log](/tmp/hg8review.7uq2US/full.log) | Full-dimensional $p=2.1$, $m=n=49$, $\varepsilon=1$, $\delta=1/(400n)$, all 5,637 ERM updates with the prescribed noise. Three repeated maxima of five coupled affine forms changed active facets 623 times. Largest absolute paired bias 0.576, largest step/bound 0.0764, no positive measured support defect. |
| [Extreme-size runs](/tmp/hg8review.7uq2US/more.log) | For each $p$, tested $(m,n,\varepsilon)=(10^6,150000,1)$ and $(10^4,10^7,.001)$. These were seven-coordinate restrictions with 35 updates and the original $T$ in the noise scale. Paired bias reached 2.21. The claimed step and comparison bounds survived. These prefixes do not estimate final-risk scaling. |
| [Geometry, sensitivity and tracing](/tmp/hg8review.7uq2US/attacks.py), [log](/tmp/hg8review.7uq2US/attacks.log) | 900 overlapping lifts, including 675 noncommuting Gram pairs in $9\times127$, $23\times31$ and $32\times32$. Across 3,600 joint tests the largest squared sensitivity ratio was $1+1.11\cdot10^{-15}$. Opposite flat spikes attain the individual sensitivity bound. Maximum bias divided by (4) was 0.0347. These local tests include $h$ values outside the selected global branch. |
| Masked repeated scores in the same script | Enumerated all 64 sign arrays with two masks, four multiplicity patterns, an SVD-dependent deletion rule and nonlinear output. Three-point Gauss–Legendre integration per parameter is exact for these polynomial degrees up to roundoff. Maximum identity residual $4.45\cdot10^{-16}$ or less. Multiplicity-weighted differentiation failed as expected. Also tested 180 finite tracing examples and 600 Huber transfers. An initial test harness incorrectly leaked a latent sign at $K=0$. I fixed it to use only observed signs and reran all tests. |
| [190-digit scale tests](/tmp/hg8review.7uq2US/extremes.py), [log](/tmp/hg8review.7uq2US/extremes.log) | 756 sparse setups through $n=10^{130}$, including 234 resets, 468 one-copy and 288 repeated ERM cases. All 7,560 rate-floor comparisons passed. Exact binomial group sums were evaluated in log space. The ERM error reached $1/400$ before multiplication by $4D$. Across 101 valid upper setups on both sides of $n=m$, 707 phase checks passed, including final batches of one record. |
| [Old bias control](/tmp/hg8review.7uq2US/bias.py), [log](/tmp/hg8review.7uq2US/bias.log) | At $d=1,n=10^{120}$ and slope $n^{-1/p}2^{1-p}$ the old power-only regularized mode at $1/2$ incurs between $168$ and $9.54\cdot10^{47}$ statistical units of linear excess. Rescaled quadrature for the present pure-branch quadratic Gibbs law gives at most $4.03\cdot10^{-60}$ statistical units on those slopes. |

**Numerical limitations.** Of the 5,637 full-run solves, 353 were marked `optimal_inaccurate`. The regularized objective gap was 2.274 in that run, where $a\approx0.946$ and even the trivial cap is competitive. That gap includes penalties on the lift. The experiment provides no evidence for useful finite constants. Neither the numerical solver nor the scale grids certify the asymptotic rate or DP. The acceptance rests on the inequalities above.

## 6. Required precision in the final claims

1. Keep the theorem's size and privacy hypotheses. If one deletes $\delta\le1/(400n)$ and demands uniformity down to $n=1$ under just $\delta\le n^{-1-\eta}$, there is a literal counterexample. At $d=n=\varepsilon=1$ release an exact ERM with probability $\delta$ and zero otherwise. This is $(0,\delta)$-DP with worst-case excess at most $1-\delta$, which is $o(\sqrt{\log(1/\delta)})$ as $\delta\uparrow1$. This does not touch the manuscript's stated theorem.
2. Credit Arora et al. for the overlapping empirical lower bound. Keep the Part A claim limited to the direct log-sensitive transfer. Keep the $p^2$ in the intermediate upper bound when discussing growing $p$.
3. State explicitly that each record uses a fixed measurable bounded support selection given its own loss and the transcript. Only computed private centers propagate. Preserve the separate matrix and vector meanings of the infinity norm.

**Integrity check.** SHA-256 values before and after the review agreed byte for byte.

| File | SHA-256 |
|---|---|
| [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-08/astra/SOLUTION.md) | `72e0c98911a262cdd6f2e5f5cc6f35791bd043c80b790f826691b7dbe3e57281` |
| [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-08/astra/verify.py) | `15ee9c104de0c9519dc62fc65538c6ab6e8c45a3bc100379f9091d8879dbcd61` |
| [Problem 28](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-open-problems-batch2/prob-28/SOLUTION.md) | `290539b913c09368b265f11914ddabcebfab308c9f287828dc3e1d721d00449a` |

**Bottom line.** The advertised fixed-$p$ Part B result survives the attacks in the stated model. The scope and attribution cautions above require no mathematical repair to that theorem.
