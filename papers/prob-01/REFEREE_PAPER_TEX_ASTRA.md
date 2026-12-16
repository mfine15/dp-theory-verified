# Referee report on the direct weighted proof

**Verdict — MINOR REVISION.** I would accept the main mathematical results. The three bucketing steps can all go. I found no weight tensor that breaks the variance estimate, truncation, or degree bound. The privacy proof now composes the correct transcript. The XOR runtime is false as written for an explicit clause list. Section 5 still claims lower bounds the arguments do not prove. Both problems have local fixes.

I read [paper.tex](./paper.tex), [SIMPLIFICATION_NOTES.md](./SIMPLIFICATION_NOTES.md), and [REFEREE_ASTRA.md](./REFEREE_ASTRA.md) in full. Line numbers below refer to paper.tex, SHA-256 prefix 78922815dd08. I use the manuscript's numbering.

**The distinction about logs matters.** Line 428 proves an expected preconditioned norm of order $d^{r-1/2}\ln^2(2d^r)$. The square root on line 435 gives one log in width. The submitted proof does not show one log in the norm. This still gives $64d^{3/4}\ln(2d)$ and $O((d^{3/2}\log^2 d+\ln(1/\delta_{\rm fail}))/\varepsilon^2)$, as claimed. Relative to the earlier multiset proof the saving is four log factors, and for simple graphs it is three.

**A further improvement.** Section 5 of this report gives a separate proof using two applications of the Gaussian series bound. It gives one log in the expected matrix norm, a square root of a log in width, and one log in the XOR clause bound. It can also remove random coloring. My verdict on this version does not depend on that improvement.

## 1. Where I tried to break Lemma 3.1

Write $h=d^r$, $l=\ln(2h)$, $D=1/(h\sqrt d)$, and $\lambda=d/h^2$. Treat the weights as fixed throughout.

**Peeling, lines 262–310.** Each heavy pair uses more than $D$ mass within its own orientation. There are fewer than $1/D$ such pairs per orientation. A cell in both classes goes to the first, and the second matrix can have holes. For each fixed pair of sign vectors the variance on either support is at most one. The Gram vectors have degrees $r+1$ and $r$, both at most $2r$. The cost per orientation is at most
$$
K_G\sqrt{2\ln 2\,(1/D+h)}\le 2K_G\sqrt{\ln 2}\,d^{k/4}<3d^{k/4}.
$$
A unit atom is peeled, with true width $\sqrt{2/\pi}$. Zero cells add nothing. Nearly unit atoms can coexist with an arbitrarily irregular residue.

**Delete the vertex peel.** On the complement of the pair peels, each $b$ and each $c$ has mass at most $|A|D\le d^{1/2-r}\le L$. Both heavy vertex sets in lines 286–300 are empty. The fixed-vertex Grothendieck and Cauchy–Schwarz estimates are valid, but the cost here is zero. This also corrects the overview at line 178. The pair thresholds give all four inequalities on lines 305–308.

**Weighted squaring, lines 312–327.** For a fixed lift the quadratic is
$$
t^2\sum_a\alpha_a-2t\,\widetilde{\mathbb E}F+
\sum_a\alpha_a^{-1}\widetilde{\mathbb E}p_a^2.
$$
Every squared polynomial has degree at most $2r$ before squaring. Its expectation is nonnegative for every real $t$. Taking the discriminant squares the scalar expectation. It never requires positivity on $F^2$, which would exceed the degree budget. The last coefficient is nonnegative, so replacing $\sum\alpha_a$ by 2 is valid. With $\alpha_a=d_a+1/d$, the two separate controls are $d_a/\alpha_a\le1$ and $1/\alpha_a\le d$. They cover zero slices and masses spanning arbitrary scales. The four ordered cases account for every product once. Boolean reduction gives $\mathbb E Q_1=2\sum d_a/\alpha_a\le2d$.

**Single coincidences, lines 330–357.** At fixed $(a,b)$, let $w_c=W'_{abc}$. Removing the diagonal from $uu^\top$ gives a matrix between $\pm\|u\|^2 I$. Its expected square has diagonal $w_c\sum_{j\ne c}w_j$ and zero off-diagonal entries. Distinct $(a,b)$ use disjoint Gaussian cells. Thus the summed variance is at most $d^2DL=d^{1-r}$. Centering after truncation subtracts a PSD matrix from the truncated second moment. Say “bounded above by a diagonal matrix” at line 343. Diagonality of the truncated moment also follows here by individual sign flips.

The Lipschitz constant and mean are each at most $\sqrt D$. Hence the tail probability is at most $(2h)^{-10}$ and $R_1^2/(Dl)=(1/\sqrt l+\sqrt{20})^2<29$. The fourth moment is $(\sum w_c)^2+2\sum w_c^2\le3D^2$. Including centering, the expected remainder is at most $2dh\,d\sqrt3D(2h)^{-5}=2^{-4}\sqrt3\,d^{3/2-5r}$. The Bernstein norm bound is $58dDl$. Multiplying by $2h$ gives coefficient at most $2\sqrt2+116/3+\sqrt3/8<42$. Exchanging $b,c$ gives $Q_3$. Empty off-diagonals vanish.

**Congruence, lines 360–392.** For $i=1,2$, $\sum V_i\le\sum_a(d_a/\alpha_a)^2\le d$. The floor costs at most $h^2\lambda=d$ per side. The middle block on lines 384–386 is PSD by the singular value bound, including at norm zero. Congruence restores the original off-diagonal matrix. The cross term is exactly $-2m_B^\top N_{\rm off}m_C$. The two diagonal terms reduce to the traces. Even repeated, reversed, or overlapping tuple monomials can be substituted in a PSD quadratic form. Each has degree at most $2r$ and its square reduces to one within degree $4r$. Thus $Q_4\le4d\|\widetilde N\|$ with no extra factor of two.

**Variance, lines 394–403.** Put $u_{bb'}=V_1(b,b')+\lambda$ and $v_{cc'}=V_2(c,c')+\lambda$. In a row Gram entry the two columns $c,c'$ differ. The Gaussian variables in the first column are independent of those in the second. Matching within each column forces equality of the two *ordered* row pairs. Reversing them does not contribute. Shared underlying variables in the monomials do not identify distinct Gaussian cells. The row variance is exactly
$$
\frac{1}{u_{bb'}}\sum_a\frac{1}{\alpha_a^2}
\sum_{c\ne c'}\frac{W'_{abc}W'_{ab'c'}}{v_{cc'}}
\le\frac{V_1(b,b')}{(V_1(b,b')+\lambda)\lambda}\le\lambda^{-1}.
$$
The transpose uses $b\ne b'$. The bound costs only one inverse floor. When a profile is zero, the corresponding row or column vanishes. These profiles upper-bound the unrestricted sums after exclusions. They need not equal the actual variances.

**Single-slice norm, lines 405–420.** Both inverse square roots can simultaneously be large. Their product costs at most $1/\lambda$, even if they have no tensor product structure. Coordinate restriction on each side has norm at most one. Use $P_B(A\otimes A)P_C^\top$ if both selectors have rows indexed by retained coordinates. The overview's “principal submatrix” at line 184 is inaccurate for a rectangular matrix. The calculation that matters is
$$
\|\widetilde B^{(a)}\|\le\frac{\|A^{(a)}\|^2}{\alpha_a\lambda},\qquad
\frac{dD}{\lambda}=\frac{h}{\sqrt d}.
$$
Thus at the cutoff, even the worst permitted amplification gives $24(h/\sqrt d)l$, or twice that after centering. No regularity of the profile beyond its floor is needed here.

**An adversary that nearly saturates this calculation.** For triples take $q=\lfloor d/5\rfloor$ disjoint groups. Each has one $a$, two $b$'s and two $c$'s. Put weight $D$ on the two matching edges in each group and zero elsewhere. This has mass at most one and survives both strict pair thresholds. Write $z=1+2/\sqrt d$. Each active ordered pair has $V_1=V_2=\lambda/z^2$ and $\alpha_a=z/d$. The two orientations give two disjoint copies of the same product. Exactly
$$
\|\widetilde N\|=\frac{\sqrt d}{z+1/z}\max_{j\le q}|g_j g'_j|,
$$
with all normals independent. The expectation is $\Theta(\sqrt d\log d)$. For the lower bound require both absolute normals to exceed $\sqrt{(\ln q)/2}$ in one group. The upper bound follows from $2|gg'|\le g^2+g'^2$. This example rules out a uniform $O(\sqrt{d\log d})$ estimate for this matrix. It does not imply a width lower bound.

**Gaussian tails, lines 410–430.** The two series variances are the largest row and column masses, each at most $D$. [Tropp, Theorem 4.1.1](https://arxiv.org/pdf/1501.01571#page=48) gives the rectangular result directly. The cited Theorem 4.6.1 needs Hermitian dilation. At $s=24Dl$ the probability is at most $2h e^{-s/(2D)}=(2h)^{-11}$. A zero slice is deterministic. For $X=\|A^{(a)}\|^2$ one can integrate the unbounded tail directly,
$$
\mathbb E[X\,1_{X>s}]=s\Pr(X>s)+\int_s^\infty\Pr(X>t)\,dt
\le(s+2D)(2h)^{-11}.
$$
The same upper bound applies to the unscaled restricted product on this event. The paper's alternative is also correct. Its exact Frobenius fourth moment is $d_a^2+2\sum_{bc}(W'_{abc})^2\le3d_a^2$. For $Z=\widetilde B^{(a)}$, $U=Z1_{\mathcal E_a}$ and $H=Z-U$,
$$
Z-(U-\mathbb EU)=H-\mathbb EH,\qquad
\mathbb E[(U-\mathbb EU)(U-\mathbb EU)^\top]
\preceq\mathbb E[ZZ^\top].
$$
The transpose bound holds as well. No conditioning on success occurs. Each summand uses only its own slice. The expected reconstruction error is at most $2d\sqrt3\,\lambda^{-1}(2h)^{-11/2}=\sqrt3\,2^{-9/2}d^{-7r/2}$. This includes the mean correction. [Tropp, equation (6.1.3)](https://arxiv.org/pdf/1501.01571#page=82) has the required $1/3$. The two main terms are at most $(h/\sqrt d)(2\sqrt l+32l^2)$. The tail fits inside the constant 35.

**One quantifier fix, lines 433–436.** The $Q_i$ depend on the lift. Do not use expectations for a fixed lift after taking a supremum. First bound the squared supremum pointwise by
$$
Q_1+2|C|\|M^{(C)}\|+2|B|\|M^{(B)}\|+4d\|\widetilde N\|.
$$
This follows for every lift and is measurable. Now take expectations and a square root. The constants give $\sqrt{226}<16$, then $16+12=28$. One could use $16+6=22$ without the vertex peel.

## 2. Coloring, comparison, and refutation

Lines 441–472 work. A fixed set of size $s$ survives with probability $p_s=s!/s^s$. For every fixed coefficient vector, its linear form is $p_s^{-1}$ times the average restricted form. Move the supremum inside that average. Conditional width scales as the square root of the captured mass $w$, including zero. Since $\mathbb E w=p_s\sum_{|U|=s}W_U$, Jensen costs $p_s^{-1/2}<e^{s/2}$. Restriction to degree $4t$ is valid for $s=2t+1$. Add the missing hypothesis $s\le2\ell'$ in line 215. For pairs put coefficients in one triangular half only. For triples $28/\sqrt{2/9}=42\sqrt2<60$. The singleton and pair widths sum to at most $4\sqrt d$. For all odd arities $e^{1/2}2^{1/4}>1.96$, so the geometric sum costs less than 62. These checks include $s>d$ via the empty level.

Lines 475–497 also work statistically. Jensen over independent absolute Gaussians costs $\sqrt{\pi/2}$ and grouping copies gives independent variances $c_U$. Repeated scopes need fresh independent signs. Changing one sign changes the supremum by at most 2. Thus, with $A$ the coefficient of $\sqrt m$ in lines 488–490 and $x=\ln(1/\delta_{\rm fail})$, the signed optimum satisfies $Z\le(A+\sqrt{2x})\sqrt m$ except with probability $\delta_{\rm fail}$.

**Allow numerical slack.** Require $m\ge(2A^2+4x)/\varepsilon^2$ to get $Z\le m\varepsilon$. Then $1/2+Z/(2m)\le1/2+\varepsilon/2$. A certified upper endpoint within $\varepsilon/2$ now suffices. This also addresses the signed-objective convention of [HKM, Remark 4.2](https://arxiv.org/pdf/2207.10850#page=19). The proof covers their constant-degree endpoint.

**Fix lines 131, 160 and 479.** With $d=3$ and one repeated triple, $Z=|\sum_j\xi_j|$. A deterministic procedure inspecting fewer than half the signs cannot distinguish all pluses from a balanced completion for even $m$. Read the list in $O(km)$ word operations, then spend $d^{O(k)}\operatorname{poly}(\log m,\log(1/\varepsilon))$ on signed counts. Include input encoding costs in bit time. For fixed $k$ the initial pass is $O(m)$.

**Scope of optimality.** For fixed degree on multisets there is a matching obstruction up to dimension logs. By [KMOW, Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/1701.04521#page=8) and averaging, fix $M=\widetilde\Omega(d^{k/2})$ scopes on which SoS fits random signs with high probability. Repeat each occurrence an odd $t$ times. The majority signs remain independent and fair. A lift fitting them earns $\sum_{i=1}^M|\sum_{j=1}^t\xi_{ij}|=\Omega(M\sqrt t)$ with high probability by the first two moments and independence across groups. Choosing $t$ a sufficiently small constant times $\varepsilon^{-2}$ gives the claimed obstruction for small $\varepsilon$. Do not infer the same product lower bound for simple graphs or arbitrary algorithms.

## 3. Private release

**Privacy, lines 517–568.** Use a deterministic measurable projection rule depending only on the sampled indices and noisy values. Alternatively include independent solver coins in the transcript. Fix the same past on both datasets. Each old ramp then changes by at most $8/(\alpha n)$. The numerator and normalizer each cost $\eta\,8(t-1)/(\alpha n)$ in log ratio. This remains true after fixing earlier draws in the current round, since sampling is with replacement. Each draw costs $(8T/(\alpha n))^2/2$ in zCDP.

Fix all those draws before analyzing the Gaussian kernel. Its support and weights now agree on both datasets. After whitening, squared sensitivity is at most $4/(\sigma_0^2n^2)$ since the weights sum to one. Nothing releases the unsampled scores or true distribution. [Bun–Steinke, Propositions 1.3–1.4 and Lemmas 2.3, 2.5](https://arxiv.org/pdf/1605.02065) apply to the interleaved kernels. Cite Lemma 2.5 for vectors at line 243. The exact accounting with $b=\ln(1/\delta)$ gives
$$
\rho\le\frac{32 ST^3}{\alpha^2n^2}+\frac{\varepsilon^2}{32b}
\le\frac{\varepsilon^2}{16b},\qquad
\rho+2\sqrt{\rho b}\le(1/2+1/(16\ln 2))\varepsilon<0.6\varepsilon.
$$
Line 562 suffices. This repairs the old interleaving issue. It removes $\sqrt{\ln(T/\delta)}$ from the Gaussian noise term. The earlier draw term already had $\sqrt{\ln(1/\delta)}$.

**Accuracy, lines 570–614.** Compare the feasible approximate solution with the empirical parity vector, conditional on the draw list. Splitting the two support functions avoids any symmetry assumption. Their Lipschitz constants are at most one. The union of their two tail events costs $\beta/(2T)$. Line 587 makes the weighted squared error at most $(32/1600+1/100)\alpha^2=0.03\alpha^2<\alpha^2/32$. Pointwise the ramp vanishes through $\alpha/2$ and is at most one thereafter. Thus the empirical mean loss is at most $1/8$, including equality at the cutoff.

For generalization, fix the past before drawing. Centering the ramp costs at most $1/(2\sqrt S)$. Symmetrization, absolute contraction and its Lipschitz factor give $2\cdot2\cdot4/\alpha$. Gaussian comparison costs $\sqrt{\pi/2}$. The origin is feasible, so replacing an absolute supremum by two signed suprema costs at most two. Repeated indices yield variance $\widehat W_U/S$ after averaging. Hence $1/2+32\sqrt{\pi/2}<41$ suffices since $W_k/\alpha\ge1$. Then $41/\sqrt{500000}<1/16$. A sample replacement costs at most $1/S$ for the original supremum. McDiarmid adds at most $1/16$ at the stated confidence. Uniformity handles the data-dependent projection.

The two failures per round sum to $\beta/T$ conditionally. The potential exponent is $\ln(1+(e^{1/2}-1)/4)=0.150297825\ldots<0.1503$. A bad even median forces at least half the rounds onto the same bad side. The contradiction works because $11(0.25-0.1503)>1$. Fourier inversion loses no factor. Substituting $S,T$ into the two requirements gives the displayed powers in Theorems 1.3 and 1.4(3).

**Quantifiers and runtime, lines 65, 143–147, 618–624.**

- Return a data-independent synopsis below the public threshold if privacy and runtime are promised for every $n$. The proof only bounds privacy above the threshold.
- The sublinear conclusion requires a confidence condition. For $\beta=e^{-d^4}$ the displayed sufficient bound exceeds $d$ even with constant privacy parameters and constant accuracy. Say $\ln(1/\beta)=O(\operatorname{polylog}d)$, or require the confidence term itself to be $o(d)$. To answer [Vadhan 7.9](https://systems.cs.columbia.edu/private-systems-class/papers/Vadhan2016TheComplexity.pdf#page=67), take constant $\varepsilon$, $\beta=d^{-2}$, $\delta=e^{-\ln^2 d}$ and $\alpha=d^{-1/10}$. Then $n=O(d^{0.95}\log^{7/2}d)=o(d)$.
- Uniformly in $k$, use $T=O(k\log d)$, since $m_{\mathcal Q}\le2^d-1$. The asserted two-sided estimate fails for $k=d$. The bound $S=O(d^{k/4}n+\ln(1/\beta))$ can hide $k$-dependent factors. Use $S=O(n^2)$ directly from line 562. Give storage and query time in words and arithmetic operations. Precomputing medians is optional.

**Finite precision.** An SDP with unbounded real Gaussian coefficients has no uniform bit-time bound from strict feasibility alone. The following implementation preserves the rate.

1. Run the analysis with $\delta/2,\beta/2$. Round and cap the noisy coordinates before projection. Use this same rounded history for all later steps. The cap can be $1+\sigma_0\sqrt S\sqrt{2\ln(8Tm_{\mathcal Q}/\beta)}$ rounded up. Conditional Gaussian tails and a union bound cost at most $\beta/4$. This is post-processing of each Gaussian step.
2. On no overflow a grid error at most $\alpha^2/10^5$ changes a difference of two weighted objectives by at most $4\alpha^2/10^5$. Solve to $\alpha^2/200$. This fits inside $\alpha^2/100$. Work in symmetric-difference coordinates. The identity lift gives an inner ball of radius at least $1/N$ in free moment coordinates by the Frobenius bound. Bounded entries give a polynomial outer radius. Rational convex optimization with a PSD separation oracle therefore suffices. If needed, preserve the equalities and mix a sufficiently accurate nearly feasible lift with the identity. Include coefficient and public parameter bit lengths.
3. Approximate the finite categorical and rounded normal kernels to total transcript variation $\tau\le\min\{\beta/4,\delta/[2(1+e^\varepsilon)]\}$ uniformly over datasets. Allocate error per draw and noisy coordinate. One can sample a rounded normal by binary search on grid indices using a finite uniform variate and approximate CDFs. Budget the CDF error over all grid boundaries by a union bound, requiring only logarithmically many extra bits in the grid size. Normal tails beyond $O(\sqrt{\ln(1/\text{precision})})$ can be dropped, and series evaluation suffices inside. Round public parameters conservatively with constant slack. The privacy loss in $\delta$ is at most $(1+e^\varepsilon)\tau$. The failure increase is at most $\tau$. A discrete sampler need not be close in total variation to a continuous Gaussian. Compare to the *rounded* ideal transcript.

## 4. Claims to remove or narrow in the final paper

The old Section 6 is now Section 5. Both central objections remain.

- **Line 633.** [Hopkins et al., Theorem 6.6](https://arxiv.org/pdf/1710.05017#page=33) states a sphere constraint and a fixed exponent loss. Its construction uses a Boolean planting, but the stated theorem alone does not give the claimed square-free Boolean result up to polylogs. KMOW supplies a sparse obstruction. Use that to lower-bound the worst over weights by Gaussian comparison from random signs on those scopes. A lower bound on global width limits this proof technique. It does not lower-bound every projection algorithm's risk.
- **Line 636.** With $d=64,\alpha=1/8$, the projector is the identity and both asserted nonzero quantities vanish. If $1/\alpha^2>d$ the construction is undefined. Also $I_d$ requires at least $d$ data rows. More importantly, a feasible point scoring well at radius $\alpha$ does not locate the optimizer. Even for $d\alpha^2\to\infty$ the competitor in [the prior report, Section 4](./REFEREE_ASTRA.md) defeats this argument. In its GOE normalization the top $qd$ projector after diagonal normalization costs $O_q(1/d)$ in squared distance. Its linear value approaches the spectral upper bound as $q\downarrow0$ by [Montanari–Sen, equations 139–146](https://arxiv.org/pdf/1504.05910#page=31). Optimality then gives squared error $o_{\Pr}(\alpha^2)$ at this center when $\sigma_0\sqrt d=O(\alpha^2)$. Delete the necessity claim.
- **Line 639.** The subset basis saturates at $2^d$. A particular SDP's dimension and the approximate degree of OR do not give a general algorithmic lower bound. Restrict the discussion to the methods analyzed. Avoid claiming all hardness proofs have one form.
- **Lines 181–184 and 643–646.** The cited [AGK paper appeared at SODA 2021](https://epubs.siam.org/doi/10.1137/1.9781611976465.28). Their deterministic norm estimate is only part of the loss. Applying a bound to pieces as small as $\varepsilon m$ matters too. Do not attribute the same derivation to every prior paper. [Tropp 4.1.1](https://arxiv.org/pdf/1501.01571#page=48) also applies to Rademacher series. The notes overattribute the pure sub-Gaussian tail to changing the coefficient law. The genuine benefit of Gaussians here is direct treatment of general weights.

## 5. Optional stronger proof using the full Kronecker square

This argument is separate from the submitted proof. It avoids truncation, Bernstein, and the coincidence split. For the complete parity family let
$$
h=\sum_{j=0}^r\binom dj,\qquad l=\ln(2h).
$$
I obtain the following bound for the same degree $4r$ relaxation,
$$
\boxed{\quad\mathbb E\sup_Y\langle\widetilde G,Y\rangle
\le 14\,d^{1/4}\sqrt{h\,l}.\quad}
$$

**Encode each scope exactly once.** For a nonempty $U$ choose $a=\min U$. Split the remaining sorted indices into the first at most $r$ elements $b$ and the rest $c$. Both labels range over the same $h$ subsets, including the empty set. Put the Gaussian at that cell and zero elsewhere. These cells are independent, including degenerate zeros. There is no need for disjoint global parts. On an occupied cell the three supports are disjoint. Elsewhere all coefficients vanish. In Grothendieck one may repeat the same Gram vector under different labels. All products after squaring still have degree at most $4r$.

Peel the two pair types at $D=1/(h\sqrt d)$ as above. This costs at most $6d^{1/4}\sqrt h$. Keep the same $\alpha_a$ and $\lambda=d/h^2$. Use *all* ordered pairs, including the diagonals, in $V_1,V_2,u,v$ from Section 1. Both traces remain at most $2d$.

**Center before taking the norm.** Write $A_a(g)_{bc}=\sqrt{W'_{abc}}\,g_{abc}$ and define the bilinear matrix
$$
X(g,f)=\operatorname{diag}(u)^{-1/2}
\left(\sum_a \alpha_a^{-1} A_a(g)\otimes A_a(f)\right)
\operatorname{diag}(v)^{-1/2}.
$$
In the original unscaled quadratic form only the terms with identical cells have nonzero mean. Their monomials square to one. Weighted Cauchy–Schwarz and congruence on the centered part give pointwise, for the residual support function $Z$,
$$
Z^2\le 2\sum_a d_a/\alpha_a+4d\|X(g,g)-\mathbb E X(g,g)\|.
$$
For an independent copy $g'$, Jensen bounds the expected norm by $\mathbb E\|X(g,g)-X(g',g')\|$. Set $s=(g+g')/\sqrt2$ and $t=(g-g')/\sqrt2$. The difference is $X(s,t)+X(t,s)$ with $s,t$ independent standard normals. Its expected norm is at most $2\mathbb E\|X(s,t)\|$. This identity also handles the centered diagonal squares.

**Two Gaussian series.** Write $X(s,t)=\sum_{ij}s_i t_j M_{ij}$ with $n=dh^2$ cell indices and $p=q=h^2$ matrix dimensions. Set $H_i=\sum_j t_j M_{ij}$. Let $R$ concatenate the $H_i$ horizontally and $C$ stack them vertically. Conditional on $t$, [Tropp 4.1.1](https://arxiv.org/pdf/1501.01571#page=48) gives
$$
\mathbb E_s\|X(s,t)\|\le\sqrt{2\ln(p+q)}\,\|\operatorname{blockdiag}(R,C)\|.
$$
The block matrix is itself a Gaussian series in $t$. Its dimension sum is $(n+1)(p+q)$. Multiplying its coefficient matrices in both orders shows its variance is the maximum of
$$
\left\|\sum_{ij} M_{ij}M_{ij}^\top\right\|,\quad
\left\|\sum_{ij} M_{ij}^\top M_{ij}\right\|,\quad
\|[M_{ij}]_{i,j}\|^2,\quad \|[M_{ji}]_{i,j}\|^2.
$$
Here the last two are block matrices, with no transpose inside the individual blocks. For example the horizontal series contributes $\sum M_{ij}M_{ij}^\top$ and a block Gram matrix with $(i,i')$ block $\sum_j M_{ij}^\top M_{i'j}$. The vertical series supplies the other two terms.

**Check all four contractions.** For $i=(a,b,c)$ and $j=(a,b',c')$ the only possible nonzero of $M_{ij}$ is
$$
(M_{ij})_{(b,b'),(c,c')}=
\frac{\sqrt{W'_{abc}W'_{ab'c'}}}{\alpha_a\sqrt{u_{bb'}v_{cc'}}}.
$$
Different $a$ indices give zero. The first two variance matrices are diagonal by the single-entry form. Summing over all $c,c'$ gives the same $V_1/(u\lambda)$ bound as before, and the other side gives $V_2/(v\lambda)$. Both are at most $1/\lambda$. Decoupling is essential here for coincident indices.

For $[M_{ij}]$, an active row $(i,b,b')$ and column $(j,c,c')$ each determine $(a,b',c)$. After permuting rows and columns the matrix splits into disjoint blocks keyed by this triple. Within a block the row varies over $b$ and the column over $c'$. The entries factor as a column times a row,
$$
\alpha_a^{-1}
\left(\frac{\sqrt{W'_{abc}}}{\sqrt{u_{bb'}}}\right)_b
\left(\frac{\sqrt{W'_{ab'c'}}}{\sqrt{v_{cc'}}}\right)_{c'}^\top.
$$
The norm is at most $\sqrt{\Delta'_{AC}(a,c)\Delta'_{AB}(a,b')}/(\alpha_a\lambda)\le dD/\lambda=1/\sqrt\lambda$. For $[M_{ji}]$ the key is $(a,b,c')$ in the original labels, with $b',c$ varying. The same bound follows. Equivalently swap both internal ordered pairs, which preserves $u,v$. Thus the second Gaussian variance is at most $1/\lambda$.

Since $h\ge d$, $p+q\le(2h)^2$ and $(n+1)(p+q)\le(2h)^5$. Applying the series expectation bound again gives
$$
\mathbb E\|X(s,t)\|\le\sqrt{40}\,l/\sqrt\lambda,\qquad
\mathbb E Z\le\sqrt{2d+8\sqrt{40}\,h\sqrt d\,l}
<8d^{1/4}\sqrt{hl}.
$$
Adding the pair peels proves the box. Keeping only the original off-pair rows and columns gives the one-log norm estimate for the submitted matrix too, using its original floors and dimensions. The matching example shows that order is attained for triples.

**Consequences if adopted.** For $r=1$, $h=d+1$. The same sign comparison gives $m=O((d^{3/2}\ln(2d)+\ln(1/\delta_{\rm fail}))/\varepsilon^2)$. The leading DP term becomes $d^{3/4}\log^2 d$ inside the parentheses of Theorem 1.3. For general odd $k$ replace the width by the boxed expression throughout. The XOR dimension term becomes $\sqrt d\,h\ln(2h)$. This proof needs no claim about new lower bounds or priority.

**Independent checks.** I tested 360 small tensors with NumPy, seed 268. Shapes were $(2,3,2),(2,2,3),(1,3,3)$ with $r=1,2,1$, respectively. Cases included weights spanning 28 decimal orders, a 0.99999 atom, matching edges exactly at $D$, and sparse cells. Of these, 153 lost mass to peeling and 344 had a nonempty residue. I built the full four-index coefficient array and checked both Gram matrices, both mixed block norms, direct Kronecker reconstruction, and the Gaussian rotation identity. The largest normalized mixed norm was 0.542. The largest ratio of the off-pair norm to $\|A\|^2/(\alpha_a\lambda)$ was 0.935. The largest rotation residual was below $6\cdot10^{-14}$. These tests check indexing and scaling. The inequalities above carry the proof.
