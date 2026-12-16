# Referee report on the three tightenings

**All three rates survive.** Theorem 3(a) also makes a separate approximate-DP Fano claim that needs revision. Line numbers refer to `paper.tex`.

## Theorem 3(a) — separate Fano claim (617–620, 729–735)

The proof covers pure DP only. As a standalone condition, $\delta\le e^{-\Omega(s\log(ed/s))}$ is insufficient. Take $d=s$, $\theta=1$, fixed admissible $\alpha$, $\delta=e^{-Cs}$ and $\varepsilon=\delta^2$ for any fixed large $C$. Run ordinary PCA on a uniform subsample of $m=O(s)$ rows from $n=\lceil m/\delta\rceil$. Gaussian covariance concentration and the unit eigengap give the required mean squared risk for a large enough constant. Couple the subsamples by index. Outputs agree unless the changed row is selected, so this is $(0,\delta)$-DP. It uses $O(s/\delta)$ samples, contradicting $\Omega(s/\delta^2)$.

Delete the parenthesis or state a sufficient condition such as $\delta\le\varepsilon e^{-C s\log(ed/s)}$ and prove it. For datasets at distance $k$, group privacy adds $\delta(e^{k\varepsilon}-1)/(e^\varepsilon-1)$. This explains the dependence on $\varepsilon$. If line 611 also applies, say so explicitly. Together the two conditions give $\delta/\varepsilon\le\alpha\sqrt{c_0\delta/s}$, which restores exponential decay.

## Log-free score bound (606–615, 644–727)

Write $x=\varepsilon\alpha\le1/(16\pi)$ and $D=.01x^2/s$. Since $D<e^{-1}$,
$$
\frac{\delta\log(1/\delta)}x\le .01\frac{x}{s}\log\frac{100s}{x^2}\le 0.001307.
$$
The right side before rounding increases with $x$ and decreases with $s$ since the log exceeds 2. Its maximum occurs at $s=2$, $\varepsilon=1$, $\alpha=1/(16\pi)$. It vanishes as $x\to0$. The paper's weaker $0.01$ bound also holds. After dividing by $x\theta/\sqrt{1+\theta}$, the four terms total at most
$4+4\sqrt2(0.001307)+2D/\varepsilon+\sqrt{0.1}<4.33$.
This works for every $\theta>0$. The projection in lines 711–713 correctly handles data-dependent $w$.

Two fixes preserve the proof. At 678 and 686 draw $X'_i$ independently of the data and estimator coins **conditional on** $u$. It cannot be independent of $u$. At 701 use $D$ in place of $\delta$ throughout the tail bounds by DP monotonicity. This covers $\delta=0$ without an infinite cutoff.

## Detection (266, 287–344, 624–628, 739)

For each fixed $M$, $0\le f_M\le Q=X^\top M X$ gives $\operatorname{Var}f_M\le E Q^2=1+2\|M\|_F^2\le3$. Keep the supremum on the eigenvalue expression at 294. Jensen applied to $(Q-B)_+$ gives loss at most $\sqrt{2/\pi}\,\theta/16<\theta/20$. Radial clipping adds at most $\sqrt{3\beta/(8n)}\le\theta/40$ for $n\ge200/\theta^2$. The total is at most $3\theta/40$.

Apply [Bousquet, Theorem 2.3](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/S1631-073X%2802%2902292-6.pdf#page=4) to $g_M/B$ on a countable dense subset. Centering preserves the bound $|g_M|\le B$. Rescaling gives $v=nv_0+2B EZ$ and linear term $Bt/3$. AM–GM gives $Z\le1.5 EZ+\sqrt{6nt}+7Bt/3$. Under the alternative apply the singleton version to the centered negative capped square before intersecting with the radial event. Variance is at most 12. Both linear terms cost $O(t/\theta^2)$ since $\theta B\le4\log32$. Only Laplace noise retains $B$ in the sample bound, even for $\varepsilon>1$ in Theorem 1. The margins $17/40$ and $11/20$ check out. Theorem 3(b) drops radial loss and uses a supportwise net. Line 628 matches only the known-direction confidence and privacy terms.

Line 266's lower bound is false at $\theta=1/4$, where $B=2.5\log80<4\log16$. Use $B\ge2\log(16/\theta)$. Also, line 104 claims equality for $s=1$. With rows $\sqrt{2B}e_1,\sqrt{2B}e_2$ and inactive radial clipping, $I_2/2$ scores $B$ while each vertex scores $B/2$. Algorithm 1 correctly uses the vertex statistic. Call it a separate detector.

## Pure GSPPM (507–535)

Before flooring, the middle batches total $n(2-4^{-T}-2^{-T})/4<n/2$. Discard unused rows. For $s>2$, $2^{t-T+1}\ge\sqrt{k_t/s}/2$. For $s=1,2$, the strict inequality at 531 fails, but the weight and $\sqrt{k_t/s}$ both equal 1. Thus
$$
m_t\ge n\sqrt{k_t/s}/16-1\ge n\sqrt{k_t/s}/32
$$
for $n\ge32\sqrt s$, implied by 514 with a large constant. The forward weight covers $s^2 4^{-t}$ and the reverse weight covers $s$ in the statistical requirement. Substitution into 527 cancels $\sqrt{k_t}$. The Gamma bracket is $O(k_t\log((T+2)d/\beta))$, so the same sample order controls both noises. Say “same order or smaller” at 529. Apply both pure mechanisms to the final round too. Since $T\le\log_2(2d)$, the union bound and clipping use only the two displayed logs. No extra factor of $T$ remains.
