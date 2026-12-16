# Referee report on Neon

**Verdict — REPAIRABLE (MAJOR REVISION).** I would reject the current manuscript and encourage resubmission. I find a valid superlinear lower bound for ordinary private interior point and proper threshold learning in the specified polynomial privacy regime. The central proof idea survives. The distinct-input extension is false as quantified, the corollary reverses an inequality, the proof of the unshifted threshold dimension claim proves a different statement, and the literature section misses a theorem that closes two of its declared frontiers. The verifier passes despite all of these problems.

Line numbers refer to the audited [manuscript](SOLUTION.md) and [verifier](verify.py). Write \(L=\log^* N\), \(R=\varepsilon/\delta\), \(s=1-\beta\). Use replacement privacy on all fixed-size databases. I distinguish the validity of the mathematics from priority. My live searches found no direct prior statement of the central threshold improvement, which does not establish priority.

| Claim | Assessment |
|---|---|
| 1A, lines 119–177 | Finite inequality survives, including small sample sizes. Repair the proof below. |
| Distinct inputs, 179, 339 | False uniformly. The fixed-parameter superlinear version survives. |
| Corollary 1, 185–195 | True under the stated cap and fixed parameters. Line 192 is backwards. |
| 1B, 203–247 | Finite inequality survives. Complete the asymptotic argument. A direct stronger small-privacy bound is given below. |
| 2, 255–270 | Shifted reduction works. Unshifted TD needs a new proof, supplied below. |
| Proposition 5.1, 278–287 | Dimensions and CDF algebra correct. Missing release reduction, error budget and realizable argument. |
| 3, 299–323 | Multiset contraction and tails survive. Unrestricted exact sensitivity is false. Wrong concentration citation. |
| Sections 1, 2, 7, 8 | Substantial factual corrections required. |

## 1. Ramsey and privacy audit

**Tower height.** I get the same height \(r-1\). At stage \(s+1\) only the \(\binom{s}{r-2}\) new entries require refinement. The recurrence for \(b_s\) gives pools of size at least \(b_s+1\) by forward induction after computing the budgets backwards. The outer factor \(c\) restores the missing first term in the hockey-stick sum. Define the maximum of a set by selection index, and set \(V_t=\{v_{t+1}\}\) for the final induced color. For any proposed monochromatic edge remove its last **selected** vertex. This proves the claimed lift even if the vertices were selected out of numerical order.

Two incorrect auxiliary inequalities should be fixed.

* Line 99 claims \(r\le 2^{t-r}c^{\binom{t-1}{r-1}}\) from \(t\ge r\). The numerical implication fails at \(t=r=3,c=2\). Actual Ramsey parameters have \(t\ge r+1\), since on \(r\) points the \((r-1)\)-edges can receive two colors and \(M-1\ge r\). Thus the binomial coefficient is at least \(r\).
* Line 73 claims \(Z^k\ge kZ\) for real \(k\ge1,Z\ge2\). At \(Z=2,k=1.5\) it fails. In the induction \(Z\ge4\), so the derivative is at least \(Z(\ln 4-1)>0\). Alternatively the application uses integer increments.

The two base cases and the absorption of \((r-1)\operatorname{tow}(r-3,x_{r-1})+\log_2(2c)\) into the next tower top work. Consequently \(\log^*R_m\le\max(1.5m+5,m+\log^*R+2)\) for 1A. In 1B use \(4R\) in place of \(R\), costing at most one more level since \(R>4\). Both budgets have strict slack. Equal log-stars alone would not order the integers. Here the strict inequalities suffice.

**1A.** The clean solution to line 130 is to ignore extra coordinates when \(n<m_0\). This preserves privacy and interiority because the larger hull contains the smaller. Under the contradiction hypothesis \(\ln(sR/(2m_0))>2\varepsilon\), so for the padded sample \(k=1\) satisfies (1). For \(n\ge m_0\) the ceiling bound is strict. This also handles \(n=1\) without the unjustified claim that large \(L\) alone beats arbitrary \(e^\varepsilon/s\).

The sorted block ranks are fixed. Moving two consecutive ranks costs at most \(2k\) replacements even when the moved pair overlaps the old pair. The terminal color costs one block. The exact geometric sum gives \(\delta_{2k}\le e^{2k\varepsilon}/R\le s/(2m)\). Each disjoint event therefore has probability at least \(e^{-2k\varepsilon}s/(2m)\ge1/R\) under the **same** reference law. There are \(\lceil R\rceil+2\) events. I find no independence assumption or invalid cancellation. For line 125, put \(u=\ln(sR/L)\ge\ln 2+4\varepsilon\). Then \(u-\ln(2m_0/L)-2\varepsilon\ge u-\ln(4/3)-2\varepsilon\ge u/2\), and \(m_0=\Theta(L)\).

**Counterexample to line 179.** Take sufficiently large \(N\), \(n=N\), \(\varepsilon=N^{-2}\), \(\beta=1/4\), \(R=100L\). A constant output of 1 on every database is pure private and succeeds on every distinct input, which must be a permutation. Yet \(m_0=\Theta(L)\) and line 123 demands \(n=\Omega(N^2 L)\). Even \(n=\lfloor N/2\rfloor+1\) works with a fixed median. Nothing in 1A guarantees \(k\le\sqrt N\). Restrict the extension to candidate counterexamples with small enough block width, or cap the lower bound. For fixed-parameter Corollary 1 the contradiction hypothesis gives \(n=O(L\ln L)\), so the block embedding costs at most one level for large \(N\). Use the entire last occupied block as the terminal event. For the tiny-sample packing step use disjoint intervals of \(n\) consecutive distinct records, giving \(\lfloor N/n\rfloor\) alternatives. These fixes preserve the distinct-input asymptotic result.

## 2. Corollary 1 and the quantifiers

Line 192 infers \(\log^*R\le\log^*(n^{1+\gamma})\) from \(R\ge n^{1+\gamma}\). Taking \(R=N\) exposes the error. After the valid small-sample packing argument, **relax privacy** to \(\bar\delta=\varepsilon/n^{1+\gamma}\). The algorithm satisfies this weaker guarantee. The cap was used already. Under the proposed small-\(n\) hypothesis, \(\log^*(\varepsilon/\bar\delta)=O(\log^*L+1)\) for fixed parameters. Thus \(m_0\ge L/2\) eventually. If \(n<m_0\), use \(m=n\) and \(sn^\gamma/2\ge2e^{2\varepsilon}\). Otherwise line 195 yields at least
\[
\frac{L}{4\varepsilon}\left[\gamma\ln(L/2)-\ln(2/s)-2\varepsilon\right]
>\frac{\gamma L\ln L}{8\varepsilon}
\]
eventually. This supplies the missing strict contradiction.

The extra logarithm is real. It comes from the residual factor \(n^{1+\gamma}/m\) after paying for the color. It does **not** follow for arbitrary inverse polynomials. Outputting a uniformly sampled input is \((0,1/n)\)-DP and always succeeds. At \(n=1\), \(\delta=\varepsilon\) is not automatically at least one as line 335 says. Keep the cap or a sufficiently-large-sample convention. For fixed \(\varepsilon<1\), \(1/n^2\) eventually fits any fixed \(0<\gamma<1\), not necessarily \(\gamma=1\). The uniform finite bound contains \(\ln(sR/L)\), not an unrestricted \(\ln(1/\delta)\).

Line 337 is false. Set \(N=\operatorname{tow}(L,1)\), \(R=\operatorname{tow}(L-7,1)\), \(\varepsilon=1/2\). Then \(\ln(1/\delta)=o(\ln N)\), even though the displayed log-star condition holds. The CLNSS interior-point upper bound \(O(L\log^2(1/\delta)/\varepsilon)\) is itself \(o(\log N)\) here. A pure-DP lower bound cannot simply be imposed on an approximate-DP algorithm.

## 3. Theorem 1B

The padding atom works even at \(\alpha=1/4\) when its mass vanishes. An exterior threshold incurs error at least \(2\alpha\). The color averages over both sources of randomness. For \(t\ne1\) both changed slots differ, including across the label boundary, and the slot count has the claimed binomial law. At \(t=1\) Hamming distance is identically zero. Define the binomial variable as the number of hits on the two slots, which dominates distance for all \(t\). Conditioning on slots before applying privacy is legitimate. Removing the good-event indicator from a nonnegative reference probability only enlarges the bound. The two losses of \(1/(4m)\), the strict ceiling inversion and the \(8eB\alpha\varepsilon\) denominator check out.

**Complete line 247.** With the specified \(B\), choose \(n_*\ge10\) large enough that
\[
(\gamma/2)\ln n_* > 9\alpha\varepsilon Be+\varepsilon+(1+\gamma/2)\ln4.
\]
One can use \(1/4\) in place of \(\alpha\) here for uniformity. Take \(\delta_0\le\min\{\varepsilon/8,(3/8)(e^\varepsilon-1)e^{-\varepsilon n_*}\}\). For each disjoint pair \(a<b\) above 1 give each labeled endpoint mass \(2\alpha\) with labels 0 and 1, and pad at 1. Success requires a cut in \([a,b)\). Compare every realized sample to the same fixed database at distance at most \(n_*\). Success forces reference mass at least \((3/8)e^{-\varepsilon n_*}\) per pair for \(n\le n_*\), impossible for large \(N\).

Fix an even \(m_* = 2\lfloor L/4\rfloor\). Relax to \(\bar\delta=\varepsilon/\min(n,m_*)^{1+\gamma}\). Now \(m_*\) is admissible eventually regardless of how small \(\alpha\) or \(\delta\) is. Below \(m_*\) use \(m=2\lfloor n/2\rfloor\) so \(\mu\le9\alpha\) and the displayed inequality contradicts line 245. At or above \(m_*\) the bracket in line 207 is at least \((\gamma/2)\ln m_*-(1+\gamma/2)\ln4-\varepsilon\). This proves the simultaneous scaling. Line 16 should retain the finite theorem's hypotheses, constants inside the logarithm and \(1/B\) dependence.

**A shorter independent argument.** This also removes the Chernoff penalty for bounded \(\varepsilon\). For a fixed output event and fixed other records write \(f(z)\) for its probability on replacing one record by \(z\). Privacy implies \(\max f-\min f\le(e^\varepsilon-1)\min f+\delta\). The two one-record laws \(P,Q\) share mass at least \(1-p\), \(p=8\alpha/m\). Hence
\[
E_P f\le [1+p(e^\varepsilon-1)]E_Q f+p\delta.
\]
Integrate over the other independent records and change one marginal at a time. With \(a=1+p(e^\varepsilon-1)\), the resulting additive loss is \(\delta(a^n-1)/(e^\varepsilon-1)\). Some disjoint event has reference probability at most \(1/(4R)\), while its own probability exceeds \(3/(4m)\). Thus \(3/(4m)<5a^n/(4R)\), giving, for positive logarithm,
\[
n>\frac{m}{8\alpha(e^\varepsilon-1)}\ln\frac{3R}{5m}.
\]
This is a referee derivation. It independently supports the main claim and the simplified dependence in the introduction for \(0<\varepsilon\le1\). Retain the original argument for large \(\varepsilon\) where this estimate can be weaker.

## 4. Theorem 2

The forest proof is correct modulo the stated quotient. XOR preserves Littlestone dimension by swapping child subtrees wherever the reference bit is one. It preserves privacy and proper learning by pointwise transformation of labels and predictions. Reverse the chain order to match the increasing convention of line 201. This gives all cuts on \(d_L\) points after shifting, and hence on \(d_L-1\) points as well. Invoke 1B only when its domain and \(m_0\) hypotheses hold.

**The missing implication.** Line 266 proves \(\mathrm{TD}(\mathcal H')\ge d_L\), whereas line 258 concerns \(\mathcal H\). Under the verifier's nonempty-prefix definition, \(\mathcal H=\{100,010,110,011\}\) has VC one, Littlestone dimension two and TD two (no all-ones row). XOR by 100 gives \(\{000,110,010,111\}\) with TD three in coordinate order 2,1,3. There is no XOR invariance. The shifted reduction alone is sufficient for privacy.

**Repair proving a stronger unshifted statement.** Write \(d=d_L\). At the root point \(x\) of a shattered depth-\(d\) tree split the original class into sides \(H_0,H_1\). In each side follow a path of length \(d-1\) as follows. Every queried point \(y\) splits the current version space, hence splits that side. The entire opposite side must be constant on \(y\), else \(x,y\) are shattered. Follow the bit opposite that constant. The set \(A_y\) of all hypotheses taking the chosen bit is contained in the current root side. Along this path these sets strictly decrease. For an earlier and later query, the chosen/chosen pair occurs at the leaf, chosen/other occurs at the later split, and other/other occurs on the opposite side. VC one forbids other/chosen. This proves strict containment.

Complement the sets on side zero and leave the sets on side one unchanged. Together with \(H_1\) they form a strict chain of \(2d-1\) nonempty proper subsets of \(\mathcal H\), each a positive column or a complemented positive column. At least \(d\) have the same orientation. Complement all selected sets if needed and order the resulting positive columns by decreasing inclusion. Strict differences and the two extremes realize every prefix including the empty one. Nestedness excludes every other labeling. This proves even the unshifted full threshold restriction on \(d\) points. Credit the existing VC-one tree characterization separately.

## 5. Proposition 5.1

The VC argument works. The omitted Littlestone proof uses \(N\) hypotheses for the upper bound and binary search among the first \(2^{\lfloor\log_2N\rfloor}\) candidates using queries \([1,b]\) for the lower bound. This same restriction, ignoring the constant endpoint when needed, connects the proper problem to thresholds.

The CDF identity is exact, including the strict right-endpoint inequality. CLNSS Theorem 3.9 is a PAC result. It does not by itself release four empirical CDFs. Use the interior-point guarantee immediately preceding it and **corrected** BNSV v2 Theorem 4.6(2), Remark 4.8. For each of the four databases send wrong-label rows to sentinel \(N+1\), retaining fixed length. Evaluate the right-endpoint CDF at \(y-1\), using zero at 0. Allocate one fourth of the privacy budget and one eighth of the failure budget per release, converting adjacency conventions with constant slack if needed. Drop the private additive constant \(n_0\) from the objective.

Line 285 spends all \(\alpha\) on empirical optimization. Use \(\alpha n/16\) per CDF. The score error is at most \(\alpha n/4\), and the maximizer loses at most \(\alpha n/2\). Uniform deviation \(\alpha/4\) then suffices for agnostic excess error \(\alpha\). For realizable data the same procedure has empirical error at most \(\alpha/2\). A relative VC bound gives the claimed faster rate. Directly, for the sets of mistakes (VC two), take an independent ghost sample. If a selected hypothesis has risk above \(\alpha\), its ghost error exceeds \(3\alpha/4\) with probability at least one half for \(n\ge C/\alpha\). Given the pooled sample, randomly split in half. For any mistake pattern witnessing these two empirical inequalities the first half contains at most 40% of its total mistakes, and there are at least \(3\alpha n/4\) total mistakes. A hypergeometric tail and a union bound over \(O(n^2)\) patterns give failure \(O(n^2)e^{-\Omega(\alpha n)}\). This supplies the missing realizable proof. State \(0<\varepsilon\le1\) or retain the nonprivate terms separately as \(\varepsilon\) grows. The two upper bounds alone do not prove equality of optimal proper and improper complexities. For a lower comparison use the threshold restriction and the applicable improper lower bound.

## 6. Theorem 3

The minimum-of-two LCA identity is correct, including ties. Deleting an interior point deletes the larger depth with multiplicity. Contraction composes for **multiset replacement distance**. A sorted output vector with ordinary coordinate Hamming distance need not have this property. For instance at height 2, replacing a zero in \((0,0,1)\) by 2 changes sorted depths from \((1,2)\) to \((0,1)\).

Line 304 is false for \(N=4,m=r=2\). Every output is empty, with sensitivity zero, even though \(r=\log^*N\). For \(r>m\) the iteration lacks a definition. Require \(1\le r<m\) and specify worst-case sensitivity. Compare all zeros with one zero changed to 1. After each step the first output is constant at that step's height, the second has one value strictly below that height with all other values equal to it. This persists while an output remains, certifying equality. The height recurrence is correct, though height two is a fixed point.

The run count is valid for nonempty samples. For empty samples subtract the indicator of nonemptiness instead of 1 in the boundary count. The difference identity still holds. Independent node hits follow from disjoint sets of sampled records. A group with \(k\ge2\) hits contributes \(k\) to the sum of removal effects and \(k-1\) to the function, so factor two is attained at two hits. The cited book Theorem 6.12 treats ordinary self-bounding. Use [Boucheron–Lugosi–Massart, 2009, Theorem 1](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/690/690-2335-1-PB.pdf) instead. With \(a=2,b=0,c=5/6\), the upper denominator is \(4\mu+5\lambda/3\), stronger than stated, and the lower one is \(4\mu\) for \(0<\lambda\le\mu\). Larger lower deviations are impossible. Handle \(\mu=0\) deterministically. These are Bernstein-type bounds. Avoid implying a full Poisson moment bound from the displayed tails.

For integer trimming, delete the changed record from both datasets. The common \(n-1\) records at ranks \(t+1,\ldots,n-t-1\) stay inside both trimmed samples since insertion moves a rank by at most one. This proves the claimed contraction. Equality on a nontrivial domain follows from a sample with \(t\) zeros and the rest ones versus one additional zero.

## 7. Live literature audit, 16 December 2026

**The largest factual error is lines 24–25, 33, 39–40 and 350–360.** [Uri Stemmer and Eliad Tsfadia, Refuting the Log-Star Conjecture for Private Learning](https://arxiv.org/abs/2611.39890) exists. It was submitted November 29, revised December 13. [Version 2, Theorems 1.1 and 1.2, pp. 1–2](https://arxiv.org/pdf/2611.39890v2) gives two different results.

* Finite classes of VC at most two and Ldim at most \(L\) require \(\Omega(L\log L)\) samples even for improper realizable learning at accuracy and failure probability 0.1 and privacy \((1,1/(2n^{1.1}))\). Footnote 1 discusses replacement privacy and the weaker inverse-linear regime. This matches the general order in this regime. The advertised VC-two chasm in Ldim and the proposed general removal of \(\log L\) are untenable here. Do not extrapolate to fixed positive delta.
* The separate cardinality result gives \(\Omega(\log\log\log|H|)\). It does not establish \(\Omega(\log|H|)\). The [Nissim–Stemmer–Tsfadia COLT 2026 paper](https://proceedings.mlr.press/v336/nissim26a.html) is real. Distinguish its cardinality question from the dimension question.

Other citation checks follow. All identifiers in the manuscript were opened live.

| Source | Finding |
|---|---|
| [Bun–Nissim–Stemmer–Vadhan, 1504.07553](https://arxiv.org/abs/1504.07553) | Correct problem and historical lower bound. Use [v2, Theorem 4.6](https://arxiv.org/pdf/1504.07553v2) for the corrected release reduction. |
| [Alon–Livni–Malliaris–Moran, 1806.00949](https://arxiv.org/abs/1806.00949) | Correct improper lower bound. Theorem 1 uses fixed privacy epsilon 0.1 and delta of order at most \(1/(m^2\log m)\). |
| [Kaplan et al., 1911.10137](https://arxiv.org/abs/1911.10137), [COLT 2020](https://proceedings.mlr.press/v125/kaplan20a.html) | Correct exponent 1.5 up to logarithmic factors. |
| [Cohen et al., 2211.06387](https://arxiv.org/abs/2211.06387), [STOC 2023](https://acm-stoc.org/stoc2023/toc.html) | Correct RSC and threshold results. [Section 4.3](https://arxiv.org/pdf/2211.06387) displays a cumulative lower bound with exponent \(\log^*|X|-C\log^*\log^*|X|\) and a cleaner quasi-concave corollary. Quote the precise version or use soft notation. |
| [Yan, 2505.06581v2](https://arxiv.org/abs/2505.06581) | Correct. Theorems 1–2 distinguish improper and proper, the latter with an additional accuracy term. Section 1.3 credits [Ben-David, 1507.05307](https://arxiv.org/abs/1507.05307) for the tree structure. |
| [2004.01850](https://arxiv.org/abs/2004.01850) | Wrong paper, on stochastic fixed points. Replace with [Bun–Livni–Moran, 2003.00563](https://arxiv.org/abs/2003.00563), Theorem 1, doubly exponential. |
| [Ghazi et al., 2012.03893](https://arxiv.org/abs/2012.03893), [Lyu, 2510.00076](https://arxiv.org/abs/2510.00076) | Correct sixth and fifth powers up to logs. Lyu's submission date is September 30, 2025. |
| [Moran–Yan, 2610.23160](https://arxiv.org/abs/2610.23160) | Theorems 1 and 3 give the stated dimension dependence with other parameters fixed. Subspace complexity includes a \(\log(1/\delta)\) factor. Keep this explicit when delta varies. |
| [Terry, 2612.17912](https://arxiv.org/abs/2612.17912) | Theorem 1.1 confirms the sixth-power upper bound. Specify the convention for threshold matrices. |
| [Erdős–Rado](https://old.renyi.hu/~p_erdos/1952-02.pdf), [BLM book, Theorem 6.12](https://www.hse.ru/data/2016/11/24/1113029206/Concentration%20inequalities.pdf#page=185) | The selection method is classical. Treat the explicit constants as the authors' calculation. The concentration citation needs the replacement in §6. |

The argument about alternating improper outputs correctly identifies a failure of this packing proof. It does not establish an impossibility of other proofs. Delete the purported general necessary conditions at lines 355–358. Small positive disagreement does not imply zero error. A large fixed-distribution subfamily need not exhaust the hard instances. One atom of mass 1/2 plus an arbitrarily diffuse remaining half defeats the asserted support-recovery implication even without privacy.

## 8. Reproducibility and recommendation

I ran `python3 verify.py` in the manuscript directory. All six groups passed, exit 0. Test 2d specializes to equality in the delta constraint. Test 3c checks a few chosen scales. Test 4 cannot prove XOR invariance. Test 5b samples 200 cases with \(m\ge6,r\le3\) and checks only an upper bound on replacements. Test 6a checks block geometry without ensuring that enough blocks fit. Test 6c is a variance experiment. None certifies the literature or a universal theorem.

Independent Python runs in [/tmp/neon_astra/attack.py](/tmp/neon_astra/attack.py) and [/tmp/neon_astra/extra.py](/tmp/neon_astra/extra.py) imported no manuscript code. They checked 504 pool recurrences, 4,858 nonempty binomial tails, 7,608 rational mixture inequalities, all 116, 1,928 and 44,880 VC-one classes on 3, 4 and 5 points respectively, interval dual Ldim for 4 through 14, 76,692 iterated deletion comparisons, 3,645 occupancy tail comparisons and 76,470 trimming comparisons. The XOR witness and empty-iterate counterexample above were reproduced. Numerical tail checks are corroboration only. The temporary scripts are scratch artifacts.

Audited SHA-256 values before and after review:

```
197f9779228b8fb2ea284f76a03944d681cc85fcff131320c6f1a1240cc2a449  SOLUTION.md
b1b7ac8045ffdec0d22883b3fc3af079f57cd23f09948e08ef7aa81a8d36af7b  verify.py
```

**Recommendation.** Resubmit a narrower paper centered on the Ramsey packing and proper-learning consequences. Repair the statements and attribution before claiming a breakthrough. The strongest counterexamples here invalidate ancillary claims. They do not refute the fixed-parameter superlinear lower bound.
