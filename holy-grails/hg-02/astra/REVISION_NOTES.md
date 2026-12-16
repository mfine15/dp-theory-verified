# Revision Notes (Response to `REFEREE_NEON.md`)

All minor revisions requested in [REFEREE_NEON.md](holy-grails/hg-02/astra/REFEREE_NEON.md) have been applied to [SOLUTION.md](holy-grails/hg-02/astra/SOLUTION.md) and [verify.py](holy-grails/hg-02/astra/verify.py) without modifying `REFEREE_NEON.md`.

## Summary of Changes

1. **Literature audit ([SOLUTION.md:90](holy-grails/hg-02/astra/SOLUTION.md#L90)):** Added Shvets, *Uniform Rényi Privacy Amplification by Shuffling* (v2, Nov 9, 2026, `doi:10.5281/zenodo.24088069`), noting its scope (common non-adaptive channel under local Rényi/$\chi^2$ budgets, fixed $\alpha > 1$, replacement adjacency) and distinguishing it from Astra's adaptive heterogeneous multi-epoch Gaussian results at $\alpha = O(\log n)$ and $\varepsilon = r\log n$.
2. **Theorem 1 Eq. (2) phrasing ([SOLUTION.md:31-36](holy-grails/hg-02/astra/SOLUTION.md#L31-L36)):** Explicitly clarified that Eq. (2) applies to the worst matched Poisson zero-out RDP (two-sided maximum, also forward alone), and noted that reverse matched Poisson alone lacks the $J_-/n$ tail term because $L \ge 1 - 1/n$.
3. **Unpacked compressed proof steps and Theorem 2 remark:**
   - **§2 replacement $w < 0$ ([SOLUTION.md:166](holy-grails/hg-02/astra/SOLUTION.md#L166)):** Wrote the direct intermediate bound $1 + e^{-w} - 2e^{C-w} \le (e^{-w/2} - 1)^2 \le (e^s - 1)(e^{t'} - 1)$ from $0 < -w/2 < -w = s + t' - U \le \min(s, t')$.
   - **§3 Gaussian interpolation smoothing ([SOLUTION.md:205](holy-grails/hg-02/astra/SOLUTION.md#L205)):** Specified convolution with a smooth nonnegative compactly supported mollifier so first and second derivatives are globally bounded and integration-by-parts boundary terms vanish cleanly against the nonsingular Gaussian density despite exponential growth of $W_i$.
   - **§4 Poisson omitted portion ([SOLUTION.md:235](holy-grails/hg-02/astra/SOLUTION.md#L235)):** Clarified that $O(n^{-4})$ comes from taking expectation after bounding $(W/n)^\alpha \le (W/n)^4$ on $W \le \sqrt{n}$, giving $E_Q[(W/n)^4] = n^{-4}e^{6u^2} = O_u(n^{-4})$.
   - **Corollary uniformity ([SOLUTION.md:38](holy-grails/hg-02/astra/SOLUTION.md#L38), [SOLUTION.md:241](holy-grails/hg-02/astra/SOLUTION.md#L241)):** Explicitly stated uniformity for all finite real $\alpha \ge 1$ and all integers $E \ge 1$ (noting that $E \ge 1$ factors out identically in all three regimes).
   - **§6 TV error constants ([SOLUTION.md:311-315](holy-grails/hg-02/astra/SOLUTION.md#L311-L315)):** Explicitly stated the $1/2$ factor converting $L^1$ to TV ($ds \to ds/2$) and that the fallback point lies outside $[-B, B]^d$ (keeping overflow disjoint from the box).
   - **Theorem 2 $a_n$-invariance remark ([SOLUTION.md:53](holy-grails/hg-02/astra/SOLUTION.md#L53)):** Added a brief remark that strict convexity of $A_d$ puts each $I_{d,k}(t)$ saddle strictly in the interior $x_i = r/k > 0$, making (3)–(4) asymptotically invariant ($1 + o(1)$) to any cut with $\log a_n \in (\omega(\ell^{1/2}), o(\ell))$ (indeed any $a_n \ge 1$ with $\log a_n = o(\ell)$).
4. **Hardened `verify.py` ([verify.py:36-74](holy-grails/hg-02/astra/verify.py#L36-L74), [verify.py:435-660](holy-grails/hg-02/astra/verify.py#L435-L660)) & Verification Record ([SOLUTION.md:341](holy-grails/hg-02/astra/SOLUTION.md#L341)):**
   - Replaced the fixed `[-24, 24]` grid in `tilted_logJ` with a log-space quadrature grid centered at the unique concave saddle $z^* \in (-(\alpha-1)u, 0)$ with curvature-aware step size and tail bracketing, preventing clipping and floating-point underflow above $\alpha = \ell/(2u^2)$.
   - Added `check_hardened()` (using an isolated RNG so all prior printed outputs reproduce identically) covering: 3-phase $j_+(c)$ validation of `tilted_logJ` at $\ell = 100, 400$ against independent direct quadrature, the 3D §2 variance ceiling across all three replacement regimes, 2D §3 target-slot log-covariance optimization on hinge and power tests, integrated Eq. (10) via exact $n!$ permutation marginalization at $n = 3$, and $n = 3$ Bellman control against all $3^7 = 2,187$ adaptive decision trees.

## Verification

- Synchronous execution of `python3 verify.py` completed with **exit code 0** (`PASS`).
- `REFEREE_NEON.md` was left completely untouched.
