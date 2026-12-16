# Revision Notes (`hg-04/astra`)

Applied all minor revisions requested in [REFEREE_NEON.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-04/astra/REFEREE_NEON.md) to [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-04/astra/SOLUTION.md) (leaving `REFEREE_NEON.md` unmodified) and added matching exact checks to [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-04/astra/verify.py):

1. **Dyadic $p_0 = a/2^k$ threshold-interval coin budget (Sections 1 & 6, lines 24 & 209):** Specified dyadic crossover $p_0 = a/2^k$ (integer $0 \le a \le 2^k$, $k = \mathrm{poly}(n)$) and threshold intervals $[0, a), [a, 2^k)$ in Section 1, and updated the per-draw coin budget in Section 6 from $n^2$ to $k + n^2$ fair coins with floor rounding so TV error stays $\le 2^k \cdot 2^{-(k+n^2)} = 2^{-n^2}$ even when $k > n^2$.
2. **On-demand fresh rows, $h$-bound, and $t'(\tau)$-row simulation (Sections 1, 4 & 5, lines 19, 27, 130–144, 168–172):** Clarified that starting a fresh row is a public tree event determining $t'(\tau) \le t$ started rows from $\tau$, that the at-most-$h$ unrevealed-position bound applies per *started* row, and that the detector, fictitious receiver test, and kernel $K$ run only over the $t'(\tau)$ started rows (ignoring unstarted rows, which neither party accesses and which are independent unused coordinates under $P_{V,\tau}$).
3. **Bob-only output $z$ scope note (Section 6, line 212):** Explicitly noted in *"What it leaves open"* that the oracles follow the asymmetric-output channel interface of Haitner, Mazor, Silbak, Tsfadia, and Yan (CRYPTO 2025) where only Bob receives $z$, and that a public-output functionality giving $z$ to Alice lies outside the barrier since Alice could distinguish the narrow and broad oracles directly from $z$.
4. **Expositional polish (Sections 1, 4 & 7, lines 45, 134, 144 & 258):**
   - Clarified in Section 4 (line 134) that the forced string uses the first $\min(m, s_0)$ extra Alice bits of the actual path (padded to $s_0$ only when $m < s_0$) and stops just before the $(s_0+1)$-th Alice extra bit, capturing all coordinate operations syntactically.
   - Tightened the Section 4 (line 144) posterior mismatch probability bound directly to $\frac{5p_0}{3+2p_0} \le \frac{5}{3}p_0$ (valid for all $p_0 \in [0, 1]$, giving row mean $\le \frac{5}{3}k \le 3k$).
   - Explicitly noted in Sections 1 & 7 (lines 45 & 258) that *"for large $n$"* depends on the fixed $\varepsilon > 0$, exponents, and compiler big-$O$ constants.

## Verification

- Added exact `Fraction` assertions in `check_dyadic` of [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-04/astra/verify.py) checking both $k + n^2$ threshold-interval rounding ($k > n^2$, with an $n^2$-coin negative control) and the $\frac{5p_0}{3+2p_0} \le \frac{5}{3}p_0$ bound.
- Ran `python3 verify.py` synchronously: exited `0` with all 9 test suites passing.
