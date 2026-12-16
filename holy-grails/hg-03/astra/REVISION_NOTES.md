# Revision Notes (Response to `REFEREE_NEON.md`)

All four required minor revisions from [REFEREE_NEON.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/REFEREE_NEON.md) were applied to [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md) without modifying `REFEREE_NEON.md` or `verify.py`:

1. **Explicit finite-$d$ preconditions (§2, §3):**
   - Stated $m \ge 4$ and $\binom{d}{k} > q/8$ explicitly in the §2 Theorem statement and referenced them at equation (2) and at the end of the proof ([SOLUTION.md:78-89](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md#L78-L89)).
   - Stated $q > 9$ (in particular $d \ge 4, k \ge 3$) and $0 < \alpha \le 1/16$ explicitly in the statement of (5), along with $m \ge 4, \binom{d}{k} > q/8, q > 9$ when combining with §2 ([SOLUTION.md:132-137](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md#L132-L137)).
2. **Paper 1's rational ellipsoid solver vs. Rule 3 and strictly interior completions (§2):**
   - Expanded "Why the qualification matters" to note explicitly that Paper 1's Turing-machine solver (rational ellipsoid method with $LDL^\top$ separation and radial shrinkage, lines 1068–1086) is not proven to satisfy Rule 3, and that strictly interior full-rank feasible completions $y = (1-\theta)\mu$ (e.g., $(1-\theta)\mathbf{1}$ on all-positive rows) avoid the noiseless identical-row failure while violating Rule 3 ([SOLUTION.md:104](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md#L104)).
3. **Upfront $U_t = \varnothing$ handling and the $b < 1/36$ cliff of (6) (§4):**
   - Clarified upfront in §4 that empty-subset queries $U_t = \varnothing$ are publicly simulatable at zero budget cost and preserve all martingale and Walsh-envelope invariants if kept in the transcript ([SOLUTION.md:157](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md#L157)).
   - Added an explicit "Regime cliff at $b=1/36$" note flagging that (6) is vacuous for $b \ge 1/36$, suffers polynomial exponent loss $N^{18b}$ for fixed $b \in (0, 1/36)$, and requires $b = O(1/\ln N)$ to retain $\widetilde{\Omega}(\sqrt{N/b})$—covering negligible-$\delta$ DP ($\delta \le d^{-\Omega(k)}$) but not constant $\delta$ at $\varepsilon = \Theta(1)$, unlike §5 ([SOLUTION.md:172](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md#L172)).
4. **Classical literature positioning (§1, §4):**
   - Cited Grigoriev (2001) and Schoenebeck (FOCS 2008) alongside Kothari, Mori, O'Donnell and Witmer (STOC 2017) for the equivalence-class Positivstellensatz/Lasserre construction in §1 ([SOLUTION.md:44](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md#L44)).
   - Cited Kearns (1998), Kasiviswanathan et al. (FOCS 2008 / SICOMP 2011), and Feldman, Grigorescu, Reyzin, Vempala and Xiao (JACM 2017) in §4, contrasting adversarial-tolerance population SQ bounds with pathwise-budgeted Gaussian/pure-DP empirical sum-query channels ([SOLUTION.md:174](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-03/astra/SOLUTION.md#L174)).

## Verification
- `python3 verify.py` ran synchronously in the `hg-03/astra` directory and exited `0` (all 8 finite checks passed).
- `REFEREE_NEON.md` was left completely unmodified.
