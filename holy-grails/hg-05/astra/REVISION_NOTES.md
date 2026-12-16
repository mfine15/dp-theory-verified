# Revision Notes — Holy Grail #5 (`hg-05/astra`)

1. **Section 6 lower-bound erratum (`SOLUTION.md` lines 178, 185):** Changed `k\sqrt{m}/8` to `k\sqrt{m}/16` so `R <= 16\alpha^2/k^2 <= m/16 = r` holds identically even under deterministic worst-case row noise and adversarial tie-breaking (resolving `REFEREE_NEON.md`).
2. **Upper bound untouched:** Sections 1–5 and the Section 6 upper-bound rate derivation (`\widetilde{O}(\sqrt{n/\varepsilon}+1/\varepsilon)` fixed universe; `\widetilde{O}(\min\{T, T^{1/4}\varepsilon^{-3/4}\})` arbitrary universe) were not modified.
3. **Wording refinements (`SOLUTION.md` lines 5, 22–23, 191, 193):** Qualified opening optimality to the small-`\delta`, constant-success regime, credited JKRSS23 Theorem 1.6 for the `\varepsilon^{-3/4}` dependence, clarified observable output laws for HSS24, and synced Section 7 with `verify.py` (`REFEREE_ASTRA.md` §5).
4. **Deterministic worst-case noise check (`verify.py` `lower_test`):** Updated `\alpha = k\sqrt{m}/16`, asserted `16\alpha^2/k^2 <= m/16`, tested deterministic worst-case row errors `u_1 = W[:,0]` and `u_4 = (W[:,0]+W[:,1]+W[:,2]-W[:,3])/2` under adversarial tie-breaking, and added a regression check showing `k\sqrt{m}/8` fails at `m=16` (`R=3` standard / `R=4` adversarial `> 1`).
5. **Stress-test labeling (`verify.py` `utility_test`):** Labeled the multi-slot tests as synthetic batches and added a legal single-update-per-step toggle stress test firing across levels `[1, 2, 3, 4]` with full potential auditing.
6. **Untouched files:** `REFEREE_ASTRA.md` and `REFEREE_NEON.md` were not modified.
7. **Verification:** `python3 verify.py` ran synchronously and passed with `exit 0` (`ALL CHECKS PASSED`).
