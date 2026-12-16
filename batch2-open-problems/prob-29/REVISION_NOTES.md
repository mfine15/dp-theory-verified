# Revision Notes (Round 1 -> Round 2): Open Problem #29

We thank the referee for an unusually thorough, constructive, and technically sharp audit. Every P0, P1, and P2 finding in `REFEREE_FABLE.md` has been addressed in full. Below is a point-by-point summary of all changes made to `SOLUTION.md` and `verify.py`.

---

## Structural Reframing

Following the referee's recommendation, `SOLUTION.md` has been reframed honestly as a focused paper centered on **Theorem 1** (with **Corollary 1.1** and **Theorem 2** as its main consequences), clearly separating our primary contribution from secondary/companion results (demoted to Propositions 3, 4, and 5a, plus Corollary 4.1 and Theorem 5b), with full attribution to prior work and sober academic prose throughout.

### Numbering Map (Round 1 -> Round 2)
- Lemmas 1.1, 1.2, 1.3, Theorem 1, Corollary 1.1, Theorem 2: **unchanged**.
- Theorem 3a -> **Proposition 3** (stochastic agnostic private online classification).
- Theorem 3b -> **removed** (superseded by Li–Wang–Ye `arXiv:2510.00574`, Thm 1.2; noted in a short remark).
- Theorem 4 -> **Proposition 4** (reframed as a simple $\log T$-free proof of the known KMS+21 DP-FTRL rate, with $k$-user-level extension).
- Corollary 4.1: **unchanged** (complete Gaussian MGF proof added).
- Theorem 5a -> **Proposition 5a** (credited to Agarwal–Singh 2017, Thm 3.4, stated for Padded Gaussian Binary Tree + FTRL).
- Theorem 5b: **unchanged** (replaced with a complete, gap-free, all-$\eta$ level-1 dyadic attack covering both unpadded and padded Binary Tree + FTRL).

---

## Point-by-Point Responses to P0 Findings

### P0-1: Theorem 4 (now Proposition 4) & Kairouz et al. (ICML 2021)
- **Fix:** Added **Kairouz, McMahan, Song, Thakkar, Thakurta & Xu (ICML 2021, `arXiv:2103.00039`, Theorem 5.1)** to the executive summary, summary table, §1.2, §5, and §7.
- Retitled Theorem 4 to **Proposition 4 (Log-$T$-Free Proof of the KMS+21 Adaptive Non-Smooth DP-OCO Rate, with $k$-User-Level Extension)**.
- Deleted all claims of "breakthrough", "strictly beats", and "strictly improving the state of the art", and explicitly noted that the $\varepsilon T = d^{3/2}$ crossover against AKLT24/AKST24 and the combined $\min$ in §7 item 1 are already recorded in AKLT24 Table 1 and AKST24 Table 1.
- Accurately stated what survives: a short $\log T$-free proof with explicit constants, $O(d)$ per-round work, and a $k$-user-level extension (matching group privacy in the worst case and improving by $k^{1/4}$ when each user contributes at most once per block).

### P0-2: Theorem 1 vs. Li–Ye (`arXiv:2610.29575`) and AFKT23 Theorem 11
- **Fix:** Accurately quoted **Li & Ye (NeurIPS 2026, `arXiv:2610.29575`, Theorem 1.3 / C.6)** with its full $\Omega(\min(T, \frac{\sqrt{T}}{\varepsilon \log T}))$ adaptive lower bound for $N \ge 2T$, $\varepsilon \le 1$, $\delta \le T^{-3}$, holding even at $L^\star = 0$.
- Added **AFKT23 (COLT 2023 Thm 11 / arXiv v3 Thm 6)** ($\Omega(\frac{\sqrt{T\log N}}{\varepsilon\log^{3/2} T})$ in the small-$\varepsilon$ regime) alongside COLT Thm 9 / arXiv v3 Thm 4 in §1.2 and in a new direct comparison table in §3.
- Replaced "completely close this gap" and the misleading $\varepsilon = T^{-1/4}$ showcase with an accurate statement of Theorem 1's genuine novelty: pinning down the **linear $\log N$ dependence** up to $\sqrt{\log(1/\delta)}$ for $N \ge T^{1+\Omega(1)}$ (gaining $\sim \log(N/T)\log T$ over Li–Ye Thm 1.3), removing the $1/\log T$ loss, relaxing $\delta \le T^{-3}$ to $\delta \le \varepsilon/(4\sqrt{T})$, and giving explicit constants (while noting that Li–Ye Thm 1.3 holds at $L^\star = 0$ whereas ours has $L^\star \approx T/2$, so neither theorem strictly dominates the other).

### P0-3: Theorem 3b & Li–Wang–Ye (`arXiv:2510.00574`, Thm 1.2)
- **Fix:** Accurately reported **Li, Wang & Ye (Oct 2025, `arXiv:2510.00574`, Thm 1.2 / Cor. E.13)** in §1.1, §4, and §7: oblivious $O(\sqrt{d_L T\log T}) + \tilde{O}_{d_L}(T^{1/3}/\varepsilon^{2/3})$ and adaptive $\tilde{O}(d_L\sqrt{T}/\varepsilon) + \tilde{O}_{d_L}(T^{1/3}/\varepsilon^{2/3})$.
- **Deleted Theorem 3b** as superseded (retaining only a brief parenthetical remark noting why block-uniform subsampling's $\sqrt{T/\varepsilon}$ is superseded by Li–Wang–Ye's $T^{1/3}/\varepsilon^{2/3}$ whenever $\varepsilon T \ge 1$).
- Rewrote **§7 Open Question 2** (comparing our Theorem 2 directly against Li–Wang–Ye's $\tilde{O}(d_L\sqrt{T}/\varepsilon)$ improper adaptive bound) and **§7 Open Question 3** (acknowledging Li–Wang–Ye already achieve the $T^{1/3}/\varepsilon^{2/3}$ rate in $T, \varepsilon$, isolating the remaining open problem of reducing dual-dimension dependence to $\mathrm{poly}(d_L)$).

### P0-4: Theorem 5b Proof Gap & `verify.py` Check 6 Bug
- **Proof completely repaired (all $\eta > 0$, zero gaps):** Replaced the level-2 difference attack with an exact **level-1 dyadic persistence attack** $\mathcal{B}_{\text{dyad}}$ on blocks of length $4$: set $g_{4m+1} = g_{4m+2} = g_{4m+3} = 0$ and $g_{4m+4} := \operatorname{sign}(x_{4m+3})$ (with tie rule $\operatorname{sign}(0) := +1$, a probability-$0$ event).
  - For **every** integer $m \ge 0$ (both odd and even), $\xi_{4m+2}^{\text{tree}} = \xi_{4m}^{\text{tree}} + Z_{1,2m}$ and $\xi_{4m+3}^{\text{tree}} = \xi_{4m}^{\text{tree}} + Z_{1,2m} + Z_{0,4m+2}$, where $Z_{1,2m}$ and $Z_{0,4m+2}$ are strictly independent of $\mathcal{H}_m$ (all nodes in $[1, 4m]$ and prior history).
  - Because $R_T = \sum_t g_t x_t + |G_T| \ge \sum_t g_t x_t$ (fixing the wrong sign on $|G_T|$), we lower-bound $\mathbb{E}[g_{4m+4} x_{4m+4}]$ directly for every $m$ and every $\eta > 0$ via conditional independence of $W_1, W_2$ given $S_m = Y_m + Z_{1,2m}$, 1D Gaussian anti-concentration $\Pr[|y + Z_{1,2m}| \ge \sigma_{\text{node}}] \ge \Pr[|N| \ge 1] > 0.31$ (uniform over all $Y_m \in \mathbb{R}$, eliminating any occupation-time gap at arbitrarily large $\eta$), and the pairing identity $h_v(c) \ge \min(1, c)\, h_v(1)$.
  - The unified proof covers **both** unpadded Binary Tree + FTRL ($\ge \min(0.018\, T, 0.047\sqrt{T\sigma_{\text{node}}})$) and **padded** Binary Tree + FTRL ($\ge \min(\frac{0.0036}{L} T, \frac{0.021}{\sqrt{L}}\sqrt{T\sigma_{\text{node}}})$) for every $\eta > 0$.
- **`verify.py` fixed and hardened (Check 7):**
  - Verifies exact node membership for all $m \in \{0, \dots, 31\}$ (both odd and even).
  - Tests $\mathcal{B}_{\text{const}}$ and $\mathcal{B}_{\text{dyad}}$ across small, balanced, and huge $\eta$—including the referee's exact stress cases $(T=4096, \sigma=20, \eta\sqrt{T\sigma}=10)$ and $(T=16384, \sigma=3, \eta\sqrt{T\sigma}=3000)$—for both unpadded and padded Binary Tree + FTRL.
  - Asserts that $\mathcal{B}_{\text{dyad}}$ alone clears its dyadic lower bound (in both regret and raw loss $\sum_t g_t x_t$), and explicitly verifies **negative controls**: replacing the attack with random $\pm 1$ signs or $g \equiv 0$ fails the dyadic bound by a wide margin.

---

## Point-by-Point Responses to P1 Findings

- **P1-1 (Theorem 1 Step 3 & Corollary 1.1 conditioning):** Applied the one-line repair in both Theorem 1 Step 3 and Corollary 1.1: conditional $(\varepsilon,\delta)$-indistinguishability for every fixed $(u, X_{-t}, X_t, X'_t)$ (resp. $(u, X_{-I_u}, X_{I_u}, X'_{I_u})$) with identical mixing laws implies **unconditional** $(\varepsilon,\delta)$-indistinguishability, and Lemma 1.3 is applied once unconditionally with $\mathbb{E}[S'_t] = 0$. All constants are unchanged.
- **P1-2 (Corollary 1.1 "tight"):** Dropped "tight" from Corollary 1.1 everywhere and added an explicit remark noting the $\sqrt{k}$ gap against MWU + group privacy ($O(\sqrt{T\log N} + \frac{k\sqrt{T\log(1/\delta)}\log N}{\varepsilon})$), also listed as Open Question 4 in §7.
- **P1-3 (Theorem 3a -> Proposition 3):**
  - Replaced $\sqrt{d_L T}$ with $\sqrt{\mathrm{VC}(\mathcal{C})\cdot T}$ (noting $\mathrm{VC}(\mathcal{C}) \le d_L$).
  - Replaced the misattributed Alon–Beimel–Moran–Stemmer (2020) Thm 2.4 with **Li, Wang & Ye (COLT 2025, Thm 3.6)** (as used in Moran–Yan, Appendix B).
  - Added the explicit $O(\sqrt{\mathrm{VC}(\mathcal{C})\cdot T})$ uniform-convergence term converting from population-optimal $c^\star$ to best-in-hindsight comparator.
  - Restricted the matching lower-bound statement to worst-case classes with $\mathrm{VC}(\mathcal{C}) = \Theta(d_L)$, explicitly noting counterexamples (e.g., thresholds) and citing **Dharangutte & Sanyal (`arXiv:2610.41980`)**.
- **P1-4 ("Three-way separation"):** Retracted "three-way separation" everywhere; reframed Section 4 accurately as upper bounds across three adversary models plus a two-way separation for proper learners on finite classes (building on AFKT23).
- **P1-5 (Corollary 4.1 proof):** Replaced the $\|\cdot\|_\infty$ sketch with a complete, self-contained **Gaussian MGF + Jensen + Hoeffding** proof yielding exact constants $4\sqrt{T\ln N} + 6(2\ln(1.25/\delta))^{1/4}\frac{N^{1/4}\sqrt{T\ln N}}{\sqrt{\varepsilon}}$ with no $\sqrt{\log N}$ loss.
- **P1-6 ($N = \Omega(T)$ necessity):** Narrowed the necessity statement to $N = \tilde{\Omega}(1/\varepsilon^2)$, noting that no condition $N = o(T/\mathrm{polylog}\,T)$ can suffice uniformly across all $\varepsilon \in [1/\sqrt{T}, 1]$.
- **P1-7 (Theorem 5a -> Proposition 5a):**
  - Credited **Agarwal & Singh (ICML 2017, `arXiv:1701.07953`, Thm 3.4)** directly and stated Proposition 5a for **Padded Gaussian Binary Tree + FTRL** (so Proposition 5a and Theorem 5b exhibit an oblivious-vs-adaptive separation for the *exact same algorithm*, natively covering all $d \ge 1$).
  - Added a self-contained online-to-batch reduction proving the matching $\Omega(\sqrt{T} + \min(T, \sqrt{d}/\varepsilon))$ oblivious lower bound via **Bassily–Smith–Thakurta (FOCS 2014, Thm 5.3) / Steinke–Ullman (2015)**.
  - Retained the FTPL observation as a short remark crediting **Abernethy, Lee, Sinha & Tewari (COLT 2014)** with the $d = 1$ 2D embedding written out explicitly.
- **P1-8 (`verify.py` hardening):**
  - Rewrote the docstring to accurately reflect what is verified.
  - Check 3: Replaced the single 3-point family with 2,000 random valid $(\varepsilon,\delta)$-DP discrete distributions + 5,000 random $(T, N, k, \varepsilon)$ algebraic checks for Theorem 1 & Corollary 1.1 (removing the tautological $\sqrt{9}=3$ check).
  - Check 4: Multi-seed tests strictly in the positive-LB regime ($\varepsilon \in \{0.05, 0.03, 0.02\}$, zero negative LBs), plus two explicit non-private negative controls: (a) non-private FTL strongly violates Theorem 1's Step-3 privacy fingerprinting inequality while private MWU satisfies it, and (b) a causal 5-epoch non-private FTL learner at $T=3000, N=600{,}000, \varepsilon=0.005$ achieves actual regret strictly below Theorem 1's lower bound across multiple seeds.
  - Added Checks 5 & 6 covering Theorem 2 (exact Littlestone tree shattering), Proposition 3 (doubling-epoch sum), Proposition 4 (5,000-tuple 3-case constant verification + multi-seed BN-OGD simulation), and Corollary 4.1 (Gaussian MGF check + small-$N$ Blocked Noisy Hedge simulation).

---

## Point-by-Point Responses to P2 Findings & Citation Audit

1. **P2-1:** Fixed Theorem 1's "in particular" display to $\Omega(\min(T, \sqrt{T\log N} + \frac{\sqrt{T}\log N}{\varepsilon}))$ so it never exceeds $T$.
2. **P2-2:** Corrected AFKT23's adaptive lower bound $\delta$ condition from $\delta \le 1/T$ to $\delta \le 1/T^3$.
3. **P2-3:** Specified exact AFKT23 numbering: COLT 2023 Thm 9 (= arXiv v3 Thm 4) and COLT 2023 Thm 11 (= arXiv v3 Thm 6).
4. **P2-4:** Corrected AKST24's (`2312.11534`, ICML 2024, full subtitle included) rate to $\tilde{O}(\sqrt{T} + \frac{\sqrt{d}T^{1/3}}{\varepsilon} + \frac{\sqrt{d}T^{3/8}}{\varepsilon^{3/4}})$.
5. **P2-5:** Fixed Proposition 4 Case 2 arithmetic to $(2 + 2\sqrt{2}) D\sqrt{GT}\,d^{1/4}\sqrt{\sigma} < 5 D\sqrt{GT}\,d^{1/4}\sqrt{\sigma}$ (and tightened the final constant from $6$ to $5$, verified over 5,000 random tuples).
6. **P2-6:** Kept $\langle \sum_j \zeta_j, x^{(1)} \rangle$ explicitly in the pathwise inequality of Proposition 4 and dropped it only upon taking expectations.
7. **P2-7:** Changed "has the same privacy loss distribution as" to "is dominated by" in Proposition 4's privacy proof.
8. **P2-8:** Cited **Jain & Thakurta (ICML 2014)** for the adaptive MWU + Advanced Composition upper bound.
9. **P2-9:** Stated plainly that Theorem 2 follows directly from Theorem 1 via the standard experts-to-finite-class embedding.
10. **P2-10:** Removed "breakthrough", "razor-sharp", and all prose exclamation marks.
11. **Citation audit items:** Fixed author list to **Abernethy, Lee, Sinha & Tewari (COLT 2014)** and **Asi, Raman & Saha (ICML 2025, `2503.09889`)**; listed **Lyu (`2510.00076`)** as STOC 2026 and **Li–Ye (`2610.29575`)** as NeurIPS 2026; added conditions $\delta \le \min\{\varepsilon^2, 1/4\}, T \ge (d_L/\varepsilon)^2$ to **Sanyal (`2610.06822`)** and full bound to **Moran–Yan (`2610.23160`)**; clarified **Jain et al. (`2112.00828`)** lower-bound vs. upper-bound models; added missing references (**KMS+21**, **Jain–Thakurta 2014**, **Li–Wang–Ye COLT 2025 & NeurIPS 2024**, **Dmitriev–Szabó–Sanyal COLT 2024**, **Cohen–Lyu–Nelson–Sarlós–Stemmer `2403.00028`**, **Dharangutte–Sanyal `2610.41980`**, **Bassily–Smith–Thakurta FOCS 2014 / Steinke–Ullman 2015**).


---

## Round-2 Polish Summary (Addressing `REFEREE_FABLE_R2.md`)

All five remaining items from `REFEREE_FABLE_R2.md`, the §4.2 clarification, and the optional `verify.py` improvements have been implemented:

1. **R2-1 (P1 — AFKT23 lower bounds hold at $L^\star = 0$):**
   - `SOLUTION.md:96-97`: Updated the §3 comparison table so both AFKT23 entries read **Yes** (by construction, with the $\varepsilon < \frac{\log T}{T^{1/4}}$ caveat for COLT Thm 9 / arXiv v3 Thm 4).
   - `SOLUTION.md:101`: Extended the "neither strictly dominates the other" positioning to cover AFKT23 (COLT Thm 9 & Thm 11) alongside Li–Ye Thm 1.3.
   - `SOLUTION.md:20` & `SOLUTION.md:52-53`: Clarified that Theorem 1 improves AFKT23 COLT Thm 9 & Thm 11 *in rate (for $L^\star \approx T/2$, whereas their constructions achieve $L^\star = 0$)*, and noted the $L^\star = 0$ constructions in §1.2.
2. **R2-2 (P2 — KMS+21 Thm 5.1 / Thm C.1 $\delta$-dependence):**
   - `SOLUTION.md:48` & `SOLUTION.md:253-255`: Corrected KMS+21's bound from $\log^{1/2}(1/\delta)$ to $\log(1/\delta)$, cited Theorem C.1 alongside Theorem 5.1 for the explicit $\log T$ factors, and noted that Proposition 4 sharpens the $\delta$-dependence to $\log^{1/4}(1/\delta)$ (also harmonized in `SOLUTION.md:13,24`).
3. **R2-3 (P2 — Proposition 5a i.i.d. lower bound):**
   - `SOLUTION.md:339` & `SOLUTION.md:344-353` (and `SOLUTION.md:14`): Replaced the fixed-dataset Bassily–Smith–Thakurta citation with a self-contained i.i.d. $\mathrm{Beta}(2,2)$ Stein fingerprinting proof using Lemma 1.1 and Lemma 1.3, establishing $\mathbb{E}[R_T] \ge \frac{1}{32}\min(T, \frac{\sqrt{d}}{\varepsilon})$ for all $\varepsilon \in (0, 1]$ and $\delta \le \frac{1}{8T}$.
4. **R2-4 (P2 — Theorem 5b padded arithmetic):**
   - `SOLUTION.md:407-408` (using Factor 1's `0.317` from `SOLUTION.md:395`): Replaced `0.31` with `0.317` so $(0.317)\frac{0.48}{\sqrt{L}}\frac{0.12}{\sqrt{L}} = \frac{0.0182592}{L} > \frac{0.018}{L}$ (and $(0.317)(1)(0.31) > 0.09$ for the unpadded case).
5. **R2-5 (P2 — Theorem 5b Factor 1 derivative sign):**
   - `SOLUTION.md:394`: Corrected the derivative (and density normalization) to $\frac{d}{dy}\int_{-\sigma}^{\sigma}\frac{1}{\sigma}\phi((x-y)/\sigma)\,dx = \frac{1}{\sigma}(\phi(-1 - y/\sigma) - \phi(1 - y/\sigma))$, which has the sign of $-y$.
6. **§4.2 proper-bound clarification:**
   - `SOLUTION.md:232`: Explicitly named AFKT23's and AKLT24's *proper* oblivious OPE bounds for the two-way separation on finite classes.
7. **`verify.py` improvements (all 7 checks PASS, exit 0):**
   - `verify.py:370-416` (Check 4b): Replaced `best_unburned` with the exact overall minimum `min(cum)` across all experts (tracking pre-play, play-round, and post-burn losses for every chosen expert), expanded to 5 seeds (`[701..705]`), and widened the assertion threshold to `< 0.85 * lb_big` (observed mean `108.4` vs. LB `157.0`).
   - `verify.py:424-458` (Check 5): Removed the tautological `1[ell != 0] == ell` loop and verified genuine Littlestone shattering across all $2^{d_L}$ root-to-leaf paths of the explicit concept class $\mathcal{C} = \{x \mapsto x_i\}$.
   - `verify.py:614-652` & `verify.py:689-700` (Check 7): Added quadrature verification ($< 10^{-10}$) of the Proposition 5a scaled $\mathrm{Beta}(2,2)$ Stein identity, $\mathbb{E}_{u\sim\pi_2}[|u|] = \frac{3}{8}$, 10,000-tuple check of the $\frac{1}{32}\min(T, \sqrt{d}/\varepsilon)$ bound, `0.317 * 0.48 * 0.12 > 0.018`, and finite-difference verification of the Factor-1 derivative sign.
