# Point-by-Point Response to Referee Report (`REFEREE_FABLE.md`)

We thank the referee for an unusually thorough and constructive report. Every issue raised in `REFEREE_FABLE.md` has been addressed in the revised [SOLUTION.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-14/SOLUTION.md) and [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-14/verify.py). Below is a point-by-point summary of all revisions.

---

## Major Required Changes (§5, Items 1–6)

### 1. Theorem 2.2 (Clock-Locked Multi-Well Construction) — **Repaired with Full Proof & Adversarial Verification**
- **Referee issues (§2.2):** The original construction (a) had per-gate bit advantage decaying to $0$ as $n \to \infty$, (b) was not $O(\beta)$-smooth (unbounded $\partial_c^2 F$ in $y$), (c) was not dissipative (negative along $|y_2| \to \infty$ in gate 2's transition window and vanishing as $c \to -\infty$), (d) was not $C^1$ (discontinuous clock gradient at $c = K D_c$), and (e) omitted the smoothness hypothesis $L \lesssim \beta r_w$ ($L/\sigma \lesssim \sqrt{Kn}$).
- **Revision:** We replaced the entire construction and proof in Theorem 2.2 following the referee's suggested reset-in-$z_1$ architecture:
  - Defined an explicit globally $C^2$, $\beta$-smooth, $(\beta/2, b_c)$-dissipative clock potential $U_{\text{clk}}(c)$ with symmetric quintic-integral confinement for $c < -0.5 D_c$ and $c > (K + 0.5) D_c$.
  - Placed the per-epoch one-step coordinate reset inside $z_1$'s loss on **both** datasets via disjoint $C^2$ plateau windows $\chi_j(c)$, a saturated $C^2$ cubic-Hermite reset difference $\Delta V(y)$ (constant for $|y| \ge 5 r_w$), and a saturated $C^2$ linear tilt $\tau(y)$ (constant for $|y| \ge 4 r_w$), while $z_2, \dots, z_n$ see the separable double-well $F_{\text{base}}(c, y) = U_{\text{clk}}(c) + \sum_{j=1}^K V_{\text{dw}}(y_j)$ at all times.
  - Added the explicit hypothesis $0 < L \le \beta r_w$ ($L/\sigma \lesssim \sqrt{Kn}$).
  - Proved rigorously: global $C^2$, global $3\beta$-smoothness (verified $\le 2.048\beta$ even at $L = \beta r_w$), global $(\beta/2, b)$-dissipativity, exact global pairwise gradient difference $\sup_w \|\nabla f(w; z_1^+) - \nabla f(w; z_1^-)\|_2 \le 2L$, zero clock back-reaction and exact history-erasing reset on the high-probability event $E_{\text{good}}$, and an elementary Hölder + Paley–Zygmund proof of $\varepsilon_{\text{nonconvex}}(E, \delta) = \Omega(\sqrt{E}\min(1, L/\sigma))$ with zero decay as $n \to \infty$.
  - Added an explicit **Prior Work & Sensitivity Scope Remark** citing Annamalai ('24, arXiv:2407.06496) and transparently noting that the $2L$-Lipschitz difference holds for the neighboring pair $(z_1^+, z_1^-)$ (matching the sensitivity hypothesis used in convex PABI / label-DP), whereas $\|\nabla f(\cdot; z_1^\pm) - \nabla f(\cdot; z_{\text{base}})\|_2 = O(\beta r_w)$, leaving universal pairwise sensitivity across $\mathcal{Z}$ open.
  - Upgraded Experiment 4 in `verify.py` to test $C^2$ finite differences ($\le 2.22\times 10^{-7}$), worst-case global Hessian ($\le 2.048\beta$), global dissipativity along adversarial rays ($\ge 0.9495\beta$), $n$-independence across $n \in \{40, 200, 1000\}$ (mean per-gate advantage flat at `0.2051, 0.2114, 0.2012`), and $\sqrt{E}$ SNR scaling across $E \in \{1, 2, 4, 8\}$ (`SNR/sqrt(E) = 0.413, 0.417, 0.420, 0.420`).

### 2. False Gibbs Lower Bound $\Omega(\theta\sqrt{\log(1/\delta)})$ — **Corrected Everywhere**
- **Referee issue (§2.1):** The 1D Gibbs pair on $[-R/2, R/2]$ has $|\log(\pi_{\mathcal{D}}/\pi_{\mathcal{D}'})| \le 2\theta$, so it is pure $(2\theta, 0)$-DP ($\varepsilon_{\text{Gibbs}}(\delta) \le 2\theta$ for all $\delta$), making the gap to Theorem 1.2 a full $\log(1/\delta)$ rather than $\sqrt{\log(1/\delta)}$. Also, the $D_\alpha = \frac{2\alpha}{3}\theta^2$ expansion requires $\alpha\theta \ll 1$, not merely $\theta \ll 1$.
- **Revision:** Corrected in all four locations (Executive Summary, Before/After table, Exact 1D Gibbs section, and Audit/Open Problems), added the $\alpha\theta \ll 1$ condition for the Rényi expansion, and added an explicit numerical check in Experiment 2b of `verify.py` verifying $\varepsilon_{\text{Gibbs}}(\delta) \le 2\theta$ at $\delta \in \{10^{-5}, 10^{-10}\}$.

### 3. Theorem 2.3 Framing & Matched-$\mu_{\text{PL}}$ Benchmark — **Retitled & Corrected**
- **Referee issues (§2.3, §4):**
  - "Sharp $d = 1$ vs. $d \ge 2$ dichotomy" is an overclaim since $e^{cd}$ says nothing at fixed $d = 2$.
  - Benchmark in Theorem 2.3B(3) used $\mu_y = 1$ instead of the true $\mu_{\text{PL}} = \mu_x = 10^{-3}$; matched-$\mu_{\text{PL}}$ crossover occurs at $d \gtrsim 10{,}800$, and the result concerns stationary Gibbs distributions (mixing time $e^{\Omega(d)}$), not finite-time DP-SGD.
  - Missing discussion of Chewi–Stromme ('24, arXiv:2411.11415) and Chen–Sridharan ('24, arXiv:2410.02979).
  - Privacy corollary of Theorem 2.3A needed caveats (continuous-time Langevin, both objectives PL, trajectory LSI).
- **Revision:**
  - Retitled Theorem 2.3 to **$\mu$-Polyak–Łojasiewicz Functional Inequalities: $d = 1$ vs. Growing Dimension $d$**, explicitly withdrawing any claim at fixed $d = 2$ and framing the result alongside Chewi–Stromme ('24) and Chen–Sridharan ('24) (showing the $\Omega(d)$ inverse-temperature threshold cannot be substantially relaxed).
  - Redid the privacy comparison in Theorem 2.3B(3) and Experiment 5b of `verify.py` using the true matched $\mu_{\text{PL}} = 10^{-3}$ benchmark $L_1^2/(\mu_{\text{PL}} n^2 T)$, reporting the accurate ratios ($0.018\times$ at $d = 200$, $0.930\times$ at $d = 10{,}000$, $1.858\times$ at $d = 20{,}000$, $3.698\times$ at $d = 40{,}000$; crossover at $d \gtrsim 10{,}800$) and prominently stating the stationary vs. finite-time caveat.
  - Added all three caveats explicitly to Theorem 2.3A's privacy note.

### 4. Compatibility with AT22 / BSA24 Lower Bounds & Attribution of Lemma 1.2 — **Added**
- **Referee issues (§4):** AT22 Thm. 4.1 ($\theta \ge 750$) and BSA24 Thm. C.16 ($\theta > 5$) claim matching $\Omega(\alpha\theta)$ lower bounds; Lemma 1.2's shifted-KL + Pinsker + Dobrushin argument is already known in Altschuler–Talwar ('23, arXiv:2210.08448) and Altschuler–Chewi ('25, arXiv:2501.04134).
- **Revision:**
  - Added explicit discussion in the Executive Summary and Exact 1D Gibbs section explaining that AT22 Thm. 4.1 ($\theta \ge 750$) and BSA24 Thm. C.16 ($\theta > 5$) certify tightness only in the weak-privacy regime $\theta \gg 1$, matching the exact 1D Gibbs transition from $\frac{2\alpha}{3}\theta^2$ ($\alpha\theta \ll 1$) to $2\theta$ ($\theta \gg 1$).
  - Explicitly attributed Lemma 1.2 to Altschuler–Talwar ('23) and Altschuler–Chewi ('25), framing it as an adaptation to arbitrary time-varying $1$-Lipschitz maps, and added the 1-sentence Hessian-integration / mollification justification for non-expansiveness on $\mathcal{K}$.
  - Credited BSA24 §4 for noting unconstrained convex multi-epoch divergence in Theorem 1.1.

### 5. Worst-Case-$k$ Improvement Regime & Sampling-Model Comparison — **Stated Next to Headline**
- **Referee issue (§2.6):** For worst-case cyclic $k = n$ ($r = 1$), the $\theta \to \theta^2$ improvement over BSA24 requires $\frac{L^2}{\sigma^2} \ll \theta \ll 1$ ($R \gg n\eta L$); AT22 analyzes subsampled batches (no $1/r$ term), not cyclic scans.
- **Revision:** Stated both points prominently in the Executive Summary, Comparison Table, and Theorem 1.2, clarifying that our direct finite-step comparison is against BSA24's cyclic/deterministic-scan bound while sharing the steady-state drift-to-diffusion scaling $\theta$ with AT22. Also updated the document status line to `PARTIAL — Part 1 (Bounded Convex Domain): Proved; Part 2 (Non-Convex): Partial`.

### 6. Technical Fixes Across Part 1 and Part 2 (§2.3, §2.4, §2.5)
- **Theorem 1.1 ($1/r$ example & Table Row 1):** Removed the non-$L$-Lipschitz quadratic $k = n$ claim from Theorem 1.1 and replaced it with an accurate remark (Huberized reset holds for $L/\sigma \gtrsim \sqrt{\log(nE)}$, while tightness of $1/r$ for $L \ll \sigma$ on $\mathbb{R}^d$ remains open). Updated Summary Table Row 1 to include $1/r$ for cyclic and distinguish cyclic upper bound vs. cyclic/shuffled lower bound.
- **Theorem 1.2 rounding term:** Retained the explicit $\frac{k_\delta}{n^2}$ rounding term from $M_0 = \lceil R^2/(\eta^2\sigma^2)\rceil \le \frac{R^2}{\eta^2\sigma^2} + 1$, and stated explicitly that it is absorbed whenever $R \ge \eta\sigma$ or $k_\delta = \lceil \log_2(2/\delta)\rceil \le n$.
- **Theorem 1.3 (burn-in, duplicate $K_{\text{last}}$, unified bound):** Adopted the referee's simplification starting the aligned-block recursion from $d_0 = 0$, proving Theorem 1.3 for **all $E \ge 1$ with zero burn-in** and unconditional on $R / \tilde{\sigma}$. Removed the duplicate $K_{\text{last}}$ definition. Added the missing hypothesis $\frac{\alpha L}{\sigma\sqrt{n}} \le c_0/2$ to the unified $\min\{\alpha^2\theta^2, \alpha\theta\}$ bound.
- **Random Reshuffling (Corollary 1.4):** Replaced the flawed cyclic shift schedule with the epoch-shifted payoff schedule ($a_t = s/n$ in epoch $e+1$, exact sum $\sum a_t^2 = s^2(\frac{B+1}{n} + \frac{1}{r_B})$). Withdrew the invalid unconditional $(\varepsilon, \delta)$-DP claim and stated the result cleanly for pure RDP under the explicit condition $\frac{2(2\alpha-1)(2\alpha-2)L^2}{\sigma^2} \le 1$ (and for KL without an $L/\sigma$ restriction).
- **Theorem 2.1 (barrier hypothesis & rigorous proof):** Replaced the insufficient $a/(\eta\sigma) \ge 4$ hypothesis and heuristic proof with the exact barrier condition $\frac{\beta a^2}{\eta\sigma^2} \ge 2\pi\log(\frac{2T}{\operatorname{erf}(\frac{L}{2\sigma}\sqrt{\eta\beta})})$ and a completely elementary non-asymptotic proof via order-preserving synchronous coupling, positive odd density asymmetry, and the Gaussian-CDF subharmonic test function $h(w) = \Phi(w/s_0) - \frac{1}{2}$ (verified in Experiment 3b of `verify.py` across $\eta\beta \in \{0.1, 0.5, 1.0\}$ and $n \in \{100, 1000\}$).
- **Theorem 2.3B (PL constant, Poincaré rate $c$, $L_1$):**
  - Fixed the analytic PL proof by keeping the cross term $3\mu_x\mu_y x h'(x)\psi(\|y\|^2) \ge -\frac{6}{e}\mu_x\mu_y\|y\|^2$, proving exact $\mu_{\text{PL}} = \mu_x = 10^{-3}$ for both $F_0$ and $F_{\mathcal{D}}, F_{\mathcal{D}'}$ (for all $n \ge 1$), plus exact global dissipativity $\langle \nabla F_0(w), w \rangle \ge \mu_x\|w\|_2^2$.
  - Replaced the inaccurate "$+O(1)$" Laplace sketch and $\operatorname{clip}(x/s, -1, 1)$ test function with an exact non-asymptotic two-sided integral bound using $g(x, y) = \operatorname{clip}(x/(0.3s), -1, 1)$, proving $C_{\text{LSI}}(\pi_0) \ge C_P(\pi_0) \ge 0.015 s^2 e^{0.161(d-1)}$ for all $d \ge 13$ (exact asymptotic rate $0.1953$ verified in log-space up to $d = 40{,}000$ in `verify.py`).
  - Corrected the Lipschitz bound from $\gamma\rho/2$ to $L_1 \le \frac{3\sqrt{3}}{8}\gamma\rho \approx 0.040595$ (verified numerically: `0.040549`).

---

## Verification Suite (`verify.py`) Upgrades (§3)
- Added **Experiment 2d** directly evaluating Lemma 1.2 (`max TV(M_0) = 0.2497 <= 0.5`), Theorem 1.2 (`max exact_eps / Thm1.2 = 0.0593 <= 1.0`), and Theorem 1.3 (`max D_2 / (theta^2 + L^2/(sigma^2*r)) = 0.5302`) across 30 randomized 1D projected convex chains, plus pure $2\theta$-DP Gibbs checks in Experiment 2b and accurate reporting of the $10.8\%$ finite-step gap at $\theta = 0.04$.
- Added **Experiment 3b** confirming the exact non-asymptotic TV lower bound of Theorem 2.1 across $\eta\beta \in \{0.1, 0.5, 1.0\}$ and $n \in \{100, 1000\}$.
- Rebuilt **Experiment 4** around the repaired $C^2$ construction with explicit finite-difference, global Hessian, global dissipativity, $2L$-difference, $n$-independence ($n \in \{40, 200, 1000\}$), and $\sqrt{E}$ scaling checks.
- Upgraded **Experiment 5b** to verify global $\mu_{\text{PL}}$ across $n \in \{2, 5, 20\}$ and both signs, global Hessian and dissipativity, log-space Poincaré rates for $\operatorname{clip}(x/(0.3s), -1, 1)$ up to $d = 40{,}000$, and the matched-$\mu_{\text{PL}}$ benchmark comparison.
- Full suite passes cleanly with exit code `0` (`uv run --with numpy --with scipy python3 verify.py`).
