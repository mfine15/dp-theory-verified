# Revision Notes — Response to Referee Report (`REFEREE_FABLE.md`)

We thank the referee for an exceptionally sharp, thorough, and constructive review. Every mathematical error, proof gap, citation omission, and verification weakness identified in `REFEREE_FABLE.md` has been addressed in the revised [SOLUTION.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-13/SOLUTION.md) and [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-13/verify.py). Below is a point-by-point summary of all changes.

---

## 1. Verdict & Framing

- **Verdict reframed:** Changed from `PROVED (Major Partial / Tighter Bound)` to `PARTIAL RESOLUTION (Improved Upper Bounds)`, explicitly reflecting that the high-dimensional minimax rate remains open (§1 and §5).
- **$\Delta$-only vs. bounded-$D$ / Hessian-Lipschitz distinction stated up front (§1):** Added a dedicated scope subsection distinguishing our $\Delta$-only unconstrained setting (no bounded distance $D$ to an approximate minimizer, no Hessian-Lipschitzness, no bounded domain, no $f \ge 0$) from bounded-$D$ / Hessian-Lipschitz settings.

---

## 2. Errors Fixed (F1–F4)

### F1. Theorem 1 in the tiny $\beta\Delta/L^2$ regime
- **Fix in `SOLUTION.md` (§3.2):** Updated Algorithm 1's throttled budget to
  $$\sqrt{\rho'} := \min\!\left\{\sqrt{\rho},\;\; \max\!\left(\left(\frac{\beta\Delta}{L^2}\right)^{1/5}\left(\frac{\sqrt{d}}{n}\right)^{2/5},\; \left(\frac{\sqrt{d}}{n}\right)^{1/2}\right)\right\},$$
  added the corresponding $L(\sqrt{d}/n)^{1/2}$ term to Theorem 1's bound, and verified all three active branches of $\sqrt{\rho'}$ explicitly in the proof.
- **Preservation of headline results:** For fixed $(L, \beta, \Delta)$ (and whenever $\beta\Delta/L^2 \ge (\sqrt{d}/n)^{1/2}$), $L(\sqrt{d}/n)^{1/2}$ is dominated by $(\beta\Delta)^{1/5} L^{3/5}(\sqrt{d}/n)^{2/5}$, so the comparison table and Corollary are unaffected.
- **Verification (`verify.py` Part 3):** Added (i) an exhaustive 576-point algebraic grid check over $m \in [10^{-12}, 10^{12}], x \in [10^{-6}, 10], \rho \in [10^{-12}, 10^{-2}]$, and (ii) a direct exact-distribution $d$-dimensional simulation of the referee's counterexample $f(w; z) = (L^2/\beta)(\sqrt{\|\beta w/L\|_2^2+1}-1)$ at $d = n \in \{10^4, 10^5, 10^6, 10^7\}, \Delta = 1/n, \varepsilon = 1, \delta = 10^{-5}$. The simulation reproduces the old throttle's growing violation ratio ($3.45\times \to 10.17\times \to 30.74\times$) and confirms that the repaired throttle decays as $n^{-1/4}$ with bounded ratio ($\le 1.45\times$).

### F2. Proposition 7 (Non-privacy of unregularized objective perturbation)
- **Fix in `SOLUTION.md` (§4.2):** Replaced the flawed well/negative-Huber construction with the repaired Huberized weak quadratic $f_0$ + cosine perturbation $\frac{\beta s^2}{2}\cos(w/s)$ ($s = L/(2\beta)$) on the $n$-th sample:
  - Every individual loss $f_0, f_a, f_b$ is strictly $(\frac{3}{4}L \le L)$-Lipschitz and $(\eta_0 + \frac{\beta}{2} \le \beta)$-smooth on $\mathbb{R}$.
  - A 4-line secant-line argument between adjacent cosine troughs proves $\Pr[\mathcal{A}_{\mathrm{OP}}(S') \in E] = 0$ identically on the forbidden set $E = \{|w| \le R_q - 2\pi s : \operatorname{dist}(w/s, (2\mathbb{Z}+1)\pi) > \pi^3 n\eta_0/\beta\}$.
  - A unimodal Gaussian period-sum bound proves $\Pr[\mathcal{A}_{\mathrm{OP}}(S) \in E] \ge \Pr[|b| \le L/4] - \pi^2 \frac{n\eta_0}{\beta}(1 + \frac{\sqrt{2\pi}\eta_0 L}{\beta\sigma})$, giving $\delta = 1 - o(1)$ whenever $\eta_0 L/\beta \ll \sigma \ll L$ and ruling out pure $(\varepsilon, 0)$-DP for every finite $\sigma > 0$.
  - Added an explicit remark noting that for $\sigma \gg L$, $|b| > L$ renders the objective unbounded below under both datasets, capping the distinguishing advantage at $\Pr[|b| \le L] = O(L/\sigma) \to 0$.
- **Verification (`verify.py` Part 4D):** Verified individual $(L, \beta)$ bounds and simulated global minimizers across $\kappa = n\eta_0/\beta \in \{0.02, 0.005, 0.001\}$, confirming $\Pr_{S'}[E] = 0.000$ identically while $\Pr_S[E]$ tracks the theoretical lower bound up to $1 - o(1)$.

### F3. Theorem 3(2) logarithmic factor on $\sqrt{d/n}$
- **Fix in `SOLUTION.md` (§3.4):** Removed the incorrect claim of a log-free $\sqrt{d/n}$ term. Set $\varepsilon' = \min(\varepsilon, \sqrt{d \ell_0 / n})$ with $\ell_0 = \ln(e + \frac{\beta\Delta n}{L^2 d})$ and proved the exact bound
  $$O\!\left(L\sqrt{\frac{d}{n}\ln\!\left(e + \frac{\beta\Delta n}{L^2 d}\right)} + \frac{Ld}{\varepsilon n}\ln\!\left(e + \frac{\beta\Delta \varepsilon^2 n^2}{L^2 d^2}\right)\right).$$
  All $\tilde{\Theta}$ low-dimensional claims remain valid.

### F4. Iteration count $T$ in Theorems 1 and 2
- **Fix in `SOLUTION.md` (§3.2–§3.3):** Added the vacuous-bound early exit ($u \ge 1$ or $m u^2 \ge 1 \implies$ output $\hat{w} = w_0 = 0$ and halt, which trivially satisfies $\|\nabla F(w_0)\|_2 \le L \le L u + L m^{1/3} u^{2/3}$). When Step 2 does not trigger, $K < 2/u^2$ and $q \le \frac{1}{u\sqrt{K}} + 1$, giving the exact unconditional polynomial bound
  $$T = K q < \frac{4\rho' n^2}{d} \le \frac{\varepsilon^2 n^2}{2 d \log(2/\delta)} \le O\!\left(\frac{n^2}{d}\right)$$
  (and $O(n T) \le O(n^3/d)$ gradient evaluations) in both Theorem 1 and Theorem 2, eliminating the separate $q = 1$ branch and the false $T \le O(n)$ claim. Verified across all 576 grid points in `verify.py` Part 3.

---

## 3. Proof Gaps Closed (G1–G3) & Minor Fixes

### G1. Proposition 6 demotion and code/text consistency
- **Demoted heuristic parts:** Former Proposition 6(1) (Noisy-GD on Carmon's zero-chain) and 6(3) (why single-pass DP-SPIDER's standard analysis stalls at $1/2$) have been removed from numbered propositions and placed in §4.3 as **Empirical Observation 1** and **Remark 1** (explicitly comparing with Arora et al., ICML 2023, Appendix B.2, and clarifying that Remark 1 applies to the standard variance analysis rather than establishing an unconditional lower bound).
- **Retained and proved Proposition 6 (One-Step Denoising Collapse):** Gave a complete 5-line analytic proof that for $F(w) = F_U(w) + \frac{\beta}{2}\|P_{U^\perp} w\|_2^2$ with $F_U$ $\beta_U$-smooth ($\beta_U \le \beta$), one final denoising step achieves $\mathbb{E}[\|\nabla F(w_{\mathrm{final}})\|_2] \le 2\alpha_U + \frac{2L\sqrt{d}}{\sqrt{\rho} n}$.
- **Fixed `verify.py` Part 2:** Aligned code parameters with the text's exact $\Delta = 1, \beta = 1, L_h = 152$ scaling ($\lambda = 1/(12K)$, $\sigma = \sqrt{\lambda L_h/\beta}$, $\alpha = \lambda/\sigma$), ran 5 seeds per $(K, d)$, and reported the **private last iterate** (as well as average iterate) rather than a non-private best iterate.

### G2. Theorem 2 explicit second-moment bound & fourth-moment peeling
- **Fix in `SOLUTION.md` (§3.3):** Added the complete proof of the polynomial second-moment bound using the exact identity $\eta^2 c_2^2 d = \frac{q-1}{4q^2} < \frac{1}{4q}$ and strong induction on $s$: $\mathbb{E}[\|v_{k,s}\|_2^2] \le 4(L^2 + \sigma_1^2 d) < 36 L^2$, yielding $\mathbb{E}[\|w_t\|_2^2] \le 4\eta^2 T^2 (L^2 + \sigma_1^2 d) =: R_0^2$ with $\frac{\beta R_0 \sqrt{n}}{L} < 3 \rho n^{5/2}/d \le 3 n^{5/2}$ (so the log factor simplifies to $O(\sqrt{\log(en)})$). Also added the explicit fourth-moment bound $\sqrt{\mathbb{E}[Z_R^4]} = O(L^2 d \log(e + \beta R\sqrt{n}/L)/n)$ and $|Y(w, S)| \le Z_{\|w\|_2}$ to make dyadic peeling for $\mathbb{E}[Y(w_T, S)^2]$ completely rigorous. Verified numerically with actual theoretical $(K, q, \eta, \sigma_1, c_2)$ in `verify.py` Part 4B.

### G3. Theorem 3(3) general pure-DP lower bound & matching log factor
- **Fix in `SOLUTION.md` (§3.4):** Replaced the hand-waved "standard quadratic packing" remark with a complete, self-contained Huber-funnel proof using $L' = \min(L, \sqrt{\beta\Delta})$, $r_0 = L'/\beta$, $p \le 1/8$, and exact coupling (SCO) / deterministic $k$-copy datasets (ERM), plus a self-contained Le Cam two-point proof of $\Omega(L'/\sqrt{n})$. Retained the $\ln M$ factor to obtain
  $$\Omega\!\left(L'\left(\frac{1}{\sqrt{n}} + \min\!\left(1,\; \frac{d}{\varepsilon n}\ln\!\left(4 + \frac{\beta\Delta \varepsilon n}{(L')^2 d}\right)\right)\right)\right),$$
  which matches Theorem 3(1) **up to universal constants** whenever $\beta\Delta \ge L^2$, while explicitly noting the $\sqrt{\beta\Delta}/L$ gap when $\beta\Delta \ll L^2$. Verified across a 4D parameter grid in `verify.py` Part 1.

### Minor fixes (Lemma 1A, Propositions 4 & 5, draft prose)
- **Lemma 1A (§3.1):** Replaced discrete entropy $H(z_i)$ with the general mutual-information chain rule valid for continuous $\mathcal{Z}$; sharpened the leading term from $2L/\sqrt{n}$ to $L/\sqrt{n}$; standardized on the single constant $\frac{L}{\sqrt{n}} + \sqrt{2}\,L\sqrt{\rho'}$ throughout `SOLUTION.md` and `verify.py`; removed draft remarks ("Even using the conservative bound... !").
- **Proposition 4 (§4.1):** Added the local Lipschitzness hypothesis on $\nabla F_0$ (e.g., $\beta$-smoothness) needed for existence/uniqueness of the negative gradient flow; corrected the quadratic-regularized alternative's radius from $\Delta/\alpha$ to $2\Delta/\alpha$ (with penalty $\frac{\alpha^2}{4\Delta}\|w\|_2^2$).
- **Proposition 5 (§4.1):** Kept the proved linear-in-data collapse and explicitly labeled the block-sparse observation as a heuristic remark.

---

## 4. Literature & Novelty Calibration (N1–N2)

- **Added missing citations (§1, §3, §4.3, §7):** Cited Lowy, Ullman, and Wright (ICML 2024, `arXiv:2402.11173`), Zhou et al. (2020, `arXiv:2006.13501`), Tran & Cutkosky (2022), Murata & Suzuki (2023), Mei–Bai–Montanari (2018), Foster–Sekhari–Sridharan (2019), Wang–Xu (2019), Liu–Kong–Oh (2023), Liu–Talwar (2024), Tao et al. (2025), and Xu et al. (2026).
- **Updated "Prior Best" table and refutation scope (§1, §3.4):** Credited Lowy–Ullman–Wright (Cor. 4.3 and Cor. 7.1) in the ERM and $d = O(1)$ rows, noted that the bounded-$D$ threshold for refuting universal $2/3$ or $1/2$ lower bounds is $d \gtrsim \varepsilon n$ (whereas Theorem 3 establishes $d \gtrsim \sqrt{\varepsilon n}$ in the $\Delta$-only, pure-DP setting without bounded $D$ or Hessian-Lipschitzness), and noted why naive quadratic-regularization reduction to Lowy–Ullman–Wright does not subsume our $\Delta$-only bounds.

---

## 5. `verify.py` Overhaul

- **Zero external dependencies:** Rewritten in pure Python 3 standard library (`math`, `random`) so `python3 verify.py` runs out of the box without `numpy` and exits with code 0.
- **Expanded coverage:** Now tests (1) Carmon $h_K$, Confined Chain, Huber Funnel, and Theorem 3(3) packing inequalities; (2) multi-seed last-iterate Observation 1 and Proposition 6 under exact $\beta = 1, \Delta = 1$ scaling; (3) Phase diagram, 576-point Theorem 1 / F4 grid, and exact $d = n$ simulation of the F1 tiny-$\beta\Delta/L^2$ counterexample up to $n = 10^7$; and (4) adversarial Lemma 1A stress test against the sharp constant, Algorithm 1 with actual theoretical $(K, q, \eta, \sigma_1, c_2)$ + Theorem 2 G2 moment bounds, Theorem 3 Gradient-Norm Exponential Mechanism, and repaired Proposition 7.
- **Honest summary (§6):** Replaced "all theoretical claims were verified" with an accurate itemization of the numerical checks performed.
