# Simplification, Tightening, and Typesetting Notes

## Compiled Manuscript Summary

- **Source:** [paper.tex](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-14/paper.tex)
- **PDF:** [paper.pdf](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-14/paper.pdf)
- **Compiler:** `/opt/homebrew/bin/tectonic paper.tex`
- **Build status:** Exit code `0`, **zero** errors, **zero** undefined references/citations, **zero** overfull `\hbox` or `hyperref` warnings.
- **Compiled page count:** **21 pages** (273.1 KiB, well-balanced final page with 3,220 characters and no orphan lines).
- **Presentation:** Publication-ready COLT/STOC-style manuscript with unified Preliminaries (shifted-divergence PABI primitive, 1-line Cauchy--Schwarz weak triangle inequality, 2-line RDP-to-$(\varepsilon,\delta)$ conversion, and explicit Poincar\'e/LSI conventions), 15 verified bibliographic references, and all internal scratchpad / referee / script meta-talk stripped.

---

## Mathematical Tightenings, Simplifications, and Rigor Upgrades

### Part 1: Multi-Epoch General Convex DP-SGD (Section 3 of `paper.tex`)

1. **Theorem 3.3 (Bounded Convex $(\varepsilon, \delta)$-DP; corresponds to Theorem 1.2 in `SOLUTION.md`):**
   - **Fixed optimal RDP-order typo in proof:** Corrected the minimizer of $\frac{\alpha}{2}\mu_{\mathrm{eff}}^2 + \frac{\log(2/\delta)}{\alpha - 1}$ from the mistyped $1 + \frac{2\log(2/\delta)}{\mu_{\mathrm{eff}}^2}$ to the exact $\alpha^* = 1 + \frac{\sqrt{2\log(2/\delta)}}{\mu_{\mathrm{eff}}}$, and included a self-contained 2-line derivation of the hockey-stick conversion~\eqref{eq:rdp-to-dp} in Section 2.

2. **Theorem 3.4 (Zero-Burn-In Pure RDP & KL / $\chi^2$; corresponds to Theorem 1.3):**
   - **Eliminated Case 1 rounding artifact:** Since $E - 1$ and $K_{\mathrm{last}} = \lceil \frac{\alpha R^2}{n\tilde{\sigma}^2} \rceil$ are integers, $E - 1 < K_{\mathrm{last}}$ directly implies $E - 1 \le K_{\mathrm{last}} - 1 < \frac{\alpha R^2}{n\tilde{\sigma}^2}$, removing the extra $+1/n$ term and tightening Case 1 to $2\alpha^2\theta^2 + \frac{2\alpha L^2}{\sigma^2 r}$.
   - **Dropped $2^{j-1}$ factor in moment expansion (nearly $3\times$ tighter constant & $3\times$ wider validity radius):** Replaced $|a - b|^j \le 2^{j-1}(a^j + b^j)$ with the sharper inequality $|a - b|^j \le \max(a, b)^j \le a^j + b^j$ for $a, b \ge 0$ and $j \ge 1$. This lowers $\mathbb{E}_{R_T}[|\Delta|^j]$ from $\frac{1}{2e}(4ep)^j$ to $\frac{1}{e}(2ep)^j$, improves the leading constant on $D_q(P_T \| R_T)$ from $32e\alpha p^2$ to $\frac{32}{3}e(e-2)\alpha p^2$ ($\approx 2.8\times$ sharper), and widens the integer-order threshold $c_1$ from $\frac{1}{24\sqrt{2}\,e}$ to $\frac{1}{8\sqrt{2}\,e}$.
   - **Extended to all real $\alpha \ge 1$:** Extended the statement from integer $\alpha \ge 2$ to every real $\alpha \ge 1$ in one line via R\'enyi monotonicity $D_\alpha \le D_{\max(2, \lceil \alpha \rceil)}$ (using $\max(2, \lceil \alpha \rceil) \le 2\alpha$).
   - **Measure-theoretic rigor on $\partial\mathcal{K}$:** Explicitly introduced the dominating reference measure $\lambda_{\mathcal{K}} := (\Pi_{\mathcal{K}})_\#\mathcal{N}(0, I_d)$ so that all Radon--Nikodym densities $d\nu_i/d\mu$ and $dP_T/dR_T$ are rigorously defined even when $\Pi_{\mathcal{K}}$ places positive mass on the boundary $\partial\mathcal{K}$.
   - **Self-contained weak triangle inequality:** Included the 1-line Cauchy--Schwarz proof of $D_\alpha(P\|Q) \le \frac{\alpha-1/2}{\alpha-1} D_{2\alpha}(P\|R) + D_{2\alpha-1}(R\|Q)$ in Section 2.

3. **Corollary 3.5 (Random Reshuffling; corresponds to Corollary 1.4):**
   - **Upgraded proof sketch to full proof:** Verified $z_t \ge 0$ at every step of the epoch-shifted payoff schedule (including both $B = 1$ and $B \ge 2$, and the explicit linear-plus-boundary payoff on $[t_B, Bn]$) and derived $\sum_{t=1}^{Bn} a_t^2 = s^2(\frac{B+1}{n} + \frac{1}{r_B})$ in full.
   - **Closed the hidden KL weak-triangle gap (no $L/\sigma$ restriction):** For Part 1 (KL, $\alpha = 1$), applying the weak triangle inequality *after* averaging over $\pi$ would require $D_3(R_T \| Q_T)$, which would re-introduce an $L/\sigma$ restriction. Instead, we apply joint convexity of $D_{\mathrm{KL}}$ over the final $K_{\mathrm{last}}$ random permutations *first* ($D_{\mathrm{KL}}(P_T \| Q_T) \le \mathbb{E}_\pi[D_{\mathrm{KL}}(P_T^\pi \| Q_T^\pi)]$), and then bound $D_{\mathrm{KL}} \le D_2 \le \frac{3}{2} D_4(P_T^\pi \| R_T^\pi) + D_3(R_T^\pi \| Q_T^\pi)$ conditionally for each fixed $\pi$, so $1/r_E(\pi)$ enters linearly and averages cleanly to $H_n/n$ with zero constraint on $L/\sigma$.

---

### Part 2: Non-Convex Smooth Separations (Section 4 of `paper.tex`)

4. **Theorem 4.1 (1D Smooth Dissipative Double-Well; corresponds to Theorem 2.1):**
   - **Tightened dissipativity constant by $2\times$:** Proved exact $(\frac{\beta}{2}, \frac{\beta a^2}{2})$-dissipativity (improved from $(\frac{\beta}{2}, \beta a^2)$) via a 2-line monotonicity check of $\frac{u}{\pi}\sin(\pi u) + \frac{1}{2}u^2$ on $[0, 1]$.
   - **Verified auxiliary step-size inequality:** Explicitly proved $\frac{\sqrt{\gamma^2 - 1}}{\gamma} \ge \sqrt{\frac{\eta\beta}{2}}$ for all $\eta\beta \in (0, 1]$ by elementary cubic positivity.

5. **Theorem 4.2 (Clock-Locked Multi-Well $C^2$ Dissipative Loss; corresponds to Theorem 2.2):**
   - **Fixed $\Delta V''$ upper bound slip:** Corrected the inaccurate claim $|\Delta V''| \le 2\beta$ (at $y = 0$, $\Delta V''(0) = 3\beta$); instead proved directly that $V''_{\mathrm{dw}}(y) + \chi_j(c)\Delta V''(y) = (1 - \chi_j(c))V''_{\mathrm{dw}}(y) + 2\beta\chi_j(c) \in [-\beta, 2\beta]$ on $|y| \le 2r_w$ as a convex combination.
   - **Purely analytic global $3\beta$-smoothness and $2L$-sensitivity proofs (zero numerical dependence):** Rescaled the clock spacing from $D_c = 200\,\tilde{\sigma}\sqrt{Kn\log(200Kn/\delta_0)}$ ($r_w = 0.02\,D_c$) to $D_c = 400\,\tilde{\sigma}\sqrt{Kn\log(200Kn/\delta_0)}$ ($r_w = 0.01\,D_c$), keeping $r_w$ and the sensitivity range $L \le \beta r_w$ identical. This shrinks $|H_{cc}| < 0.31\beta$ and $|H_{cy}| < 0.53\beta$ while $|H_{yy}| \le 2.29\beta$ analytically, yielding $\|\nabla^2 f\|_{\mathrm{op}} \le 2.82\beta < 3\beta$ everywhere via a 1-line Gershgorin circle bound and a 3-line purely analytic proof of $(1 - s(u))^2 + (0.2\,s'(u))^2 \le 1$ for global $2L$-sensitivity.
   - **Removed circularity and $E$-dependence from $\delta_0$:** Defined $\Delta_0 := \frac{1}{2}\operatorname{erf}(\frac{0.65 L}{\sqrt{2}\sigma})$ first and set $\delta_0$ in terms of the target horizon $K$ (rather than $E$), so one fixed triple of time-independent potentials works simultaneously for every $E \in \{1, \dots, K\}$.
   - **Added explicit multi-coordinate diameter proof:** Completed the high-probability verification of $\|w_t\|_2 \le O(K D_c)$ across all $K+1$ coordinates and all $t \le Kn$ via the exact contraction bound $|\phi_{\mathrm{dw}}(y) - \frac{1}{2}y| \le \frac{1}{2}r_w$ and a union bound.

6. **Theorem 4.3 ($\mu$-PL Functional Inequalities & Entropic Neck; corresponds to Theorem 2.3):**
   - **Part A ($d = 1$) — Tighter asymmetric bounds & complete $[0, m)$ analysis:**
     - Tightened the median bound from $e^{F(m)/T} \le 2\sqrt{\beta/\mu}$ to $e^{F(m)/T} \le \sqrt{\beta/\mu}$ (giving $m \le \sqrt{\frac{T}{\mu}\log(\beta/\mu)}$).
     - Explicitly verified the previously omitted interval $x \in [0, m)$ in both Muckenhoupt and Bobkov--G\"otze criteria.
     - Improved both asymmetric 1D bounds by a factor of $\sqrt{\log(2 + \beta/\mu)}$:
       $$C_P(\pi) \le O\!\left(\frac{T}{\mu}\sqrt{\frac{\beta}{\mu}\log\!\left(2 + \frac{\beta}{\mu}\right)}\right), \qquad C_{\mathrm{LSI}}(\pi) \le O\!\left(\frac{T}{\mu}\sqrt{\frac{\beta}{\mu}}\log^{3/2}\!\left(2 + \frac{\beta}{\mu}\right)\right).$$
   - **Part B (Growing $d$) — Purely analytic regularity & rigorous separation proof:**
     - Replaced numerical Hessian verification with a 2-line analytic proof of $(4 - a)(4 - b) > c^2$ showing $\|\nabla^2 F_0\|_{\mathrm{op}} \le 4$ globally on $\mathbb{R}^d$.
     - Tightened the analytic dissipativity coefficient along $y$ from $0.08\mu_y$ to the exact global minimum $(1 - 3e^{-2})\mu_y \approx 0.594\mu_y$ via exact optimization over $v = x^2/s^2$ and $z = (1+w)^{-1}$.
     - Proved the exact Lipschitz constant $L_1 = \frac{3\sqrt{3}}{8}\gamma\rho$ analytically in 3 lines.
     - Proved strict convexity in $z = (x/s)^2$ of the basin exponent $v(z) = 0.08z + \frac{1}{2}\log(1+3e^{-z/2})$ to certify its maximum on $[1.8s, 2.0s]$ at the endpoint $1.8s$.
     - Replaced the heuristic basin log-odds sketch for $D_2(\pi_{\mathcal{D}} \| \pi_{\mathcal{D}'}) = \Omega(\min(1, d^2/n^2))$ with a complete non-asymptotic proof for all $d \ge 33, n \ge 2$ using monotone likelihood-ratio stochastic dominance ($\|y\|_2^2 \succeq \frac{T}{1 + a(x)}\chi^2_{d-1}$ under $\tilde{\pi}(\cdot \mid x)$), Chebyshev's inequality, and data processing onto $\{x < 0\}$.
