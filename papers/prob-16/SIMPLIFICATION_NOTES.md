# Simplification and Tightening Notes (`prob-16`)

This document records all mathematical tightenings, proof simplifications, and typesetting refinements made when producing the publication-ready manuscript [`paper.tex`](paper.tex) and [`paper.pdf`](paper.pdf) from `SOLUTION.md` and `REVISION_NOTES.md`.

**Compiled output:** [`paper.pdf`](paper.pdf) builds cleanly with `/opt/homebrew/bin/tectonic paper.tex` (exit code `0`, zero TeX/LaTeX/hyperref warnings, zero overfull/underfull hboxes, zero undefined references or citations), totaling **19 pages** (with a balanced final References page of 2,939 characters and no orphan trailing page).

---

## Summary of Tightened Constants and Bounds

| Result | Previous Bound (`SOLUTION.md`) | Tightened Bound (`paper.tex`) | Improvement |
| :--- | :--- | :--- | :--- |
| **Theorem 3.2(1)** (Staircase sequential UB) | $n_0 = \lceil \frac{60 L^2}{\gamma_\varepsilon^2}\binom{d}{q}\ln(9k\binom{d}{q})\rceil$ | $n_0 = \lceil \frac{52 L^2}{\gamma_\varepsilon^2}\binom{d}{q}\ln(\frac{9}{2}k\binom{d}{q})\rceil$ | $60 \to 52$, $\ln(9k\binom{d}{q}) \to \ln(\frac{9}{2}k\binom{d}{q})$ (exact arithmetic + one-sided Bernstein) |
| **Theorem 3.2(2)** (Staircase sequential LB) | $n \ge \frac{4 L^2}{3(e^\varepsilon-1)^2}\binom{d-m_{k-1}}{q}$ | $n \ge \frac{8 L^2}{3\min(1,2e^{-\varepsilon})(e^\varepsilon-1)^2}\binom{d-m_{k-1}}{q}$ | $2\times$ tighter for $\varepsilon \le \ln 2$; $e^\varepsilon\times$ tighter for $\varepsilon > \ln 2$ |
| **Theorem 3.2(3)** (Staircase blackboard LB) | $n \ge \frac{L^2}{3k\,e^{3\varepsilon}(e^\varepsilon-1)^2}\binom{d-m_{k-1}}{q}$ | $n \ge \frac{8 L^2}{3k\min(e^\varepsilon,4e^{-\varepsilon})(e^\varepsilon-1)^2}\binom{d-m_{k-1}}{q} \ge \frac{4L^2}{3k(e^\varepsilon-1)^2}\binom{d-m_{k-1}}{q}$ | **$8e^{2\varepsilon}\times$ tighter** for $\varepsilon \le \ln 2$; **$2e^{4\varepsilon}\times$ tighter** for $\varepsilon > \ln 2$ ($>100\times$ at $\varepsilon=1$); eliminates $e^{3\varepsilon}$ completely for all $\varepsilon > 0$ |
| **Theorem 3.2(4)** (Approx. $(\varepsilon,\delta)$-LDP LB) | $n \ge \frac{L^2}{(e^{5\varepsilon}-1)^2}\binom{d-m_{k-1}}{q}$ | $n \ge \frac{3 L^2}{10\sinh^2(5\varepsilon/4)}\binom{d-m_{k-1}}{q} = \frac{6L^2}{5\,e^{-5\varepsilon/2}(e^{5\varepsilon/2}-1)^2}\binom{d-m_{k-1}}{q}$ | $4.8\times$ tighter as $\varepsilon \to 0$; $>2500\times$ tighter at $\varepsilon=1$; $e^{7.5\varepsilon}\times$ tighter as $\varepsilon\to\infty$ |
| **Theorem 3.8(2)** (SCO weights & threshold) | $\alpha_t = 2^{-(t-1)(t+6)/2}$, $\tau_L = 2^{-L(L+7)/2+1}/L$ | $\alpha_t = 3^{-(t-1)}$, $\tau_L = \frac{3}{4L\cdot 6^L}$ | **Super-exponential $2^{-\Theta(L^2)}$ $\to$ single-exponential $6^{-L}$**; enables new **Corollary 3.9** ($O(1)$-vs.-$\Omega(\log d)$ SCO gap at $1/\mathrm{poly}(d)$ accuracy) |
| **Theorem 3.8(3)** (SCO sequential UB) | $n_0 = \lceil \frac{15 L^2}{\gamma_\varepsilon^2}\binom{d}{q}\ln(9k\binom{d}{q})\rceil$ | $n_0 = \lceil \frac{14 L^2}{\gamma_\varepsilon^2}\binom{d}{q}\ln(\frac{9}{2}k\binom{d}{q})\rceil$ | $15 \to 14$, $\ln(9k\binom{d}{q}) \to \ln(\frac{9}{2}k\binom{d}{q})$ |
| **Theorem 3.8(3)** (SCO sequential & blackboard LBs) | $\frac{L}{3(e^\varepsilon-1)^2}\binom{d-m_{k-1}}{q}$ / $\frac{L}{12k\,e^{3\varepsilon}(e^\varepsilon-1)^2}\binom{d-m_{k-1}}{q}$ | $\frac{2L}{3(e^\varepsilon-1)^2}\binom{d-m_{k-1}}{q}$ / $\frac{2L}{3k\,e^\varepsilon(e^\varepsilon-1)^2}\binom{d-m_{k-1}}{q}$ | $2\times$ tighter (sequential); $8e^{2\varepsilon}\times$ tighter (blackboard) |

---

## Detailed Breakdown of Key Mathematical Tightening & Simplifications

### 1. Conditional Bregman-KL Elimination (Lemma 5.3) & Complete Removal of $e^{3\varepsilon}$ in Blackboard LDP
In `SOLUTION.md` (Section 4.4), the per-user, per-round blackboard KL divergence was bounded by passing to $\chi^2$, expanding $\frac{\tilde{\gamma}_{z'}}{\tilde{\alpha}} - \frac{\gamma_{z'}}{\alpha}$ via $(u-v)^2 \le 2u^2 + 2v^2$, and bounding both $(\tilde{\gamma}_{z'} - \gamma_{z'})^2$ and $(\tilde{\alpha} - \alpha)^2$ with worst-case factor $2 e^{4\varepsilon}$, producing a $6 e^{3\varepsilon}(e^\varepsilon - 1)^2 \mu^2$ bound.

In `paper.tex`, **Lemma 5.3** observes the exact generalized-KL (Bregman) identity for ratio-normalized densities:
$$\tilde{\alpha} \, D_{\mathrm{KL}}\!\left(\frac{\tilde{\gamma}}{\tilde{\alpha}} p_0 \,\Big\|\, \frac{\gamma}{\alpha} p_0\right) = \int \left(\tilde{\gamma} \ln \frac{\tilde{\gamma}}{\gamma} - \tilde{\gamma} + \gamma\right) dp_0 - \left(\tilde{\alpha} \ln \frac{\tilde{\alpha}}{\alpha} - \tilde{\alpha} + \alpha\right).$$
Because the second bracket is **nonnegative** (by Taylor's theorem on $\psi(t) = t\ln t - t$), the denominator-perturbation term $(\tilde{\alpha} - \alpha)$ drops with a **negative sign** rather than being doubled and bounded! Combining this with the exact integral-remainder inequality $u\ln(u/v) - u + v \le \frac{(u-v)^2}{2\min(u,v)}$ (which also saves a factor of $2$ in the sequential bound relative to $D_{\mathrm{KL}} \le \chi^2$) gives
$$D_{\mathrm{KL}}\!\left(\frac{\tilde{\gamma}}{\tilde{\alpha}} p_0 \,\Big\|\, \frac{\gamma}{\alpha} p_0\right) \le \frac{1}{2\tilde{\alpha}} \int \frac{(\tilde{\gamma} - \gamma)^2}{\min(\tilde{\gamma}, \gamma)}\, dp_0.$$

Furthermore, for the staircase family $P_{\mathbf{j}}$ (where $\frac{P_{\mathbf{j}}^{(\le m)}}{P_0} \in [1/2, 3/2]$ everywhere), every nonnegative function $h$ with $\mathbb{E}_{P_0}[h] = 1$ satisfies $\mathbb{E}_{P_{\mathbf{j}}^{(\le m)}}[h] \ge \frac{1}{2}$, so $\min(\tilde{\gamma}_{z'}, \gamma_{z'}) \ge \max(1/2, e^{-\varepsilon})$ and $\tilde{\alpha} \ge \max(1/2, e^{-\varepsilon})$. Since $\min(2, e^\varepsilon)^2 e^{-\varepsilon} = \min(e^\varepsilon, 4e^{-\varepsilon}) \le 2$ for **all $\varepsilon > 0$**:
- The $e^{3\varepsilon}$ factor disappears completely from Theorem 3.2(3) for all $\varepsilon > 0$.
- Sequential and blackboard lower bounds now differ by at most $2k$ for all $\varepsilon > 0$ (and $k(1 + O(\varepsilon))$ as $\varepsilon \to 0$).
- For large $\varepsilon > \ln 2$, both sequential and blackboard lower bounds decay as $\Omega(e^{-\varepsilon})$ rather than $e^{-2\varepsilon}$ or $e^{-5\varepsilon}$.
- At $k = L$, $m_t = 0$ gives $\tilde{\alpha} = 1$, further improving $\min(e^\varepsilon, 4e^{-\varepsilon})$ to $\min(1, 2e^{-\varepsilon})$.

### 2. Unification of Sequential and Blackboard Lower Bounds (Proposition 5.5)
Instead of repeating separate progressive-hybrid proofs in Sections 4.3, 4.4, and 4.6 of `SOLUTION.md`, `paper.tex` proves a single **Proposition 5.5 (Unified Progressive-Hybrid Contraction)** in Radon–Nikodym form (valid natively for arbitrary non-discrete measurable message spaces, crediting Acharya–Canonne–Sun–Tyagi 2020, Appendix A for the per-user rectangle factorization). Sequentially interactive protocols embed directly by having inactive users $i \notin S_t(z^{(\le t-1)}, u)$ emit a dummy symbol $\bot$ (giving zero KL for inactive users, $a \equiv 1$ and $\tilde{\alpha} = 1$ for active users, and $\sum_{t=1}^k |S_t(z^{(\le t-1)}, u)| \le n$ pointwise even for adaptive batch sizes). All four pure $\varepsilon$-LDP lower bounds (Theorem 3.2(2)–(3) and Theorem 3.8(3)) follow as immediate instantiations with $(\rho = 1/2, \kappa = \frac{3}{8L^2\binom{d-m_{k-1}}{q}})$ and $(\rho = 0, \kappa^{\mathrm{tag}} = \frac{3}{2L\binom{d-m_{k-1}}{q}})$.

### 3. Generalized Popoviciu Lemma (Lemma 5.2) & Half-Exponent Approximate $(\varepsilon, \delta)$-LDP Bound (Lemma 6.1 & Theorem 3.2(4))
- **Lemma 5.2** generalizes the Popoviciu variance bound to arbitrary means $m = \mathbb{E}_{P_0}[r(X)]$ of $r : \mathcal{X} \to [a, b]$ ($0 < a \le b$):
  $$\frac{\mathrm{Var}_{P_0}(r)}{m} \le (\sqrt{b} - \sqrt{a})^2$$
  via a 3-line AM–GM proof.
- **Lemma 6.1** writes the truncation simulation of an $(\varepsilon, \delta)$-LDP channel $Q$ using the exact Lebesgue decomposition $Q(\cdot \mid x) = q_x\, d\nu + Q_x^\perp$ (handling arbitrary measurable spaces with possible singular parts), tightens the TV error from $\frac{2\delta}{1 - e^{-\varepsilon}}$ to $\frac{3\delta}{2(1 - e^{-\varepsilon})}$, and directly tracks the $\nu$-density $r_x(z) \in [e^{-5\varepsilon/2}, e^{5\varepsilon/2}]$ (instead of passing to worst-case pure $5\varepsilon$-LDP, which doubled the exponent).
- Combining Lemma 6.1, Lemma 5.2 with $[a, b] = [e^{-5\varepsilon/2}, e^{5\varepsilon/2}]$, and $\min(u, v) \ge \frac{1}{2} m$ cuts the exponent in half and improves Theorem 3.2(4) from $\frac{L^2}{(e^{5\varepsilon} - 1)^2}\binom{d - m_{k-1}}{q}$ to $\frac{3L^2}{10\sinh^2(5\varepsilon/4)}\binom{d - m_{k-1}}{q} = \frac{6L^2}{5\, e^{-5\varepsilon/2}(e^{5\varepsilon/2} - 1)^2}\binom{d - m_{k-1}}{q}$.

### 4. Exponential-to-Geometric Tightening of SCO Weights (Theorem 3.8 & New Corollary 3.9)
In `SOLUTION.md` (Section 4.6), replacing $w^{(t)}$ by $e_{j_t}$ in the telescoping analysis bounded the increase of each later term $G_s$ ($s > t$) crudely by $\|w^{(t)} - e_{j_t}\|_1 = 2(1 - w^{(t)}_{j_t})$, forcing super-exponential weights $\alpha_t = 2^{-(t-1)(t+6)/2}$ and threshold $\tau_L = 2^{-\Theta(L^2)}$.

In `paper.tex` (Section 7), we observe that when blocks $1, \dots, t-1$ are already at $e_{j_1}, \dots, e_{j_{t-1}}$, the ReLU argument of $G_s$ at $u^{(t+1)}$ is $\le -\frac{1}{2} < 0$ outside the event $E_t = \{X_{j_1} = \dots = X_{j_t} = +1\}$ of probability $2^{-t}$. Hence $G_s(u^{(t+1)}) - G_s(u^{(t)}) \le \mathbb{E}[\mathbf{1}_{E_t}(1 - \langle w^{(t)}, X \rangle)] \le 2^{-t}(1 - w^{(t)}_{j_t})$, **matching the $2^{-t}$ factor of $G_t$ identically**. This allows **geometric weights $\alpha_t = 3^{-(t-1)}$**, sharpening the accuracy threshold from super-exponential $2^{-\Theta(L^2)}$ to **single-exponential $\tau_L = \frac{3}{4L \cdot 6^L}$** (e.g., $\tau_2 \approx 1.04\times 10^{-2}$, $\tau_3 \approx 1.16\times 10^{-3}$, $\tau_4 \approx 1.45\times 10^{-4}$). As a direct consequence, setting $L = \lfloor \beta \log_6 d \rfloor$ now yields **Corollary 3.9**: a super-polynomial $O(1)$-vs.-$\Omega(\log d)$ round separation for ReLU-gated SCO at **$1/\mathrm{poly}(d)$ accuracy**.

### 5. Upper-Bound Bernstein & Hypothesis Cleanup
- **Redundant hypothesis removed:** For $L \ge 2$, $d \ge 4L$ automatically implies $d - L + 1 \ge 3L + 1 \ge 7 > 6$ (i.e., $d \ge L + 5$), so $\max(4L, L + 5)$ simplifies to $d \ge 4L$ throughout.
- **One-sided Bernstein & exact arithmetic:** Exact recovery of $\arg\max_{B} \widehat{\theta}_B$ requires only one one-sided event per $B \in \mathcal{B}_t$ ($\widehat{\theta}_{B_u^*} > \mu/2$ and $\widehat{\theta}_B \le \mu/2$ for $B \neq B_u^*$), removing a factor of $2$ inside the logarithm ($\ln(9k\binom{d}{q}) \to \ln(\frac{9}{2}k\binom{d}{q})$). Evaluating $32(1 + \frac{1}{12})\cdot\frac{3}{2} = 52$ and $8(1 + \frac{1}{6})\cdot\frac{3}{2} = 14$ exactly tightens the leading constants from $60 \to 52$ (Theorem 3.2(1)) and $15 \to 14$ (Theorem 3.8(3)).
- **Publication-ready cleanup:** Removed all internal scratchpad/verdict/audit/verification meta-commentary; added clean theorem/section cross-references, Table 1, and a complete 14-entry `\begin{thebibliography}`.
