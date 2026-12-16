# Simplification & Tightening Notes (`paper.tex` / `paper.pdf`)

## Build Summary
- **Source:** [paper.tex](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-12/paper.tex)
- **Compiled PDF:** [paper.pdf](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-12/paper.pdf)
- **Compiler:** `/opt/homebrew/bin/tectonic paper.tex` (Tectonic 0.16.9, exit code `0`)
- **Page Count:** **23 pages** (281.7 KiB; zero undefined references, zero undefined citations, zero `hyperref` bookmark/anchor warnings; Table 1 placed in Section 1.1, Algorithm 1 in Section 3, Algorithm 2 in Section 4.2, References across pages 22–23)

---

## Mathematical Tightenings & Proof Simplifications

### 1. Lemma 1 (Subsampled Gaussian Accounting)
- **Part 1 (BST14 / BBG18 + Advanced Composition) — Sharper Constants & Cleaner Composition:**
  - Replaced Dwork–Rothblum–Vadhan's $e^{\tilde{\varepsilon}}-1 \le 1.2\tilde{\varepsilon}$ Taylor step with the exact Kairouz–Oh–Viswanath / Murtagh–Vadhan adaptive composition formula $\varepsilon_{\mathrm{tot}} \le T\tilde{\varepsilon}\frac{e^{\tilde{\varepsilon}}-1}{e^{\tilde{\varepsilon}}+1} + \tilde{\varepsilon}\sqrt{2T\ln(2/\delta)}$ and the elementary inequality $\tanh(x/2) \le x/2$ (unifying the composition tool used in Lemma 1(1) and Theorem 2).
  - Used the exact bound $e^{\varepsilon_0}-1 \le (e-1)\varepsilon_0$ on $(0,1]$ (instead of $< 2\varepsilon_0$) and allocated $\frac{3}{4}\varepsilon$ to the $\sqrt{T}$ term.
  - **Resulting constant sharpening:**
    - Noise floor factor tightened from $1 \to \frac{1}{\sqrt{2}}$: $\frac{1}{\sqrt{2}}\sqrt{\ln(8\max(1,Tq)/\delta)}$.
    - Composition constant tightened from $8 \to 5$: $5\frac{q\sqrt{T\ln(2/\delta)\ln(8\max(1,Tq)/\delta)}}{\varepsilon}$.
  - Added a 1-line analytical check via the Gaussian tail $\Phi(-t)$ confirming the base mechanism's $(\varepsilon_0, \delta_0)$-DP at $\varepsilon_0 = 1$ for all $\delta_0 < 1/12$ (avoiding any boundary ambiguity in Dwork–Roth Theorem A.1's $\varepsilon_0 \in (0,1)$ statement).
- **Part 2 (Self-Contained Pure RDP) — Closed-Form Proof & $2.6\times$ Tighter Constants:**
  - **Eliminated all numerical quadrature:** Replaced the `"integrating numerically < 31.7"` step in Case 1(i) with a 2-line closed-form Gaussian moment calculation (completing the square at $a = 31/32$) combined with the sharper universal bound $|e^u - 1| \le (e-1)|u|$ for all $u \le 1$ (replacing $e|u|$, cutting $e^2 \approx 7.39$ down to $(e-1)^2 \approx 2.95$).
  - **Shaved redundant $1/\ln 2$ factor:** Observed that on $[1, \ln(1/q)]$ (when $q \le e^{-1}$, so $\ln(1/q) \ge 1$), $\max\{eq, \frac{1}{\ln^2(1/q)}\} \le \frac{1}{\ln(1/q)}$ directly, giving $\lambda q e^{Z/s} \le Z^2/24$ instead of $Z^2/16$.
  - **Cleaner $Y \le 0$ / $Y > 0$ split:** For $Y > 0$, $0 < u = \frac{Z}{s} - \frac{1}{2s^2} < \frac{Z}{s}$ immediately gives $u + u^2 < \frac{Z}{s} + \frac{Z^2}{s^2}$ (eliminating the factor of $2$ on $Z^2/s^2$ and removing the need to verify a quadratic bound for negative $Z$ in Case 2).
  - **Resulting constant sharpening:**
    - Single-step add/remove RDP constant tightened from $42 \to 16$ ($D_\lambda(\mu\|P) \le 16\frac{\lambda q^2}{s^2}$, with Regions (i)–(iii) summing to $11.92 + 0.03 + 3.07 = 15.02 < 16$).
    - Noting $\alpha = \lceil 1 + \frac{2\ln(1/\delta)}{\varepsilon}\rceil \ge 3$ tightens the 2-step RDP group-privacy factor from $\frac{5}{2} \to \frac{9}{4}$, reducing replacement per-step RDP from $52.5 \to 18$ and tightening the final composition constant in Lemma 1(2) from **$26 \to 14$** ($\sqrt{36 \cdot 5} = \sqrt{180} < 14$).

### 2. Theorem 1 (Elementary Private-Proxy-Oracle Phased DP-AC-SA + Uniform Ball Smoothing)
- **Sharper global risk log factor:** Replaced $\frac{\sqrt{d}\ln(n/\delta)}{\varepsilon n}$ with the sharper $\frac{\sqrt{d\ln(2/\delta)\ln(n/\delta)}}{\varepsilon n}$ (which strictly improves on $\ln(n/\delta)$ whenever $\delta \gg 1/n$ and matches the exact variance decomposition of Lemma 1(1)).
- **Explicit query log tracking in the statistical regime:** Refined $\E[Q]$ in Theorem 1(1) from $\tilde{O}(n + n^{3/4}d^{5/8})$ to explicit $O(n + n^{3/4} d^{5/8}\ln(n/\delta))$, with near-linear threshold $d \lesssim \min\!\left(n^{2/5}/\ln^{8/5}(n/\delta),\, \frac{\varepsilon^2 n}{\ln(n/\delta)\ln(2/\delta)}\right)$.
- **Eliminated circularity in $\sigma_{\mathrm{floor}, i}$ and verified $r_i \le r_1$:** Defined $\sigma_{\mathrm{floor}, i} := \sqrt{\ln(8\max(1, T_i)/\delta)}$ (depending only on $T_i$, strictly upper-bounding $\sqrt{\ln(8\max(1, T_i q_i)/\delta)}$ since $q_i \le 1/2$) and explicitly verified $d \le n^2 \implies T_i = O(n^{5/4}\ln n)$ whenever $\alpha_i < 1$, as well as $r_i / r_{i-1} \le 25/32 < 1$ so shrunk-domain containment $y_t + u_{t,j} \in \mathcal{W}$ holds in every active phase.
- **Sharper initial suboptimality & exact Poisson-$q_i$ variance:** Replaced the loose $\beta_i R^2$ initial suboptimality bound in Multi-Stage AC-SA with the tighter (and more accurate, since $w_{i-1}$ is not a stationary point) $L$-Lipschitz bound $\hat{F}_{i,r_i}(w_{i-1}) - \hat{F}_{i,r_i}(\hat{w}_{i,r_i}^*) \le LR$, removing $d$ from inside the $\ln(4LR/\Delta_i) = O(\ln n)$ factor; added the exact 1-line conditional variance derivation for Poisson-$q_i$ minibatches; verified floor-rounding ratios $\frac{2}{3}\frac{n}{2^i} \le n_i \le \frac{n}{2^i}$ for all active phases; and included a self-contained 4-line algebraic proof in Remark 2 that Theorem 1 never exceeds KLL21 in $1 \le d \le \varepsilon^2 n^2$ and strictly beats it whenever $d < n$ or $\varepsilon < 1$.

### 3. Theorem 2 (Tightened ReSQue + Extended Multilevel Ball Acceleration)
- **Shaved nearly a full $\ln(n/\delta)$ factor from excess population risk (from $\ln^{4.5}(n/\delta)$ down to $\ln^{3.5}(n/\delta)\ln\ln(e^2 n)$):**
  - Replaced the multiplicative Chernoff upper bound $M_j \le C' \mu_j \ln(n/\delta)$ in `SOLUTION.md` with the **additive** Chernoff bound
    $$M_j \le 2\mu_j + 3\ln\!\left(\frac{8 j_{\max}}{\delta_{\mathcal{G}}}\right) \qquad \forall j \in \{1, \dots, j_{\max}\}.$$
  - Summing $\sum_{j=1}^{j_{\max}} 2^j M_j \le 2 M_{\mathrm{out}} j_{\max}^2 + 6\cdot 2^{j_{\max}}\ln(8 j_{\max}/\delta_{\mathcal{G}}) = O(K\ln^3(n/\delta))$ saves a full $\ln(n/\delta)$ factor in both the deterministic query bound $O(K T_3 \ln^3(n/\delta))$ and the squared privacy sum $O(\frac{\ln^6(n/\delta)}{n^2}(\kappa^2 d + \frac{\beta^2\kappa^4}{K}))$ (down from $\ln^7(n/\delta)$).
  - This allows tightening $\kappa \le \frac{\varepsilon n}{C\sqrt{d}\ln^{3.5}(n/\delta)}$ and $\beta \le \frac{c_2\varepsilon n\sqrt{K}}{\kappa^2\ln^{3.5}(n/\delta)}$ (down from $\ln^4(n/\delta)$), reducing the final DP-SCO excess risk from $O(RL(n^{-1/2} + \frac{\sqrt{d}\ln^{4.5}(n/\delta)}{\varepsilon n}))$ to $O(RL(n^{-1/2} + \frac{\sqrt{d}\ln^{3.5}(n/\delta)\ln\ln(e^2 n)}{\varepsilon n}))$.
- **Tightened Lemma 2 (formerly Lemma 2A) constants & edge cases:** Tightened $\varepsilon_0$ constant $85 \to 82$, Case B multiplicity factor $215 \to 200$, and unified constant $C_{\mathrm{amp}}$ from $20000 \to 16400$; guarded $\max(1, \ln N)$ and $\max(2, \log_2 N)$ for small $N$; explicitly noted dataset-independence of $\Pr[\mathcal{E}]$ when unconditioning.
- **Closed remaining bookkeeping details in Theorem 2's proof:** Explicitly handled the trivial regime $\kappa < 2$ (outputting $0$ in $0$ queries), separated the overflow draws $M_> = |\{(t,m) : J_{t,m} > j_{\max}\}|$ cleanly from $j \in \{1, \dots, j_{\max}\}$, explicitly verified the $\rho/r$ smoothing-ratio precondition alongside small-$\tilde{\beta}_j$ and top-level $j_{\max}$, and wrote out the explicit squared-privacy sums for $\mathcal{O}_{\mathrm{ls}}$ and $\mathcal{O}_{\mathrm{bo}}$.

### 4. Theorem 3 ($d = 1$ Exact $\le n$ vs. $d = 2$ Finite-$T$ $\sqrt{T}$ Instability)
- **Part 1 ($d = 1$):** Added the explicit 5-line FKT20 Phased SGD telescoping calculation and optimal step-size calibration $\eta = \frac{R}{L}\min\{n^{-1/2}, \varepsilon/\sqrt{\ln(1/\delta)}\}$ (making Part 1 completely self-contained).
- **Part 2 ($d = 2$):** Set $\epsilon' := \epsilon/3 \in (0, 1/12]$ up front (eliminating the mid-proof rescaling from $\epsilon/2$ to $\epsilon/3$), verified the concavity threshold explicitly ($\sqrt{\frac{t}{t-1}}\sqrt{1+\tau^2} < 1.42 < \frac{5}{3} \le 2(1-2\epsilon')$), and replaced fractional Bernoulli's inequality with the 1-line convexity bound $g(T-1) \ge g(T) - g'(T)$ for $g(x) = x^{3/2}$.

### 5. Proposition 4, Remark 4, & Presentation Cleanup
- Preserved the complete, repaired proof of Proposition 4 (tail exponent, $e^\varepsilon/\sqrt{C} \le 1$ for $q \le 1/4, \varepsilon \le 1$, post-processing truncation to $k = \lceil 1/q \rceil$) and Remark 4 (explicitly restricting the $\tilde{\Omega}(n^{5/4})$ observation to uniform-batch templates and detailing the $Q \approx 2n$ variable-batch counterexample).
- Stripped all internal scratchpad/verdict/audit/`verify.py` meta-commentary; structured the manuscript in standard COLT/STOC format with clean `algorithm`/`algpseudocode` environments, `booktabs`/`tabularx` comparison table, full `\begin{thebibliography}` (27 references), and natural numbering (`Lemma 1`, `Theorem 1`, `Theorem 2`, `Lemma 2`, `Lemma 3`, `Theorem 3`, `Proposition 4`, `Remarks 1–4`).
