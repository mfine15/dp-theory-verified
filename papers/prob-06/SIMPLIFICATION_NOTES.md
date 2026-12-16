# Simplification, Tightening, and Typesetting Notes

This note summarizes all mathematical tightenings, algorithmic improvements, proof simplifications, and typesetting details implemented in [paper.tex](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-06/paper.tex) (compiled to [paper.pdf](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-06/paper.pdf)) relative to [SOLUTION.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-06/SOLUTION.md).

---

## 1. Asymptotic Runtime Speedup via Accelerated Huber–Hinge Linear Coupling ($O(d/\alpha^{1.5})\times$ Faster)

- **Replaced non-smooth Hinge-OGD with smooth Huberized Hinge Loss + Nesterov-style Linear Coupling:**
  - Introduced the $C^1$-smooth, $1$-Lipschitz, $\frac{1}{\gamma}$-smooth Huberized hinge loss
    $$\psi_\gamma(t) = \begin{cases}\frac{\gamma}{2} - t, & t \le 0, \\ \frac{(\gamma-t)^2}{2\gamma}, & 0 < t < \gamma, \\ 0, & t \ge \gamma,\end{cases}$$
    paired with the normalized capped halting surrogate $h_\gamma(t) = \min\!\left(1, \frac{2}{\gamma}\psi_\gamma(t)\right) \in [0,1]$.
  - Preserves exact per-example local gradient sensitivity $\Delta_2(g_k) \le 2/n$ (since $-\psi_\gamma'(t) = \mathrm{clip}_{[0,1]}((\gamma-t)/\gamma) \in [0,1]$), exact halting sensitivity $\Delta_2(H) \le 1/n$, the exact two-sided halting sandwich $\widehat{\mathrm{err}}_{\tilde{S}}(u) \le H(u;\tilde{S}) \le \frac{2}{\gamma}\Psi_\gamma(u;\tilde{S})$, and pointwise primal–dual dominance $q(t)(\gamma - t) \ge \psi_\gamma(t)$ for all $t \in \mathbb{R}$.
- **New Lemma 2 (Accelerated Primal–Dual Certificate):**
  - Applying Allen-Zhu–Orecchia linear coupling ($\tau_k = \frac{2}{k+2}$, $\alpha_k = \frac{(k+1)\gamma}{4}$, $A_k = \frac{(k+1)(k+2)\gamma}{8}$, dual weights $\bar{q}_i = \frac{2}{K(K+1)}\sum_{k=0}^{K-1}(k+1)q_i^{(k)} \in [0,1]$) telescopes the $\Psi_\gamma(x_{k+1})$ terms out completely and eliminates the deterministic $\|g_k\|_2^2$ term from the certificate error $\mathcal{R}_{\mathrm{AGD}}$.
  - **Inner iteration reduction:** Drops $K$ from $\lceil 16/\xi^2 \rceil = O(D^2/\alpha^2)$ down to
    $$K = \left\lceil \frac{10}{\gamma\sqrt{\alpha_{\mathrm{emp}}}} \right\rceil = O\!\left(\frac{D}{\sqrt{\alpha}}\right),$$
    an asymptotic **$O(d/\alpha^{1.5})$** reduction in $K$ with **zero degradation in sample complexity** (all five concentration events $\mathcal{E}_1$–$\mathcal{E}_5$ still hold under the same $d^{1.5}\sqrt{\log(1/\rho_0)}(\sqrt{d} + \sqrt{\log(R/\beta)})\sqrt{\log(1/\delta)}/(\alpha\varepsilon)$ scaling).
  - **Arithmetic & bit complexity improvement (Theorem 2):**
    - Arithmetic operations on $\{0,1\}^d$ improve from $O\!\left(\frac{d^5\log d}{\alpha^2}\cdot n\right) = O\!\left(\frac{d^{7.5}\log^{1.5} d\sqrt{\log(1/\delta)}}{\alpha^3\varepsilon}\right)$ down to
      $$O(R K n d) = O\!\left(\frac{d^4\log d}{\sqrt{\alpha}}\cdot n\right) = O\!\left(\frac{d^{6.5}\log^{1.5} d\sqrt{\log(1/\delta)}}{\alpha^{1.5}\varepsilon}\right)$$
      in the private-dominated regime ($\beta \ge e^{-d}$ and $\log(1/\alpha) = O(d^{1.5}\sqrt{\log d\log(1/\delta)}/\varepsilon)$).
    - Total bit complexity improves from $\tilde{O}\!\left(\frac{d^{7.5}\sqrt{\log(1/\delta)}}{\alpha^3\varepsilon} + \frac{d^{8.5}\sqrt{\log(1/\delta)}}{\alpha\varepsilon}\right)$ to $\tilde{O}\!\left(\frac{d^{6.5}\sqrt{\log(1/\delta)}}{\alpha^{1.5}\varepsilon} + \frac{d^{8.5}\sqrt{\log(1/\delta)}}{\alpha\varepsilon}\right)$.

---

## 2. Constant Tightenings Across Lemmas 1–3 and Theorem 2 ($4.0\times$ Smaller Sample-Complexity Constant)

1. **Lemma 1 (Muroga–Hadamard Roundness — $2\times$ tighter $\rho_0$):**
   - Setting $\hat{w} := (1 - \rho_0)\frac{w^*}{\|w^*\|_2}$ instead of $\frac{1}{2}\frac{w^*}{\|w^*\|_2}$ tightens the inscribed-ball radius from $\frac{1}{4UD(U\sqrt{D})^D}$ to $\rho_0 = \frac{1}{2UD(U\sqrt{D})^D}$ for all $D \ge 2$, and explicitly verifies the bias-perturbation step $w_{\mathrm{real}} + \eta_0 e_D$ ensuring strict non-vanishing on every grid point.
2. **Lemma 3 (Optimized Multi-Rank Spectral Rescaling Trade-off):**
   - Jointly optimizing $(\gamma, \tau, \theta)$ in $L_r = (I_D + \theta \tilde{M}_+)^{1/2}$ for the sample-complexity factor $1/(\gamma\sqrt{\ln G(\theta, \gamma+2\tau)})$ replaces $(\gamma = \frac{1}{32D}, \tau = \frac{1}{64D}, \theta = 8)$ with $(\gamma = \frac{1}{8D}, \tau = \frac{1}{16D}, \theta = 3)$.
   - Yields $\det(L_r) \ge \sqrt{1 + 3\mathrm{tr}(M)} = 2$, exact cone growth $\ge 2/e^{3/8} > 1.374$, finite-precision cone growth $> 1.352 > 1.35$, smaller spectral-map Lipschitz constant $\frac{3}{2}$ (down from $4$), and tighter unconditional per-round conditioning $\frac{1}{\sqrt{7}} I_D \preceq L_r^{-1} \preceq I_D$.
3. **Halting Threshold & Non-Uniform zCDP Split (Algorithm 1 & Theorem 2):**
   - Raising the halting threshold from $\frac{1}{2}\alpha_{\mathrm{emp}}$ to $\frac{3}{4}\alpha_{\mathrm{emp}}$ doubles the certificate headroom $\xi$ from $\frac{\alpha_{\mathrm{emp}}\gamma}{16}$ to $\frac{\alpha_{\mathrm{emp}}\gamma}{8}$ while keeping halting empirical error $\le \frac{14}{15}\alpha_{\mathrm{emp}} < \frac{\alpha}{4}$ even under finite precision.
   - Rebalancing the per-round zCDP budget from $\frac{1}{4}$ each to $\rho_1 = \rho_4 = \frac{3}{8}\rho_{\mathrm{round}}$, $\rho_2 = \rho_3 = \frac{1}{8}\rho_{\mathrm{round}}$ allocates $1.5\times$ more privacy budget to the two $D$-dependent bottlenecks (Access 1 and Access 4) while still keeping Access 2 and Access 3 strictly non-bottlenecking.
   - Combined with the $(\gamma, \tau, \theta)$ optimization, the explicit sample-complexity threshold drops from $\sim 9521 \cdot \frac{D^{1.5}\sqrt{\ln(1/\rho_0)} M_0}{\alpha_{\mathrm{emp}}\sqrt{\rho}}$ to $\sim 2373 \cdot \frac{D^{1.5}\sqrt{\ln(1/\rho_0)} M_0}{\alpha_{\mathrm{emp}}\sqrt{\rho}}$ — a **$4.01\times$ constant reduction** — verified across all $(D, \alpha, \beta_0)$ with $n \ge \frac{1300 D \sqrt{R}}{\alpha_{\mathrm{emp}}\sqrt{\rho}} M_0$.
4. **Explicit Non-Circular Condition-Number Induction for $P$-Bit Precision:**
   - Replaced the implicit $\sigma_{\min}(B_r) \ge 17^{-r/2}/2$ step in `SOLUTION.md` with an explicit, self-contained induction on the scale-invariant condition number $\kappa(B_r) \le 3.2^r < 2^{2R}$ (with exact power-of-2 rescaling $M_r = 2^{s_r} B_r \hat{L}_r^{-1}$ performed prior to toward-zero rounding to $2^{-P}\mathbb{Z}^{D\times D}$), proving $\|\Delta_r\|_{\mathrm{op}} \le 2^{-(6R+18D)}/D \le 2^{-42}/D$ unconditionally for $P = 8R + 20D$ (tightened from $10R + 100D$).

---

## 3. Simplification & Rigor Upgrades in Lemma 4 and Remark 1

1. **Lemma 4 (Cleaner Finite-Precision Inner-Loop Proof):**
   - **No discontinuous indicator rounding:** Because $-\psi_\gamma'(t) = \mathrm{clip}_{[0,1]}((\gamma-t)/\gamma)$ is $\frac{1}{\gamma}$-Lipschitz continuous, the discontinuous threshold-crossing case analysis of `SOLUTION.md` disappears completely.
   - **Exact one-step reuse of Lemma 2:** Writing the released noisy gradient at the exact convex combination $\tilde{x}_{k+1} = \tau_k z_k + (1-\tau_k) y_k$ as $\hat{\tilde{g}}_k = \nabla\Psi_\gamma(\tilde{x}_{k+1}; \hat{S}) + (\xi_k + \tilde{\delta}_g^{(k)})$ lets Lemma 2's exact one-step potential inequality apply verbatim, reducing the finite-precision certificate analysis to three elementary triangle-inequality substitutions.
   - **Automatic per-step noise bound:** On $\mathcal{E}_1$, $\sum_{k=0}^{K-1}\|\xi_k\|_2^2 \le \frac{\xi}{3\gamma} = \frac{\alpha_{\mathrm{emp}}}{24} < 1$, giving $\max_k \|\xi_k\|_2 < 1$ and $\|\hat{\tilde{g}}_k\|_2 \le 3$ immediately. The required unit roundoff tightens slightly from $\mathbf{u} = O(\alpha^2/(D^3 \log n))$ to $\mathbf{u} = O(\alpha^{1.5}/(D^3 + D^{1.5}\log n))$ (still $p_{\mathrm{in}} = O(\log(D/\alpha) + \log\log n)$).
   - **Tight spectral budget:** Total floating-point plus noise spectral error is $\frac{59}{960 D} + O(\mathbf{u}) < \frac{60}{960 D} = \frac{1}{16 D} = \tau$, and the eigensolver Lipschitz constant drops from $4$ to $\frac{3}{2}$, giving unconditional $\sigma_{\min}(\hat{L}_r^{-1}) > \frac{1}{3}$ and $\sigma_{\max}(\hat{L}_r^{-1}) \le 1.01$.
2. **Remark 1 (Bulletproof Concentration for Discrete Gaussians):**
   - Explicitly proved why every concentration event $\mathcal{E}_1$–$\mathcal{E}_5$ holds under Discrete Gaussian noise~\cite{CKS20} without invoking continuous-Gaussian-only results:
     - $\mathcal{E}_1$–$\mathcal{E}_4$ retain identical constants via Canonne–Kamath–Steinke strict $\sigma$-subgaussianity ($\mathbb{E}[e^{tX}] \le e^{\sigma^2 t^2/2}$) and Hubbard–Stratonovich $\chi^2$-MGF domination.
     - $\mathcal{E}_5$ uses a standard $\frac{1}{4}$-net subgaussian operator-norm bound ($\|E_0\|_{\mathrm{op}} \le \sigma_M(6\sqrt{D} + 2\sqrt{2\ln(1/\beta_0)})$, Vershynin Thm. 4.4.5) in place of Gordon's continuous-Gaussian theorem, absorbed by increasing the universal constant in $n$ from $1300$ to $3000$.

---

## 4. Preserved Hypotheses & Publication-Ready Typesetting

- **All hypotheses and literature comparisons preserved verbatim:** Retains the explicit $+\,\frac{d\log(1/\alpha)}{\alpha}$ VC term (and the absorption hypothesis $\log(1/\alpha) = O(d^{1.5}\sqrt{\log d\log(1/\delta)}/\varepsilon)$), the exact polylogarithmic comparison with Ene–Nguyen–Nguyen–Vladu (APPROX 2025) ($\log^2(d/(\delta\beta))/\sqrt{\log(1/\delta)} \ge \log^{1.5}(1/\delta)$ for $\beta \ge e^{-d}$, replacement vs. add/remove DP, and zCDP/PTR discussion), the honest comparison against the inefficient exponential mechanism on $\{0,1\}^d$, full credit to Dadush–Végh–Zambelli (2020) and Dunagan–Vempala (2008) + SQ DP (2005), and all 32 references.
- **Internal scratchpad/meta-talk stripped:** All verdict headers, `verify.py` logs, and internal audit notes were removed for a clean STOC/COLT manuscript format.
- **Compilation & Page Count:**
  - Compiled cleanly with `/opt/homebrew/bin/tectonic paper.tex` (Tectonic 0.16.9, **exit code 0**).
  - **Zero undefined references or citations** (verified both via TeX output and PDF text scan for `??` / `[?]`).
  - **Compiled page count:** **21 pages** (`paper.pdf`, 249 KiB, balanced final page with 2,583 characters, Table 1 on Page 4, Algorithm 1 on Page 7).
