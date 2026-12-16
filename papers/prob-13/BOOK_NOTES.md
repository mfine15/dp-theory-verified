# Book Edition Notes — DP Open Problem #13

Files produced in `prob-13/`:
- `book_paper.tex`
- `book_paper.pdf` (16 pages total: **7-page Book Main Body** + 9-page Appendices & References; compiled cleanly via `/opt/homebrew/bin/tectonic book_paper.tex`, exit code `0`, **0 warnings / 0 errors / 0 undefined references / 0 uncited bibliography entries**)
- `BOOK_NOTES.md` (this file)

## 1. Two-Tier *Proofs from THE BOOK* Architecture

The paper is organized around the three-step conceptual core that breaks the $1/2$ privacy barrier in unconstrained non-convex DP-SCO without Hessian-Lipschitzness:

### Main Body (Pages 1–7)
- **Section 1 (Introduction and the Three-Step Proof, pp. 1–2):** Opens directly with the highlighted *"The Proof in Three Steps"* box on Page 1 showing the entire mechanism at a glance, followed by the exact $\Delta$-only vs.\ bounded-$D$/Hessian-Lipschitz scope comparison and Table 1.
- **Section 2 (Preliminaries and Dimension-Free Generalization Lemmas, pp. 2–4):**
  - **Fact 1** ($I(W; S) \le n\rho'$): 5-line proof via chain rule and convexity of $\DKL$.
  - **Lemma 1A** ($\E[\|\nabla F(W) - \nabla F_S(W)\|_2] \le L/\sqrt{n} + \sqrt{2}\,L\sqrt{\rho'}$): 4-line dimension-free proof via Hilbert variance, McDiarmid's MGF, Donsker--Varadhan, and Fact 1.
  - **Lemma 1B** (Unconstrained Empirical Telescoping Bound): normalized risk difference $Y(w, S)$ dividing risk drift by $\|w - w_0\|_2$; deterministic AM--GM + Cauchy--Schwarz separation in Part (a) plus Tonelli Gaussian-squaring + Donsker--Varadhan in Part (b).
- **Section 3 (Privacy-Throttled Multi-Pass DP-SPIDER, pp. 4–6):**
  - Compact Algorithm 1 (full-batch adaptive-sensitivity DP-SPIDER with vacuous-bound early exit and floored privacy throttle).
  - Complete, self-contained proof of **Theorem 1**: adaptive zCDP privacy (explicitly covering both $q = 1$ and $q \ge 2$), unconditional polynomial iteration bound $T < 4\rho' n^2/d \le n^2/(2d)$, the exact four-term cancellation ($\frac{1}{8\eta} + \frac{1}{8\eta} + \frac{1}{4\eta} - \frac{1}{2\eta} = 0$) yielding the master empirical inequality, and the three-branch floored throttle $\sqrt{\rho'} = \min\{\sqrt{\rho}, \max(m^{1/5} x^{2/5}, x^{1/2})\}$ upgrading the privacy exponent from $1/2 \to 2/3$.
- **Section 4 (Companion Results, Structural Barriers, and Open Gaps, pp. 6–7):**
  - Concise statements and proof ideas for **Theorem 2** (Full-Budget DP-SPIDER via peeled uniform convergence) + **Corollary 1** (Unified polynomial-time bound), and **Theorem 3** (Pure $(\eps, 0)$-DP minimax bounds) + **Corollary 2** (accurately scoped ERM vs.\ SCO lower-bound refutation).
  - One-paragraph roadmap of **Propositions 4–7** and the three accurately scoped remaining open gaps.

### Appendices (Pages 8–16)
- **Appendix A (Tightened Constants, Sharp Floor Behavior, and Regime Reductions, p. 8):**
  - $\theta$-optimized sharpening of Lemma 1B(b) improving the leading constant from $\frac{8}{3}L^2\rho'$ to $2L^2\rho'$ (via $\theta = 1 - \frac{1}{2(1 + n\rho')}$), reducing the leading privacy-generalization constant from $\sqrt{2} + \frac{4}{\sqrt{3}} \approx 3.72$ to $\sqrt{2} + 2 \approx 3.41$, plus the explicit non-asymptotic constant form of Theorem 1.
  - Sharpness of the $x^{1/2}$ floor on the data-independent Huber loss, noting that $\E[\|\nabla F(\hat{w})\|_2]/(L\sqrt{x}) \to 2$ as $n = d \to \infty$.
  - Explicit weighted geometric-mean derivation (weights $1/4$ and $3/4$) showing why quadratic-regularization reductions to Lowy--Ullman--Wright~\cite{LowyUllmanWright2024} cannot beat existing $\Delta$-only rates (scoped strictly to quadratic-regularization reductions).
- **Appendix B (Full Proof of Theorem 2, pp. 9–10):** Complete strong-induction second-moment iterate bound ($\eta^2 c_2^2 d = \frac{q-1}{4q^2} < \frac{1}{4q}$, $\beta R_0 \sqrt{n}/L < 3n^{5/2}$) and second-/fourth-moment dyadic-shell peeled uniform convergence.
- **Appendix C (Full Proof of Theorem 3, pp. 10–13):** Algorithm 2 (Gradient-Norm Exponential Mechanism), three-step upper bound, unified Huber-funnel packing inequality ($a \in \{1, 4\}$), explicit three-branch ERM choice of $k = \max(1, \lfloor n p_1 \rfloor)$, Le Cam $\Omega(L'/\sqrt{n})$ bound, and tightness remark for $\beta\Delta \ge L^2$.
- **Appendix D (Structural Barriers and Counterexamples, pp. 13–15):** Full proofs of Propositions 4–7 plus the single-pass analytic invariant and Carmon zero-chain trace remark.

## 2. Verification of Every `REFEREE_FABLE_R2.md` Fix

| Fable R2 Item | Status | Exact Fix in `book_paper.tex` |
|---|---|---|
| **M1** (Lower-bound refutation scope for ERM vs.\ SCO) | **Fixed** | Restricted the $d \ll \sqrt{\eps n}$ refutation strictly to **DP-ERM** in Corollary 2(1), Table 1 (DP-ERM row), and Section 1 (crediting bounded-$D$ $d \ll \eps n$ refutation to Lowy--Ullman--Wright Cor.~4.3, not Cor.~7.1). For **DP-SCO** (Corollary 2(2) and Table 1), explicitly added the missing statistical conditions $\eps \ll (nd)^{-1/4}$ (for $2/3$) and $\eps \ll d^{-1/2}$ (for $1/2$), noting that at $d = \eps = 1$ both lower bounds hold. |
| **M2** (Understated open gap) | **Fixed** | Replaced "Exact open bottleneck: $d \gtrsim \sqrt{\eps n}$" in Table 1 and Section 4 with the accurate three-part landscape: (1) $(\eps, \delta)$-DP ERM has an open $\sqrt{d}$ factor already for $1 \ll d \ll \sqrt{\eps n}$ (widening for $d \gtrsim \sqrt{\eps n}$); (2) DP-SCO (pure or approximate) is open by $\sqrt{d}$ for all $d \gg 1$; (3) polynomial-time $\Delta$-only DP-SCO remains open to eliminate $(\sqrt{d}/n)^{2/5}$ for $d \in [n^{1/3}, n^2]$, $\eps \ge (\sqrt{d}/n)^{1/5}$. |
| **M3** (Bibliography & citation repairs) | **Fixed** | Verified and corrected all four arXiv records: `2410.07502` (D. Liu & K. Talwar, *Adaptive Batch Size for Privately Finding Second-Order Stationary Points*, 2024), `2302.09699` (A. Ganesh, D. Liu, S. Oh & A. Thakurta, *Private (Stochastic) Non-Convex Optimization Revisited: Second-Order Stationary Points and Excess Risks*, NeurIPS 2023), `2505.15647` (Y. Tao, Z. Zhang, D. Yu, X. Cheng, F. Dressler & D. Wang, *Second-Order Convergence in Private Stochastic Non-Convex Optimization*, 2025), `2602.01339` (D. Xu, Y. Tao, M. Ding, C. Fan & D. Wang, *Finding Differentially Private Second Order Stationary Points in Stochastic Minimax Optimization*, 2026). Fixed Zhou et al. (2020) fifth author to **A. Banerjee** and its norm dimension factor in Remark 1 to $O(\sqrt{d}\,\eps)$ (not $\sqrt{d\eps}$). Fixed Foster, Sekhari, and Sridharan to **NeurIPS 2018** (`FosterSekhariSridharan2018`). Replaced the misattributed fingerprinting citation in Proposition 5 with Bun--Ullman--Vadhan (STOC 2014) and Bassily--Smith--Thakurta (FOCS 2014). Every single one of the 18 `\bibitem` entries is cited in the text. |
| **M4** (Proposition 6 privacy hypothesis) | **Fixed** | Explicitly added $F = F_S = \frac{1}{n}\sum_{i=1}^n f(\cdot; z_i)$ with $f(w; z) = f_U(w; z) + \frac{\beta}{2}\|P_{U^\perp} w\|_2^2$ and per-sample gradient sensitivity $\|\nabla f(w; z) - \nabla f(w; z')\|_2 = \|\nabla f_U(w; z) - \nabla f_U(w; z')\|_2 \le 2L$ for all $w, z, z'$ to Proposition 6. |
| **M5** (Omitted ERM $k$-choice in Theorem 3(3)) | **Fixed** | Proved all three branches of $k = \max(1, \lfloor n p_1 \rfloor)$ ($k = 1$; $k \ge 2$ with $p_1 < 1/8$; $k \ge 2$ with $p_1 = 1/8$) explicitly in Appendix C, including verifying $p = k/n \in [p_1/2, 1/8]$ and $\eps k \le \frac{d}{2}\ln(A/(2p))$. |
| **M6** & Optional items | **Fixed** | No unverified grid count is cited in `book_paper.tex`. Folded in all optional referee refinements: (i) weighted geometric-mean derivation for quadratic regularization (Appendix A); (ii) $d \lesssim n^{6/11}$ regime caveat for Lowy--Ullman--Wright Cor.~7.1 (Section 1 & Appendix A); (iii) $\Theta(\min\{1, \cdot\})$ in Table 1's DP-ERM row; (iv) asymptotic ratio $\to 2$ on the Huber $x^{1/2}$-floor check (Appendix A); (v) disambiguated notation (`u` solely for noise ratio $x/\sqrt{\rho'}$, `w'` for net points, `c_j` for packing centers, `y` for Prop. 7 dummy points). |

## 3. Compilation Verification

- Command: `/opt/homebrew/bin/tectonic book_paper.tex`
- Result: `EXIT=0`, **0 warnings**, **0 errors**, **0 overfull hboxes**, **0 undefined references/citations** (34 labels, 18 bibliography entries all cited).
- Note: Replaced `algorithm.sty` (which triggers a legacy Latin-1 UTF-8 comment warning under XeTeX/Tectonic) with `float` (`\floatstyle{ruled}\newfloat{algorithm}{t}{loa}`) + `algpseudocode`, achieving identical ruled algorithm floats with zero compiler warnings.
