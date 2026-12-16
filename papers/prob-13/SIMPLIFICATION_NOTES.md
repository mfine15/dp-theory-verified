# Simplification and Tightening Notes (`paper.tex` / `paper.pdf`)

This document records all mathematical tightenings, constant improvements, proof simplifications, and publication-readiness refinements made when producing [paper.tex](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-13/paper.tex) and [paper.pdf](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-13/paper.pdf) from `SOLUTION.md` and `REVISION_NOTES.md`. All rigor, parameter dependencies, corner cases, and literature attributions (Arora et al. ICML'23, Lowy–Ullman–Wright ICML'24, Zhou et al. '20, Xu et al. '26, etc.) are preserved.

---

## 1. Mathematical Tightenings & Constant Improvements

### 1.1 Lemma 1B: 8× Constant Tightening & Modular Decomposition
- **4× sharper Hoeffding variance proxy:** In `SOLUTION.md`, each normalized per-sample difference $u_i(w) = X_i(w) - \mathbb{E}[X_i(w)]$ was bounded via $|u_i(w)| \le 2L$, yielding $\sigma_Y = 2L/\sqrt{n}$. Because $X_i(w) = (f(w_0; z_i) - f(w; z_i))/\|w - w_0\|_2$ takes values in $[-L, L]$ (an interval of length $2L$), Hoeffding's lemma directly gives sub-Gaussian proxy $L$ per sample and $\sigma_Y = L/\sqrt{n}$, tightening $\mathbb{E}[Y(w_T, S)^2]$ by a factor of $4$, from $\frac{32L^2}{3}(\rho' + \frac{\ln 2}{n})$ to $\frac{8L^2}{3}(\rho' + \frac{\ln 2}{n})$.
- **2× sharper AM–GM split with exact cancellation:** Replacing the AM–GM split $(\frac{1}{8\eta}, 2\eta)$ by $(\frac{1}{4\eta}, \eta)$ cancels the step-size quadratic term in Theorem 1 to exact zero ($\frac{1}{8\eta} + \frac{1}{8\eta} + \frac{1}{4\eta} - \frac{1}{2\eta} = 0$) and halves the telescoping variance term once more—an overall **8× constant tightening** (from $\frac{64}{3}$ to $\frac{8}{3}$ in Lemma 1B, and from $\frac{128}{3}$ to $\frac{16}{3}$ in the empirical stationarity bound).
- **Decoupled two-part statement:** Splitting Lemma 1B into (a) the deterministic pointwise AM–GM telescoping inequality in terms of $\mathbb{E}[Y(w_T, S)^2]$ and (b) the $\rho'$-zCDP second-moment bound allows Theorem 1 to derive a single unified empirical stationarity inequality (Eq.~(3)–(4) in `paper.tex`) directly in terms of $\mathbb{E}[Y(w_T, S)^2]$, which Theorem 2 then invokes verbatim with its dyadic-peeled fourth-moment bound.

### 1.2 Preliminaries & Lemma 1A: Fact Extraction and Edge-Case Clarity
- **Fact 1 (zCDP Mutual Information Bound):** Extracted the continuous-domain (standard Borel) proof of $I(W; S) \le n\rho'$ into Preliminaries (Section 2) alongside Bun & Steinke's zCDP conversion and KL bounds, eliminating duplication across Lemmas 1A and 1B.
- **Explicit $\rho' = 0$ handling & $\ln(1/\delta)$ conversion:** Explicitly handled the degenerate $\rho' = 0$ branch in Lemma 1A (avoiding division by $\lambda = 0$) and noted the exact inequality $\rho^{-1/2} = \sqrt{8\ln(2/\delta)}/\varepsilon \le 4\sqrt{\ln(1/\delta)}/\varepsilon$ for all $\delta \in (0, 1/2)$.

### 1.3 Algorithm 1 & Theorem 1: Streamlined Parameterization and Explicit Constants
- **Redundant $\max(1, \cdot)$ removed from $q$:** Since $u > 0$ and $K \ge 1$ unconditionally, $\lceil 1/(u\sqrt{K}) \rceil \ge 1$ holds automatically; Algorithm 1 sets $q = \lceil 1/(u\sqrt{K}) \rceil$ directly.
- **Explicit constants across all three throttle branches:** Tracked clean explicit constants through Eq.~(5) ($\mathbb{E}[\|\nabla F(\hat{w})\|_2] \le \frac{3L}{\sqrt{n}} + 4L\sqrt{\rho'} + 4Lm^{1/3}u^{2/3} + 4Lu$) and all three active branches of the repaired tiny-$\beta\Delta/L^2$ throttle $\sqrt{\rho'} = \min\{\sqrt{\rho}, \max(m^{1/5} x^{2/5}, x^{1/2})\}$, yielding the fully explicit inequality
  $$\mathbb{E}\big[\|\nabla F(\hat{w})\|_2\big] \le \frac{3L}{\sqrt{n}} + 12 L m^{1/5} x^{2/5} + 12 L x^{1/2} + 4 L m^{1/3}\left(\frac{x}{\sqrt{\rho}}\right)^{2/3} + 4 L \frac{x}{\sqrt{\rho}}.$$

### 1.4 Theorem 2: Sharper Fourth-Moment Integral & Cleaner Radius
- **Exact fourth-moment bound for finite sub-Gaussian maxima:** Evaluated the fourth-moment tail integral $\mathbb{E}[M_R^4] = \int_0^\infty 4t^3 \Pr[M_R \ge t]\,dt$ via the substitution $s = t^2/(2\sigma^2)$, tightening $\mathbb{E}[M_R^4] \le 12\sigma^4(\ln|\mathcal{N}_\gamma| + 1)^2$ to $\mathbb{E}[M_R^4] \le 8\sigma^4(\ln|\mathcal{N}_\gamma| + 1)^2$ in two explicit lines.
- **Streamlined radius and shell bounds:** Defined $R_0 := 6\eta T L$ directly from $\sigma_1^2 d < 8L^2 \implies \mathbb{E}[\|v_i\|_2^2] < 36 L^2$, and gave explicit elementary inequalities for every covering-number and dyadic-shell logarithm ($\ln(e + \beta \cdot 2^j R_0 \sqrt{n}/L) \le (j + 3)\ln(en)$).

### 1.5 Theorem 3: Unified Packing Proof, Removal of $n \ge 16$ Restriction, & Cleaner Le Cam Step
- **Unified analytic proof of SCO and ERM packing inequalities:** Replaced the separate branch checks (which relied partially on numerical verification in `SOLUTION.md`) with a single self-contained 6-line analytic proof of $2 c p_c z \le \ln(A/(2 p_c))$ for both $c = 4$ (SCO) and $c = 1$ (ERM) using $\ln t \le \frac{2}{e}\sqrt{t}$ ($t > 0$).
- **Strict boundary disjointness:** Defined $E_m := \{w \in \mathbb{R}^d : \|w - u_m\|_2 < r_0\}$ as open balls so $E_1, \dots, E_M$ are strictly pairwise disjoint even on boundaries while $\|w - u_m\|_2 \ge r_0$ holds on $\mathbb{R}^d \setminus E_m$.
- **Removed $n \ge 16$ restriction for DP-ERM:** Added a 3-line two-point ($M = 2$, $k = 1$) argument covering $1 \le n < 16$ and $\varepsilon \in (0, 1]$, extending the DP-ERM lower bound in Theorem 3(3) to **all $n \ge 1, d \ge 1, \varepsilon \in (0, 1]$**.
- **Exact-identity simplification of Le Cam's separation bound:** Rewrote the $\Omega(L'/\sqrt{n})$ separation check using $\max(|a + b|, |a - b|) = |a| + |b|$, making the case split on $|w_1| \le r_0$ vs.\ $|w_1| > r_0$ immediate.

### 1.6 Propositions 4–7: Micro-Rigorous Polish
- **Proposition 4:** Stated pairwise disjointness directly on gradient supports $\{w \in \mathbb{R}^d : \nabla g_m(w) \ne 0\}$ (strictly more general and immune to boundary-closure subtleties) and cross-referenced the $C^1$ quadratic-regularization remark to Theorem 3 Step 1.
- **Proposition 5:** Generalized the data dimension to $z \in \{\pm 1\}^k$ ($\Phi : \mathbb{R}^d \to \mathbb{R}^k$) before specializing to $k = d$, and cited Liu–Kong–Oh (2023) for high-dimensional fingerprinting.
- **Proposition 6:** Clarified that the $U^\perp$-curvature is fixed/data-independent (so $\nabla F(w_T)$ has sensitivity $2L/n$ without knowing $U$), tightened the $U$-component coefficient to $(1 + \beta_U/\beta) \le 2$, and explicitly invoked the $\mathbb{R}^2$ triangle inequality $\sqrt{(a+b)^2 + c^2} \le a + \sqrt{b^2 + c^2}$.
- **Proposition 7:** Tightened the curvature upper bound from $\eta_0 < \min(\frac{\beta}{4\pi}, \frac{\beta}{2n})$ to $\eta_0 < \min(\frac{\beta}{4\pi}, \frac{\beta}{\pi^2 n})$ so that $\gamma_{\mathrm{bad}} = \pi^2 \kappa < 1$ strictly on every period $I_k$ without overlap.

---

## 2. Publication-Ready Typesetting & Build Verification

- **Clean manuscript structure:** Stripped all internal scratchpad/verdict/self-audit meta-talk and local script (`verify.py`) references; organized into seven clean sections (Introduction + Table 1, Preliminaries + Fact 1, Lemmas 1A–1B, Algorithm 1 + Theorems 1–2 + Corollary 1, Algorithm 2 + Theorem 3 + Corollary 2, Propositions 4–7 + Discussion Remarks, Remaining Open Bottlenecks, and 16-entry `\begin{thebibliography}`).
- **Cross-references and citations:** All 16 bibliography entries are cited in the text (0 uncited, 0 missing); all theorems, lemmas, facts, corollaries, propositions, algorithms, equations, and table references resolve cleanly (`??` count: 0).
- **Compilation check:**
  - Command: `/opt/homebrew/bin/tectonic paper.tex` inside `prob-13/`
  - Exit status: `0`
  - Overfull `\hbox` warnings: `0`
  - Undefined references / citations: `0`
  - **Compiled page count:** **21 pages** (`paper.pdf`, 237.6 KiB, US Letter, 11pt, 1-inch margins).
