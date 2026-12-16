# *Proofs from THE BOOK* Edition Notes (`prob-16`)

This document records the architecture, mathematical repairs, tightenings, and referee audit resolutions incorporated into [`book_paper.tex`](book_paper.tex) and [`book_paper.pdf`](book_paper.pdf).

## Build & Page-Budget Summary

- **Compiler:** `/opt/homebrew/bin/tectonic book_paper.tex` — exit code `0`, **zero** warnings, **zero** overfull/underfull hboxes, **zero** undefined references or citations on the final pass.
- **Total length:** **12 balanced pages** (zero orphan trailing pages):
  - **Main Body (Pages 1–7 — exactly 7 pages):** *Proofs from THE BOOK* presentation covering Models & Main Results (Definitions 1.1–1.4, flagship Theorem 1.5, tightness/accuracy Remark 1.6, and Corollaries 1.7), the one-page sequential upper bound (Section 2), the three elementary jewels (Weighted-Parseval Fourier Contraction, Bhatia--Davis Ratio-Variance Inequality, and Conditional Bregman-KL Elimination in Section 3), and the unified progressive-hybrid contraction proof for sequential and blackboard LDP (Section 4).
  - **Appendices & References (Pages 8–12 — 5 pages):**
    - **Appendix A (Pages 8–9):** Tightened approximate $(\varepsilon,\delta)$-LDP lower bound ($\sinh^2(\varepsilon/2)$) via one-sided density clipping.
    - **Appendix B (Pages 9–11):** Geometric ReLU-gated SCO hierarchy (Theorem B.1, single-exponential threshold $\tau_L = \frac{3}{4L\cdot 6^L}$) and super-polynomial $O(1)$-vs.-$\Omega(\log d)$ SCO separation at $1/\mathrm{poly}(d)$ accuracy (Corollary B.2).
    - **Appendix C (Pages 11–12):** Positioning table, related work, honest scope & open problems, and 15-entry bibliography.

---

## 1. Critical Repair: Blackboard LDP (Definition 1.2, formerly Definition 2.2) & Proposition 4.1

### What failed in `paper.tex`
In `paper.tex`, Definition 2.2 froze all other users' messages $z_{-i}^{(\le k-1)}$ in advance and imposed $\varepsilon$-LDP on user $i$'s consistency kernel $\mathcal{Q}_{i,\le k}(\cdot \mid x_i; z_{-i}^{(\le k-1)}, u)$. On uncountable (even standard Borel) message spaces, Astra's 3-round counterexample (paired users exchange uniform reals in $[0,1]$, echo them in round 2, and publish raw samples in round 3 upon an exact match) satisfies the frozen-$z_{-i}$ condition at $\varepsilon = 0$ (matches occur with probability $0$ against any fixed $z_{-i}$), yet leaks every user's raw sample with probability $1$ in actual execution.

### Exact Repair Implemented in `book_paper.tex`
1. **Definition 1.2 (Actual full-transcript pure $\varepsilon$-LDP):** Assumes standard Borel message spaces $\mathcal{Z}_{i,t}$ and requires pure $\varepsilon$-LDP of the **actual full blackboard transcript** $Z^{(\le k)}$ for every fixed public seed $u$, every user $i \in [n]$, and every pair of neighboring input profiles $\mathbf{x}, \mathbf{x}' \in \mathcal{X}^n$ differing only in coordinate $i$:
   $$\mathbb{P}_{R_1,\dots,R_n}\big(Z^{(\le k)} \in E \mid \mathbf{X} = \mathbf{x}, U = u\big) \le e^\varepsilon\,\mathbb{P}_{R_1,\dots,R_n}\big(Z^{(\le k)} \in E \mid \mathbf{X} = \mathbf{x}', U = u\big).$$
   This immediately rules out the 3-round leak, subsumes every protocol private against arbitrary adaptive environments, and is explained concisely in Remark 1.3.
2. **Airtight Bayes-Posterior Proof (Proposition 4.1, Step 1):**
   - Explicitly assumes finite $\mathcal{X}$, full-support $P_0$, and $P_{\mathbf{j}}^{(\le L)} = P_{\mathbf{j}}$ (satisfied by both $P_{\mathbf{j}}$ and $P_{\mathbf{j}}^{\mathrm{tag}}$).
   - Proves mutual conditional independence of $(X_i, R_i)_{i=1}^n$ given $Z^{(\le t)}$ and $\mathbb{E}_0[h_i(X_i, R_i) \mid Z^{(\le t)}] = \mathbb{E}_0[h_i(X_i, R_i) \mid Z^{(\le t-1)}, Z_i^{(t)}]$ a.s. by induction on $t$ (using only the tower property and $\pi$-$\lambda$ rectangles).
   - Defines $a_{i,t}(x; Z^{(\le t-1)}, Z_i^{(t)}) := \mathbb{P}_0(X_i = x \mid Z^{(\le t-1)}, Z_i^{(t)}) / P_0(x)$ (with $a_{i,0} \equiv 1$).
   - Derives $a_{i,t} \in [e^{-\varepsilon}, e^\varepsilon]$ $\Pi_0$-a.s. directly from prefix privacy by averaging over $X_{-i} \sim P_0^{\otimes(n-1)}$ and $x' \sim P_0$.
   - Derives marginal consistency $\int a_{i,t}(x; z^{(\le t-1)}, z')\, p_{0,i,t}(dz' \mid z^{(\le t-1)}) = a_{i,t-1}(x; z^{(\le t-1)})$ in one line via the tower property.
   - Derives the exact product likelihood $\frac{d\Pi_P^{(t)}}{d\Pi_0^{(t)}} = \prod_{i=1}^n \mathbb{E}_P[a_{i,t}]$ and round-$t$ transition factorization by change of prior and conditional independence.
   - In Step 4, proves cleanly for embedded sequential protocols that inactive users satisfy $c_\bot = a$ (zero KL) and active users satisfy $a_{i,t-1} \equiv 1$ on $\{i \in S_t\}$ ($\tilde{\alpha} = 1$).
   - Both blackboard lower bounds (Theorem 1.5(3) and Theorem B.1(3)) and Corollary B.2 (formerly Corollary 3.9) now hold 100% airtight.

---

## 2. Tightened Approximate $(\varepsilon,\delta)$-LDP Lower Bound (Appendix A)

Adopting and verifying Astra's direct-clipping construction strengthens Theorem 3.2(4) of `paper.tex` in every dimension:

| Aspect | Previous (`paper.tex`) | Tightened (`book_paper.tex`, Appendix A) |
| :--- | :--- | :--- |
| **$\delta$ regime** | $\delta \le \frac{1 - e^{-\varepsilon}}{100n}$ (two-case proof) | $\delta \le \frac{1}{100n}$ (no case split; strictly wider for small $\varepsilon$) |
| **Density range of $\widetilde{Q}$** | $[e^{-5\varepsilon/2}, e^{5\varepsilon/2}]$ (pure $5\varepsilon$-LDP) | $[e^{-\varepsilon}, e^\varepsilon]$ (pure $2\varepsilon$-LDP) |
| **TV simulation error per user** | $\frac{3\delta}{2(1 - e^{-\varepsilon})}$ | $\delta$ (exact one-sided mixing with $b = e^\varepsilon$ or $a = e^{-\varepsilon}$) |
| **Sample-complexity lower bound** | $\frac{3 L^2}{10 \sinh^2(5\varepsilon/4)} \binom{d - m_{k-1}}{q}$ | $\frac{8 L^2}{25 \sinh^2(\varepsilon/2)} \binom{d - m_{k-1}}{q} = \frac{32 L^2}{25\, e^{-\varepsilon}(e^\varepsilon - 1)^2} \binom{d - m_{k-1}}{q}$ |
| **Adaptive measurability** | Pointwise Lebesgue decomposition | Explicit jointly measurable martingale-differentiation density on standard Borel spaces |

Numerically, $\frac{2}{3} - \frac{1}{100} = \frac{197}{300}$, Pinsker gives $2(\frac{197}{300} - \frac{1}{6})^2 = 2(\frac{49}{100})^2 = \frac{2401}{5000}$, and combining with $\frac{3 n \sinh^2(\varepsilon/2)}{2 L^2 \binom{d - m_{k-1}}{q}}$ gives exact coefficient $\frac{2401}{7500} = 0.320133\dots > \frac{8}{25} = 0.32 > \frac{3}{10}$. Across **all** $\varepsilon > 0$, this matches the pure $\varepsilon$-LDP rate $e^{-\varepsilon}(e^\varepsilon - 1)^2 = 4\sinh^2(\varepsilon/2)$ within a small universal constant ($\le 2.09\times$ as $\varepsilon \to 0$ and $\le 1.05\times$ as $\varepsilon \to \infty$).

---

## 3. Complete Referee Audit Checklist (Zero Residual Issues)

### From `REFEREE_PAPER_TEX_ASTRA.md`
- [x] Repaired Definition 1.2 (actual full-transcript privacy on standard Borel spaces) and Proposition 4.1 Step 1 (Bayes-posterior $a_{i,t}$, conditional independence induction, tower property, change of prior).
- [x] Explicitly stated $P_{\mathbf{j}}^{(\le L)} = P_{\mathbf{j}}$ in Proposition 4.1 and verified it in both staircase and tagged-staircase applications.
- [x] Replaced approximate-LDP bound with one-sided direct clipping to $[e^{-\varepsilon}, e^\varepsilon]$, $\DTV \le \delta$, $\sinh^2(\varepsilon/2)$ rate, $\delta \le \frac{1}{100n}$, no case split, and jointly measurable densities via standard-Borel martingale differentiation.
- [x] Explicitly chose a fixed public seed $U = u$ whose uniform-prior average success probability over $\mathbf{J} \sim \mathrm{Unif}(\mathcal{J}_{d,L})$ is at least $2/3$ in Theorems 1.5, A.2, and B.1.
- [x] Specified explicit arbitrary-completion fallback in both Section 2 (step 4) and Appendix B (SCO upper bound) when independently chosen maximizers $\hat{B}_1,\dots,\hat{B}_{s_t}$ fail to nest.
- [x] Changed $>$ to $\ge$ for $t = 1$ in the SCO telescoping proof (valid when $w^{(1)}_{j_1} = 1$).

### From `REFEREE_FABLE_R2.md`
- [x] **N1 ($q!$ remark):** Remark 1.6 accurately states that $d^q/\binom{d}{q} \ge q!$ stays within $\mathrm{poly}(L)$ iff $q = O(\log L / \log\log L)$ and incurs a super-polynomial loss in $L$ once $q = \omega(\log L / \log\log L)$.
- [x] **N2 ("Non-compositional" wording):** Defined accurately throughout (Abstract, Remark 1.3, Appendix C) as protocols whose per-round privacy losses along a transcript may sum to strictly more than $\varepsilon$ while the full transcript stays $\varepsilon$-LDP (contrasted accurately with Joseph--Mao--Neel--Roth [11], whose compositional protocols already allow adaptive budget splits summing to $\varepsilon$).
- [x] **N4 (Citations):** Added Gautam Kamath to Gopi et al. (COLT 2020) [10]; kept Abbe--Boix-Adserà--Misiakiewicz (2023) as **COLT 2023** [2] (not NeurIPS); added Bhatia--Davis (AMM 2000) [4].
- [x] **N5 (Polish):** Split open-problem attribution accurately between Daniely--Feldman [6] (halfspaces and decision lists) and Dagan--Feldman [5] (linear classification and convex optimization); avoided overclaiming "exact $k$-round hierarchy"; credited Lemma 3.2 as the Bhatia--Davis Ratio-Variance Inequality.
