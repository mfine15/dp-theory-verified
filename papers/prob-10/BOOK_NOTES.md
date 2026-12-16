# Proofs from THE BOOK Edition Notes — DP Open Problem #10

## Overview & Two-Tier Architecture

`book_paper.tex` (compiled to `book_paper.pdf`, 16 pages total, **0 TeX warnings**, **0 undefined references**) reorganizes `paper.tex` into a **Two-Tier *Proofs from THE BOOK* Architecture**:

- **Main Body (Pages 1–7 — 7 pages, self-contained):**
  - **Section 1 (*The $[T^{1/4}, T^{1/3}]$ Mystery*):** Crisp problem formulation, adjacency models, updated 2023–2026 landscape (with all verified citations and Table 1).
  - **Section 2 (*Standard Privacy Primitives*):** Single compact Lemma 1 (Laplace/Gaussian, Gaussian Binary Tree, `AboveThreshold`, basic/advanced composition).
  - **Section 3 (*The Universal Two-Phase $T^{1/4}$ Barrier*):** Isolates the core three-line **Threshold-Indicator Sensitivity Trick** as Lemma 2 ($\|Y(x) - Y(x')\|_2 \le O(1)$ over all of $\mathcal{U} \times \mathbb{Z}$) and gives the streamlined Book proof of Theorem 1 ($O(\varepsilon^{-1} T^{1/4}\sqrt{\log(T)\ln(1/\delta)\ln(T/\beta)})$ on all Phase-2 outputs, with event-level $(\varepsilon,\delta)$-DP with respect to private-phase events).
  - **Section 4 (*Equivalence to the Small-Universe Core $\mathcal{P}(\lceil T^{1/3}\rceil, T)$*):** Proves the polynomial-savings equivalence Theorem 2 via zero-suppressed `AboveThreshold` activation times, fixed-length-$w$ unary state handoff, and a **4-line horizon-padding finish** ($T' = \lceil (3T)^{1+3\xi} \rceil$, $\xi = c_0/2$, single oracle call at $(\varepsilon/3, (T')^{-d})$)—eliminating $r$-bucket plumbing from the Main Body while keeping full mathematical rigor.
  - **Section 5 (*The Open Frontier*):** Distills the remaining $\theta \in [1/4, 1/3]$ gap into the upper-bound core ($\mathcal{P}(\lceil T^{1/3}\rceil, T)$ / $1$-item $\mathcal{A}_1$) and the lower-bound frontier (beyond oblivious two-phase reductions on Phase-2 outputs).

- **Appendix (Pages 8–16):**
  - **Appendix A:** Checkpoint batching (Theorem A.1), flippancy truncation (Theorem A.2), simultaneous per-timestep tail-flippancy analysis of JKRSS'23 Alg. 3 (Theorem A.3 & Corollary A.4), item-level $\Omega(T^{1/3})$ tightness (Theorem A.5), and the HSS'24 Theorem 7 count-sequence barrier plus our presence-trajectory extension (Remark A.6).
  - **Appendix B:** Collapsed $K$-phase barrier $\tilde{O}((TK)^{1/4}/\varepsilon)$ (Theorem B.1) and the online running-activity variant covering both $K=1$ and general $K \le T$ with support $w+K+1$ / $2w+K+2$ (Remark B.2).
  - **Appendix C:** Quantitative $\mathcal{P}(n, T')$ exponent map ($\tilde{O}(n^\gamma (T')^\eta) \Rightarrow \tilde{O}(T^{(\gamma+\eta)/(2\gamma+1)})$), sharpened $r$-bucket super-polylogarithmic transfer upgrading polynomial savings from $c'/4$ to $c'/3$ (Theorem C.1), and the $1$-item unbiased presence sufficient condition $\mathcal{A}_1$ (Theorem C.2).
  - **Appendix D:** Exact $3$-point Discrete Laplace deconvolution, Parity-Fourier bound for additive continual counters, non-additive toy-family escape (Theorem D.1), **unconditional $O(\varepsilon^{3/2})$ truncation upgrade** on the first $\lceil 1/\varepsilon \rceil$ steps (Corollary D.2), scope caveats including the $\{0,1\}$ small-parity counterexample (Remark D.3), and the $d$-level checkpointed tree deconvolution heuristic (Remark D.4).

## Cross-Reference Map (`paper.tex` $\to$ `book_paper.tex`)

| `paper.tex` | `book_paper.tex` | Location & Notes |
|---|---|---|
| Lemma 2.1 | Lemma 1 | Main Body (Sec. 2) |
| Theorem 3 (Two-Phase) | Lemma 2 + Theorem 1 | Main Body (Sec. 3); privacy scoped to private-phase events |
| Theorem 3 ($K$-Phase) + Remark 4.3 | Theorem B.1 + Remark B.2 | Appendix B; online running-activity extended to general $K$ |
| Theorem 4(1) (iff) | Theorem 2 | Main Body (Sec. 4); horizon-padding Book proof with explicit quantifiers |
| Theorem 4(1) (quantitative & $r$-bucket) | Theorem C.1 | Appendix C |
| Theorem 4(2) ($1$-item $\mathcal{A}_1$) | Theorem C.2 | Appendix C |
| Theorems 1A, 1B, 1C, Cor. 1C.1 | Theorems A.1, A.2, A.3, Cor. A.4 | Appendix A; $\max(1, w_{\max}(t))$ and $\varepsilon \ge 1/T$ clarified |
| Theorem 2 + Remark 4.1 | Theorem A.5 + Remark A.6 | Appendix A; HSS'24 count-sequence vs. our presence-trajectory remark |
| Theorem 5 + Remark 5.1 | Theorem D.1 + Cor. D.2 + Remarks D.3–D.4 | Appendix D; adds verified $O(\varepsilon^{3/2})$ truncation corollary |

## Verification of All Referee Fable R2 Fixes

- **R1 (Theorem 4(1) polynomial-savings equivalence & privacy quantifiers):** Stated with polynomial savings ($O(T^{1/3-c})$ iff $O(T^{1/3-c'})$) and explicit quantifiers over every constant $\varepsilon, \beta \in (0,1]$ and every $d > 0$ ($\delta = T^{-d}$). Main Body uses the 4-line horizon-padding proof ($T' = \lceil(3T)^{1+3\xi}\rceil$); Appendix C preserves the quantitative exponent map and $r$-bucket transfer (explicitly requiring oracle failure probability $\beta/(3T)$).
- **R2 (Item-level qualifier for pure $\varepsilon$-DP $\sqrt{T/\varepsilon}$):** Explicitly states *item-level* pure $\varepsilon$-DP in the Abstract, Section 1, and Table 1 when citing JKRSS'23 Theorem 1.7.
- **R3 (All 6 arXiv titles, Tingting Ou, Aryanfard et al. description, JKRSS'23 Thm 1.6):** All 6 arXiv titles replaced with the exact verified arXiv titles; `W. Ou` corrected to `T. Ou` (`CEMMOZ25`); `AHSS25` accurately described as proving improved continual-release lower bounds for insertion-only graph problems and item-level trade-offs; JKRSS'23 Theorem 1.6 cited explicitly as $\Omega(\min(\sqrt{w}/\varepsilon, T^{1/4}/\varepsilon^{3/4}, T))$ for $\delta = o(\varepsilon/T)$ with $\varepsilon$-dependence comparison in Remark 1.
- **R4 (Theorem 3 private-phase privacy scope):** Abstract, Table 1, Theorem 1, Remark 1, and Theorem B.1 explicitly state that privacy holds *with respect to private-phase events* (public phases are read in the clear).
- **Theorem 4 rounding & length slips:** $w \in 8\mathbb{Z}_{\ge 2}$ ensures $\frac{5}{8}w, \frac{3}{4}w, \frac{7}{8}w \in \mathbb{Z}$ with $\frac{w}{8} \ge 2$ (no rounding gap in $S_{\mathrm{good}}(x)$), and stream length is bounded via $|H_{\mathrm{act}}(s)| \cdot w + T \le \lfloor 2T/w \rfloor \cdot w + T \le 3T$.
- **Minor points M1–M6 & Corollary D.2:**
  - **M1:** HSS'24 Thm 7 stated for count sequences; presence-trajectory extension separated into our own Remark A.6.
  - **M2:** Removed unused $\sum |\mathcal{K}_u| \le T$ claim.
  - **M3:** Online running-activity variant explicitly stated and bounded for general $K \le T$ (support $w+K+1$ add/remove, $2w+K+2$ replace) in Remark B.2.
  - **M4:** Corollary A.4 uses $\max(1, w_{\max}(t))$ and notes $\varepsilon \ge 1/T$ for dropping $+ 1/\varepsilon$.
  - **M5:** Scoped to "any lower-bound reduction of this oblivious-query type".
  - **M6:** Remark D.4 states the exact $3$-point inverse filter $\ell_1$-norm $((1+q)/(1-q))^2 \approx 4/(1-q)^2$, matching $c_0 \approx 4$.
  - **Free $O(\varepsilon^{3/2})$ upgrade:** Verified and proved in Corollary D.2: applying Theorem D.1(2) to the prefix $Z^{(T_0)}$ of length $T_0 = \lceil 1/\varepsilon \rceil \le T$ yields $\min_{t \in [T]} |\mathbb{E}[(-1)^{Z_t}]| \le \sinh(1/2)e^{1/2}\varepsilon^{3/2} < 0.86\,\varepsilon^{3/2}$ for all $\varepsilon \in (0,1]$ and $T \ge 1/\varepsilon$, without any $T\varepsilon$ upper bound; Remark D.3 also gives the exact threshold $\cosh(\varepsilon/2)(2/(1+e^{-\varepsilon}))^{T/2} < \sqrt{T}$ where eq. (4) beats the trivial $t=1$ bound $\tanh(\varepsilon/2)$.

## Compilation Check

```bash
/opt/homebrew/bin/tectonic book_paper.tex
```
- Exit code: `0`
- Warnings: `0` (0 overfull/underfull boxes, 0 undefined references/citations)
- Output: `book_paper.pdf` (16 pages: 7-page Main Body + 9-page Appendix & References)
