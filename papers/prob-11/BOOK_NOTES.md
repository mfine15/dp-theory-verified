# *Proofs from THE BOOK* Edition Notes (`book_paper.tex` / `book_paper.pdf`)

This document records the architecture, proof simplifications, theorem correspondence, referee-fix verification, and build audit for the *Proofs from THE BOOK* edition of DP Open Problem #11: [book_paper.tex](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-11/book_paper.tex) and [book_paper.pdf](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-11/book_paper.pdf).

---

## 1. Two-Tier Book Architecture

The manuscript is organized into two cleanly separated halves totaling **16 pages** (`11pt` `article`, `0.9in` margins):

- **Main Body (Pages 1–8 — *Proofs from THE BOOK*, exactly 8 pages):** Presents the cleanest, shortest, completely self-contained proofs of the three Book-grade pillars, with transparent scope boundaries (including the high noiseless state $\operatorname{qrank}(A^{(r)}) = r \gg \mathrm{polylog}\,T$ disclosure) stated up front in Section 1:
  1. **Section 2 — Theorem 1 (Minimal Realization Equivalence):** $s(M) = \operatorname{qrank}(M)$ for general causal MIMO linear streaming operators, plus the Mode I vs.\ Mode II distinction.
  2. **Section 3 — Theorems 2 & 3 (Block-Hankel Lower Bound + $0/1$ Toeplitz Separation):** The 4-line Block-Hankel tail-nuclear-norm lower bound (Theorem 2, valid in Mode II with arbitrary multi-channel $L$, unconstrained non-causal $R$, bias $\Delta = A - LR$, and any $\sigma_{\varepsilon,\delta} > 0$) and its 3-line application to $r$-interleaved prefix sums $A^{(r)}$ yielding $\Omega(\min(1,\sigma_{\varepsilon,\delta})\sqrt{T/s})$ versus $\Theta(\log(T/r))$ and a single $0/1$ Toeplitz workload forcing $T^{1/2-o(1)}$ error for all $s = O(\mathrm{polylog}\,T)$ (Theorem 3).
  3. **Section 4 — Theorem 4 ($O(\log T)$-State Stieltjes BLTs for Completely Monotone Workloads):** The 4-stage positive-pole BLT theorem via (i) the single skew-symmetric Hilbert dual witness $Z = I_T + W$ + 1-line Abel summation identity, (ii) an ultra-clean 6-line Stieltjes envelope + Parseval $L^1$ bound, (iii) Nevanlinna--Herglotz square root representation, and (iv) clipped geometric-dyadic pole discretization into $s \le 2\lceil\log_2 T\rceil$ real poles in $(0, 1 - 1/T)$.
  4. **Section 5 — Open Directions:** Concise statement of the three remaining open problems (low-state $s(A) = O(\mathrm{polylog}\,T)$, sharp asymptotic constant $\frac{1}{\pi}\ln T + O(1)$, and increasing rational workloads / poly-time $O(1)$-approximation).

- **Appendix (Pages 9–16 — Complete Technical Companion, exactly 8 pages):**
  - **Appendix A:** Asymmetric spectral-envelope principle (Theorem 5) and the two one-line sharpenings of Step 2 yielding $C'' < 7.27 < 8$ ($< 6.77 < 7$ for $T \ge 4$) and $C' < 23.95 < 24$ ($< 22.31 < 23$ for $T \ge 4$) (Proposition A.1).
  - **Appendix B:** Exact $\gamma_2 = 1$ block matrix $A_{\mathrm{block}}^{(r)}$ with matching closed-form Schur--Horn upper bound $\sqrt{(1-s/r)B} + s/r$, and the single universal all-$s$ matrix $A_{\mathrm{univ}}$ for $T \ge 64$ (Theorem 6).
  - **Appendix C:** Exact streaming hierarchy with explicit parameter ranges for every strict inclusion, unconditional non-Toeplitz $\Omega(\sqrt{T/b})$ banded barriers on $P_T$, and the Mode-I vs.\ Mode-II separation on sliding windows $W^{(w)}$ (Theorem 7).
  - **Appendix D:** $K$-frequency modulated completely monotone upper bound ($C'' < 8$, Theorem 8), Vandermonde refutation of general optimality + $L(z^r)$ sharpness on $A^{(r)}$ (Remark D.1), and $O(\log w)$-state arcsin-quadrature BLT for sliding windows $W^{(w)}$ independent of $T$ (Theorem 9).
  - **Appendix E:** John-ellipsoid block factorization (Lemma E.1) and Mode-I HODLR upper bound with simultaneous per-step state $s_t(L) + s_t(R) \le q\lceil\log_2 T\rceil$ and cost $(1 + \sqrt{q}\lceil\log_2 T\rceil)\gamma_2(A)$ (Theorem 10).
  - **Appendix F:** Self-contained 5-line Borsuk--Ulam proof extending $s(M) \ge \operatorname{qrank}(M)$ to all nonlinear online algorithms with continuous state-transition maps and arbitrary (possibly discontinuous) readout maps, generalized directly to multi-channel causal MIMO operators $M \in \mathbb{R}^{m_{\mathrm{out}}\times m_{\mathrm{in}}}$ (Proposition F.1, following Andersson--Yehudayoff, Lemma 7).

---

## 2. Key Book-Grade Proof Simplifications

Beyond the two-tier split, we introduced two further proof simplifications in the Main Body (while retaining every razor-sharp constant in Appendix A) and one new self-contained proof in Appendix F:

1. **Effortless Step 2 of Theorem 4 (Main Body, $C'' < 12$, $C' < 39$):**
   - *Kernel domination $\le 3$ without Taylor-series bookkeeping:* For $\lambda > \gamma = 1 - 1/T \ge 1/2$ and $|\theta| \le 2\delta$, the triangle inequality gives $|1 - \gamma e^{i\theta}| \le \delta + |\theta| \le 3\delta$ directly. For $2\delta < |\theta| \le \pi$, concavity of $\sin$ on $[0, \pi/2]$ gives $\sin(|\theta|/2) \ge |\theta|/\pi > 2\delta/\pi$, whence
     $$\frac{|1 - \gamma e^{i\theta}|^2}{|1 - \lambda e^{i\theta}|^2} \;\le\; 1 + \frac{\delta^2}{4\gamma\sin^2(\theta/2)} \;<\; 1 + \frac{\pi^2}{8} \;<\; \frac{9}{4},$$
     yielding the uniform bound $2 \cdot \frac{3}{2} = 3$ across all three regimes and $|A_T(e^{i\theta})| \le 3\sqrt{2}\,|F(e^{i\theta})|$ via the quadrant inequality.
   - *Three-line Parseval $L^1$ bound:* Using only the elementary identity $(2k+2)^2 = (2k+1)(2k+3) + 1$, induction gives $c_k^2 \le \frac{1}{2k+1}$, so $\sum_{k=0}^\infty c_k^2 \tilde{\lambda}^{2k} \le \sum_{m=0}^\infty \frac{\tilde{\lambda}^m}{m+1} \le \frac{e}{e-1}\sum_{m=0}^{T-1}\frac{\lambda^m}{m+1}$, giving $\frac{1}{2\pi}\int_{-\pi}^\pi |F(e^{i\theta})|\,d\theta \le \frac{e}{e-1} H_a$.
   - Combining with Step 3 (Nevanlinna--Herglotz) and Step 4 (clipped geometric-dyadic discretization, $\varepsilon = \sqrt{2}(2^{1/4}-1)$) gives $C'' = 3\sqrt{2}\frac{1+\varepsilon}{1-\varepsilon}\frac{e}{e-1} < 11.62 < 12$ and $C' = \sqrt{1+\pi^2}\,C'' < 38.30 < 39$ directly in the Main Body. Appendix A then drops $3 \to 2.486$ and $\frac{e}{e-1} \to 1.195$ to achieve $C'' < 7.27 < 8$ ($< 6.77 < 7$ for $T \ge 4$) and $C' < 23.95 < 24$ ($< 22.31 < 23$ for $T \ge 4$). (Also corrected a minor downward rounding in `paper.tex`, where $6.76669$ had been printed as `< 6.766`; `book_paper.tex` uses `< 6.767 < 6.77 < 7`.)
2. **Direct arbitrary-$T$ invocation in Theorem 3(3):** Instead of truncating $\mathcal{E}_F$ to $T_0$ and losing track of the $1/\sqrt{T}$ vs.\ $1/\sqrt{T_0}$ normalization, Theorem 3(3) applies Theorem 2 directly to the full $T \times T$ matrix $A_T^{(r)}$ on its leading $T_0 \times T_0$ submatrix ($T_0 = 2r\lfloor T/(2r)\rfloor \ge T/2$), transparently displaying the exact Frobenius truncation factor $\sqrt{T_0/T} \ge 1/\sqrt{2}$.
3. **Self-contained 5-line MIMO continuous-state Borsuk--Ulam proof (Proposition F.1):** Explicitly verifies that Andersson--Yehudayoff's argument needs continuity *only* of the state-transition maps (arbitrary readout maps allowed) and applies verbatim to multi-channel causal matrices $M \in \mathbb{R}^{m_{\mathrm{out}}\times m_{\mathrm{in}}}$.

---

## 3. Theorem Correspondence (`paper.tex` $\to$ `book_paper.tex`)

| `paper.tex` | `book_paper.tex` | Tier / Section |
| :--- | :--- | :--- |
| Theorem 1 (Minimal Realization) | Theorem 1 (`thm:realization`) | Main Body, Section 2 |
| Theorem 2 (Block-Hankel Lower Bound) | Theorem 2 (`thm:block-hankel`) | Main Body, Section 3 |
| Theorem 3, Part A ($0/1$ Toeplitz Separation) | Theorem 3 (`thm:separation-toeplitz`) | Main Body, Section 3 |
| Theorem 6, Part A (Completely Monotone BLT) | Theorem 4 (`thm:cm-blt`) + Proposition A.1 (`prop:tight-constants`) | Main Body, Section 4 + Appendix A |
| Theorem 5 (Spectral Envelope Principle) | Theorem 5 (`thm:spectral`) | Appendix A |
| Theorem 3, Part B ($A_{\mathrm{block}}^{(r)}$ & $A_{\mathrm{univ}}$) | Theorem 6 (`thm:univ`) | Appendix B |
| Theorem 4 (Hierarchy, Banded, Sliding Windows) | Theorem 7 (`thm:hierarchy`) | Appendix C |
| Theorem 6, Part B ($K$-Frequency) + Remark 5.1 | Theorem 8 (`thm:kfreq`) + Remark D.1 (`rem:kfreq`) | Appendix D |
| Theorem 6, Part C (Sliding Windows $O(\log w)$) | Theorem 9 (`thm:sliding`) | Appendix D |
| Lemma 6.1 + Theorem 7 (Mode-I HODLR) | Lemma E.1 (`lem:john`) + Theorem 10 (`thm:hodlr`) | Appendix E |
| Remark 2.1 (Andersson--Yehudayoff) | Proposition F.1 (`prop:continuous`) | Appendix F |

---

## 4. Verification of Round-2 Referee Fixes (`REFEREE_FABLE_R2.md`)

Every mandatory and optional item from `REFEREE_FABLE_R2.md` is verified fixed with zero residual errors:

- **N1 (`A_univ` threshold):** Theorem 6(2) (Appendix B) states $T \ge 64$ (with elementary proof $T/(4\log_2 T) \ge 8/3 > 2$) and explicitly notes the exact threshold $T \ge 44$ where $T \ge 8\log_2 T$.
- **N2 (No uncertified $T = 512$ claim):** No numerical certification table or uncomputed $T = 512$ claim appears anywhere in `book_paper.tex`.
- **N3 (Explicit range bounds in Streaming Hierarchy):** Theorem 7(1) (Appendix C) states exact ranges for all three strict inclusions:
  - $\mathrm{Causal}\; b\text{-Banded}\; L \subsetneq \mathrm{Mode\text{-}II}\; (b-1)\text{-State}$ for $2 \le b < T$ (witnessed as operator classes by $L = P_T$ with $s(P_T) = 1$, and as costs on $A = P_T$ for $2\lceil\log_2 T\rceil + 1 \le b \ll T$; equality at $b = 1$ with one channel per step and at $b \ge T$).
  - $\mathrm{Mode\text{-}I}\; s\text{-State} \subsetneq \mathrm{Mode\text{-}II}\; s\text{-State}$ for $0 \le s \le \lfloor T/2\rfloor - 1$ (via $W^{(2s+2)}$, and cost/bias separation for $2\lceil\log_2 w\rceil \le s \le (w-1)/2$).
  - $\mathrm{Mode\text{-}II}\; s\text{-State} \subsetneq \mathrm{Unconstrained}\; \gamma_2$ for $0 \le s \le c T$ (explicitly $s = 0$ on $P_T$ for $T \ge 2$, $1 \le s \le T/20$ on $A_{\mathrm{block}}^{(2s)}$, or $1 \le s \le T/8$ with $T/s$ sufficiently large on $A_T^{(2s)}$; as operator classes, $0 \le s \le T - 2$).
- **N4 (Frobenius truncation factor in Theorem 3(3)):** Explicitly states and proves the exact factor $\sqrt{T_0/T} \ge 1/\sqrt{2}$ in the Frobenius bound for arbitrary $T$ with $r \le T/4$.
- **N5 (Deduplicated bibliography & full survey metadata):** McKenna (`arXiv:2405.15913`, *Scaling up the banded matrix factorization mechanism for differentially private ML*, 2024) appears once, and Pillutla et al. (`arXiv:2506.08201`, *Correlated noise mechanisms for differentially private learning*, 2025) includes full authors and title.
- **N6 ($\min(1, \sigma_{\varepsilon,\delta})$ in every biased lower-bound summary):** Explicitly included in the Abstract, Table 1, Theorem 2, and Theorem 3.
- **Citation-check refinement (Andersson--Yehudayoff):** Proposition F.1 drops continuity of readout maps (requiring only continuous state-transition maps) and gives the full MIMO multi-channel Borsuk--Ulam proof.

---

## 5. Build Audit

- **Command:** `/opt/homebrew/bin/tectonic book_paper.tex`
- **Exit code:** `0`
- **Warnings:** **0** (`0` undefined references, `0` undefined citations, `0` `hyperref` PDF-string warnings, `0` `Overfull \hbox` / `Underfull \hbox` warnings).
- **Output:** `book_paper.pdf` — **16 pages** (Pages 1–8 Main Body; Pages 9–16 Appendix + References), ~221 KiB.
