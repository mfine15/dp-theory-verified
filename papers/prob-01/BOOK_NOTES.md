# Notes on the *Proofs from THE BOOK* Edition (`book_paper.tex`)

## 1. Build Status and Page Breakdown

- **Compiler:** `/opt/homebrew/bin/tectonic book_paper.tex` inside `prob-01/`
- **Result:** `exit 0`, **0 warnings**, **0 overfull/underfull `\hbox`es**, **0 undefined references/citations**
- **Total length:** **14 pages**
  - **Main Body (pp. 1–8 — 8 pages):**
    - Title, Abstract & Section 1 (Introduction, Table 1, Theorem 1, Corollary 1, Theorem 2, Idea of the Two-Tropp Proof): pp. 1–3
    - Section 2 (Preliminaries — Marginals/Fourier, $\mathcal{K}_{\mathrm{SoS}, 2\ell}^{(k)}$, Grothendieck + Gaussian max + Tropp Theorem 4.1.1): pp. 3–4
    - Section 3 (Complete Two-Tropp Proof of Theorem 1 on pp. 4–6; Proof of Corollary 1 on pp. 6–7): pp. 4–7
    - Section 4 (Algorithm $\mathcal{A}_k$ with public-threshold zero fallback, overview of Theorem 2, Open Frontiers): pp. 7–8
  - **Appendix & References (pp. 9–14 — 6 pages):**
    - Appendix A (Complete zCDP Composition, Boosting & Accuracy Proof of Theorem 2): pp. 9–11
    - Appendix B (Finite-Precision Turing-Model Implementation): pp. 11–12
    - Appendix C (Properly Scoped KMOW Fixed-Degree SoS Obstructions): p. 13
    - References (14 cited entries, all verified): pp. 13–14

---

## 2. Independent Verification of the Two-Tropp Proof (Theorem 1)

Every algebraic identity, index range, edge case, and constant in Theorem 1 ($\mathbb{E}_{\widetilde{G}}[\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}} \sum_{U \in \mathcal{Q}_{\le k}} \widetilde{G}_U Y_U] \le 14\, d^{1/4}\sqrt{h\ln(2h)}$, $h = \sum_{j=0}^r \binom{d}{j}$, $l = \ln(2h)$) was re-derived from first principles and checked numerically in Python across $d \in \{2,3,4,5,10,100,10^4\}$ and $r \in \{1,2,3,5,10\}$:

1. **Parameter domain ($d \ge 2, r \ge 1$):**
   - Since $r \ge 1$ and $d \ge 2$, $h = \sum_{j=0}^r \binom{d}{j} \ge 1 + d > d \ge 2$ (including when $r > d$, where $\binom{d}{j} = 0$ for $j > d$, giving $h = 2^d \ge d+1$). Thus $h \ge 3$ and $l = \ln(2h) \ge \ln 6 = 1.791759\ldots > 1$ unconditionally.
   - For $k = 3$ ($r = 1$, $h = d + 1$), $\max_{d \ge 2} \sqrt{\frac{(d+1)\ln(2d+2)}{d\ln(2d)}} = \sqrt{\frac{3\ln 6}{2\ln 4}} = 1.3924 < 1.40$, so $14\,d^{1/4}\sqrt{(d+1)\ln(2d+2)} < 20\,d^{3/4}\sqrt{\ln(2d)}$.
2. **Canonical unique encoding & edge cases:**
   - Every $U \in \mathcal{Q}_{\le k}$ ($1 \le |U| \le 2r+1$) maps injectively to $(a(U), b(U), c(U)) \in A \times B \times C$ via $a(U) = \min U$, splitting the sorted remaining elements into $b(U)$ (first $\le r$) and $c(U)$ (remaining $\le r$).
   - Singletons $U = \{a\}$ map to $(a, \emptyset, \emptyset)$; sets of size $2 \le |U| \le r + 1$ map to $(a, U \setminus \{a\}, \emptyset)$. On every encoded triple $(a,b,c) \in \Phi$, $\{a\}, b, c$ are pairwise disjoint with union $U$, so $y_a y_b y_c = y_U$ identically. Unoccupied cells get $W_{abc} = 0$ and $\widetilde{G}_{abc} = 0$.
   - Eliminates random $k$-partite coloring entirely, removing the $e^{k/2}$ factor and improving general odd-$k$ scaling by $1/\sqrt{r!}$ relative to $d^{k/4}$.
3. **Two pair peels at $D = 1/(h\sqrt{d})$ (no vertex peel):**
   - $|P_{AB}|, |P_{AC}| < 1/D = h\sqrt{d}$. For $Y \in \mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}$, $|\{a\} \oplus b| \le r+1 \le 2r$ and $|c| \le r \le 2r$ (valid for all $r \ge 1$, including $b = c = \emptyset$ where row $\emptyset$ has $M_{\emptyset,\emptyset} = 1$). Repeating Gram vectors across distinct labels preserves unit norm and Grothendieck's inequality.
   - Number of sign pairs: $2^{|P_{AB}| + |C|} \le 2^{h\sqrt{d} + h} < 2^{2h\sqrt{d}}$ (since $\sqrt{d} \ge \sqrt{2} > 1$).
   - Each peel costs $\le K_G \sqrt{2\ln(2^{2h\sqrt{d}})} = 2 K_G\sqrt{\ln 2}\,d^{1/4}\sqrt{h} < 2.969\,d^{1/4}\sqrt{h} < 3\,d^{1/4}\sqrt{h}$; total $< 6\,d^{1/4}\sqrt{h} < 6\,d^{1/4}\sqrt{hl}$.
4. **Weighted SoS Cauchy–Schwarz, diagonal preconditioning, and centering:**
   - With $\alpha_a = d_a + 1/d$, $\sum_a \alpha_a \le 2$, $\alpha_a \ge d_a$, $\alpha_a \ge 1/d$.
   - On all ordered pairs $B^2 \times C^2$ (including diagonals), $\mathbb{E}[N(g,g)]_{(b,b'),(c,c')}$ is nonzero only when $b = b'$ and $c = c'$, where $y_b^2 y_c^2 \equiv 1 \pmod{\{y_i^2 = 1\}}$, contributing $2\sum_a d_a/\alpha_a \le 2d$.
   - With $\lambda = d/h^2$, $u_{bb'} = V_1(b,b') + \lambda$, $v_{cc'} = V_2(c,c') + \lambda$, both traces satisfy $\mathrm{tr}(W_i) \le d + h^2\lambda = 2d$.
   - Congruence on $\Delta N = N(g,g) - \mathbb{E}[N(g,g)]$ in reduced degree-$\le 2r$ monomials $y_{b\oplus b'}, y_{c\oplus c'}$ yields the **$\widetilde{\mathbb{E}}$-free pointwise bound** $Z(g)^2 \le 2\sum_a d_a/\alpha_a + 4d\|X(g,g) - \mathbb{E}[X(g,g)]\|_{\mathrm{op}}$.
5. **Gaussian rotation decoupling:**
   - For independent $g' \stackrel{d}{=} g$, setting $s = (g+g')/\sqrt{2}$ and $t = (g-g')/\sqrt{2}$ gives independent $s, t \sim \mathcal{N}(0, I_{dh^2})$ and the exact bilinear identity $X(g,g) - X(g',g') = X(s,t) + X(t,s)$ (canceling diagonal terms identically; verified to $< 10^{-15}$ numerically).
6. **Two applications of Tropp Theorem 4.1.1 & all four contractions:**
   - First application (conditioned on $t$): $\mathbb{E}_s\|X(s,t)\|_{\mathrm{op}} \le \sqrt{2\ln(p+q)}\,\|\mathrm{blockdiag}(R(t), C(t))\|_{\mathrm{op}}$ with $p = q = h^2$.
   - Second application (in $t$, dimension sum $(n+1)(p+q)$ with $n = dh^2$): the four variance blocks are $\sum_{i,j} M_{ij}M_{ij}^\top$, $\sum_{i,j} M_{ij}^\top M_{ij}$, $\|[M_{ij}]_{i,j}\|_{\mathrm{op}}^2$, and $\|[M_{ji}]_{i,j}\|_{\mathrm{op}}^2$.
   - Contractions (1) and (2) are strictly diagonal and bounded by $V_1/(u\lambda) \le 1/\lambda$ and $V_2/(v\lambda) \le 1/\lambda$.
   - Contraction (3): active rows $(a,b,c; b, b')$ and active columns $(a',b',c'; c, c')$ share key $(a,b',c)$, splitting $[M_{ij}]_{i,j}$ into disjoint rank-one $B \times C$ blocks of norm $\le \sqrt{\Delta'_{AC}(a,c)\Delta'_{AB}(a,b')}/(\alpha_a\lambda) \le dD/\lambda = h/\sqrt{d} = 1/\sqrt{\lambda}$.
   - Contraction (4): identical by swapping $(b,b') \leftrightarrow (b',b)$ and $(c,c') \leftrightarrow (c',c)$ (key $(a,b,c')$).
   - Verified all four contractions numerically $\le 1/\lambda$ across random, singleton-heavy, boundary-at-$D$, and multiscale weights.
7. **Final constants ($8 + 6 = 14$):**
   - $p + q = 2h^2 < (2h)^2 \implies \ln(p+q) < 2l$.
   - Since $h \ge d + 1 \ge 3$, $dh^2 + 1 \le (h-1)h^2 + 1 < h^3 \implies (n+1)(p+q) = (dh^2+1)(2h^2) < 2h^5 < (2h)^5 \implies \ln((n+1)(p+q)) < 5l$.
   - $\mathbb{E}\|X(s,t)\|_{\mathrm{op}} \le \sqrt{4l}\cdot\sqrt{10 l/\lambda} = \sqrt{40}\, l/\sqrt{\lambda} = \sqrt{40}\,hl/\sqrt{d}$.
   - $\mathbb{E}[Z] \le \sqrt{2d + 8\sqrt{40}\,h\sqrt{d}\,l} < \sqrt{(2 + 8\sqrt{40})h\sqrt{d}\,l} < 7.26\,d^{1/4}\sqrt{hl} < 8\,d^{1/4}\sqrt{hl}$ (verified numerically for all $d \ge 2, r \ge 1$; maximum ratio $7.15/8 = 0.894$ at $d=2, r=1$).
   - Adding $< 6\,d^{1/4}\sqrt{hl}$ from Step 2 gives $14\,d^{1/4}\sqrt{h\ln(2h)}$.

---

## 3. Resolution Checklist for `REFEREE_PAPER_TEX_ASTRA.md` and `REFEREE_PAPER_TEX_FABLE.md`

### From Astra (`REFEREE_PAPER_TEX_ASTRA.md`)
- [x] **§5 (Two-Tropp Book proof):** Adopted as the centerpiece Theorem 1 ($14\,d^{1/4}\sqrt{h\ln(2h)}$), eliminating random coloring, $e^k$, vertex peeling, truncation, Matrix Bernstein, and coincidence splits; shaves a full $\log d$ from semi-random 3-XOR to $O((d^{3/2}\log d + \ln(1/\delta_{\mathrm{fail}}))/\varepsilon^2)$ and $\sqrt{\log d}$ from Vadhan 7.9 to leading term $d^{3/4}\log^2 d$.
- [x] **§1 (Vertex peel & Tropp citation & quantifier fix):** Vertex peel deleted; Tropp Theorem 4.1.1 cited directly for rectangular Matrix Gaussian Series; $\widetilde{\mathbb{E}}$-free pointwise bound~\eqref{eq:pointwise-Z} established before expectations and square roots; Remark 3.1 notes the matching-edges tightness example for $\|X(g,g) - \mathbb{E}X(g,g)\|_{\mathrm{op}}$.
- [x] **§2 (Restriction monotonicity, XOR numerical slack, XOR runtime, KMOW scope):** Added $s \le \min(k, 2\ell')$ to restriction monotonicity; Corollary 1 reserves $\varepsilon/2$ numerical slack ($m \ge (196\pi\sqrt{d}\,h\ln(2h) + 4\ln(1/\delta_{\mathrm{fail}}))/\varepsilon^2$) so the certified output $\widehat{\mathrm{alg}}(\mathcal{I}) \le \frac{1}{2} + \varepsilon$; runtime corrected to $O(km) + d^{O(k)}\mathrm{poly}(\log m, \log(1/\varepsilon))$; properly scoped KMOW multiset obstruction in Appendix C with explicit non-extrapolation disclaimer.
- [x] **§3 (zCDP citations, fallback, confidence condition, Vadhan 7.9, $T$ & $S$ bounds, finite precision):**
  - Cited Bun–Steinke [BS16, Propositions 1.3–1.4 and Lemmas 2.3, 2.5] on the interleaved transcript with a fixed deterministic projection rule.
  - Added public data-independent zero fallback for $n < n_{\mathrm{priv}}$ so privacy and polynomial runtime hold for every $n \ge 1$.
  - Stated explicit confidence condition for $n = o(d)$ ($\ln(1/\beta) = O(\mathrm{polylog}\,d)$) and Vadhan 7.9 instantiation: at $\varepsilon = \Theta(1), \beta = d^{-2}, \delta = e^{-\ln^2 d}, \alpha = d^{-1/10}$, Theorem 2 yields $n = O(d^{0.95}\log^3 d) = o(d)$ (improving by $\sqrt{\log d}$ over the $O(d^{0.95}\log^{7/2} d)$ bound from the earlier $\log^{5/2} d$ width!).
  - Fixed $T = O(k\log d)$ uniformly in $k$ (not $\Theta(k\log d)$) and derived $S < n^2$ and $\alpha^{-1} < n$ directly from $n \ge n_{\mathrm{priv}}$ in~\eqref{eq:S-bound}; stated storage/query costs in words and arithmetic operations (noting optional median precomputation).
  - Implemented complete finite-precision Turing-model analysis in Appendix B (halving $\delta, \beta$, rounding/capping on a $\gamma \le \alpha^2/10^5$ grid, symmetric-difference coordinates with $B_2(0, 1/N)$ inner ball and radial feasibility shrinkage, dyadic binary-search normal sampler with truncated-series CDFs to $\mathrm{TV} \le \tau = \min\{\beta/4, \delta/(2(1+e^\varepsilon))\}$ against the rounded-capped ideal transcript).
- [x] **§4 (Removed/narrowed claims & AGK SODA 2021 citation):**
  - Deleted the refuted §5 $1/\alpha^2$ Euclidean Perturb-and-Project lower bound completely.
  - Deleted overclaimed Hopkins Theorem 6.6 Boolean-width claim and approximate-degree / single-form hardness claims for $k = \omega(1)$.
  - Corrected AGK citation to SODA 2021 (`AGK21`); accurately credited AGK (SODA 2021, $1/\varepsilon^5$), GKM (STOC 2022, $1/\varepsilon^5$), and HKM (SODA 2023, $1/\varepsilon^4$, Remark 4.2), softening wording to "answering the constant-degree polynomial-time case of [HKM23, Remark 4.2]" and avoiding overattributing prior losses solely to row-$\ell_1$ bounds or Gaussian vs. Rademacher tails.

### From Fable (`REFEREE_PAPER_TEX_FABLE.md`)
- [x] **§5(1) (False intermediate $s=1$ level inequality):** Eliminated completely by the coloring-free canonical encoding in Theorem 1.
- [x] **§5(2) ($\widetilde{\mathbb{E}}$-free majorants):** Pointwise $\widetilde{\mathbb{E}}$-free upper bound~\eqref{eq:pointwise-Z} proved before taking expectations.
- [x] **§5(3) (Corollary 1 $\varepsilon/2$ slack & $O(km)$ input scan):** Both fixed in Corollary 1.
- [x] **§5(4) ($S$ runtime bound):** Replaced with the clean unconditional $S < n^2$ directly from $n \ge n_{\mathrm{priv}}$.
- [x] **§5(5) (Attribution & HKM Remark 4.2 wording):** Fixed (`AGK21` SODA 2021, accurate exponents, softened to "answering the constant-degree polynomial-time case of [HKM23, Remark 4.2]").
- [x] **§6 (Polish):** Cited Bun–Steinke Proposition 1.4 for pure-DP $\Rightarrow$ zCDP and noted in Appendix A that no attempt was made to optimize boosting constants ($C_S = 5 \cdot 10^5$).
