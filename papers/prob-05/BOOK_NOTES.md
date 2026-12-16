# Book Edition Notes — DP Open Problem #05

**Files produced:**
- `book_paper.tex` — *Proofs from THE BOOK* two-tier edition (15 pages total: 8-page Main Body + 7-page Technical Appendices & Bibliography)
- `book_paper.pdf` — Compiled cleanly via `/opt/homebrew/bin/tectonic book_paper.tex` (`exit 0`, **0 warnings**, **0 overfull hboxes**, **0 undefined references**)
- `BOOK_NOTES.md` — This design and verification record

---

## 1. Two-Tier *Proofs from THE BOOK* Architecture

### Main Body (Pages 1–8)
Designed to present the two structural jewels of the paper with maximum conceptual inevitability, effortless notation, and zero giant arithmetic constants:

1. **Section 1–2 (LP Minimax Framework):**
   - Introduces the exact fractional covering number $\Cov_{\alpha}(\cC;\cH)$ and proves the Exact LP Collapse (Proposition 2.1), group-privacy sample-complexity lower bound, Von Neumann dual packing characterization, and convex-hull geometry of $\DRDim_{\alpha}$ in one compact proposition.
   - Moves the routine public-coin communication simulation proof of Proposition 2.1(4) to Appendix A.

2. **Section 3 (Jewel I — Proper vs. Improper Pure-DP via Rademacher–Parseval):**
   - **Lemma 3.1 (Pairwise Column Separation):** 4-line observation that any proper cover separates all effective points in $L_1(\mu)$, highlighting conceptually why proper learning is governed by $\VC(\cC^*)$ whereas improper learning escapes it.
   - **Theorem 3.2 (Universal Dual-VC Lower Bound):** 8-line Haussler packing + Sauer–Shelah proof giving $\ln\Cov_{\alpha}^{\prop}(\cC) \ge \frac{\ln|\Xeff|}{d^*} - (2+2\ln 2)$ and $\ge \frac{\ln|\cC|}{d\cdot d^*} - (3+2\ln 2)$.
   - **Lemma 3.3 (Direct Rademacher–Parseval Bound):** Stripped down to a **7-line Fourier proof on the Boolean cube** yielding $\VC(\cC^*) \le (1-2\alpha)^{-2}e^{k'}$ for arbitrary (finite or infinite) $\cC$ and arbitrary $\cH$, avoiding both Assouad's exponential blow-up and random-walk case splits in the main body.
   - **Theorem 3.4 (Universal $\ln\ln|\cC|$ Floor & Complete Infinite-Class Dichotomy):** Clean combination of primal VC packing, Haussler packing, and Parseval giving exact leading constant~$1$ and proving proper pure-DP learnability $\iff |\cC| < \infty$ (for countable and uncountable $\cC$ alike).
   - **Proposition 3.5 (Impossibility over Countable Hypothesis Spaces):** Self-contained 5-line proof extending Bun–Nissim–Stemmer–Vadhan (Theorem 7.2) from point functions at $(1/3,1/3)$ to *all* infinite concept classes at every $\alpha < 1/2, \beta < 1, \varepsilon > 0$.
   - **Theorem 3.6 (Uniform $(2+o(1))$ Proper Derandomization):** Clean minimax + Hoeffding proof showing that the double-log floor size bound directly absorbs the Newman-style $\ln\ln(|\cC|\cdot|\Xeff|)$ overhead, without decimal constant bookkeeping in the main body.
   - **Theorem 3.7 (Exponential Accuracy-Threshold Phase Transition):** Crisp statement + 4-line conceptual mechanism in the main body, establishing leading-constant-$1$ sharpness of the floor and exponential failure of accuracy boosting.

3. **Section 4 (Jewel II — Complemented Forests vs. High-Girth Expanders):**
   - **Lemma 4.1 (Complemented Forests Have $O(1)$ Complexity):** 8-line parent-hashing proof giving $\ln\Cov_{1/4}(M) < 6.68$ and $\PRDim_{1/4,1/4}(M) \le \ln 1098 =: C_0$.
   - **Theorem 4.2 (High-Girth Expanders Have Unbounded Complexity):** **Major Book simplification!** Replaces the 35-line probabilistic $G(N,N,p)$ / $200^{2k}$ / Chernoff–Bennett proof in the main body with a **10-line algebraic proof** via Lubotzky–Phillips–Sarnak bipartite $d$-regular Ramanujan graphs $X^{p,q}$ and the 5-line bipartite Expander Mixing Lemma, yielding arbitrarily large girth and $\PRDim_{1/4,1/4} \ge \ln(d/64)$ (as well as simultaneous $\Omega(\sqrt{\log N})$ girth and $\PRDim$).
   - **Theorem 4.3 (Forbidden-Submatrix & Nested Finite-Family Shattering Barriers):** 10-line coup de grâce combining Lemma 4.1 and Theorem 4.2.
   - **Theorem 4.4 & Observation 4.5:** Concise statements of the finite-vs.-finite Hanf locality barrier and $\Rone(M)$ / $\BPP^0$ equivalence, followed by the three open questions (Section 5).

### Technical Appendices (Pages 9–15)
Preserves **100%** of the tightened explicit bounds and extended proofs from `paper.tex`:
- **Appendix A:** Sharpened Rademacher–Parseval factor $\kappa(\alpha) = 1$ ($\alpha < 1/4$) and $\kappa(\alpha) = \frac{3}{4(1-2\alpha)^2}$ ($\alpha \ge 1/4$) via exact symmetric random-walk $L_1$-norm induction (Theorem A.1), explicit non-asymptotic floor and $(2+o(1))$ derandomization constants ($2k' + 2\ln(k'+2.6) + C_{\alpha} + 2\ln(1/\eta) + \ln\ln(2/\eta) + 1.1$, Corollary A.2), and the self-contained proof of Feldman–Xiao communication equivalence.
- **Appendix B:** Exact $11$-bit $\Rone_{1/16}$ forest sketch and general arboricity-$a$ bounds ($\Rone_{1/16} \le 6a + \lceil\log_2 a\rceil + 9$, $\ln\Cov_{1/4} \le a\ln(8e) + \ln(128a)$, $\PRDim_{1/4,1/4} \le a\ln(8e) + \ln a + 5.19$; Theorem B.1).
- **Appendix C:** Complete self-contained probabilistic alteration high-girth expander construction on $G(N,N,p)$ with $\ln\Cov_{1/4} \ge \ln(d/27)$ and $\PRDim_{1/4,1/4} \ge \ln(d/36)$ (Theorem C.1).
- **Appendix D:** Full proof of the exponential accuracy-threshold phase transition (Theorem 3.7), the complete proper-vs.-improper separation map (Table 1), and short proofs of the two previously unproven table entries ($k$-sparse proper $\Theta_{\alpha}(k\log(N/k))$ and $\cC_N$ improper $\Theta_{\alpha}(\log\log N)$).
- **Appendix E:** Complete proof of the finite-vs.-finite first-order / Hanf locality barrier (Theorem 4.4) and the 12-parameter dimension failure table (Table 2).

---

## 2. Verification of All Mandatory Referee Fable R2 Fixes

| Fable R2 Item | Status | Exact Location & Implementation in `book_paper.tex` |
| :--- | :--- | :--- |
| **R1 (Plain containment & LDim columns)** | **Fixed** | Theorem 4.3(2) & Remark right after it: stated for **plain containment** $A \le B$ (submatrix up to row/column permutations), with $\cW_m$ for $\LDim$ defined as matrices with $2^m$ rows and **at most $2^m - 1$ columns** realizing a depth-$m$ Littlestone tree with nodes labeled by columns (allowing repeated labels such as $\INDEX_2$). Explicitly sets $f_1(\infty) := \infty$ and remarks that the identical proof also holds under $\sqsubseteq$. |
| **R2(a) (Duplicate concepts in Hanf forest)** | **Fixed** | Theorem 4.4 & Appendix E: uses odd-depth tree $T_{d,2r+1}$ rooted in $\cC$ and even-depth tree $T'_{d,2r}$ rooted in $\cX$, so all leaves lie in $\cX$, every concept has degree $d \ge 3$, and any two concepts share at most one point—guaranteeing all concept rows in both $F$ and $H = F \sqcup G_{N,d}$ are distinct. |
| **R2(b) (Wrong Libkin theorem & attribution)** | **Fixed** | Section 4.2 & Appendix E: cites **Fagin–Stockmeyer–Vardi (1995)** (`\cite{FSV95}`) and **Libkin Theorem 4.24** (`\cite[Theorem~4.24]{Libkin04}`) for the bounded-degree threshold form of Hanf's locality theorem (replacing Theorem 4.12). |
| **R2(c) (Distinct-row convention in Theorem 4.3)** | **Fixed** | Proof of Theorem 4.3(1) & (2): when a forbidden matrix $F \sqsubseteq M_G$ (resp. $W \le M_G$) is a complemented forest (resp. forest), appends one pendant point per row plus one isolated point with matching row flips $r_i$ and zero column flips on the new columns (resp. one pendant point per row) to obtain a valid finite concept class $F'$ (resp. $W'$) with distinct rows that remains a complemented forest (resp. forest). |
| **R3 (Reversed forest orientation)** | **Fixed** | Appendix B, Proof of Theorem B.1(2): orients each of the $a$ forests **toward its root** (each non-root vertex directs its parent edge to its parent), bounding every vertex's out-degree by $a$. |
| **R4 (BNSV Thm 7.2 extension + infimum sentence)** | **Fixed** | Proposition 3.5 includes Fable's 5-line proof extending impossibility over countable hypothesis spaces from $\POINT_{\N}$ to every infinite $\cC$ and every $\alpha < 1/2, \beta < 1, \varepsilon > 0$. Theorem 3.2, Lemma 3.3, Theorem 3.4, and Appendix Theorem A.1 all explicitly pass through $\epsilon > 0$ ($\delta = e^{-(k'+\epsilon)}$) and let $\epsilon \downarrow 0$ because the infimum defining $\Cov_{\alpha}$ may not be attained when $\cC$ is infinite. |
| **Fable R2 Sec. 2 & 6 polish items** | **Fixed** | Theorem 3.6 states cleanly that the $2+o(1)$ factor compares $\DRDim_{\alpha+\eta}^{\prop}$ with $\ln\Cov_{\alpha}^{\prop}$ (characterizing sample complexity up to constants and accuracy slack); Appendix D includes short proofs of the $k$-sparse proper $\Theta_{\alpha}(k\log(N/k))$ and $\cC_N$ improper $\Theta_{\alpha}(\log\log N)$ entries in Table 1; Section 4 framing avoids overstating a general finite-class proper characterization. |

---

## 3. Build Verification

- Command: `/opt/homebrew/bin/tectonic book_paper.tex`
- Exit status: `0`
- Warnings / overfull hboxes / undefined references: **0**
- Output: `book_paper.pdf` (15 pages; Main Body pp. 1–8, Appendices A–E & References pp. 9–15)
