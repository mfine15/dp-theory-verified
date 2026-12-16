# Proofs from THE BOOK Edition — Notes for DP Open Problem #15

## 1. Two-Tier Book Architecture (`book_paper.tex` / `book_paper.pdf`)

- **Total length:** 13 pages (`book_paper.pdf`), compiled cleanly with `/opt/homebrew/bin/tectonic book_paper.tex` (`exit 0`, **0 warnings**, **0 overfull hboxes**, **0 undefined references**).
- **Main Body (Pages 1–6 — *Proofs from THE BOOK*):**
  - **Section 1:** Verbatim quote of Open Problem #15, explicit literal resolution vs.\ open core, the three-regime / quantifier-order taxonomy, and accurate attribution to prior work.
  - **Section 2:** Formal public-coin single-round $k$-message $(\eps,\delta)$-shuffle DP model (with standard Borel regularity).
  - **Section 3:** **Theorem 1** (Biased Vector Mean Estimation, clean form with pure power-of-$2$ constants $\min(\frac{1}{32}, \frac{d}{512\, n L})$) proved as one unbroken four-lemma chain:
    1. **Lemma 1** (Public-Coin Multi-Message Domination): streamlined single-display 3-step chain (containment $\le$ $(\eps,\delta)$-DP $\le$ union bound over $\binom{nk}{k}$ sub-multisets) + standard Borel Neyman–Pearson measurability + elementary $\ln(\Gamma+1) < 2L$.
    2. **Lemma 2** (Exact $\cQ$-Redistribution Clipping): $\mu_{w,x}^{(i)} = \min(p_{w,x}^{(i)}, \Gamma q_w) + \rho_{w,x}^{(i)} q_w$, giving pointwise pure $(\Gamma+1,0)$-domination at every coin $w$ (even bad coins with $\rho_{w,x}^{(i)} > \delta$) and joint $n$-user TV error $\le n\delta$.
    3. **Lemma 3** (Biased Level-1 Inequality via KL-Superadditivity): focused solely on the biased hypercube $\pi_\theta$ needed by Theorem 1 (with zero unused branches in the main body).
    4. **Lemma 4** (Coordinate-Flip $\chi^2$ Contraction): 6-line exact cancellation of $((\Gamma+1)q(y))^2$ collapsing $\Gamma+1$ to $\ln(\Gamma+1)$.
    5. **Assembly of Theorem 1:** 12-line pure KL-tensorization + Pinsker + biased Assouad proof with $\gamma = \min(\frac{1}{4}, \frac{1}{16}\sqrt{\frac{d}{nL}})$, producing pure power-of-$2$ constants and no ugly radicals.
  - **Section 4:** **Corollary 1** (Optimal Message Lower Bound for Biased Protocols, covering both the Gaussian central-DP rate and Asi et al.'s $\ln(1/\delta)$-free rate), **Corollaries 2–3** ($d=n$ and fixed-$c$ $\polylog(n)$-bit separations), and the Vector-IKOS remark.
- **Appendices (Pages 7–13):**
  - **Appendix A (Theorem A.1):** $5.12\times$ constant sharpening ($\min(\frac{1}{40}, \frac{d}{100\, n L})$) via the 2-line Taylor removal of the $+1$ slack ($\binom{nk}{k} < \frac{1}{2}(en)^k \implies \ln(\Gamma+1) < L$) and the exact symmetric Hellinger-to-$\chi^2$ identity $(u^2+v^2)(u+v)^2 - 8u^2v^2 = (u-v)^2(u^2+4uv+v^2) \ge 0$, plus the $L^2$-Minkowski reduction to Empirical MSE ($\min(\frac{1}{160}, \frac{d}{400\, n L})$) and the proof of the empirical-MSE cases of Corollary 1.
  - **Appendix B (Proposition 1, Theorem 2, Corollary 4):** Unbiased Level-1 / Selection $\chi^2$-contraction and the Attribute Selection refinement of CGKM (Theorem 1.9).
  - **Appendix C (Theorem 3):** Self-contained Parseval + $\cQ$-redistribution re-proof of CGKM's Realizable Parity Learning bound (Theorem 1.10).
  - **Appendix D (Theorem 4):** Domination barrier for $|\cX| = \poly(n)$ and a **fully proved symmetric, i.i.d., private-coin IKOS secret-sharing non-robustness counterexample** at the $1/3$ dropout threshold, followed by a brief remark contrasting the simpler $2$-message asymmetric extreme.
  - **Appendix E (Table 1):** Finite-sample quantitative separation scaling at $n \in \{10^6, 10^9, 10^{12}\}$.

---

## 2. Fable Round-2 Referee Checklist (R1–R4 + Optional Polish)

| Item | Status | Resolution in `book_paper.tex` |
|---|---|---|
| **R1** (False "specifically due to asymmetry" claim after Theorem 4) | **Fixed & Upgraded** | Deleted the false sentence completely. Replaced Theorem 4(2) with a complete, self-contained proof of Fable R2's **symmetric, i.i.d., private-coin** IKOS secret-sharing counterexample on $\cX = \{0,1\}$ with $y_i = x_i + d_i$ ($d_i \sim \Bern(1/2)$), $p = \lfloor (19n/20)^k \rfloor$, and $k \ge 120\ln n + 100$ (e.g., $k = \lceil 120\ln n + \ln^2 n + 100 \rceil = O(\log^2 n)$ messages and $O(\log^5 n)$ total bits per user). It sits inside Balcer et al.'s Definition 2.9 of symmetric shuffle protocols, achieves $(\eps, n^{-\omega(1)})$-shuffle DP on $n$ users, and fails with $\delta' \ge \frac{1}{2} - 2 e^{\eps' - k/22} = \frac{1}{2} - o(1)$ on $n/3$ users. Proved directly from Parseval on $\Z_p^{nk}$, connected-component counting, Robbins' Stirling bounds, concavity of $-\sum s_r \ln s_r$, and Binomial Hoeffding (no recurrence needed). The simpler $2$-message asymmetric protocol is kept only as a contrasting remark explicitly noting asymmetry is not required. |
| **R2** (Corollary 1 range of $d$ too wide + Asi et al. $\ln(1/\delta)$ comparison) | **Fixed & Upgraded** | Added the explicit cap $d \le c_0 n^2\eps^2/\ln(1/\delta)$ and $n \ge 1/c_0$ ($c_0 = \frac{1}{200C}$) to Corollary 1(1), added Remark 1 explaining why the cap is essential (the trivial zero-message estimator $\wh{\mu}\equiv 0$ matches $\Theta(1)$ MSE at the top of the range), and added Corollary 1(2) against Asi et al.'s $\ln(1/\delta)$-free MSE target $O(d/(n^2\eps^2))$ for $d \le c_0 n^2\eps^2$, recovering $k = \Omega(\min(n\eps^2, d)/\log n)$ with zero logarithmic loss. |
| **R3** (Quote Problem #15 verbatim; state literal universal answer vs.\ Regime B) | **Fixed** | Quoted Open Problem #15 verbatim in Section 1, stated explicitly that read literally the universal quantifier is answered "no" by CGKM Theorem 1.9 at $D = n^2$ (while explaining the communication-cap caveat and flagging the out-of-date "no super-logarithmic separation" claim), and clearly marked Regime B ($|\cX| = \poly(n)$, $\exists \cT\,\forall c$) as remaining open. |
| **R4** (Credit Balcer et al. alone for $\Omega(\sqrt{n})$ Distinct Elements) | **Fixed** | Credited Balcer, Cheu, Joseph, and Mao (SODA 2021) alone for the $\Omega(\sqrt{n})$ robust shuffle DP lower bound on $F_0$; credited Cheu–Ullman (STOC 2021) accurately for generalizing the robust-to-pan-private reduction to selection, parities, and sparse means. |
| **Optional improvements** | **Folded in** | Standard Borel regularity explicitly tied to measurable Neyman–Pearson sets $T_w^*$ in Lemma 1 (§2.1 nit); explicit $\delta \in (0, \frac{1}{8n}]$ with $\ln(1/\delta) = \polylog(n)$ in Corollaries 2–3; both Theorem 2.1 (summation) and Theorem 2.5 (unbiased) of Asi et al. cited; accurate clauses for ePrint 2025/1442 ($\mathrm{NC}^1$/$\mathrm{NL}$ statistical efficiency) and ePrint 2026/1239 (balanced computational AREs including distinct elements with sublinear client bandwidth); "cf." attribution for BHNS20. |

---

## 3. Verification Notes

- **Symmetric IKOS counterexample (Theorem 4(2)):** Every intermediate inequality in the new Parseval + multinomial-concavity proof was independently checked via Python:
  - Multinomial upper bound $\binom{n}{s_1,\dots,s_c} \le M(s)$, Robbins' Stirling lower bound $\binom{nk}{s_1 k,\dots,s_c k} \ge (3\sqrt{nk})^{-(c-1)} M(s)^k$, and simplex-concavity bound $M(s) \ge n^{c-1}$ verified exhaustively across all compositions for $n \in \{2,\dots,7\}, k \in \{1,2,3,5,10\}$.
  - Exact permutation component average $\E_{\pi,\pi'}[p^{c(\pi,\pi')-1}-1]$ verified against both the composition union bound and the geometric bound $\sum_{c=2}^n R^{c-1}/(c!(c-1)!)$ by brute-force enumeration over $S_{nk}$ on small instances.
  - All explicit numerical constants ($\ln(20/19) > \frac{1}{20}$, $\sqrt{k} < 7 e^{k/80}$, $21 e^{-3.75} < \frac{1}{2}$, $\frac{20e}{57} < e^{-1/22}$, $R \le \frac{1}{2}$ for all $n \ge 3$ and $k \ge 120\ln n + 100$) verified with zero violations.
- **LaTeX build:** `/opt/homebrew/bin/tectonic book_paper.tex` exits `0` with zero warnings, zero overfull hboxes, and zero undefined references.
