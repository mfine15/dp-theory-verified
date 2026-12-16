# BOOK_NOTES.md — *Proofs from THE BOOK* Edition (DP Open Problem #09)

## 1. Two-Tier Book Architecture

`book_paper.tex` (`book_paper.pdf`, 16 pages total) restructures `paper.tex` into a clean two-tier monograph:

- **Main Body (Pages 1–8 — *Proofs from THE BOOK*):** Four self-contained conceptual gems, each presented in its cleanest possible form, followed by the unified frontier table and three open bottlenecks:
  1. **Section 2 — Zero-Communication $g$-User Duplication (Theorem 1):** Proves $R\cdot S + \log_2 T = \Omega(T/(\eps\Delta^2))$ for Binary Sum, $1$-Item Heavy Hitters, and $\|f\|_p$ ($p\ge 1, |\cX|=1$).
  2. **Section 3 — One-Pass Pure-DP Bucket-Capping (Theorem 2):** Proves exact pure $(\eps,0)$-user-level DP in $\widetilde{O}(T/(\eps\Delta))$ bits with zero overflow bias on $1$-per-user streams.
  3. **Section 4 — $1$-Lipschitz Star-Graph Lemma for Boyer--Moore (Theorem 3 + Figure 1):** Geometric star-tree visualization and 4-line $1$-Lipschitz proof yielding $\lceil\log_2 d\rceil + \lceil\log_2(T+1)\rceil$-bit approximate and pure DP streaming Majority.
  4. **Section 5 — Master Twin-Block Bilinear $F_p$ Pan-Privacy Template (Lemma 5.1 & Theorem 4):** Unified fixed-length twin-block prefix, exact bilinear $F_p$ identity, and Paley--Zygmund Rademacher robust decoding proving $\Delta > \frac{|2^p-2|}{32} b m^p \sqrt{\lfloor d/(2b)\rfloor}$ across all $p \neq 1$, immediately implying the $F_0$, superlinear $F_p$ ($p>1$), and sensitivity-$1$ $\|f\|_p$ ($1<p<2$) separations.
  5. **Section 6 — Frontier Table & Open Bottlenecks (Table 1).**

- **Appendix (Pages 9–15) & References (Page 16):** Preserves every tightened constant, auxiliary construction, barrier, and full parameter regime from `paper.tex`, plus the new verified positive pan-private Majority theorem:
  - **Appendix A (Theorem A.1):** 4-copy repetition relaxing to $\eps \in (0, \frac{\ln 2}{2}]$ and $\beta \le 0.10$, constant $\eps > \frac{\ln 2}{2}$ ($g=1$), Binary Median on $\{0,1\}$ (with $k_1 = \lfloor 2\Delta\rfloor + 1, n_0 = gW$), and unified $F_0/F_p$ ($0<p<1$) reduction.
  - **Appendix B (Proposition B.1 & Theorem B.2):** Prime-field $\F_P$ hashing variant, two-array $(\eps/2,0)$-DP Bucket-Capping for Binary Median, and the Heavy-User Reduction Barrier ($\HeavyUsers(T,g,L')$ solved non-privately in $O(\frac{T\log^2 T}{g(L')^2} + \log^2 T + \log N)$ bits).
  - **Appendix C (Theorem C.1 & Proposition C.2):** Full $(b,m)$ optimization across all $p \ge 0$ without any $\eps \ge 1/d$ restriction (including the $p=1/2$ crossover for $0<p<1$), $85$-copy amplification remark, balanced Balcer et al. comparison, and the repaired baseline output-DP lower bound for $\|f\|_p$ ($p \ge 2$).
  - **Appendix D (Theorem D.1, Section D.2, Theorem D.3):** Pan-private Median $\to$ All-Thresholds reduction ($2\beta\lceil\log_2(n+1)\rceil$ non-adaptive failure probability), analytical attacks (path-dependence, Attack A, Attack B) explaining why naive monotone Count-Min fails, and the verified two-phase $\polylog$-space $1$-intrusion pan-private $0.8$-Majority algorithm.

---

## 2. Key Proof Simplifications Achieved in the Main Body

1. **Zero-Repetition Single-Copy Reduction (Theorem 1):** By taking $g = \lfloor \frac{\ln(5/4)}{\eps}\rfloor$ (for $\eps \in (0, \ln(5/4)]$) and $\beta \le 0.04$, two-sided group privacy directly gives $e^{-g\eps}(1-\beta) - g\delta > 0.80\cdot 0.96 - 0.0112 = 0.7568 > 3/4$ on YES-instances (versus $\le 0.04 < 1/4$ on NO-instances). This completely eliminates the $4$-copy binomial amplification from the Main Body proof (retained in Appendix A to recover $\eps \le \frac{\ln 2}{2}, \beta \le 0.10$).
2. **Exact-Uniform Power-of-Two Hashing over $\F_{2^r}$ (Theorem 2):** Choosing $B = 2^{\lceil \log_2(3T/C)\rceil}$ and taking the top $\log_2 B$ bits of a random degree-$(k-1)$ polynomial over $\F_{2^r}$ ($r = \lceil\log_2\max(N,B)\rceil$) gives *exact* $k$-wise uniformity on $[B]$. This eliminates Bertrand's postulate, the prime $P > \max(N, 6T^2)$, and the $+1/P$ near-uniformity error term from the Main Body (prime-field variant preserved in Proposition B.1).
3. **Star-Tree Diagram + Geometric Drift Framing (Theorem 3 & Figure 1):** Visualizing $\mathrm{update}(\cdot,x)$ as a unit-distance drift toward ray $x$ on the star tree makes the $1$-Lipschitz proof transparent at a glance.
4. **Master Bilinear Pan-Privacy Template (Theorem 4):** Factoring out the general $(b,m)$ master inequality $\Delta > \frac{|2^p-2|}{32} b m^p \sqrt{\lfloor d/(2b)\rfloor}$ keeps the Main Body free of case-splitting on $p \le 1/2$ vs. $p > 1/2$ and $K_0 \le \lfloor d/4\rfloor$ vs. $K_0 > \lfloor d/4\rfloor$ (which live cleanly in Theorem C.1), while noting that convex projection $\clip(\hat{N}, [0,M_p])$ handles all $\Delta_{\ell_p} \ge 0$ unconditionally in Part 3.

---

## 3. Fable R2 Compliance Matrix (Zero Residual Errors)

| Fable R2 Item | Fix Applied in `book_paper.tex` |
|---|---|
| **§2.1 Epasto–Lyu–Manurangsi title & Thm 2.3 overlap** | Fixed `\bibitem{ELM26}` to exact ICML 2026 title (*Keeping a Secret Requires a Good Memory: Unconditional Streaming Lower-Bounds for Differentially Private Algorithms*, PMLR 306:28058--28070, 2026) + exact arXiv:2602.12209 title. Explicitly disclosed Theorem 2.3's binary-quantile & MaxSelect overlap in Section 1, Remark 2.1, Table 1, and Appendix A. |
| **§2.2 Proposition 4.2 $(\eps,\delta)$ range** | Proposition C.2 now imposes Theorem 4's hypotheses $\eps \in (0,\frac{\ln 2}{2}]$, $\delta \in [0,\frac{\eps}{20}]$, $\beta \in (0,\frac{1}{4}]$ (plus explicit stream-length requirement $T \ge \lceil 2L/\eps\rceil + 4$), ruling out the $\eps = 10$ counterexample and validating $m \ge 3$ and $m\eps > 0.29 L$. |
| **§2.3 §5.3 "open problem" resolved** | Removed the open-problem claim completely. Independently verified and formalized the two-phase hash-signature-and-threshold algorithm with finite-bit clamped Discrete Laplace noise as **Theorem D.3** (Appendix D.3), while retaining the three analytical failure modes of naive monotone Count-Min in Section D.2. Updated Intro, Remark 4.1, Table 1, and Open Bottleneck 3 accordingly. |
| **§2.4 Theorem 4 stream length** | Explicitly added $T \ge d\max(1, \lfloor \frac{\ln 2}{2\eps}\rfloor)$ to Theorem 4 (and Theorem C.1), noting every constructed stream has length $\le 2bmd' \le dm \le T$. |
| **§4.1 "Matching-regime" phrasing** | Removed everywhere (verified by `grep`). |
| **§4.2 Theorem 4 Part 3 $p$-dependent constant** | Stated explicitly as $\Omega((2^p-2)K_0^p\sqrt{d}) = \Omega_p(\sqrt{d}/\eps^p)$ (Theorem 4, Theorem C.1, Table 1). |
| **§4.3 Balcer et al. comparison** | Explicitly disclosed *both* differences: milder $\delta \le \eps/20$ (vs.\ $O(\eps/n)$) and stricter $\beta \le 10^{-3}$ (vs.\ $\beta < 0.1$, with $85$-copy amplification applying for $\eps \le 0.004$) in Section 1 and Remark C.1. |
| **§4.4 Theorem 3 dyadic overhead** | Corrected remark in Appendix B to state $\polylog(T)$ overhead via Cauchy--Schwarz on geometric multiplicity scales. |
| **§4.5 $F_0$ upper bound phrasing & Mir et al. arXiv** | Replaced "best known" with "classic $O(\sqrt{d}/\eps)$ upper bound of Dwork et al.~\cite{DNPRY10}", cited Digalakis--Karystinos--Garofalakis~\cite{DKG21}, and included Mir et al.'s arXiv:1009.1544 title (*Pan-private Algorithms: When Memory Does Not Help*). |

---

## 4. Independent Audit of Theorem D.3 (Two-Phase Pan-Private $0.8$-Majority)

We verified every detail of Fable R2 §2.3's two-phase construction and made the bounded-space discretization completely explicit:
- **Finite-bit noise:** Replaced continuous Laplace with clamped Discrete Laplace $\clip(\DLap(q), [-K, K])$ ($q = e^{-\eps/\ell}$ in Phase 1, $q = e^{-\eps}$ in Phase 2), with $K_1 = \lceil \frac{\ell}{\eps}\ln\frac{8\ell}{\delta_0}\rceil$ and $K_2 = \lceil \frac{1}{\eps}\ln\frac{8}{\delta_0}\rceil$.
- **Exact privacy accounting ($\delta_0 = \delta/10$, $\eps \in (0,1]$):**
  - *Phase-1 difference ($s^* \le n_1$):* Unclamping $Z_1, Z'_1$ fails with probability $< \delta_0/2$, giving total additive slack $\le (1+e^\eps)\delta_0/2 < 1.86\,\delta_0 < \delta$ across all intrusion times $t \in \{0,\dots,n\}$.
  - *Phase-2 difference ($s^* > n_1$):* Injectivity of pairwise-independent $h$ on $\supp(\sigma\cup\sigma')$ fails with probability $\le \delta_0/2$. Conditioned on injectivity and Phase 1's trace, the unique candidate $u^*$ obeys the exact path-independent identity $R^{(s)} = u^* \iff (m_s \ge 1 \wedge C^{(s)} \ge \tau)$. Coupling to the unclamped idealized pair $(C^{(t)}_{\mathrm{un}}, \tilde{R}^{(t)}, \tilde{Y})$ succeeds on $E_{\mathrm{good}} = \{|Z_2|,|Z_{\mathrm{out}}| \le K_2,\; Z_2, Z_{\mathrm{out}} < \tau\}$ with $\Pr[\neg E_{\mathrm{good}}] < \frac{3}{2}\delta_0$, giving total additive slack $\le \frac{\delta_0}{2} + (1+e^\eps)\frac{3\delta_0}{2} < 6.1\,\delta_0 < \delta$.
- **Utility & Space:** Clamping never degrades utility in either phase ($|\clip(Z,[-K_1,K_1])| \le |Z|$ in Phase 1; $\clip(Z,[-K_2,K_2]) \ge -t_0$ whenever $Z \ge -t_0$ and $K_2 > 0$ in Phase 2). Succeeds with probability $\ge 1-\beta$ for any $0.8$-Majority stream of known length $n = \Theta(\frac{1}{\eps}\log(\frac{1}{\eps\delta\beta})\log(\frac{1}{\beta}\log\frac{1}{\eps\delta\beta}))$ (independent of $d$) in $O(\log d + \log(n/\delta)\log(\frac{n}{\eps\delta}))$ bits.

---

## 5. Build & File Verification

- Compiled cleanly via `/opt/homebrew/bin/tectonic book_paper.tex` (`exit 0`, **0 warnings**, **0 overfull/underfull hboxes**, **0 undefined references/citations**).
- Exact page breakdown: **Main Body Pages 1–8** (8 pages), **Appendix Pages 9–15** (7 pages), **References Page 16** (1 page).
- Strict file rule verified: only `book_paper.tex`, `book_paper.pdf`, and `BOOK_NOTES.md` were created inside `prob-09/`.
