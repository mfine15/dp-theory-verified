# Revision Notes: Point-by-Point Response to Referee Report

We thank the referee for an unusually thorough, sharp, and constructive report. We have addressed every factual error (`F1`–`F6`), conceptual objection (`C1`–`C5`), minor point (`M1`–`M6`), literature/novelty gap, and verification-suite deficiency in [SOLUTION.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-11/SOLUTION.md) and [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-11/verify.py).

---

## 1. Fixes to Factual Errors (`F1`–`F6`)

- **F1 (Theorem 4 displayed hierarchy):** Removed the false single chain claiming Banded ($L$ or $R$) $\subsetneq$ Mode-I $s$-state. Replaced it with the exact inclusions: (i) Causal $b$-banded $L$ $\subsetneq$ Mode-II $(b-1)$-state $\subsetneq$ Unconstrained $\gamma_2$; (ii) Mode-I $s$-state $\subsetneq$ Mode-II $s$-state $\subsetneq$ Unconstrained $\gamma_2$; (iii) explicit statement of the $W^{(w)}$ counterexamples ($L=I, R=W^{(w)}$ and $R=I, L=W^{(w)}$); and (iv) proof that square invertible causal $b$-banded $L$ or $R$ embeds into Mode-I $((b-1)+s(A))$-state via $s(M^{-1}) = s(M)$.
- **F2 (False optimality claim for $K$-frequency workloads):** Removed the false claim from the summary table and the title of Theorem 6. Restated Theorem 6B strictly as an upper bound $C'' \sum_{j=1}^K |c_j| H_j$, included the Vandermonde refutation explaining why every real Toeplitz workload is a $K=2$ signed difference of completely monotone sequences, added the explicit no-cancellation optimality hypothesis $\sum |c_j| H_j = O(\gamma_2(A_T))$, and noted that direct $L(z^r)$ achieves $O(r\log(T/r))$ state and $O(\log(T/r)) = O(\gamma_2(A^{(r)}))$ error for $A^{(r)}$ across all $r$.
- **F3 (Square root does not attain exact $\gamma_2(A^{(r)})$):** Replaced "achieved by" in Theorem 3A(1) with "achieved up to an additive $O(1)$ constant (and asymptotically $1+o(1)$, noting $1.25$ vs. $2/\sqrt{3}\approx 1.1547$ at $2B=2$)". Added an explicit check in `verify.py` Test 2A.
- **F4 (Ill-defined $A_{\text{univ}}$ and non-divisible $T$):**
  - Replaced $T' = 2\lfloor T/(2K)\rfloor$ in Theorem 3B(2) with $B_m := \lfloor T / (K \cdot 2^{m+1})\rfloor \ge 2$, $T'_m := 2^{m+1} B_m$, zero-padded to exact dimension $T \times T$ (valid for all $T \ge 32$ since $K\cdot 2^{K+1} < T/2 \implies B_m \ge 2$ and $\sum T'_m \le T$). Restricted the summary claim to $1 \le s \le 2^{K-1} = \Theta(T/\log T)$.
  - Added the principal-submatrix truncation remark ($T_0 = 2r\lfloor T/(2r)\rfloor \ge T/2$) to Theorem 3A(3) for $2r \nmid T$.
- **F5 (Theorem 4B(1) proof slip at $s = n/2$):** Repaired the proof by keeping $\sigma_m(U_n) \ge \frac{2n+1}{(2m-1)\pi}$ and integrating $\int_{s+1}^{n+1} (2x-1)^{-2}\,dx = \frac{n-s}{(2s+1)(2n+1)}$, giving $\sum_{m>s}\sigma_m^2 \ge \frac{(2n+1)(n-s)}{\pi^2(2s+1)} > \frac{n^2}{2\pi^2(s+1)}$ for *all* $n \ge 1$ and *all* $0 \le s \le n/2$. Exhaustively verified in `verify.py` Test 6 for all $1 \le n \le 200, 0 \le s \le \lfloor n/2 \rfloor$.
- **F6 (Theorem 6A scope — DP-SGD momentum and fractional integration):** Restricted fractional integration to $0 < \alpha \le 1$, renamed $\beta^k$ to "exponential decay / discounted prefix sums $\beta^k$", and explicitly noted that cumulative DP-SGD momentum $a_k = \sum_{i=0}^k \alpha^i \beta^{k-i}$ (e.g., $\alpha=1, \beta=0.9$, giving $1, 1.9, 2.71, \dots$) has increasing weights and is *not* covered by Theorem 6A.

---

## 2. Conceptual Objections (`C1`–`C5`) & Literature

- **C1 & Verdict (`PROVED (Full)` withdrawn):** Changed the verdict to `PARTIALLY RESOLVED (Sharp Dichotomy; Low-State Workloads and Sharp Constants Open)`. Placed upfront in the Executive Summary that $A^{(r)}$ itself has $\operatorname{qrank}(A^{(r)}) = r \gg \mathrm{polylog}\,T$, so the restricted question for low-state workloads $s(A) = O(\mathrm{polylog}\,T)$ remains open (Theorem 7 loses $\sqrt{q}\log T$), as do Conjecture 9.1 of `arXiv:2404.16706` and Question 5.10 of `arXiv:2506.08201` on sharp constants.
- **C2 (Sliding-window end-to-end memory):** Explicitly reported *both* noise-correlator state $s(L) \le 2\lceil\log_2 w\rceil$ (independent of $T$) and end-to-end state $w - 1$ (needed to compute $W^{(w)}x$ exactly) across the Executive Summary, Theorem 4B, Theorem 6C, and Test 6.
- **C3 (Noise multiplier $\sigma_{\varepsilon,\delta}$ in bias bounds):** Added the explicit $\sigma_{\varepsilon,\delta}$ scaling with RHS factor $\min(1, \sigma_{\varepsilon,\delta})$ to Theorems 2, 3A(2), §6, and Test 2C (tested at $\sigma \in \{1.0, 0.5\}$).
- **C4 (Linear/continuous model vs. "information-theoretic"):** Removed "information-theoretic" from §6. Added Remarks 1.2 and 2.1 citing Andersson–Yehudayoff (`arXiv:2505.00181`, Lemma 7) to extend Theorems 2 and 3 to all *continuous* (possibly nonlinear) streaming algorithms computing $z \mapsto Lz$ in $s$ real numbers of state, while clearly stating that arbitrary nonlinear/cryptographic samplers of $\mathcal{N}(0, LL^\top)$ are outside the model.
- **C5 (Hidden constant in Theorem 6A):** Explicitly computed and disclosed the analytic constant $C' \approx 1532 < 1600$ (after tightening the Step 2 integral factor from $6.33$ to $4$), cleanly distinguishing it from the empirical ratios ($1.00\text{–}1.19\times$).
- **Literature & "Before" column:** Cited Andersson–Yehudayoff (`arXiv:2505.00181`, Lemmas 1 & 7), Streaming Linear Operators (`arXiv:2405.15913`, Def. D.1), Henzinger–Upadhyay–Upadhyay (`arXiv:2307.08970`), Dvijotham et al. (`arXiv:2404.16706`, Conjecture 9.1), and the DP-MF survey (`arXiv:2506.08201`, §2 & Question 5.10), and rewrote the comparison table and Theorem 5/7 framing accordingly.

---

## 3. Minor Points (`M1`–`M6`)

- **M1:** Dropped the unnecessary hypothesis $J \subseteq \{1, \dots, \min I_1 - 1\}$ in Theorem 2 (any nonempty $J \subseteq \{1,\dots,T\}$ works).
- **M2:** Generalized Definition 1.1 and Theorem 1 to causal **MIMO** operators so multi-output $R$ is directly covered; added a MIMO verification test in Test 1.
- **M3:** Replaced the loose Step 2 averaging (which gave $6.33$) with $2 + \ln\frac{1}{1-\tilde{\lambda}} \le (2 + \frac{1}{1-e^{-1}})S(\lambda) < 4 S(\lambda)$ (exact, rigorous, and tighter).
- **M4:** Fixed the frequency-shift sign in Theorem 6B to $A_T^{(j)}(e^{i(\theta+\omega_j)})$ and added the explicit real-valued $A_T$ remark (conjugate-closed frequencies preserve degree $\le 2K\lceil\log_2 T\rceil$; general real $A_T$ via symmetrization doubles degree to $\le 4K\lceil\log_2 T\rceil$).
- **M5:** Intersected the final dyadic shell in Theorem 6A Step 4 with $[0, 1 - 1/T]$ so every pole strictly lies in $(0, 1 - 1/T)$ and $s \le 2\lceil\log_2 T\rceil$ holds for all $T \ge 4$ (power of 2 or not).
- **M6:** Explicitly noted that Theorem 6A is a Mode-II result in general (specializing to Mode I when $s(A_T)$ is small).

---

## 4. Verification Suite Overhaul (`verify.py`)

- **Test 2A:** Replaced the weak Powell search (which previously returned $L = I$ and skipped $T > 128$) with an analytic-gradient L-BFGS-B optimizer over $s$-state causal $L$ across all $T \in \{16, \dots, 256\}$ (beating $L = I$ on every row, e.g. $3.0630$ vs. $4.0000$ at $T=64$ and $5.8693$ vs. $8.0000$ at $T=256$), plus a sharp threshold check at $s = r = 4$ ($1.017\times\gamma_2$), F3 check on $P_2$, and non-divisible $T = 100$ check.
- **Test 2B':** Tests the exact repaired $T \times T$ matrix $A_{\text{univ}}$ from Theorem 3B(2) across $T \in \{128, 256, 300, 512\}$, including L-BFGS-B attacks across $s \in \{1, 2, 3, 4\}$ at $T = 256$.
- **Test 2C:** Replaced random-only trials with an adversarial analytic-gradient L-BFGS-B attack jointly optimizing multi-channel causal $L$ and non-causal $R$ for $\sigma \in \{1.0, 0.5\}$ (tight margins $+0.4804$ and $+0.2866$, zero violations).
- **Tests 3 & 6 (pole counts):** Implemented the exact clipped dyadic partition from Step 4 so pole counts strictly satisfy $s \le 2\lceil\log_2 T\rceil$ ($16$ at $T=256$, not $17$) and $s \le 2\lceil\log_2 w\rceil$ ($14$ at $w=128$, not $15$).
- **Test 4 (actual Theorem 6A construction):** Replaced L-BFGS weight fitting with exact Stieltjes–Perron contour integration of $v_j = \nu(J_j)$ (zero optimization), directly asserting $|L|/|F|^{1/2} \in [0.528, 1.472]$, $|A_T|/|F| \le \frac{4\pi\sqrt{2}}{\sqrt{3}}$, $s \le 2\lceil\log_2 T\rceil$, and cost bounds across all 4 families (including non-power-of-2 $T=200$) plus 100 random atomic measures at $T = 100$.
- **Test 5 (new Theorem 6B test):** Implemented exact DARE rational spectral factorization for $K$-frequency modulated workloads (real conjugate-closed and complex), asserting spectral error $< 10^{-10}$, real factors when conjugate-closed, $\operatorname{qrank}(L_T) \le s_{\text{DARE}}$, and cost bounds, plus the direct $L(z^r)$ check on $A_{256}^{(8)}$.
- **Test 7 (Theorem 7 HODLR):** Increased Khachiyan iterations to converge MVEE rounding cleanly and removed the $5\%$ tolerance slack.
