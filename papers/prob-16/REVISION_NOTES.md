# Revision Notes (Response to Referee Report for Open Problem #16)

We thank the referee for a thorough, penetrating review that caught genuine mathematical gaps, overclaimed tightness/scope statements, missing literature comparisons, and weak checks in our verification script. Every item raised in [`REFEREE_FABLE.md`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-16/REFEREE_FABLE.md) has been addressed in [`SOLUTION.md`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-16/SOLUTION.md) and [`verify.py`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-16/verify.py).

---

## Point-by-Point Response

### 1. B1 — False Tightness Claim ($\lceil L/k \rceil!$, Binomial Ratio, and $\varepsilon \le 1$)
- **Issue:** The summary table claimed $n(k; L) = \widetilde{\Theta}_L(d^{\lceil L/k \rceil}/\varepsilon^2)$ "up to $\mathrm{poly}(L)\log d$" for all $1 \le k \le L \le d/4$, ignoring (i) the $q! = \lceil L/k \rceil!$ gap between $d^q$ and $\binom{d}{q}$, (ii) the up to $2^{\Omega(d)}$ ratio between $\binom{d}{q}$ and $\binom{d - L}{q}$ at dense parameters such as $k = 1, L = d/4$, and (iii) the $\varepsilon \le 1$ restriction required by the blackboard bound's $e^{3\varepsilon}(e^\varepsilon - 1)^2$ factor.
- **Fix:**
  - Replaced $d^{\lceil L/k \rceil}$ with the exact binomial scaling $\binom{d}{q}$ above and $\binom{d - m_{k-1}}{q} \ge \binom{d - L}{q}$ below (keeping the per-round factor $m_{k-1} = (k-1)(q-1)$ from Lemma 4.1).
  - Because $m_{k-1} = 0$ at $k = 1$ and $k = L$, the binomial factors match **identically** ($\binom{d}{L}$ and $d$) for all $L \le d/4$ at both endpoints.
  - Added **Remark 3.1** (and updated the Executive Summary and comparison table) specifying the exact $\mathrm{poly}(L)\log d$ tightness regime: $\varepsilon \in (0, 1]$ together with either $k \in \{1, L\}$ (all $L \le d/4$) or $\lceil L/k \rceil \cdot L = O(d \log L)$ (covering every $k$ for $L \le \sqrt{d}$), while explicitly noting the $q!$ factor relative to $d^q$ and the $2^{\Omega(d)}$ ratio outside $q L = O(d \log L)$.

### 2. B2 — Extending All Lower Bounds to $k = L$
- **Issue:** Theorem 1(2)–(4) and Theorem 2(3) assumed $k < L$ while the summary table claimed $1 \le k \le L$.
- **Fix:** Dropped the $k < L$ restriction across Lemma 4.1, Theorem 1(2)–(4), and Theorem 2(3). Explicitly verified in Sections 4.2–4.6 that at $k = L$, $q = 1$ and $m_t = 0$ for all $t$, so $P_{\mathbf{j}}^{(\le m_t)} = P_0$ in every round, Lemma 4.1's geometric ratio $\frac{s+1}{d-s} \le \frac{L}{d - L + 1} < \frac{1}{3}$ holds for $d \ge 4L$, and $\tilde{\alpha} = \tilde{\gamma}_{z'} = 1$ in the blackboard proof—yielding $n \ge \frac{4 L^2 d}{3(e^\varepsilon - 1)^2}$ (sequential) and $n \ge \frac{L d}{3 e^{3\varepsilon}(e^\varepsilon - 1)^2}$ (blackboard). Also verified numerically in `verify.py` Tests 1–3.

### 3. B3 — Closing the Small-$n\varepsilon$ Gap in Theorem 1(4) ($(\varepsilon, \delta)$-LDP)
- **Issue:** Lemma 4.4 (formerly Lemma 3.4) requires $\delta \le \frac{1}{4}\min(\varepsilon, 1)(1 - e^{-\varepsilon})$, which did not follow from $\delta \le \frac{1 - e^{-\varepsilon}}{100 n}$ when $\varepsilon < 1$ and $n\varepsilon < \frac{1}{25}$ (e.g., $\varepsilon = 0.001, n = 10$).
- **Fix:** Added a complete two-case proof in Section 4.5:
  - **Case 1 ($n \min(\varepsilon, 1) < \frac{1}{25}$):** Proved from first principles that every $(\varepsilon, \delta)$-LDP channel satisfies $D_{\mathrm{TV}}(Q(\cdot\mid x), Q(\cdot\mid x')) \le \frac{e^\varepsilon - 1}{e^\varepsilon + 1} + \frac{2\delta}{e^\varepsilon + 1} \le \frac{\varepsilon}{2} + \delta$, so telescoping across $n$ users gives $D_{\mathrm{TV}}(\Pi_{\mathbf{j}}, \Pi_0) \le n(\frac{\varepsilon}{2} + \delta) < \frac{3}{100}$, contradicting success probability $\ge 2/3$ by Lemma 4.3 ($\frac{1}{6} + \frac{3}{100} < \frac{2}{3}$).
  - **Case 2 ($n \min(\varepsilon, 1) \ge \frac{1}{25}$):** Guarantees $\delta \le \frac{1 - e^{-\varepsilon}}{100 n} \le \frac{1}{4}\min(\varepsilon, 1)(1 - e^{-\varepsilon})$, so Lemma 4.4 applies cleanly without extra hypotheses, yielding $n \ge \frac{L^2}{(e^{5\varepsilon} - 1)^2}\binom{d - m_{k-1}}{q}$ for all $1 \le k \le L$.
  - Verified both regimes (including the referee's exact $\varepsilon = 0.001, n = 10$ example) in `verify.py` Test 4.

### 4. B4 — Theorem 2(3) Upper Bound Sampling Bug
- **Issue:** Sampling $u_i \sim \mathrm{Unif}([s_t])$ before $B_i \sim \mathrm{Unif}\binom{[d]\setminus\hat{A}_{t-1}}{u_i}$ starved size-$q$ sets by a factor of $q = \lceil L/k \rceil$, making the described protocol require $O(L^3 q \log d \cdot \binom{d}{q} / \varepsilon^2)$ samples instead of the claimed $O(L^3 \log d \cdot \binom{d}{q} / \varepsilon^2)$.
- **Fix:** Revised the Theorem 2(3) protocol (Section 4.6) to draw $B_i \sim \mathrm{Unif}(\mathcal{B}_t)$ directly from the union $\mathcal{B}_t = \bigcup_{u=1}^{s_t} \binom{[d]\setminus\hat{A}_{t-1}}{u}$ and set $u_i := |B_i|$, with explicit Bernstein calculation showing $n = k \left\lceil \frac{15 L^2}{\gamma_\varepsilon^2} \binom{d}{q} \ln\!\big(9 k \binom{d}{q}\big) \right\rceil = O\!\left(\frac{L^3 \log d}{\min(\varepsilon^2, 1)} \binom{d}{q}\right)$ samples suffice. Verified end-to-end on raw $(X_i, T_i, Y_i)$ data at $q = 2$ in `verify.py` Test 5.

### 5. B5, Corollary 1.1, Theorem 1(1) Wording, & Section 2 Presentation Fixes
- **Accuracy caveat (B5):** Added **Remark 3.2** (and noted in the Executive Summary and Corollaries 1.2–1.3) clarifying that $\frac{1}{8L^2} = \frac{1}{2L}\|f_{\mathbf{j}}\|_{L^2}^2$, so for growing $L$ the separation holds at $1/\mathrm{poly}(L)$ accuracy rather than constant relative accuracy.
- **Corollary 1.1:** Restricted the "polynomial separation" claim to fixed $r \ge 1$ or $r \le d^{1/2 - c}$ ($c > 0$ constant, yielding $\Omega(d^{2c}/\log d)$), and accurately described $r = o(\sqrt{d / \log d})$ as a diverging $\omega(1)$ separation (and similarly noted $\Omega(d / (r \log d))$ for sequential vs. sequential).
- **Theorem 1(1) phrasing:** Changed "$n \le \dots$" to "$n = k \left\lceil \frac{60 L^2}{\gamma_\varepsilon^2} \binom{d}{q} \ln(9 k \binom{d}{q}) \right\rceil$ samples suffice".
- **Blackboard privacy & non-discrete message spaces:** Updated Definition 1.2 and Section 4.4 to state privacy on measurable events and pointwise on **reachable** transcripts, and explained explicitly how non-discrete message spaces are handled via Radon–Nikodym densities with respect to the $P_0$-marginal dominating measure (which exist and lie in $[e^{-\varepsilon}, e^\varepsilon]$ a.s. by pure $\varepsilon$-LDP).

### 6. Honest Framing, Verdict, SCO Scope, and Citations (Sections 4 & 6 of Report)
- **Verdict:** Replaced `PROVED (Full)` with `PARTIAL RESOLUTION` (*Exact $k$-round hierarchy proved for Sparse $L$-Step Staircase Learning and a ReLU-gated SCO encoding; multi-round separations for natural convex optimization, halfspaces, and decision lists remain open*).
- **SCO framing:** Explicitly framed Theorem 2 as a **contrived ReLU-gated SCO encoding** of staircase support identification (with explicit table of $\tau_{r+1}$ for $r = 1 \dots 5$), clearly stating that it gives a valid asymptotic separation for fixed $r$ but neither achieves polynomial accuracy for $L \gg \sqrt{\log d}$ nor resolves natural SCO.
- **Novelty attribution & omitted citations:** Added a dedicated **Section 2 (Related Work, Positioning, and Scope)** citing and comparing with:
  - **Joseph–Mao–Roth (2020, arXiv:1907.00813)** (exponential per-round pointer-chasing separation in sequential LDP vs. our polynomial per-round staircase separation against blackboard LDP),
  - **Gopi et al. (2020, arXiv:2002.09465)** (multi-round hypothesis selection with comparison-query lower bound vs. our unrestricted LDP lower bounds),
  - **Joshi–Misiakiewicz–Srebro (2024, arXiv:2407.05622)** (leap/cover exponents for staircases in SQ models),
  - **Acharya–Canonne–Sun–Tyagi (2020, arXiv:2010.06562, Appendix A)** (explicitly crediting Step 1 of Section 4.4's per-user rectangle factorization instead of calling it a "key technical innovation"),
  - **Joseph–Mao–Neel–Roth (2019, arXiv:1904.03564)** (contrasting their compositional fully-interactive-to-sequential reduction against our direct handling of non-compositional pure $\varepsilon$-LDP),
  - **Daniely–Feldman (2019, arXiv:1809.09165)** and **Dagan–Feldman (2020, arXiv:1911.04014)** (explicitly acknowledging that halfspaces, decision lists, and natural convex optimization remain open),
  - **Duchi–Rogers (2019)** and **Edmonds–Nikolov–Ullman (2020)**.

### 7. Complete Overhaul of `verify.py` (Section 5 of Report)
Replaced all loose and tautological checks with mutation-resistant tests running strictly inside $d \ge 4L$ wherever theorem hypotheses apply:
1. **Test 1:** Computes the **exact top eigenvalue** of the Lemma 4.1 quadratic form on the full subset basis (without assuming symmetry) across $10$ configurations with $d \ge 4L$ (including $k = 1$ and $k = L$), confirming exact agreement to $< 10^{-11}$ and ratios **$0.6667$–$0.8667$** of the claimed constant; checks Lemma 4.2 Popoviciu equality (**$1.000000$**); checks exact single-user KL for $d = 8, L = 2, k \in \{1, 2\}$.
2. **Test 2:** Implements genuine $2$-user, $2$-round blackboard protocols with **true cross-user adaptivity**, **persistent hidden private state $R_i$**, and **non-compositional history-dependent privacy budget splits**. Verifies round-1 marginal factorization, round-2 conditional kernel normalization/factorization (no algebraic cancellation), and full-transcript factorization by **independent brute-force summation over all $(x_0, x_1) \in \mathcal{X}^2$** (error $\le 5.2 \times 10^{-14}$), exact multi-round KL chain rule (error $< 10^{-16}$), exact $J_L$-independence of $\widetilde{\Pi}_{\mathbf{J}}$ (with a negative test verifying that wrong truncation $m_2 = L$ breaks $J_L$-independence by $> 10^{-3}$), and full multi-round KL bounds (including $d = 8, L = 2, k = 2$ inside $d \ge 4L$).
3. **Test 3:** Runs SCO verification strictly inside $d \ge 4L$ ($(d, L) \in \{(8, 2), (12, 3)\}$), checking exact slice identity ($< 10^{-14}$), convexity, $1$-Lipschitzness in $\|\cdot\|_1$, telescoping excess-risk lower bound with sharpness check (exact ratio **$2.000000$** on block-$L$ perturbations and $\min = 1.9423$ on $(12, 3)$), plus the exact tagged contraction spectral norm of Theorem 2(3).
4. **Test 4:** Tests both regimes of Theorem 1(4) (Lemma 4.4 truncation and the small-$n\varepsilon$ TV bound, including $\varepsilon = 0.001, n = 10$).
5. **Test 5:** Runs raw-data user-by-user simulation (no normal approximation or Fourier-mean shortcut) for both Theorem 1(1) and the repaired uniform-over-$\mathcal{B}_t$ Theorem 2(3) protocol (including $q = 2$), achieving $15/15$ ($100\%$) exact recovery across all $6$ configurations.
