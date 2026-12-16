# Open Problem #9: Unconditional Space Lower Bounds for Streaming DP and Pan-Privacy

**Verdict:** `PROVED (Major Partial / Tighter Bounds)`

---

## Executive Summary

We establish unconditional (cryptography-free, arbitrary randomized streaming algorithm—not restricted to linear sketches) space–accuracy–privacy lower bounds, a matching-regime pure-DP streaming upper bound, a formal barrier for the standard heavy-user reduction template, and unconditional 1-intrusion pan-privacy vs. standard-DP separations for $F_p$ ($p \neq 1$) and $\|f\|_p$ ($1 < p < 2$).

### Summary of Main Results

1. **Theorem 1 (Unconditional Multi-Pass User-Level Streaming DP Lower Bound):**
   For any $R$-pass, $S$-bit randomized streaming algorithm satisfying $(\varepsilon, \delta)$-user-level DP ($\varepsilon \in (0, \tfrac{\ln 2}{2}]$, $\delta \le \tfrac{\varepsilon}{20}$) on streams of length $\le T$ ($T \ge 100$) and achieving purely additive error $\Delta \in [\frac{1}{2\varepsilon}, \frac{T}{20}]$ (with failure probability $\beta \le 0.10$) on all 1-per-user streams:
   $$R \cdot S + \log_2 T = \Omega\!\left(\frac{T}{\varepsilon \Delta^2}\right) \qquad \Longleftrightarrow \qquad \Delta = \Omega\!\left(\sqrt{\frac{T}{\varepsilon (R S + \log T)}}\right) \quad \text{for } \Delta \ge \frac{1}{2\varepsilon}.$$
   (Separately, elementary group privacy/packing yields the unbounded-space lower bound $\Delta = \Omega(1/\varepsilon)$.)
   This bound holds for **Binary Sum**, **1-item Heavy Hitters** (even on $|\mathcal{X}| = 1$), **$\|f\|_p = F_p^{1/p}$ for $p \ge 1$** (even on $|\mathcal{X}| = 1$), and **Binary Median / Quantiles** (even on $\{0, 1\}$), as well as via the same reduction for $F_0$ and $F_p$ ($0 < p < 1$).
   - **Where Privacy Drives the Bound (Scope Disclosure):** For **Binary Sum**, **1-item Heavy Hitters**, **$\|f\|_p$ ($p \ge 1, |\mathcal{X}|=1$)**, and **Binary Median**, non-private 1-pass streaming achieves $0$ error in $O(\log T)$ space, so the $\Omega(T / (R \varepsilon \Delta^2))$ lower bound is 100% privacy-driven: matching the unbounded-space DP error $\Delta = O(1/\varepsilon)$ requires $R \cdot S = \Omega(\varepsilon T)$, and even $\Delta = T^{1/3}$ requires $R \cdot S = \Omega(T^{1/3}/\varepsilon)$ across arbitrary $R$ passes. By contrast, for **$F_0$** and **$F_p$ ($0 < p < 1$)** over domain $[T]$, non-private multi-pass Gap-Hamming-Distance bounds (Chakrabarti–Regev, STOC 2011 / SICOMP 2012) already give $R \cdot S = \Omega(\min\{T, T^2/\Delta^2\})$ on 1-per-user streams, which dominates $T/(\varepsilon \Delta^2)$ whenever $T \ge 1/\varepsilon$ and $\Delta \ge 1/(2\varepsilon)$; thus Theorem 1 does not give a privacy separation for $F_0$ or $0 < p < 1$.
   - **Purely Additive Error & Comparison with Epasto–Lyu–Manurangsi (ICML 2026):** Theorem 1 requires **purely additive** error $\Delta$ (a constant multiplicative factor $(1 \pm \alpha)$ breaks the reduction) in the **one-shot, multi-pass** model with explicit $\varepsilon$-dependence. It is therefore **incomparable** to Epasto–Lyu–Manurangsi (ICML 2026, arXiv:2602.12209), whose unconditional user-level bounds operate in the **continual-release, turnstile, single-pass** model (at fixed $\varepsilon = 0.5, \delta = 1/T^2$) and tolerate constant multiplicative slack $(1 \pm 0.1)$.

2. **Theorem 2 (1-Pass Pure $\varepsilon$-DP Bucket-Capping Upper Bound):**
   Using explicit $k$-wise independent hashing into $B$ capped buckets (no random-oracle assumption), a 1-pass **pure $(\varepsilon, 0)$-user-level DP** algorithm solves Binary Sum, 1-item Heavy Hitters, $\|f\|_p$ ($p \ge 1, |\mathcal{X}|=1$), and Binary Median (via two $\varepsilon/2$-DP bucket arrays for $0$s and $1$s) with zero overflow bias on 1-per-user streams and space
   $$S = O\!\left(\frac{T \log(1/\beta)}{\varepsilon \Delta} \log(\varepsilon \Delta) + \log(T/\beta)\log(NT)\right)$$
   for $\Delta \ge \frac{32 \ln(2/\beta)\ln(16 T/\beta)}{\varepsilon}$ (with $(\varepsilon/2, \beta/2)$ for Binary Median), eliminating the $\widetilde{O}(T^2/\Delta^2)$ sampling-variance term of naive user-subsampling (strictly dominating it in the regime $\Delta \ll \varepsilon T$, up to logarithmic factors).

3. **Theorem 3 (Barrier for the 1-per-User vs. $g$-Heavy-User Reduction Template):**
   Distinguishing 1-per-user streams of length $T$ from streams with $g \le O(1/\varepsilon)$ users each repeating $L' = \Theta(\varepsilon \Delta)$ times is solvable **non-privately** in 1 pass using universe hashing, pairwise-independent subsampling, and CountSketch in space $O\!\left(\frac{T \log^2 T}{\varepsilon \Delta^2} + \log^2 T + \log N\right)$. Consequently, closing the remaining gap between $\Omega(T/(R\varepsilon\Delta^2))$ and $\widetilde{O}(T/(\varepsilon\Delta))$ cannot proceed via this black-box reduction template (nor its dyadic-multiplicity extension) and must exploit DP constraints directly inside the information-complexity / state-transition analysis (or use off-promise instances on both sides).

4. **Theorem 4 (Unconditional 1-Intrusion Pan-Privacy Lower Bounds for $F_p$, $p \neq 1$, and $\|f\|_p$, $1 < p < 2$):**
   Building on the 1-intrusion suffix-simulation and $\pm 1$-matrix differencing template of Mir–Muthukrishnan–Nikolov–Wright (PODS 2011) and the $1/\varepsilon$-copy block-duplication idea of Balcer–Cheu–Joseph–Mao (SODA 2021)—with a **twin-block fixed-length prefix** ensuring identical intrusion time $t_0 = b m d'$ under Definition 1.2, an **Exact Bilinear $F_p$ Identity**, and a self-contained **Paley–Zygmund Rademacher Robust Reconstruction** proof explicitly resolving the $R_1$/$R_2$ correlation—we establish unconditional event-level (even unbounded-space) pan-privacy lower bounds:
   - **$F_0$ (recovering Balcer–Cheu–Joseph–Mao, SODA 2021, with milder $\delta \le \varepsilon/20$):** $\Delta_{\text{pan}} = \Omega(\min\{d, \sqrt{d/\varepsilon}\})$ vs. standard DP $O(1/\varepsilon)$ (best known 1-intrusion pan-private upper bound is $O(\sqrt{d}/\varepsilon)$ by Dwork et al., ICS 2010, leaving a $\sqrt{1/\varepsilon}$ gap).
   - **$F_p$ ($0 < p < 1$):** $\Delta_{\text{pan}} = \Omega\bigl((2 - 2^p)\sqrt{d} \cdot (1/\varepsilon)^{\max(1/2, p)}\bigr)$ (for $\varepsilon \ge 1/d$ when $p \le 1/2$) vs. standard DP $O(1/\varepsilon)$, exhibiting a parameter-optimization crossover at $p = 1/2$ within our lower-bound family.
   - **$F_1$:** Linear fixed point—no separation ($O(1/\varepsilon)$ in $O(\log T)$ space).
   - **$F_p$ ($p > 1$, streams of max frequency $\le 2m$ with $m = \lfloor \frac{\ln 2}{2\varepsilon} \rfloor$):** $\Delta_{\text{pan}} = \Omega((2^p - 2) \sqrt{d}/\varepsilon^p)$ vs. standard DP $O(m^{p-1}/\varepsilon) = O(1/\varepsilon^p)$ (an $\Omega(\sqrt{d})$ separation).
   - **$\|f\|_p = F_p^{1/p}$ ($1 < p < 2$, sensitivity $1$):** Polynomial separation $\Delta_{\text{pan}} = \Omega\!\left(\frac{2^p - 2}{p}\frac{d^{1/p - 1/2}}{\varepsilon}\right)$ vs. standard DP $O(1/\varepsilon)$.
   - **Note on $\|f\|_p$ ($p \ge 2$):** Proposition 4.2 records the baseline bound $\Delta = \Omega\bigl((2 - 2^{1/p})\frac{\min\{\log(1/\beta), \log(\varepsilon/\delta)\}}{\varepsilon}\bigr)$, which already holds for **standard** $(\varepsilon,\delta)$-DP (matched at equal $\beta$ by the Laplace mechanism) and is therefore **not** a pan-privacy separation; whether 1-intrusion pan-privacy separates from standard DP for $\|f\|_p$ with $p \ge 2$ remains open.

5. **Theorem 5 (Pan-Private Quantiles Reduction, Boyer–Moore Star-Graph Lemma, & Pan-Private Majority Open Problem):**
   - **Theorem 5A (Pan-Private Median $\to$ All-Thresholds Reduction):** Any 1-intrusion $(\varepsilon,\delta)$-pan-private single-median algorithm over $[U]$ with failure probability $\beta$ yields an $(\varepsilon,\delta)$-DP sanitizer answering any threshold query $q \in [U]$ to additive error $\Delta + \frac{1}{2}$ with failure probability at most $2\beta\lceil\log_2(n+1)\rceil = O(\beta \log n)$ (or all $U$ thresholds simultaneously when $\beta \le \frac{1}{20 U \lceil \log_2(n+1) \rceil}$). Since the inherited $\Omega(\log U/\varepsilon)$ and $\Omega(\log^* U/\varepsilon)$ bounds already hold for standard-DP median, this is a structural reduction rather than a pan-privacy separation.
   - **Theorem 5B (1-Lipschitz Star-Graph Lemma for Boyer–Moore):** Gives a self-contained metric proof that Boyer–Moore (the $k=1$ special case of Misra–Gries; Chan et al., 2012; Lebeda–Tětek, 2023) satisfies $d_{\text{star}}(\text{BM}(\sigma), \text{BM}(\sigma')) \le 2$ under substitution ($\le 1$ under add/remove), yielding $\lceil\log_2 d\rceil + \lceil\log_2(T+1)\rceil$-bit standard streaming DP Majority at margin $O(\log(1/\delta)/\varepsilon)$ (independent of $d$) for approximate $(\varepsilon, \delta)$-DP and at margin $O(\log d/\varepsilon)$ (matching packing) for pure $(\varepsilon, 0)$-DP.
   - **Open Problem (Sublinear-Space 1-Intrusion Pan-Private Majority):** We formally document why naive Monotone Count-Min + candidate-set tracking fails both path-independence and 1-intrusion pan-privacy (confirmed by explicit attacks in `verify.py`), leaving sublinear-space 1-intrusion pan-private Majority at $d$-independent stream length $T = \text{poly}(\log(1/\delta))/\varepsilon$ as an explicit open problem.

---

## Before vs. After Comparison

| Dimension | Prior State of the Art | This Work |
|---|---|---|
| **Unconditional streaming DP space lower bounds** | Dinur–Stemmer–Woodruff–Zhou (EUROCRYPT 2023): conditional on crypto. Epasto–Lyu–Manurangsi (ICML 2026): unconditional *single-pass, continual-release, turnstile* user-level bounds tolerating $(1\pm 0.1)$ multiplicative slack at fixed $\varepsilon=0.5, \delta=1/T^2$. | **Theorem 1 (incomparable):** Unconditional **multi-pass ($R$-pass), one-shot, purely additive** lower bound $R \cdot S + \log_2 T = \Omega(T / (\varepsilon \Delta^2))$ with explicit $1/\varepsilon$ gain via $g$-user duplication—genuinely privacy-driven for Binary Sum, 1-item Heavy Hitters, $\|f\|_p$ ($p \ge 1, |\mathcal{X}|=1$), and Binary Median. |
| **User-level streaming DP upper bounds** | Naive user subsampling gives $S = \widetilde{O}(T^2/\Delta^2 + T/(\varepsilon \Delta))$. | **Theorem 2:** Explicit $k$-wise independent **Bucket-Capping** achieves pure $(\varepsilon,0)$-DP in $S = \widetilde{O}(T/(\varepsilon\Delta))$ space (dominating user subsampling whenever $\Delta \ll \varepsilon T$, up to logs) for Binary Sum, 1-item HH, $\|f\|_p$ ($|\mathcal{X}|=1$), and Binary Median. |
| **Gap between $\Omega(T/(R\varepsilon\Delta^2))$ and $\widetilde{O}(T/(\varepsilon\Delta))$** | Unexplained gap for general additive error $\Delta$. | **Theorem 3:** Formal barrier for the 1-per-user vs. $g$-heavy-user reduction template via non-private Universe Hashing + Subsampled CountSketch in $O(\frac{T \log^2 T}{\varepsilon\Delta^2} + \log^2 T + \log N)$ space. |
| **Pan-private vs. standard streaming DP for $F_p$ and $\|f\|_p$** | Dwork et al. (ICS 2010): pan-privacy & $O(\sqrt{d}/\varepsilon)$ $F_0$ UB. Mir–Muthukrishnan–Nikolov–Wright (PODS 2011): 1-intrusion $\pm 1$-matrix differencing ($\Omega(\sqrt{d})$ for inner product and $F_0$). Balcer–Cheu–Joseph–Mao (SODA 2021): $\Omega(\sqrt{d/\varepsilon})$ for pan-private $F_0$ via $1/\varepsilon$-copy splitting. | **Theorem 4:** Extends the framework via twin-block fixed-length padding, Exact Bilinear $F_p$ Identity, and Paley–Zygmund robust decoding (resolving $R_1$/$R_2$ correlation) to unconditional pan-privacy lower bounds for **all $F_p$ ($p \neq 1$)** and **$\|f\|_p$ ($1 < p < 2$)** with explicit $\varepsilon$-dependence (and recovers Balcer et al.'s $F_0$ bound under milder $\delta \le \varepsilon/20$). Matching upper bounds and $\|f\|_p$ ($p \ge 2$) remain open. |
| **Event-level Majority: Standard vs. 1-Intrusion Pan-Private** | Standard DP via Misra–Gries (Chan et al., 2012; Lebeda–Tětek, 2023); pan-private space at $d$-independent $T$ unclear. | **Theorem 5B:** Direct 1-Lipschitz Star-Graph metric proof for Boyer–Moore ($k=1$ Misra–Gries) in $\lceil\log_2 d\rceil + \lceil\log_2(T+1)\rceil$ bits (approx-DP $O(\log(1/\delta)/\varepsilon)$; pure-DP $O(\log d/\varepsilon)$). **§5.3:** Sublinear-space 1-intrusion pan-private Majority left cleanly open with explicit counterexamples to naive Monotone Count-Min. |

---

## 1. Formal Definitions

### 1.1 Streaming Models and Adjacency
- **Event-level streams:** A stream $\sigma = (x_1, \dots, x_n) \in \mathcal{X}^*$ of length $n \le T$ over domain $\mathcal{X}$ (with $|\mathcal{X}| = d$ or $U$). Two streams $\sigma, \sigma'$ are **event-level adjacent** ($\sigma \sim_E \sigma'$) if one is obtained from the other by inserting, deleting, or substituting a single element $x_t$.
- **User-level streams:** A stream $\sigma = ((u_1, x_1), \dots, (u_n, x_n)) \in ([N] \times \mathcal{X})^*$ of length $n \le T$, where $u_t \in [N]$ is a user identifier and $x_t \in \mathcal{X}$ is a value. Two streams $\sigma, \sigma'$ are **user-level adjacent** ($\sigma \sim_U \sigma'$, add/remove model) if one is obtained from the other by deleting all records $(u_t, x_t)$ with $u_t = u^*$ for a single user $u^* \in [N]$. A stream is **1-per-user** if $u_1, \dots, u_n$ are pairwise distinct.
- **Additive rank error for Median:** For a stream of length $n$ over an ordered domain $\mathcal{X}$, an output $\hat{y} \in \mathcal{X}$ has **additive rank error at most $\Delta$** if $|\{i \in [n] : x_i < \hat{y}\}| \le \frac{n}{2} + \Delta$ and $|\{i \in [n] : x_i \le \hat{y}\}| \ge \frac{n}{2} - \Delta$. On the binary domain $\{0, 1\}$ with $n_0$ zeros and $n_1 = n - n_0$ ones, $\hat{y} = 0$ is valid iff $n_0 \ge \frac{n}{2} - \Delta$, and $\hat{y} = 1$ is valid iff $n_0 \le \frac{n}{2} + \Delta$.
- **$R$-pass, $S$-bit randomized streaming algorithm:** An algorithm $\mathcal{A}$ maintains a memory state $M \in \{0,1\}^S$ and makes $R$ sequential passes over $\sigma$. On pass $r \in [R]$ and step $t \in [n]$, it updates $M$ via an arbitrary randomized transition kernel depending only on the current state $M$, the current item $\sigma_t$, and fresh random coins. After pass $R$, it outputs $Y = \mathcal{A}_{\text{out}}(M) \in \mathcal{Y}$.

### 1.2 Privacy Models
- **Standard Streaming $(\varepsilon, \delta)$-DP:** For all adjacent streams $\sigma \sim \sigma'$ (of length $\le T$) and all measurable events $E \subseteq \mathcal{Y}$,
  $$\Pr[\mathcal{A}(\sigma) \in E] \le e^\varepsilon \Pr[\mathcal{A}(\sigma') \in E] + \delta.$$
  In the **promise-utility** setting (e.g., 1-per-user streams), privacy must hold for *all* pairs of adjacent streams $\sigma \sim \sigma'$, while utility is required only on streams satisfying the promise.
- **1-Intrusion $(\varepsilon, \delta)$-Pan-Privacy (Dwork et al., ICS 2010):** Let $M_t(\sigma)$ be the internal memory state of a 1-pass streaming algorithm $\mathcal{A}$ immediately after processing step $t \in \{0, 1, \dots, n\}$, and $Y(\sigma)$ its final output. $\mathcal{A}$ is **1-intrusion $(\varepsilon, \delta)$-pan-private** if for every step $t \in \{0, \dots, n\}$, every pair of adjacent streams $\sigma \sim \sigma'$ (of length $\ge t$), and every measurable event $E$:
  $$\Pr\bigl[(M_t(\sigma), Y(\sigma)) \in E\bigr] \le e^\varepsilon \Pr\bigl[(M_t(\sigma'), Y(\sigma')) \in E\bigr] + \delta.$$
  Crucially, $M_t(\sigma)$ and $M_t(\sigma')$ are compared at the **same** step index $t$, and the joint pair $(M_t, Y)$ is protected simultaneously. In particular, the marginal state $M_t(\sigma)$ is $(\varepsilon, \delta)$-DP with respect to same-length adjacent prefixes $\sigma_{1..t} \sim \sigma'_{1..t}$.

---

## 2. Multi-Pass User-Level Streaming DP Lower Bounds (Theorem 1)

### Lemma 1.1 (Exact Group Privacy Tail Bound)
Let $\mathcal{M}$ be $(\varepsilon, \delta)$-DP with $\varepsilon > 0$. For any datasets $\sigma_0, \sigma_g$ at adjacency distance $g \ge 1$ and any measurable event $E$,
$$\Pr[\mathcal{M}(\sigma_g) \in E] \ge e^{-g\varepsilon} \Pr[\mathcal{M}(\sigma_0) \in E] - g \delta.$$

**Proof.** Let $\sigma_0, \sigma_1, \dots, \sigma_g$ be a chain of adjacent datasets, and write $p_j = \Pr[\mathcal{M}(\sigma_j) \in E]$. Since $p_{j-1} \le e^\varepsilon p_j + \delta$ for each $j \in [g]$, induction yields
$$p_0 \le e^{g\varepsilon} p_g + \delta \sum_{j=0}^{g-1} e^{j\varepsilon} = e^{g\varepsilon} p_g + \frac{e^{g\varepsilon} - 1}{e^\varepsilon - 1} \delta.$$
Multiplying by $e^{-g\varepsilon}$ gives
$$p_g \ge e^{-g\varepsilon} p_0 - \frac{1 - e^{-g\varepsilon}}{e^\varepsilon - 1} \delta.$$
For all $\varepsilon > 0$ and $g \ge 1$, convexity of $e^x$ gives $1 - e^{-g\varepsilon} \le g\varepsilon$ and $\varepsilon \le e^\varepsilon - 1$, hence $\frac{1 - e^{-g\varepsilon}}{e^\varepsilon - 1} \le g$. $\blacksquare$

### Theorem 1 (Unconditional Multi-Pass Space–Accuracy–Privacy Lower Bound)
Let $\varepsilon \in (0, \frac{\ln 2}{2}]$, $\delta \le \frac{\varepsilon}{20}$, $\beta \le \frac{1}{10}$, $T \ge 100$, and $\Delta \in [\frac{1}{2\varepsilon}, \frac{T}{20}]$. Let $\mathcal{A}$ be **any** $R$-pass, $S$-bit randomized streaming algorithm that satisfies $(\varepsilon, \delta)$-user-level DP on all streams of length $\le T$ over user universe $[N]$ ($N \ge T$), and on every 1-per-user stream achieves purely additive error $\le \Delta$ with probability $\ge 1 - \beta$ for any of the following tasks:
1. **Binary Sum** ($\sum_{t} x_t$, $x_t \in \{0, 1\}$),
2. **1-Item Heavy Hitters** (frequency of item $1$ to additive error $\Delta$, even for $|\mathcal{X}| = 1$),
3. **$\|f\|_p$ ($p \ge 1$)** (additive error $\Delta$ on $\|f\|_p = (F_p)^{1/p}$, even for $|\mathcal{X}| = 1$),
4. **Binary Median / Quantiles** (additive rank error $\Delta$, even on binary domain $\{0, 1\}$),
5. *(Unified reduction, non-separating)* **Distinct Elements ($F_0$)** and **$F_p$ ($0 < p < 1$)** over value universe $[T]$.

Then unconditionally:
$$R \cdot S + \log_2 T = \Omega\!\left(\frac{T}{\varepsilon \Delta^2}\right).$$
(For $\varepsilon \in (\frac{\ln 2}{2}, O(1)]$ with $\beta \le \frac{1}{4(1+e^\varepsilon)}$ and $\delta \le \frac{1}{10}$, setting $g = 1$ yields $R \cdot S + \log_2 T = \Omega(T/\Delta^2)$.)

**Remark (Scope & Non-Private Comparison).**
- For tasks (1)–(4), non-private 1-pass streaming achieves $0$ error in $O(\log T)$ bits, so Theorem 1 is **entirely privacy-driven**.
- For task (5) ($F_0$ and $F_p$ with $0 < p < 1$ over $[T]$), non-private multi-pass Gap-Hamming-Distance lower bounds (Chakrabarti–Regev, STOC 2011 / SICOMP 2012) already give $R \cdot S = \Omega(\min\{T, T^2/\Delta^2\})$ on 1-per-user streams, which dominates $T/(\varepsilon \Delta^2)$ whenever $T \ge 1/\varepsilon$ and $\Delta \ge 1/(2\varepsilon)$; thus task (5) does not establish a privacy separation.
- Theorem 1 requires **purely additive** error $\Delta$: with a constant multiplicative slack $(1 \pm \alpha)$, the gap $g L' = \Theta(\Delta)$ is absorbed by $\alpha g W$ whenever $W = \Omega(\Delta/\alpha)$. In contrast, Epasto–Lyu–Manurangsi (ICML 2026, arXiv:2602.12209) prove single-pass continual-release user-level space lower bounds on turnstile-type streams that *do* tolerate $(1 \pm 0.1)$ multiplicative slack at fixed $\varepsilon = 0.5, \delta = 1/T^2$. The two results are therefore incomparable.

### Full Proof of Theorem 1

**Step 1: Parameters and $g$-Duplicated Reduction from $\text{DISJ}_{M, L'}$.**
Set
$$g = \left\lfloor \frac{\ln 2}{2\varepsilon} \right\rfloor \ge 1, \qquad L' = \max\!\left(2, \left\lceil \frac{2\Delta + 1}{g} \right\rceil\right), \qquad M = \left\lfloor \frac{T}{g} \right\rfloor - L'.$$
Since $\Delta \ge \frac{1}{2\varepsilon}$ and $g \le \frac{\ln 2}{2\varepsilon}$, we have $\Delta / g \ge 1/\ln 2 > 1.442$, so $2\Delta \ge 2.885 g \ge g + 1$ and hence $2 < \frac{2\Delta+1}{g} \le L' \le \frac{2\Delta+1}{g} + 1 \le \frac{4\Delta}{g}$. Moreover, $g + g L' \le (2 + 2\ln 2)\Delta + 1 < 3.39 \cdot \frac{T}{20} + 0.01 T < 0.2 T$, so $M \ge \frac{T - g - g L'}{g} > \frac{T}{2g}$.

Recall the $L'$-player Number-in-Hand Unique Set Disjointness problem $\text{DISJ}_{M, L'}$: players $P_1, \dots, P_{L'}$ receive subsets $A_1, \dots, A_{L'} \subseteq [M]$ promised to be either:
- **NO (Disjoint):** $A_1, \dots, A_{L'}$ are pairwise disjoint; or
- **YES (Unique Intersection):** there exists a unique $u^* \in \bigcap_{j=1}^{L'} A_j$, and the sets $A_1 \setminus \{u^*\}, \dots, A_{L'} \setminus \{u^*\}$ are pairwise disjoint.

By **Gronemeier (STACS 2009)** and **Jayram (APPROX-RANDOM 2009)**, any randomized multi-round blackboard protocol solving $\text{DISJ}_{M, L'}$ with two-sided error $\le 1/4$ requires total communication
$$\mathrm{CC}_{\text{blackboard}}(\text{DISJ}_{M, L'}) \ge c_0 \frac{M}{L'}$$
for a universal constant $c_0 > 0$.

**Step 2: Zero-Communication Stream Construction for Binary Sum.**
Given an instance $(A_1, \dots, A_{L'})$ of $\text{DISJ}_{M, L'}$, each player $P_j$ locally forms the stream block over user universe $[M] \times [g]$ (size $g M \le T \le N$):
$$\sigma_j = \bigl\langle ((u, r), 1) : u \in A_j, \; r \in [g] \bigr\rangle.$$
Let $\sigma = \sigma_1 \circ \sigma_2 \circ \dots \circ \sigma_{L'}$, and let $W = \sum_{j=1}^{L'} |A_j|$. Note that on every NO-instance $W \le M$, and on every YES-instance $W \le (M - 1) + L'$, so $|\sigma| = g W \le g(M + L') \le T$ deterministically.

The $L'$ players simulate $\mathcal{A}$ on $\sigma$ over $R$ passes as follows:
1. On pass $1$, in addition to passing the $S$-bit state of $\mathcal{A}$, each player $P_j$ forwards the exact running sum $\sum_{a \le j} |A_a| \in \{0, \dots, T\}$ ($\lceil \log_2(T+1) \rceil$ bits per player). Thus $P_{L'}$ learns $W$ exactly at the end of pass $1$.
2. Over passes $1, \dots, R$, each player $P_j$ runs $\mathcal{A}$ on $\sigma_j$ and writes the resulting $S$-bit state to the blackboard for $P_{j+1}$ (wrapping from $P_{L'}$ to $P_1$ between passes).
3. At the end of pass $R$, $P_{L'}$ obtains $\hat{Y} = \mathcal{A}(\sigma)$ and declares **YES** iff $\hat{Y} \le g W - \Delta - 1$.

**Step 3: Soundness and Completeness via $g$-User Group Privacy.**
Let $E = \{y \in \mathbb{R} : y \le g W - \Delta - 1\}$.
- **If $(A_1, \dots, A_{L'})$ is a NO-instance:** Every user $(u, r)$ appears at most once in $\sigma$, so $\sigma$ is a 1-per-user stream with true sum $g W$. By accuracy of $\mathcal{A}$,
  $$\Pr[\mathcal{A}(\sigma) \in E] = \Pr[\mathcal{A}(\sigma) \le g W - \Delta - 1] \le \beta \le 0.10.$$
- **If $(A_1, \dots, A_{L'})$ is a YES-instance:** Let $\sigma_{\text{base}}$ be the stream obtained from $\sigma$ by deleting all $L'$ records of each of the $g$ users $(u^*, 1), \dots, (u^*, g)$ (every intermediate substream in the $g$-step chain has length $\le |\sigma| \le T$). Then:
  1. $\sigma_{\text{base}}$ and $\sigma$ are at user-level adjacency distance $g$.
  2. $\sigma_{\text{base}}$ is a genuine **1-per-user stream** of length $g W - g L' \le T$ and true sum $g W - g L' \le g W - 2\Delta - 1$.
  3. By accuracy on $\sigma_{\text{base}}$, $\Pr[\mathcal{A}(\sigma_{\text{base}}) \in E] \ge \Pr[|\mathcal{A}(\sigma_{\text{base}}) - (gW - gL')| \le \Delta] \ge 1 - \beta \ge 0.90$.
  4. By Lemma 1.1 with $g\varepsilon \le \frac{\ln 2}{2}$ ($e^{-g\varepsilon} \ge 2^{-1/2} > 0.707$) and $g\delta \le \frac{\ln 2}{40} < 0.018$:
     $$\Pr[\mathcal{A}(\sigma) \in E] \ge e^{-g\varepsilon}(1 - \beta) - g\delta \ge 0.707 \cdot 0.90 - 0.018 > 0.618.$$

Repeating this simulation $9$ independent times in parallel and thresholding the count of YES votes at $3.5$ (i.e., $\ge 4$ votes) yields NO-error $\le \Pr[\mathrm{Bin}(9, 0.10) \ge 4] < 0.0084$ and YES-error $\le \Pr[\mathrm{Bin}(9, 0.618) \le 3] < 0.0807 < 0.081 < 1/4$, with total blackboard communication
$$\mathrm{CC} \le 9 R L' S + L' \lceil \log_2(T+1) \rceil.$$
Applying Gronemeier–Jayram:
$$L'(9 R S + \lceil \log_2(T+1) \rceil) \ge c_0 \frac{M}{L'} \implies 9 R S + \lceil \log_2(T+1) \rceil \ge \frac{c_0 T}{2 g (L')^2}.$$
Substituting $L' \le \frac{4\Delta}{g}$ and $g = \Theta(1/\varepsilon)$:
$$g (L')^2 \le \frac{16 \Delta^2}{g} = O(\varepsilon \Delta^2) \implies R \cdot S + \log_2 T = \Omega\!\left(\frac{T}{\varepsilon \Delta^2}\right).$$

**Step 4: Reductions to Heavy Hitters, $\|f\|_p$ ($p \ge 1$), Binary Median, $F_0$, and $F_p$ ($0 < p < 1$).**
In every case below, players maintain the running record count on pass $1$ in $O(\log T)$ bits per player so each record at position $t \in [gW]$ knows its global timestamp $t$:
- **1-Item Heavy Hitters and $\|f\|_p$ ($p \ge 1$, even $|\mathcal{X}| = 1$):** Emit $((u, r), 1)$ for every record. The frequency vector is $1$-dimensional with $f_1 = \|f\|_p = F_p^{1/p} = \text{record count}$ ($g W$ vs. $g W - g L'$).
- **Distinct Elements ($F_0$) and $F_p$ ($0 < p < 1$):** Emit $((u, r), t)$ (a fresh distinct value $t \in [T]$) for the $t$-th record. On both $\sigma_{\text{NO}}$ and $\sigma_{\text{base}}$, every item has frequency $1$, so $F_0 = F_p = \text{record count}$ ($g W$ vs. $g W - g L'$).
- **Binary Median / Quantiles (on $\{0, 1\}$):** Set
  $$k_1 = \lfloor 2\Delta \rfloor + 1, \qquad L' = \max\!\left(2, \left\lceil \frac{4\Delta + 2}{g} \right\rceil\right), \qquad M = \left\lfloor \frac{T - k_1}{2g} \right\rfloor - L'.$$
  Since $\Delta \in [\frac{1}{2\varepsilon}, \frac{T}{20}]$, $T \ge 100$, and $g \le (\ln 2)\Delta$, we have $L' \le \frac{8\Delta}{g}$ and
  $$k_1 + 2 g L' + 2g \le (2 + 8 + 4\ln 2)\Delta + 5 < 12.78 \cdot \frac{T}{20} + 0.05 T < 0.75 T \implies M > \frac{T}{8g}.$$
  Each player $P_j$ emits $((u, r), 1)$ for $u \in A_j, r \in [g]$. On pass $1$, once $P_{L'}$ learns $W$, $P_{L'}$ appends $k_1$ distinct dummy users with value $1$ followed by $n_0 = g W$ distinct dummy users with value $0$ (using dummy user IDs disjoint from $[M] \times [g]$) on pass $1$ and on every subsequent pass $r = 2, \dots, R$. Total stream length is $2 g W + k_1 \le 2g(M + L') + k_1 \le T$, and the total number of distinct user IDs used is at most $g M + k_1 + g(M + L') \le 2g(M + L') + k_1 \le T \le N$.
  - On $\sigma_{\text{NO}}$ (for *every* $W \ge 0$, including $W = 0$): there are $g W + k_1$ ones and $n_0 = g W$ zeros, total $n_{\text{NO}} = 2 g W + k_1$. Since $k_1 > 2\Delta$, we have
    $$n_0 = g W < g W + \frac{k_1}{2} - \Delta = \frac{n_{\text{NO}}}{2} - \Delta,$$
    so output $0$ is invalid and **every** $\Delta$-additive-rank-error median must output $1$.
  - On $\sigma_{\text{base}}$ (obtained from $\sigma_{\text{YES}}$ by deleting the $g$ users $(u^*, 1), \dots, (u^*, g)$, noting $W \ge L'$ on every YES-instance): there are $g W - g L' + k_1 \ge k_1$ ones and $n_0 = g W$ zeros, total $n_{\text{base}} = 2 g W - g L' + k_1$. Since $g L' \ge 4\Delta + 2 > k_1 + 2\Delta$, we have
    $$n_0 = g W > g W - \frac{g L' - k_1}{2} + \Delta = \frac{n_{\text{base}}}{2} + \Delta,$$
    so output $1$ is invalid and **every** $\Delta$-additive-rank-error median must output $0$.
  Setting $E = \{0\}$ yields the exact same distinguishing gap $> 0.51$ and, via $M > \frac{T}{8g}$ and $L' \le \frac{8\Delta}{g}$, the bound $R \cdot S + \log_2 T = \Omega(T / (\varepsilon \Delta^2))$. $\blacksquare$

---

## 3. Matching-Regime Upper Bound & Reduction Barrier (Theorems 2 & 3)

### Theorem 2 (1-Pass Pure $(\varepsilon, 0)$-DP Bucket-Capping Algorithm)
For any $T \ge 1$, user universe $[N]$, $\varepsilon > 0$, $\beta \in (0, 1/2)$, and target additive error $\Delta \ge \frac{32 \ln(2/\beta)\ln(16 T/\beta)}{\varepsilon}$, there is an explicit 1-pass streaming algorithm with space
$$S = O\!\left(\frac{T \log(1/\beta)}{\varepsilon \Delta} \log(\varepsilon \Delta) + \log(T/\beta)\log(N T)\right) \text{ bits}$$
that satisfies **exact pure $(\varepsilon, 0)$-user-level DP** on all streams of length $\le T$, and achieves additive error $\le \Delta$ with probability $\ge 1 - \beta$ on all 1-per-user streams for Binary Sum, 1-item Heavy Hitters, and $\|f\|_p$ ($p \ge 1, |\mathcal{X}|=1$). Under the same space bound (replacing $(\varepsilon, \beta)$ with $(\varepsilon/2, \beta/2)$, i.e., $\Delta \ge \frac{64 \ln(4/\beta)\ln(32 T/\beta)}{\varepsilon}$), a two-array variant solves **Binary Median** on $\{0, 1\}$ to additive rank error $\le \Delta$ with exact pure $(\varepsilon, 0)$-user-level DP.

**Proof.**
*Part 1 (Binary Sum, 1-item Heavy Hitters, $\|f\|_p$ for $|\mathcal{X}|=1$):* Set
$$C = \left\lfloor \frac{\varepsilon \Delta}{\ln(2/\beta)} \right\rfloor, \qquad B = \left\lceil \frac{3 T}{C} \right\rceil, \qquad k = 2 \left\lceil \ln\!\left(\frac{16 T}{\beta}\right) \right\rceil.$$
(If $B \ge T$, store all seen user IDs explicitly in $O(T \log N)$ space and cap each user at $1$; thus assume $B < T$.) Pick a prime $P > \max(N, 6 T^2)$ (by Bertrand's postulate, $\log P = O(\log(NT))$; alternatively, over $\mathbb{F}_{2^m}$ with $2^m \ge N$ and power-of-two $B$, taking the top $\log_2 B$ bits yields exact uniformity in $O(k \log N)$ seed bits). Sample a degree-$(k-1)$ polynomial $f$ uniformly over $\mathbb{F}_P$ (seed size $O(k \log P) = O(\log(T/\beta)\log(NT))$ bits), and define $h(u) = (f(u) \bmod P) \bmod B$. Initialize $B$ counters $c_1 = \dots = c_B = 0$.
- **Update on $(u_t, x_t)$:** If $x_t = 1$, set $c_{h(u_t)} \leftarrow \min(c_{h(u_t)} + 1, C)$.
- **Output:** $\hat{Y} = \sum_{b=1}^B c_b + Z$, where $Z \sim \mathrm{Lap}(C / \varepsilon)$.

*Privacy (worst-case, deterministic over $h$):* Fix any realization of $h$ and any two user-level adjacent streams $\sigma \sim_U \sigma'$ differing on user $u^*$. Every record of $u^*$ hashes to the single bucket $h(u^*)$. Thus for every $b \neq h(u^*)$, $c_b(\sigma) = c_b(\sigma')$ identically, while for $b = h(u^*)$, both $c_b(\sigma), c_b(\sigma') \in [0, C]$, so $|c_b(\sigma) - c_b(\sigma')| \le C$. Hence the global user-level sensitivity of $\sum_{b=1}^B c_b$ is at most $C$, and adding $\mathrm{Lap}(C/\varepsilon)$ is exact $(\varepsilon, 0)$-user-level DP.

*Utility on 1-per-user streams:* For any fixed bucket $b \in [B]$, each $u \in U_1$ (the set of distinct users with $x = 1$, $|U_1| \le T$) hashes to $b$ with probability $q_b \le \frac{\lceil P/B \rceil}{P} < \frac{1}{B} + \frac{1}{P}$, and the indicators $\{\mathbf{1}[h(u) = b]\}_{u \in U_1}$ are $k$-wise independent. Let $X_b = \sum_{u \in U_1} \mathbf{1}[h(u) = b]$. Then
$$\mu = \mathbb{E}[X_b] = |U_1| q_b \le T\left(\frac{1}{B} + \frac{1}{P}\right) < \frac{C}{3} + \frac{1}{6T} \le \frac{C}{2}$$
(since $C \ge 16$). Moreover, because $\ln(16 T/\beta) \ge \ln 32 > 3.46$, we have $8k = 16 \lceil \ln(16 T/\beta) \rceil < 21 \ln(16 T/\beta)$, while $C = \lfloor \frac{\varepsilon \Delta}{\ln(2/\beta)} \rfloor \ge 32 \ln(16 T/\beta) - 1 > 8k$. By Bellare–Rompel (FOCS 1994, Lemma 2.3) for even $k$:
$$\Pr[X_b > C] \le \Pr\bigl[|X_b - \mu| \ge C/2\bigr] \le 8 \left(\frac{k \mu + k^2}{(C/2)^2}\right)^{k/2} \le 8 \left(\frac{2k}{C} + \frac{4k^2}{C^2}\right)^{k/2} \le 8 \left(\frac{5}{16}\right)^{k/2} < 8 e^{-k/2} \le \frac{\beta}{2 T} < \frac{\beta}{2 B}.$$
By a union bound over all $B$ buckets, $\Pr[\exists b : X_b > C] \le \beta/2$, so $\sum_{b=1}^B c_b = |U_1|$ with zero bias with probability $\ge 1 - \beta/2$. Finally, $\Pr[|Z| > \Delta] \le \exp(-\varepsilon \Delta / C) \le \beta/2$. Total failure probability is $\le \beta$, and space is $B \lceil \log_2(C+1) \rceil + O(k \log P)$.

*Part 2 (Binary Median on $\{0, 1\}$):* Run two independent instances of the Part 1 algorithm in parallel, each with privacy budget $\varepsilon/2$ and failure probability $\beta/2$: Instance 0 counts users with $x_t = 0$ (outputting $\hat{n}_0$), and Instance 1 counts users with $x_t = 1$ (outputting $\hat{n}_1$). Output $\hat{y} = 0$ if $\hat{n}_0 \ge \hat{n}_1$, and $\hat{y} = 1$ otherwise.
- *Privacy:* Each instance is $(\varepsilon/2, 0)$-user-level DP on *all* streams (even off-promise streams where a single user emits both $0$s and $1$s arbitrarily many times); by basic composition, $(\hat{n}_0, \hat{n}_1)$—and hence $\hat{y}$—is exact pure $(\varepsilon, 0)$-user-level DP.
- *Utility:* On any 1-per-user stream with $n_0$ zeros and $n_1$ ones ($n = n_0 + n_1 \le T$), with probability $\ge 1 - \beta$ we have both $|\hat{n}_0 - n_0| \le \Delta$ and $|\hat{n}_1 - n_1| \le \Delta$. If $\hat{y} = 0$, then $n_0 + \Delta \ge \hat{n}_0 \ge \hat{n}_1 \ge n_1 - \Delta = (n - n_0) - \Delta$, yielding $n_0 \ge \frac{n}{2} - \Delta$. If $\hat{y} = 1$, then $n_1 + \Delta \ge \hat{n}_1 > \hat{n}_0 \ge n_0 - \Delta$, yielding $n_0 < \frac{n}{2} + \Delta$. In both cases $\hat{y}$ has additive rank error $\le \Delta$. $\blacksquare$

*(Remark: Naive 1-pass user-subsampling at rate $q$ storing up to $2 q T$ sampled users achieves universal space $S = \widetilde{O}(\min\{T, \frac{T^2}{\Delta^2} + \frac{T}{\varepsilon \Delta}\})$ for general $d$-item Heavy Hitters and $[U]$-domain Quantiles. Bucket-Capping eliminates the $T^2/\Delta^2$ term and therefore strictly dominates user-subsampling whenever $\Delta \ll \varepsilon T$, up to logarithmic factors.)*

### Theorem 3 (Barrier for the 1-per-User vs. $g$-Heavy-User Reduction Template)
Consider the non-private streaming decision problem $\mathsf{HeavyUsers}(T, g, L')$ over user universe $[N]$: distinguish a stream of $\le T$ distinct user IDs (NO) from a stream of $\le T - g L'$ distinct user IDs plus $g$ heavy users each appearing $L' \ge 2$ times (YES), where $g L' \le T$ (in our privacy reduction, $g = O(1/\varepsilon)$ and $g L' = \Theta(\Delta)$). There exists a 1-pass non-private streaming algorithm solving $\mathsf{HeavyUsers}(T, g, L')$ with probability $\ge 0.99$ in space
$$S = O\!\left(\frac{T \log^2 T}{g (L')^2} + \log^2 T + \log N\right) = O\!\left(\frac{T \log^2 T}{\varepsilon \Delta^2} + \log^2 T + \log N\right).$$

**Proof.**
1. *Universe reduction:* Sample a pairwise-independent hash $h_0 : [N] \to [M_0]$ with $M_0 = 250 T^2$ (seed $O(\log N)$ bits). On any stream with $\le T$ distinct users, the union bound over $\binom{T}{2}$ pairs ensures $h_0$ is injective on the stream's distinct users with probability $\ge 1 - \frac{T^2/2}{250 T^2} = 1 - \frac{1}{500}$.
2. *Pairwise-independent subsampling:* Sample a pairwise-independent hash $h_{\text{sub}}$ that retains each $u \in [M_0]$ with probability $p = \min(1, \frac{500}{g})$.
   - Let $S_{\text{heavy}}$ be the number of surviving heavy users on a YES-instance. If $p = 1$, $S_{\text{heavy}} = g \ge 1$ deterministically. If $p = 500/g < 1$, then $\mathbb{E}[S_{\text{heavy}}] = 500$ and $\mathrm{Var}(S_{\text{heavy}}) \le 500$, so by Chebyshev's inequality $\Pr[S_{\text{heavy}} = 0] \le \frac{500}{500^2} = \frac{1}{500}$ and $\Pr[S_{\text{heavy}} > 1000] \le \frac{500}{500^2} = \frac{1}{500}$.
   - Let $T'_{\text{light}}$ be the number of surviving distinct light users (each of frequency $1$). Since $g \le T$, we have $p T \ge 1$, $\mathbb{E}[T'_{\text{light}}] \le p T$, and $\mathrm{Var}(T'_{\text{light}}) \le p T$. By Chebyshev's inequality, $\Pr[T'_{\text{light}} > 25 p T] \le \frac{p T}{(24 p T)^2} < \frac{1}{500}$.
3. *CountSketch on the subsampled stream:* Maintain a CountSketch with
   $$B = \max\!\left(80000,\; \left\lceil \frac{10000 p T}{(L')^2} \right\rceil\right) = O\!\left(\frac{T}{g(L')^2} + 1\right)$$
   buckets and $R_{\text{CS}} = \lceil 36 \ln(500 M_0) \rceil = O(\log T)$ independent rows (pairwise-independent bucket and sign hashes). Conditioned on injectivity of $h_0$, $T'_{\text{light}} \le 25 p T$, and (on YES) $1 \le S_{\text{heavy}} \le 1000$:
   - On a YES-instance, for a surviving heavy user $u^*$, the residual $\ell_2^2$ norm of all other subsampled users is $\|f_{\text{sub}} - f_{u^*}\|_2^2 \le 25 p T + 1000 (L')^2$. In each row $r$, the variance of the estimate $\hat{f}^{(r)}_{u^*}$ is at most $\frac{25 p T + 1000 (L')^2}{B} \le (0.0025 + 0.0125)(L')^2 = 0.015 (L')^2$. Since $L' \ge 2$ implies $\frac{L' - 1}{2} \ge \frac{L'}{4}$, Chebyshev gives $\Pr[|\hat{f}^{(r)}_{u^*} - L'| \ge \frac{L'-1}{2}] \le \frac{0.015}{(1/4)^2} = 0.24 < \frac{1}{3}$.
   - On a NO-instance, for every $u \in [M_0]$, $\mathrm{Var}(\hat{f}^{(r)}_u) \le \frac{25 p T}{B} \le 0.0025 (L')^2$, so $\Pr[|\hat{f}^{(r)}_u - f_u| \ge \frac{L'-1}{2}] \le 0.04 < \frac{1}{3}$.
   Taking the median estimate $\hat{f}_u$ across the $R_{\text{CS}}$ rows, Hoeffding's inequality and a union bound over all $M_0$ reduced IDs guarantee with probability $\ge 1 - \frac{1}{500}$ that $\max_{u \in [M_0]} |\hat{f}_u| < \frac{L'+1}{2}$ on NO-instances and $\max_{u \in [M_0]} |\hat{f}_u| > \frac{L'+1}{2}$ on YES-instances.
Total failure probability is at most $5 \cdot \frac{1}{500} = 0.01$, and total space is $O(\log N + B \cdot R_{\text{CS}} \cdot \log T) = O(\frac{T \log^2 T}{g(L')^2} + \log^2 T + \log N)$ bits. $\blacksquare$

**Consequence (Scope of the Barrier):** This establishes a formal barrier for the **1-per-user vs. $g$-heavy-user reduction template** (and, by dyadic bucketing of multiplicities at an $O(\log T)$ space overhead, unequal-multiplicity variants thereof): no black-box reduction from this template can surpass $\widetilde{\Omega}(T / (\varepsilon \Delta^2))$. Overcoming this barrier to close the gap to $\widetilde{O}(T / (\varepsilon \Delta))$ requires either a non-black-box privacy-aware information-complexity proof directly constraining the streaming state transitions, or a reduction whose instances are off-promise on both sides.

---

## 4. Unconditional 1-Intrusion Pan-Privacy Lower Bounds for $F_p$ ($p \neq 1$) and $\|f\|_p$ ($1 < p < 2$) (Theorem 4)

### Prior Work Attribution
The core one-intrusion suffix-simulation and $\pm 1$-matrix differencing-reconstruction paradigm was introduced by **Mir–Muthukrishnan–Nikolov–Wright (PODS 2011, Theorems 9–10, Corollaries 1–2)**, who proved $\Omega(\sqrt{d})$ lower bounds for pan-private inner product and $F_0$ (closely related to the two-party DP $\Omega(\sqrt{n})$ bounds of **McGregor et al., FOCS 2010**). The $\Omega(\sqrt{d/\varepsilon})$ lower bound for $(\varepsilon, \delta)$ event-level 1-intrusion pan-private Distinct Elements ($F_0$) via $1/\varepsilon$-copy block splitting was first proved by **Balcer–Cheu–Joseph–Mao (SODA 2021, Lemmas 3.8–3.9)** (for $\delta = O(\varepsilon/n)$); pan-privacy and the $O(\sqrt{d}/\varepsilon)$ upper bound for $F_0$ are due to **Dwork–Naor–Pitassi–Rothblum–Yekhanin (ICS 2010)** (see also **Amin–Joseph–Mao, COLT 2020** and **Cheu–Ullman, STOC 2021** for pan-private testing and selection).

Our Theorem 4 contributes: (i) a **twin-block fixed-length prefix** ensuring strict compliance with fixed-step intrusion under Definition 1.2; (ii) a self-contained **Paley–Zygmund Rademacher Robust Reconstruction** proof (Lemma 4.1 + Markov bad-row control) that explicitly handles correlation between internal-state randomness $R_1$ and suffix randomness $R_2$ under a mild $\delta \le \varepsilon/20$ assumption; and (iii) via the **Exact Bilinear $F_p$ Identity**, unconditional pan-privacy vs. standard-DP separations with explicit $\varepsilon$-dependence for **all $F_p$ ($0 < p < 1$ and $p > 1$)** and **sensitivity-$1$ $\|f\|_p$ ($1 < p < 2$)** (while recovering Balcer et al.'s $F_0$ bound as the $p = 0$ special case).

### Lemma 4.1 (Deterministic Paley–Zygmund Rademacher Robustness Matrix)
For every integer $d' \ge 1$ and $m_q = 400 d'$, there exists a deterministic matrix $Y \in \{-1, +1\}^{m_q \times d'}$ with rows $y^{(1)}, \dots, y^{(m_q)}$ such that for **every** pair $w, z \in \{-1, +1\}^{d'}$, at least $0.10 \, m_q$ rows $k \in [m_q]$ satisfy
$$\bigl|\langle y^{(k)}, w - z \rangle\bigr| \ge \frac{1}{2} \|w - z\|_2.$$

**Proof.** Sample $Y \in \{-1, +1\}^{m_q \times d'}$ with i.i.d. uniform entries, and fix any $u = w - z \in \{-2, 0, +2\}^{d'}$ ($u \neq 0$). For a single row $y$, $\mathbb{E}[\langle y, u \rangle^2] = \|u\|_2^2$ and $\mathbb{E}[\langle y, u \rangle^4] = \sum_i u_i^4 + 3 \sum_{i \neq j} u_i^2 u_j^2 \le 3 \|u\|_2^4$. By Paley–Zygmund applied to $Z = \langle y, u \rangle^2$:
$$p := \Pr\!\left[|\langle y, u \rangle| \ge \frac{1}{2}\|u\|_2\right] = \Pr\!\left[Z \ge \frac{1}{4} \mathbb{E}[Z]\right] \ge \frac{(1 - 1/4)^2 \mathbb{E}[Z]^2}{\mathbb{E}[Z^2]} \ge \frac{9/16}{3} = \frac{3}{16} = 0.1875.$$
Across $m_q = 400 d'$ independent rows, let $N_u = \#\{k \in [m_q] : |\langle y^{(k)}, u \rangle| \ge \frac{1}{2}\|u\|_2\}$. Since $\mathbb{E}[N_u] \ge 0.1875 m_q$, by Hoeffding's inequality:
$$\Pr[N_u < 0.10 \, m_q] \le \exp\!\bigl(-2 (0.0875)^2 m_q\bigr) = \exp(-6.125 d') < 3^{-d'}.$$
A union bound over all $3^{d'}$ vectors $u \in \{-2, 0, +2\}^{d'}$ shows the desired matrix $Y$ exists with positive probability. $\blacksquare$

### Theorem 4 (Unconditional 1-Intrusion Pan-Privacy Lower Bounds for $F_p$, $p \neq 1$, and $\|f\|_p$, $1 < p < 2$)
Let $d \ge 8$, $\varepsilon \in (0, \frac{\ln 2}{2}]$, and $\delta \le \frac{\varepsilon}{20}$. Let $\mathcal{A}$ be **any** 1-intrusion $(\varepsilon, \delta)$-pan-private event-level streaming algorithm (even with **unbounded space**) achieving additive error $\le \Delta$ with failure probability $\beta \le 10^{-3}$ on streams over universe $[d]$. (For $\beta = 1/3$ and $\varepsilon \le 0.004$, running $c = 85$ parallel copies reduces $\beta$ below $7.6 \times 10^{-4} < 10^{-3}$ at constant-factor cost in $\varepsilon, \delta$.) Then:

1. **Distinct Elements ($p = 0$, recovering Balcer–Cheu–Joseph–Mao, SODA 2021, under $\delta \le \varepsilon/20$):**
   $$\Delta_{\text{pan}}(F_0) = \Omega\!\left(\min\!\left\{d,\; \sqrt{\frac{d}{\varepsilon}}\right\}\right) \qquad \text{(vs. Standard DP: } O(1/\varepsilon)\text{)}.$$
   *(The best known 1-intrusion pan-private streaming upper bound is $O(\sqrt{d}/\varepsilon)$ by Dwork et al., ICS 2010, leaving a $\sqrt{1/\varepsilon}$ gap.)*
2. **Sublinear Moments ($0 < p < 1$):**
   $$\Delta_{\text{pan}}(F_p) = \Omega\!\left((2 - 2^p) \sqrt{d} \cdot \left(\frac{1}{\varepsilon}\right)^{\max(1/2, \, p)}\right) \quad \text{(for } \varepsilon \ge 1/d \text{ when } p \le 1/2\text{; vs. Standard DP: } O(1/\varepsilon)\text{)}.$$
   *(Within our $(b, m)$ lower-bound family, the optimal choice crosses over at $p = 1/2$: block-grouping $b = \Theta(1/\varepsilon), m = 1$ maximizes the bound for $p < 1/2$, while multiplicity-scaling $b = 1, m = \Theta(1/\varepsilon)$ maximizes it for $p > 1/2$. Establishing matching upper bounds for $0 < p < 1$ remains open.)*
3. **Superlinear Moments ($p > 1$, streams with max frequency $\le 2m$, $m = \lfloor \frac{\ln 2}{2\varepsilon} \rfloor$):**
   $$\Delta_{\text{pan}}(F_p) = \Omega\!\left((2^p - 2) \frac{\sqrt{d}}{\varepsilon^p}\right) \qquad \text{(vs. Standard DP: } O_p\!\left(\frac{m^{p-1}}{\varepsilon}\right) = O_p\!\left(\frac{1}{\varepsilon^p}\right)\text{; } \Omega(\sqrt{d}) \text{ separation)}.$$
   *(Standard unbounded-space DP achieves $O(p(2m)^{p-1}/\varepsilon)$ by maintaining exact per-coordinate frequencies capped at $2m$, which has global sensitivity $\le p(2m)^{p-1}$ on all streams and zero bias on streams of max frequency $\le 2m$.)*
4. **Sensitivity-$1$ $\ell_p$ Norm $\|f\|_p = (F_p(f))^{1/p}$ ($1 < p < 2$):**
   $$\Delta_{\text{pan}}(\|f\|_p) = \Omega\!\left(\frac{2^p - 2}{p} \cdot \frac{d^{\frac{1}{p} - \frac{1}{2}}}{\varepsilon}\right) \qquad \text{(vs. Standard DP: } O(1/\varepsilon)\text{; polynomial separation)}.$$

### Full Proof of Theorem 4

**Step 1: Twin-Block Fixed-Length Prefix and Exact Bilinear $F_p$ Identity.**
Let $b, m \ge 1$ be integers with $b \le \lfloor d/4 \rfloor$ and $b m \le \lfloor \frac{\ln 2}{2\varepsilon} \rfloor$, and set $d' = \lfloor d / (2b) \rfloor \ge 2$. Partition $2 b d' \le d$ items of $[d]$ into $d'$ disjoint **active blocks** $B_1, \dots, B_{d'}$ of size $b$ and $d'$ disjoint **twin (padding) blocks** $B'_1, \dots, B'_{d'}$ of size $b$.

For any $\tilde{x} \in \{0, 1\}^{d'}$, construct the prefix stream $\sigma_1(\tilde{x})$ of **fixed deterministic length $t_0 := b m d'$** by concatenating, for $j = 1, \dots, d'$:
- if $\tilde{x}_j = 1$: $m$ copies of every $u \in B_j$;
- if $\tilde{x}_j = 0$: $m$ copies of every $u \in B'_j$.

For any $\tilde{y} \in \{0, 1\}^{d'}$, construct the suffix stream $\sigma_2(\tilde{y})$ using only the active blocks: $m \cdot \tilde{y}_j$ copies of every $u \in B_j$ (the twin blocks $B'_j$ never appear in any suffix).

Crucially, flipping a single coordinate $\tilde{x}_j$ replaces the $b m$ items at the fixed positions $((j-1)bm + 1, \dots, jbm)$ of $\sigma_1(\tilde{x})$ between $B_j^m$ and $(B'_j)^m$—exactly $b m$ event-level substitutions at fixed positions with identical prefix length $t_0 = b m d'$. Hence, intruding once at the **fixed** step $t_0$ to observe $M = M_{t_0}(\sigma_1(\tilde{x}))$, $(b m)$-step group privacy under Definition 1.2 guarantees that $M$ is $(\varepsilon', \delta')$-DP with respect to flipping any single coordinate $z_j$ of $z := 2\tilde{x} - \mathbf{1} \in \{-1, +1\}^{d'}$, where
$$\varepsilon' = b m \varepsilon \le \frac{\ln 2}{2}, \qquad \delta' = \frac{e^{bm\varepsilon} - 1}{e^\varepsilon - 1} \delta \le e^{bm\varepsilon} b m \delta \le \sqrt{2} \cdot \frac{\ln 2}{2\varepsilon} \cdot \frac{\varepsilon}{20} < 0.025.$$

Now compute $F_p(\sigma_1(\tilde{x}) \circ \sigma_2(\tilde{y}))$ for any $p \ge 0$ (with $0^0 = 0, m^0 = 1$). Every pair $(B_j, B'_j)$ contributes:
- $(0, 0) \mapsto b m^p$ (twin block has freq $m$),
- $(0, 1) \mapsto 2 b m^p$ (both blocks have freq $m$),
- $(1, 0) \mapsto b m^p$ (active block has freq $m$),
- $(1, 1) \mapsto 2^p b m^p$ (active block has freq $2m$).

Summing over $j = 1, \dots, d'$ yields the **Twin-Block Exact Bilinear $F_p$ Identity**:
$$F_p(\sigma_1(\tilde{x}) \circ \sigma_2(\tilde{y})) = b m^p d' + b m^p \|\tilde{y}\|_1 + (2^p - 2) b m^p \langle \tilde{x}, \tilde{y} \rangle.$$
Notice that the prefix contribution $b m^p d'$ is a known constant independent of $\tilde{x}$, and the maximum frequency of any item in $\sigma_1(\tilde{x}) \circ \sigma_2(\tilde{y})$ is at most $2m$.

**Step 2: Symmetrized Differencing & Handling $R_1$/$R_2$ Correlation via Robust Decoding.**
Draw $z = 2\tilde{x} - \mathbf{1} \in \{-1, +1\}^{d'}$ uniformly at random. Let $Y \in \{-1, +1\}^{m_q \times d'}$ ($m_q = 400 d'$) be the deterministic matrix from Lemma 4.1. For each row $y^{(k)} \in \{-1, +1\}^{d'}$ ($k \in [m_q]$), define the complementary binary suffixes $\tilde{y}^{(k)} = \frac{1}{2}(y^{(k)} + \mathbf{1})$ and $\bar{y}^{(k)} = \mathbf{1} - \tilde{y}^{(k)} = \frac{1}{2}(\mathbf{1} - y^{(k)})$. Write $F_k^+ = F_p(\sigma_1(\tilde{x}) \circ \sigma_2(\tilde{y}^{(k)}))$ and $F_k^- = F_p(\sigma_1(\tilde{x}) \circ \sigma_2(\bar{y}^{(k)}))$. Since $\tilde{y}^{(k)} - \bar{y}^{(k)} = y^{(k)}$ and $\langle \tilde{x}, y^{(k)} \rangle = \frac{1}{2}\langle z, y^{(k)} \rangle + \frac{1}{2}\langle \mathbf{1}, y^{(k)} \rangle$, subtracting yields
$$F_k^+ - F_k^- = b m^p \langle \mathbf{1}, y^{(k)} \rangle + \frac{2^p - 2}{2} b m^p \bigl(\langle z, y^{(k)} \rangle + \langle \mathbf{1}, y^{(k)} \rangle\bigr) = 2^{p-1} b m^p \langle \mathbf{1}, y^{(k)} \rangle + \frac{2^p - 2}{2} b m^p \langle z, y^{(k)} \rangle.$$

For any fixed internal state $M$ and fixed suffix $\tilde{y}$, let $p_{\text{fail}}(M, \tilde{y}) = \Pr_{R_2}[|\mathcal{A}_{\text{suffix}}(M, \sigma_2(\tilde{y})) - F_p(\sigma_1(\tilde{x}) \circ \sigma_2(\tilde{y}))| > \Delta]$ be the failure probability over *only* the fresh second-half randomness $R_2$. By accuracy of $\mathcal{A}$, $\mathbb{E}_M[p_{\text{fail}}(M, \tilde{y})] \le \beta \le 10^{-3}$ for every $\tilde{y}$. Call a row $k \in [m_q]$ **good for $M$** if both $p_{\text{fail}}(M, \tilde{y}^{(k)}) \le 1/3$ and $p_{\text{fail}}(M, \bar{y}^{(k)}) \le 1/3$. By Markov's inequality and a union bound over the pair, $\Pr_M[k \text{ is bad}] \le 6\beta \le 0.006$. Thus the expected fraction $B(M)$ of bad rows satisfies $\mathbb{E}_M[B(M)] \le 0.006$ (requiring no independence across rows), so by Markov again, $\Pr_M[B(M) > 0.04] \le \frac{0.006}{0.04} = 0.15$. Hence with probability $\ge 0.85$ over $M$, at least $0.96 \, m_q$ rows are good.

Using $M$ alone, for each $k \in [m_q]$ the adversary simulates $\mathcal{A}_{\text{suffix}}(M, \sigma_2(\tilde{y}^{(k)}))$ and $\mathcal{A}_{\text{suffix}}(M, \sigma_2(\bar{y}^{(k)}))$ independently $K = \lceil 36 \ln(400 m_q) \rceil$ times with fresh $R_2$, taking medians $\hat{F}_k^+$ and $\hat{F}_k^-$, and sets
$$\eta := \frac{2\Delta}{|2^p - 2| b m^p}, \qquad a_k := \frac{2\bigl(\hat{F}_k^+ - \hat{F}_k^- - 2^{p-1} b m^p \langle \mathbf{1}, y^{(k)} \rangle\bigr)}{(2^p - 2) b m^p}.$$
Conditioned on $B(M) \le 0.04$, Hoeffding's inequality and a union bound over all $2 m_q$ boosted queries ensure that with probability $\ge 0.99$, every good row $k$ satisfies $|\hat{F}_k^+ - F_k^+| \le \Delta$ and $|\hat{F}_k^- - F_k^-| \le \Delta$, and therefore
$$\bigl|a_k - \langle y^{(k)}, z \rangle\bigr| \le \frac{4\Delta}{|2^p - 2| b m^p} = 2\eta \qquad \text{for all } p \ge 0, \; p \neq 1.$$

The decoder (pure post-processing of $M$) outputs any $\bar{z} \in \{-1, +1\}^{d'}$ satisfying $|a_k - \langle y^{(k)}, \bar{z} \rangle| \le 2\eta$ on at least $0.96 \, m_q$ rows (such a vector exists because $z$ satisfies this on the $\ge 0.96 \, m_q$ good rows). Then $\bar{z}$ and $z$ simultaneously satisfy $|a_k - \langle y^{(k)}, \cdot \rangle| \le 2\eta$ on at least $(0.96 + 0.96 - 1) m_q = 0.92 \, m_q$ rows, so at most $0.08 \, m_q < 0.10 \, m_q$ rows have $|\langle y^{(k)}, \bar{z} - z \rangle| > 4\eta$. By Lemma 4.1:
$$\frac{1}{2}\|\bar{z} - z\|_2 \le 4\eta \implies d_H(\bar{z}, z) = \frac{1}{4}\|\bar{z} - z\|_2^2 \le 16 \eta^2.$$
If $\eta \le \frac{\sqrt{d'}}{16}$, then $d_H(\bar{z}, z) \le \frac{d'}{16}$ on an event of probability $\ge 0.85 \cdot 0.99 = 0.8415$, whence
$$\frac{1}{d'} \sum_{j=1}^{d'} \Pr[\bar{z}_j = z_j] \ge 0.8415 \cdot \frac{15}{16} > 0.788.$$
On the other hand, since $\bar{z}$ is a post-processing of the $(\varepsilon', \delta')$-DP state $M$, for each coordinate $j$ conditioned on $z_{-j}$, letting $p_+ = \Pr[\bar{z}_j = +1 \mid z_j = +1, z_{-j}]$ and $p_- = \Pr[\bar{z}_j = +1 \mid z_j = -1, z_{-j}]$, we have $p_+ \le e^{\varepsilon'} p_- + \delta'$ and $1 - p_- \le e^{\varepsilon'}(1 - p_+) + \delta'$. Adding gives
$$\Pr[\bar{z}_j = z_j \mid z_{-j}] = \frac{p_+ + 1 - p_-}{2} \le \frac{e^{\varepsilon'} + \delta'}{1 + e^{\varepsilon'}} \le \frac{\sqrt{2} + 0.025}{1 + \sqrt{2}} < 0.597 < 0.788,$$
a contradiction.

**Step 3: Parameter Optimization Across $p$.**
Therefore $\eta > \frac{\sqrt{d'}}{16}$, i.e., for **all** admissible $(b, m)$ with $b \le \lfloor d/4 \rfloor$ and $b m \le \lfloor \frac{\ln 2}{2\varepsilon} \rfloor$ (noting $d' = \lfloor d/(2b) \rfloor = \Theta(d/b)$):
$$\Delta = \Omega\!\left(|2^p - 2| \cdot b^{1/2} m^p \sqrt{d}\right).$$
- **Parts 1 & 2 ($p = 0$ and $0 < p < 1/2$):** $b^{1/2 - p}$ increases with $b$, so set $m = 1, b = \min(\lfloor d/4 \rfloor, \lfloor \frac{\ln 2}{2\varepsilon} \rfloor)$, giving $\Delta = \Omega\bigl((2 - 2^p)\min(d, \sqrt{d/\varepsilon})\bigr)$.
- **Part 2 ($p = 1/2$):** Any admissible $(b, m)$ with $b m = \Theta(1/\varepsilon)$ gives $\Delta = \Omega((2 - \sqrt{2})\sqrt{d/\varepsilon})$.
- **Parts 2 & 3 ($p > 1/2, p \neq 1$):** $b^{1/2 - p}$ decreases with $b$, so set $b = 1, m = \lfloor \frac{\ln 2}{2\varepsilon} \rfloor$, giving $\Delta = \Omega(|2^p - 2| \sqrt{d} / \varepsilon^p)$.
- **Part 4 ($\|f\|_p$ for $1 < p < 2$):** On $\sigma_1(\tilde{x}) \circ \sigma_2(\tilde{y})$, each pair $(B_j, B'_j)$ contributes at most $b (2m)^p$, so $F_p \le d' b (2m)^p \le \frac{d}{2}(2m)^p < d(2m)^p$ and $\|f\|_p \le 2 m d^{1/p}$. An additive error $\Delta_{\ell_p}$ on $\|f\|_p$ implies an additive error $\Delta_{F_p} \le p (2m d^{1/p} + \Delta_{\ell_p})^{p-1} \Delta_{\ell_p}$ on $F_p$. Since $\Delta_{F_p} = \Omega((2^p - 2) m^p \sqrt{d})$, we obtain $\Delta_{\ell_p} = \Omega\bigl(\frac{2^p - 2}{p} m d^{1/p - 1/2}\bigr) = \Omega\bigl(\frac{2^p - 2}{p} \frac{d^{1/p - 1/2}}{\varepsilon}\bigr)$. $\blacksquare$

### Proposition 4.2 (Baseline Output-DP Lower Bound for $\|f\|_p$, $p \ge 2$ — Not a Pan-Privacy Separation)
For any $p \ge 2$ (including $p = \infty$), any **standard** $(\varepsilon, \delta)$-DP algorithm (and hence any 1-intrusion pan-private algorithm) estimating $\|f\|_p$ over $[d]$ ($d \ge 2$) to additive error $\Delta$ with failure probability $\beta \in (0, 1/4)$ satisfies
$$\Delta = \Omega\!\left((2 - 2^{1/p}) \cdot \frac{\min\{\log(1/\beta), \, \log(\varepsilon/\delta)\}}{\varepsilon}\right).$$

**Proof.** Fix distinct $i, j \in [d]$, set $m = \lceil \frac{2\Delta + 1}{2 - 2^{1/p}} \rceil$ and $\tau = \frac{2 + 2^{1/p}}{2} m$, and compare the equal-length streams $\sigma = i^m \circ i^m = i^{2m}$ (with $\|f\|_p = 2m$) and $\sigma' = j^m \circ i^m$ (with $\|f\|_p = 2^{1/p} m$), which differ in $m$ substitutions. Since $2m - \Delta > \tau > 2^{1/p} m + \Delta$, accuracy gives $\Pr[\mathcal{A}(\sigma) \ge \tau] \ge 1 - \beta$ and $\Pr[\mathcal{A}(\sigma') \ge \tau] \le \beta$. By $m$-step $(\varepsilon, \delta)$-group privacy on the output event $\{Y \ge \tau\}$,
$$1 - \beta \le e^{m\varepsilon} \beta + \frac{e^{m\varepsilon} - 1}{e^\varepsilon - 1} \delta \implies e^{m\varepsilon}\left(\beta + \frac{\delta}{\varepsilon}\right) \ge 1 - \beta \implies m = \Omega\!\left(\frac{\min\{\log(1/\beta), \, \log(\varepsilon/\delta)\}}{\varepsilon}\right),$$
giving the claimed bound. $\blacksquare$

**Remark (Why Proposition 4.2 Does Not Separate Pan-Privacy from Standard DP).** Because the proof uses only the final output event $\{Y \ge \tau\}$ (and never inspects an internal state $M_t$), Proposition 4.2 applies identically to standard $(\varepsilon, \delta)$-DP. At equal failure probability $\beta$, standard DP's Laplace mechanism already incurs error $\Theta(\log(1/\beta)/\varepsilon)$ (and $\Theta(\log d / \varepsilon)$ when $\beta \le 1/d$), so there is no gap between the two models here. (We also note that initializing a Count-Min table with $\mathrm{Lap}(1/\varepsilon)$ noise *without* fresh output noise is **not** 1-intrusion pure pan-private under Definition 1.2, since an adversary who knows the prefix reads the noise off $M_t$, rendering $Y$ deterministic in the suffix; fresh output noise as in Dwork et al., ICS 2010, is necessary.) Whether 1-intrusion pan-privacy exhibits a super-constant separation from standard DP for $\|f\|_p$ with $p \ge 2$ remains an open problem.

---

## 5. Pan-Private Quantiles Reduction, Boyer–Moore Majority, & Open Problem (Theorem 5)

### Theorem 5A (1-Intrusion Pan-Private Median $\to$ All-Thresholds Sanitizer Reduction)
Suppose $\mathcal{A}$ is a 1-intrusion $(\varepsilon, \delta)$-pan-private streaming algorithm that estimates the median of a stream of length $2n$ over ordered domain $[U]$ to additive rank error $\Delta$ with failure probability $\beta$. Then, given the internal state $M_n(\sigma_1)$ after a prefix $\sigma_1 \in [U]^n$, post-processing $M_n(\sigma_1)$ answers any single threshold query $\mathrm{rank}_{\sigma_1}(q) = |\{i \in [n] : x_i \le q\}|$ ($q \in [U]$) to additive error $\Delta + \frac{1}{2}$ with failure probability at most $2 \beta \lceil \log_2(n+1) \rceil = O(\beta \log n)$, and answers all $U$ threshold queries simultaneously with probability $\ge 1 - \alpha$ whenever $\beta \le \frac{\alpha}{2 U \lceil \log_2(n+1) \rceil}$.

**Proof.** For $q = U$, $\mathrm{rank}_{\sigma_1}(U) = n$ is exact. Fix any $q \in \{1, \dots, U - 1\}$ and write $r^* = \mathrm{rank}_{\sigma_1}(q) \in \{0, \dots, n\}$. For any integer $k \in \{0, \dots, n\}$, let $\sigma_2(k)$ be the suffix consisting of $k$ copies of $U$ and $n - k$ copies of $1$. In $\sigma_1 \circ \sigma_2(k)$ (length $2n$), since $1 \le q < U$, the number of elements $\le q$ is exactly $(n - k) + r^*$. Consequently, any $\Delta$-additive-rank-error median $\hat{m}(k)$ of $\sigma_1 \circ \sigma_2(k)$ satisfies:
- if $k < r^* - \Delta$, then $(n - k) + r^* > n + \Delta$, so every $y > q$ has $|\{x < y\}| > n + \Delta$; hence $\hat{m}(k) \le q$;
- if $k > r^* + \Delta$, then $(n - k) + r^* < n - \Delta$, so every $y \le q$ has $|\{x \le y\}| < n - \Delta$; hence $\hat{m}(k) > q$.

From the fixed state $M_n(\sigma_1)$, run binary search initialized to $[lo, hi] = [0, n]$: while $hi - lo > 1$, set $mid = \lfloor (lo + hi)/2 \rfloor$, simulate $\hat{m}(mid) = \mathcal{A}_{\text{suffix}}(M_n(\sigma_1), \sigma_2(mid))$, set $lo \leftarrow mid$ if $\hat{m}(mid) \le q$ and $hi \leftarrow mid$ otherwise; output $\widehat{\mathrm{rank}}(q) = \frac{lo + hi}{2}$.

*Non-adaptive failure bound ($O(\beta \log n)$):* Consider the deterministic binary search tree induced on $[0, n]$ by $mid = \lfloor (lo + hi)/2 \rfloor$. Assume every queried $mid \notin [r^* - \Delta, r^* + \Delta]$ satisfies the accuracy property above. Any search step reaching a node $mid < r^* - \Delta$ can only have arrived via the exact left/right decisions of the unique root-to-leaf path toward $r^* - \Delta$ (taking a right branch from any $mid' \in [r^* - \Delta, r^* + \Delta]$ permanently sets $lo \ge r^* - \Delta$, precluding any future query $< r^* - \Delta$, while taking a left branch from $mid' \ge r^* - \Delta$ matches the path toward $r^* - \Delta$). Symmetrically, every reachable query $mid > r^* + \Delta$ lies on the unique root-to-leaf path toward $r^* + \Delta$. Thus all non-ambiguous thresholds that can *ever* be queried—under arbitrary behavior inside $[r^* - \Delta, r^* + \Delta]$—lie in a **fixed, non-adaptive** set $Q(r^*)$ of size $|Q(r^*)| \le 2 \lceil \log_2(n+1) \rceil$. By a union bound over the fixed streams $\{\sigma_1 \circ \sigma_2(k) : k \in Q(r^*)\}$, all queries in $Q(r^*)$ succeed simultaneously with probability $\ge 1 - 2 \beta \lceil \log_2(n+1) \rceil$. On this event, $lo \le r^* + \Delta$ and $hi \ge r^* - \Delta$ are invariants throughout the loop, and $hi - lo \le 1$ at termination implies $|\frac{lo + hi}{2} - r^*| \le \Delta + \frac{1}{2}$. A union bound over $q \in \{1, \dots, U-1\}$ gives simultaneous accuracy when $\beta \le \frac{\alpha}{2 U \lceil \log_2(n+1) \rceil}$. Because $M_n(\sigma_1)$ is $(\varepsilon, \delta)$-DP, this yields an $(\varepsilon, \delta)$-DP threshold sanitizer via post-processing. $\blacksquare$

*(Remark: Although this sanitizer inherits the central-DP threshold/CDF lower bounds $\Omega(\log U / \varepsilon)$ for pure DP and $\Omega(\log^* U / \varepsilon)$ for approximate DP of Bun–Nissim–Stemmer–Vadhan (FOCS 2015) and Alon–Livni–Malliaris–Moran (STOC 2019), those same lower bounds already hold for a single median/interior-point query under standard DP. Theorem 5A is thus a structural reduction from pan-private single-median to all-thresholds sanitization rather than a pan-privacy separation.)*

### Theorem 5B (1-Lipschitz Star-Graph Lemma for Boyer–Moore & Standard Streaming DP Majority)
Let $\mathrm{BM}(\sigma) = (c, v) \in ([d] \times \mathbb{Z}_{>0}) \cup \{\mathbf{0}\}$ be the state of Boyer–Moore Majority Vote (the $k = 1$ special case of Misra–Gries; cf. Chan–Li–Shi–Xu, 2012; Lebeda–Tětek, 2023), equipped with the star-graph tree metric $d_{\text{star}}((c_1, v_1), (c_2, v_2)) = |v_1 - v_2|$ if $c_1 = c_2$, and $v_1 + v_2$ otherwise.
1. Every single-item transition $s \mapsto \mathrm{update}(s, x)$ is **1-Lipschitz** in $d_{\text{star}}$.
2. Consequently, for all event-level adjacent streams $\sigma \sim_E \sigma'$, $d_{\text{star}}(\mathrm{BM}(\sigma), \mathrm{BM}(\sigma')) \le 2$ (under substitution) and $\le 1$ (under add/remove).
3. Using only $\lceil \log_2 d \rceil + \lceil \log_2(T+1) \rceil$ bits of memory:
   - **Approximate $(\varepsilon, \delta)$-DP:** Output $c$ if $v + \mathrm{Lap}(2/\varepsilon) \ge 2 + \frac{2\ln(1/\delta)}{\varepsilon}$, else $\perp$. Succeeds whenever $f_{i^*} \ge \frac{T}{2} + O(\frac{\log(1/\delta)}{\varepsilon})$ (**independent of $d$**).
   - **Pure $(\varepsilon, 0)$-DP:** Score $q(\sigma, i) = v \cdot \mathbf{1}[i = c]$ has global sensitivity $2$; the Exponential Mechanism outputs $c$ with probability $\frac{e^{\varepsilon v/4}}{e^{\varepsilon v/4} + d - 1}$ and uniform $i \neq c$ otherwise, succeeding whenever $f_{i^*} \ge \frac{T}{2} + O(\frac{\log d}{\varepsilon})$ (matching the $\Omega(\log d/\varepsilon)$ pure-DP packing lower bound).

**Proof.** For (1), check the two unit-distance edge types $d_{\text{star}}(u, w) = 1$:
- $u = (c, v), w = (c, v+1)$ ($v \ge 1$): pushing $x = c$ gives $(c, v+1), (c, v+2)$ (dist $1$); pushing $x \neq c$ gives $(c, v-1), (c, v)$ (dist $1$, identifying $(c, 0) = \mathbf{0}$).
- $u = \mathbf{0}, w = (c, 1)$: pushing $x = c$ gives $(c, 1), (c, 2)$ (dist $1$); pushing $x \neq c$ gives $(x, 1), \mathbf{0}$ (dist $1$).
For (2), at the single differing position $t$, $d_{\text{star}}(\mathrm{update}(s, x_t), \mathrm{update}(s, x'_t)) \le 2$ (substitution) or $d_{\text{star}}(\mathrm{update}(s, x_t), s) = 1$ (add/remove); induction by (1) preserves the bound to the end of the stream.
For (3), if $c(\sigma) = c(\sigma')$, then $|v(\sigma) - v(\sigma')| \le 2$, giving $(\varepsilon, 0)$-indistinguishability of $\tilde{v}$; if $c(\sigma) \neq c(\sigma')$, then $v(\sigma) + v(\sigma') \le 2$, so both $v(\sigma), v(\sigma') \le 2$, hence both output $\perp$ except with probability $\le \delta/2$. For pure DP, $|q(\sigma, i) - q(\sigma', i)| \le 2$ holds in both cases. $\blacksquare$

### Section 5.3 — Open Problem: Sublinear-Space 1-Intrusion Pan-Private Majority
Does there exist a 1-pass, 1-intrusion $(\varepsilon, \delta)$-pan-private streaming algorithm for event-level $0.8$-Majority over universe $[d]$ at $d$-independent stream length $T = \mathrm{poly}(\log(1/\delta))/\varepsilon$ using space $\mathrm{polylog}(d, T, 1/\delta)$ bits (as opposed to $\Omega(1/\delta)$ or $\mathrm{poly}(d)$)?

**Why Naive Monotone Count-Min + Candidate Set Fails (Documented Barrier):** A natural attempt maintains a Gaussian-initialized Count-Min table $C \in \mathbb{R}^{r \times w}$ and inserts $x_t$ into a candidate set $L_t$ whenever $\min_j C^{(t)}_{j, h_j(x_t)} \ge \tau$. This fails 1-intrusion pan-privacy for three distinct reasons (all verified as explicit regression tests in `verify.py`):
1. *Path-dependence:* Because items are tested only upon arrival while their cells keep growing via later hash collisions, $L_t \neq \{x \in \sigma_{1..t} : \min_j C^{(t)}_{j, h_j(x)} \ge \tau\}$ (e.g., $0.48T$ copies of $y$ followed by $0.52T$ distinct light items fails in $100\%$ of trials).
2. *State+output leakage without fresh output noise (Attack A):* Comparing $\sigma = y^n$ vs. $\sigma' = y^{n-1} u$ with intrusion at $t = n-1$, the joint event $E = \{\min_j(Z_{j, h_j(y)} + n - 1) < \tau \le \min_j(Z_{j, h_j(y)} + n) \wedge y \in L_n\}$ has $\Pr_{\sigma'}[E] = 0$ but $\Pr_\sigma[E] = \Phi((n-\tau)/s)^r - \Phi((n-1-\tau)/s)^r \approx 1.23 \times 10^{-2} \gg \delta = 10^{-4}$ (and ratio $> 7 \times 10^6$ at $\delta = 10^{-9}$).
3. *State-only leakage (Attack B):* Even with fresh output noise, comparing $\sigma = y^n u$ vs. $\sigma' = y^n u'$ with intrusion at $t = n + 1$, the indicator $\mathbf{1}[y \in L]$ depends on cell values *before* the last item while $C^{(n+1)}$ reveals them *after* it, causing a $\approx 10\times$ violation of $\delta = 10^{-4}$ from $M_{n+1}$ alone.

Resolving this open problem—for example, by rigorously decoupling heavy-item bucket-signature identification in a first phase from a dedicated match-counter in a second phase plus fresh output noise—is an attractive direction for future work.

---

## 6. Space–Accuracy–Privacy Frontier Summary

| Problem | Non-Private Space | Unbounded-Space DP Error | Bounded-Space $R$-Pass User-Level DP (Additive $\Delta$) | 1-Intrusion Pan-Private (Event-Level, Any Space) |
|---|---|---|---|---|
| **Binary Sum** | $O(\log T)$ ($0$ error) | $O(1/\varepsilon)$ | **LB (Thm 1, privacy-driven):** $R S + \log T = \Omega(\frac{T}{\varepsilon\Delta^2})$ <br> **UB (Thm 2, 1-pass pure):** $S = \widetilde{O}(\frac{T}{\varepsilon\Delta})$ | $O(1/\varepsilon)$ in $O(\log T)$ space (linear) |
| **Distinct Elements ($F_0$)** | $\Theta(\frac{1}{\alpha^2} + \log d)$ (GHD multi-pass $\Omega(\min\{T, \frac{T^2}{\Delta^2}\})$) | $O(1/\varepsilon)$ | Thm 1 gives $\Omega(\frac{T}{\varepsilon\Delta^2})$ *(dominated by non-private GHD whenever $T \ge 1/\varepsilon, \Delta \ge 1/(2\varepsilon)$)* | **LB:** $\Omega(\min(d, \sqrt{d/\varepsilon}))$ *(Balcer et al., SODA 2021; Thm 4.1 under $\delta \le \varepsilon/20$)*; **UB:** $O(\sqrt{d}/\varepsilon)$ *(Dwork et al., ICS 2010)* |
| **$F_p$ ($0 < p < 1$)** | $\Theta(\frac{1}{\alpha^2}\log d)$ (GHD multi-pass $\Omega(\min\{T, \frac{T^2}{\Delta^2}\})$) | $O(1/\varepsilon)$ | Thm 1 gives $\Omega(\frac{T}{\varepsilon\Delta^2})$ *(dominated by non-private GHD)* | **LB (Thm 4.2):** $\Omega\bigl((2-2^p)\sqrt{d}\cdot (1/\varepsilon)^{\max(1/2, p)}\bigr)$ *(UB open)* |
| **$\|f\|_p$ ($1 < p < 2$)** | $\Theta(\frac{1}{\alpha^2}\log d)$ ($O(\log T)$ for $|\mathcal{X}|=1$) | $O(1/\varepsilon)$ | **LB (Thm 1, privacy-driven for $|\mathcal{X}|=1$):** $R S + \log T = \Omega(\frac{T}{\varepsilon\Delta^2})$ <br> **UB ($|\mathcal{X}|=1$):** $\widetilde{O}(\frac{T}{\varepsilon\Delta})$ | **LB (Thm 4.4):** $\Omega\bigl(\frac{2^p - 2}{p}\frac{d^{1/p - 1/2}}{\varepsilon}\bigr)$ *(polynomial separation; UB open)* |
| **$F_p$ ($p > 2$)** | 1-pass: $\widetilde{\Theta}(d^{1-2/p}/\alpha^2)$; 2-pass: $\widetilde{O}(d^{1-2/p}/\alpha^{4/p})$ *(Woodruff–Zhou, ICALP 2021)* | $O_p(m^{p-1}/\varepsilon)$ (max freq $\le 2m$) | **LB (Thm 1 on $\|f\|_p$, $|\mathcal{X}|=1$):** $R S + \log T = \Omega(\frac{T}{\varepsilon\Delta^2})$ | **LB (Thm 4.3, max freq $\le 2m$):** $\Omega\bigl((2^p - 2) m^p \sqrt{d}\bigr)$ *($\Omega(\sqrt{d})$ separation)* |
| **$\|f\|_p$ ($p \ge 2, \infty$)** | 1-pass: $\widetilde{\Theta}(d^{1-2/p}/\alpha^2)$; 2-pass: $\widetilde{O}(d^{1-2/p}/\alpha^{4/p})$ | $O(\frac{\log(1/\beta)}{\varepsilon})$ | **LB (Thm 1, $|\mathcal{X}|=1$):** $R S + \log T = \Omega(\frac{T}{\varepsilon\Delta^2})$ | Baseline output-DP LB $\Omega((2-2^{1/p})\frac{\min(\log(1/\beta), \log(\varepsilon/\delta))}{\varepsilon})$ *(no separation; pan-private separation open)* |
| **Heavy Hitters / Majority** | $O(\frac{1}{\phi}\log(dT))$ ($O(\log T)$ for $|\mathcal{X}|=1$) | Approx: $O(\frac{\log(1/\delta)}{\varepsilon})$; Pure: $O(\frac{\log d}{\varepsilon})$ | **LB (Thm 1, privacy-driven):** $R S + \log T = \Omega(\frac{T}{\varepsilon\Delta^2})$ <br> **UB (Thm 2, 1-item):** $\widetilde{O}(\frac{T}{\varepsilon\Delta})$ | Standard streaming DP via Thm 5B in $\lceil\log_2 d\rceil + \lceil\log_2(T+1)\rceil$ bits; sublinear-space pan-private Majority at $d$-independent $T$ **open (§5.3)** |
| **Median / Quantiles** | $O(\frac{1}{\alpha}\log\log\frac{1}{\alpha}\log U)$ ($O(\log T)$ on $\{0,1\}$) | Pure: $\Theta(\frac{\log U}{\varepsilon})$; Approx: $\widetilde{\Theta}(\frac{\log^* U}{\varepsilon})$ | **LB (Thm 1, privacy-driven on $\{0,1\}$):** $R S + \log T = \Omega(\frac{T}{\varepsilon\Delta^2})$ <br> **UB (Thm 2, binary):** $\widetilde{O}(\frac{T}{\varepsilon\Delta})$ | Reduces to all-$U$ threshold sanitizer with $O(\beta \log n)$ failure (Thm 5A; no separation) |

---

## 7. Audit Summary & Open Bottlenecks

1. **Unconditionality & Arbitrary Streaming Algorithms:**
   - Theorem 1 relies solely on Gronemeier (STACS 2009) and Jayram (APPROX-RANDOM 2009)'s unconditional multi-party information-complexity bound for $\text{DISJ}_{M, L'}$ and elementary group privacy (Lemma 1.1). No cryptographic assumptions, linear-sketch restrictions, or random-oracle assumptions.
   - Theorem 4 relies solely on Paley–Zygmund (Lemma 4.1), Hoeffding, Markov bad-row control, and single-bit DP indistinguishability, with fixed-length twin-block prefixes satisfying Definition 1.2 exactly.
2. **Genuine Role of Privacy:**
   - In Theorem 1, Binary Sum, 1-item Heavy Hitters, $\|f\|_p$ ($p \ge 1, |\mathcal{X}|=1$), and Binary Median all have $O(\log T)$-bit exact 1-pass non-private algorithms—the $\Omega(T / (R \varepsilon \Delta^2))$ lower bound is 100% caused by privacy. (By contrast, for $F_0$ and $F_p$ with $0 < p < 1$, non-private Gap-Hamming bounds dominate.)
   - In Theorem 4, standard event-level DP achieves $O(1/\varepsilon)$ (or $O_p(m^{p-1}/\varepsilon)$ for bounded-frequency $F_p$, $p > 1$)—the $\Omega(\sqrt{d})$ and $\Omega(d^{1/p - 1/2})$ lower bounds are 100% caused by 1-intrusion pan-privacy.
3. **Remaining Open Bottlenecks:**
   - **Bottleneck A (User-Level Streaming Space Gap):** Closing $\Omega(T/(R\varepsilon\Delta^2))$ vs. $\widetilde{O}(T/(\varepsilon\Delta))$ for user-level streaming DP (requires bypassing the Theorem 3 heavy-user reduction barrier via privacy-aware interactive information complexity or off-promise reductions).
   - **Bottleneck B (Pan-Private Upper Bounds & $\|f\|_p$, $p \ge 2$):** Closing the $\sqrt{1/\varepsilon}$ gap for pan-private $F_0$ ($\Omega(\sqrt{d/\varepsilon})$ vs. $O(\sqrt{d}/\varepsilon)$), finding matching pan-private streaming upper bounds for $F_p$ ($0 < p < 1$) and $\|f\|_p$ ($1 < p < 2$), and determining whether pan-privacy separates from standard DP for $\|f\|_p$ ($p \ge 2$).
   - **Bottleneck C (Pure Space Separation & Pan-Private Majority):** Determining whether 1-intrusion pan-private Majority at $d$-independent $T = \mathrm{poly}(\log(1/\delta))/\varepsilon$ admits $\mathrm{polylog}(d, T, 1/\delta)$ space (§5.3), and more broadly proving an unconditional *pure space* separation between 1-intrusion pan-privacy and standard streaming DP at an accuracy level achievable by both models.

---

## 8. Empirical Verification & Regression Suite (`verify.py`)

All five verification and regression suites in [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-09/verify.py) (pure Python stdlib, zero external dependencies) pass:

1. **Test 1 (Exhaustive Boyer–Moore 1-Lipschitz check, Theorem 5B):** Checked all $73{,}728$ adjacent stream pairs ($T = 6, d = 4$). Confirmed $\max d_{\text{star}} = 2$ (substitution), $\max d_{\text{star}} = 1$ (add/remove), and $\max$ sensitivity of $q(\sigma, i) = v \cdot \mathbf{1}[i=c]$ equals $2$.
2. **Test 2 (Bucket-Capping exact parameters & Binary Median, Theorem 2):** Verified worst-case sensitivity $\le C$ against $5{,}000$ adversarial injections by a single user; verified the **exact** Theorem 2 parameter formulas ($C, B, k$ with $8k \le C$ and $P = 2^{61}-1 \gg 6 T^2$) on both Binary Sum ($0/25$ overflows, $0/25$ errors $> \Delta$) and the two-array $\varepsilon/2$-DP Binary Median ($0/25$ overflows, $25/25$ valid $\Delta$-rank-error outputs); verified empirical $B \cdot \text{Err}/T$ scaling.
3. **Test 3 ($\text{DISJ}_{M, L'}$ constants, grid, & 5 concrete value-stream reductions, Theorem 1):** Verified min $P_{\text{YES}}(E) = 0.6221 \ge 0.618$, exact 9-fold repetition errors ($\text{YES} = 0.0806 < 0.081$, $\text{NO} = 0.0083 < 0.009$), full parameter grid across $72$ $(T, \varepsilon, \Delta)$ configs for both Binary Sum and Binary Median, and true value-stream computations of Binary Sum, $F_0$, $F_p$ ($0 < p < 1$), $\|f\|_p$ ($p \ge 1$), 1-item Heavy Hitters, and Binary Median (including the $W = 0$ edge case and non-integer $\Delta = 50.5$).
4. **Test 4 (Twin-Block Bilinear $F_p$ Identity, Exhaustive Lemma 4.1, & Exact $m_q = 400 d'$ Decoder, Theorem 4):** Verified fixed twin-block prefix length $t_0 = b m d'$ and exact substitution distance $b m$; verified the Twin-Block Bilinear $F_p$ Identity and Symmetrized Differencing to $< 10^{-9}$ for $p \in [0, 4]$; exhaustively verified Lemma 4.1 at exact $m_q = 400 d'$ ($d' = 6$, all $728$ nonzero $u \in \{-2, 0, +2\}^{d'}$, min good row fraction $0.3550 \ge 0.10$); confirmed exact robust decoding at $d' = 8, m_q = 400 d' = 3200$ under $4\%$ adversarial row corruption recovers $100\%$ of bits (violating the single-bit DP cap $0.596$).
5. **Test 5 (Regression Tests for Naive Monotone Count-Min & Theorem 5A Binary Search):** Reproduced the three counterexamples documented in Section 5.3—path-independence failure ($10/10$ runs on $0.48T$ heavy + $0.52T$ light streams), Attack A exact state+output privacy violations ($1.23 \times 10^{-2}$ at $\delta = 10^{-4}$ up to $7.13 \times 10^6 \delta$ at $\delta = 10^{-9}$), and Attack B state-only leakage ($1.05 \times 10^{-3} > 10\delta$ at $\delta = 10^{-4}$)—and exhaustively verified via DFS that Theorem 5A's binary search visits at most $2 \lceil \log_2(n+1) \rceil$ non-ambiguous queries and always achieves error $\le \Delta + \frac{1}{2}$.

---

## References

- **Alon, Livni, Malliaris, Moran (STOC 2019):** *Private PAC Learning Implies Finite Littlestone Dimension.*
- **Amin, Joseph, Mao (COLT 2020):** *Pan-Private Uniformity Testing* (arXiv:1911.01452).
- **Balcer, Cheu, Joseph, Mao (SODA 2021):** *Connecting Robust Shuffle Privacy and Pan-Privacy* (arXiv:2004.09481).
- **Bellare, Rompel (FOCS 1994):** *Randomness-Efficient Oblivious Sampling.*
- **Bun, Nissim, Stemmer, Vadhan (FOCS 2015):** *Differentially Private Release and Learning of Threshold Functions.*
- **Chakrabarti, Regev (STOC 2011 / SICOMP 2012):** *An Optimal Lower Bound on the Communication Complexity of Gap-Hamming-Distance.*
- **Chan, Li, Shi, Xu (2012):** *Differentially Private Continual Monitoring of Heavy Hitters from Distributed Streams.*
- **Cheu, Ullman (STOC 2021):** *The Limits of Pan Privacy and Shuffle Privacy for Learning and Estimation* (arXiv:2009.08000).
- **Dinur, Stemmer, Woodruff, Zhou (EUROCRYPT 2023):** *On Differential Privacy and Adaptive Data Analysis with Bounded Space* (arXiv:2302.05707).
- **Dwork, Naor, Pitassi, Rothblum, Yekhanin (ICS 2010):** *Pan-Private Streaming Algorithms.*
- **Epasto, Lyu, Manurangsi (ICML 2026):** *Unconditional Space Lower Bounds for User-Level Differentially Private Continual Release* (arXiv:2602.12209).
- **Gronemeier (STACS 2009):** *Asymptotically Optimal Lower Bounds on the NIH-Multi-Party Information Complexity of the AND-Function and Disjointness* (arXiv:0902.1609).
- **Jayram (APPROX-RANDOM 2009):** *Hellinger Strikes Back: A Note on the Multi-Party Information Complexity of AND.*
- **Lebeda, Tětek (2023):** *Better Differentially Private Approximate Histograms and Heavy Hitters using the Misra–Gries Sketch* (arXiv:2301.02457).
- **McGregor, Mironov, Pitassi, Reingold, Talwar, Vadhan (FOCS 2010):** *The Limits of Two-Party Differential Privacy.*
- **Mir, Muthukrishnan, Nikolov, Wright (PODS 2011):** *Pan-Private Algorithms via Statistics on Sketches* (arXiv:1009.1544).
- **Woodruff, Zhou (ICALP 2021):** *Separations for Estimating Large Frequency Moments on Data Streams* (arXiv:2105.03773).
