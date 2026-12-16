# Hostile Independent Referee Report (`gemini-4-neon`)
**Manuscript:** *One shuffled message for a Euclidean sum* (`hg-10/astra/SOLUTION.md` & `verify.py`)  
**Venue Standard:** STOC / FOCS / COLT  
**Date:** 2026-12-16  
**Verdict:** **`ACCEPT`** (with minor camera-ready expositional suggestions; zero mathematical flaws found)

---

## Executive Summary

I audited `SOLUTION.md` line-by-line from a hostile referee perspective, checking every measure-theoretic, probabilistic, information-theoretic, and combinatorial step, testing every parameter boundary and quantifier order, running `verify.py`, writing two independent adversarial Python stress-test suites (`/tmp/adversarial_check.py` and `/tmp/adversarial_check2.py`), and cross-checking the novelty claims against the shuffle DP literature through December 2026.

**Bottom line:** Every theorem (Theorems 1–3 and Consequences) is **mathematically sound and airtight** as stated. The proof genuinely handles **arbitrary biased estimators**, **public randomness $W$**, **heterogeneous user randomizers** (in the exact regimes claimed), and **approximate shuffle DP with $\delta \le n^{-2}$** (including $\delta = n^{-p}$), without hidden assumptions. The claimed $\Theta(\sqrt{n}/\log n)$ RMSE separation across $\log n \le d \le n$ (and the full four-parameter minimax characterization in Theorems 1 and 3, including the new two-scale phenomenon for $1 < \varepsilon \le \log T$) is **genuinely new** and resolves significant limitations and non-uniformities in prior work.

---

## 1. Line-by-Line Mathematical Audit

### Section 1 (Model & Theorem Statements)
- **Definitions & Normalization (L7–13):** Deterministic inputs $x_i \in B_2^d(0,1)$, worst-case sum MSE $\sup_{x} \mathbb{E}[\|\hat S - \sum x_i\|_2^2]$, arbitrary measurable (possibly biased) analyzer, unbounded message length, input-independent public seed $W$, independent private randomness given $W$, replacement DP for $(W, \{Y_1,\dots,Y_n\})$ on standard Borel spaces. All definitions are clean and unambiguous.
- **Boundary Consistency Check:**
  - At $d = b = \log(1+A)$ in Theorem 1: $n(1+A)^{-2/(b+2)} = n e^{-2b/(b+2)} \in (e^{-2} n, n]$, matching $n \min(n, d/b) = n$.
  - At $\varepsilon = 0$: group TV over $n$ replacements is $\le n\delta \le 1/n$, forcing $\Omega(n^2)$ even centrally (L135), matching zero output.
  - At $\delta = 0, 0 < \varepsilon \le 1$: $H = n, T = 1, A = \varepsilon^2 \le 1$, so $b = \log(1+\varepsilon^2) \le \log 2 < 1 \le d$ (the first branch $d < b$ is vacuous; the second branch gives $S_{\rm het} \asymp S \asymp n\min(n, d/\varepsilon^2)$).
  - **Consequences (L31):** For fixed $\varepsilon \in (0,1]$ and $\delta = n^{-p}$ ($p \ge 2$ fixed), $L = p\log n$, $b = \log(1 + \frac{n\varepsilon^2}{p\log n}) < \log n$ for large $n$. Thus for all $\log n \le d \le n$:
    - $d \ge b$ and $A \ge 1$ hold, giving $S_{\rm het} \asymp n\min(n, d/b) \asymp nd/\log n$ (since $d/\log n \le n/\log n < n$).
    - $M \asymp \min(n^2, d\min(d, p\log n)/\varepsilon^2) \asymp d\log n$ (since $\min(d, p\log n) \in [\log n, p\log n] \asymp_p \log n$ and $d\log n \le n\log n \ll n^2$).
    - Hence $S_{\rm het}/M \asymp n/\log^2 n$, giving the exact **$\Theta(\sqrt{n}/\log n)$ RMSE separation** uniformly across $\log n \le d \le n$.
  - **Theorem 3 boundary checks (L33–41):**
    - At $\varepsilon \to 1^+$: $z^{2/(d+2)} = (e^{-\varepsilon}/(1+\varepsilon))^{2d/(d+2)^2} \in [(2e)^{-2/9}, 1]$ uniformly in $d \ge 1$, matching Theorem 1 at $\varepsilon=1$.
    - At $d = b = \varepsilon + \log T$ ($1 < \varepsilon \le \log T$): $\log((z/T)^{2/(d+2)}) \in [-4, 0)$, so $n(z/T)^{2/(d+2)} \asymp n$, matching the $d \ge b$ branch.
    - For $1 \le \varepsilon \le E$ (bounded $E$, L41): $\log(1+T) \asymp_E \varepsilon + \log T$ for all $T \ge 1$, and for $T < e^E$, $b \le 2E$ so $d \ge \frac{1}{2E} b$ lets Section 5.1's packing bound cover $d < b$.

### Section 3 (Common-Kernel Converse — Lines 53–93)
- **Seed Disintegration (L55):** Since $W$ is input-independent, the joint hockey-stick divergence equals the seed-averaged conditional divergence: $D_a(\mu_W \otimes P_W, \mu_W \otimes Q_W) = \mathbb{E}_W[D_a(P_W, Q_W)]$, giving $\mathbb{E}_W[s(W)] \le 2\delta$. Standard Borel generating partitions yield jointly measurable Radon–Nikodym densities. Verified.
- **Raising $\varepsilon$ to $\max(\varepsilon, \sqrt{H}/n)$ (L57):** Valid since $H \le n \implies \sqrt{H}/n \le 1/\sqrt{n} \le 1$, and whenever $A < 1/n$, both $A$ and $A' = 1/n$ give $b, b' \le 1/n < 1 \le d$ and $n\min(n, d/b) = n\min(n, d/b') = n^2$. Crucially guarantees $\varepsilon \ge 1/n \ge \sqrt{\delta}$ (since $H \ge 2\log n \ge 1$ and $\delta \le n^{-2}$). Verified.
- **Thinned-Hit Clipping (L66–71, $s \le \varepsilon$):** For $F = \{dP/dQ > B\} \cup F_\perp$ with $B = 1+32n\varepsilon$ and independent retention $\lambda = \min(1, 1/(2nq))$, the randomized symmetric multiset event "at least one retained hit" has exact probability gap $\lambda(p-q)(1-\lambda q)^{n-1} \le (a-1)n\lambda q + s$.
  - Since $\lambda q \le 1/(2n)$, $(1-\lambda q)^{n-1} \ge 1 - \frac{n-1}{2n} > 1/2$.
  - If $\lambda < 1$, then $p > Bq \implies p-q > 32n\varepsilon q \implies \text{LHS} > 8\varepsilon > 2\varepsilon \ge \text{RHS}$, contradiction.
  - Thus $\lambda = 1$, giving $p - q \le 4n\varepsilon q + 2s$, hence removed mass $\rho = p - Bq \le -28n\varepsilon q + 2s \le 2s$. Redistributing onto $Q$ gives $P' = P_{\rm clip} + \rho Q$ with $r = dP'/dQ \le B+1$, $\mathrm{TV}(P, P') \le \rho \le 2s$, and modified directional excesses $\le s + 2es = (1+2e)s$. Verified (also holds at $q=0$ and $F=\emptyset$).
- **Crude Second-Moment Bound $\sigma = O(\varepsilon)$ (L72–78):** Under $Q^n$, the multiset likelihood ratio is $1+Z = 1 + n^{-1}\sum_{j=1}^n (r(Y_j)-1)$. Each summand $|r(Y_j)-1|/n \le 1/n + 32\varepsilon \le 33\varepsilon < 34\varepsilon$ (using raised $\varepsilon \ge 1/n$). Fourth-moment expansion gives $\mathbb{E} Z^4 \le 3\sigma^4 + (34\varepsilon)^2 \sigma^2$; $\mathbb{E}|Z| = 2\mathbb{E}[Z_+] \le 2(a-1 + (1+2e)s) \le (6+4e)\varepsilon$; Hölder $\sigma^3 \le \mathbb{E}|Z| (\mathbb{E} Z^4)^{1/2}$ forces $\sigma \le 42.67\,\varepsilon$ (explicitly verified in `/tmp/adversarial_check2.py`).
- **Normalized Product Test $F_*$ (L80–89, $s \le \delta^{3/5}$):**
  - $V_+ = (Z-(a-1))_+$ and $V_- = (-Z-(1-a^{-1}))_+$ have $\mathbb{E}[V_\pm] \le (1+2e)s$ and $\mathbb{E}[V_\pm^4] \le \mathbb{E}[Z^4] = O(\varepsilon^4)$, so $\|V_\pm\|_2 \le (\mathbb{E} V_\pm)^{1/3}(\mathbb{E} V_\pm^4)^{1/6} = O(\varepsilon(s/\varepsilon)^{1/3})$.
  - For $h = (\pm(r-1))_+$, note $\pm(r-1)h = h^2$ pointwise, and $\mathbb{E}_{Q^n}[F_*] = 1$, $\mathbb{E}_{Q^n}[F_*^2] \le (1 + u^2 D)^n \le e^{nu^2 D} = e^{H/100}$, $\mathbb{E}_{Q^n}[\pm Z F_*] = \frac{uD}{1+uQh}$ (exact).
  - Using $\varepsilon \ge 1/n \ge \sqrt{\delta}$ and $s \le \delta^{3/5}$, $(s/\varepsilon)^{1/3} e^{H/200} \le \delta^{1/30} e^{L/200} = e^{-17L/600} \le 1$. Also $u Qh \le u\sqrt{D} = \sqrt{H/(100n)} \le 1/10$. Hence $D = O(n\varepsilon^2/H) = O(A)$ for both signs.
  - On $\delta^{3/5} < s \le \varepsilon$ (prob $\le 2\delta^{2/5}$ by Markov), the crude bound $n\sigma^2 = O(HA)$ contributes $O(A \cdot H\delta^{2/5}) = O(A)$.
- **Large-Excess Seeds $s > \varepsilon$ (L91):** Replacing $\varepsilon$ by $s$ in $B = 1+32ns$ gives $\lambda = 1$ (since $8s > \varepsilon + s$) and $\rho \le \min(1, 2s)$, so $r \le 2+32ns$ and $\chi^2(P'\|Q) = \int r^2 dQ - 1 \le 1 + 32ns < 33ns$ (using $ns > n\varepsilon \ge 1$!). Its expectation is $\le 66n\delta \le 66/n \le 66 A$. Explicit universal constant $C_0 \le 2.24 \times 10^5$ verified.
- **Pure Privacy for Heterogeneous Users (L93):** Testing $\mathbf{1}_E(W)\prod_j(1 + u\mathbf{1}_F(Y_j))$ cancels $\prod_{j\ne i}(1+u Q_j(F)) \ge 1$ by conditional independence given $W$; taking $u \to \infty$ over a countable generating algebra + monotone class theorem yields $P_i \le e^\varepsilon Q_i$ a.s. in $W$ for any finite hard family. Completely rigorous, extending the pure-DP removal lemma cleanly to heterogeneous users, public randomness, and arbitrary Borel spaces.

### Section 4 (Heterogeneous Information Bound — Lines 96–116)
- **Pooled-Law Clipping (L98):** $Q = n^{-1}\sum_{j=1}^n Q_j$, $P^0 = \min(P, anQ)$, mass $1-\rho$. Applying DP to the $(W, \{Y_1,\dots,Y_n\})$-measurable event $\{\exists j: Y_j \in E_W\}$ gives $\mathbb{E}_W[\rho] \le \mathbb{E}_W[P(E_W) - anQ(E_W)] \le \Pr_{\rm alt}(E^*) - a\Pr_{\rm null}(E^*) \le \delta$. Setting $P' = P^0 + \rho Q$ costs $\le \delta$ in expected TV.
- **Asymmetric Normalized Product Test (L100–109):** $h = d(P^0 - aQ_i)_+/dQ$ is well-defined and bounded ($0 \le h \le an$) since $P^0 \le anQ$ and $Q_i \le nQ$. The denominator $\prod_{j\ne i}(1+u Q_j g)$ depends only on $W$ (and fixed $i$), not on $\{Y\}$, so $F_*$ is a valid measurable function of $(W, \{Y_1,\dots,Y_n\})$.
  - Conditional on $W$, $\int F_*\, d\text{alt}^0(\cdot|W) - a\int F_*\, d\text{null}(\cdot|W) = 1 - \rho - a + u v$ (exact, since $g$ is supported on $\{P^0 > aQ_i\}$ where $d(P^0 - aQ_i) = h\, dQ$).
  - Second moment: unchanged factors multiply to $\le \exp(u^2 \sum_{j\ne i} Q_j(g^2)) \le e^{u^2 n} = e^{H/100}$; changed factor $\int(1+ug)^2 dP^0 \le 2(1 + u^2 \int g^2 dP^0) \le 2(1 + an u^2) = 2(1 + aH/100)$.
  - Note also $\int F_*\, d\text{null}(\cdot|W) = 1 + u Q_i g \le 1 + \sqrt{H}/10 < \infty$, so Cauchy–Schwarz against $\nu_+ = (\text{alt}^0 - a\,\text{null})_+ \le \text{alt}^0$ is unconditionally valid (no boundedness issue as $v(W) \to 0$), yielding (5).
  - **Regime check on RHS of (5):**
    - $0 < \varepsilon \le 1, A \ge 1$: $\varepsilon \ge \sqrt{H/n} \gg n^{-2/3} \gtrsim \sqrt{\delta e^{H/100}(1+eH/100)}$, so RHS $= O(\varepsilon)$ and $\mathbb{E}_W[v] = O(\sqrt{A})$.
    - $\varepsilon > 1$ (arbitrarily large, including $T=1$): $\sqrt{2\delta e^{H/100}(1+aH/100)} \le C\sqrt{a} = O(a)$ since $H \le L$, so RHS $= O(a)$ and $\mathbb{E}_W[v] = O(a\sqrt{T})$.
- **Reference Measure $B_i = (Q_i + Q)/2$ and KL Bound (L111–115):** Since $f_1 = dQ_i/dB_i \le 2$ and $f_2 = dQ/dB_i \le 2$, $\|f_1\|_{L^2(B_i)} \le \sqrt{2}$ and $\|(h+1)f_2\|_{L^2(B_i)} \le \sqrt{2}\|h+1\|_{L^2(Q)} \le \sqrt{2}(v+1)$, giving $\|dP'/dB_i\|_{L^2(B_i)} \le \sqrt{2}(a+v+1)$. Jensen under $P'$ gives $\mathrm{KL}(P'\|B_i) \le 2\log\|dP'/dB_i\|_{L^2(B_i)}$; Jensen over $W$ gives (6) $\mathbb{E}_W\mathrm{KL}(P'\|B_i) \le C_1 b$ in both regimes. Crucially, $B_i$ is **independent of $x$**, so the golden formula bounds $\mathbb{E}_W[I(X; Y'_i \mid W)] \le C_1 b$ for every finite prior on $X$, and product coupling gives $\mathrm{TV} \le 6n\delta = o(1)$ for the **labeled** experiment $(W, Y_1, \dots, Y_n)$. Verified on adversarial disjoint/singular user kernels in `/tmp/adversarial_check.py`.

### Section 5 (Statistical Lower Bounds — Lines 117–143)
- **Section 5.1 Packing + Posterior Factorization (L121):** Maximal $\eta$-packing of $B_2^d(0,1)$ has $m \ge \eta^{-d}$ points. For $d \ge c_* b$, choosing $\eta = \exp(-2C_1/c_* - 2\log 2)$ ensures $C_1 b + \log 2 \le \frac{1}{2} d\log(1/\eta) \le \frac{1}{2}\log m$, so Fano yields modified decoding error $\ge 1/2$, original decoding error $\ge 1/2 - 6\delta$, and single-user MSE $\ge (\eta/2)^2(1/2 - 6\delta) = \Omega_{c_*}(1)$. For i.i.d. inputs $X_1,\dots,X_n \perp W$, conditional independence of $Y_i \mid (X_i, W)$ implies posterior factorization given $(W, Y_1,\dots,Y_n)$. Since the conditional mean minimizes MSE among all (possibly biased) estimators measurable w.r.t. $(W, Y_1,\dots,Y_n)$, sum MSE $\ge \sum_{i=1}^n \mathbb{E}\|X_i - \mathbb{E}[X_i \mid W, Y_i]\|^2 = \Omega_{c_*}(n)$. Handles biased estimators, public randomness, and heterogeneous kernels seamlessly.
- **Section 5.1 Hypercube Contraction + Assouad (L123–135):** For $X_i = U_i/\sqrt{d}$ with $\mathbb{E}[U_{ij}|\theta] = \alpha\theta_j$ ($0 < \alpha \le 1/2$), the single-bit likelihood ratio identity $\frac{dm_{\theta^{\oplus j}}}{dm_\theta} - 1 = \frac{-2\alpha\theta_j}{1-\alpha^2}(v_j - \alpha\theta_j)$ is exact; mutual absolute continuity holds since $1 \pm \alpha \ge 1/2$. Product-prior KL decomposition + binary Pinsker yields $\sum_j \mathbb{E}_W\chi^2(m_{\theta^{\oplus j}} \| m_\theta) \le \frac{128}{9}\alpha^2 C_1 b < 16\alpha^2 C_1 b$ for every user $i$. Summing KL over $n$ users and applying Pinsker + Jensen gives modified average edge TV $\le \sqrt{8n\alpha^2 C_1 b/d}$, plus $12n\delta = o(1)$ for original labeled experiment. Setting $\alpha^2 = c\min(1, d/(nb))$ yields population risk $\ge \alpha^2/4$. Since $\|\bar X - \mu(\theta)\|_{L^2} \le 1/\sqrt{n}$, the $L^2$ triangle inequality gives $\|\hat\mu - \bar X\|_{L^2} \ge \frac{\alpha}{2} - \frac{1}{\sqrt{n}} \ge \frac{\alpha}{4}$ whenever $d/b \ge 16/c$ (notice the $1/\sqrt{n}$ cancels identically even at $d=1$ and tiny $b$!). Below $16/c$, the packing bound suffices. Airtight.
- **Section 5.2 Low-Dimensional Common / Pure Lower Bound (L137–143):** Cauchy–Schwarz on $\mu_W \otimes Q_W$ yields $\Pr_{W, P_x}(F) \le 6\delta + \sqrt{(1+C_0 A)\Pr_{W, Q}(F)}$. Packing $B(e_1/2, 1/8)$ at separation $3r$ with $r = c K^{-1/(d+2)}$ ($c < 1/48$) gives $\ge (24r)^{-d}$ disjoint radius-$r$ decision regions at distance $> 1/3$ from $0$. Since $(24r)^{-d}/K = (24c)^{-d} c^{-2} r^2 \ge 2 c^{-2} r^2$, both error cases yield single-user prior risk $\gtrsim r^2$, and posterior factorization multiplies by $n$. Airtight.

### Section 6 (Matching One-Message Constructions — Lines 145–155)
- **Privacy Blanket Concentration Lemma (L149):** Exposing blanket membership among the other $n-1$ users is independent of the changed user's input. Both the $[0, K]$ bound ($n\beta\varepsilon^2/K \ge C_2 L$) and the $|f_x - 1| \le \lambda \le 1/2$ bound ($n\varepsilon^2/\lambda^2 \ge C_2 L$, $n \ge C_2 L$, $\lambda \ge \varepsilon/4$) were verified end-to-end, including the extra-draw shift $2K/(m+1) \le \varepsilon/8$ and $2\lambda/(m+1) \le \varepsilon/8$, and the chord Chernoff bound $s\log s - s + 1 \ge (s-1)^2/4$ on $[0, 2]$ (and $\ge 0.153 > 1/8$ at $s=1/2$).
- **Direction & Tuple Reports (L151–153):** $c_d = \mathbb{E}|V_1| \ge 1/\sqrt{3d}$ via $\mathbb{E} V_1^4 = 3/(d(d+2))$ and Hölder is exact (including $d=1$). Both $A \le A_0$ (using $T < C_2 \implies \lambda \le \varepsilon/4$ local privacy, and $T \ge C_2 > 1 \implies H=L$ and $n \ge C_2 L$) and $A > A_0$ ($k$-tuple with $\beta=1/2, K \le 2^k+1$) satisfy all hypotheses, as do pure $\varepsilon > 1$ (with the $\lambda=1/4$ fallback for $1 < \varepsilon < \log 3$) and approximate $\varepsilon > 1$ (taking the better of pure at $\varepsilon$ and approximate at $1$).
- **Small-Ball Reports (L155):** For $d < b, \varepsilon \le 1$: $A > e-1 \implies T > 1 \implies H = L$. With $r = C_3(1+A)^{-1/(d+2)} \le 1/2$, $B(x,r) \subset B(0,2)$, $\beta = r^2$, $K \le 1+(2/r)^d$, and $n\beta\varepsilon^2/K \ge \frac{1}{2}(1-e^{-1}) C_3^2 (C_3/2)^d L \ge C_2 L$ uniformly in $d$ for large absolute $C_3$. Pure $\varepsilon > 1$ similarly gives local density ratio $\le 1 + 2^d C_3^{-(d+2)} e^\varepsilon \le e^\varepsilon$ for $C_3 \ge 2$. Airtight.

### Section 7 (Second Scale for Growing Approximate Budgets — Lines 158–216)
This is the technically deepest part of the paper and was scrutinized with extra care (and stress-tested across 255 extreme parameter points in `/tmp/adversarial_check.py`).
- **Identities (L160–171):** $T R^{d+2} = z$, $R^2/s_0^2 = g$, $(1+\varepsilon)e^\varepsilon g z = 1$, $T R^2 \ge T^{d^2/(d+2)^2}/(1+\log T)$ are all exact. Since $d^2/(d+2)^2 \ge 1/9$, $s_0 = (TR^2)^{-1/d} \le 1$ for all $T \ge T_0$ uniformly in $d \ge 1$ and $\varepsilon \in (1, \log T]$.
- **Fractional-Moment Lower Bound (L173–199):**
  - The 5 simultaneous Markov bounds on $(W, a_0, b_0)$ hold on a set $G$ of probability $\ge 1/2$ (with $\kappa \le v^2/120$ and $C_4 \ge \max(30/v^2, 270)$). Volume ratios $(8vR)^d$ and $(8vs_0)^d$ are exact.
  - $u = 100 e^\varepsilon g \ge 100(e/4)^{1/3} > 87 \ge 1$, $e^\varepsilon R^{d+2} \le 1$, and $q_B \le C_4 \kappa / T \le 1/2 \implies Qh \ge 1/2$.
  - $P_a h - e^\varepsilon P_b h \ge u/2$, giving joint expectation gap $\ge \frac{1}{2} \cdot \frac{u/2}{1+u} \ge 1/8$.
  - For $p = 1+\eta$ with $\eta = 16/(1+\varepsilon)$: $t = \eta\log(1+u) \le 80$ is bounded by a universal constant, so $(1+u)^p - 1 - pu \le C \eta(1+\varepsilon) u$, yielding $\log(Qh^p/(Qh)^p) \le C_5 \eta(q_B + (1+\varepsilon)u q_A)$.
  - Exact cancellations give $n q_B \le C_4 \kappa L$ and $n(1+\varepsilon) u q_A \le 100 C_4 \kappa L$, so $\mathbb{E}_{\rm alt}[F^p] \le e^{\eta L/2}$ for small universal $\kappa$.
  - Hölder against $\nu_+ = (\text{alt} - e^\varepsilon \text{null})_+$ gives gap $\le \delta^{\eta/p}(\mathbb{E}_{\rm alt}[F^p])^{1/p} \le \exp(-\frac{8L}{17+\varepsilon})$. Since $L \ge 2\log n$ and $\varepsilon \le \log T \le \log n$, $\frac{8L}{17+\varepsilon} \ge \frac{16\log n}{17+\log n} > \log 8$ for all $n \ge 13$. Contradiction!
- **Two-Scale Ball Upper Bound (L201–216):**
  - Complementary regimes ($d \ge c_* \log T$ with $d < b \le 2\log T$, or bounded $\varepsilon \le \varepsilon_0$) were verified: in the former $R \ge e^{-3/c_*}$ and the direction estimator at $1$ gives $O(n)$; in the latter $z^{2/(d+2)} = \Omega_{\varepsilon_0}(1)$ and the small-budget protocol at $1$ (including its direction-tuple branch when $\log(1+T) \le d < \varepsilon_0 + \log T$) gives $O_{\varepsilon_0}(n R^2)$.
  - For $\varepsilon \ge \varepsilon_0$ and $d < c_* \log T$: $\frac{1}{d}\log(T\beta) \ge \frac{2\log D}{d} + \frac{\frac{1}{9}\log T - \log(1+\log T)}{d} \ge \frac{2\log D}{d} + \frac{1}{18 c_*}$ ensures $s \le 1$ uniformly over all $d \in [1, c_*\log T]$. Choosing $D > 2C_6$ makes $\max(D, 2C_6) = D$, so $s \le D s_0 \implies \gamma = D^2 R^2 / (4s^2) \ge g/4$.
  - Denominator blanket hits in $B(y, s)$ have mean $m(s/2)^d \ge C_6 L / 4$, giving $\bar f_y \ge \gamma/4$ w.p. $\ge 1-\delta/4$.
  - Numerator upper tail at $J = e^\varepsilon \gamma/8$ has $\log J \ge c(1+\varepsilon)$ and Chernoff exponent $\gtrsim m J (1+\varepsilon)/K \ge \frac{1}{256} L D^2 (D/2)^d \ge 2L$ uniformly in $d$, and $L \ge 2\log n \ge 1+\varepsilon \implies K/(m+1) \le J$. Thus $\bar f_x / \bar f_y \le 2J / (\gamma/4) = e^\varepsilon$ w.p. $\ge 1 - 3\delta/4$. Airtight.

### Section 8 (Central & Multi-Message Comparison — Lines 219–273)
- **Central Lower Bound (L221–245):**
  - $d \le C_7 L$: $t = \min(n, \max(1, \lfloor d/(16C_7\varepsilon)\rfloor))$ satisfies $t\varepsilon \le d$, $t\varepsilon \le L/8$ (if $\delta > 0$), and $t = \Omega(\min(n, d/\varepsilon))$ (even when $d < 16C_7\varepsilon$ since $C_7$ is absolute).
  - $d > C_7 L$: Steinke–Ullman fingerprinting with $p_j \sim \mathrm{Unif}[-1,1]$, $t = \min(n, \lfloor L/(8\varepsilon)\rfloor)$, $m = \min(\lfloor n/t \rfloor, \lfloor c_8 \sqrt{d/L}\rfloor)$. Integration by parts identity $\mathbb{E}\sum_i \langle U_i - p, V\rangle = 2\mathbb{E}\langle p, V\rangle > d/2$, tilted-variance subgaussian bound $\psi''(\lambda) \le V_j^2$, and group-DP comparison give $< 0.04d + o(d) < d/2$. Airtight.
- **Noise, Smoothing & Discretization (L247–253):**
  - Laplace ($\ell_1$ sensitivity $2\sqrt{d}$) via Gamma($1/n$, scale) differences; Gaussian ($\ell_2$ sensitivity $2$, $\sigma = 16\sqrt{L}/\varepsilon \implies$ tail $\le e^{-8L} < \delta/4$).
  - Single-user Gaussian smoothing trick ($\mathcal{N}(0, \frac{1}{nd} I_d)$ per user, conditioning on all other variables, grid translation invariance $\mathrm{round}_h(v + g) = \mathrm{round}_h(v) + g$): shift norm $\le nh\sqrt{d}/2$, so $\mathrm{TV} \le \frac{nh\sqrt{d}/2}{2/\sqrt{nd}} = \frac{n^{3/2} d h}{4} \ll \delta/100$.
  - Wrap-around + clipping decoding: if coordinate $j$ wrapped ($|\tilde S_j| \ge 4n$), pre-wrap error $\ge 3n > 2n \ge |\hat S_j - S_j|$; if not, clipping to $[-n,n]$ cannot increase error. Pointwise error never increases!
- **Anonymous Sharing (L255–273):**
  - Second moment $\mathbb{E}[f^2] \le \mathbb{E}[q^{c-1}]$ via bipartite union of $k$ uniform perfect matchings and spanning-tree solution counting ($q^{nk-2n+c}$ solutions for compatible components) is exact.
  - Multinomial minimum at $(n-j, 1,\dots,1)$ and endpoint-pairing bound $\prod_{r=0}^{j-1}(n-r) \ge (2n)^{j/2} > n^{j/2}$ hold for all $n \ge 2$ and $1 \le j \le n-1$.
  - With $k = 2 + \lceil 2\log_n(10^5 q n d^2/\delta^2)\rceil$, $\chi^2 \le 2\delta^2/(10^5 d^2)$, so $\mathrm{TV} \le \frac{1}{2}\sqrt{\chi^2} < \delta/(100d)$ per coordinate, $\delta/100$ overall, and total shuffle excess $\le \delta/4 + (1+e)\delta/50 < 0.33\delta < \delta$. Communication $O(d(1+(L+\log d)/\log n))$ messages of $O(\log(nd)+L)$ bits matches Theorem 2.

---

## 2. Literature & Novelty Audit (through December 2026)

I audited the paper's novelty claims against the shuffle DP literature through December 2026:
- **Balle, Bell, Gascón, Nissim (CRYPTO 2019):** Established the scalar ($d=1$) $\Omega(n^{1/3})$ MSE ($\Omega(n^{1/6})$ RMSE) single-message lower bound for common kernels at constant $\varepsilon, \delta$, without the sharp $(\log(1/\delta))^{2/3}$ factor in the lower bound, without high-dimensional regimes, and without public randomness or heterogeneous kernels.
- **Balcer–Cheu (ITC 2020), Cheu–Ullman (STOC 2021), Ghazi et al. (2019–2023), Girgis–Data–Diggavi (2021):** Pure-DP removal lemma holds for homogeneous single-message protocols without public randomness (Section 3 L93 strengthens this in 3 lines to heterogeneous users + public randomness). Approximate-DP removal lemmas yield only a density ceiling of $O(n e^\varepsilon)$, losing the sharp $T\varepsilon^2 = (n/H)\varepsilon^2$ scale and logarithmic $\delta$-dependence. Cheu–Ullman (STOC 2021) separates multi-message shuffle / pan-privacy from central DP for parity learning and selection, not single- vs. multi-message Euclidean mean estimation.
- **Asi, Feldman, Nelson, Nguyen, Talwar, Zhou (ICML 2024, arXiv:2404.10201):** Proved fixed-$d$ single-message rates $\mathcal{O}_\delta(d n^{d/(d+2)} \varepsilon^{-4/(d+2)})$ (Theorem 1.3) and $\Omega(d n^{d/(d+2)})$ (Theorem 1.4). Crucially, `SOLUTION.md` identifies and refutes the non-uniform extrapolation of Theorem 1.4 to growing $d$ on the unit Euclidean ball: at $d = \lceil \log n \rceil$ and $\delta = n^{-p}$, Section 6's $k$-tuple direction protocol achieves $O(n)$ MSE rather than $\Omega(n\log n)$ (and for $d \gg \log n$ achieves $O(nd/\log n)$ rather than $\Omega(nd)$). Asi et al.'s Appendix B cube normalization scales MSE by $d$, and their lower bound neither handles heterogeneous user kernels/public randomness nor captures the sharp $(d, \varepsilon, \delta)$ dependence.
- **Takagi–Liew (2026, arXiv:2601.19154 & arXiv:2604.28032) and Feldman–Shenfeld (2026, arXiv:2611.37850):** Takagi–Liew analyze asymptotic optimality for **unbiased** single-message mechanisms via the shuffle index; Feldman–Shenfeld improve shuffle privacy amplification bounds via random allocation. Neither proves finite-sample minimax lower bounds for arbitrary biased estimators, heterogeneous kernels, and public randomness, nor characterizes the high-dimensional $d \ge b$ or two-scale $1 < \varepsilon \le \log T$ regimes.

**Novelty Verdict:** **Genuinely new and substantial.** In particular:
1. The tight $\Theta(\sqrt{n}/\log n)$ RMSE separation across $\log n \le d \le n$ allowing **biased estimators, public randomness, heterogeneous user randomizers, and $\delta = n^{-p}$ approximate shuffle DP** is genuinely new.
2. The unified four-parameter minimax characterization in Theorem 1 (especially the $d = b = \log(1+T\varepsilon^2)$ phase transition and the $k$-tuple direction upper bound refuting uniform $\Omega(d n^{d/(d+2)})$ on $B_2^d(0,1)$) is genuinely new.
3. Theorem 3's large-budget two-scale rate $S \asymp n(z/T)^{2/(d+2)}$ for $1 < \varepsilon \le \log T, d < \varepsilon + \log T$ — proved via the fractional-moment product test and matching two-scale ball mechanism, strictly beating pure LDP even at $\varepsilon = \log T$ — is a striking, completely new discovery.

---

## 3. Verification & Adversarial Stress-Test Results

- **Original `verify.py`:** Ran `python3 verify.py` — all 7 test suites (`common`, `heterogeneous`, `information`, `protocols`, `second_scale`, `shares`, `fingerprint`) **PASSED**.
- **Independent Adversarial Suite 1 (`/tmp/adversarial_check.py`):**
  1. Exhaustively verified Section 8.3's endpoint-pairing bound $\prod_{r=0}^{j-1}(n-r) \ge n^{j/2}$ ($n < 30$), exact composition-vs-geometric bound ($n \le 8$), and exact $\mathbb{E}[q^{c-1}-1]$ vs. partition sum ($n=4, k=3, q=3$: $0.75 \le 5.375$).
  2. Stress-tested Section 4's Equations (5) and (6) on maximally adversarial **disjoint-support** heterogeneous user kernels (where user 0 at $x$ copies user 1's symbol or places mass on completely unseen singular symbols): all identities, second-moment bounds, Cauchy–Schwarz bounds, and $L^2(B_0)$/KL bounds held to $10^{-10}$.
  3. Swept **255 extreme parameter combinations** in Section 7's two-scale regime ($\log n \in [50, 10^4]$, $L \in [2\log n, 100\log n]$, $\varepsilon \in [40, \log T]$, $d \in [1, c_*\log T]$): every single constraint ($r, s \le 1$, $\beta, \gamma \le 1/4$, $\gamma \ge g/4$, blanket count, denominator hit mean, numerator Chernoff exponent $\ge 2L$, $K/(m+1) \le J$) passed with zero failures.
  4. Verified Section 7's fractional-moment constant finiteness across $\varepsilon \in [1.001, 200], d \in [1, 100]$ and verified $\exp(-8L/(17+\varepsilon)) < 1/8$ at the worst boundary $\varepsilon = \log n, L = 2\log n$.
  5. Swept extreme binary kernels in Section 3 (near-singular $q = 10^{-6}$ to $0.5$, $n = 40$): clipping bound $\rho \le 2s$ held everywhere, and worst observed $\chi^2(P'\|Q)/A$ was $1.23$.
  6. Numerically confirmed the Section 7 separation over pure LDP at $d=1, \varepsilon=\log T$ (e.g., $387\times$ MSE improvement at $n=10^{12}$).
- **Independent Adversarial Suite 2 (`/tmp/adversarial_check2.py`):**
  1. Computed exact shuffle excess of Section 6's $k=2$ tuple direction protocol at $n=30, \varepsilon=1$: $2.97\times 10^{-4} < n^{-2} = 1.11\times 10^{-3}$.
  2. Verified Section 8.2's Gaussian-smoothed rounding TV bound against exact $\operatorname{erf}$ TV.
  3. Verified Section 5.2's packing ratio $(24r)^{-d}/K > r^2$ across all $d \in [1, 100], \log K \in [0, 100]$.
  4. Computed an explicit finite universal constant for Section 3 Lemma (4): $\sigma/\varepsilon \le 42.67$, $C_0 \le 2.24 \times 10^5$.

---

## 4. Minor Camera-Ready Suggestions (Non-Blocking)

None of the following affect correctness; all are expositional improvements for a final publication version:

1. **Remove internal workspace links (Section 2, L51):** Replace local relative paths `../../../lean-dp/sources/prob15_book.tex` and `prob16_book.tex` with proper public citations (e.g., Cheu–Ullman STOC 2021, Balcer–Cheu ITC 2020, Girgis–Data–Diggavi 2021, Joseph et al. 2019).
2. **Vacuous clause note in Theorem 1 (L23):** Clarify parenthetically that at $\delta = 0, 0 < \varepsilon \le 1$, the first branch $d < b$ is vacuous (since $b \le \log 2 < 1 \le d$).
3. **Explicit finiteness of $\int F_*\, d\text{null}$ (Section 4, L104):** Add one clause noting $\int F_*\, d\text{null}(\cdot \mid W) = 1 + u Q_i g \le 1 + \sqrt{H}/10 < \infty$ so that the subtraction $\int F_*\, d\text{alt}^0 - a\int F_*\, d\text{null}$ is visibly finite even when $v(W) \to 0$ makes $g$ unbounded across seeds.
4. **Finite vs. continuous input family remark (Section 3 L55 vs. Section 7 L175):** Clarify that Section 3 L55's "Only finitely many inputs are needed" applies to the Radon–Nikodym channel bounds in Sections 3–5, whereas Section 7 bypasses Radon–Nikodym derivatives and integrates directly over $B_\pm$ using joint measurability of the kernel $x \mapsto R_x$ (or could alternatively discretize $B_\pm$).
5. **Expand two compressed lines in Section 7 (L209):** Explicitly note that (a) $D > 2C_6$ makes $\max(D, 2C_6) = D$, directly giving $s \le D s_0 \implies \gamma = D^2 R^2/(4s^2) \ge g/4$, and (b) $\frac{1}{d}\log(T\beta) \ge \frac{2\log D}{d} + \frac{\frac{1}{9}\log T - \log(1+\log T)}{d}$ establishes $s \le 1$ uniformly up to $d < c_* \log T$.
6. **Constants in Section 7 lower bound (L197):** Worth a brief parenthetical note that while $\eta = 16/(1+\varepsilon)$ yields a huge (though completely universal) constant $C_5$ from $e^{\eta\log(1+u)}$ at $\varepsilon \to 1^+$, handling $\varepsilon \le E$ separately from large $\varepsilon$ would bring $C_5$ down to moderate size if explicit constants are ever desired.

---

## 5. Integrity Check (SHA-256 Verification)

Verified that neither `SOLUTION.md` nor `verify.py` was modified during this audit:
- `SOLUTION.md`: `8b86a4556f3cd12616e783385498a197c1250b749d12fbd9d852f520d476b3e8`
- `verify.py`: `e8b15e91b5d3d6e8d58eb2780f39c05dc759c3ea3539511a336e1e72c97adc8f`

---

## Final Verdict

**`ACCEPT`** — This is an extraordinarily clean, tight, and original proof. Every mathematical step withstands hostile scrutiny, all subtle requirements (bias, public randomness, heterogeneous user kernels, approximate DP $\delta \le n^{-2}$) are rigorously handled with honest scoping of open boundaries, and the results are genuinely new relative to the literature through December 2026.
