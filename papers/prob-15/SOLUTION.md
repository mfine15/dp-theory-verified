# Open Problem #15: Multi-Message Shuffle DP vs. Central DP

**Verdict:** `PARTIAL RESOLUTION` — When per-user messages are capped at $k = \mathrm{polylog}(n)$ (with arbitrary message length), exponential and polynomial separations between Central $(\varepsilon, \delta)$-DP and general (non-robust, asymmetric, public-coin) single-round shuffle DP have been known since **Chen–Ghazi–Kumar–Manurangsi (CGKM, ITCS 2021, Theorems 1.9–1.10)** via Attribute Selection and Parity Learning. Conversely, when message and communication complexity are *unconstrained* (and robustness is not required), **Bitansky–Erabelli–Garg–Ishai (STOC 2026, ePrint 2025/1442)** prove that shuffling is statistically universal, so **no** separation exists without a message/communication cap.

**What is new here:** Our main contribution is **Theorem 1**, an unconditional lower bound for **Vector Mean Estimation** (both population and empirical MSE) that holds for **arbitrary biased, asymmetric, non-robust, public-coin, unbounded-bit-length** single-round $k$-message $(\varepsilon, \delta)$-shuffle DP protocols for **every** $k \ge 1$, removing the unbiasedness and summation-protocol restrictions of **Asi–Feldman–Nelson–Nguyen–Talwar–Zhou (ICML 2024, Theorem 2.5)**. We combine multi-message domination (CGKM Lemma 1.8; Beimel–Haitner–Nissim–Stemmer 2020, Theorem 4.2) with an exact $\mathcal{Q}$-redistribution clipping lemma (handling public randomness cleanly with TV cost $2n\delta$), biased Level-1 KL-superadditivity, and the Assouad / $\chi^2$-contraction framework of **Acharya–Canonne–Sun–Tyagi (2020)**. We also include self-contained, public-coin, explicit-constant refinements of CGKM's Selection and Parity lower bounds (**Theorems 2–3**) and diagnose the barriers for the uniform short-input regime (**Regime B**, left **unresolved here**).

---

## 1. Exact Problem Statement, Literature Landscape, and Formal Model

### 1.1 Open Problem #15 (Exact Formulation, Communication Cap, and Quantifier Order)
Open Problem #15 asks whether single-round multi-message $(\varepsilon, \delta)$-shuffle DP protocols where each user sends **$\mathrm{polylog}(n)$ messages and $\mathrm{polylog}(n)$ total bits of communication** can achieve the same utility as Central $(\varepsilon, \delta)$-DP across standard statistical and learning tasks, or whether polynomial/exponential utility separations remain.

A rigorous resolution must distinguish **three regimes** and state the **order of quantifiers** explicitly:

1. **Unbounded messages & communication (non-robust):** Resolved negatively for separations by **Bitansky–Erabelli–Garg–Ishai (STOC 2026, IACR ePrint 2025/1442)**, *Shuffling is Universal: Statistical Additive Randomized Encodings for All Functions*. They show that every function admits a statistically secure additive randomized encoding in the shuffle model, realizing any Central-DP mechanism with essentially the same utility. This resolves CGKM's broader unbounded-message open question: **the message/communication cap is the entire mathematical content of non-robust separations such as Theorems 1–3.**
2. **$\mathrm{polylog}(n)$ message cap (arbitrary message length $b$, or fixed-$c$ $\mathrm{polylog}(n)$-bit inputs):**
   - When message bit-length $b$ is unconstrained (bounding only message count $k = \mathrm{polylog}(n)$), exponential sample-complexity and polynomial error separations were established by **CGKM (ITCS 2021, Theorems 1.9–1.10)** for Attribute Selection and Parity Learning, and are extended here to arbitrary biased Vector Mean Estimation (**Theorem 1**). Note that in the high-dimensional instantiations ($d = n$ in Theorem 1; $D = n^2$ in Theorem 2), capping *total communication* at $\mathrm{polylog}(n)$ bits would already defeat non-private protocols because the raw inputs do not fit in $\mathrm{polylog}(n)$ bits; hence those separations are purely privacy-driven with respect to *message count* $k$, not total bit-length.
   - Under the **joint $\mathrm{polylog}(n)$ message AND $\mathrm{polylog}(n)$ communication cap**, **Theorem 1, Corollary 3** yields a purely privacy-driven $\tilde{\Omega}(\sqrt{n})$ empirical $\ell_2$ separation for **each fixed** exponent $c \ge 1$ ($\forall c \ge 1,\; \exists$ task $\mathcal{T}_c$ of dimension $d = \Theta((\log n)^{c+1})$ defeating all $k \le \log^c n$). Here each user's entire input fits in $\mathrm{polylog}(n)$ bits, so a non-private 1-message $\mathrm{polylog}(n)$-bit protocol achieves $0$ error. **Quantifier limitation:** the task dimension $d$ grows with $c$; this does *not* produce a single fixed task defeating all $k = \mathrm{polylog}(n)$ simultaneously ($\exists \mathcal{T}\;\forall c$), because $O(d \cdot \mathrm{polylog}(n))$ messages suffice for $d$-dimensional mean estimation (Asi et al., ICML 2024).
3. **Regime B — Single short-input task ($|\mathcal{X}| = \mathrm{poly}(n)$, e.g., Distinct Elements $F_0$) uniformly against all $\mathrm{polylog}(n)$-message, $\mathrm{polylog}(n)$-bit non-robust protocols ($\exists \mathcal{T}\;\forall c$):** Here every user's input has $O(\log n)$ bits, non-private 1-message $O(\log n)$-bit shuffle achieves $0$ error, Central pure DP achieves $O(1/\varepsilon)$ error for $F_0$, and *robust* multi-message shuffle DP requires $\Omega(\sqrt{n})$ error (**Balcer–Cheu–Joseph–Mao, SODA 2021**). **We leave Regime B unresolved here.** Moreover, in light of Bitansky–Erabelli–Garg–Ishai (STOC 2026) and subsequent work on balanced additive randomized encodings (**Wei–Singh–Agrawal–Zikas, ePrint 2026/1239**, computational security), determining whether Regime B separates or collapses requires analyzing the exact per-user message and communication complexity of those universal constructions (see Section 5).

### 1.2 Formal Model (Public-Coin, Asymmetric, Non-Robust, Single-Round Shuffle DP)
Let $\mathcal{X}$ be an input domain, $n \ge 2$ the number of users, and $X = (x_1, \dots, x_n) \in \mathcal{X}^n$ a dataset. A **public-coin single-round $k$-message shuffle protocol** $\Pi = (\mathcal{W}, R_1, \dots, R_n, \mathcal{S}, A)$ over an **arbitrary** measurable message alphabet $\mathcal{M}$ consists of:
1. **Public randomness:** A random string $W \sim \mathcal{W}$ drawn independently of $X$ and visible to all users, the analyzer, and the privacy adversary.
2. **Local randomizers (possibly asymmetric):** Conditioned on $W = w$, each user $i \in [n]$ independently runs a private-coin randomized map $R_i(\cdot; w) : \mathcal{X} \to \Delta(\mathcal{M}^{\le k})$ producing a multiset $Y_i$ of at most $k$ messages from $\mathcal{M}$. (No bound on the message bit-length $b = \log_2 |\mathcal{M}|$ is assumed for our lower bounds.)
3. **Shuffler:** $\mathcal{S}$ outputs the combined multiset (histogram)
   $$H(X; W) = \biguplus_{i=1}^n Y_i \;\equiv\; \sum_{i=1}^n \mathbf{h}(Y_i) \in \mathbb{Z}_{\ge 0}^{\mathcal{M}},$$
   where $\mathbf{h}(Y_i)$ are mutually independent given $(X, W)$, with $\|\mathbf{h}(Y_i)\|_1 \le k$.
4. **Analyzer (possibly biased):** $A$ is an arbitrary randomized post-processing mapping $(W, H(X; W))$ to an output.

**Privacy (Non-Robust Public-Coin Approximate Shuffle DP):** $\Pi$ is **$(\varepsilon, \delta)$-shuffle DP** (under replacement adjacency) if for every pair of datasets $X, X' \in \mathcal{X}^n$ differing in a single coordinate $i \in [n]$, and every measurable event $E$ over $\mathcal{W} \times \mathbb{Z}_{\ge 0}^{\mathcal{M}}$,
$$\Pr\big[(W, H(X; W)) \in E\big] \le e^{\varepsilon} \Pr\big[(W, H(X'; W)) \in E\big] + \delta.$$
This matches the general public-coin, non-robust shuffle model of CGKM (ITCS 2021): we do **not** assume robustness against dropouts, user symmetry ($R_1 = \dots = R_n$), unbiasedness of $A$, or finite message bit-length $b$.

---

## 2. Summary of Results and Accurate Attribution

| Task / Question | Prior State of the Art | Contribution in This Document |
|---|---|---|
| **Vector Mean Estimation** ($x_i \in \mathbb{B}_2^d$) | **Asi–Feldman–Nelson–Nguyen–Talwar–Zhou (ICML 2024, Thm. 2.5)** proved $k = \Omega(\min(n\varepsilon^2, d)/\log n)$ messages are required to match optimal error **for unbiased or summation-based protocols**. | **Theorem 1 (New):** Removes unbiasedness and summation restrictions completely, proving explicit MSE lower bounds for **every** $k \ge 1$ and **arbitrary biased, asymmetric, non-robust, public-coin** protocols (both population and empirical MSE). Yields $k = \Omega(\min(n\varepsilon^2/\ln(1/\delta), d)/\log n)$ and, for each fixed $c \ge 1$, a $\mathrm{polylog}(n)$-bit-input $\tilde{\Omega}(\sqrt{n})$ empirical $\ell_2$ separation at $d = \Theta((\log n)^{c+1})$. |
| **Attribute Selection** ($x_i \in \{0,1\}^D$) | **Chen–Ghazi–Kumar–Manurangsi (CGKM, ITCS 2021, Thm. 1.9)** proved $n = \Omega(D/k)$ for general non-robust public-coin $k$-message protocols (giving the headline exponential separation vs. $O(\log D)$ central DP). **Cheu–Ullman (STOC 2021)** proved $\Omega(\sqrt{D})$ for *robust* protocols. | **Theorem 2 (Refinement / Re-Proof of CGKM Thm. 1.9):** Self-contained proof via $\mathcal{Q}$-redistribution clipping yielding explicit $\alpha$-dependence $n \alpha^2 (\varepsilon + k\ln(en) + 1) \ge D/64$, asymmetric users, and relaxed $\delta \le \frac{1}{16n}$ (instead of $o(1/D)$), covering both distributional (error $< \alpha$) and empirical (error $\le \alpha/2$) selection. |
| **Realizable Parity Learning** ($\mathbb{F}_2^d$) | **CGKM (ITCS 2021, Thm. 1.10)** proved $n = \Omega(2^{d/(k+1)})$ for general non-robust $k$-message protocols. | **Theorem 3 (Self-Contained Re-Proof of CGKM Thm. 1.10):** Concise Parseval + $\mathcal{Q}$-redistribution proof recovering $n = \Omega(2^{d/(k+1)} e^{-1 - \varepsilon/(k+1)})$ for public-coin, asymmetric protocols with $\delta \le \frac{1}{8n}$. |
| **Unbounded Messages & Regime B** ($|\mathcal{X}| = \mathrm{poly}(n)$) | **Bitansky–Erabelli–Garg–Ishai (STOC 2026)** prove statistical universality (no unbounded-message non-robust separation). **Balcer–Cheu–Joseph–Mao (SODA 2021)** prove $\Omega(\sqrt{n})$ for $F_0$ under *robust* shuffle DP. **CGKM §1.4** notes domination degrades as $k \to \infty$. | **Section 5 & Theorem 4 (Barriers):** Clarifies the impact of universality, documents the domination barrier for $|\mathcal{X}| = \mathrm{poly}(n)$, and gives a verified asymmetric counterexample ($\delta \ge 2^{-\Omega(n)}$) showing constant-fraction pan-privacy reductions fail without robustness. Regime B is left **unresolved**. |

---

## 3. Core Technical Machinery (Self-Contained Proofs)

Our framework combines four compact, self-contained lemmas:
1. **Lemma 1 (Public-Coin Multi-Message Domination):** Following CGKM (ITCS 2021, Lemma 1.8) and Beimel–Haitner–Nissim–Stemmer (2020, Theorem 4.2), extended cleanly to asymmetric, variable-message-count, public-coin protocols.
2. **Lemma 2 (Exact $\mathcal{Q}$-Redistribution Clipping):** Replaces each $(\Gamma, \delta)$-dominated randomizer by a strictly $(\Gamma + 1, 0)$-dominated distribution $\mu_{w,x} = \min(p_{w,x}, \Gamma q_w) + \rho_{w,x} q_w$. This handles public coins $W$ seamlessly (needing only $\mathbb{E}_W[\rho_{W,x}] \le \delta$, not pointwise $\rho_{w,x} \le \delta$), eliminates boundary atoms/singularities, and halves the approximate-DP TV cost to $n\delta$ per distribution ($2n\delta$ per pair).
3. **Lemma 3 (Exact Level-1 Fourier Inequalities via KL-Superadditivity):** Both unbiased (cf. CGKM Lemma 3.7) and biased product measures.
4. **Lemma 4 (Master $\chi^2$ Contraction):** Collapses the domination factor $\Gamma + 1 \approx n^k$ logarithmically to $\ln(\Gamma + 1) \le \varepsilon + k\ln(en) + 1$.

---

### Lemma 1 (Public-Coin Multi-Message Domination Lemma; cf. CGKM Lemma 1.8, BHNS Thm. 4.2)
*Let $\Pi = (\mathcal{W}, R_1, \dots, R_n, \mathcal{S}, A)$ be any (non-robust, asymmetric, arbitrary-alphabet) public-coin single-round $k$-message $(\varepsilon, \delta)$-shuffle DP protocol. After padding each user's output with a fresh symbol $\bot \notin \mathcal{M}$ to exact size $k$, let $\mathcal{Y} = (\mathcal{M} \cup \{\bot\})^k / S_k$ be the space of size-$k$ multisets, and let $\tilde{R}_i(x; w)$ denote user $i$'s padded randomizer given public coin $W = w$. Then there exists a single family of probability distributions $\{\mathcal{Q}_{k \mid w}\}_{w \in \mathcal{W}}$ on $\mathcal{Y}$ (independent of $i$ and $x$) such that for every user $i \in [n]$, every input $x \in \mathcal{X}$, and every measurable event $\mathcal{T} \subseteq \mathcal{W} \times \mathcal{Y}$ with slices $T_w = \{y \in \mathcal{Y} : (w, y) \in \mathcal{T}\}$,*
$$\mathbb{E}_W\!\Big[\Pr\big[\tilde{R}_i(x; W) \in T_W \mid W\big]\Big] \le \Gamma \cdot \mathbb{E}_W\!\big[\mathcal{Q}_{k \mid W}(T_W)\big] + \delta, \qquad \text{where } \Gamma := e^{\varepsilon} \binom{nk}{k} \le e^{\varepsilon} (en)^k.$$
*Equivalently, with densities $p_{w, x}^{(i)}, q_w$ relative to a dominating measure $\lambda_w$ on $\mathcal{Y}$, the clipped excess $\rho_{w, x}^{(i)} := \int_{\mathcal{Y}} \big(p_{w, x}^{(i)}(y) - \Gamma q_w(y)\big)_+\,d\lambda_w(y) \in [0, 1]$ satisfies $\mathbb{E}_W[\rho_{W, x}^{(i)}] \le \delta$ for every $i \in [n]$ and $x \in \mathcal{X}$.*

**Proof.**
Padding each user $i$'s multiset $Y_i$ of size $k_i \le k$ with $k - k_i$ copies of $\bot \notin \mathcal{M}$ produces a padded shuffled multiset $\tilde{H}(X; W)$ of exact size $nk$, obtained deterministically from $H(X; W)$ by appending $nk - |H(X; W)|$ copies of $\bot$. By post-processing, $(W, \tilde{H}(X; W))$ remains $(\varepsilon, \delta)$-DP.

Fix any reference dataset $X^{(0)} = (x_1^{(0)}, \dots, x_n^{(0)}) \in \mathcal{X}^n$. For each $w \in \mathcal{W}$, represent $\tilde{H}(X^{(0)}; w)$ as a uniformly randomly permuted tuple $(Z_1, \dots, Z_{nk}) \in (\mathcal{M} \cup \{\bot\})^{nk}$, and define $\mathcal{Q}_{k \mid w}$ to be the distribution of the size-$k$ multiset $\{Z_1, \dots, Z_k\}$ (a uniformly random $k$-element sub-multiset of $\tilde{H}(X^{(0)}; w)$).

Fix $i \in [n]$, $x \in \mathcal{X}$, and measurable $\mathcal{T} \subseteq \mathcal{W} \times \mathcal{Y}$. Define the event on pairs $(w, H)$ (where $H$ is a size-$nk$ multiset):
$$E_{\mathcal{T}} := \big\{ (w, H) : \exists\, \text{sub-multiset } U \subseteq H \text{ of size } k \text{ with } U \in T_w \big\}.$$
Let $X^{(i \leftarrow x)}$ be $X^{(0)}$ with coordinate $i$ replaced by $x$. Then:
1. Since user $i$'s padded output $\tilde{Y}_i(x; w) \sim \tilde{R}_i(x; w)$ is a size-$k$ sub-multiset of $\tilde{H}(X^{(i \leftarrow x)}; w)$, we have $\{\tilde{Y}_i(x; W) \in T_W\} \subseteq \{(W, \tilde{H}(X^{(i \leftarrow x)}; W)) \in E_{\mathcal{T}}\}$, hence
   $$\mathbb{E}_W\!\big[\Pr[\tilde{R}_i(x; W) \in T_W \mid W]\big] \le \Pr\big[(W, \tilde{H}(X^{(i \leftarrow x)}; W)) \in E_{\mathcal{T}}\big].$$
2. Since $X^{(i \leftarrow x)}$ and $X^{(0)}$ are adjacent, $(\varepsilon, \delta)$-DP of $(W, \tilde{H})$ gives
   $$\Pr\big[(W, \tilde{H}(X^{(i \leftarrow x)}; W)) \in E_{\mathcal{T}}\big] \le e^{\varepsilon} \Pr\big[(W, \tilde{H}(X^{(0)}; W)) \in E_{\mathcal{T}}\big] + \delta.$$
3. Conditioned on any $W = w$, writing $E_{T_w} = \bigcup_{I \in \binom{[nk]}{k}} \{\{Z_r : r \in I\} \in T_w\}$, the union bound and permutation symmetry yield
   $$\Pr\big[\tilde{H}(X^{(0)}; w) \in E_{T_w} \mid W = w\big] \le \sum_{I \in \binom{[nk]}{k}} \Pr\big[\{Z_r : r \in I\} \in T_w \mid W = w\big] = \binom{nk}{k} \mathcal{Q}_{k \mid w}(T_w).$$
Taking $\mathbb{E}_W[\cdot]$ in (3), combining (1)–(3), and noting $\binom{nk}{k} \le (enk/k)^k = (en)^k$ establishes the first claim. Choosing the slice-wise optimal set $T_w^* = \{y \in \mathcal{Y} : p_{w, x}^{(i)}(y) > \Gamma q_w(y)\}$ gives $\mathbb{E}_W[\rho_{W, x}^{(i)}] = \mathbb{E}_W[\tilde{R}_i(x; W)(T_W^*) - \Gamma \mathcal{Q}_{k \mid W}(T_W^*)] \le \delta$. $\blacksquare$

---

### Lemma 2 (Exact $\mathcal{Q}$-Redistribution Clipping)
*Let $\mathcal{X}$ be finite, $\Gamma \ge 1$, $\delta \ge 0$, and let $R(x; w)$ be a public-coin randomizer satisfying $\mathbb{E}_W[\rho_{W, x}] \le \delta$ for all $x \in \mathcal{X}$ relative to $\{\mathcal{Q}_w\}_{w \in \mathcal{W}}$, where for each $w$ we let $\lambda_w = \frac{1}{2}\mathcal{Q}_w + \frac{1}{2|\mathcal{X}|}\sum_{x \in \mathcal{X}} R(x; w)$ with densities $q_w = \frac{d\mathcal{Q}_w}{d\lambda_w}$, $p_{w, x} = \frac{dR(x; w)}{d\lambda_w}$, $\tilde{p}_{w, x}(y) := \min(p_{w, x}(y), \Gamma q_w(y))$, and $\rho_{w, x} := 1 - \int_{\mathcal{Y}} \tilde{p}_{w, x}(y)\,d\lambda_w(y) \in [0, 1]$. Define*
$$\mu_{w, x}(y) := \tilde{p}_{w, x}(y) + \rho_{w, x}\, q_w(y) \qquad (y \in \mathcal{Y}).$$
*Then for every $w \in \mathcal{W}$ and every $x \in \mathcal{X}$:*
1. $\mu_{w, x}$ is a valid probability density on $\mathcal{Y}$ satisfying **pointwise pure $(\Gamma + 1, 0)$-domination**:
   $$\mu_{w, x}(y) \le (\Gamma + 1)\, q_w(y) \qquad \forall y \in \mathcal{Y}.$$
2. $D_{\mathrm{TV}}\big(R(x; w),\; \mu_{w, x}\big) \le \rho_{w, x}$, and hence $\mathbb{E}_W\big[D_{\mathrm{TV}}(R(x; W), \mu_{W, x})\big] \le \delta$.
3. Consequently, for $n$ independent users sharing the same public coin $W$ with i.i.d. inputs $X_1, \dots, X_n \sim \pi$ on $\mathcal{X}$, writing $\mathrm{Law}_\pi(W, \tilde{Y}_{1:n})$ for the joint distribution of $(W, \tilde{R}_1(X_1; W), \dots, \tilde{R}_n(X_n; W))$ and $\mathrm{Law}_\pi(W, \hat{Y}_{1:n})$ for $(W, \mu_{W, X_1}^{(1)}, \dots, \mu_{W, X_n}^{(n)})$,
   $$D_{\mathrm{TV}}\Big(\mathrm{Law}_\pi(W, \tilde{Y}_{1:n}),\; \mathrm{Law}_\pi(W, \hat{Y}_{1:n})\Big) \le n\delta.$$

**Proof.**
1. Clearly $\mu_{w, x} \ge 0$ and $\int_{\mathcal{Y}} \mu_{w, x}\,d\lambda_w = (1 - \rho_{w, x}) + \rho_{w, x} \cdot 1 = 1$. Since $\tilde{p}_{w, x}(y) \le \Gamma q_w(y)$ and $\rho_{w, x} \le 1$, we obtain $\mu_{w, x}(y) \le (\Gamma + 1) q_w(y)$ pointwise—even for coin outcomes $w$ where $\rho_{w, x} > \delta$.
2. Everywhere on $\mathcal{Y}$, $p_{w, x}(y) - \mu_{w, x}(y) = (p_{w, x}(y) - \tilde{p}_{w, x}(y)) - \rho_{w, x} q_w(y) \le p_{w, x}(y) - \tilde{p}_{w, x}(y)$, and the right-hand side is non-negative. Thus
   $$D_{\mathrm{TV}}\big(R(x; w), \mu_{w, x}\big) = \int_{\mathcal{Y}} \big(p_{w, x}(y) - \mu_{w, x}(y)\big)_+\,d\lambda_w(y) \le \int_{\mathcal{Y}} \big(p_{w, x}(y) - \tilde{p}_{w, x}(y)\big)\,d\lambda_w(y) = \rho_{w, x}.$$
   Taking $\mathbb{E}_W[\cdot]$ gives $\mathbb{E}_W[D_{\mathrm{TV}}(R(x; W), \mu_{W, x})] \le \mathbb{E}_W[\rho_{W, x}] \le \delta$.
3. Conditioned on $W = w$, the $n$ users' outputs are mutually independent. By subadditivity of TV distance over product measures and convexity of TV distance under mixing over $X_i \sim \pi$:
   $$D_{\mathrm{TV}}\Big(\mathrm{Law}_\pi(W, \tilde{Y}_{1:n}),\; \mathrm{Law}_\pi(W, \hat{Y}_{1:n})\Big) \le \mathbb{E}_W\!\left[\sum_{i=1}^n D_{\mathrm{TV}}\big(\mathbb{E}_\pi[\tilde{R}_i(X_i; W)],\; \mathbb{E}_\pi[\mu_{W, X_i}^{(i)}]\big)\right]$$
   $$\le \sum_{i=1}^n \mathbb{E}_{X_i \sim \pi}\Big[\mathbb{E}_W\big[D_{\mathrm{TV}}(\tilde{R}_i(X_i; W), \mu_{W, X_i}^{(i)})\big]\Big] \le \sum_{i=1}^n \delta = n\delta. \qquad \blacksquare$$

---

### Lemma 3 (Exact Level-1 Fourier Inequalities via KL-Superadditivity; cf. CGKM Lemma 3.7)
*Let $\pi = \bigotimes_{j=1}^d \pi_j$ be a product distribution on $\{-1, +1\}^d$, and let $f : \{-1, +1\}^d \to [0, 1]$ have mean $\mu := \mathbb{E}_{Z \sim \pi}[f(Z)] > 0$.*
1. **(Unbiased Product Measure):** *If $\pi = \mathrm{Unif}(\{-1, +1\}^d)$ and $\widehat{f}(\{j\}) = \mathbb{E}_\pi[Z_j f(Z)]$, then*
   $$\sum_{j=1}^d \widehat{f}(\{j\})^2 \le 2 \mu^2 \ln\!\left(\frac{1}{\mu}\right).$$
2. **(Biased Product Measure):** *If $\pi_j(+1) = \frac{1}{2} + \gamma \theta_j$ with $\theta \in \{-1, +1\}^d$ and $\gamma \in (0, \frac{1}{4}]$, and $\pi^{\oplus j}$ denotes $\pi$ with $\theta_j$ flipped to $-\theta_j$, then*
   $$\sum_{j=1}^d \Big(\mathbb{E}_{\pi^{\oplus j}}[f] - \mathbb{E}_\pi[f]\Big)^2 \le \frac{32}{(1 - 4\gamma^2)^2} \gamma^2 \mu^2 \ln\!\left(\frac{1}{\mu}\right) \le 57\, \gamma^2 \mu^2 \ln\!\left(\frac{1}{\mu}\right).$$

**Proof.**
Define the tilted probability distribution $\nu(z) := \frac{f(z)}{\mu}\pi(z)$ on $\{-1, +1\}^d$ with coordinate marginals $\nu_1, \dots, \nu_d$. Since $f(z) \in [0, 1]$,
$$D_{\mathrm{KL}}(\nu \,\|\, \pi) = \sum_z \nu(z) \ln\!\left(\frac{f(z)}{\mu}\right) \le \ln\!\left(\frac{1}{\mu}\right).$$
Because $\pi = \bigotimes_{j=1}^d \pi_j$ is a product measure, the chain rule of KL divergence and convexity of $q \mapsto D_{\mathrm{KL}}(q \,\|\, \pi_j)$ (Jensen's inequality) yield superadditivity:
$$\sum_{j=1}^d D_{\mathrm{KL}}(\nu_j \,\|\, \pi_j) \le \sum_{j=1}^d \mathbb{E}_{Z_{<j} \sim \nu_{<j}}\!\Big[D_{\mathrm{KL}}\big(\nu_{j \mid <j}(\cdot \mid Z_{<j}) \,\|\, \pi_j\big)\Big] = D_{\mathrm{KL}}(\nu \,\|\, \pi) \le \ln\!\left(\frac{1}{\mu}\right).$$
Now evaluate the two cases:
- **Case 1 (Unbiased):** $\nu_j(+1) = \frac{1 + \widehat{f}(\{j\})/\mu}{2}$ and $\pi_j(+1) = \frac{1}{2}$, so $D_{\mathrm{TV}}(\nu_j, \pi_j) = \frac{|\widehat{f}(\{j\})|}{2\mu}$. By Pinsker's inequality, $D_{\mathrm{KL}}(\nu_j \,\|\, \pi_j) \ge 2 D_{\mathrm{TV}}(\nu_j, \pi_j)^2 = \frac{\widehat{f}(\{j\})^2}{2\mu^2}$. Summing over $j \in [d]$ gives $\sum_{j=1}^d \widehat{f}(\{j\})^2 \le 2\mu^2 \ln(1/\mu)$.
- **Case 2 (Biased):** Letting $\tilde{\pi}_j(+1) = \frac{1}{2} - \gamma \theta_j$ and $a_j(b) := \frac{\tilde{\pi}_j(b) - \pi_j(b)}{\pi_j(b)}$ (note $\mathbb{E}_{\pi_j}[a_j] = 0$),
  $$\mathbb{E}_{\pi^{\oplus j}}[f] - \mathbb{E}_\pi[f] = \mu \sum_{b \in \{-1, +1\}} \big(\nu_j(b) - \pi_j(b)\big) a_j(b) = \mu \big(\nu_j(+1) - \pi_j(+1)\big)\big(a_j(+1) - a_j(-1)\big).$$
  Here $|a_j(+1) - a_j(-1)| = 2\gamma\big(\frac{1}{\frac{1}{2}+\gamma} + \frac{1}{\frac{1}{2}-\gamma}\big) = \frac{8\gamma}{1 - 4\gamma^2}$, and $|\nu_j(+1) - \pi_j(+1)| = D_{\mathrm{TV}}(\nu_j, \pi_j) \le \sqrt{\frac{1}{2} D_{\mathrm{KL}}(\nu_j \,\|\, \pi_j)}$. Squaring and summing over $j \in [d]$ gives
  $$\sum_{j=1}^d \Big(\mathbb{E}_{\pi^{\oplus j}}[f] - \mathbb{E}_\pi[f]\Big)^2 \le \frac{32 \gamma^2}{(1 - 4\gamma^2)^2} \mu^2 \sum_{j=1}^d D_{\mathrm{KL}}(\nu_j \,\|\, \pi_j) \le \frac{32 \gamma^2}{(1 - 4\gamma^2)^2} \mu^2 \ln\!\left(\frac{1}{\mu}\right).$$
  For $\gamma \le \frac{1}{4}$, $\frac{32}{(1 - 4\gamma^2)^2} \le \frac{512}{9} < 57$. $\blacksquare$

---

### Lemma 4 (Master $\chi^2$ Contraction for $(\Gamma + 1, 0)$-Dominated Randomizers)
*Let $\mu_z$ ($z \in \{-1, +1\}^d$) be a family of probability distributions on $\mathcal{Y}$ satisfying pointwise $(\Gamma + 1, 0)$-domination $\mu_z(y) \le (\Gamma + 1) q(y)$ relative to a probability distribution $\mathcal{Q}$ (with $\Gamma \ge 1$).*
1. **(Selection Contraction):** *For $\alpha \in (0, \frac{1}{2}]$, let $\mathcal{P}_0 = \mathrm{Unif}(\{-1, +1\}^d)$ and let $\mathcal{P}_j$ tilt coordinate $j$ to $\Pr[Z_j = +1] = \frac{1}{2} + \alpha$ (leaving $Z_{-j}$ uniform). Writing $M_0 = \mathbb{E}_{\mathcal{P}_0}[\mu_Z]$ and $M_j = \mathbb{E}_{\mathcal{P}_j}[\mu_Z]$,*
   $$\sum_{j=1}^d \chi^2(M_j \,\|\, M_0) \le 8 \alpha^2 \ln(\Gamma + 1).$$
2. **(Assouad Contraction):** *For $\theta \in \{-1, +1\}^d$ and $\gamma \in (0, \frac{1}{4}]$, let $\pi_\theta$ be the product measure with $\pi_{\theta, j}(+1) = \frac{1}{2} + \gamma \theta_j$, and write $M_\theta = \mathbb{E}_{\pi_\theta}[\mu_Z]$. Then*
   $$\sum_{j=1}^d \chi^2(M_{\theta^{\oplus j}} \,\|\, M_\theta) \le 57 \gamma^2 \ln(\Gamma + 1).$$

*Note that when $\Gamma = e^\varepsilon \binom{nk}{k} \ge 1$, we have $\ln(\Gamma + 1) \le \ln(2\Gamma) \le \varepsilon + k \ln(en) + \ln 2 < \varepsilon + k \ln(en) + 1$.*

**Proof.**
We prove (2); (1) is identical using Lemma 3(1) since $M_j(y) - M_0(y) = 2\alpha (\Gamma + 1) q(y) \widehat{f_y}(\{j\})$, giving factor $(2\alpha)^2 \cdot 2 = 8\alpha^2$ instead of $57\gamma^2$.

For each $y \in \mathcal{Y}$ with $q(y) > 0$ (if $q(y) = 0$ then $\mu_z(y) = 0$ for all $z$, contributing $0$), define $f_y(z) := \frac{\mu_z(y)}{(\Gamma + 1) q(y)} \in [0, 1]$, with mean $\bar{f}_\theta(y) := \mathbb{E}_{\pi_\theta}[f_y] = \frac{M_\theta(y)}{(\Gamma + 1) q(y)} \in [0, 1]$. Since $\pi_\theta(z) > 0$ for all $z$, $M_\theta(y) = 0$ implies $f_y \equiv 0$, hence $M_{\theta^{\oplus j}}(y) = 0$. For $M_\theta(y) > 0$, Lemma 3(2) gives:
$$\sum_{j=1}^d \frac{\big(M_{\theta^{\oplus j}}(y) - M_\theta(y)\big)^2}{M_\theta(y)} = \frac{\big((\Gamma + 1) q(y)\big)^2}{M_\theta(y)} \sum_{j=1}^d \big(\mathbb{E}_{\pi_{\theta^{\oplus j}}}[f_y] - \mathbb{E}_{\pi_\theta}[f_y]\big)^2 \le 57 \gamma^2 M_\theta(y) \ln\!\left(\frac{(\Gamma + 1) q(y)}{M_\theta(y)}\right).$$
Notice the exact cancellation of $((\Gamma + 1) q(y))^2$. Integrating over $\mathcal{Y}$ and using $\int_{\mathcal{Y}} M_\theta(y)\,d\lambda(y) = 1$ and $D_{\mathrm{KL}}(M_\theta \,\|\, \mathcal{Q}) \ge 0$:
$$\sum_{j=1}^d \chi^2(M_{\theta^{\oplus j}} \,\|\, M_\theta) \le 57 \gamma^2 \int_{\mathcal{Y}} M_\theta(y) \ln\!\left(\frac{(\Gamma + 1) q(y)}{M_\theta(y)}\right) d\lambda(y) = 57 \gamma^2 \Big(\ln(\Gamma + 1) - D_{\mathrm{KL}}(M_\theta \,\|\, \mathcal{Q})\Big) \le 57 \gamma^2 \ln(\Gamma + 1). \qquad \blacksquare$$

---

## 4. Main New Theorem and Refinements of CGKM

### Theorem 1 (Main New Result — Unconditional Vector Mean Estimation Without Unbiasedness)
*Let $\mathcal{X} = \{-1/\sqrt{d}, +1/\sqrt{d}\}^d \subset \mathbb{B}_2^d$. Let $n \ge 2$, $d \ge 1$, $k \ge 1$, $\varepsilon > 0$, and $\delta \in [0, \frac{1}{8n}]$. For **any** (possibly biased, asymmetric, non-robust, public-coin, unbounded-message-length) single-round $k$-message $(\varepsilon, \delta)$-shuffle DP protocol $\Pi$ outputting $\hat{\mu} \in \mathbb{R}^d$:*
1. **(Population MSE):** *There exists a product distribution $\mathcal{P}_\theta$ on $\mathcal{X}$ with mean $\mu(\theta)$ such that*
   $$\mathbb{E}\big[\|\hat{\mu} - \mu(\theta)\|_2^2\big] \ge \min\!\left(\frac{1}{16},\; \frac{d}{480\, n \big(\varepsilon + k \ln(en) + 1\big)}\right).$$
2. **(Empirical MSE):** *If $n \ge 64$ and $d \ge 1920\big(\varepsilon + k \ln(en) + 1\big)$, there exists a deterministic dataset $X \in \mathcal{X}^n$ with empirical mean $\bar{x} = \frac{1}{n}\sum_{i=1}^n x_i$ such that*
   $$\mathbb{E}\big[\|\hat{\mu} - \bar{x}\|_2^2\big] \ge \min\!\left(\frac{1}{64},\; \frac{d}{1920\, n \big(\varepsilon + k \ln(en) + 1\big)}\right).$$

*(Slightly sharper forms replace $\varepsilon + k\ln(en) + 1$ by $\ln(\Gamma + 1)$ with $\Gamma = e^\varepsilon \binom{nk}{k}$.)*

**Proof.**
Identify $x \in \mathcal{X}$ with $z = \sqrt{d}\,x \in \{-1, +1\}^d$. For $\gamma \in (0, \frac{1}{4}]$ and $\theta \in \{-1, +1\}^d$, draw $Z_1, \dots, Z_n \stackrel{\text{i.i.d.}}{\sim} \pi_\theta$ (so $\mu(\theta) = \mathbb{E}[x_i] = \frac{2\gamma}{\sqrt{d}}\theta$).
By Lemma 1, every user's padded randomizer $\tilde{R}_i(\cdot; W)$ satisfies $\mathbb{E}_W[\rho_{W, z}^{(i)}] \le \delta$ relative to $\{\mathcal{Q}_{k \mid w}\}$ with $\Gamma = e^\varepsilon \binom{nk}{k}$. Let $\mu_{w, z}^{(i)}$ be the $\mathcal{Q}$-redistributed density from Lemma 2, and write $M_{\theta, w}^{(i)} = \mathbb{E}_{\pi_\theta}[\mu_{w, Z}^{(i)}]$.

Since $W \sim \mathcal{W}$ is independent of $\theta$ and the $n$ users' clipped outputs $\hat{Y}_1, \dots, \hat{Y}_n$ are mutually independent given $(W, \theta)$, the chain rule of KL divergence, tensorization over $i \in [n]$, $D_{\mathrm{KL}} \le \chi^2$, and Lemma 4(2) applied pointwise at every $W = w$ give:
$$\sum_{j=1}^d D_{\mathrm{KL}}\!\left(\mathrm{Law}_{\theta^{\oplus j}}(W, \hat{Y}_{1:n}) \,\Big\|\, \mathrm{Law}_{\theta}(W, \hat{Y}_{1:n})\right) = \mathbb{E}_W\!\left[\sum_{i=1}^n \sum_{j=1}^d D_{\mathrm{KL}}\big(M_{\theta^{\oplus j}, W}^{(i)} \,\|\, M_{\theta, W}^{(i)}\big)\right]$$
$$\le 57\, n \gamma^2 \ln(\Gamma + 1) \le 57\, n \gamma^2 \big(\varepsilon + k \ln(en) + 1\big).$$
By Pinsker's inequality and Jensen's inequality (concavity of $\sqrt{\cdot}$):
$$\frac{1}{d} \sum_{j=1}^d D_{\mathrm{TV}}\!\left(\mathrm{Law}_{\theta^{\oplus j}}(W, \hat{Y}_{1:n}),\; \mathrm{Law}_{\theta}(W, \hat{Y}_{1:n})\right) \le \gamma \sqrt{\frac{57\, n \big(\varepsilon + k \ln(en) + 1\big)}{2 d}}.$$
By Lemma 2(3) and the triangle inequality for TV distance (costing $n\delta$ on each side):
$$\frac{1}{d} \sum_{j=1}^d D_{\mathrm{TV}}\!\left(\mathrm{Law}_{\theta^{\oplus j}}(W, \tilde{Y}_{1:n}),\; \mathrm{Law}_{\theta}(W, \tilde{Y}_{1:n})\right) \le 2n\delta + \gamma \sqrt{\frac{57\, n \big(\varepsilon + k \ln(en) + 1\big)}{2 d}}.$$
Because $\hat{\mu} = A(W, \mathcal{S}(\tilde{Y}_1, \dots, \tilde{Y}_n))$ is a post-processing of $(W, \tilde{Y}_{1:n})$, Assouad's Lemma applies with no unbiasedness assumption: defining $\hat{\theta}_j = \mathrm{sgn}(\hat{\mu}_j) \in \{-1, +1\}$ (with $\mathrm{sgn}(0) = +1$), whenever $\hat{\theta}_j \ne \theta_j$ we have $|\hat{\mu}_j - \mu(\theta)_j| \ge \frac{2\gamma}{\sqrt{d}}$. Pairing $\theta$ with $\theta^{\oplus j}$:
$$\mathbb{E}_{\theta \sim \mathrm{Unif}(\{-1,+1\}^d)} \mathbb{E}\big[\|\hat{\mu} - \mu(\theta)\|_2^2\big] \ge \frac{4\gamma^2}{d} \cdot \frac{1}{2} \sum_{j=1}^d \mathbb{E}_\theta\!\left[1 - D_{\mathrm{TV}}\!\left(\mathrm{Law}_\theta(W, \tilde{Y}_{1:n}),\; \mathrm{Law}_{\theta^{\oplus j}}(W, \tilde{Y}_{1:n})\right)\right]$$
$$\ge 2\gamma^2 \left(1 - 2n\delta - \gamma \sqrt{\frac{57\, n \big(\varepsilon + k \ln(en) + 1\big)}{2 d}}\right).$$
Set $\gamma := \min\!\left(\frac{1}{4},\; \sqrt{\frac{d}{480\, n (\varepsilon + k\ln(en) + 1)}}\right)$. Since $\sqrt{\frac{57}{960}} \approx 0.2437 < \frac{1}{4}$ and $2n\delta \le \frac{1}{4}$, the parenthetical factor is at least $\frac{1}{2}$, proving (1): $\sup_\theta \mathbb{E}[\|\hat{\mu} - \mu(\theta)\|_2^2] \ge \gamma^2$.

For (2), under $\mathcal{P}_\theta^n$ we have $\mathbb{E}[\|\bar{x} - \mu(\theta)\|_2^2] = \frac{1 - 4\gamma^2}{n} \le \frac{1}{n}$. By $\|\hat{\mu} - \mu(\theta)\|_2^2 \le 2\|\hat{\mu} - \bar{x}\|_2^2 + 2\|\bar{x} - \mu(\theta)\|_2^2$,
$$\mathbb{E}_{X \sim \mathcal{P}_\theta^n}\mathbb{E}_\Pi\big[\|\hat{\mu}(X) - \bar{x}\|_2^2\big] \ge \frac{1}{2}\gamma^2 - \frac{1}{n}.$$
When $n \ge 64$ and $d \ge 1920(\varepsilon + k\ln(en) + 1)$, both terms inside $\min$ satisfy $\gamma^2 \ge \frac{4}{n}$, hence $\frac{1}{2}\gamma^2 - \frac{1}{n} \ge \frac{1}{4}\gamma^2$. By the probabilistic method, there exists a deterministic dataset $X \in \mathcal{X}^n$ achieving at least this expected empirical MSE. $\blacksquare$

**Corollaries of Theorem 1 (Separations from Central $(\varepsilon, \delta)$-DP):**
Under replacement adjacency ($\ell_2$ sensitivity $\Delta_2 = 2/n$), the Central $(\varepsilon, \delta)$-DP Gaussian Mechanism achieves empirical MSE $O\big(\frac{d \ln(1/\delta)}{n^2 \varepsilon^2}\big)$ and population MSE $O\big(\frac{1}{n} + \frac{d \ln(1/\delta)}{n^2 \varepsilon^2}\big)$.
1. **Optimal Message Lower Bound for Biased Protocols:** Matching Central-DP optimal MSE (for $d \le \frac{n^2 \varepsilon^2}{\ln(1/\delta)}$ and $\varepsilon = O(1)$) requires
   $$k = \Omega\!\left(\frac{\min\!\big(n\varepsilon^2 / \ln(1/\delta),\; d\big)}{\log n}\right) \text{ messages per user},$$
   removing the unbiasedness and summation-protocol restrictions from Asi et al. (ICML 2024, Theorem 2.5) and providing a non-trivial trade-off for every $k \ge 1$.
2. **Uniform-in-$k$ Message-Capped Separation ($d = n$):** Central $(\varepsilon, \delta)$-DP achieves empirical/population $\ell_2$ error $\tilde{O}(n^{-1/2})$ (MSE $\tilde{O}(1/n)$). Non-private 1-message shuffle achieves error $0$. Every single-round $\mathrm{polylog}(n)$-message $(\varepsilon, \delta)$-shuffle DP protocol (even with unbounded bit-length $b$) incurs $\ell_2$ error $\Omega(1/\mathrm{polylog}(n))$ — a **$\tilde{\Omega}(\sqrt{n})$ $\ell_2$ ($\tilde{\Omega}(n)$ MSE) separation**. *(Caveat: if total communication is capped at $\mathrm{polylog}(n)$ bits, non-private protocols also fail for $d = n$.)*
3. **$\mathrm{polylog}(n)$-Bit-Input Separation (Fixed Exponent $c \ge 1$):** For any fixed $c \ge 1$ and $\varepsilon = \Theta(1)$, choose $d = \lceil 1920(\varepsilon + (\log n)^c \ln(en) + 1) \rceil = \Theta((\log n)^{c+1})$. Then every user's input fits in $\mathrm{polylog}(n)$ bits (so **non-private 1-message $\mathrm{polylog}(n)$-bit shuffle** achieves $0$ error), Central $(\varepsilon, \delta)$-DP achieves empirical $\ell_2$ error $\tilde{O}(1/n)$ (MSE $\tilde{O}(1/n^2)$), while every single-round $(\log n)^c$-message shuffle DP protocol suffers empirical $\ell_2$ error $\Omega(1/\sqrt{n})$ (MSE $\Omega(1/n)$) — a purely privacy-driven **$\tilde{\Omega}(\sqrt{n})$ empirical $\ell_2$ separation** under a $\mathrm{polylog}(n)$ communication cap. *(Quantifier note: $d$ depends on $c$; this does not yield a single task defeating all $c$ simultaneously.)*

---

### Theorem 2 (Attribute Selection — Public-Coin, Explicit-Constant Refinement of CGKM Theorem 1.9)
*Consider Attribute Selection on $\mathcal{X} = \{0, 1\}^D$: output $\hat{j} \in [D]$ maximizing the coordinate mean. Let $n \ge 2$, $D \ge 16$, $k \ge 1$, $\varepsilon > 0$, $\delta \in [0, \frac{1}{16n}]$, and $\alpha \in (0, \frac{1}{2}]$. Any (non-robust, biased, asymmetric, public-coin, unbounded-message-length) single-round $k$-message $(\varepsilon, \delta)$-shuffle DP protocol solving either:*
- *distributional Attribute Selection with **strictly** less than $\alpha$ additive error ($\max_{j \in [D]} \mathbb{E}[x_{i, j}] - \mathbb{E}[x_{i, \hat{j}}] < \alpha$) with probability $\ge \frac{2}{3}$, or*
- *empirical Attribute Selection with additive error $\le \frac{\alpha}{2}$ ($\max_{j \in [D]} \bar{x}_j - \bar{x}_{\hat{j}} \le \frac{\alpha}{2}$) with probability $\ge \frac{2}{3}$, provided $\alpha \ge 4\sqrt{\frac{\ln(6D)}{n}}$,*

*must satisfy:*
$$n \cdot \alpha^2 \cdot \big(\varepsilon + k \ln(en) + 1\big) \ge \frac{D}{64}.$$
*(Remark on boundary ties: for $\alpha \in (0, \frac{1}{2})$, replacing $\alpha$ by $\alpha + \eta$ and letting $\eta \to 0^+$ yields the exact same inequality for distributional error $\le \alpha$.)*

**Attribution:** The headline $n = \Omega(D/k)$ lower bound for non-robust public-coin $k$-message shuffle protocols (and the resulting exponential separation against $O(\log D)$ central DP) was proved by **Chen–Ghazi–Kumar–Manurangsi (ITCS 2021, Theorem 1.9)** via domination + Level-1 Fourier analysis. Our proof refines this with explicit $\alpha$-dependence and constants, asymmetric randomizers, and $\delta \le \frac{1}{16n}$ (relaxing CGKM's $\delta = o(1/D)$).

**Proof.**
Map $\{0, 1\}^D$ to $\{-1, +1\}^D$ and consider the distributions $\mathcal{P}_j$ ($j \in [D]$) and $\mathcal{P}_0$ from Lemma 4(1) (under $\mathcal{P}_j$, $\mathbb{E}[x_{i, j}] = \frac{1}{2} + \alpha$ and $\mathbb{E}[x_{i, j'}] = \frac{1}{2}$ for $j' \ne j$). By Lemmas 1, 2, and 4(1), the chain rule + tensorization of KL divergence, Pinsker's inequality, Jensen's inequality, and Lemma 2(3) (TV cost $2n\delta$):
$$\frac{1}{D} \sum_{j=1}^D D_{\mathrm{TV}}\!\left(\mathrm{Law}_j(W, \tilde{Y}_{1:n}),\; \mathrm{Law}_0(W, \tilde{Y}_{1:n})\right) \le 2n\delta + 2\alpha \sqrt{\frac{n \big(\varepsilon + k \ln(en) + 1\big)}{D}}.$$
Under $\mathcal{P}_0$, $\hat{j}$ is independent of $j^* \sim \mathrm{Unif}([D])$, so $\Pr_{\mathcal{P}_0}[\hat{j} = j^*] = \frac{1}{D}$. By data processing,
$$\Pr_{j^*,\; X \sim \mathcal{P}_{j^*}^n}[\hat{j} = j^*] \le \frac{1}{D} + 2n\delta + 2\alpha \sqrt{\frac{n \big(\varepsilon + k \ln(en) + 1\big)}{D}}.$$
- **Distributional case (error $< \alpha$):** Under $\mathcal{P}_{j^*}$, every $j \ne j^*$ has additive error *exactly* $\alpha$, so any output with error strictly less than $\alpha$ must satisfy $\hat{j} = j^*$. Thus $\mathrm{LHS} \ge \frac{2}{3} > \frac{1}{2}$.
- **Empirical case (error $\le \frac{\alpha}{2}$):** When $\alpha \ge 4\sqrt{\frac{\ln(6D)}{n}}$, Hoeffding's inequality gives $\Pr[\bar{x}_{j^*} \le \frac{1}{2} + \frac{3\alpha}{4}] \le e^{-n\alpha^2/8} \le (6D)^{-2}$ and similarly $\Pr[\bar{x}_j \ge \frac{1}{2} + \frac{\alpha}{4}] \le (6D)^{-2}$ for each $j \ne j^*$. A union bound over $[D]$ guarantees that with probability $\ge 1 - \frac{D}{36D^2} > \frac{5}{6}$, $\bar{x}_{j^*} - \max_{j \ne j^*} \bar{x}_j > \frac{\alpha}{2}$ strictly, forcing $\hat{j} = j^*$ whenever the algorithm achieves error $\le \frac{\alpha}{2}$. Hence $\mathrm{LHS} \ge \frac{2}{3} - \frac{1}{6} = \frac{1}{2}$.

Since $D \ge 16$ ($\frac{1}{D} \le \frac{1}{16}$) and $\delta \le \frac{1}{16n}$ ($2n\delta \le \frac{1}{8}$), we obtain
$$2\alpha \sqrt{\frac{n \big(\varepsilon + k \ln(en) + 1\big)}{D}} \ge \frac{1}{2} - \frac{1}{16} - \frac{1}{8} = \frac{5}{16} > \frac{1}{4} \quad \Longrightarrow \quad n \alpha^2 \big(\varepsilon + k \ln(en) + 1\big) \ge \frac{D}{64}. \qquad \blacksquare$$

**Corollaries of Theorem 2 (cf. CGKM Theorem 1.9):**
- **Exponential Sample-Complexity Separation ($\alpha = \frac{1}{4}$, $\varepsilon = \Theta(1)$):** Central pure $\varepsilon$-DP (Exponential Mechanism) needs $n_{\text{central}} = O(\log D)$, while single-round $\mathrm{polylog}(n)$-message shuffle DP requires $n_{\text{shuffle}} = \tilde{\Omega}(D)$.
- **Nearly Linear Empirical Error Separation ($D = n^2$, message-capped):** Central pure $\varepsilon$-DP achieves empirical error $\frac{2\ln(3D)}{\varepsilon n} = O(\frac{\log n}{\varepsilon n})$, whereas any single-round $k$-message $(\varepsilon, \delta)$-shuffle DP protocol with $k = o(n/\log n)$ suffers empirical error **$\frac{\alpha}{2} = \Omega(1)$** (capped at $0.25$ in our theorem) — a $\tilde{\Omega}(n)$ worst-case separation with respect to message count $k$. *(As with $d = n$, capping total communication at $\mathrm{polylog}(n)$ bits already rules out non-private protocols at $D = n^2$.)*

---

### Theorem 3 (Realizable Parity Learning — Self-Contained Re-Proof of CGKM Theorem 1.10)
*Let $\mathcal{X} = \{0, 1\}^d \times \{0, 1\}$, where $a_i \sim \mathrm{Unif}(\{0, 1\}^d)$ and $b_i = \langle a_i, s \rangle \bmod 2$ for $s \sim \mathrm{Unif}(\{0, 1\}^d)$. Any (non-robust, asymmetric, public-coin) single-round $k$-message $(\varepsilon, \delta)$-shuffle DP protocol ($\delta \in [0, \frac{1}{8n}]$, $d \ge 4$) recovering $s$ with probability $\ge \frac{2}{3}$ satisfies*
$$n (\Gamma + 1) \ge 2^{d - 1} \quad \Longrightarrow \quad n \ge \frac{2^{(d-2)/(k+1)}}{e^{1 + \varepsilon/(k+1)}} = \Omega\!\left(2^{d/(k+1)} e^{-1 - \varepsilon/(k+1)}\right).$$
*In particular, for $k = O(\log^c n)$, $n \ge \exp\!\big(\Omega(d^{1/(c+1)})\big)$, vs. $n_{\text{central}} = O(d/\varepsilon)$ in pure central DP (and $O(d\log(1/\delta)/\varepsilon)$ in polynomial-time central $(\varepsilon, \delta)$-DP).*

**Attribution:** Same bound as **CGKM (ITCS 2021, Theorem 1.10)**, presented here with our unified public-coin $\mathcal{Q}$-redistribution clipping.

**Proof.**
By Lemmas 1 and 2, for each public coin $w$ and user $i$, $\mu_{w, a, b}^{(i)}(y) \le (\Gamma + 1) q_w(y)$ pointwise, and Lemma 2(3) gives TV approximation error $\le n\delta$. Write $M_{s, w}^{(i)}(y) = 2^{-d}\sum_a \mu_{w, a, \langle a, s \rangle}^{(i)}(y)$ and $M_{\text{null}, w}^{(i)}(y) = 2^{-d}\sum_a \frac{\mu_{w, a, 0}^{(i)}(y) + \mu_{w, a, 1}^{(i)}(y)}{2}$. Define $f_y(a) := \frac{\mu_{w, a, 0}^{(i)}(y) - \mu_{w, a, 1}^{(i)}(y)}{2}$. Then $M_{s, w}^{(i)}(y) - M_{\text{null}, w}^{(i)}(y) = 2^{-d}\sum_a (-1)^{\langle a, s \rangle} f_y(a) = \widehat{f_y}(s)$. Since $|f_y(a)| \le \frac{(\Gamma + 1) q_w(y)}{2}$ and $|f_y(a)| \le \frac{\mu_{w, a, 0}^{(i)}(y) + \mu_{w, a, 1}^{(i)}(y)}{2}$, Parseval's identity yields:
$$\sum_{s \in \{0, 1\}^d} \big(M_{s, w}^{(i)}(y) - M_{\text{null}, w}^{(i)}(y)\big)^2 = \frac{1}{2^d} \sum_a f_y(a)^2 \le \frac{(\Gamma + 1) q_w(y)}{2}\, M_{\text{null}, w}^{(i)}(y).$$
Dividing by $M_{\text{null}, w}^{(i)}(y)$ and integrating over $\mathcal{Y}$ gives $\sum_s \chi^2(M_{s, w}^{(i)} \,\|\, M_{\text{null}, w}^{(i)}) \le \frac{\Gamma + 1}{2}$ for every $w, i$. Averaging over $W$ and $s \sim \mathrm{Unif}(\{0, 1\}^d)$, tensorizing KL over $n$ users, and applying Pinsker + Jensen + triangle inequality (TV cost $2n\delta$):
$$\Pr[\hat{s} = s] \le 2^{-d} + 2n\delta + \sqrt{\frac{n(\Gamma + 1)}{4 \cdot 2^d}}.$$
With $\Pr[\hat{s} = s] \ge \frac{2}{3}$, $d \ge 4$ ($2^{-d} \le \frac{1}{16}$), and $2n\delta \le \frac{1}{4}$, we get $\sqrt{\frac{n(\Gamma + 1)}{4 \cdot 2^d}} \ge \frac{2}{3} - \frac{5}{16} = \frac{17}{48}$, hence $n(\Gamma + 1) \ge 4 \cdot \frac{289}{2304} \cdot 2^d > \frac{1}{2} \cdot 2^d = 2^{d-1}$. Since $\Gamma + 1 \le 2\Gamma \le 2 e^\varepsilon (en)^k$, we obtain $n^{k+1} \ge 2^{d-2} e^{-k - \varepsilon}$, completing the proof. $\blacksquare$

---

## 5. Regime B ($|\mathcal{X}| = \mathrm{poly}(n)$), Universality, and Formal Barriers

### 5.1 Impact of Shuffle Universality on Regime B
**Bitansky–Erabelli–Garg–Ishai (STOC 2026, ePrint 2025/1442)** construct statistically secure additive randomized encodings (AREs) for all functions, proving that any Central-DP mechanism can be simulated in the shuffle model with essentially the same utility when communication/message count is not bounded to $\mathrm{polylog}(n)$. Follow-up work (**Wei–Singh–Agrawal–Zikas, ePrint 2026/1239**) studies balanced AREs in the computational setting to optimize per-user communication.

This reframes **Regime B** (whether there exists a *single* $O(\log n)$-bit-input task on $|\mathcal{X}| = \mathrm{poly}(n)$, such as Distinct Elements $F_0$ on $[n^2]$, separating Central DP from *non-robust* $\mathrm{polylog}(n)$-message, $\mathrm{polylog}(n)$-bit shuffle DP uniformly across all $c \ge 1$):
- Without bounding per-user messages/communication, **no separation exists** (STOC 2026).
- With *robustness* to constant-fraction user dropouts, **Balcer–Cheu–Joseph–Mao (SODA 2021)** and **Cheu–Ullman (STOC 2021)** prove an $\Omega(\sqrt{n})$ lower bound for $F_0$ via pan-privacy.
- For **non-robust $\mathrm{polylog}(n)$-message, $\mathrm{polylog}(n)$-bit** protocols on $|\mathcal{X}| = \mathrm{poly}(n)$, we leave Regime B **unresolved here**: closing it requires either (a) analyzing whether statistical/balanced ARE constructions can be compiled into $\mathrm{polylog}(n)$ messages per user for $F_0$-like tasks, or (b) developing non-robust lower-bound techniques that bypass the two barriers below.

### Theorem 4 (Barriers for Domination and Pan-Privacy Reductions on $|\mathcal{X}| = \mathrm{poly}(n)$)
1. **(The Domination Barrier; cf. CGKM §1.4):** *For any domain $\mathcal{X}$ with $|\mathcal{X}| = \mathrm{poly}(n)$ and any $k = \omega(1)$ (in particular $k = \mathrm{polylog}(n)$), the non-private identity randomizer $R(x) = x$ is vacuously $(\Gamma, 0)$-dominated by $\mathcal{Q} = \mathrm{Unif}(\mathcal{X})$ once $\Gamma = e^\varepsilon \binom{nk}{k} \ge |\mathcal{X}|$ (which holds for all large $n$ since $\Gamma = n^{\omega(1)}$). Consequently, **no** lower bound that passes from the shuffled multiset $H(X)$ to unshuffled $(Y_1, \dots, Y_n)$ using only per-user $(\Gamma, \delta)$-domination can prove any non-trivial separation on $|\mathcal{X}| = \mathrm{poly}(n)$ for $k = \omega(1)$.*
2. **(The Non-Robustness Barrier — Asymmetric Counterexample to Pan-Privacy Reductions):** *Let $n$ be even, $\mathcal{X} = \{0, 1\}$, and consider the asymmetric 2-message shuffle protocol where users $1, \dots, n/2$ each send their raw bit $x_i$ ($1$ message, zero noise), while users $n/2 + 1, \dots, n$ each send $x_i$ together with an independent uniform dummy bit $d_i \sim \mathrm{Bern}(1/2)$ ($2$ messages). Then:*
   - *For every constant $\varepsilon > 0$ and every even $n \ge \frac{8}{e^\varepsilon - 1}$, the full $n$-user protocol is $(\varepsilon, \delta)$-shuffle DP for every $\delta \ge \exp(-c_\varepsilon^2 n / 4) = 2^{-\Omega(n)}$, where $c_\varepsilon := \frac{e^\varepsilon - 1}{2(e^\varepsilon + 1)} > 0$.*
   - *Yet on the $n/2$-user subset $\{1, \dots, n/2\}$ (a constant $1/2$ fraction of users, exceeding the $1/3$ surviving fraction required by Balcer–Cheu–Joseph–Mao's robust-to-pan-privacy reduction), the shuffled output reveals the exact noiseless sum $\sum_{i=1}^{n/2} x_i$, which has **zero privacy** ($\delta = 1$ for every finite $\varepsilon'$).*

**Proof of Theorem 4(2).**
The total message count is deterministically $3n/2$, so the shuffled histogram is in bijection with the total count of $1$s: $S(X) = \sum_{i=1}^n x_i + B$, where $B = \sum_{i=n/2+1}^n d_i \sim \mathrm{Bin}(m, 1/2)$ with $m = n/2$. Flipping a single $x_i$ shifts $S(X)$ by $\pm 1$. By symmetry of $\mathrm{Bin}(m, 1/2)$, the exact hockey-stick divergence in both directions is
$$\delta_{\text{exact}}(\varepsilon) = \sum_{s=0}^{m} \Big(\Pr[B = s] - e^\varepsilon \Pr[B = s + 1]\Big)_+.$$
A term is positive if and only if $\frac{\Pr[B = s]}{\Pr[B = s + 1]} = \frac{s + 1}{m - s} > e^\varepsilon$, i.e.,
$$s > t := \frac{e^\varepsilon m - 1}{1 + e^\varepsilon} = \frac{m}{2} + \frac{(e^\varepsilon - 1) m - 2}{2(e^\varepsilon + 1)}.$$
Whenever $n \ge \frac{8}{e^\varepsilon - 1}$ (so $m \ge \frac{4}{e^\varepsilon - 1}$), we have $(e^\varepsilon - 1) m - 2 \ge \frac{1}{2}(e^\varepsilon - 1) m$, hence $t \ge \frac{m}{2} + \frac{c_\varepsilon}{2} m$. By Hoeffding's inequality,
$$\delta_{\text{exact}}(\varepsilon) \le \Pr[B > t] \le \Pr\!\left[B \ge \frac{m}{2} + \frac{c_\varepsilon}{2} m\right] \le \exp\!\left(-2 \left(\frac{c_\varepsilon}{2}\right)^2 m\right) = \exp\!\left(-\frac{c_\varepsilon^2 n}{4}\right) = 2^{-\Omega(n)}.$$
Meanwhile, restricting to the $n/2$-user subset $\{1, \dots, n/2\}$ drops all dummy bits, exposing $\sum_{i=1}^{n/2} x_i$ deterministically (hockey-stick $\delta = 1$ for every $\varepsilon' < \infty$). $\blacksquare$

*Remark (Why symmetric i.i.d. dummy-bit protocols do NOT defeat constant-fraction robustness):* In contrast to the asymmetric example above, a symmetric protocol in which every user independently adds a dummy bit with probability $p = \Theta(\log(1/\delta)/n)$ still retains $\Theta(\log(1/\delta))$ dummies on any constant-fraction subset (such as the $1/3$ fraction required by Balcer–Cheu–Joseph–Mao), degrading privacy only from $\delta$ to $\delta^{\Omega(1)}$ rather than collapsing it. Thus non-robustness reductions fail specifically due to asymmetry (or non-i.i.d. correlation across users), not symmetric Poisson-type dummy noise.

---

## 6. Self-Adversarial Audit

1. **Counterattack 1 — Vector-IKOS Split-and-Mix:** *Can $n$ users beat Theorem 1 by running IKOS additive secret sharing (Ishai–Kushilevitz–Ostrovsky–Sahai, FOCS 2006) on the entire $d$-dimensional vector $x_i + \eta_i \in \mathbb{Z}_q^d$ using $k = O(\log n)$ messages of $d \log q$ bits each?*
   - **Resolution:** No. The group size is $|\mathbb{G}| = q^d$. Among $nk$ shuffled vector-messages, there are only $\binom{nk}{k} \le (en)^k$ candidate $k$-tuples, while the probability a spurious $k$-tuple sums into the valid signal set decays exponentially in $d$. When $d \gg k \log n$, the expected number of spurious $k$-tuples is $\ll 1$, allowing full-dataset recovery with probability $1 - o(1)$. Thus Vector-IKOS requires $k = \Omega(d/\log n)$ messages, matching Theorem 1 up to a $\log q$ factor (and Lemma 1 is the formal contrapositive of this attack; verified numerically in `verify.py` Section 5).
2. **Counterattack 2 — Public Randomness, Variable Message Counts $k_i \le k$, and Asymmetric Users:**
   - **Resolution:** Padding to exact size $k$ with $\bot \notin \mathcal{M}$ is a deterministic post-processing of $H(X; W)$. Lemma 1 requires no symmetry across users and yields $\mathbb{E}_W[\rho_{W, x}^{(i)}] \le \delta$ for public-coin protocols. Crucially, even when individual public-coin realizations $w$ have $\rho_{w, x}^{(i)} > \delta$ (which occurs frequently in random public-coin protocols; see `verify.py` Section 4B), Lemma 2's $\mathcal{Q}$-redistribution guarantees **pointwise** $(\Gamma + 1, 0)$-domination for every $w$, while only $\mathbb{E}_W[\rho_{W, x}^{(i)}] \le \delta$ enters the TV bound.
   - *Caveat:* Our $k$ is a worst-case (or high-probability) per-user message cap; protocols bounding only $\mathbb{E}[k_i] \le k$ with heavy tails require a truncation step.
3. **Counterattack 3 — Division-by-Zero / $\delta$-Tail Singularities in $\chi^2$:**
   - **Resolution:** Completely eliminated by Lemma 2 ($\mathcal{Q}$-redistribution): $\mu_{w, x} \le (\Gamma + 1) \mathcal{Q}_w$ is a pure domination bound with no $\star$-atom and no $+1/e$ remainder. On $\mathcal{Y}$, $q_w(y) = 0 \implies \mu_{w, x}(y) = 0$, and $\pi_\theta(z) > 0$ everywhere ensures $M_{\theta, w}(y) = 0 \implies M_{\theta^{\oplus j}, w}(y) = 0$.
4. **Counterattack 4 — Communication-Cap Fairness, Quantifiers, and Universality:**
   - **Resolution:** Audited upfront in Section 1.1 and Section 5. Without a message cap, Bitansky–Erabelli–Garg–Ishai (STOC 2026) rule out non-robust separations. Under a message cap alone, $d = n$ and $D = n^2$ give uniform separations, but under a joint $\mathrm{polylog}(n)$ *bit-communication* cap those inputs do not fit; Theorem 1 Corollary 3 ($d = \Theta((\log n)^{c+1})$) gives a genuinely communication-fair $\tilde{\Omega}(\sqrt{n})$ separation for each fixed $c \ge 1$, while the uniform short-input Regime B remains unresolved.

---

## 7. Numerical Verification Summary (`verify.py`)

We implemented and executed a zero-dependency verification script at [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-15/verify.py) (`python3 verify.py`, exit code `0`, all assertions passed):

1. **Unbiased Level-1 Inequality (Lemma 3.1):** Tested **771** functions across $D \in \{4, 6, 8\}$: **0 violations**; max LHS/RHS ratio $= 0.722756$ (subcube theoretical ratio $\frac{1}{2\ln 2} = 0.721348$).
2. **Biased-Product Level-1 Inequality (Lemma 3.2):** Tested **2,750** $(\theta, \gamma, f)$ tuples across $\gamma \in \{0.05, 0.1, 0.2, 0.25\}$: **0 violations**; max LHS/RHS ratio $= 0.813972$ (constant $\frac{512}{9} = 56.8889 < 57$).
3. **$\mathcal{Q}$-Redistribution Clipping & $\chi^2$ Contraction (Lemmas 2 & 4, Theorem 3):** Tested random, adversarial-tail, large-$\rho$ (public-coin slice $\delta = 0.4$), and **extremal subcube/identity channels**: **0 violations**, reaching max ratios **$0.7187$** on Selection (theory limit $0.7213$), **$0.6037$** on Assouad Mean Estimation, and **$0.9846$** on Parity (near-tight $1.0$).
4. **Non-Vacuous Exact Domination Checks (Lemma 1):**
   - *4A (Noiseless $k$-share IKOS + uniform dummy user, $n = 2$, $p > \Gamma$):* Exact enumeration matches all regimes with genuinely positive domination excess approaching $\delta_{\text{exact}}$:
     - $(k=2, p=5, \varepsilon=0, \Gamma=6)$: $\delta_{\text{exact}} = 0.464000$, excess $= 0.000000$ (PASS)
     - $(k=2, p=11, \varepsilon=0, \Gamma=6)$: $\delta_{\text{exact}} = 0.661157$, excess $= 0.545455$ (PASS)
     - $(k=2, p=31, \varepsilon=0, \Gamma=6)$: $\delta_{\text{exact}} = 0.854621$, excess $= 0.838710$ (PASS)
     - $(k=2, p=43, \varepsilon=0, \Gamma=6)$: $\delta_{\text{exact}} = 0.892098$, excess $= 0.883721$ (PASS)
     - $(k=2, p=43, \varepsilon=1, \Gamma=16.31)$: $\delta_{\text{exact}} = 0.889057$, excess $= 0.683921$ (PASS)
     - $(k=3, p=11, \varepsilon=0, \Gamma=20)$: $\delta_{\text{exact}} = 0.376576$, excess $= 0.000000$ (PASS)
   - *4B (Asymmetric public-coin protocols):* Tested **300** random asymmetric public-coin 2-message protocols ($n=2, k=2, |\mathcal{M}|=5, |\mathcal{W}|=2, \varepsilon \in \{0, 0.1, 0.5\}$): **0 violations** (max $\mathbb{E}_W[\rho]/\delta = 0.9871$); pointwise $\rho_{w, x} > \delta$ occurred **49 times**, empirically confirming the necessity of Lemma 2's $\mathcal{Q}$-redistribution clipping for public-coin protocols.
5. **Vector-IKOS Subset-Sum Attack:** Simulated $n=12, k=2, q=5$ over 200 trials: exact full-dataset recovery jumps from $0.0\%$ ($d=2$) $\to 35.5\%$ ($d=6$) $\to 99.5\%$ ($d=12$) $\to \mathbf{100.0\%}$ ($d=20$).
6. **Asymmetric Non-Robustness Barrier (Theorem 4.2):** Exact hockey-stick divergence at $\varepsilon = 1.0$ decays exponentially as $n$ grows: $\delta_{\text{exact}} = 5.240 \times 10^{-5}$ ($n=100$), $8.003 \times 10^{-8}$ ($n=200$), $4.346 \times 10^{-13}$ ($n=400$), while the $n/2$-user prefix has exact $\delta = 1.0$.
7. **Quantitative Separation Scaling ($\varepsilon = 1, \delta = \frac{1}{16n}$, replacement adjacency — all rows reported):**

| $n$ | $k$ | Task | Central DP err | Shuffle LB err | Ratio |
|---:|---:|---|---:|---:|---:|
| $10^6$ | $20$ | VecMean emp $\ell_2$ ($d = n$) | $1.160 \times 10^{-2}$ | $1.321 \times 10^{-3}$ | $0.1\times$ *(pre-asymptotic)* |
| $10^6$ | $20$ | VecMean polylog-bit ($d = O(\log^2 n)$) | $8.777 \times 10^{-3}$ | $1.000 \times 10^{-3}$ | $0.1\times$ *(pre-asymptotic)* |
| $10^6$ | $398$ | AttrSel emp $\le \alpha/2$ ($D = n^2$) | $5.746 \times 10^{-5}$ | $2.500 \times 10^{-1}$ | $4{,}350.9\times$ |
| $10^9$ | $30$ | VecMean emp $\ell_2$ ($d = n$) | $4.356 \times 10^{-4}$ | $8.926 \times 10^{-4}$ | $2.0\times$ |
| $10^9$ | $30$ | VecMean polylog-bit ($d = O(\log^2 n)$) | $1.543 \times 10^{-5}$ | $3.162 \times 10^{-5}$ | $2.0\times$ |
| $10^9$ | $894$ | AttrSel emp $\le \alpha/2$ ($D = n^2$) | $8.509 \times 10^{-8}$ | $2.500 \times 10^{-1}$ | $2.94 \times 10^6\times$ |
| $10^{12}$ | $40$ | VecMean emp $\ell_2$ ($d = n$) | $1.565 \times 10^{-5}$ | $6.738 \times 10^{-4}$ | $43.0\times$ |
| $10^{12}$ | $40$ | VecMean polylog-bit ($d = O(\log^2 n)$) | $2.323 \times 10^{-8}$ | $1.000 \times 10^{-6}$ | $43.0\times$ |
| $10^{12}$ | $1590$ | AttrSel emp $\le \alpha/2$ ($D = n^2$) | $1.127 \times 10^{-10}$ | $2.500 \times 10^{-1}$ | $2.22 \times 10^9\times$ |

*(Note: At $n = 10^6$, the explicit constant $1920$ in Theorem 1(2) leaves the Vector Mean Estimation ratio at $0.1\times$; the $\tilde{\Omega}(\sqrt{n})$ asymptotic separation crosses $1\times$ before $n = 10^9$ and reaches $43.0\times$ at $n = 10^{12}$, identically for both $d = n$ and polylog-bit $d = O(\log^2 n)$. For empirical Attribute Selection, the lower bound is $\alpha/2 \le 0.250$, correcting the factor-of-2 error in the earlier draft.)*

---

## 8. References

1. **Acharya, J., Canonne, C. L., Sun, Z., & Tyagi, H.** (2020). *Unified lower bounds for interactive high-dimensional estimation under information constraints.* arXiv:2010.06562.
2. **Asi, H., Feldman, V., Nelson, J., Nguyen, H. L., Talwar, K., & Zhou, S.** (2024). *Private vector mean estimation in the shuffle model: Optimal rates require many messages.* ICML 2024 (PMLR v235), arXiv:2404.10201.
3. **Balcer, V., Cheu, A., Joseph, M., & Mao, J.** (2021). *Connecting robust shuffle privacy and pan-privacy.* SODA 2021, arXiv:2004.09481.
4. **Beimel, A., Haitner, I., Nissim, K., & Stemmer, U.** (2020). *On the round complexity of the shuffle model.* arXiv:2009.13510.
5. **Bitansky, N., Erabelli, S., Garg, R., & Ishai, Y.** (2026). *Shuffling is universal: Statistical additive randomized encodings for all functions.* STOC 2026, IACR ePrint 2025/1442.
6. **Chen, L., Ghazi, B., Kumar, R., & Manurangsi, P.** (2021). *On distributed differential privacy and counting distinct elements.* ITCS 2021, arXiv:2009.09604.
7. **Cheu, A., & Ullman, J.** (2021). *The limits of pan privacy and shuffle privacy for learning and estimation.* STOC 2021, arXiv:2009.08000.
8. **Ishai, Y., Kushilevitz, E., Ostrovsky, R., & Sahai, A.** (2006). *Cryptography from anonymity.* FOCS 2006.
9. **Wei, Y., Singh, J., Agrawal, A., & Zikas, V.** (2026). *Balanced additive randomized encodings for shuffle differential privacy.* IACR ePrint 2026/1239.
