# Open Problem #10: Tight Worst-Case Error for Turnstile Count-Distinct Under Continual Observation

**Verdict:** `NEW LOWER-BOUND BARRIER & STRUCTURAL REDUCTIONS` *(the event-level $(\varepsilon,\delta)$-DP gap $\theta \in [1/4, 1/3]$ remains open; our main new contributions are (i) **Theorem 3**, a universal $\tilde{O}(T^{1/4}/\varepsilon)$ **Phase-2-output barrier** ruling out all oblivious two-phase lower-bound reductions—extended to $\tilde{O}((TK)^{1/4}/\varepsilon)$ over $K$ interleaved phases—and (ii) **Theorem 4**, an exact reduction of breaking $T^{1/3}$ to the small-universe core $\mathcal{P}(n, T)$ plus a sufficient condition via 1-item unbiased presence $\mathcal{A}_1$, alongside an instance-wise tail-flippancy analysis of JKRSS'23 Alg. 3 unifying max- and total-flippancy bounds)*

---

## 1. Executive Summary, Literature Landscape & Before vs. After

### Literature Landscape (2023–2026)
Before stating our contributions, we clarify the exact state of the art for continual-observation turnstile count-distinct:
- **Worst-case approximate $(\varepsilon,\delta)$-DP upper bound:** **Jain–Kalemaj–Raskhodnikova–Sivakumar–Smith (NeurIPS 2023, arXiv:2306.06723; hereafter JKRSS'23)** already achieve purely additive error $\tilde{O}(T^{1/3}/\varepsilon^{2/3})$ under item-level (hence also event-level) $(\varepsilon,\delta)$-DP (Theorems 1.5, 3.2, 3.10; building on checkpoint batching from Jain et al., ICML 2023). The $\tilde{O}(T^{1/2})$ bound cited in older summaries corresponds to **pure $\varepsilon$-DP** ($\delta = 0$) or naive per-step Gaussian noise.
- **Pure $\varepsilon$-DP ($\delta = 0$):** Tight at $\tilde{\Theta}(\sqrt{T/\varepsilon})$ in the worst case—**JKRSS'23 (Theorem 1.7)** proves the $\Omega(\sqrt{T/\varepsilon})$ lower bound, and **Henzinger–Sricharan–Steiner (APPROX/RANDOM 2024, arXiv:2408.11637; hereafter HSS'24, Theorem 1)** achieves $\tilde{O}(\sqrt{K/\varepsilon}) \le \tilde{O}(\sqrt{T/\varepsilon})$ where $K \le T$ is total flippancy.
- **Item-level $(\varepsilon,\delta)$-DP & Output-Determined Barrier:** Under item-level $(\varepsilon,\delta)$-DP, the minimax worst-case error is tight at $\tilde{\Theta}(T^{1/3})$ (**JKRSS'23, Theorem 1.7**). Crucially, **HSS'24 (Theorem 7)** establishes a nontrivial **upper-bound barrier** for event-level DP: every *output-determined* event-level mechanism (whose behavior depends only on the true output sequence rather than underlying multiplicities) inherits the item-level $\tilde{\Omega}(T^{1/3})$ lower bound.
- **Recent 2024–2026 progress:** Subsequent work improves space (**Cummings–Epasto–Mao–Mukherjee–Ou–Zhong 2025**, arXiv:2505.23682), extends continual observation to fully dynamic graphs and turnstile streams (**Raskhodnikova–Steiner**, arXiv:2409.17623; **Aryanfard–Henzinger–Saulpic–Sricharan 2025**, arXiv:2512.15981), improves constant/polylog accuracy via matrix factorization (**Andersson–Jain–Sivakumar 2026**, arXiv:2601.02257), or circumvents the additive gap via multiplicative error (**Aamand–Chen–Silwal 2026**, arXiv:2602.10360, who explicitly note closing $T^{1/4}$ vs. $T^{1/3}$ as "a challenging open problem").
- **Open Frontier:** Closing the purely additive event-level $(\varepsilon,\delta)$-DP worst-case exponent **$\theta \in [1/4, 1/3]$** remains open.

### Main Contributions
1. **Centerpiece — Universal Two-Phase & $K$-Phase Lower-Bound Barrier (Theorem 3, NEW):**
   - For **every** two-phase turnstile stream family $x = (x^{(1)}, x^{(2)})$ of length $T$ over an arbitrary universe $\mathcal{U}$ (arbitrary size $|\mathcal{U}|$ and arbitrary signed multiplicities), where $x^{(1)}$ contains all private events under event-level adjacency and $x^{(2)}$ is any **oblivious** public query stream (fixed independently of the mechanism's internal randomness), there exists an event-level $(\varepsilon,\delta)$-DP mechanism achieving additive error **on all Phase-2 outputs**:
     $$\max_{t \in \text{Phase } 2} |\hat{D}_t - D_t(x)| \;=\; \tilde{O}\!\left(\frac{T^{1/4}}{\varepsilon}\right).$$
   - The barrier is strictly about **Phase-2 outputs** (bounding Phase-1 outputs would solve the full open problem, by taking Phase 2 empty). Consequently, **no** oblivious two-phase reduction that evaluates error only on Phase-2 outputs (generalizing JKRSS'23's Hadamard/fingerprinting reduction) can ever prove an event-level lower bound above $\tilde{\Omega}(T^{1/4})$.
   - **Interleaved $K$-phase extension:** When private events and oblivious public queries interleave across $K$ phases (with public phase boundaries), collapsing each private phase into a single synthetic increment in the low-public-activity Binary Tree and snapshotting threshold arrays at the $K$ private-phase boundaries achieves $\tilde{O}((T K)^{1/4}/\varepsilon)$ across **all public-query timesteps** (matching $T^{1/4}$ at $K = 1$ and reaching $T^{1/3}$ at $K = T^{1/3}$).
2. **Reduction to Small-Universe Core $\mathcal{P}(n, T)$ & Sufficient Condition via 1-Item Presence $\mathcal{A}_1$ (Theorem 4, NEW):**
   - Using zero-suppressed per-item AboveThreshold to release private activation times $\{s_u\}$ (with zero $|\mathcal{U}|$-dependence via a TV-coupling proof) and splitting streams at the **released** times $s_u$ with fixed-length unary state handoff, we prove:
     - **(Part 1 — Exact Reduction):** Breaking $T^{1/3}$ for arbitrary-universe turnstile count-distinct reduces completely to solving the fixed-universe subproblem $\mathcal{P}(n, T)$ with error $\tilde{O}(n^\gamma T^\eta)$ where $\frac{\gamma}{3} + \eta < \frac{1}{3}$ (i.e., error $o(n)$ at $n = T^{1/3}$).
     - **(Part 2 — Sufficient Condition):** Any 1-item online event-level $(\varepsilon,\delta)$-DP unbiased presence estimator $\mathcal{A}_1$ with sub-Gaussian scale $M(T) = \tilde{O}(T^\alpha/\varepsilon^c)$ yields error $\tilde{O}(T^{1/4 + \alpha/2})$ for arbitrary turnstile streams—breaking $T^{1/3}$ for any $\alpha < 1/6$ and achieving optimal $\tilde{O}(T^{1/4})$ if $\alpha = 0$.
3. **Sharpened Instance-Wise Tail-Flippancy Analysis of JKRSS'23 Alg. 3 (Theorems 1A–1C):**
   - Theorems 1A and 1B give self-contained presentations of known $\tilde{O}(T^{1/3}/\varepsilon^{2/3})$ (approx. DP) and $\tilde{O}(\sqrt{T/\varepsilon})$ (pure DP) upper bounds (**JKRSS'23** Algs. 1 & checkpoint batching; **HSS'24** Thm. 1).
   - For **JKRSS'23 Algorithm 3** (dyadic copies of online flippancy truncation + AboveThreshold on heavy-item counts $N_t^{\mathrm{flip}}(w)$), **Theorem 1C** establishes an explicit simultaneous per-timestep **tail-flippancy bound**:
     $$|\hat{D}_t - D_t(x)| \;=\; \tilde{O}\!\left(W_t^{\mathrm{flip},*}(x) + \frac{1}{\varepsilon}\right), \qquad W_t^{\mathrm{flip},*}(x) := \min_{w \ge 1}\!\left(\frac{\sqrt{w}}{\varepsilon} + \left|\{u \in \mathcal{U} : f_t(u) > w\}\right|\right).$$
     As an immediate corollary, **one** adaptive mechanism simultaneously recovers **JKRSS'23's max-flippancy bound** $\tilde{O}(\sqrt{w_{\max}(t)}/\varepsilon)$ and **HSS'24's total-flippancy bound** $\tilde{O}(K_t^{1/3}/\varepsilon^{2/3})$ (where $K_t = \sum_u f_t(u)$), while strictly improving on skewed streams (e.g., $k \ll T^{1/3}$ heavy items each flipping $\Theta(T/k)$ times and all other items flipping $O(1)$ times incur only $\tilde{O}(k + 1/\varepsilon)$ error).
4. **Partial Structural Evidence on Deconvolution & Non-Additive 1-Item Mechanisms (Theorem 5 & Remark 5.1):**
   - Exact 3-point Discrete Laplace deconvolution identity with closed-form variance $\mathrm{Var}(g(Z)) = \frac{q(1-q+q^2)}{(1-q)^3}$ (Theorem 5(1)), plus a heuristic calculation for checkpointed $d$-level trees under marginal unbiased deconvolution (Remark 5.1).
   - Rigorous Parity-Fourier bound $\min_{t \in [T]} |\mathbb{E}[(-1)^{Z_t}]| \le \frac{\sinh(\varepsilon/2) e^{T\varepsilon/2}}{\sqrt{T}}$ (giving $O(\varepsilon/\sqrt{T})$ in the **$T\varepsilon = O(1)$** regime; Theorem 5(2)), accompanied by an explicit small-parity counterexample showing why small parity alone does *not* rule out bounded deconvolution.
   - Explicit causal pure $O(\varepsilon)$-DP unbiased mechanism with $O(1/\varepsilon^4)$ variance (independent of $T$) restricted to the **toy family** $\{x(b), x'(b)\}$ (Theorem 5(3)).

### Before vs. After Comparison

| Regime / Aspect | Prior Art (2023–2026) | This Work |
|---|---|---|
| Worst-case pure additive UB (approx. $(\varepsilon,\delta)$-DP) | $\tilde{O}(T^{1/3}/\varepsilon^{2/3})$ (**JKRSS'23** Thm 1.5, 3.10); $\tilde{O}(K^{1/3}/\varepsilon^{2/3})$ (**HSS'24** Thm 1) | Self-contained derivations (Thms 1A–1B) + **simultaneous tail-flippancy analysis** $\tilde{O}(W_t^{\mathrm{flip},*}(x))$ of **JKRSS'23 Alg. 3** (Thm 1C) unifying max- and total-flippancy bounds |
| Worst-case pure additive UB (pure $\varepsilon$-DP) | Tight at $\tilde{\Theta}(\sqrt{T/\varepsilon})$ (**JKRSS'23** Thm 1.7; **HSS'24** Thm 1 gives $\tilde{O}(\sqrt{K/\varepsilon})$) | Self-contained checkpoint-batching derivation of $\tilde{O}(\sqrt{T/\varepsilon})$ (Thm 1A(2)) |
| Upper-bound barriers for event-level DP | Item-level $\tilde{\Theta}(T^{1/3})$ (**JKRSS'23** Thm 1.7); **HSS'24 Thm 7**: every *output-determined* event-level algorithm inherits $\tilde{\Omega}(T^{1/3})$ | Self-contained item-level proof (Thm 2), situated alongside **HSS'24 Thm 7** |
| Event-level $(\varepsilon,\delta)$-DP lower-bound barrier | $\Omega(T^{1/4})$ via two-phase Hadamard/fingerprinting (**JKRSS'23**) | **New Universal Phase-2 Barrier (Thm 3):** proves *no* oblivious two-phase reduction (measuring error on Phase-2 outputs) can beat $\tilde{O}(T^{1/4}/\varepsilon)$; $K$ interleaved phases give $\tilde{O}((TK)^{1/4}/\varepsilon)$ |
| Structural path to resolving event-level $\theta \in [1/4, 1/3]$ | Open without universe-size or 1-item reduction | **Exact reduction** to fixed-universe $\mathcal{P}(T^{1/3}, T)$ & **sufficient condition** via 1-item unbiased presence $\mathcal{A}_1$ (Thm 4); partial deconvolution / toy-family analysis (Thm 5) |

---

## 2. Formal Model & Definitions

Let $\mathcal{U}$ be an arbitrary universe and $T \in \mathbb{N}$ the stream horizon. A **turnstile stream** is a sequence $x = (x_1, \dots, x_T)$ with $x_t \in (\mathcal{U} \times \{+1, -1\}) \cup \{\bot\}$.
- **Multiplicity:** $c_t(u) := \sum_{s=1}^t \big(\mathbb{1}[x_s = (u, +1)] - \mathbb{1}[x_s = (u, -1)]\big)$, with $c_0(u) = 0$.
- **Strict vs. General Turnstile:** In the *strict* turnstile model, $c_t(u) \ge 0$ for all $u \in \mathcal{U}, t \in [T]$, and presence is $p_t(u) := \mathbb{1}[c_t(u) > 0]$. In the *general* turnstile model, $c_t(u) \in \mathbb{Z}$, and presence is $p_t(u) := \mathbb{1}[c_t(u) \neq 0]$ (or threshold presence $\mathbb{1}[c_t(u) > 0]$). Theorems 1A–1C apply identically under both conventions; in Theorem 3, the $\mathbb{1}[c_t(u) \neq 0]$ convention increases the threshold-array $\ell_2$-sensitivity by a constant factor of $\sqrt{2}$ (noted explicitly there). The target count-distinct sequence is $D_t(x) := \sum_{u \in \mathcal{U}} p_t(u)$.
- **Activity & Flippancy:**
  - Cumulative activity: $m_t(u) := \sum_{s=1}^t \mathbb{1}[x_s \in \{(u, +1), (u, -1)\}]$.
  - Cumulative flippancy: $f_t(u) := \sum_{s=1}^t \mathbb{1}[p_s(u) \neq p_{s-1}(u)]$, and total flippancy $K_t := \sum_{u \in \mathcal{U}} f_t(u)$. Note $f_t(u) \le m_t(u)$ always, and $K_t \le \sum_{u \in \mathcal{U}} m_t(u) \le t \le T$.
- **Adjacency:**
  - *Event-level (add/remove):* $x \sim_{\mathrm{ev}} x'$ if they differ at a single step $t^* \in [T]$ where one of $x_{t^*}, x'_{t^*}$ is $\bot$. (*Replacement* adjacency replaces $x_{t^*}$ with any $x'_{t^*}$, at add/remove distance $\le 2$.)
  - *Item-level (add/remove):* $x \sim_{\mathrm{item}} x'$ if $x'$ is obtained from $x$ by replacing all events touching a single item $u^* \in \mathcal{U}$ with $\bot$ (or vice versa). (*Item-level replacement* replaces all events of $u^*$ with events of $v^*$ or an arbitrary trajectory for $u^*$, at add/remove distance $\le 2$.)
- **Continual Observation DP:** An online mechanism $\mathcal{M}$ outputs $\hat{D}_t$ at step $t$ as a function of $(x_1, \dots, x_t)$ and internal randomness, and the full transcript $(\hat{D}_1, \dots, \hat{D}_T)$ is $(\varepsilon,\delta)$-DP with respect to neighboring streams.

---

## 3. Upper Bounds & Instance-Wise Tail-Flippancy Analysis

### Theorem 1A (Checkpoint Batching — Self-Contained Proof of Known Worst-Case Bounds)
*(Known bounds: approximate DP due to Jain et al. ICML'23 / JKRSS'23 Thm. 1.5, 3.10; pure DP matches JKRSS'23 Thm. 1.7 and HSS'24 Thm. 1.)*

For any turnstile stream $x$ of length $T$ (strict or general, unbounded flippancy), any $\varepsilon \in (0, 1]$, $\delta \in (0, 1/2)$, and $\beta \in (0, 1)$:
1. **Approximate $(\varepsilon,\delta)$-DP (item-level & event-level):** There is an online mechanism achieving with probability $\ge 1 - \beta$:
   $$\max_{t \in [T]} |\hat{D}_t - D_t(x)| \;=\; O\!\left(\left(\frac{T \ln(1/\delta) \ln(T/\beta)}{\varepsilon^2}\right)^{1/3}\right) \;=\; \tilde{O}\!\left(\frac{T^{1/3}}{\varepsilon^{2/3}}\right).$$
2. **Pure $\varepsilon$-DP ($\delta = 0$, item-level & event-level):** There is an online mechanism achieving with probability $\ge 1 - \beta$:
   $$\max_{t \in [T]} |\hat{D}_t - D_t(x)| \;=\; O\!\left(\left(\frac{T \ln(T/\beta)}{\varepsilon}\right)^{1/2}\right) \;=\; \tilde{O}\!\left(\frac{T^{1/2}}{\varepsilon^{1/2}}\right).$$

**Proof.** Fix block size $B \in [1, T]$ and checkpoints $t_k = kB$ for $k = 1, \dots, M = \lfloor T/B \rfloor$ (with $t_0 = 0, \tilde{D}_0 = 0$). At each checkpoint $t_k$, release $\tilde{D}_{t_k} = D_{t_k}(x) + Z_k$; for $t \in [t_k, t_{k+1})$, output $\hat{D}_t = \tilde{D}_{t_k}$.

*Privacy:* Under item-level (or event-level) add/remove adjacency affecting one item $u^*$, $|p_{t_k}(u^*) - p'_{t_k}(u^*)| \le 1$ at every checkpoint $k \in [M]$, while all $u \neq u^*$ are unchanged. Hence the checkpoint vector $v(x) = (D_{t_1}(x), \dots, D_{t_M}(x)) \in \mathbb{R}^M$ has $\ell_1$-sensitivity $\Delta_1(v) \le M$ and $\ell_2$-sensitivity $\Delta_2(v) \le \sqrt{M}$ (multiply by $2$ for replacement adjacency).
- Taking $Z_k \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \sigma^2)$ with $\sigma = \frac{\sqrt{2\ln(1.25/\delta)}\,\sqrt{M}}{\varepsilon}$ yields $(\varepsilon,\delta)$-DP by the Gaussian mechanism; all intermediate outputs are post-processing.
- Taking $Z_k \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Lap}(M/\varepsilon)$ yields pure $\varepsilon$-DP.

*Accuracy:* For any $t \in [T]$ with $t_k = \lfloor t/B \rfloor B$, each stream step changes $D_s(x)$ by at most $1$, so $|D_t(x) - D_{t_k}(x)| \le t - t_k < B$.
- For $(\varepsilon,\delta)$-DP, a union bound over $M \le T$ Gaussians gives $\max_k |Z_k| \le \sigma\sqrt{2\ln(2T/\beta)}$ w.p. $\ge 1-\beta$. Thus:
  $$\max_{t \in [T]} |\hat{D}_t - D_t(x)| \;\le\; B + \frac{2\sqrt{(T/B)\ln(1.25/\delta)\ln(2T/\beta)}}{\varepsilon}.$$
  Setting $B = \big\lceil (T \ln(1.25/\delta)\ln(2T/\beta) / \varepsilon^2)^{1/3} \big\rceil$ yields $O\!\big((T\ln(1/\delta)\ln(T/\beta)/\varepsilon^2)^{1/3}\big)$.
- For pure $\varepsilon$-DP, $\max_k |Z_k| \le \frac{T}{\varepsilon B}\ln(T/\beta)$ w.p. $\ge 1-\beta$; balancing $B = \sqrt{T\ln(T/\beta)/\varepsilon}$ yields $O(\sqrt{T\ln(T/\beta)/\varepsilon})$. $\blacksquare$

---

### Theorem 1B (Online Flippancy / Activity Truncation + Binary Tree)
*(Algorithm and worst-case / bounded-flippancy bounds are due to **JKRSS'23 Alg. 1 / Thm. 3.2 / Cor. 3.8**; see also **Andersson–Jain–Sivakumar 2026**, arXiv:2601.02257, for improved polylog/constant accuracy via matrix factorization.)*

For any threshold $w \ge 1$, define the online decomposition $p_t(u) = p_t^{L,\mathrm{flip}}(u) + p_t^{H,\mathrm{flip}}(u)$ by
$$p_t^{L,\mathrm{flip}}(u) := \mathbb{1}\!\left[p_t(u) = 1 \wedge f_t(u) \le w\right], \qquad p_t^{H,\mathrm{flip}}(u) := \mathbb{1}\!\left[p_t(u) = 1 \wedge f_t(u) > w\right],$$
and let $D_t^{L,\mathrm{flip}}(x) := \sum_u p_t^{L,\mathrm{flip}}(u)$ with first-difference stream $\Delta_t D^{L,\mathrm{flip}}(x) := D_t^{L,\mathrm{flip}}(x) - D_{t-1}^{L,\mathrm{flip}}(x)$. Then:
1. **Exact Binary Tree $\ell_2$-sensitivity:** Let $\mathrm{Tree}(\Delta D^{L,\mathrm{flip}}(x))$ be the dyadic partial-sum tree of depth $L = \lceil \log_2 T \rceil$ over $\Delta_1 D^{L,\mathrm{flip}}, \dots, \Delta_T D^{L,\mathrm{flip}}$. For any neighboring streams $x \sim x'$:
   - Under item-level add/remove: $\|\mathrm{Tree}(x) - \mathrm{Tree}(x')\|_2 \le \sqrt{(w+1)(L+1)}$.
   - Under event-level add/remove or item-level replace: $\|\mathrm{Tree}(x) - \mathrm{Tree}(x')\|_2 \le 2\sqrt{(2w+2)(L+1)}$.
   (Using cumulative activity $m_t(u) \le w$ in place of $f_t(u) \le w$ tightens the event-level add/remove factor from $2w+2$ to $w+2$, since the support of $u^*$ in $x$ and $x'$ differs in at most $1$ index.)
2. **Deterministic tail bound:** $0 \le D_t^{H,\mathrm{flip}}(x) \le N_t^{\mathrm{flip}}(w) := |\{u \in \mathcal{U} : f_t(u) > w\}| \le \frac{K_t}{w+1} \le \frac{t}{w+1}$.
3. **Worst-case error:** Releasing $D_t^{L,\mathrm{flip}}(x)$ via the Gaussian Binary Tree Mechanism and outputting $0$ for $D_t^{H,\mathrm{flip}}(x)$ is item-level $(\varepsilon,\delta)$-DP and satisfies, w.p. $\ge 1-\beta$:
   $$\max_{t \in [T]} |\hat{D}_t - D_t(x)| \;\le\; \frac{T}{w+1} + O\!\left(\frac{\sqrt{w}\,\log^{3/2}(T)\sqrt{\ln(1/\delta)\ln(T/\beta)}}{\varepsilon}\right).$$
   Setting $w = \Theta\!\big((T\varepsilon)^{2/3} / (\log T \cdot \ln^{1/3}(1/\delta)\ln^{1/3}(T/\beta))\big)$ recovers $\tilde{O}(T^{1/3}/\varepsilon^{2/3})$.

**Proof.** Fix item-level or event-level neighbors $x \sim x'$ differing on a single item $u^*$. For every $u \neq u^*$, $p_t^{L,\mathrm{flip}}(u)$ is identical in $x$ and $x'$. In any stream $x$, $p_t^{L,\mathrm{flip}}(u^*)$ can change value *only* at steps where $p_t(u^*) \neq p_{t-1}(u^*)$ (incrementing $f_t(u^*)$ by $1$) with $f_t(u^*) \le w + 1$, after which $p_t^{L,\mathrm{flip}}(u^*) \equiv 0$ permanently. Thus $\Delta_t p^{L,\mathrm{flip}}(u^*)$ has at most $w + 1$ nonzero entries in $x$, and at most $w + 1$ nonzero entries in $x'$. Consequently, $\Delta_t D^{L,\mathrm{flip}}(x) - \Delta_t D^{L,\mathrm{flip}}(x')$ has support size at most $w + 1$ (item-level add/remove, where $p' \equiv 0$) or $2w + 2$ (event-level add/remove / item-level replace).

Now consider any dyadic interval $I = [a, b]$ at level $\ell \in \{0, \dots, L\}$ of the binary tree. Its stored value is $S_I(x) = \sum_{t=a}^b \Delta_t D^{L,\mathrm{flip}}(x) = D_b^{L,\mathrm{flip}}(x) - D_{a-1}^{L,\mathrm{flip}}(x)$, so
$$S_I(x) - S_I(x') \;=\; \big(p_b^{L,\mathrm{flip}}(u^*) - p_b^{\prime L,\mathrm{flip}}(u^*)\big) - \big(p_{a-1}^{L,\mathrm{flip}}(u^*) - p_{a-1}^{\prime L,\mathrm{flip}}(u^*)\big).$$
Since $p_t^{L,\mathrm{flip}}(u^*) \in \{0, 1\}$, we have $|S_I(x) - S_I(x')| \le 1$ under item-level add/remove (as $p' \equiv 0$) and $\le 2$ in general. Moreover, $S_I(x) \neq S_I(x')$ only if $I$ contains at least one index in $\mathrm{supp}(\Delta D^{L,\mathrm{flip}}(x) - \Delta D^{L,\mathrm{flip}}(x'))$. Since intervals at a fixed level $\ell$ are pairwise disjoint, at most $w+1$ (resp. $2w+2$) intervals per level differ. Summing squared differences across all $L + 1$ levels gives the stated $\ell_2$-sensitivity bounds.

For accuracy, at each $t \in [T]$, the prefix sum $D_t^{L,\mathrm{flip}}(x)$ sums at most $L + 1$ dyadic nodes, each with independent Gaussian noise of variance $\sigma^2 = O(\frac{w L \ln(1/\delta)}{\varepsilon^2})$, so the total Gaussian noise at step $t$ has variance $O(\frac{w L^2 \ln(1/\delta)}{\varepsilon^2})$. A union bound over $t \in [T]$ adds $\sqrt{2\ln(2T/\beta)}$, giving $O(\frac{\sqrt{w}\log^{3/2}(T)\sqrt{\ln(1/\delta)\ln(T/\beta)}}{\varepsilon})$. Finally, $\sum_{u} f_t(u) = K_t \le t \implies N_t^{\mathrm{flip}}(w) \le \frac{K_t}{w+1} \le \frac{t}{w+1}$. $\blacksquare$

---

### Theorem 1C (Instance-Wise Per-Timestep Tail-Flippancy Analysis of JKRSS'23 Alg. 3)
*(Attribution: The mechanism below—dyadic copies of online flippancy truncation selected online by AboveThreshold on the heavy-item count—is essentially **Algorithm 3 of JKRSS'23**. Our contribution here is the explicit simultaneous per-timestep tail-flippancy guarantee below, which was implicit in JKRSS'23 Cor. 3.8 and unifies both max-flippancy and total-flippancy bounds in one mechanism.)*

Define the **prefix tail-flippancy complexity** of a stream $x$ at time $t \in [T]$:
$$W_t^{\mathrm{flip},*}(x) \;:=\; \min_{w \ge 1}\left(\frac{\sqrt{w}}{\varepsilon} + \left|\{u \in \mathcal{U} : f_t(u) > w\}\right|\right).$$
For any $\varepsilon \in (0, 1]$, $\delta \in (0, 1/2)$, and $\beta \in (0, 1)$, JKRSS'23 Algorithm 3 (Algorithm C below) is **item-level $(\varepsilon,\delta)$-DP**, requires **no prior knowledge** of flippancy or activity, and satisfies with probability $\ge 1-\beta$, **simultaneously for every $t \in [T]$**:
$$|\hat{D}_t - D_t(x)| \;=\; \tilde{O}\!\left(W_t^{\mathrm{flip},*}(x) + \frac{1}{\varepsilon}\right).$$

**Corollary 1C.1 (Simultaneous Recovery of JKRSS'23 and HSS'24 Bounds).** Let $w_{\max}(t) := \max_{u \in \mathcal{U}} f_t(u)$ and $K_t := \sum_{u \in \mathcal{U}} f_t(u) \le t$. Since $N_t^{\mathrm{flip}}(w_{\max}(t)) = 0$ and $N_t^{\mathrm{flip}}(w) \le K_t / (w + 1)$ for every $w \ge 1$ (balancing at $w = \max(1, \lfloor (K_t \varepsilon)^{2/3} \rfloor)$), Algorithm C simultaneously achieves at every step $t \in [T]$:
$$|\hat{D}_t - D_t(x)| \;=\; \tilde{O}\!\left(\min\!\left(\frac{\sqrt{w_{\max}(t)}}{\varepsilon},\;\; \frac{K_t^{1/3}}{\varepsilon^{2/3}} + \frac{1}{\varepsilon}\right)\right) \;\le\; \tilde{O}\!\left(\frac{T^{1/3}}{\varepsilon^{2/3}}\right),$$
recovering both JKRSS'23's max-flippancy bound and HSS'24's total-flippancy bound with a single mechanism, while strictly improving on skewed streams: e.g., when $k \ll T^{1/3}$ super-heavy items each flip $\Theta(T/k)$ times (respecting $\sum_u f_T(u) \le T$) and all other items flip $O(1)$ times, choosing $w = O(1)$ gives $W_t^{\mathrm{flip},*}(x) = O(k + 1/\varepsilon)$ versus $\tilde{O}(\sqrt{T/k}/\varepsilon)$ (max-flippancy) and $\tilde{O}(T^{1/3}/\varepsilon^{2/3})$ (total-flippancy).

**Proof of Theorem 1C.** Let $J = \lceil \frac{2}{3}\log_2 T \rceil$ and consider the dyadic scales $w_j = 2^j$ for $j = 0, 1, \dots, J$. Split the privacy budget into $(\varepsilon/2, \delta/2)$ for $J+1$ Binary Trees and $(\varepsilon/2, \delta/2)$ for $J$ AboveThreshold instances (stated for item-level add/remove adjacency; under item- or event-level replacement adjacency, $N_t^{\mathrm{flip}}(w_j)$ has sensitivity $2$ instead of $1$ and tree sensitivity uses $2\sqrt{(2w_j+2)(L+1)}$, increasing all constants by at most a factor of $2\sqrt{2}$):
1. For each $j \in \{0, \dots, J\}$, run Theorem 1B's Binary Tree $\mathcal{T}_j$ on $\Delta_t D^{L,\mathrm{flip}, j}(x)$ over the entire stream with per-node Gaussian standard deviation $\sigma_j = \frac{\sqrt{2\ln(1.25/(\delta/2))}\,\sqrt{(w_j+1)(L+1)(J+1)}}{\varepsilon/2}$, so all $J+1$ trees jointly satisfy item-level $(\varepsilon/2, \delta/2)$-DP. By a union bound over all $j \in \{0, \dots, J\}$ and $t \in [T]$, with probability $\ge 1 - \beta/2$, for all $j, t$:
   $$|\mathcal{T}_j(t) - D_t^{L,\mathrm{flip},j}(x)| \;\le\; E_j \;:=\; \sigma_j \sqrt{L + 1}\sqrt{2\ln\!\left(\frac{4T(J+1)}{\beta}\right)} \;=\; \tilde{O}\!\left(\frac{\sqrt{w_j}}{\varepsilon}\right).$$
   Notice that $E_{j} / E_{j-1} = \sqrt{(w_j+1)/(w_{j-1}+1)} \le \sqrt{2}$, and since $2^{3J/2} \ge T$ and $\varepsilon \le 1$, we have $T / w_J \le 2^{J/2} \le E_J$.
2. For each $j \in \{0, \dots, J-1\}$, the stream $N_t^{\mathrm{flip}}(w_j) = |\{u \in \mathcal{U} : f_t(u) > w_j\}|$ is **monotone non-decreasing** in $t$ and has item-level add/remove **sensitivity $1$** (since $f_t(u)$ is unchanged for all $u \neq u^*$). Run AboveThreshold (threshold noise $\rho_j \sim \mathrm{Lap}(2/\varepsilon_{\mathrm{svt}})$, query noise $\nu_{j,t} \sim \mathrm{Lap}(4/\varepsilon_{\mathrm{svt}})$) with pure privacy parameter
   $$\varepsilon_{\mathrm{svt}} \;:=\; \max\!\left(\frac{\varepsilon}{2J},\; \min\!\left(\frac{\varepsilon/4}{\sqrt{2J\ln(2/\delta)}},\; \sqrt{\frac{\varepsilon}{8J}},\; 1\right)\right),$$
   so all $J$ runs jointly compose to $(\varepsilon/2, \delta/2)$-DP (via advanced or basic composition). Define the uniform SVT noise margin and thresholds for **all** $j \in \{0, \dots, J\}$:
   $$\Delta_{\mathrm{svt}} \;:=\; \frac{6 \ln(4TJ/\beta)}{\varepsilon_{\mathrm{svt}}} \;=\; \tilde{O}\!\left(\frac{1}{\varepsilon}\right), \qquad \tau_j \;:=\; \max\!\left(E_j,\; 2\Delta_{\mathrm{svt}}\right) \quad (j = 0, \dots, J).$$
   By a union bound over all $j < J$ and $t \in [T]$, $|\rho_j| + |\nu_{j,t}| \le \Delta_{\mathrm{svt}}$ holds simultaneously for all $j, t$ with probability $\ge 1 - \beta/2$. Let $t_j^{\mathrm{halt}} \in [T] \cup \{\infty\}$ be the halting time of AboveThreshold at scale $j$.
3. At each time $t \in [T]$, set $j_t := \min\big(\{j < J : t < t_j^{\mathrm{halt}}\} \cup \{J\}\big)$ and output $\hat{D}_t := \mathcal{T}_{j_t}(t)$.

*Privacy:* All $J+1$ trees run on the entire stream regardless of $j_t$. The output sequence $(\hat{D}_1, \dots, \hat{D}_T)$ is pure post-processing of $(\{\mathcal{T}_j\}_{j=0}^J, \{t_j^{\mathrm{halt}}\}_{j=0}^{J-1})$, hence item-level $(\varepsilon, \delta)$-DP by basic composition.

*Accuracy:* Condition on the $(1-\beta)$-probability good event (all tree errors $\le E_j$ and all SVT noise sums $|\rho_j| + |\nu_{j,t}| \le \Delta_{\mathrm{svt}}$). Fix any $t \in [T]$ and let $w^* \ge 1$ achieve $W_t^{\mathrm{flip},*}(x) = \frac{\sqrt{w^*}}{\varepsilon} + N_t^{\mathrm{flip}}(w^*)$.
- Let $j_0 \in \{0, \dots, J\}$ be the smallest index with $w_{j_0} \ge w^*$ (setting $j_0 = J$ if $w^* > w_J$). Note that in either case $E_{j_0} = \tilde{O}(\sqrt{w^*}/\varepsilon) = \tilde{O}(W_t^{\mathrm{flip},*}(x))$.
- Define $j^* := \min\big(\{j \in \{j_0, \dots, J-1\} : N_t^{\mathrm{flip}}(w_j) \le \tau_j / 2\} \cup \{J\}\big)$. We verify $\tau_{j^*} = \tilde{O}(W_t^{\mathrm{flip},*}(x) + 1/\varepsilon)$:
  - If $j^* = j_0$, then $\tau_{j^*} = \max(E_{j_0}, 2\Delta_{\mathrm{svt}}) = \tilde{O}(W_t^{\mathrm{flip},*}(x) + 1/\varepsilon)$.
  - If $j^* > j_0$, then index $j^* - 1 \ge j_0$ failed the threshold test, so by monotonicity of $w \mapsto N_t^{\mathrm{flip}}(w)$ and $w_{j^*-1} \ge w_{j_0} \ge w^*$:
    $$\frac{\tau_{j^*-1}}{2} \;<\; N_t^{\mathrm{flip}}(w_{j^*-1}) \;\le\; N_t^{\mathrm{flip}}(w^*) \;\le\; W_t^{\mathrm{flip},*}(x).$$
    Since $E_{j^*} \le \sqrt{2}\, E_{j^*-1}$ and $2\Delta_{\mathrm{svt}}$ is constant in $j$, we have $\tau_{j^*} = \max(E_{j^*}, 2\Delta_{\mathrm{svt}}) \le \sqrt{2}\,\tau_{j^*-1} < 2\sqrt{2}\, W_t^{\mathrm{flip},*}(x)$.
- Next, we claim $j_t \le j^*$: if $j^* = J$ this is trivial; if $j^* < J$, then $N_t^{\mathrm{flip}}(w_{j^*}) \le \tau_{j^*}/2 \le \tau_{j^*} - \Delta_{\mathrm{svt}}$, so AboveThreshold at scale $j^*$ cannot halt at or before step $t$, giving $j_t \le j^*$ (and hence $E_{j_t} \le E_{j^*} \le \tau_{j^*}$ and $\tau_{j_t} \le \tau_{j^*}$).
- Finally: if $j_t < J$, AboveThreshold at $j_t$ has not halted by $t$, so $N_t^{\mathrm{flip}}(w_{j_t}) \le \tau_{j_t} + \Delta_{\mathrm{svt}} \le \frac{3}{2}\tau_{j_t}$; if $j_t = J$, then $N_t^{\mathrm{flip}}(w_J) \le T / w_J \le E_J \le \tau_J$. In both cases:
  $$|\hat{D}_t - D_t(x)| \;\le\; |\mathcal{T}_{j_t}(t) - D_t^{L,\mathrm{flip},j_t}(x)| + D_t^{H,\mathrm{flip},j_t}(x) \;\le\; E_{j_t} + N_t^{\mathrm{flip}}(w_{j_t}) \;\le\; \frac{5}{2}\tau_{j^*} \;=\; \tilde{O}\!\left(W_t^{\mathrm{flip},*}(x) + \frac{1}{\varepsilon}\right). \quad \blacksquare$$

---

## 4. Lower Bounds, Barriers & Structural Reductions for the $[1/4, 1/3]$ Gap

### Theorem 2 (Item-Level Tightness & Comparison with HSS'24's Output-Determined Barrier)
*(Known item-level lower bound: **JKRSS'23, Theorem 1.7**.)*

For $\varepsilon = \Theta(1)$ and $\delta = o(1/T^{1/3})$, every **item-level** $(\varepsilon,\delta)$-DP mechanism for strict turnstile count-distinct under continual observation incurs worst-case additive error $\Omega(T^{1/3})$ (and $\tilde{\Omega}(T^{1/3})$ when log factors are included for general inverse-polynomial $\delta$). Consequently, the minimax worst-case error for item-level $(\varepsilon,\delta)$-DP is $\tilde{\Theta}(T^{1/3})$.

**Proof (Fingerprinting Reduction).** Set $n = \lfloor (T/2)^{1/3} \rfloor$ and $M = \lfloor T/(2n) \rfloor = \Theta(T^{2/3})$. Draw $p_1, \dots, p_M \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}[0, 1]$ and $Z_{i,j} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Bernoulli}(p_j)$ for $i \in [n], j \in [M]$. Construct a strict turnstile stream of length $2nM \le T$ on items $u_1, \dots, u_n$: in round $j \in [M]$, insert $(u_i, +1)$ iff $Z_{i,j} = 1$ (else $\bot$) over $n$ steps; at midpoint $t_j$, $D_{t_j}(x) = \sum_{i=1}^n Z_{i,j}$; then delete $(u_i, -1)$ iff $Z_{i,j} = 1$ over $n$ steps. Changing item $u_i$'s entire history replaces row $i$ of $Z \in \{0,1\}^{n \times M}$. By the Steinke–Ullman (2015) / Bun–Ullman–Vadhan (2014) fingerprinting lower bound for $M$ 1-way marginals on $n$ rows under $(\varepsilon,\delta)$-DP with $\delta = o(1/n)$, any mechanism answering all $M$ column sums within additive error $\alpha$ must satisfy $\alpha = \Omega(\min(n, \sqrt{M})) = \Omega(T^{1/3})$. $\blacksquare$

*Comparison with prior upper-bound barrier (**HSS'24, Theorem 7**):* While it is immediate from the definition that an algorithm whose privacy holds at item-level cannot beat the item-level lower bound, **Henzinger–Sricharan–Steiner (2024, Theorem 7)** prove a much stronger structural upper-bound barrier for event-level DP: **every output-determined event-level mechanism** (any algorithm whose output distribution depends only on the true output sequence / presence trajectories rather than the underlying multiplicity stream) inherits the item-level $\tilde{\Omega}(T^{1/3})$ lower bound. Therefore, any event-level algorithm beating $T^{1/3}$ must exploit multiplicity-level step-function adjacency $c'_t(u) = c_t(u) + s\cdot \mathbb{1}[t \ge t^*]$ rather than being output-determined.

---

### Theorem 3 (NEW: Universal Phase-2 $T^{1/4}$ Barrier for All Oblivious Two-Phase Event-Level Reductions)
Consider **any** family of turnstile streams $x = (x^{(1)}, x^{(2)})$ of total length $T$ over an arbitrary universe $\mathcal{U}$ (of arbitrary size $|\mathcal{U}|$ and arbitrary signed multiplicities), where:
- $x^{(1)}$ (Phase 1) contains all private events (under event-level adjacency), and
- $x^{(2)}$ (Phase 2) is an **oblivious** public query stream (fixed independently of $x^{(1)}$ and of the mechanism's internal randomness).

Then there exists an **event-level $(\varepsilon,\delta)$-DP** mechanism whose additive error **on all Phase-2 outputs** satisfies, with probability $\ge 1 - \beta$:
$$\max_{t \in \text{Phase } 2} |\hat{D}_t - D_t(x)| \;=\; O\!\left(\frac{T^{1/4}\log^{3/2}(T)\sqrt{\ln(1/\delta)\ln(T/\beta)}}{\varepsilon}\right) \;=\; \tilde{O}\!\left(\frac{T^{1/4}}{\varepsilon}\right).$$
More generally, if private events $P_1, \dots, P_K$ and oblivious public query streams $Q_1, \dots, Q_K$ interleave across $K \le T$ phases (with known public phase boundaries), an event-level $(\varepsilon,\delta)$-DP mechanism achieves additive error **on all public-query outputs**:
$$\max_{t \in \bigcup_{g=1}^K Q_g} |\hat{D}_t - D_t(x)| \;=\; \tilde{O}\!\left(\frac{(T K)^{1/4}}{\varepsilon}\right),$$
matching $\tilde{O}(T^{1/4}/\varepsilon)$ at $K = 1$ and reaching $\tilde{O}(T^{1/3}/\varepsilon)$ at $K = T^{1/3}$.

*(Scope note: The error guarantee holds strictly for Phase-2 / public-query timesteps, not during private phases; indeed, bounding error during an arbitrary private Phase 1 with Phase 2 empty is the full open problem. Moreover, Phase 2 must be oblivious to the mechanism's noise, because an adaptive Phase 2 could correlate with reused threshold-array noise entries.)*

**Proof.** We prove the two-phase case first, then the $K$-phase extension.

#### Part 1: Two-Phase Barrier ($K = 1$)
Let $m_2(u)$ be the number of appearances of item $u \in \mathcal{U}$ in the public Phase-2 stream $x^{(2)}$. Since $\sum_{u \in \mathcal{U}} m_2(u) \le |x^{(2)}| \le T$, we publicly partition $\mathcal{U}$ at threshold $w = \sqrt{T}$ into:
$$H := \{u \in \mathcal{U} : m_2(u) > \sqrt{T}\}, \qquad L := \{u \in \mathcal{U} : m_2(u) \le \sqrt{T}\},$$
so $|H| < \sqrt{T}$. Decompose $D_t(x) = D_t^H(x) + D_t^L(x)$ for every $t$ in Phase 2:

1. **Low-Phase-2-activity items $L$:** Let $t_1 = |x^{(1)}|$. At the end of Phase 1, $D_{t_1}^L(x)$ has event-level sensitivity $\le 1$ (add/remove) or $\le 2$ (replace). During Phase 2, every $u \in L$ appears at most $\sqrt{T}$ times. Hence for event-level neighbors $x \sim_{\mathrm{ev}} x'$ differing on one item $u^*$ (or two items $u^*, v^*$ under replacement), $\Delta_t D^L(x) - \Delta_t D^L(x')$ is nonzero at most $\sqrt{T}$ times (add/remove) or $2\sqrt{T}$ times (replace) during Phase 2, and every dyadic partial sum $D_b^L(x) - D_{a-1}^L(x)$ changes by at most $2$ (add/remove) or $4$ (replace). Jointly releasing $D_{t_1}^L(x)$ and the Binary Tree over Phase-2 increments $\Delta_t D^L(x)$ with Gaussian noise scaled to $\ell_2$-sensitivity $\le \sqrt{1 + 4\sqrt{T}(L+1)}$ (add/remove) achieves $(\varepsilon/2, \delta/2)$-DP and incurs error $\tilde{O}(T^{1/4}/\varepsilon)$ across all $t \in \text{Phase } 2$.

2. **High-Phase-2-activity items $H$ (Threshold-Indicator Sensitivity Trick):** Let $c_1(u) \in \mathbb{Z}$ be the multiplicity of $u \in H$ at the end of Phase 1, and for $t \in \text{Phase } 2$, let $a_t(u) := c_t(u) - c_1(u)$ be the public cumulative Phase-2 offset of $u$. Let $\mathcal{K}_u := \{-a_t(u) : t \in \text{Phase } 2\}$ (note $\sum_{u \in H} |\mathcal{K}_u| \le T$). Define the binary threshold-indicator array:
   - For $p_t(u) = \mathbb{1}[c_t(u) > 0]$ (strict turnstile or threshold presence): $Y(u, k) := \mathbb{1}[c_1(u) > k]$ for $u \in H, k \in \mathcal{K}_u$.
   - For $p_t(u) = \mathbb{1}[c_t(u) \neq 0]$ (general turnstile nonzero presence): $Y(u, k) := \mathbb{1}[c_1(u) \neq k]$ for $u \in H, k \in \mathcal{K}_u$.

   **Exact $\ell_2$-sensitivity:** Between any two event-level neighbors $x^{(1)} \sim_{\mathrm{ev}} x^{\prime(1)}$ differing by one add/remove event on $u^*$, we have $c'_1(u^*) = c_1(u^*) \pm 1$ and $c'_1(u) = c_1(u)$ for $u \neq u^*$. As $k$ varies over all of $\mathbb{Z}$:
   - $\mathbb{1}[c_1(u^*) > k]$ and $\mathbb{1}[c_1(u^*) + 1 > k]$ differ at **only a single integer** $k = c_1(u^*)$, so $\|Y(x) - Y(x')\|_2 \le 1$ (add/remove) and $\le \sqrt{2}$ (replace).
   - $\mathbb{1}[c_1(u^*) \neq k]$ and $\mathbb{1}[c_1(u^*) + 1 \neq k]$ differ at **only two integers** $k \in \{c_1(u^*), c_1(u^*) + 1\}$, so $\|Y(x) - Y(x')\|_2 \le \sqrt{2}$ (add/remove) and $\le 2$ (replace).
   In both conventions, the global $\ell_2$-sensitivity is $O(1)$—**completely independent of $|H|$, $|\mathcal{U}|$, and the multiplicity range!**

   Release $\tilde{Y}(u, k) = Y(u, k) + Z_{u, k}$ with $Z_{u, k} \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, \sigma_Y^2)$, $\sigma_Y = O(\sqrt{\ln(1/\delta)}/\varepsilon)$, achieving $(\varepsilon/2, \delta/2)$-DP. For every $t \in \text{Phase } 2$, we have the exact identity $D_t^H(x) = \sum_{u \in H} Y(u, -a_t(u))$, so we output $\hat{D}_t^H := \sum_{u \in H} \tilde{Y}(u, -a_t(u))$. Because $x^{(2)}$ is fixed obliviously (independent of $Z$) and the sum at any fixed $t$ uses one distinct entry per $u \in H$, the noises $\{Z_{u, -a_t(u)}\}_{u \in H}$ are independent across $u \in H$, so $\hat{D}_t^H - D_t^H(x) \sim \mathcal{N}(0, |H|\sigma_Y^2)$ marginally at every $t$. Reusing entries across different $t$ is harmless for a union bound (which depends only on marginals), yielding with probability $\ge 1 - \beta/2$:
   $$\max_{t \in \text{Phase } 2} |\hat{D}_t^H - D_t^H(x)| \;=\; O\!\left(\frac{\sqrt{|H|\ln(1/\delta)\ln(T/\beta)}}{\varepsilon}\right) \;=\; O\!\left(\frac{T^{1/4}\sqrt{\ln(1/\delta)\ln(T/\beta)}}{\varepsilon}\right).$$

*Remark (Removing advance knowledge of $x^{(2)}$):* The static partition $H/L$ above uses total $m_2(u)$, which assumes $x^{(2)}$ is known at the end of Phase 1. Even if $x^{(2)}$ arrives online (while remaining oblivious to the mechanism's randomness), we can instead partition on **running** public Phase-2 activity $m_{2,t}(u) \le \sqrt{T}$ vs. $> \sqrt{T}$: $p_t^L(u) = \mathbb{1}[c_t(u) > 0 \wedge m_{2,t}(u) \le \sqrt{T}]$ still has at most $\sqrt{T} + 1$ public change points per item (its $\le \sqrt{T}$ Phase-2 appearances plus its single public crossing $m_{2,t}(u) = \sqrt{T} \to \sqrt{T}+1$), and for $u$ with $m_{2,t}(u) > \sqrt{T}$ we lazily sample $Z_{u, k} \sim \mathcal{N}(0, \sigma_Y^2)$ the first time $(u, k)$ is queried and reuse it thereafter. Because $\|Y(x) - Y(x')\|_2 \le 1$ (or $\sqrt{2}$) holds simultaneously over all of $\mathcal{U} \times \mathbb{Z}$, oblivious privacy and the $\tilde{O}(T^{1/4}/\varepsilon)$ bound hold identically without advance knowledge of $x^{(2)}$.

#### Part 2: $K$-Phase Extension (Collapsed Private-Phase Construction)
Now suppose $K \le T$ private phases $P_1, \dots, P_K$ alternate with $K$ oblivious public query phases $Q_1, \dots, Q_K$, with public endpoints $e_g$ (end of $P_g$) and $e'_g$ (end of $Q_g$; $e'_0 = 0$). Let $m_{\mathrm{pub}}(u) := \sum_{g=1}^K m_{Q_g}(u)$ be total public appearances of $u$, and partition $\mathcal{U}$ at threshold $w = \sqrt{T K}$ into $H := \{u : m_{\mathrm{pub}}(u) > w\}$ (so $|H| < T/w = \sqrt{T/K}$) and $L := \{u : m_{\mathrm{pub}}(u) \le w\}$.

*(Why private phases must be collapsed: an item $u^* \in L$ with zero public appearances can still toggle $\Theta(T)$ times inside private phases $P_g$—e.g., $(+1, +1, -1, +1, -1, \dots)$ vs. $(\bot, +1, -1, +1, -1, \dots)$ has $101/101$ differing private increments—so feeding individual private-phase increments into a Binary Tree fails.)*

1. **Collapsed Binary Tree for $L$:** Construct a compressed increment sequence $\tilde{\Delta} D^L(x)$ of length $N_{\mathrm{comp}} = K + \sum_{g=1}^K |Q_g| \le 2T$ indexed by the public chronological timestamps $0 = \tau_0 < \tau_1 < \dots < \tau_{N_{\mathrm{comp}}}$ consisting of the $K$ private-phase endpoints $\{e_g\}_{g=1}^K$ and all public-query timesteps $\bigcup_{g=1}^K Q_g$:
   - At each private-phase endpoint $e_g$, emit **one collapsed increment** $\tilde{\Delta}_{P_g} D^L(x) := D^L_{e_g}(x) - D^L_{e'_{g-1}}(x)$.
   - At each public timestep $t \in Q_g$, emit the ordinary increment $\Delta_t D^L(x) := D^L_t(x) - D^L_{t-1}(x)$.

   By telescoping, the prefix sum of $\tilde{\Delta} D^L(x)$ up to **every** public timestep $t \in \bigcup_{g=1}^K Q_g$ equals $D_t^L(x)$ **identically**, and every dyadic interval $[a, b]$ in the tree sums to $D^L_{\tau_b}(x) - D^L_{\tau_{a-1}}(x)$, which changes by at most $2$ (add/remove) or $4$ (replace). Moreover, for event-level neighbors $x \sim_{\mathrm{ev}} x'$ differing on $u^* \in L$, $\tilde{\Delta} D^L(x) - \tilde{\Delta} D^L(x')$ can be nonzero **only** at the $K$ collapsed private-phase slots and at the at most $m_{\mathrm{pub}}(u^*) \le w$ public steps where $u^*$ appears—a total support of at most **$w + K$** (add/remove) or **$2(w + K)$** (replace). Hence the Binary Tree $\ell_2$-sensitivity is at most $2\sqrt{(w + K)(L + 1)}$ (add/remove, $L = \lceil \log_2(2T) \rceil$), giving error $\tilde{O}(\sqrt{w + K}/\varepsilon)$ across all $t \in \bigcup_{g=1}^K Q_g$.

2. **Stacked Threshold Arrays for $H$:** For each $g \in [K]$, let $c_g(u) := c_{e_g}(u)$ and release $Y_g(u, k) = \mathbb{1}[c_g(u) > k]$ (or $\neq k$) for $u \in H$ and $k \in \mathcal{K}_{u,g} := \{-(c_t(u) - c_g(u)) : t \in Q_g\}$. One private event on $u^*$ shifts $c_g(u^*)$ by $\pm 1$ in at most $K$ phases $g$, changing at most $1$ entry per phase (strict) or $2$ entries per phase (general). Thus the stacked array $Y = (Y_1, \dots, Y_K)$ has $\ell_2$-sensitivity $\le \sqrt{K}$ (strict add/remove; $\le \sqrt{2K}$ replace; $\times \sqrt{2}$ for general $c \neq 0$). Releasing $Y$ with $\sigma_Y = O(\sqrt{K\ln(1/\delta)}/\varepsilon)$ yields error $\tilde{O}(\sqrt{|H|\cdot K}/\varepsilon) = \tilde{O}(\sqrt{(T/w)\cdot K}/\varepsilon)$ across all $t \in \bigcup_{g=1}^K Q_g$.

3. **Balancing:** Setting $w = \sqrt{T K}$ (since $K \le T$, we have $w + K \le 2\sqrt{T K}$) balances both terms to
   $$\tilde{O}\!\left(\frac{\sqrt{w + K}}{\varepsilon} + \frac{\sqrt{(T/w)\cdot K}}{\varepsilon}\right) \;=\; \tilde{O}\!\left(\frac{(T K)^{1/4}}{\varepsilon}\right). \qquad \blacksquare$$

*Implication:* Why did JKRSS'23 stop at $\Omega(T^{1/4})$ for event-level DP? Not from a loose analysis of Hadamard/fingerprinting matrices, but because **every** oblivious two-phase reduction measuring error on Phase-2 outputs—even with exponential universes, arbitrary signed multiplicities, or non-uniform query sets—is fundamentally upper-bounded by $\tilde{O}(T^{1/4}/\varepsilon)$. Any lower bound beating $T^{1/4}$ must either evaluate error during private phases, adaptively choose queries based on intermediate outputs, or interleave private events and public queries across $K \gg 1$ phases.

---

### Theorem 4 (Exact Reduction to Small-Universe Core $\mathcal{P}(n, T)$ & Sufficient Condition via 1-Item Presence $\mathcal{A}_1$)
Let $\mathcal{P}(n, T)$ denote event-level $(\varepsilon,\delta)$-DP turnstile count-distinct on a **fixed, known** universe $[n]$ over streams of length $T$. Fix $\varepsilon \in (0, 1]$, $\delta \in (0, 1/2)$, and $\beta \in (0, 1)$.

1. **Exact Reduction to Small-Universe Core $\mathcal{P}(n, T)$:** Arbitrary-universe turnstile count-distinct admits an event-level $(\varepsilon,\delta)$-DP mechanism with purely additive error $o(T^{1/3})$ (for fixed $\varepsilon, \delta$) **if and only if** $\mathcal{P}(n, T)$ admits an event-level $(\varepsilon,\delta)$-DP mechanism achieving error $o(n)$ at $n = T^{1/3}$—more quantitatively, if $\mathcal{P}(n, T')$ can be solved with additive error $\tilde{O}(n^\gamma (T')^\eta)$ (for $\gamma, \eta \ge 0$ with $\frac{\gamma}{3} + \eta < \frac{1}{3}$), then arbitrary-universe turnstile count-distinct of length $T$ can be solved under event-level $(\varepsilon,\delta)$-DP with additive error
   $$\tilde{O}\!\left(T^{\frac{\gamma + \eta}{2\gamma + 1}}\right) \;=\; o\!\left(T^{1/3}\right).$$
2. **Sufficient Condition via 1-Item Unbiased Presence $\mathcal{A}_1$:** Suppose there exists an online 1-item event-level $(\varepsilon,\delta)$-DP mechanism $\mathcal{A}_1$ taking any single-item turnstile stream $z \in \{-1, 0, +1\}^T$ and outputting $\hat{p}_1, \dots, \hat{p}_T \in \mathbb{R}$ such that for all $t \in [T]$:
   - $|\mathbb{E}[\hat{p}_t(z)] - p_t(z)| \le \beta_1$, and
   - $\hat{p}_t(z) - \mathbb{E}[\hat{p}_t(z)]$ is sub-Gaussian with variance proxy $M(T)^2$ (e.g., $|\hat{p}_t(z)| \le M(T)$), where $M(T) = \tilde{O}(T^\alpha / \varepsilon^c)$.
   Then for arbitrary universes $\mathcal{U}$ and any $\alpha \in [0, 1/2)$, there exists an online event-level $(\varepsilon,\delta)$-DP mechanism for turnstile count-distinct achieving error (with probability $\ge 1 - \beta$):
   $$\tilde{O}\!\left(\frac{\sqrt{w}}{\varepsilon} + \frac{T}{w}\beta_1 + \sqrt{\frac{T}{w}}\,M(T)\right) \;=\; \tilde{O}\!\left(T^{\frac{1}{4} + \frac{\alpha}{2}}\right)$$
   (for constant $\varepsilon$, choosing $w = \Theta(T^{1/2+\alpha})$ and provided $\beta_1 \le T^{-1/4 + \alpha/2}$). In particular, **any** $\alpha < 1/6$ breaks $T^{1/3}$, and $\alpha = 0$ ($M(T) = \mathrm{polylog}(T)$) achieves the **optimal $\tilde{O}(T^{1/4})$** matching JKRSS'23!

*(Remark: Part 1 is a two-way equivalence—an arbitrary-universe $o(T^{1/3})$ algorithm trivially solves $\mathcal{P}(T^{1/3}, T)$ with error $o(n)$—whereas Part 2 is a **sufficient condition**, since a multi-item algorithm could potentially beat $T^{1/3}$ without yielding an unbiased 1-item estimator.)*

**Proof (Released-Activation-Time Construction — Unified for Parts 1 & 2).** Fix an integer threshold $w \in [16, T]$ satisfying
$$w \;\ge\; \frac{64}{\varepsilon_1} \ln\!\left(\frac{48(T^2 + T)}{\min(\delta, \beta)}\right), \qquad \varepsilon_1 := \frac{\varepsilon}{3}.$$
(In Part 1 we choose $n = \lceil T^{\frac{1/2 - \eta}{\gamma + 1/2}} \rceil$ capped so $w := \lceil 2T/n \rceil$ meets the logarithmic lower bound—or simply $n = \lceil T^{1/3+\xi} \rceil$ for small $\xi > 0$ when proving $o(T^{1/3})$; in Part 2 we set $w = \max(\lceil T^{1/2+\alpha} \rceil, \lceil \frac{64}{\varepsilon_1}\ln(\frac{48(T^2+T)}{\min(\delta,\beta)}) \rceil)$.) We present the proof for event-level add/remove adjacency (replace adjacency halves $\varepsilon_1$ and doubles the Binary Tree and heavy-stream adjacency distance to $2$).

**Step 1 (Zero-Suppressed AboveThreshold for Activation Times $\{s_u\}$ — Zero $|\mathcal{U}|$-Dependence).**
For each item $u \in \mathcal{U}$, define the **ideal** AboveThreshold mechanism $\mathcal{M}_{\mathrm{ideal}}(u)$ running on the monotone, sensitivity-$1$ activity stream $m_1(u), \dots, m_T(u)$ with threshold $\frac{3}{4}w$, threshold noise $\rho_u \sim \mathrm{Lap}(2/\varepsilon_1)$, and per-step noise $\nu_{u,t} \sim \mathrm{Lap}(4/\varepsilon_1)$ for all $t \in [T]$. By standard Sparse Vector Technique analysis, $\mathcal{M}_{\mathrm{ideal}}(u)$ is pure $\varepsilon_1$-DP.

To handle arbitrary (possibly infinite) universes $\mathcal{U}$ without touching unseen items, our online algorithm instead runs the **zero-suppressed** mechanism $\mathcal{M}_{\mathrm{lazy}}(u)$, which instantiates AboveThreshold for $u$ only upon $u$'s first arrival (equivalently, suppresses any halt at steps $t$ where $m_t(u) = 0$, outputting $s_u = \infty$ deterministically whenever $m_T(u) = 0$). Coupling $\mathcal{M}_{\mathrm{lazy}}(u)$ and $\mathcal{M}_{\mathrm{ideal}}(u)$ on the same noise $(\rho_u, \{\nu_{u,t}\})$, they differ only on the event $E_{\mathrm{bad}}(u) := \{\exists t \in [T] : 0 + \nu_{u,t} \ge \frac{3}{4}w + \rho_u\}$, which has probability
$$\Pr[E_{\mathrm{bad}}(u)] \;\le\; \Pr\!\left[|\rho_u| \ge \frac{w}{4}\right] + T\cdot \Pr\!\left[|\nu_{u,t}| \ge \frac{w}{2}\right] \;\le\; (T + 1)\, e^{-\varepsilon_1 w / 8} \;=:\; \delta_{\mathrm{act}}.$$
Hence $\mathrm{TV}(\mathcal{M}_{\mathrm{lazy}}(u; x), \mathcal{M}_{\mathrm{ideal}}(u; x)) \le \delta_{\mathrm{act}}$ for every stream $x$. By the triangle inequality, for any neighbors $x \sim_{\mathrm{ev}} x'$ differing only on $u^*$ and any event $S$,
$$\Pr[\mathcal{M}_{\mathrm{lazy}}(u^*; x) \in S] \;\le\; e^{\varepsilon_1}\Pr[\mathcal{M}_{\mathrm{lazy}}(u^*; x') \in S] + (e^{\varepsilon_1} + 1)\delta_{\mathrm{act}}.$$
Because all $u \neq u^*$ have identical event streams in $x$ and $x'$ and independent randomness, parallel composition yields that releasing the full collection $s := \{s_u\}_{u \in \mathcal{U}}$ (where $s_u \in [T] \cup \{\infty\}$) is $(\varepsilon_1, \delta_1)$-DP with $\delta_1 := (e^{\varepsilon_1} + 1)\delta_{\mathrm{act}} \le \delta / 8$, **completely independent of $|\mathcal{U}|$**.

Define the good-activation set for stream $x$:
$$S_{\mathrm{good}}(x) \;:=\; \Big\{s : \forall u \in \mathcal{U},\; \big(s_u \le T \implies m_{s_u}(u; x) \in \big[\tfrac{5}{8}w, \tfrac{7}{8}w\big]\big) \;\wedge\; \big(s_u = \infty \implies m_T(u; x) \le \tfrac{7}{8}w\big)\Big\}.$$
Since unseen items never halt under $\mathcal{M}_{\mathrm{lazy}}$ and at most $T$ items ever appear in $x$, a union bound over at most $T$ values of $\rho_u$ and $T^2$ values of $\nu_{u,t}$ being within $w/16$ gives
$$\Pr_{s \sim \mathcal{M}_{\mathrm{lazy}}(x)}[s \notin S_{\mathrm{good}}(x)] \;\le\; (T^2 + T)\, e^{-\varepsilon_1 w / 64} \;\le\; \frac{\min(\delta, \beta)}{12}.$$
Crucially, because $|m_t(u; x') - m_t(u; x)| \le 1$ for every event-level neighbor $x' \sim_{\mathrm{ev}} x$ and $w \ge 16$, **every** $s \in S_{\mathrm{good}}(x)$ automatically satisfies for **both** $x$ and $x'$ simultaneously:
1. $m_{s_u}(u) \in [w/2, w]$ for every activated item $u \in H_{\mathrm{act}}(s) := \{u : s_u \le T\}$, so $|H_{\mathrm{act}}(s)| \le \frac{T}{w/2} = \frac{2T}{w}$ (and hence $|H_{\mathrm{act}}(s)| \le n$ in Part 1); and
2. $m_t(u) \le w$ for all $u \in \mathcal{U}$ and all $t < s_u$ (including $t \le T$ if $s_u = \infty$).

**Step 2 (Splitting on the Released Time $s_u$ — Light Part Binary Tree).**
Conditioned on the released activation times $s = \{s_u\}$, define the light-part contribution with an explicit deterministic activity cap at $w$:
$$q_t(u; s) \;:=\; \mathbb{1}\!\left[p_t(u) = 1 \;\wedge\; t < s_u \;\wedge\; m_t(u) \le w\right], \qquad D_t^L(x; s) := \sum_{u \in \mathcal{U}} q_t(u; s).$$
- *Unconditional privacy:* For **every** realization of $s$ (even $s \notin S_{\mathrm{good}}(x)$), under $x \sim_{\mathrm{ev}} x'$ differing on $u^*$, $\Delta_t q(u^*; s)$ can differ between $x$ and $x'$ only at the at most $w + 2$ steps where $u^*$ appears in $x$ or $x'$ with $m_t(u^*) \le w + 1$, plus the single public step $t = s_{u^*}$ (where $t < s_{u^*}$ switches off). Thus $\mathrm{supp}(\Delta D^L(x; s) - \Delta D^L(x'; s))$ has size $\le w + 3$, and every dyadic node changes by at most $2$, so releasing $\Delta D^L(x; s)$ via the Gaussian Binary Tree Mechanism with $\ell_2$-sensitivity $2\sqrt{(w + 3)(L + 1)}$ is **unconditionally** $(\varepsilon/3, \delta/4)$-DP conditioned on $s$, with error $\tilde{O}(\sqrt{w}/\varepsilon)$ w.p. $\ge 1 - \beta/3$.
- *Exactness on $S_{\mathrm{good}}(x)$:* Whenever $s \in S_{\mathrm{good}}(x)$, we have $m_t(u) \le w$ for all $t < s_u$, so $q_t(u; s) = \mathbb{1}[p_t(u) = 1 \wedge t < s_u]$ holds identically, and $D_t(x) = D_t^L(x; s) + D_t^H(x; s)$ for all $t \in [T]$, where $D_t^H(x; s) := \sum_{u : s_u \le t} p_t(u)$.

**Step 3 (Heavy Part via Unary State Handoff — Preserving Exact Event-Level Adjacency).**
Conditioned on $s = \{s_u\}$, let $H_{\mathrm{act}}(s) = \{u : s_u \le T\}$:

- **In Part 1 (Reduction to $\mathcal{P}(n, 3T)$):** Order $H_{\mathrm{act}}(s)$ deterministically by $(s_u, \mathrm{id}(u))$ and assign the first $\min(|H_{\mathrm{act}}(s)|, n)$ items to slots $\pi_s : H_{\mathrm{slot}}(s) \to [n]$ (a deterministic function of $s$ alone). Construct an online stream $y(x; s)$ on universe $[n]$ as follows: at each original step $t = 1, \dots, T$:
  1. For each $u \in H_{\mathrm{slot}}(s)$ with $s_u = t$ (in slot order), if $|c_t(u)| \le w$, append a **fixed-length-$w$ unary initialization block** encoding $c_t(u)$: $|c_t(u)|$ copies of $(\pi_s(u), \mathrm{sgn}(c_t(u)))$ followed by $w - |c_t(u)|$ copies of $\bot$. (On the $\le \delta/12$-probability bad event where $|c_t(u)| > w$, emit $w$ copies of $\bot$.)
  2. Append one step for original time $t$: if $x_t = (u, d)$ with $u \in H_{\mathrm{slot}}(s)$ and $s_u < t$, append $(\pi_s(u), d)$; else append $\bot$ (note that if $s_u = t$, $x_t$ is already reflected in $c_t(u)$).
  3. Read the output of the $(\varepsilon/3, \delta/4)$-DP oracle $\mathcal{B}$ for $\mathcal{P}(n, 3T)$ at this position as $\hat{D}_t^H$.

  For every $s \in S_{\mathrm{good}}(x)$, we have $|H_{\mathrm{act}}(s)| \le n$ (so $H_{\mathrm{slot}}(s) = H_{\mathrm{act}}(s)$), $|c_{s_u}(u; x)| \le w$ and $|c_{s_u}(u; x')| \le w$ for all $u \in H_{\mathrm{act}}(s)$, and total stream length $|y(x; s)| \le n w + T \le 3T$. Moreover:
  - *Exact target:* After step 2 of original time $t$, every slot $\pi_s(u)$ has count $0$ if $s_u > t$ and exact count $c_t(u)$ if $s_u \le t$, so $D(y(x; s))$ at the query position equals $D_t^H(x; s)$ **identically** (and $y$ is valid strict turnstile whenever $x$ is strict turnstile).
  - *Exact event-level adjacency:* If $x \sim_{\mathrm{ev}} x'$ differ at a single step $t^*$ on $u^* \in H_{\mathrm{act}}(s)$: when $t^* \le s_{u^*}$, $c_{s_{u^*}}(u^*; x)$ and $c_{s_{u^*}}(u^*; x')$ differ by $1$, so their length-$w$ unary blocks differ at **exactly one** index (e.g., $\bot$ vs. $(\pi_s(u^*), \pm 1)$), while all steps after $s_{u^*}$ are identical; when $t^* > s_{u^*}$, the initialization blocks are identical and only the single post-activation step for $t^*$ differs. Hence $y(x; s) \sim_{\mathrm{ev}} y(x'; s)$ for every $s \in S_{\mathrm{good}}(x)$!

- **In Part 2 (Sufficient Condition via 1-Item $\mathcal{A}_1$):** For every activated item $u \in H_{\mathrm{act}}(s)$, at time $s_u$ instantiate an independent copy of $\mathcal{A}_1$ (with privacy $(\varepsilon/3, \delta/4)$ and exact horizon $T$!) and feed it the length-$T$ single-item stream $z(u; s_u)$ consisting of:
  - Positions $1, \dots, s_u$: $|c_{s_u}(u)|$ copies of $\mathrm{sgn}(c_{s_u}(u))$ followed by $s_u - |c_{s_u}(u)|$ copies of $\bot$ (always fits since $|c_{s_u}(u)| \le s_u$ deterministically, even without $S_{\mathrm{good}}(x)$!),
  - Positions $s_u + 1, \dots, T$: $u$'s exact events from $x_{s_u+1}, \dots, x_T$ (replacing events of other items by $\bot$).

  At step $s_u$, $c_{s_u}(u)$ is known so the prefix $1, \dots, s_u$ is fed immediately (discarding outputs $1, \dots, s_u - 1$); for $t \ge s_u$, output $\hat{p}_t^H(u) := \mathcal{A}_1(z(u; s_u))_t$, and set $\hat{D}_t^H := \sum_{u : s_u \le t} \hat{p}_t^H(u)$. Conditioned on **any** $s$, $z(u; s_u)$ is always a valid length-$T$ strict (resp. general) turnstile stream, equals $c_t(u)$ at all $t \ge s_u$, and differs in **at most 1 position** between $x$ and $x'$ (and ONLY for $u = u^*$). By parallel composition across independent runs of $\mathcal{A}_1$, releasing $\{\hat{p}^H(u)\}_{u \in H_{\mathrm{act}}(s)}$ is **unconditionally** $(\varepsilon/3, \delta/4)$-DP conditioned on $s$.

**Step 4 (Composition Privacy & Accuracy).**
- *Privacy:* Let $M_1(x) = s$ (which is $(\varepsilon/3, \delta_1)$-DP with $\delta_1 \le \delta/8$) and let $M_2(x, s)$ be the joint output of the Binary Tree and the heavy-part mechanism (independent randomness from $M_1$). For every $s \in S_{\mathrm{good}}(x)$, $M_2(\cdot, s)$ satisfies $(\varepsilon_2, \delta_2)$-DP with $\varepsilon_2 = 2\varepsilon/3$ and $\delta_2 = \delta/2$. For any measurable event $E$, writing $f(s) := \mathbb{1}[s \in S_{\mathrm{good}}(x)]\cdot \Pr[M_2(x', s) \in E_s] \in [0, 1]$ and using $\mathbb{E}_{s \sim M_1(x)}[f(s)] \le e^{\varepsilon/3}\mathbb{E}_{s \sim M_1(x')}[f(s)] + \delta_1$:
  $$\begin{aligned}
  \Pr[(M_1(x), M_2(x, M_1(x))) \in E]
  &\le \Pr[M_1(x) \notin S_{\mathrm{good}}(x)] + \mathbb{E}_{s \sim M_1(x)}\!\big[\mathbb{1}[s \in S_{\mathrm{good}}(x)](e^{\varepsilon_2} f(s) + \delta_2)\big] \\
  &\le \frac{\delta}{12} + \delta_2 + e^{\varepsilon_2}\big(e^{\varepsilon/3}\mathbb{E}_{s \sim M_1(x')}[f(s)] + \delta_1\big) \\
  &\le e^{\varepsilon}\,\Pr[(M_1(x'), M_2(x', M_1(x'))) \in E] + \frac{\delta}{12} + \frac{\delta}{2} + e^{2\varepsilon/3}\frac{\delta}{8} \\
  &\le e^{\varepsilon}\,\Pr[(M_1(x'), M_2(x', M_1(x'))) \in E] + \delta
  \end{aligned}$$
  (since $\varepsilon \le 1 \implies e^{2\varepsilon/3} \le 2$, so $\frac{1}{12} + \frac{1}{2} + \frac{2}{8} = \frac{5}{6} < 1$). Outputting $\hat{D}_t = \hat{D}_t^L + \hat{D}_t^H$ is post-processing.

- *Accuracy:* On the $(1 - \beta/12)$-probability event $s \in S_{\mathrm{good}}(x)$, the decomposition $D_t(x) = D_t^L(x; s) + D_t^H(x; s)$ is exact, and because $s$ is independent of the randomness of the Binary Tree and of $\mathcal{B}$ (or $\{\mathcal{A}_1(u)\}$), oblivious accuracy guarantees apply directly conditioned on $s$:
  - In **Part 1**, total error is $\tilde{O}(\sqrt{w} + n^\gamma (3T)^\eta) = \tilde{O}(\sqrt{T/n} + n^\gamma T^\eta)$. Setting $n = \lceil T^{\frac{1/2 - \eta}{\gamma + 1/2}} \rceil$ (equivalently $n = T^{1/3 + \xi}$ with small $\xi > 0$ whenever $\gamma/3 + \eta < 1/3$) yields total error $\tilde{O}(T^{\frac{\gamma + \eta}{2\gamma + 1}})$, where $\frac{\gamma + \eta}{2\gamma + 1} < \frac{1}{3} \iff \frac{\gamma}{3} + \eta < \frac{1}{3}$.
  - In **Part 2**, $|H_{\mathrm{act}}(s)| \le 2T/w$. At each fixed $t \in [T]$, $\hat{D}_t^H - D_t^H(x; s)$ sums at most $2T/w$ independent sub-Gaussian random variables with individual bias $\le \beta_1$ and variance proxy $M(T)^2$. By sub-Gaussian concentration and a union bound over $t \in [T]$, with probability $\ge 1 - \beta/3$:
    $$\max_{t \in [T]} |\hat{D}_t^H - D_t^H(x; s)| \;\le\; \frac{2T}{w}\beta_1 + O\!\left(\sqrt{\frac{T}{w}\ln(T/\beta)}\, M(T)\right).$$
    Adding the light-part Binary Tree error $\tilde{O}(\sqrt{w}/\varepsilon)$ and balancing at $w = \Theta(T^{1/2+\alpha})$ gives $\tilde{O}(T^{1/4+\alpha/2})$. $\blacksquare$

---

### Theorem 5 (Deconvolution, Small-$T\varepsilon$ Parity-Fourier Bound & Toy-Family Escape)
We collect three rigorous partial results on the structure of 1-item unbiased presence estimation (and carefully delimit what they do and do not rule out):

1. **Exact 3-Point Discrete Laplace Deconvolution (Single Level):** Let $Z \sim \mathrm{DLap}(q)$ with $\Pr[Z=k] = \frac{1-q}{1+q} q^{|k|}$ ($q \in (0, 1)$). Its characteristic function is $\hat{\mu}(\omega) = \frac{(1-q)^2}{1+q^2-2q\cos\omega}$, whose exact inverse is the 3-point local operator
   $$g(y) = \begin{cases} 0 & y \le -1, \\ -\frac{q}{(1-q)^2} & y = 0, \\ 1 + \frac{q}{(1-q)^2} & y = 1, \\ 1 & y \ge 2. \end{cases}$$
   Then $\mathbb{E}[g(c + Z)] = \mathbb{1}[c > 0]$ **identically for all $c \in \mathbb{Z}_{\ge 0}$**, with exact closed-form variance at $c = 0$:
   $$\mathrm{Var}(g(Z)) \;=\; \frac{q(1 - q + q^2)}{(1 - q)^3} \;=\; \Theta\!\left((1-q)^{-3}\right), \qquad \lim_{q \to 1^-} (1-q)^3\,\mathrm{Var}(g(Z)) = 1.$$

2. **Parity-Fourier Bound for Additive Continual-Counting Noise (Rigorous in $T\varepsilon = O(1)$):** Let $Z = (Z_1, \dots, Z_T) \in \mathbb{Z}^T$ be *any* (possibly correlated) continual-counting noise vector satisfying pure $\varepsilon$-DP under step shifts: $Z \approx_{\varepsilon, 0} Z + \mathbf{1}_{\ge k}$ for all $k \in [T]$. Then for **all** $T \ge 1$ and **all** $\varepsilon > 0$:
   $$\min_{t \in [T]} \big|\mathbb{E}[(-1)^{Z_t}]\big| \;\le\; \frac{\sinh(\varepsilon/2)\, e^{T\varepsilon/2}}{\sqrt{T}}.$$
   In particular, in the small-$T\varepsilon$ regime ($T\varepsilon = O(1)$), $\min_{t \in [T]} |\mathbb{E}[(-1)^{Z_t}]| = O(\varepsilon / \sqrt{T})$.

   **Proof.** Let $s_t = (-1)^{Z_t} \in \{-1, +1\}$ and define consecutive products $w_k = s_{k-1} s_k$ ($s_0 = 1$), so $s_t = \prod_{j=1}^t w_j$. Shifting $Z \mapsto Z + \mathbf{1}_{\ge k}$ flips $s_k, \dots, s_T$ and therefore flips **only** the single coordinate $w_k$, so $p(w) \approx_{\varepsilon, 0} p(w^{\oplus k})$ for every $k \in [T]$ and $w \in \{-1, +1\}^T$. Write $p(w) = 2^{-T}(1 + f(w))$ with $1 + f(w) \ge 0$ and $\mathbb{E}_{w \sim \mathrm{Unif}}[1 + f(w)] = 1$. Since any two points $w, w'$ differ in at most $T$ coordinates, $1 + f(w) \le e^{T\varepsilon}\cdot \mathbb{E}[1 + f(w')] = e^{T\varepsilon}$. Moreover, for any $a, b > 0$ with $e^{-\varepsilon} \le a/b \le e^{\varepsilon}$, $(a - b)^2 \le (e^{\varepsilon/2} - e^{-\varepsilon/2})^2 a b = 4\sinh^2(\varepsilon/2)\, a b$. Applying this to $a = 1 + f(w)$ and $b = 1 + f(w^{\oplus 1}) \le e^{T\varepsilon}$ and taking expectation over $w \sim \mathrm{Unif}(\{-1,+1\}^T)$:
   $$\frac{1}{4}\mathbb{E}_{w}\!\left[(f(w) - f(w^{\oplus 1}))^2\right] \;\le\; \sinh^2(\varepsilon/2)\, e^{T\varepsilon}\,\mathbb{E}_w[1 + f(w)] \;=\; \sinh^2(\varepsilon/2)\, e^{T\varepsilon}.$$
   The $T$ prefix-parity characters $\chi_{S_t}(w) = \prod_{j=1}^t w_j = s_t$ ($S_t = \{1, \dots, t\}$) are distinct Fourier characters all containing coordinate $1$, with $\hat{f}(S_t) = \mathbb{E}_w[f(w)\chi_{S_t}(w)] = \mathbb{E}[(-1)^{Z_t}]$. By Parseval's identity:
   $$\sum_{t=1}^T \big(\mathbb{E}[(-1)^{Z_t}]\big)^2 \;=\; \sum_{t=1}^T \hat{f}(S_t)^2 \;\le\; \sum_{S \ni 1} \hat{f}(S)^2 \;=\; \frac{1}{4}\mathbb{E}_{w}\!\left[(f(w) - f(w^{\oplus 1}))^2\right] \;\le\; \sinh^2(\varepsilon/2)\, e^{T\varepsilon},$$
   whence $\min_{t \in [T]} |\mathbb{E}[(-1)^{Z_t}]| \le \sinh(\varepsilon/2) e^{T\varepsilon/2} / \sqrt{T}$. $\blacksquare$

   *Important scope caveats (two limitations):*
   - **(a) Fixed $\varepsilon$, large $T$ remains open:** The exponential factor $e^{T\varepsilon/2}$ makes the proved inequality nontrivial only when $T\varepsilon = O(1)$. Exact LPs for $T \in \{1, 2, 4, 6, 8\}$ across $\varepsilon \in \{0.5, 1.0, 2.0\}$ empirically exhibit $\eta^*(T, \varepsilon) := \max_p \min_t |\mathbb{E}[(-1)^{Z_t}]| = \Theta_\varepsilon(1/\sqrt{T})$ (e.g., at $\varepsilon = 1.0$, $1/(\eta^*\sqrt{T}) \in [2.16, 2.35]$), while at larger $\varepsilon$ (e.g., $\varepsilon = 3.0, T = 6$), $\eta^* = 0.6339 > \varepsilon/(2\sqrt{T}) = 0.6124$. Proving $\eta^*(T, \varepsilon) = O_\varepsilon(1/\sqrt{T})$ for fixed $\varepsilon$ as $T \to \infty$ is left open.
   - **(b) Small parity does NOT by itself rule out bounded deconvolution:** Even when $|\mathbb{E}[(-1)^{Z}]|$ is arbitrarily small, exact unbiased deconvolution of $\mathbb{1}[c > 0]$ can still have bounded norm! **Counterexample:** Let $Z \in \{0, 1\}$ with $\Pr[Z = 0] = b := \frac{1}{2} - h$ and $\Pr[Z = 1] = a := \frac{1}{2} + h$ for any $h \in (0, 1/2)$. Then $|\mathbb{E}[(-1)^Z]| = 2h \to 0$, yet the function $g(y) := 0$ for $y \le 0$ and $g(y) := 1 - (-b/a)^{y-1}$ for $y \ge 1$ satisfies $\mathbb{E}[g(c + Z)] = \mathbb{1}[c > 0]$ **identically for all $c \in \mathbb{Z}$**, with $\sup_{y \in \mathbb{Z}} |g(y)| = 1 + b/a < 2$ for every $h > 0$ (e.g., at $h = 0.001$, $|\mathbb{E}[(-1)^Z]| = 0.002$ and $\sup |g| = 1.996$). Although this $Z$ is not itself a DP continual counter, it shows that proving a general lower bound against additive-counter deconvolution requires more than bounding the parity Fourier coefficient.

3. **Non-Additive Constant-Variance Escape on the Restricted Toy Family $\{x(b), x'(b)\}$:** Consider the restricted 1-item strict-turnstile family $\mathcal{F}_m = \{x(b), x'(b) : b \in \{0,1\}^m\}$ of length $T = 3m+1$: $x(b)$ begins with $(u, +1)$ at $t = 1$ whereas $x'(b)$ begins with $\bot$, and for each block $k \in [m]$ (steps $3k-1, 3k, 3k+1$) both streams emit $((u, +1), \bot, (u, -1))$ if $b_k = 0$ and $(\bot, \bot, \bot)$ if $b_k = 1$. At the block midpoints $t_k = 3k$, both streams remain valid strict turnstile ($c_t \in \{0, 1, 2\}$) with $p_{t_k}(x(b)) = 1$ (flippancy $1$) and $p_{t_k}(x'(b)) = 1 - b_k$ (flippancy up to $2m$), while $x(b) \sim_{\mathrm{ev}} x'(b)$ (distance $1$) and $x(b), x(b')$ (resp. $x'(b), x'(b')$) are at event-level distance $2$ when $d_H(b, b') = 1$. Restricted strictly to $\mathcal{F}_m$ (with adjacency induced by event-level adjacency within $\mathcal{F}_m$), the causal mechanism
   $$Z := (x_1 - 1) + \mathrm{Lap}(1/\varepsilon), \qquad \tilde{b}_k := \frac{\mathrm{RR}_\varepsilon(b_k) - (1 - p_\varepsilon)}{2p_\varepsilon - 1} \;\;\Big(p_\varepsilon = \frac{e^\varepsilon}{1+e^\varepsilon}\Big), \qquad \hat{p}_{t_k} := 1 + \tilde{b}_k \cdot Z$$
   is **pure $O(\varepsilon)$-DP within $\mathcal{F}_m$** (in both $x_1$ and each $b_k$), **exact unbiased on $\mathcal{F}_m$** ($\mathbb{E}[\hat{p}_{t_k}] = 1 + b_k(x_1 - 1) = p_{t_k}$), and has **variance $O(1/\varepsilon^4)$ completely independent of $T$**.

   *Scope caveat:* This mechanism is **not** DP or unbiased on general turnstile streams (a single-event neighbor of a stream in $\mathcal{F}_m$ typically leaves $\mathcal{F}_m$). It serves solely as structural evidence that non-additive mechanisms can avoid $T$-dependence on this adversarial subfamily, not as a construction of a general $\mathcal{A}_1$.

### Remark 5.1 (Heuristic Calculation for Checkpointed $d$-Level Tree Deconvolution Schemes)
As a heuristic illustration of why naive marginal deconvolution of tree-based continual counters stalls at $T^{1/3}$, consider estimating $c_t(u)$ at $M$ checkpoints via a $d$-level tree of branching factor $b = M^{1/d}$ storing sibling prefix sums with i.i.d. $\mathrm{DLap}(q)$ node noise (so each $Z_t$ sums $d$ independent noises and changing one event affects $d \cdot b$ nodes). Under $(\varepsilon,\delta)$-DP, each node requires $1 - q = \tilde{\Theta}(\varepsilon/\sqrt{d M^{1/d}})$. Composing $d$ copies of the 3-point exact deconvolver $g$ from Theorem 5(1) yields a marginal $d$-fold deconvolver $g_d$ whose peak scales as
$$\|g_d\|_\infty \;=\; \Omega\!\left(c_0^d (1-q)^{-2d}\right) \;=\; \tilde{\Omega}\!\left(\frac{(c_0 d)^d M}{\varepsilon^{2d}}\right)$$
(with an exponential-in-$d$ constant $c_0^d$, where $c_0 \approx 4$ arises from composing 3-point operators of $\ell_1$-norm $\approx 2/(1-q)^2$), which is at least $\Omega(M)$ for every depth $d \ge 1$. Similarly, for full binary trees ($d = \log_2 T$), $|\hat{\mu}_d(\pi)|$ decays super-polynomially for Gaussian ($e^{-\Omega(\log^2 T)}$), Laplace ($(\log T)^{-\Omega(\log T)}$), and Cauchy ($e^{-\Omega(\log^{3/2} T)}$) node noise. *Caveat:* This calculation covers only specific checkpointed tree schemes using marginal exact unbiased deconvolution; it does not rule out biased estimators, joint use of all tree nodes, or non-additive continual mechanisms.

---

## 5. Self-Adversarial Audit & Numerical Observations

1. **Multiplicity $0/1$-vs-$1/2$ Boundary Trap (Test 1 in `verify.py`):**
   - Stream $x = ((u,+1), (u,+1), (u,-1), (u,+1), (u,-1), \dots)$ vs. $x' = (\bot, (u,+1), (u,-1), (u,+1), (u,-1), \dots)$ of length $T = 1000$ are valid strict turnstile neighbors differing in 1 event, yet $f_T(u)$ jumps from $1$ to $999$ (difference $T - 2$) and $\|D(x) - D(x')\|_2 = 22.36$.
   - While privately releasing $\max_u f_T(u)$ fails catastrophically, **online flippancy truncation** $p_t^{L,\mathrm{flip}}(u) = \mathbb{1}[p_t(u) = 1 \wedge f_t(u) \le w]$ *does* have bounded Binary Tree $\ell_2$-sensitivity $\le 2\sqrt{(2w+2)(L+1)}$ (and $\le \sqrt{(w+1)(L+1)}$ for item-level add/remove), and $N_t^{\mathrm{flip}}(w)$ has sensitivity $1$ (add/remove).
2. **Threshold-Crossing Audit (Test 2 in `verify.py`):**
   - Exhaustive verification over all $2,487$ valid strict-turnstile neighboring pairs at $T = 7$ ($w \in \{1, 2, 3, 4\}$) and $200$ adversarial trials at $T = 256, w = 16$ found zero violations of $D = D^L + D^H$, $|N_t(w; x) - N_t(w; x')| \le 1$, or any Binary Tree $\ell_2$-sensitivity bound.
3. **Honest Finite-$T$ Performance vs. Asymptotics of Algorithm C (Test 3 in `verify.py`):**
   - At moderate horizons ($T \le 16,384$, $\varepsilon = 1, \delta = 10^{-6}$), Algorithm C's polylogarithmic and AboveThreshold constant factors ($\tau_0 \approx 2472\text{--}4386$) make its finite-$T$ error **larger** than both Algorithm A (Checkpoint Batching) and Algorithm B (fixed flippancy split), and it remains at $w = 1$ on both worst-case and $k=5$ sparse streams because $N_T^{\mathrm{flip}}(1) \ll \tau_0$. Algorithm C's asymptotic advantage over Algorithm A on sparse streams emerges only at very large $T$ or large $\varepsilon$.
   - To verify that Algorithm C's adaptive switching actually works, Test 3 includes an explicit **Adaptivity-Trigger Regime** ($\varepsilon = 20, \delta = 10^{-4}, T = 6000$, $3000$ items each flipping twice so $N_T(1) = 3000 \gg \tau_0 = 165.0$ and $N_T(2) = 0$): Algorithm C starts at $w = 1$, transitions adaptively to $w = 2$, and achieves max error $81.1 \le 2.5\tau_1 = 478.6$.
4. **Collapsed vs. Uncollapsed $K$-Phase Audit (Test 4 in `verify.py`):**
   - Confirmed explicitly that the uncollapsed $K$-phase tree fails on a $T=101$ item with $m_{\mathrm{pub}} = 0$ ($101/101$ differing increments), whereas collapsing each private phase into a single synthetic increment satisfies the exact public-prefix identity, support $\le w + K$, and Binary Tree $\ell_2$-sensitivity $\le 2\sqrt{(w+K)(L+1)}$ with zero violations across $1,000$ random $K$-phase trials.
5. **1-Item Exact LP Benchmarks ($T = 1..4$, $\varepsilon = 0.2$, multiplicity capped at $c_t \le 2$):**
   - Exact LPs (Test 6 Part C) confirm $M_{\mathrm{ins}}^*(T, \varepsilon) \le M_{\mathrm{event}, c\le 2}^*(T, \varepsilon) \le M_{\mathrm{item}}^*(T, \varepsilon)$ across $T \in \{1, 2, 3, 4\}$, with event-level turnstile staying noticeably closer to insertion-only than to item-level at these small horizons.

---

## 6. Verification Suite Summary (`verify.py`)

All seven verification suites in [`verify.py`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-10/verify.py) (run via `uv run --with numpy --with scipy python3 verify.py`) pass with exit code 0:

- **Test 1 (Flippancy Trap):** On $T = 1000$, verified strict-turnstile neighbors differing in 1 event with flippancy jump $1 \to 999$ ($|\Delta f| = 998$), activity diff $= 1$, $\|D(x) - D(x')\|_2 = 22.36$, flippancy-truncation tree $\ell_2$-diff $= 6.40 \le 52.23$, and activity-truncation tree $\ell_2$-diff $= 5.48 \le 37.52$.
- **Test 2 (Exhaustive & Adversarial Sensitivity Audit):** Across all $2,487$ strict-turnstile pairs at $T = 7$ ($w = 1..4$) and $200$ adversarial trials at $T = 256, w = 16$, verified $D = D^L + D^H$, $|N_t(w; x) - N_t(w; x')| \le 1$, and all Binary Tree $\ell_2$-sensitivity bounds (at $T = 256, w = 16$: event add/rem $7.874 \le 25.456$, event replace $10.954 \le 36.000$, item add/rem $8.124 \le 12.369$).
- **Test 3 (Empirical Error Scaling & Adaptivity Trigger):**
  - *Worst-case $T^{1/3}$ streams* ($T \in \{256, 1024, 4096, 16384\}$, $\varepsilon = 1, \delta = 10^{-6}$): Alg. A error scales as $32.5 \to 62.9 \to 64.7 \to 138.8$ (empirical log-log slope $0.316 < 0.42$, vs. Naive $T^{1/2}$: $241.7 \to 2501.9$; Alg. B: $203.9 \to 871.2$; Alg. C: $687.4 \to 2490.2$).
  - *Sparse heavy-hitter streams* ($k = 5$ items flipping $T/10$ times, $T \in \{1024, 4096, 16384\}$): Alg. A ($61.6, 138.8, 217.5$) and Alg. B ($241.2, 529.3, 827.7$) outperform Alg. C ($1531.4, 1271.5, 1975.3$, with $\tau_0 = 2472, 3268, 4386$) at these moderate $T$ due to polylog/SVT constants.
  - *Adaptivity-trigger stream* ($\varepsilon = 20, \delta = 10^{-4}, T = 6000$, $N_T(1) = 3000, N_T(2) = 0$): Alg. C starts at $w = 1$, transitions adaptively to $w = 2$ ($\tau_0 = 165.0, \tau_1 = 191.4$), and achieves max error $81.1 \le 2.5\tau_1 = 478.6$.
- **Test 4 (Theorem 3 — Two-Phase & Collapsed $K$-Phase Barrier):**
  - *Part A:* Across $500$ random **signed-multiplicity** instances, verified exact Phase-2 identity $D_t^H = \sum_{u \in H} Y(u, -a_t(u))$ (0 violations) and exact $\ell_2$-sensitivities: strict ($c > 0$) $1.0000 \le 1.0000$ (add/rem), $1.4142 \le \sqrt{2}$ (replace); general ($c \neq 0$) $1.4142 \le \sqrt{2}$ (add/rem), $2.0000 \le 2.0000$ (replace).
  - *Part B:* Full two-phase mechanism (both low-activity Binary Tree $L$ and high-activity array $H$) on mixed streams at $T \in \{1024, 4096, 16384\}$: exact $L+H$ decomposition (0 violations) and max Phase-2 errors $2092.0 \le 6286.9$, $5368.4 \le 11117.9$, $7655.5 \le 19119.9$ (ratios $0.33\text{--}0.48$ of theoretical bound).
  - *Part C:* Verified uncollapsed counterexample ($101/101$ differing increments at $m_{\mathrm{pub}} = 0$) and verified the **collapsed** $K = 4, w = 6$ mechanism across $1,000$ trials (0 prefix-sum violations; max support ratio $0.800 \le 1$, max tree $\ell_2$ ratio $0.292 \le 1$, max stacked-$Y$ $\ell_2/\sqrt{K} = 1.000 \le 1$).
- **Test 5 (3-Point DLap Deconvolution & Small-Parity Counterexample):** Verified $\max_c |\mathbb{E}[g(c+Z)] - \mathbb{1}[c>0]| < 2.3 \times 10^{-15}$ and exact closed-form variance $\mathrm{Var}(g(Z)) = \frac{q(1-q+q^2)}{(1-q)^3}$ for $q \in \{0.5, 0.9, 0.98\}$ ($3.00, 819.00, 120099.00$). Verified small-parity counterexample at $h = 0.001$: $|\mathbb{E}[(-1)^Z]| = 0.0020$, $\max_c |\text{bias}| = 1.11 \times 10^{-16}$, $\sup |g| = 1.9960 < 2$.
- **Test 6 (Toy-Family Mechanism & Exact LPs):**
  - *Part A:* Verified $y_k = 1 + \tilde{b}_k Z$ on $\{x(b), x'(b)\}$ maintains constant variance $3.49\text{--}4.46$ across $m \in \{10, 100, 1000\}$ ($T \in \{31, 301, 3001\}$).
  - *Part B:* Verified Parity-Fourier LP across $\varepsilon \in \{0.5, 1.0, 2.0\}$ and $T \in \{1, 2, 4, 6, 8\}$ (e.g., $1/(\eta^*\sqrt{T}) \in [4.08, 5.07]$ at $\varepsilon = 0.5$; $[2.16, 2.35]$ at $\varepsilon = 1.0$; $[1.01, 1.31]$ at $\varepsilon = 2.0$), plus large-$\varepsilon$ check ($\varepsilon = 3.0, T = 6$: $\eta^* = 0.6339 > \varepsilon/(2\sqrt{T}) = 0.6124$, while obeying the exact bound $\le 7043.8$).
  - *Part C:* Verified 1-item unbiased pure $\varepsilon$-DP LP at $\varepsilon = 0.2$ for $T \in \{1, 2, 3, 4\}$ (with Event-Turnstile multiplicity capped at $c_t \le 2$): $\varepsilon M^*$ is Ins-Only $(1.1033, 1.4900, 1.5682, 1.7266) \le$ Event-Turn $(1.1033, 1.5262, 1.7482, 1.9147) \le$ Item-All $(1.1033, 1.9166, 2.0567, 2.5855)$.
- **Test 7 (Repaired Theorem 4 Released-Activation-Time Audit):** Across $500$ strict-turnstile trials ($T = 120, w = 16, n = 15$), verified exact $D_t = D_t^L + D_t^H$ (0 violations), unconditional light-part Binary Tree $\ell_2$-diff $\le 5.831$ (bad-event $4.000$) $\le 24.658$, Part 1 padded heavy stream length $\le 168 \le 360$ with $\le 1$ event difference and strict-turnstile validity, and Part 2 length-$T$ single-item stream with $\le 1$ event difference.

---

## 7. Open Roadmap to Close $\theta \in [1/4, 1/3]$

Our theorems sharpen the remaining event-level gap $\theta \in [1/4, 1/3]$ into two concrete mathematical targets:
1. **Upper-Bound Frontier ($\mathcal{P}(T^{1/3}, T)$ and 1-Item Unbiased Presence $\mathcal{A}_1$):** By Theorem 4(1) and HSS'24 Theorem 7, beating $T^{1/3}$ is equivalent to constructing a non-output-determined event-level $(\varepsilon,\delta)$-DP algorithm for the fixed-universe core $\mathcal{P}(n, T)$ achieving error $o(n)$ at $n = T^{1/3}$. By Theorem 4(2), a sufficient condition is constructing a 1-item event-level $(\varepsilon,\delta)$-DP unbiased presence estimator $\mathcal{A}_1$ on arbitrary streams $z \in \{-1, 0, +1\}^T$ with sub-Gaussian scale $M(T) = O(T^\alpha)$ for any $\alpha < 1/6$ (with $\alpha = 0$ closing Problem #10 at $\tilde{\Theta}(T^{1/4})$).
2. **Lower-Bound Frontier (Beyond Oblivious Two-Phase Reductions):** By Theorem 3, any lower bound surpassing $\tilde{\Omega}(T^{1/4})$ under event-level $(\varepsilon,\delta)$-DP must break the oblivious two-phase Phase-2-output mold—either by measuring error during private phases, adapting queries to intermediate outputs, or interleaving private updates and queries across $K \gg 1$ phases on $n \approx T^{1/3}$ items.

---

## References

- **Aamand, Chen, Silwal (2026):** A. Aamand, J. Y. Chen, S. Silwal, *Continual observation turnstile count-distinct with multiplicative error*, arXiv:2602.10360 (Feb 2026).
- **Andersson, Jain, Sivakumar (2026):** J. D. Andersson, P. Jain, S. Sivakumar, *Matrix factorization improvements for continual turnstile count-distinct*, arXiv:2601.02257 (Jan 2026).
- **Aryanfard, Henzinger, Saulpic, Sricharan (2025):** A. Aryanfard, M. Henzinger, D. Saulpic, A. R. Sricharan, *Continual observation under turnstile/dynamic updates*, arXiv:2512.15981 (Dec 2025).
- **Bun, Ullman, Vadhan (2014):** M. Bun, J. Ullman, S. Vadhan, *Fingerprinting codes and the price of approximate differential privacy*, STOC 2014 / SIAM J. Comput. 47(5).
- **Cummings, Epasto, Mao, Mukherjee, Ou, Zhong (2025):** R. Cummings, A. Epasto, J. Mao, T. Mukherjee, W. Ou, P. Zhong, *Space-efficient continual count-distinct under differential privacy*, arXiv:2505.23682 (May 2025).
- **Dwork, Roth (2014):** C. Dwork, A. Roth, *The Algorithmic Foundations of Differential Privacy*, Foundations and Trends in Theoretical Computer Science 9(3–4).
- **Henzinger, Sricharan, Steiner (2024) [HSS'24]:** M. Henzinger, A. R. Sricharan, T. A. Steiner, *Private continual counting of distinct elements in turnstile streams*, APPROX/RANDOM 2024, arXiv:2408.11637.
- **Jain, Kalemaj, Raskhodnikova, Sivakumar, Smith (2023) [JKRSS'23]:** P. Jain, I. Kalemaj, S. Raskhodnikova, S. Sivakumar, A. Smith, *Counting distinct elements in the turnstile model with differential privacy under continual observation*, NeurIPS 2023, arXiv:2306.06723.
- **Raskhodnikova, Steiner (2024/2026):** S. Raskhodnikova, T. A. Steiner, *Differentially private fully dynamic graph algorithms*, arXiv:2409.17623 (updated 2026).
- **Steinke, Ullman (2015):** T. Steinke, J. Ullman, *Interactive fingerprinting codes and the hardness of preventing false discovery*, COLT 2015.
