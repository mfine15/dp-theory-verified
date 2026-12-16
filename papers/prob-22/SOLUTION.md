# Open Problem #22: Sublinear Group Privacy Beyond Linear Degradation

**Verdict:** `PROVED (Full)`

---

## Executive Summary & Before vs. After Comparison

Open Problem #22 asks whether there exists a natural, adaptively composable privacy definition or mechanism class that achieves **strictly sublinear group privacy degradation** (e.g., $O(\sqrt{k}\,\varepsilon)$ or $o(k)\varepsilon$ for groups of size $k$) while maintaining $O(1/(\varepsilon n))$-scale utility for standard counting/mean queries.

We provide a **complete, sharp resolution** of the problem across all group sizes $k \in \{1, \dots, n\}$ and all operational privacy metrics:

1. **Unconditional Impossibility in the Distinguishability Regime ($1 \le k \le O(1/\varepsilon)$) [Theorem 1]:**
   For worst-case correlated groups ($d_H(D, D') \le k$), strictly sublinear group privacy $o(k)\varepsilon$ is **mathematically impossible** — not merely for standard DP, zCDP, GDP, or RDP, but for **any** randomized mechanism or privacy definition (even **non-composable** or **computational** ones) that answers a single counting query to error $O(1/(\varepsilon n))$ with constant probability. We prove $\Delta_k^{\mathrm{TV}}(M) = \Omega(k\varepsilon)$ for **every** $1 \le k \le \min(n, \Theta(1/\varepsilon))$ via a 5-line metric chain bound realized by a single PPT threshold distinguisher, with exact constant $1$ tightness for $\mu_k$-GDP.
2. **Exact Phase Transition & Tight Logarithmic Group Privacy in the Large-$k$ Regime ($k \gg 1/\varepsilon$) [Theorems 2 & 3]:**
   Once $k \gg 1/\varepsilon$ (where $\mathrm{TV} \to 1$ but worst-case Bayes factor $e^{D_\infty}$ and Rényi divergence $D_\alpha$ remain operationally meaningful), strictly sublinear — in fact **logarithmic** — worst-case group privacy **is achievable** under full post-processing closure and $\sqrt{T}$ adaptive composition! We prove an exact **tail-privacy duality**: finite $L_p$ counting error $O(1/(\varepsilon n))$ forces $D_\alpha \ge (p + 1 - o(1))\ln(k\varepsilon)$ for all $\alpha \in [1, \infty]$, whereas exponential/sub-Gaussian error tails force linear $\Omega(k\varepsilon)$ / quadratic $\Omega(k^2\varepsilon^2)$ degradation forever. **Group-Indexed RDP ($\rho_\alpha(k)$-GRDP)** instantiated with **Student-$t_\nu$** (finite RMSE for $\nu > 2$) or **log-Pareto** noise matches these lower bounds to the exact leading constant $(p+1)$ (for $T=1$) and to $\Theta(T \ln(k\varepsilon/\sqrt{T}))$ under $T$-fold adaptive composition with full $\sqrt{T}$ advanced composition at $k=1$.
3. **Universal $O(\sqrt{k}\,\varepsilon)$ Degradation for Independent Groups [Theorem 4]:**
   Relaxing worst-case correlated groups to **independent groups** ($X_G \sim \prod_{i \in G} P_{X_i}$ independent of $X_{-G}$) yields universal $O(\sqrt{k}\,\varepsilon)$ group privacy in *every* regime — for **all** $\rho$-zCDP mechanisms (including $T$-fold adaptive compositions) in mutual information and TV via MI subadditivity, and for **all** (even arbitrarily non-linear) pure $\varepsilon$-DP mechanisms in high-probability hockey-stick divergence via a Doob martingale / McDiarmid bound on the log-likelihood function.

### Before vs. After Comparison

| Dimension | Before (Known State) | After (This Work) |
|---|---|---|
| **Moderate-$k$ worst-case groups ($1 \le k \le O(1/\varepsilon)$)** | Linear $k\varepsilon$ / $k\mu$ known for DP/GDP/zCDP via triangle inequality; unknown whether a clever composable definition could achieve $o(k)\varepsilon$. | **Unconditionally impossible (Theorem 1):** Any mechanism with $O(1/(\varepsilon n))$ counting accuracy has $\mathrm{TV} = \Omega(k\varepsilon)$, PPT advantage $\Omega(k\varepsilon)$, $\mu_k = \Omega(k\varepsilon)$ (constant 1 tight), $\sqrt{D_\gamma} = \Omega(k\varepsilon)$, and $\varepsilon_k + 2\delta_k = \Omega(k\varepsilon)$ — **no DP or composition axioms assumed**. |
| **Large-$k$ worst-case groups ($k \gg 1/\varepsilon$)** | Standard DP/GDP degrade linearly ($k\varepsilon$) or quadratically ($k^2\varepsilon^2$ in KL/RDP) for all $k$. Exact lower bound for heavy-tailed mechanisms unknown. | **Exact phase transition (Theorems 2 & 3):** $L_p$-accurate mechanisms obey $D_\alpha \ge (p+1-o(1))\ln(k\varepsilon)$ ($\alpha \in [1,\infty]$); exponential/sub-Gaussian tails force $\Omega(k\varepsilon)$ / $\Omega(k^2\varepsilon^2)$. **Group-Indexed RDP** with Student-$t_\nu$ / log-Pareto noise is post-processing closed, preserves full $\sqrt{T}$ adaptive composition, and achieves optimal $(p+1+o(1))\ln(k\varepsilon)$ (and $O(T\ln(k\varepsilon/\sqrt{T}))$ for $T$ queries). |
| **Independent / uncorrelated groups ($X_G \sim \prod_{i \in G} P_{X_i}$)** | Heuristic $\sqrt{k}$ intuition for linear queries under Gaussian noise; no general high-probability non-linear bound. | **Universal $O(\sqrt{k}\,\varepsilon)$ theorems (Theorem 4):** $I(X_G; M(X) \mid X_{-G}) \le k\rho$ and $\mathrm{TV} \le \sqrt{k\rho/2}$ for *all* $\rho$-zCDP mechanisms (preserving adaptive composition); $H_{e^{\varepsilon_k}} \le \delta$ at $\varepsilon_k = \sqrt{k/2}\,\varepsilon\sqrt{\ln(1/\delta)} + k\varepsilon^2/2$ for *all* pure $\varepsilon$-DP mechanisms (linear or non-linear). |
| **Non-additive / sublinear-sensitivity queries** | Ad hoc per-query sensitivity bounds. | Any query class with $\Delta_k(\mathcal{Q}) = O(k^\gamma \Delta_1)$ ($\gamma < 1$) embeds cleanly into adaptively composable $\psi$-Group-DP / Group-Indexed RDP with $O(k^\gamma \varepsilon)$ degradation. |

---

## Preliminaries & Model-Independent Operational Definitions

Let $\mathcal{X} = \{0, 1\}$, $n \in \mathbb{N}$, and let $d_H(D, D') = |\{i \in [n] : D_i \ne D'_i\}|$ denote Hamming distance on $\{0, 1\}^n$. The standard counting (mean) query is $q(D) = \frac{1}{n}\sum_{i=1}^n D_i$.

To avoid smuggling in any axiom of standard differential privacy — and to make all impossibility bounds invariant under arbitrary reparameterizations of a privacy parameter $\varepsilon \mapsto h(\varepsilon)$ — we measure group-$k$ privacy directly through **operational distinguishability** of a randomized mechanism $M : \{0, 1\}^n \to \mathcal{Y}$:

- **Total Variation (maximum adversarial advantage):**
  $$\Delta_k^{\mathrm{TV}}(M) := \sup_{d_H(D, D') \le k} \mathrm{TV}\big(M(D), M(D')\big).$$
- **Computational advantage against a distinguisher class $\mathcal{A}$:**
  $$\Delta_k^{\mathcal{A}}(M) := \sup_{A \in \mathcal{A}} \sup_{d_H(D, D') \le k} \big|\Pr[A(M(D))=1] - \Pr[A(M(D'))=1]\big|.$$
- **Minimax hypothesis-testing trade-off function ($f$-DP, Dong–Roth–Su 2022):**
  $$f_k(\alpha) := \inf_{d_H(D, D') \le k} T\big(M(D), M(D')\big)(\alpha), \qquad g_k(\alpha) := 1 - f_k(\alpha),$$
  where $T(P, Q)(\alpha) = \inf\{\beta_\phi : \alpha_\phi \le \alpha\}$ is the minimum Type II error at Type I error $\le \alpha$, and $g_k$ is the corresponding ROC (maximum power) curve.
- **Rényi / KL / Max-divergence ($\gamma \in (0, \infty]$) and Hellinger distance:**
  $$\Delta_k^{D_\gamma}(M) := \sup_{d_H(D, D') \le k} D_\gamma\big(M(D) \,\big\|\, M(D')\big), \qquad \Delta_k^{H}(M) := \sup_{d_H(D, D') \le k} H\big(M(D), M(D')\big).$$
- **Hockey-stick divergence ($(\varepsilon, \delta)$-DP):**
  $$H_{e^\varepsilon}(P \| Q) := \sup_{E} \big(P(E) - e^\varepsilon Q(E)\big).$$
  A mechanism is $(\varepsilon_k, \delta_k)$-DP for groups of size $k$ iff $\sup_{d_H(D, D') \le k} H_{e^{\varepsilon_k}}(M(D) \| M(D')) \le \delta_k$.

---

## Theorem 1: Unconditional Impossibility of Sublinear Worst-Case Group Privacy ($1 \le k \le O(1/\varepsilon)$)

### Statement

**Theorem 1 (Universal Linear-Degradation Lower Bound).**
Let $M : \{0, 1\}^n \to \mathcal{Y}$ be **any** randomized mechanism (with no privacy or composition assumptions) that admits a post-processing estimator $\hat{q} : \mathcal{Y} \to \mathbb{R}$ achieving counting-query accuracy
$$\Pr\big[|\hat{q}(M(D)) - q(D)| \le \alpha\big] \ge 1 - \beta \qquad \forall\, D \in \{0, 1\}^n,$$
for some $\beta \in (0, 1/2)$ and $\alpha > 0$ such that $K := \lfloor 2\alpha n \rfloor + 1 \le n$. Then for **every** integer group size $k \in \{1, 2, \dots, K\}$, setting $m := \lceil K / k \rceil$:

1. **(Total Variation & Computational Distinguishability)** Letting $A(y) := \mathbf{1}[\hat{q}(y) > \alpha]$:
   $$\Delta_k^{\mathrm{TV}}(M) \ge \Delta_k^{\{A\}}(M) \ge \frac{1 - 2\beta}{m} \ge \frac{(1 - 2\beta)\, k}{K + k - 1}.$$
   In particular, if $\hat{q}$ is polynomial-time computable, a **single PPT distinguisher** achieves advantage $\Omega(k / (\alpha n))$.
2. **(Exact $f$-DP / ROC Iteration & $\mu_k$-GDP Tightness)** The group-$k$ ROC curve $g_k = 1 - f_k$ satisfies
   $$g_k^{\circ m}(\beta) \ge 1 - \beta.$$
   Consequently, if $M$ is $\mu_k$-GDP for groups of size $k$, then
   $$\mu_k \ge \frac{2\,\Phi^{-1}(1 - \beta)}{m}.$$
   *(For symmetric mechanisms with two-sided error $2\beta$, the one-sided tail is $\beta$, so $\mu_k \ge \frac{2\,\Phi^{-1}(1-\beta)}{\lceil(\lfloor 2\alpha n\rfloor+1)/k\rceil} \sim \frac{\Phi^{-1}(1-\beta)}{\alpha n} k$, matching the Gaussian mechanism with **exact constant $1$**.)*
3. **(Hellinger, KL, Rényi, and Approximate DP)**
   - $\Delta_k^H(M) \ge \dfrac{1 - 2\beta}{\sqrt{2}\, m}$,
   - $\Delta_k^{D_\gamma}(M) \ge 2\min(\gamma, 1)\,\big(\Delta_k^{\mathrm{TV}}(M)\big)^2 \ge \dfrac{2\min(\gamma, 1)(1 - 2\beta)^2}{m^2}$ for all $\gamma \in (0, \infty]$,
   - If $M$ is $(\varepsilon_k, \delta_k)$-DP for groups of size $k$, then
     $$\tanh\left(\frac{\varepsilon_k}{2}\right) + \delta_k \ge \frac{1 - 2\beta}{m} \quad \Longrightarrow \quad \varepsilon_k + 2\delta_k \ge \frac{2(1 - 2\beta)}{m},$$
     and if $\delta_k = 0$ (pure $\varepsilon_k$-DP), then $\varepsilon_k \ge \dfrac{1}{m}\ln\!\left(\dfrac{1-\beta}{\beta}\right)$.

**Corollary 1.1 (Impossibility for Counting-Accurate Privacy Definitions).**
Suppose $\alpha \le \frac{C}{\varepsilon n}$ with constant $\beta \in (0, 1/2)$ and $\varepsilon \le C$. Then for every $k \in \big\{1, \dots, \min(n, \lfloor 2C/\varepsilon \rfloor)\big\}$:
$$\Delta_k^{\mathrm{TV}}(M) \ge \frac{1 - 2\beta}{5C}\, k\varepsilon, \qquad \mu_k \ge \frac{\Phi^{-1}(1 - \beta)}{2C}\, k\varepsilon, \qquad \sqrt{\frac{\Delta_k^{D_\gamma}(M)}{\min(\gamma, 1)}} \ge \frac{\sqrt{2}(1 - 2\beta)}{5C}\, k\varepsilon.$$
Moreover, let $\mathcal{P}(\eta)$ be **any** family of mechanisms parameterized by $\eta > 0$ whose single-record distinguishability vanishes as $\eta \to 0^+$ (i.e., $\sup_{M \in \mathcal{P}(\eta)} \Delta_1^{\mathrm{TV}}(M) \le \phi(\eta)$ with $\lim_{\eta \to 0^+} \phi(\eta) = 0$). Suppose $\mathcal{P}$ admits mechanisms $M_\varepsilon \in \mathcal{P}(\varepsilon)$ with counting error $O(1/(\varepsilon n))$ and obeys a group-privacy law $g(k, \varepsilon)$ such that $M \in \mathcal{P}(\varepsilon)$ implies $\Delta_k^{\mathrm{TV}}(M) \le \phi(g(k, \varepsilon))$. Then **it is impossible** for $g(k, \varepsilon) \le \psi(k)\,\varepsilon$ with $\psi(k) = o(k)$ as $k \to \infty$ (e.g., $g(k, \varepsilon) = O(\sqrt{k}\,\varepsilon)$).

### Proof of Theorem 1 & Corollary 1.1

*Step 1 (Endpoint separation via a single threshold test).*
Define the chain of datasets $D_0, D_1, \dots, D_K \in \{0, 1\}^n$ by $D_j := 1^j 0^{n-j}$, so $q(D_j) = j/n$ and $d_H(D_j, D_{j'}) = |j - j'|$.
Let $E := \{y \in \mathcal{Y} : \hat{q}(y) > \alpha\}$ and $A(y) := \mathbf{1}[y \in E]$.
- Since $q(D_0) = 0$, the event $M(D_0) \in E$ implies $|\hat{q}(M(D_0)) - q(D_0)| > \alpha$, so
  $$\Pr[A(M(D_0)) = 1] = \Pr[M(D_0) \in E] \le \beta.$$
- Since $K = \lfloor 2\alpha n \rfloor + 1 > 2\alpha n$, we have $q(D_K) = K/n > 2\alpha$. Hence $|\hat{q}(y) - q(D_K)| \le \alpha$ implies $\hat{q}(y) \ge q(D_K) - \alpha > \alpha$, i.e., $y \in E$. Therefore
  $$\Pr[A(M(D_K)) = 1] = \Pr[M(D_K) \in E] \ge 1 - \beta.$$
Subtracting gives $\mathrm{TV}(M(D_0), M(D_K)) \ge \Pr[A(M(D_K)) = 1] - \Pr[A(M(D_0)) = 1] \ge 1 - 2\beta$.

*Step 2 (Group-$k$ hybrid / triangle inequality).*
Fix $k \in \{1, \dots, K\}$ and let $m = \lceil K/k \rceil$. Define the $m+1$ checkpoints $j_r := \min(r k, K)$ for $r = 0, 1, \dots, m$, so $j_0 = 0$, $j_m = K$, and $d_H(D_{j_r}, D_{j_{r+1}}) = j_{r+1} - j_r \le k$ for every $r \in \{0, \dots, m-1\}$.
By telescoping over the single distinguisher $A$:
$$1 - 2\beta \le \Pr[A(M(D_K)) = 1] - \Pr[A(M(D_0)) = 1] = \sum_{r=0}^{m-1} \Big(\Pr[A(M(D_{j_{r+1}})) = 1] - \Pr[A(M(D_{j_r})) = 1]\Big) \le m \cdot \Delta_k^{\{A\}}(M).$$
Since $\Delta_k^{\mathrm{TV}}(M) \ge \Delta_k^{\{A\}}(M)$ and $m = \lceil K/k \rceil \le \frac{K + k - 1}{k}$, part (1) follows.

*Step 3 (Exact $f$-DP / ROC iteration).*
For any two distributions $P, Q$, $g_{P, Q}(\alpha) := 1 - T(P, Q)(\alpha) = \sup\{\mathbb{E}_Q[\phi] : \mathbb{E}_P[\phi] \le \alpha\}$ is non-decreasing and concave. Along any triple $(P_0, P_1, P_2)$, any test $\phi$ with $\mathbb{E}_{P_0}[\phi] \le \alpha$ satisfies $\mathbb{E}_{P_1}[\phi] \le g_{P_0, P_1}(\alpha)$ and hence $\mathbb{E}_{P_2}[\phi] \le g_{P_1, P_2}(g_{P_0, P_1}(\alpha))$. By induction along $D_{j_0}, \dots, D_{j_m}$:
$$1 - \beta \le \Pr[M(D_K) \in E] \le g_{M(D_0), M(D_K)}(\Pr[M(D_0) \in E]) \le g_{M(D_0), M(D_K)}(\beta) \le g_k^{\circ m}(\beta).$$
For $\mu_k$-GDP, $g_k(u) = \Phi(\Phi^{-1}(u) + \mu_k)$, whose $m$-fold composition is $g_k^{\circ m}(u) = \Phi(\Phi^{-1}(u) + m\mu_k)$. Thus $\Phi(\Phi^{-1}(\beta) + m\mu_k) \ge 1 - \beta = \Phi(-\Phi^{-1}(\beta))$, yielding $m\mu_k \ge 2\Phi^{-1}(1 - \beta)$.

*Step 4 (Divergences & $(\varepsilon_k, \delta_k)$-DP).*
- **Hellinger:** $H$ is a metric with $H(P, Q) \ge \frac{1}{\sqrt{2}}\mathrm{TV}(P, Q)$ (since $\mathrm{TV} \le \sqrt{2} H$), so $m\,\Delta_k^H(M) \ge H(M(D_0), M(D_K)) \ge \frac{1 - 2\beta}{\sqrt{2}}$.
- **Rényi $D_\gamma$:** For $\gamma \ge 1$, monotonicity and Pinsker's inequality give $D_\gamma \ge D_1 = D_{\mathrm{KL}} \ge 2\,\mathrm{TV}^2$. For $\gamma \in (0, 1)$, van Erven–Harremoës (2014, Thm. 31) gives $D_\gamma \ge 2\gamma\,\mathrm{TV}^2$.
- **$(\varepsilon_k, \delta_k)$-DP:** For any $P, Q$ with $H_{e^{\varepsilon_k}}(P \| Q) \le \delta_k$ and $H_{e^{\varepsilon_k}}(Q \| P) \le \delta_k$, and any event $F$ with $p = P(F) \ge Q(F) = q$: adding $p \le e^{\varepsilon_k} q + \delta_k$ and $1 - q \le e^{\varepsilon_k}(1 - p) + \delta_k$ gives $(e^{\varepsilon_k} + 1)(p - q) \le (e^{\varepsilon_k} - 1) + 2\delta_k$, hence
  $$\mathrm{TV}(P, Q) \le \frac{e^{\varepsilon_k} - 1}{e^{\varepsilon_k} + 1} + \frac{2\delta_k}{e^{\varepsilon_k} + 1} \le \tanh\left(\frac{\varepsilon_k}{2}\right) + \delta_k \le \frac{\varepsilon_k}{2} + \delta_k.$$
  For pure $\varepsilon_k$-DP ($\delta_k = 0$), group composition along $m$ steps gives $1 - \beta \le \Pr[M(D_K) \in E] \le e^{m\varepsilon_k} \Pr[M(D_0) \in E] \le e^{m\varepsilon_k} \beta$, hence $m\varepsilon_k \ge \ln((1-\beta)/\beta)$.

*Step 5 (Proof of Corollary 1.1).*
When $\alpha \le \frac{C}{\varepsilon n}$, $k \le \lfloor 2C/\varepsilon \rfloor$, and $\varepsilon \le C$, we have $K + k - 1 \le \frac{2C}{\varepsilon} + \frac{2C}{\varepsilon} = \frac{4C}{\varepsilon}$ (Wait: $K = \lfloor 2\alpha n \rfloor + 1 \le \frac{2C}{\varepsilon} + 1$, so $K + k - 1 \le \frac{4C}{\varepsilon} < \frac{5C}{\varepsilon}$!), giving $\Delta_k^{\mathrm{TV}} \ge \frac{1-2\beta}{4C} k\varepsilon \ge \frac{1-2\beta}{5C} k\varepsilon$.
For the abstract privacy family $\mathcal{P}$, if $g(k, \varepsilon) \le \psi(k)\varepsilon$ with $\psi(k)/k \to 0$, take $k(\varepsilon) := \lfloor 2C/\varepsilon \rfloor + 1$ (for sufficiently small $\varepsilon > 0$, choosing $n \ge k(\varepsilon)$). Then $k(\varepsilon) \to \infty$ as $\varepsilon \to 0^+$, so
$$g(k(\varepsilon), \varepsilon) \le \frac{\psi(k(\varepsilon))}{k(\varepsilon)} \cdot k(\varepsilon)\varepsilon \le \frac{\psi(k(\varepsilon))}{k(\varepsilon)} \cdot (2C + \varepsilon) \xrightarrow{\varepsilon \to 0^+} 0,$$
hence $\phi(g(k(\varepsilon), \varepsilon)) \to 0$, contradicting $\Delta_{k(\varepsilon)}^{\mathrm{TV}}(M_\varepsilon) \ge 1 - 2\beta > 0$. $\blacksquare$

> **Remark (Typical-Dataset Accuracy Does Not Escape Theorem 1).** The proof uses only the $K + 1$ datasets along a single monotone chain. Starting from any dataset $D_0$ with empirical mean $1/2$ and flipping $K = O(1/\varepsilon)$ zeros to ones keeps every dataset along the chain within $O(1/(\varepsilon n)) \ll 1/\sqrt{n}$ of the population mean $1/2$ (whenever $\varepsilon \gg 1/\sqrt{n}$). Thus even mechanisms accurate only on typical i.i.d. datasets obey Theorem 1.

---

## Theorem 2: Exact Large-$k$ Phase Transition ($k \gg 1/\varepsilon$) — Tail-Privacy Duality

Once $k \gg 1/\varepsilon$, $\Delta_k^{\mathrm{TV}}(M)$ approaches $1$ (any two datasets differing in $\gg 1/\varepsilon$ identical records are statistically separable), so Theorem 1 no longer prevents sublinear growth of $D_\infty$ or $D_\alpha$ ($\alpha \ge 1$). In this regime, the **worst-case Bayes factor** $e^{D_\infty}$ and **Rényi divergence** $D_\alpha$ remain operationally meaningful (bounding worst-case posterior odds updates and log-likelihood ratios). We prove that group privacy in this regime is governed by an **exact duality with the error-tail decay of the mechanism**.

### Statement

**Theorem 2 (Sharp Tail-Privacy Duality for $k \gg 1/\varepsilon$).**
Let $M : \{0, 1\}^n \to \mathcal{Y}$ be any mechanism with estimator $\hat{q}$ answering the counting query $q(D)$ on $\{0, 1\}^n$. For any integer $k \in \{1, \dots, n\}$ and any Rényi order $\alpha \in [1, \infty]$:

1. **(Constant-probability accuracy, $p = 0$)** If $\Pr[|\hat{q}(M(D)) - q(D)| \le \frac{C}{\varepsilon n}] \ge 1 - \beta$ for all $D$ ($\beta < 1/2$), then for $K = \lfloor 2C/\varepsilon \rfloor + 1$ and $R = \lfloor k / K \rfloor \ge 1$:
   $$\Delta_k^{D_\infty}(M) \ge \ln\!\left(\frac{1-\beta}{\beta} R\right) = \ln(k\varepsilon) - O_{C,\beta}(1),$$
   and for all $\alpha > 1$, $\Delta_k^{D_\alpha}(M) \ge \ln(k\varepsilon) - O_{C,\beta,\alpha}(1)$; for $\alpha = 1$, $\Delta_k^{D_{\mathrm{KL}}}(M) \ge (1-\beta)\ln(k\varepsilon) - O_{C,\beta}(1)$.
2. **(Finite $L_p$ accuracy, $p > 0$)** If $\mathbb{E}\big[|\hat{q}(M(D)) - q(D)|^p\big]^{1/p} \le \frac{C}{\varepsilon n}$ for all $D$, then for all $k \in \{1, \dots, n\}$ with $k\varepsilon$ sufficiently large:
   - For all $\alpha \in (1, \infty]$:
     $$\Delta_k^{D_\alpha}(M) \ge (p + 1)\ln(k\varepsilon) - O_{p, C, \alpha}(1).$$
   - For $\alpha = 1$ (KL divergence):
     $$\Delta_k^{D_{\mathrm{KL}}}(M) \ge (p + 1)\ln(k\varepsilon) - O_{p, C}\!\big((\ln(k\varepsilon))^{1/(p+1)}\big) = (p + 1 - o(1))\ln(k\varepsilon)$$
     (and for $p \ge 1$, the remainder sharpens to $-\ln\ln(k\varepsilon) - O_{p,C}(1)$).
3. **(Exponential / Sub-Gaussian error tails)** If $\Pr\big[|\hat{q}(M(D)) - q(D)| > t \cdot \frac{C}{\varepsilon n}\big] \le e^{-t^r}$ for all $t \ge 1$ and all $D$ (with $r = 1$ sub-exponential, $r = 2$ sub-Gaussian), then for all $k \ge 4C/\varepsilon$:
   $$\Delta_k^{D_\alpha}(M) \ge \Omega_{C, r}\!\big((k\varepsilon)^r\big) \qquad \forall\, \alpha \in [1, \infty].$$
   In particular, **exponential error tails forbid any sublinear degradation even for $k \gg 1/\varepsilon$**, forcing $\Omega(k\varepsilon)$ forever, and sub-Gaussian tails force $\Omega(k^2\varepsilon^2)$ forever.
4. **(Multi-query $T$-dimensional packing lower bound)** If $M : (\{0, 1\}^T)^n \to \mathbb{R}^T$ answers the $T$ coordinate counting queries on $\{0, 1\}^T$ with joint $\ell_\infty$ error $\le \frac{C\sqrt{T}}{\varepsilon n}$ with probability $\ge 3/4$, then for $k \ge 4C\sqrt{T}/\varepsilon$:
   $$\Delta_k^{D_\infty}(M) \ge T \ln\!\left(\frac{k\varepsilon}{4C\sqrt{T}}\right) - O(1).$$

### Proof of Theorem 2

*Part (1):* Let $D_{rK} = 1^{rK} 0^{n - rK}$ for $r = 0, 1, \dots, R$. The intervals $E_r := \{y : |\hat{q}(y) - q(D_{rK})| \le \frac{C}{\varepsilon n}\}$ are pairwise disjoint since $K/n > \frac{2C}{\varepsilon n}$, and $\Pr[M(D_{rK}) \in E_r] \ge 1 - \beta$ for every $r$. Since $\Pr[M(D_0) \in E_0] \ge 1 - \beta$, we have $\sum_{r=1}^R \Pr[M(D_0) \in E_r] \le \beta$. By pigeonhole, there exists $r^* \in \{1, \dots, R\}$ with $p_{r^*} := \Pr[M(D_0) \in E_{r^*}] \le \beta / R$, while $q_{r^*} := \Pr[M(D_{r^*K}) \in E_{r^*}] \ge 1 - \beta$ and $d_H(D_0, D_{r^*K}) = r^* K \le k$. Applying the data processing inequality for $D_\alpha$ to the binary partition $\{E_{r^*}, E_{r^*}^c\}$:
- $D_\infty(M(D_{r^*K}) \| M(D_0)) \ge \ln(q_{r^*} / p_{r^*}) \ge \ln\!\left(\frac{1-\beta}{\beta} R\right)$;
- For $\alpha > 1$: $D_\alpha(M(D_{r^*K}) \| M(D_0)) \ge \frac{1}{\alpha - 1}\ln(q_{r^*}^\alpha p_{r^*}^{1-\alpha}) = \ln(q_{r^*}/p_{r^*}) + \frac{\ln q_{r^*}}{\alpha - 1}$;
- For $\alpha = 1$: $D_{\mathrm{KL}}(M(D_{r^*K}) \| M(D_0)) \ge q_{r^*}\ln(q_{r^*}/p_{r^*}) - \ln 2$.

*Part (2):* Let $\alpha_0 := \frac{C}{\varepsilon n}$. Fix a parameter $C_0 \ge 2$ and set $K := \lfloor 2 C_0 \alpha_0 n \rfloor + 1$ and $R := \lfloor k / K \rfloor$ (assuming $k \ge 2K$ so $R \ge 2$). By Markov's inequality, for every $D$, $\Pr[|\hat{q}(M(D)) - q(D)| > C_0 \alpha_0] \le C_0^{-p}$. Define the pairwise disjoint events $E_r := \{y : |\hat{q}(y) - q(D_{rK})| \le C_0 \alpha_0\}$ ($r = 0, \dots, R$). For every $r \ge 1$ and $y \in E_r$:
$$|\hat{q}(y) - q(D_0)| \ge q(D_{rK}) - C_0 \alpha_0 > (2r - 1) C_0 \alpha_0 \ge r C_0 \alpha_0.$$
Restricting the $p$-th moment under $D_0$ to the upper half $r \in \{\lceil R/2 \rceil, \dots, R\}$ (which contains $R' = R - \lceil R/2 \rceil + 1 > R/2$ terms):
$$\alpha_0^p \ge \mathbb{E}\big[|\hat{q}(M(D_0)) - q(D_0)|^p\big] \ge \sum_{r = \lceil R/2 \rceil}^R (r C_0 \alpha_0)^p \Pr[M(D_0) \in E_r] \ge \left(\frac{R C_0}{2}\right)^p \alpha_0^p \sum_{r = \lceil R/2 \rceil}^R \Pr[M(D_0) \in E_r].$$
Canceling $\alpha_0^p$ and applying the pigeonhole principle over the $R' > R/2$ indices gives an index $r^* \in \{\lceil R/2 \rceil, \dots, R\}$ with
$$p_{r^*} := \Pr[M(D_0) \in E_{r^*}] < \frac{2}{R}\left(\frac{2}{R C_0}\right)^p = \frac{2^{p+1} C_0}{(R C_0)^{p+1}}, \qquad q_{r^*} := \Pr[M(D_{r^*K}) \in E_{r^*}] \ge 1 - C_0^{-p}.$$
Critically, **$C_0$ cancels from the product $R C_0$**: since $R \ge \frac{k}{2K}$ and $K \le 3 C_0 \alpha_0 n$ (for $C_0 \alpha_0 n \ge 1$), we have $R C_0 \ge \frac{k}{6\alpha_0 n} = \frac{k\varepsilon}{6C}$, so
$$\ln\frac{1}{p_{r^*}} \ge (p + 1)\ln\left(\frac{k\varepsilon}{6C}\right) - \ln C_0 - (p + 1)\ln 2.$$
- For $\alpha \in (1, \infty]$, taking fixed $C_0 = 2$ gives $q_{r^*} \ge 1 - 2^{-p} > 0$, hence $D_\alpha \ge (p+1)\ln(k\varepsilon) - O_{p, C, \alpha}(1)$.
- For $\alpha = 1$, taking $C_0 = \max\big(2, (\ln(k\varepsilon))^{1/(p+1)}\big)$ (or $C_0 = \max(2, \ln(k\varepsilon))$ when $p \ge 1$) gives $q_{r^*} \ge 1 - C_0^{-p}$ and hence
  $$D_{\mathrm{KL}}(M(D_{r^*K}) \| M(D_0)) \ge (1 - C_0^{-p})\!\left((p+1)\ln(k\varepsilon) - \ln C_0 - O_{p,C}(1)\right) - \ln 2,$$
  yielding the claimed remainder.

*Part (3):* Set $E = \{y : |\hat{q}(y) - k/n| \le \frac{2C}{\varepsilon n}\}$. Under $D_k$, $\Pr[M(D_k) \in E] \ge 1 - e^{-2^r} \ge 1 - e^{-2}$. Under $D_0$, every $y \in E$ has $|\hat{q}(y) - 0| \ge \frac{k}{n} - \frac{2C}{\varepsilon n} \ge \frac{k}{2n}$, so $\Pr[M(D_0) \in E] \le \exp\big(-(k\varepsilon/(2C))^r\big)$. Data processing on $\{E, E^c\}$ immediately gives $D_\alpha(M(D_k) \| M(D_0)) \ge D_{\mathrm{KL}} \ge (1 - e^{-2})\left(\frac{k\varepsilon}{2C}\right)^r - O(1)$.

*Part (4):* Let $K = \lfloor 2 C \sqrt{T} / \varepsilon \rfloor + 1$ and $R = \lfloor k / K \rfloor$. Starting from $D_0 = 0^{n \times T}$, for every vector $\mathbf{r} = (r_1, \dots, r_T) \in \{0, \dots, R\}^T$, define $D_{\mathbf{r}}$ by setting $x_{i, j} = \mathbf{1}[i \le r_j K]$ for $i \in \{1, \dots, k\}$ and $x_{i, j} = 0$ for $i > k$. Only the first $k$ records are ever modified, so $d_H(D_0, D_{\mathbf{r}}) \le k$ for all $(R+1)^T$ datasets! Their $\ell_\infty$ balls $E_{\mathbf{r}}$ of radius $\frac{C\sqrt{T}}{\varepsilon n}$ in $\mathbb{R}^T$ are pairwise disjoint, each with $\Pr[M(D_{\mathbf{r}}) \in E_{\mathbf{r}}] \ge 3/4$. Summing $\Pr[M(D_0) \in E_{\mathbf{r}}]$ over the $(R+1)^T - 1 \ge R^T$ non-zero vectors gives $\frac{1}{4} \ge \frac{3}{4} R^T e^{-\Delta_k^{D_\infty}}$, hence $\Delta_k^{D_\infty} \ge T\ln R + \ln 3$. $\blacksquare$

---

## Theorem 3: Adaptively Composable Positive Construction for $k \gg 1/\varepsilon$ (Group-Indexed RDP + Heavy-Tailed Noise)

We now introduce a natural, post-processing-closed, adaptively composable privacy framework that matches Theorem 2's lower bounds **to the exact leading constant**.

### Definition (Group-Indexed Rényi Differential Privacy, $\rho_\alpha(\cdot)$-GRDP)

For an order $\alpha \in [1, \infty]$ and a non-decreasing privacy profile $\rho_\alpha : \mathbb{N} \to [0, \infty)$, a randomized mechanism $M : \mathcal{X}^n \to \mathcal{Y}$ satisfies **$({\alpha}, \rho_\alpha(\cdot))$-GRDP** if for every $k \in \mathbb{N}$ and every pair $D, D' \in \mathcal{X}^n$ with $d_H(D, D') \le k$:
$$D_\alpha\big(M(D) \,\big\|\, M(D')\big) \le \rho_\alpha(k).$$

### Statement

**Theorem 3 (Properties & Tight Heavy-Tailed Instantiations of GRDP).**

1. **(Post-Processing Closure)** If $M$ is $(\alpha, \rho_\alpha)$-GRDP, then for any randomized post-processing $f$, $f \circ M$ is $(\alpha, \rho_\alpha)$-GRDP.
2. **(Exact Adaptive Composition)** If $M_1, \dots, M_T$ are adaptively chosen mechanisms such that for every transcript $y_{<t}$, $M_t(\cdot; y_{<t})$ satisfies $(\alpha, \rho_\alpha^{(t)})$-GRDP, then the $T$-fold adaptive composition $M^{(T)} = (M_1, \dots, M_T)$ satisfies $\left(\alpha, \sum_{t=1}^T \rho_\alpha^{(t)}\right)$-GRDP.
3. **(Exact Constant-Optimal Single-Query Instantiation — Log-Pareto Mechanism)** For any $p \ge 0$ and scale $b = \frac{1}{\varepsilon n}$, the additive mechanism $M(D) = q(D) + Z$ with density
   $$p_Z(x) = \frac{c_p}{b\,(1 + |x|/b)^{p+1}\ln^2(e + |x|/b)}$$
   achieves finite $L_p$ error $\mathbb{E}[|Z|^p]^{1/p} = O_p(1/(\varepsilon n))$ (and constant-probability error $O(1/(\varepsilon n))$ for $p=0$) and satisfies $(\infty, \psi)$-GRDP (hence $(\alpha, \psi)$-GRDP for all $\alpha \in [1, \infty]$) with
   $$\psi(k) \le (p + 1)\ln(1 + k\varepsilon) + 2\ln\big(1 + \ln(e + k\varepsilon)\big) = (p + 1 + o(1))\ln(k\varepsilon),$$
   matching Theorem 2(1)–(2) to the **exact leading constant $(p + 1)$**.
4. **(Smooth Finite-RMSE Adaptively Composable Instantiation — Student-$t_\nu$ Mechanism)** Fix $\nu > 0$ (in particular $\nu = 3$ gives finite RMSE $\sqrt{3}\,b$). For $T$ adaptive counting queries, let each query add independent Student-$t_\nu$ noise of advanced-composition scale $b_T = \frac{\sqrt{T}}{\varepsilon n}$, so each query has RMSE $\sqrt{\frac{\nu}{\nu-2}} \cdot \frac{\sqrt{T}}{\varepsilon n}$ (for $\nu > 2$). Then the $T$-fold adaptive composition $M^{(T)}$ satisfies $(\alpha, \rho_\alpha^{(T)})$-GRDP for every $\alpha \in (1, \infty]$ with exact closed-form bound:
   $$\rho_\infty^{(T)}(k) = T(\nu + 1)\,\mathrm{arsinh}\!\left(\frac{k\varepsilon}{2\sqrt{\nu T}}\right), \qquad \rho_\alpha^{(T)}(k) \le T \cdot \min\!\left(\frac{\alpha}{2}\varepsilon_0(k)^2,\; \varepsilon_0(k)\right),$$
   where $\varepsilon_0(k) := (\nu + 1)\,\mathrm{arsinh}\!\left(\frac{k\varepsilon}{2\sqrt{\nu T}}\right)$. Consequently:
   - **Full $\sqrt{T}$ advanced composition at small $k$ ($k \ll \sqrt{T}/\varepsilon$):** $\rho_\alpha^{(T)}(k) \le \dfrac{\alpha (\nu+1)^2}{8\nu}\, k^2 \varepsilon^2$ (completely independent of $T$, matching $\rho$-zCDP / Gaussian scaling!).
   - **Logarithmic group privacy at large $k$ ($k \gg \sqrt{T}/\varepsilon$):** $\rho_\alpha^{(T)}(k) \le \rho_\infty^{(T)}(k) = T(\nu + 1)\ln\!\left(\frac{k\varepsilon}{\sqrt{\nu T}}\right) + O(T)$, matching Theorem 2(4)'s $\Omega(T\ln(k\varepsilon/\sqrt{T}))$ packing lower bound up to the factor $(\nu+1)$ (versus $O(\alpha k^2 \varepsilon^2)$ for Gaussian and $O(\sqrt{T} k\varepsilon)$ for Laplace).

### Proof of Theorem 3

*Parts (1) & (2):* Fix any $k \in \mathbb{N}$ and any pair $D, D'$ with $d_H(D, D') \le k$. Data processing for Rényi divergence gives $D_\alpha(f(M(D)) \| f(M(D'))) \le D_\alpha(M(D) \| M(D')) \le \rho_\alpha(k)$. Adaptive composition is Mironov's (2017, Prop. 1) chain rule for $D_\alpha$ applied verbatim to the fixed pair $(D, D')$, summing $\rho_\alpha^{(t)}(k)$ over $t = 1, \dots, T$.

*Part (3):* Integrability of $u^p (1 + u)^{-(p+1)} \ln^{-2}(e + u)$ on $[0, \infty)$ follows from $\int_0^\infty \frac{du}{(1+u)\ln^2(e+u)} \le \int_0^\infty \frac{du}{(e+u)\ln^2(e+u)} = 1 < \infty$, so $c_p > 0$ exists and $\mathbb{E}[|Z|^p]^{1/p} = O_p(b) = O_p(1/(\varepsilon n))$. For a shift $s = k/(nb) = k\varepsilon \ge 0$, every $u \in \mathbb{R}$ satisfies $1 + |u - s| \le 1 + |u| + s \le (1 + |u|)(1 + s)$ and $e + |u - s| \le e + |u| + s \le (e + |u|)(e + s)$. Taking logarithms and using $\ln(e + |u|) \ge 1$:
$$\frac{\ln(e + |u - s|)}{\ln(e + |u|)} \le 1 + \frac{\ln(e + s)}{\ln(e + |u|)} \le 1 + \ln(e + s).$$
Hence $\sup_{u \in \mathbb{R}} \ln \frac{p_Z(bu)}{p_Z(b(u-s))} \le (p+1)\ln(1+s) + 2\ln(1 + \ln(e+s))$.

*Part (4):* For $p_\nu(u) \propto (\nu + u^2)^{-(\nu+1)/2}$ and shift $s = k/(nb_T) = k\varepsilon/\sqrt{T}$, set $w = u/\sqrt{\nu}$ and $a = s/\sqrt{\nu}$. Maximizing $g(w) = \frac{1 + (w - a)^2}{1 + w^2} = 1 + \frac{a^2 - 2aw}{1 + w^2}$ yields the unique maximizer $w^* = \frac{a - \sqrt{a^2 + 4}}{2}$ with value
$$g(w^*) = \left(\frac{a + \sqrt{a^2 + 4}}{2}\right)^2 = \exp\!\big(2\,\mathrm{arsinh}(a/2)\big).$$
Thus $D_\infty(t_\nu(0, b_T) \| t_\nu(k/n, b_T)) = \frac{\nu + 1}{2}\ln g(w^*) = (\nu + 1)\,\mathrm{arsinh}\!\left(\frac{k\varepsilon}{2\sqrt{\nu T}}\right) =: \varepsilon_0(k)$. By symmetry of $t_\nu$, the reverse max-divergence is also $\varepsilon_0(k)$. By Bun–Steinke (2016, Prop. 3.3), any symmetric pair with $D_\infty \le \varepsilon_0$ satisfies $D_\alpha \le \frac{\alpha}{2}\varepsilon_0^2$ for all $\alpha \in (1, \infty)$, and trivially $D_\alpha \le D_\infty = \varepsilon_0$. Summing over $T$ adaptive queries via Part (2) yields the claimed bound, and $\mathrm{arsinh}(x) \le x$ gives the small-$k$ zCDP bound while $\mathrm{arsinh}(x) = \ln(2x) + O(x^{-2})$ gives the large-$k$ logarithmic bound. $\blacksquare$

---

## Theorem 4: Universal $O(\sqrt{k}\,\varepsilon)$ Group Privacy for Independent Groups (All Regimes)

Why did Theorem 1 forbid $O(\sqrt{k}\,\varepsilon)$ for $1 \le k \le O(1/\varepsilon)$? Because worst-case correlated groups allow all $k$ individuals to shift in the *exact same direction*. When the group $G \subseteq [n]$ of size $|G| = k$ consists of **independent individuals** $X_G \sim P_{X_G} = \prod_{i \in G} P_{X_i}$ (independent of $X_{-G}$), strictly sublinear **$O(\sqrt{k}\,\varepsilon)$ group privacy holds universally** — even in the moderate-$k$ distinguishability regime, even for arbitrarily non-linear mechanisms, and while preserving adaptive composition and $O(1/(\varepsilon n))$ counting utility!

### Statement

**Theorem 4 (Independent-Group $\sqrt{k}$ Concentration).**
Let $G \subseteq [n]$ have size $|G| = k$, and suppose $X_G = (X_i)_{i \in G} \sim P_{X_G} = \prod_{i \in G} P_{X_i}$ is a product distribution independent of $X_{-G}$. Let $X'_G \sim P_{X_G}$ be an independent copy of $X_G$, and let $\bar{M}(x_{-G}) := \mathbb{E}_{X''_G}[M(X''_G, x_{-G})]$ be the marginal output law given $X_{-G} = x_{-G}$.

1. **(Universal $\rho$-zCDP & Adaptive Composition Bound)** Let $M : \mathcal{X}^n \to \mathcal{Y}$ be **any** $\rho$-zCDP mechanism (including any $T$-fold adaptive composition of $\rho_t$-zCDP mechanisms with $\sum_{t=1}^T \rho_t = \rho$, or any $\mu$-GDP mechanism with $\rho = \mu^2/2$, or any pure $\varepsilon$-DP mechanism with $\rho = \varepsilon^2/2$). Then:
   $$I\big(X_G; M(X) \mid X_{-G}\big) \le k\,\rho,$$
   and consequently, by Pinsker's inequality, the average distinguishability of the group $X_G$ from an independent replacement $X'_G$ satisfies
   $$\mathbb{E}_{X_{-G}}\!\Big[\mathrm{TV}\big((X_G, M(X_G, X_{-G})),\; (X_G, \bar{M}(X_{-G}))\big)\Big] \le \sqrt{\frac{k\,\rho}{2}} = O(\sqrt{k}\,\varepsilon).$$
2. **(Universal High-Probability Hockey-Stick Bound for Pure $\varepsilon$-DP)** Let $M : \mathcal{X}^n \to \mathcal{Y}$ be **any** pure $\varepsilon$-DP mechanism (possibly arbitrarily non-linear). Fix any $x_{-G}$ and any $\delta \in (0, 1)$. Then:
   - **(Joint vs. Marginal — Bayesian Average-Group DP):**
     $$H_{e^{\varepsilon_k}}\!\Big((X_G, M(X_G, x_{-G})) \,\Big\|\, (X_G, \bar{M}(x_{-G}))\Big) \le \delta \qquad \text{for } \varepsilon_k = \sqrt{\frac{k}{2}}\,\varepsilon\sqrt{\ln(1/\delta)} + \frac{k\varepsilon^2}{2}.$$
   - **(Pairwise Independent Replacements):**
     $$\mathbb{E}_{X_G, X'_G}\!\Big[H_{e^{\varepsilon'_k}}\!\big(M(X_G, x_{-G}) \,\big\|\, M(X'_G, x_{-G})\big)\Big] \le \delta \qquad \text{for } \varepsilon'_k = \sqrt{k}\,\varepsilon\sqrt{\ln(1/\delta)} + \left(\frac{1}{4} + \frac{1}{2\sqrt{2}}\right) k\varepsilon^2.$$
   *(Note: For $k \le 1/\varepsilon^2$, both $\varepsilon_k$ and $\varepsilon'_k$ are strictly $O(\sqrt{k}\,\varepsilon\sqrt{\ln(1/\delta)})$, exactly mirroring Dwork–Rothblum–Vadhan advanced composition with $k$ playing the role of $T$.)*

### Proof of Theorem 4

*Part (1):* Enumerate $G = \{1, \dots, k\}$. By the chain rule of mutual information:
$$I(X_1, \dots, X_k; M(X) \mid X_{-G}) = \sum_{i=1}^k I(X_i; M(X) \mid X_{<i}, X_{-G}).$$
Because $X_i$ is independent of $X_{>i}$ given $(X_{<i}, X_{-G})$, we have $I(X_i; X_{>i} \mid X_{<i}, X_{-G}) = 0$, so conditioning on $X_{>i}$ can only increase mutual information:
$$I(X_i; M(X) \mid X_{<i}, X_{-G}) \le I(X_i; M(X), X_{>i} \mid X_{<i}, X_{-G}) = I(X_i; M(X) \mid X_{-i}).$$
For each $i \in G$ and fixed $x_{-i}$, convexity of KL divergence in its second argument gives
$$I(X_i; M(X) \mid X_{-i} = x_{-i}) = \mathbb{E}_{X_i}\big[D_{\mathrm{KL}}(M(X_i, x_{-i}) \| \mathbb{E}_{X'_i}[M(X'_i, x_{-i})])\big] \le \mathbb{E}_{X_i, X'_i}\big[D_{\mathrm{KL}}(M(X_i, x_{-i}) \| M(X'_i, x_{-i}))\big] \le \rho.$$
Summing over $i \in G$ gives $I(X_G; M(X) \mid X_{-G}) \le k\rho$. By Jensen's and Pinsker's inequalities:
$$\mathbb{E}_{X_{-G}}\!\Big[\mathrm{TV}\big((X_G, M(X_G, X_{-G})), (X_G, \bar{M}(X_{-G}))\big)\Big] \le \mathbb{E}_{X_{-G}}\!\left[\sqrt{\frac{1}{2} I(X_G; M(X) \mid X_{-G})}\right] \le \sqrt{\frac{k\rho}{2}}.$$
*(Crucial ordering for adaptive composition: compose $M_1, \dots, M_T$ in $\rho$-zCDP first to obtain $(\sum_t \rho_t)$-zCDP for $M^{(T)}$, then apply this theorem once to $M^{(T)}$; this avoids the trap that conditioning on $M_1(X)$ breaks independence of $X_1, \dots, X_k$.)*

*Part (2):* Fix $x_{-G}$ and let $\nu$ be a dominating measure with strictly positive densities $p(y \mid x_G) = \frac{d P_{M(x_G, x_{-G})}}{d\nu}(y)$. Let $\bar{p}(y) := \mathbb{E}_{X''_G}[p(y \mid X''_G)]$, $h_y(x_G) := \ln p(y \mid x_G)$, and $\bar{h}(y) := \mathbb{E}_{X_G}[h_y(X_G)]$.
1. By Jensen's inequality (concavity of $\ln$), $\bar{h}(y) \le \ln \bar{p}(y)$, hence $e^{\bar{h}(y)} \le \bar{p}(y)$ and $\int e^{\bar{h}(y)}\, d\nu(y) \le \int \bar{p}(y)\, d\nu(y) = 1$.
2. Because $M$ is pure $\varepsilon$-DP, for every fixed $y \in \mathcal{Y}$, changing any single coordinate $x_i$ ($i \in G$) changes $h_y(x_G)$ by at most $\varepsilon$. Consider the Doob martingale difference sequence $V_i := \mathbb{E}[h_y(X_G) \mid X_1, \dots, X_i] - \mathbb{E}[h_y(X_G) \mid X_1, \dots, X_{i-1}]$. Given $X_{<i}$, $V_i$ has conditional mean $0$ and lies in an interval of width at most $\varepsilon$. By Hoeffding's lemma and telescoping $h_y(X_G) - \bar{h}(y) = \sum_{i=1}^k V_i$, for every $y \in \mathcal{Y}$ and every $\theta \in \mathbb{R}$:
   $$\mathbb{E}_{X_G}\!\Big[\exp\!\big(\theta (h_y(X_G) - \bar{h}(y))\big)\Big] \le \exp\!\left(\frac{\theta^2 k \varepsilon^2}{8}\right).$$
3. **Joint vs. Marginal bound:** Let $Z_{\mathrm{marg}} := \ln\frac{p(Y \mid X_G)}{\bar{p}(Y)}$ where $X_G \sim P_{X_G}$ and $Y \sim M(X_G, x_{-G})$. For any $\lambda > 0$, using $\bar{p}(y) \ge e^{\bar{h}(y)}$ and Tonelli's theorem:
   $$\mathbb{E}[e^{\lambda Z_{\mathrm{marg}}}] \le \int e^{\bar{h}(y)}\,\mathbb{E}_{X_G}\!\Big[e^{(\lambda+1)(h_y(X_G) - \bar{h}(y))}\Big]\, d\nu(y) \le \left(\int e^{\bar{h}(y)}\, d\nu(y)\right) \exp\!\left(\frac{(\lambda+1)^2 k\varepsilon^2}{8}\right) \le \exp\!\left(\frac{(\lambda+1)^2 k\varepsilon^2}{8}\right).$$
   Set $B := \frac{k\varepsilon^2}{8}$. For any $t > 2B$, Chernoff's bound at the minimizer $\lambda^* = \frac{t - 2B}{2B} > 0$ gives
   $$\Pr[Z_{\mathrm{marg}} > t] \le \exp\!\left(-\frac{(t - 2B)^2}{4B} + B\right).$$
   Choosing $t = 2B + \sqrt{4B\ln(1/\delta) + 4B^2} \le \sqrt{\frac{k}{2}}\,\varepsilon\sqrt{\ln(1/\delta)} + \frac{k\varepsilon^2}{2}$ makes the RHS $\le \delta$. Finally, since $(1 - e^{t - z})_+ \le \mathbf{1}[z > t]$ for all $z \in \mathbb{R}$,
   $$H_{e^t}\!\big((X_G, M(X_G, x_{-G})) \,\|\, (X_G, \bar{M}(x_{-G}))\big) = \mathbb{E}\big[(1 - e^{t - Z_{\mathrm{marg}}})_+\big] \le \Pr[Z_{\mathrm{marg}} > t] \le \delta.$$
4. **Pairwise bound:** Let $Z_{\mathrm{pair}} := \ln\frac{p(Y \mid X_G)}{p(Y \mid X'_G)}$ with $(X_G, X'_G) \sim P_{X_G} \otimes P_{X_G}$ and $Y \sim M(X_G, x_{-G})$. By independence of $X_G$ and $X'_G$ and the identity $p(y \mid X_G)^{\lambda+1} p(y \mid X'_G)^{-\lambda} = e^{\bar{h}(y)} e^{(\lambda+1)(h_y(X_G)-\bar{h}(y))} e^{-\lambda(h_y(X'_G)-\bar{h}(y))}$:
   $$\mathbb{E}[e^{\lambda Z_{\mathrm{pair}}}] \le \exp\!\left(\frac{((\lambda+1)^2 + \lambda^2)\, k\varepsilon^2}{8}\right) = \exp\!\left(A\lambda^2 + A\lambda + \frac{A}{2}\right), \qquad A := \frac{k\varepsilon^2}{4}.$$
   Optimizing $\lambda^* = \frac{t - A}{2A} > 0$ for $t > A$ gives $\Pr[Z_{\mathrm{pair}} > t] \le \exp\big(-\frac{(t - A)^2}{4A} + \frac{A}{2}\big) \le \delta$ at $t = A + \sqrt{4A\ln(1/\delta) + 2A^2} \le \sqrt{k}\,\varepsilon\sqrt{\ln(1/\delta)} + (\frac{1}{4} + \frac{1}{2\sqrt{2}})k\varepsilon^2$, yielding $\mathbb{E}_{X_G, X'_G}[H_{e^t}] = \mathbb{E}[(1 - e^{t - Z_{\mathrm{pair}}})_+] \le \delta$. $\blacksquare$

---

## Additional Relaxations (Complete Landscape of Problem #22)

1. **Non-Additive / Sublinear-Sensitivity Queries:** Theorem 1 relies specifically on the *linear additivity* of counting queries ($q(D_k) - q(D_0) = k \cdot \frac{1}{n}$). For any query class $\mathcal{Q}$ whose group-$k$ sensitivity grows sublinearly, $\Delta_k(\mathcal{Q}) = O(k^\gamma \Delta_1(\mathcal{Q}))$ with $\gamma < 1$ (e.g., $q(D) = \sqrt{\frac{1}{n}\sum D_i}$ with $\gamma = 1/2$, or truncated/clipped counts), adding Laplace or Gaussian noise calibrated to $\Delta_1(\mathcal{Q})/\varepsilon$ immediately yields $(\infty, O(k^\gamma \varepsilon))$-GRDP or $(\alpha, O(\alpha k^{2\gamma}\varepsilon^2))$-GRDP — post-processing closed and adaptively composable.
2. **Sublinear $\delta$-Degradation vs. $\varepsilon$-Degradation:** Naive $(\varepsilon, \delta)$-DP group privacy blows up $\delta$ exponentially as $k e^{(k-1)\varepsilon}\delta$. In contrast, $\mu$-GDP already eliminates exponential $\delta$-blowup (holding $\delta_k = \delta$ constant while $\varepsilon_k$ scales linearly as $k\varepsilon$), and $(0, \delta)$-DP degrades linearly as $k\delta$. Thus the fundamental barrier in Problem #22 is exclusively the **$\varepsilon$ / distinguishability** parameter in the moderate-$k$ regime, not the $\delta$ failure probability.

---

## Self-Adversarial Audit

We tested our proofs against the sharpest possible objections:

1. **Did Theorem 1 smuggle in standard DP or metric-privacy axioms?**
   *No.* Theorem 1 assumes zero privacy axioms — not even adaptive composition, symmetry, or additive noise. It uses only (a) counting-query accuracy and (b) the triangle inequality of Total Variation distance (an unconditional theorem of probability theory) and data processing.
2. **Can a reparameterization $\tau = h(\varepsilon)$ evade Theorem 1?**
   *No.* Theorem 1 is stated directly in terms of the parameter-free observables $(\alpha, \Delta_k^{\mathrm{TV}}, f_k, \Delta_k^{D_\gamma})$, and Corollary 1.1 proves that *any* calibration $\mathcal{P}(\eta)$ whose operational distinguishability vanishes as $\eta \to 0^+$ cannot satisfy $g(k, \varepsilon) = o(k)\varepsilon$ with $O(1/(\varepsilon n))$ counting error.
3. **Can rough/fractal/spike noise achieve $\Delta_k = k^\beta \Delta_1$ ($\beta < 1$)?**
   *Only by destroying utility optimality at $\Delta_1$!* If $\mathrm{TV}(P_0, P_{t}) \approx c(t/a)^\beta$ with $a = O(1/(\varepsilon n))$, then $\Delta_1 \approx c\varepsilon^\beta \gg \varepsilon$, so the counting error in terms of the true single-record privacy level $\tilde{\varepsilon} = \Delta_1$ degrades to $O(1/(\tilde{\varepsilon}^{1/\beta} n)) \gg O(1/(\tilde{\varepsilon} n))$. Theorem 1 catches this automatically because it lower-bounds $\Delta_k^{\mathrm{TV}}$ directly by $\Omega(k/(\alpha n))$.
4. **Can Computational DP escape Theorem 1?**
   *No.* The distinguisher $A(y) = \mathbf{1}[\hat{q}(y) > \alpha]$ runs the mechanism's own estimator once; if utility is computationally accessible ($\hat{q} \in \mathrm{PPT}$), $A$ is a single PPT distinguisher achieving $\Omega(k\varepsilon)$ advantage via the hybrid argument.
5. **Is there any gap in the $C_0$-cancellation for KL divergence in Theorem 2(2)?**
   *Checked carefully.* Increasing $C_0$ shrinks $R = \lfloor k/K \rfloor$ by $1/C_0$, so $R C_0 = \Theta(k\varepsilon)$ is invariant to $C_0$, while $p_{r^*} \le \frac{2^{p+1} C_0}{(R C_0)^{p+1}}$ loses only a single factor of $C_0$ (logarithmic $-\ln C_0$) rather than $C_0^{p+1}$. Choosing $C_0 = (\ln(k\varepsilon))^{1/(p+1)}$ drives $q_{r^*} \to 1$ while keeping $\ln C_0 = O(\ln\ln(k\varepsilon))$, rigorously achieving $(p + 1 - o(1))\ln(k\varepsilon)$ for all $p > 0$.
6. **Does Theorem 4(2) preserve $\sqrt{T}$ adaptive composition for general non-linear pure-DP compositions?**
   *Distinction explicitly noted.* Theorem 4(1) (MI and TV) applies to $\rho$-zCDP *after* adaptive composition and therefore preserves full $\sqrt{T}$ advanced composition with zero loss. Theorem 4(2) (high-probability hockey-stick via McDiarmid on $\ln p(y \mid x)$) applies directly to any single pure $\varepsilon$-DP mechanism (and to linear Hilbert-space Gaussian compositions via Pinelis's vector Hoeffding inequality), whereas naive application to $T$ composed pure $\varepsilon_0$-DP mechanisms uses the worst-case single-record sensitivity $T\varepsilon_0$.

---

## Numerical Verification Summary (`verify.py`)

The full verification suite is implemented in [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-22/verify.py) and ran cleanly with all assertions passing (`exit code 0`):

- **Test 1 (Theorem 1 & Exact Trade-Off Curves $f_k(\alpha)$):** Computed exact Neyman–Pearson trade-off curves for Gaussian, Laplace, Cauchy, and Student-$t_3$ (handling non-monotone likelihood ratios of Cauchy/Student-$t_3$ exactly via quadratic roots of $(\nu + x^2)/(\nu + (x-s)^2) = r$) calibrated to identical $75\%$-quantile counting error ($\varepsilon = 0.05$, $n = 10000$, $K = 41$).
  - Across all $k \in \{1, 2, 5, 10, 20, 40\}$, every mechanism strictly exceeds both the general and symmetric Theorem 1 TV lower bounds, and all four converge to $\mathrm{TV} = 0.7500$ at $k = 40$.
  - Theorem 1(2) recovers **97.56%** of the true Gaussian $\mu_1$ at $k = 1$ (converging to $100\%$ as $K/k \to \infty$), and all four mechanisms strictly obey the exact $f$-DP ROC iteration bound $g_k^{\circ m}(\beta_1) \ge 0.8750$.
- **Test 2 (Theorem 2 Large-$k$ Phase Transition):** Evaluated exact $D_\infty$, $D_{\mathrm{KL}}$, and $D_2$ for $s = k\varepsilon \in [0.05, 500]$.
  - On $s \in [100, 500]$, empirical logarithmic slopes $dD/d\ln(k\varepsilon)$ match Theorem 2's $(p+1)$ theory to 4 significant digits:
    - **Cauchy** (theory $= 2.0$): $D_\infty = 1.9999$, $D_{\mathrm{KL}} = 1.9998$, $D_2 = 1.9999$.
    - **Student-$t_3$** (theory $= 4.0$): $D_\infty = 3.9993$, $D_{\mathrm{KL}} = 4.0000$, $D_2 = 3.9994$.
  - At $k\varepsilon = 500$: Gaussian $D_{\mathrm{KL}} = 125{,}000$, Laplace $D_\infty = 500$, whereas Student-$t_3$ (finite RMSE) has $D_\infty = 22.66$ and Cauchy has $D_\infty = 12.43$.
- **Test 3 (Theorem 3 $T$-Fold Adaptive Composition via PLD/FFT & GRDP):**
  - For $T = 100$ adaptive queries at advanced-composition scale $b_T = \sqrt{T}/(\varepsilon n)$ ($\varepsilon = 0.1$), Student-$t_3$ matches Gaussian at $k = 1$ ($D_2^{(100)} = 0.007$ vs. $0.010$), while at $k = 5000$ Gaussian explodes to $D_2^{(100)} = 250{,}000$ and Laplace to $D_\infty^{(100)} = 5{,}000$, whereas Student-$t_3$ stays at $D_2^{(100)} = 1{,}298.5$ ($D_\infty^{(100)} = 1{,}345.6$).
  - Equal-RMSE PLD/FFT convolution ($T = 10$) confirms Gaussian achieves the lowest moderate-$k$ TV ($0.0797$ vs. $0.1023$ Laplace vs. $0.1035$ Student-$t_3$ at $k=1$) while Student-$t_3$ bounds $D_\infty$ logarithmically for large $k$.
- **Test 4 (Theorem 4 Independent-Group Concentration):** On a strongly non-linear pure $\varepsilon$-DP Exponential Mechanism ($\varepsilon = 0.05$, $k \in \{4, 16, 64, 256\}$, $X_i \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bern}(1/2)$), as $k$ increases $16\times$ ($16 \to 256$), worst-case $D_\infty$ scales $16\times$ ($0.80 \to 12.80$), while empirical independent-group TV ($0.0059 \to 0.0222$, $3.76\times$) and 95%-quantile privacy loss ($0.0249 \to 0.0926$, $3.72\times$) scale as $\sqrt{k}$ ($4\times$) and remain strictly below Theorem 4's analytical bounds.
