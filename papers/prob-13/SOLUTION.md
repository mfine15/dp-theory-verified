# Open Problem #13: Minimax Optimal Rates for Non-Convex DP-SCO (Stationary Points)

**Verdict:** `PARTIAL RESOLUTION (Improved Upper Bounds)`

---

## 1. Executive Summary & Comparison with Prior Art

We study the minimax expected population gradient norm $\mathbb{E}[\|\nabla F(\hat{w})\|_2]$ achievable by an $(\varepsilon, \delta)$-differentially private (DP) algorithm given $n$ i.i.d. samples $S = (z_1, \dots, z_n) \sim P^n$ of a loss family $\{f(\cdot; z) : \mathbb{R}^d \to \mathbb{R}\}_{z \in \mathcal{Z}}$ that is **individually** $L$-Lipschitz and $\beta$-smooth on unconstrained $\mathbb{R}^d$, with population initial suboptimality $F(w_0) - \inf_{w \in \mathbb{R}^d} F(w) \le \Delta$.

### Scope: $\Delta$-Only Unconstrained Setting vs. Bounded-$D$ / Hessian-Lipschitz Settings
It is essential to distinguish our **$\Delta$-only, unconstrained, non-Hessian-Lipschitz** setting from stronger-assumption regimes in the literature:
- **Our setting ($\Delta$-only):** Only individual $L$-Lipschitzness, individual $\beta$-smoothness, and $F(w_0) - F^* \le \Delta$ are assumed—**no** known distance bound $D$ to an approximate minimizer ($\|w^* - w_0\|_2 \le D$), **no** Hessian-Lipschitzness, **no** bounded domain, and **no** non-negativity $f \ge 0$.
- **Bounded-$D$ / Hessian-Lipschitz prior work (Lowy, Ullman, and Wright, ICML 2024):** Assuming a known distance bound $D$ to an approximate minimizer and warm-starting DP-SPIDER with the Exponential Mechanism on the loss value, Lowy–Ullman–Wright achieve:
  - *DP-ERM ($(\varepsilon, \delta)$-DP, bounded $D$, Cor. 4.3):* $\tilde{O}(d^{2/3}/(\varepsilon n))$ (unit parameters), which already improves over $(\sqrt{d}/(\varepsilon n))^{2/3}$ whenever $d < \varepsilon n$ and beats our pure-DP $d/(\varepsilon n)$ rate for every $d > 1$.
  - *DP-SCO ($(\varepsilon, \delta)$-DP, bounded $D$ + Hessian-Lipschitz, Cor. 7.1):* $\tilde{O}(1/\sqrt{n})$ for $d, \varepsilon = \Theta(1)$ (and $\tilde{O}(d^{1/6}/\sqrt{n})$ at $\varepsilon = 1$), already showing that universal $(\sqrt{d}/(\varepsilon n))^{2/3}$ or $(\sqrt{d}/(\varepsilon n))^{1/2}$ lower bounds cannot hold in the bounded-$D$ setting whenever $d \ll \varepsilon n$.
  - In our $\Delta$-only setting (without $D$ or Hessian-Lipschitzness), reducing to Lowy–Ullman–Wright via quadratic regularization yields slower rates ($\sqrt{d}/(\varepsilon n)^{3/4}$ for ERM and $d^{1/8} n^{-3/8}$ for SCO at $\varepsilon = 1$), so our $\Delta$-only results are not subsumed.

### Before vs. After Comparison

*(For brevity in the table, $L = \beta = \Delta = D = 1$ and $\tilde{O}/\tilde{\Omega}$ suppress $\operatorname{polylog}(n, d, 1/\delta)$ factors; full parameter dependencies—including the tiny-$\beta\Delta/L^2$ term $L(\sqrt{d}/n)^{1/2}$ in Theorem 1—are given in Theorems 1–3 below.)*

| Setting / Regime | Prior Best Bound | New Result (This Work) | Status / Improvement |
| :--- | :--- | :--- | :--- |
| **General $\Delta$-Only Non-Convex DP-SCO** (efficient, $(\varepsilon, \delta)$-DP, no Hessian-Lip.) | $\tilde{O}\!\left(\dfrac{1}{n^{1/3}} + \left(\dfrac{\sqrt{d}}{\varepsilon n}\right)^{1/2}\right)$ *(Arora et al., ICML 2023; still SOTA in Liu–Talwar 2024, Xu et al. 2026)* | $\tilde{O}\!\left(\min\!\left\{\sqrt{\dfrac{d}{n}} + \left(\dfrac{\sqrt{d}}{\varepsilon n}\right)^{2/3},\;\; \dfrac{1}{\sqrt{n}} + \left(\dfrac{\sqrt{d}}{n}\right)^{2/5} + \left(\dfrac{\sqrt{d}}{\varepsilon n}\right)^{2/3},\;\; \dfrac{1}{n^{1/3}} + \left(\dfrac{\sqrt{d}}{\varepsilon n}\right)^{1/2}\right\}\right)$ *(Theorems 1 & 2)* | **Strictly tighter** whenever $d \ll n^{1/3}$ (all $\varepsilon > 0$) **or** $d \ge n^{1/3}$ and $\varepsilon \ll (\sqrt{d}/n)^{1/5}$; population privacy exponent improved from $1/2 \to 2/3$ without Hessian-Lipschitzness |
| **$\Delta$-Only Non-Convex DP-ERM** (information-theoretic, **pure** $(\varepsilon, 0)$-DP) | $\tilde{O}\!\left(\left(\dfrac{\sqrt{d}}{\varepsilon n}\right)^{2/3}\right)$ *(Arora et al. 2023, Tran–Cutkosky 2022, Murata–Suzuki 2023; $(\varepsilon,\delta)$-DP)*; with **bounded $D$**: $\tilde{O}\!\left(\dfrac{d^{2/3}}{\varepsilon n}\right)$ *(Lowy–Ullman–Wright 2024, $(\varepsilon,\delta)$-DP)* | $\Theta\!\left(\dfrac{d}{\varepsilon n}\ln\!\left(e + \dfrac{\varepsilon n}{d}\right)\right)$ *(Theorem 3(1) + 3(3), pure $(\varepsilon, 0)$-DP)* | **Resolved up to universal constants** for pure $(\varepsilon, 0)$-DP when $\beta\Delta \ge L^2$; beats $(\sqrt{d}/(\varepsilon n))^{2/3}$ in the $\Delta$-only setting whenever $d \ll \sqrt{\varepsilon n}$ |
| **Low-Dim $\Delta$-Only Non-Convex DP-SCO** ($d = O(1)$, pure $(\varepsilon, 0)$-DP, no Hessian-Lip.) | With **bounded $D$ + Hessian-Lip.**: $\tilde{O}(1/\sqrt{n})$ at $d, \varepsilon = \Theta(1)$ *(Lowy–Ullman–Wright 2024)*; in **$\Delta$-only**: gap between $\Omega(\frac{1}{\sqrt{n}} + \frac{1}{\varepsilon n})$ and $\tilde{O}(\frac{1}{n^{1/3}} + \frac{1}{(\varepsilon n)^{1/2}})$ | $\tilde{\Theta}\!\left(\dfrac{1}{\sqrt{n}} + \dfrac{1}{\varepsilon n}\right)$ *(Theorem 3(2)–(3), pure $(\varepsilon, 0)$-DP)* | **Resolved up to $\sqrt{\log}$/$\log$** in the $\Delta$-only, non-Hessian-Lipschitz setting; rules out universal $\Omega((\sqrt{d}/(\varepsilon n))^{2/3})$ or $\Omega((\sqrt{d}/(\varepsilon n))^{1/2})$ lower bounds for $d \ll \sqrt{\varepsilon n}$ even without bounded $D$ |
| **High-Dim Non-Convex DP-SCO / DP-ERM Lower Bounds** | $\Omega\!\left(\dfrac{1}{\sqrt{n}} + \dfrac{\sqrt{d}}{\varepsilon n}\right)$ *(convex quadratic, Arora et al. 2023)* | **Barriers & Counterexamples (Propositions 4–7 & §4.3):** explains why disjoint needles, linear-in-$z$ fingerprinting, $U^\perp$-curvature + denoising, and unregularized objective perturbation fail | **Exact open bottleneck remains in high dimension** ($d \gtrsim \sqrt{\varepsilon n}$ in $\Delta$-only; $d \gtrsim \varepsilon n$ with bounded $D$) |

### Summary of Main Technical Contributions

1. **Theorem 1 (Privacy-Throttled Multi-Pass DP-SPIDER for Unconstrained Non-Convex DP-SCO — Polynomial Time):**
   We establish two dimension-free information-theoretic lemmas for any $\rho'$-zCDP mechanism on unconstrained $\mathbb{R}^d$:
   - **Lemma 1A:** Dimension-free vector gradient generalization $\mathbb{E}[\|\nabla F(W) - \nabla F_S(W)\|_2] \le \frac{L}{\sqrt{n}} + \sqrt{2}\, L\sqrt{\rho'}$ via Hilbert-space McDiarmid concentration, Donsker–Varadhan, and $I(W; S) \le n \rho'$ (improving on earlier dimension-dependent DP-to-gradient generalization bounds such as Zhou et al., 2020).
   - **Lemma 1B:** Unconstrained empirical telescoping bound converting $\mathbb{E}[F_S(w_0) - F_S(w_T)]$ to $\Delta$ without bounded-domain or $f \ge 0$ assumptions via a normalized sub-Gaussian envelope.
   Combining these with full-batch adaptive-sensitivity multi-pass DP-SPIDER, a vacuous-bound early exit ensuring $T = O(\rho' n^2/d) \le O(n^2/d)$, and the privacy throttle $\sqrt{\rho'} = \min\!\big\{\sqrt{\rho},\, \max((\beta\Delta/L^2)^{1/5}(\sqrt{d}/n)^{2/5},\, (\sqrt{d}/n)^{1/2})\big\}$ yields an efficient $(\varepsilon, \delta)$-DP algorithm achieving, for **all** $(n, d, \varepsilon, \delta, L, \beta, \Delta)$:
   $$\mathbb{E}\big[\|\nabla F(\hat{w})\|_2\big] \le O\!\left(\frac{L}{\sqrt{n}} + (\beta \Delta)^{1/5} L^{3/5} \left(\frac{\sqrt{d}}{n}\right)^{2/5} + L\left(\frac{\sqrt{d}}{n}\right)^{1/2} + (\beta \Delta L)^{1/3}\left(\frac{\sqrt{d \log(1/\delta)}}{\varepsilon n}\right)^{2/3} + L \frac{\sqrt{d \log(1/\delta)}}{\varepsilon n}\right).$$

2. **Theorem 2 (Full-Budget Multi-Pass DP-SPIDER + Peeled Uniform Convergence — Polynomial Time):**
   Pairing full-budget multi-pass DP-SPIDER (Arora et al., 2023) with an explicit second-moment bound $\mathbb{E}[\|w_t\|_2^2] \le R_0^2 = O((L \rho n^2 / (\beta d))^2)$ and dyadic-shell peeled uniform convergence of gradients on unconstrained $\mathbb{R}^d$ (extending bounded-domain gradient uniform convergence of Mei–Bai–Montanari 2018, Foster–Sekhari–Sridharan 2019, and Wang–Xu 2019) achieves:
   $$\mathbb{E}\big[\|\nabla F(\hat{w})\|_2\big] \le O\!\left(L \sqrt{\frac{d \log(e n)}{n}} + (\beta \Delta L)^{1/3}\left(\frac{\sqrt{d \log(1/\delta)}}{\varepsilon n}\right)^{2/3} + L \frac{\sqrt{d \log(1/\delta)}}{\varepsilon n}\right),$$
   strictly beating Arora et al. (ICML 2023) whenever $d \ll n^{1/3}$ for all $\varepsilon > 0$.

3. **Theorem 3 (Gradient-Norm Exponential Mechanism — Pure $(\varepsilon, 0)$-DP Upper & Lower Bounds in the $\Delta$-Only Setting):**
   Using quadratic regularization on $F$ to locate a deterministic point $w^* \in B_2(0, R)$ with $\|\nabla F(w^*)\|_2 \le 2\Delta/R$ and running the Exponential Mechanism on the **gradient-norm score** $-g_S(w) = -\|\nabla F_S(w)\|_2$ (whose global sensitivity $\frac{2L}{n}$ is **independent of $R$**), we obtain a pure $(\varepsilon, 0)$-DP (computationally unbounded) algorithm achieving $O\!\left(\frac{Ld}{\varepsilon n}\ln(e + \frac{\beta\Delta \varepsilon^2 n^2}{L^2 d^2})\right)$ for DP-ERM and $O\!\left(L\sqrt{\frac{d}{n}\ln(e + \frac{\beta\Delta n}{L^2 d})} + \frac{Ld}{\varepsilon n}\ln(e + \frac{\beta\Delta \varepsilon^2 n^2}{L^2 d^2})\right)$ for DP-SCO. A Huber-funnel packing lower bound matches the pure-DP ERM rate **up to universal constants** whenever $\beta\Delta \ge L^2$.

4. **Structural Barriers & Counterexamples (Propositions 4–7 & Section 4.3):**
   We rigorously prove barriers for disjoint-support needles (Proposition 4), linear-in-data fingerprinting (Proposition 5), full-rank $U^\perp$ curvature defeated by a single denoising step (Proposition 6), and a repaired counterexample proving non-privacy of unregularized objective perturbation for non-convex $L$-Lipschitz, $\beta$-smooth losses (Proposition 7), alongside empirical observations on Carmon's zero-chain and a discussion of why the standard analysis of single-pass DP-SPIDER stalls at exponent $1/2$ (§4.3).

---

## 2. Preliminaries and Exact Problem Formulation

Let $\mathcal{Z}$ be a measurable data domain (a standard Borel space), $P$ an unknown probability distribution on $\mathcal{Z}$, and $\{f(\cdot; z) : \mathbb{R}^d \to \mathbb{R}\}_{z \in \mathcal{Z}}$ a loss family satisfying, for every $z \in \mathcal{Z}$ and all $w, w' \in \mathbb{R}^d$:
1. **$L$-Lipschitz:** $\|\nabla f(w; z)\|_2 \le L$.
2. **$\beta$-smooth:** $\|\nabla f(w; z) - \nabla f(w'; z)\|_2 \le \beta \|w - w'\|_2$.
3. **Population initial suboptimality:** $F(w_0) - F^* \le \Delta$, where $F(w) := \mathbb{E}_{z \sim P}[f(w; z)]$, $F^* := \inf_{w \in \mathbb{R}^d} F(w)$, and $w_0 = 0$.

Given $S = (z_1, \dots, z_n) \stackrel{\text{i.i.d.}}{\sim} P$, write $F_S(w) := \frac{1}{n}\sum_{i=1}^n f(w; z_i)$. A randomized mechanism $\mathcal{A} : \mathcal{Z}^n \to \mathbb{R}^d$ is:
- **$(\varepsilon, \delta)$-DP** if for all neighboring datasets $S \simeq S'$ differing in one entry and all measurable $E \subseteq \mathbb{R}^d$, $\Pr[\mathcal{A}(S) \in E] \le e^\varepsilon \Pr[\mathcal{A}(S') \in E] + \delta$.
- **$\rho$-zCDP** (Bun & Steinke, 2016) if for all $S \simeq S'$ and all $\alpha > 1$, the Rényi divergence satisfies $D_\alpha(\mathcal{A}(S) \,\|\, \mathcal{A}(S')) \le \rho \alpha$.

We use two standard facts from Bun & Steinke (2016):
- *(Conversion)* For $\varepsilon \in (0, 1]$ and $\delta \in (0, 1/2)$, $\rho$-zCDP with $\rho = \frac{\varepsilon^2}{8 \log(2/\delta)}$ implies $(\varepsilon, \delta)$-DP (specifically, $\rho + 2\sqrt{\rho \log(1/\delta)} \le \varepsilon$). Conversely, $(\varepsilon, 0)$-DP implies $\frac{1}{2}\varepsilon^2$-zCDP.
- *(KL bound)* Taking $\alpha \to 1^+$, $\rho$-zCDP implies $D_{\mathrm{KL}}(\mathcal{A}(S) \,\|\, \mathcal{A}(S')) \le \rho$ for all $S \simeq S'$.

---

## 3. New Tighter Upper Bounds for Non-Convex DP-SCO (Theorems 1–3)

### 3.1 Core Information-Theoretic Generalization Lemmas

#### Lemma 1A (Dimension-Free Vector Gradient Generalization under zCDP)
Let $S = (z_1, \dots, z_n) \stackrel{\text{i.i.d.}}{\sim} P$, and suppose $f(\cdot; z)$ is $L$-Lipschitz on $\mathbb{R}^d$ for all $z \in \mathcal{Z}$. For **any** $\rho'$-zCDP algorithm outputting $W = \mathcal{A}(S) \in \mathbb{R}^d$,
$$\mathbb{E}_{S, W}\Big[\|\nabla F(W) - \nabla F_S(W)\|_2\Big] \le \frac{L}{\sqrt{n}} + \sqrt{2}\, L \sqrt{\rho'}.$$

*(Remark: Earlier DP-to-gradient generalization bounds, such as Zhou et al. (2020), incur dimension-dependent factors of order $\sqrt{d\varepsilon}$. Lemma 1A removes all dependence on $d$ and requires no bounded domain.)*

**Proof.**
First, we bound the mutual information $I(W; S)$ without assuming $\mathcal{Z}$ is discrete. Let $z_{<i} = (z_1, \dots, z_{i-1})$, $z_{>i} = (z_{i+1}, \dots, z_n)$, and $S_{-i} = (z_{<i}, z_{>i})$. By the chain rule for mutual information,
$$I(W; S) = \sum_{i=1}^n I(W; z_i \mid z_{<i}).$$
For each $i \in [n]$, non-negativity of conditional mutual information and the chain rule give
$$I(W; z_i \mid z_{<i}) \le I(W, z_{>i}; z_i \mid z_{<i}) = I(z_{>i}; z_i \mid z_{<i}) + I(W; z_i \mid S_{-i}) = I(W; z_i \mid S_{-i}),$$
where $I(z_{>i}; z_i \mid z_{<i}) = 0$ because $z_i$ is independent of $(z_{<i}, z_{>i})$. Letting $z_i' \sim P$ be an independent copy, convexity of KL divergence in its second argument gives
$$I(W; z_i \mid S_{-i}) = \mathbb{E}_{S_{-i}, z_i}\Big[D_{\mathrm{KL}}\big(P_{W \mid z_i, S_{-i}} \,\|\, \mathbb{E}_{z_i'}[P_{W \mid z_i', S_{-i}}]\big)\Big] \le \mathbb{E}_{S_{-i}, z_i, z_i'}\Big[D_{\mathrm{KL}}\big(P_{W \mid z_i, S_{-i}} \,\|\, P_{W \mid z_i', S_{-i}}\big)\Big] \le \rho',$$
since $(z_i, S_{-i})$ and $(z_i', S_{-i})$ are neighboring datasets and $\mathcal{A}$ is $\rho'$-zCDP. Summing over $i = 1, \dots, n$ yields $I(W; S) \le n \rho'$.

Next, for any fixed $w \in \mathbb{R}^d$, define $h_w(S) := \|\nabla F(w) - \nabla F_S(w)\|_2 = \left\|\frac{1}{n}\sum_{i=1}^n (\nabla F(w) - \nabla f(w; z_i))\right\|_2$.
1. By independence of $z_1, \dots, z_n$ and $\|\nabla f(w; z)\|_2 \le L$, the variance satisfies $\mathbb{E}_z[\|\nabla f(w; z) - \nabla F(w)\|_2^2] = \mathbb{E}_z[\|\nabla f(w; z)\|_2^2] - \|\nabla F(w)\|_2^2 \le L^2$, so
   $$\mathbb{E}_S[h_w(S)] \le \sqrt{\mathbb{E}_S[h_w(S)^2]} = \sqrt{\frac{1}{n}\mathbb{E}_z\big[\|\nabla f(w; z) - \nabla F(w)\|_2^2\big]} \le \frac{L}{\sqrt{n}}.$$
2. Replacing a single sample $z_i$ by $z_i'$ changes $h_w(S)$ by at most $\frac{1}{n}\|\nabla f(w; z_i) - \nabla f(w; z_i')\|_2 \le \frac{2L}{n}$. By McDiarmid's bounded-differences MGF inequality (valid in any Hilbert space with no dimension dependence), $h_w(S) - \mathbb{E}_S[h_w(S)]$ is sub-Gaussian with variance proxy $\frac{n}{4}\left(\frac{2L}{n}\right)^2 = \frac{L^2}{n}$:
   $$\mathbb{E}_S\Big[\exp\big(\lambda (h_w(S) - \mathbb{E}_S[h_w(S)])\big)\Big] \le \exp\!\left(\frac{\lambda^2 L^2}{2n}\right) \qquad \forall \lambda \ge 0.$$
   Taking expectation over $W \sim P_W$ independent of $S$ yields $\mathbb{E}_{W \otimes S}[\exp(\lambda (h_W(S) - L/\sqrt{n}))] \le \exp(\lambda^2 L^2 / (2n))$ for all $\lambda \ge 0$.

Applying the Donsker–Varadhan variational formula for $D_{\mathrm{KL}}(P_{W, S} \,\|\, P_W \otimes P_S) = I(W; S)$,
$$\lambda \Big(\mathbb{E}_{W, S}[h_W(S)] - \frac{L}{\sqrt{n}}\Big) \le I(W; S) + \frac{\lambda^2 L^2}{2n} \le n \rho' + \frac{\lambda^2 L^2}{2n}.$$
Optimizing $\lambda = \frac{n \sqrt{2\rho'}}{L}$ yields $\mathbb{E}_{W, S}[h_W(S)] \le \frac{L}{\sqrt{n}} + \sqrt{2}\, L \sqrt{\rho'}$. $\blacksquare$

---

#### Lemma 1B (Unconstrained Empirical Telescoping Bound)
Under the hypotheses of Lemma 1A, let $(w_0, w_1, \dots, w_T)$ be iterates produced by a $\rho'$-zCDP mechanism with $w_0 = 0$. For any $\eta > 0$,
$$\mathbb{E}\big[F_S(w_0) - F_S(w_T)\big] \le \Delta + \frac{1}{8\eta} \sum_{t=0}^{T-1} \mathbb{E}\big[\|w_{t+1} - w_t\|_2^2\big] + \frac{64}{3}\,\eta T L^2 \left(\rho' + \frac{\ln 2}{n}\right).$$

**Proof.**
Define $Y(w, S) := \frac{(F_S(w_0) - F_S(w)) - (F(w_0) - F(w))}{\|w - w_0\|_2}$ for $w \ne w_0$, and $Y(w_0, S) := 0$. For every fixed $w \in \mathbb{R}^d$, $Y(w, S) = \frac{1}{n}\sum_{i=1}^n u_i(w)$ where $u_i(w)$ are i.i.d., zero-mean, and satisfy $|u_i(w)| \le 2L$ by $L$-Lipschitzness of $f(\cdot; z_i)$. By Hoeffding's lemma, $Y(w, S)$ is $\sigma_Y$-sub-Gaussian with $\sigma_Y = \frac{2L}{\sqrt{n}}$. For $G \sim \mathcal{N}(0, 1)$ independent of $Y(w, S)$ and $\lambda = \frac{3}{8\sigma_Y^2} = \frac{3n}{32 L^2}$,
$$\mathbb{E}_S\big[\exp(\lambda Y(w, S)^2)\big] = \mathbb{E}_S \mathbb{E}_G\big[\exp(\sqrt{2\lambda}\, G Y(w, S))\big] \le \mathbb{E}_G\big[\exp(\lambda \sigma_Y^2 G^2)\big] = \frac{1}{\sqrt{1 - 2\lambda \sigma_Y^2}} = 2.$$
Applying Donsker–Varadhan to $\lambda Y(w_T, S)^2$ and using $I(w_T; S) \le n \rho'$ gives
$$\frac{3n}{32 L^2}\,\mathbb{E}[Y(w_T, S)^2] \le n\rho' + \ln 2 \implies \mathbb{E}[Y(w_T, S)^2] \le \frac{32 L^2}{3}\left(\rho' + \frac{\ln 2}{n}\right).$$
Since $\mathbb{E}[F(w_0) - F(w_T)] \le \Delta$, Cauchy–Schwarz, the triangle inequality $\|w_T - w_0\|_2^2 \le T \sum_{t=0}^{T-1}\|w_{t+1} - w_t\|_2^2$, and AM-GM ($ab \le \frac{1}{8\eta}b^2 + 2\eta a^2$) yield
$$\mathbb{E}\big[F_S(w_0) - F_S(w_T)\big] \le \Delta + \sqrt{\mathbb{E}[Y(w_T, S)^2]} \sqrt{T \sum_{t=0}^{T-1}\mathbb{E}[\|w_{t+1} - w_t\|_2^2]} \le \Delta + \frac{1}{8\eta}\sum_{t=0}^{T-1}\mathbb{E}[\|w_{t+1} - w_t\|_2^2] + \frac{64}{3}\,\eta T L^2\left(\rho' + \frac{\ln 2}{n}\right). \quad \blacksquare$$

---

### 3.2 Theorem 1: Privacy-Throttled Multi-Pass DP-SPIDER (Polynomial Time)

#### Algorithm 1 (`Privacy-Throttled Multi-Pass DP-SPIDER`)
**Input:** Dataset $S = (z_1, \dots, z_n)$, target privacy $(\varepsilon, \delta)$ with $\varepsilon \in (0, 1], \delta \in (0, 1/2)$, parameters $(L, \beta, \Delta)$.
1. Set $m := \frac{\beta \Delta}{L^2}$, $x := \frac{\sqrt{d}}{n}$, target zCDP budget $\rho := \frac{\varepsilon^2}{8 \log(2/\delta)}$, and **throttled budget**
   $$\sqrt{\rho'} := \min\!\left\{\sqrt{\rho},\;\; \max\!\left(m^{1/5} x^{2/5},\; x^{1/2}\right)\right\}, \qquad u := \frac{x}{\sqrt{\rho'}} = \frac{\sqrt{d}}{\sqrt{\rho'} n}.$$
   *(In Theorem 2 below, set $\rho' = \rho$ instead.)*
2. **Vacuous-bound early exit:** If $u \ge 1$ or $m u^2 \ge 1$ (equivalently, $\frac{\sqrt{d}}{\sqrt{\rho'} n} \ge 1$ or $\frac{\beta\Delta}{L^2} \ge \frac{\rho' n^2}{d}$), output $\hat{w} = w_0 = 0$ and halt.
3. Otherwise ($u < 1$ and $m u^2 < 1$), set
   $$K = \max\!\left(1, \left\lceil \left(\frac{m}{u}\right)^{2/3} \right\rceil\right), \qquad q = \max\!\left(1, \left\lceil \frac{1}{u \sqrt{K}} \right\rceil\right), \qquad \eta = \frac{1}{4\beta q u \sqrt{K}},$$
   $$\sigma_1^2 = \frac{4 K L^2}{\rho' n^2}, \qquad c_2^2 = \frac{4 K (q - 1) \beta^2}{\rho' n^2}.$$
   *(Note that $q \ge \frac{1}{u\sqrt{K}}$ guarantees $\eta \le \frac{1}{4\beta}$, and if $q = 1$ then $c_2 = 0$.)*
4. Initialize $w_{1, 0} = w_0 = 0$. For epoch $k = 1, \dots, K$:
   - Release $v_{k, 0} = \nabla F_S(w_{k, 0}) + \xi_{k, 0}$, where $\xi_{k, 0} \sim \mathcal{N}(0, \sigma_1^2 I_d)$.
   - For $s = 0, \dots, q - 1$:
     - Update $w_{k, s+1} = w_{k, s} - \eta v_{k, s}$.
     - If $s < q - 1$: release $v_{k, s+1} = v_{k, s} + \big(\nabla F_S(w_{k, s+1}) - \nabla F_S(w_{k, s})\big) + \xi_{k, s+1}$, where $\xi_{k, s+1} \sim \mathcal{N}\big(0, c_2^2 \|w_{k, s+1} - w_{k, s}\|_2^2 I_d\big)$.
   - Set $w_{k+1, 0} = w_{k, q}$.
5. Output $\hat{w}$ chosen uniformly at random from $\{w_{k, s} : 1 \le k \le K,\; 0 \le s \le q-1\}$.

#### Theorem 1 (Privacy, Runtime, and Population Stationarity of Algorithm 1)
For all $(n, d, L, \beta, \Delta)$ and $\varepsilon \in (0, 1], \delta \in (0, 1/2)$, Algorithm 1 satisfies $(\varepsilon, \delta)$-DP, runs for at most
$$T = K q < \frac{4 \rho' n^2}{d} \le \frac{\varepsilon^2 n^2}{2 d \log(2/\delta)} \le O\!\left(\frac{n^2}{d}\right)$$
iterations (hence $O(n T) \le O(n^3 / d)$ individual gradient evaluations, strictly polynomial in $n$ independent of $L, \beta, \Delta$), and achieves:
$$\mathbb{E}\big[\|\nabla F(\hat{w})\|_2\big] \le O\!\left( \frac{L}{\sqrt{n}} + (\beta \Delta)^{1/5} L^{3/5}\left(\frac{\sqrt{d}}{n}\right)^{2/5} + L\left(\frac{\sqrt{d}}{n}\right)^{1/2} + (\beta \Delta L)^{1/3}\left(\frac{\sqrt{d \log(1/\delta)}}{\varepsilon n}\right)^{2/3} + L \frac{\sqrt{d \log(1/\delta)}}{\varepsilon n} \right).$$
In particular, whenever $\frac{\beta\Delta}{L^2} \ge \left(\frac{\sqrt{d}}{n}\right)^{1/2}$ (including all constant-$L, \beta, \Delta$ regimes with $\sqrt{d} \le n$), the term $L(\sqrt{d}/n)^{1/2}$ is dominated by $(\beta\Delta)^{1/5} L^{3/5}(\sqrt{d}/n)^{2/5}$.

**Proof.**
*Privacy:* If Algorithm 1 exits in Step 2, it outputs the data-independent point $w_0 = 0$, which is $(0, 0)$-DP. Otherwise, the $K$ mega-batch releases have $\ell_2$-sensitivity $\frac{2L}{n}$ and noise variance $\sigma_1^2 = \frac{4KL^2}{\rho' n^2}$, costing $K \cdot \frac{(2L/n)^2}{2\sigma_1^2} = \frac{\rho'}{2}$-zCDP. When $q \ge 2$, at each inner step $(k, s)$, conditioned on all prior released iterates, the noise covariance $c_2^2 \|w_{k,s+1} - w_{k,s}\|_2^2 I_d$ is identical under neighboring datasets $S \simeq S'$, while the gradient difference $\nabla F_S(w_{k,s+1}) - \nabla F_S(w_{k,s})$ has $\ell_2$-sensitivity at most $\frac{2\beta}{n}\|w_{k,s+1} - w_{k,s}\|_2$ by individual $\beta$-smoothness of every $f(\cdot; z_i)$ (and sensitivity $0$ when $w_{k,s+1} = w_{k,s}$). Thus each inner step has deterministic signal-to-noise ratio at most $\frac{2\beta}{n c_2}$ and costs at most $\frac{2\beta^2}{n^2 c_2^2} = \frac{\rho'}{2 K(q-1)}$-zCDP. By adaptive zCDP composition (Bun & Steinke, 2016, Lemma 2.3), the full transcript $(w_{k,s}, v_{k,s})$ is $\rho'$-zCDP. Since $\rho' \le \rho = \frac{\varepsilon^2}{8\log(2/\delta)}$, Algorithm 1 is $(\varepsilon, \delta)$-DP.

*Iteration count:* When Step 2 does not trigger, $u < 1$ and $m u^2 < 1$, so $(m/u)^{2/3} < (1/u^3)^{2/3} = 1/u^2$. Hence $K \le \lceil 1/u^2 \rceil < \frac{1}{u^2} + 1 < \frac{2}{u^2}$ and $q \le \frac{1}{u\sqrt{K}} + 1$. Therefore
$$T = K q \le \frac{\sqrt{K}}{u} + K < \frac{\sqrt{2} + 2}{u^2} < \frac{4}{u^2} = \frac{4 \rho' n^2}{d} \le \frac{\varepsilon^2 n^2}{2 d \log(2/\delta)} \le \frac{n^2}{2 d}.$$

*Utility in terms of $\rho'$:* We first prove that for **any** $\rho' \in (0, \rho]$ and all $m, x > 0$,
$$\mathbb{E}\big[\|\nabla F(\hat{w})\|_2\big] \le O\!\left(\frac{L}{\sqrt{n}} + L\sqrt{\rho'} + L m^{1/3} u^{2/3} + L u\right). \tag{1}$$
If Step 2 triggers, $\|\nabla F(w_0)\|_2 \le L$ by $L$-Lipschitzness: when $u \ge 1$ this is $\le L u$, and when $m u^2 \ge 1$ this is $\le L (m u^2)^{1/3} = L m^{1/3} u^{2/3}$, verifying (1).

Now assume $u < 1$ and $m u^2 < 1$, and let $e_{k, s} := v_{k, s} - \nabla F_S(w_{k, s})$. By conditional independence of the zero-mean Gaussian noises,
$$\mathbb{E}\big[\|e_{k, s}\|_2^2\big] = \frac{4 K L^2 d}{\rho' n^2} + \frac{4 K (q-1) \beta^2 d}{\rho' n^2} \sum_{j=1}^s \mathbb{E}\big[\|w_{k, j} - w_{k, j-1}\|_2^2\big].$$
Summing over $s = 0, \dots, q-1$, each step $\|w_{k, j} - w_{k, j-1}\|_2^2$ appears at most $(q-1)$ times. By $\beta$-smoothness of $F_S$ and the exact identity $\langle \nabla F_S(w_t), -\eta v_t \rangle = -\frac{\eta}{2}\|\nabla F_S(w_t)\|_2^2 - \frac{1}{2\eta}\|w_{t+1}-w_t\|_2^2 + \frac{\eta}{2}\|e_t\|_2^2$, summing over all $T = K q$ steps and substituting Lemma 1B yields
$$\frac{\eta}{2}\sum_{t=0}^{T-1}\mathbb{E}\big[\|\nabla F_S(w_t)\|_2^2\big] \le \Delta + \frac{\eta T}{2}\cdot 4 K L^2 u^2 + \frac{64}{3}\eta T L^2\Big(\rho' + \frac{\ln 2}{n}\Big) + \sum_{t=0}^{T-1}\!\left(2\eta(q-1)^2 K \beta^2 u^2 + \frac{\beta}{2} + \frac{1}{8\eta} - \frac{1}{2\eta}\right)\!\mathbb{E}[\|w_{t+1}-w_t\|_2^2].$$
With $\eta = \frac{1}{4\beta q u \sqrt{K}} \le \frac{1}{4\beta}$, we have $\frac{\beta}{2} \le \frac{1}{8\eta}$ and $2\eta (q-1)^2 K \beta^2 u^2 \le 2\eta q^2 K \beta^2 u^2 = \frac{1}{8\eta}$, so the last sum has coefficient $\le -\frac{1}{8\eta} \le 0$. Dividing by $\frac{\eta T}{2}$ and substituting $\frac{2\Delta}{\eta K q} = \frac{8 \beta \Delta u}{\sqrt{K}} = 8 L^2 \frac{m u}{\sqrt{K}}$ gives
$$\mathbb{E}\big[\|\nabla F_S(\hat{w})\|_2^2\big] \le 8 L^2 \frac{m u}{\sqrt{K}} + 4 K L^2 u^2 + \frac{128}{3} L^2\Big(\rho' + \frac{\ln 2}{n}\Big). \tag{2}$$
Checking the two sub-cases for $K = \max\!\left(1, \lceil (m/u)^{2/3} \rceil\right)$:
- If $m \ge u$, then $(m/u)^{2/3} \le K \le 2 (m/u)^{2/3}$, so $8 L^2 \frac{m u}{\sqrt{K}} + 4 K L^2 u^2 \le 16 L^2 m^{2/3} u^{4/3}$.
- If $m < u$, then $K = 1$, so $8 L^2 m u + 4 L^2 u^2 < 12 L^2 u^2$.

Taking square roots (Jensen's inequality) and adding Lemma 1A ($\mathbb{E}[\|\nabla F(\hat{w}) - \nabla F_S(\hat{w})\|_2] \le \frac{L}{\sqrt{n}} + \sqrt{2}\, L\sqrt{\rho'}$) establishes (1).

*Substituting the throttled budget $\sqrt{\rho'} = \min\{\sqrt{\rho},\, \max(m^{1/5} x^{2/5}, x^{1/2})\}$:* We check all three possible active branches of $\sqrt{\rho'}$:
1. **$\sqrt{\rho'} = \sqrt{\rho}$** (so $\sqrt{\rho} \le \max(m^{1/5} x^{2/5}, x^{1/2})$): Then $L\sqrt{\rho'} \le L m^{1/5} x^{2/5} + L x^{1/2}$, while $L m^{1/3} u^{2/3} + L u = L m^{1/3}(x/\sqrt{\rho})^{2/3} + L x/\sqrt{\rho}$.
2. **$\sqrt{\rho'} = m^{1/5} x^{2/5}$** (so $m^{1/5} x^{2/5} \ge x^{1/2} \iff m \ge x^{1/2}$): Then $L\sqrt{\rho'} = L m^{1/3} u^{2/3} = L m^{1/5} x^{2/5}$, and $L u = L m^{-1/5} x^{3/5} \le L (x^{1/2})^{-1/5} x^{3/5} = L x^{1/2} \le L m^{1/5} x^{2/5}$.
3. **$\sqrt{\rho'} = x^{1/2}$** (so $m^{1/5} x^{2/5} < x^{1/2} \iff m < x^{1/2}$): Then $L\sqrt{\rho'} = L u = L x^{1/2}$, and $L m^{1/3} u^{2/3} = L m^{1/3} x^{1/3} < L (x^{1/2})^{1/3} x^{1/3} = L x^{1/2}$.

In every case, (1) is bounded by $O\!\left(\frac{L}{\sqrt{n}} + L m^{1/5} x^{2/5} + L x^{1/2} + L m^{1/3}(x/\sqrt{\rho})^{2/3} + L x/\sqrt{\rho}\right)$. Substituting $m = \beta\Delta/L^2$, $x = \sqrt{d}/n$, and $\sqrt{\rho} = \Theta(\varepsilon / \sqrt{\log(1/\delta)})$ completes the proof. $\blacksquare$

*(Note on the $L(\sqrt{d}/n)^{1/2}$ term: Without the floor $x^{1/2}$ in $\sqrt{\rho'}$, the tiny-$\Delta$ regime $m \ll x^{1/2}$ forces $u = x^{3/5} m^{-1/5} \gg m^{1/5} x^{2/5}$; for example, on the data-independent loss $f(w; z) = (L^2/\beta)(\sqrt{\|\beta w/L\|_2^2 + 1} - 1)$ with $d = n, \varepsilon = 1, \Delta = L^2/(\beta n)$, the unfloored throttle produces noise $\Omega(L n^{-1/10}) \gg L n^{-2/5}$. Including the floor $x^{1/2}$ and the term $L(\sqrt{d}/n)^{1/2}$ repairs this corner case completely while leaving all constant-$(L, \beta, \Delta)$ rates unchanged; verified in `verify.py` Part 3.)*

---

### 3.3 Theorem 2: Full-Budget Multi-Pass DP-SPIDER + Peeled Uniform Convergence

#### Theorem 2 (Low-to-Moderate Dimension Polynomial-Time Bound)
Running Algorithm 1 with full privacy budget $\rho' = \rho = \frac{\varepsilon^2}{8 \log(2/\delta)}$ (no throttling) satisfies $(\varepsilon, \delta)$-DP, uses $T < \frac{4\rho n^2}{d} \le O(n^2/d)$ iterations, and achieves, without bounded-domain or $f \ge 0$ assumptions:
$$\mathbb{E}\big[\|\nabla F(\hat{w})\|_2\big] \le O\!\left( L \sqrt{\frac{d \log(e n)}{n}} + (\beta \Delta L)^{1/3}\left(\frac{\sqrt{d \log(1/\delta)}}{\varepsilon n}\right)^{2/3} + L \frac{\sqrt{d \log(1/\delta)}}{\varepsilon n} \right).$$

*(Relation to prior work: Theorem 2 combines the multi-pass DP-SPIDER ERM analysis of Arora et al. (2023) with uniform convergence of gradients—used on bounded domains by Mei–Bai–Montanari (2018), Foster–Sekhari–Sridharan (2019), Wang–Xu (2019), and Arora et al. (2023) for GLMs—while removing the bounded-domain assumption via an explicit second-moment bound and dyadic shell peeling.)*

**Proof.**
Privacy, iteration count $T < \frac{4\rho n^2}{d}$, and the Step 2 early-exit case ($u \ge 1$ or $m u^2 \ge 1$) are identical to Theorem 1. Assume therefore that $u < 1$ and $m u^2 < 1$.

*Step 1 (Explicit polynomial second-moment bound on iterates):* Because the inner-step noise scale $c_2 \|w_{k,j} - w_{k,j-1}\|_2$ is multiplicative in the previous step size, we bound $\mathbb{E}[\|v_{k, s}\|_2^2]$ directly by strong induction on $s \in \{0, \dots, q-1\}$ within each epoch $k$. From Algorithm 1's parameter choices $\eta = \frac{\sqrt{\rho} n}{4\beta q \sqrt{K d}}$ and $c_2^2 = \frac{4 K (q-1) \beta^2}{\rho n^2}$, all problem parameters cancel to give the exact identity
$$\eta^2 c_2^2 d = \frac{q - 1}{4 q^2} < \frac{1}{4 q}.$$
Writing $v_{k, s} = \nabla F_S(w_{k, s}) + \xi_{k, 0} + \sum_{j=1}^s \xi_{k, j}$ and using $\|a + b\|_2^2 \le 2\|a\|_2^2 + 2\|b\|_2^2$, conditional independence of $\xi_{k, j}$, and $\|w_{k, j} - w_{k, j-1}\|_2 = \eta \|v_{k, j-1}\|_2$, we have
$$\mathbb{E}\big[\|v_{k, s}\|_2^2\big] \le 2 L^2 + 2\sigma_1^2 d + 2\sum_{j=1}^s \eta^2 c_2^2 d \, \mathbb{E}\big[\|v_{k, j-1}\|_2^2\big].$$
At $s = 0$, $\mathbb{E}[\|v_{k, 0}\|_2^2] \le 2(L^2 + \sigma_1^2 d) \le 4(L^2 + \sigma_1^2 d)$. Assuming inductively that $\mathbb{E}[\|v_{k, j}\|_2^2] \le 4(L^2 + \sigma_1^2 d)$ for all $j < s$, we obtain for every $s \le q - 1$:
$$\mathbb{E}\big[\|v_{k, s}\|_2^2\big] \le 2(L^2 + \sigma_1^2 d) + 2 s \cdot \frac{1}{4q} \cdot 4(L^2 + \sigma_1^2 d) \le 4(L^2 + \sigma_1^2 d).$$
By Cauchy–Schwarz and $w_t = -\eta \sum_{i=0}^{t-1} v_i$, every iterate $w_t$ ($0 \le t \le T$, and hence both $\hat{w}$ and $w_T$) satisfies
$$\mathbb{E}\big[\|w_t\|_2^2\big] \le \eta^2 t \sum_{i=0}^{t-1} \mathbb{E}\big[\|v_i\|_2^2\big] \le 4 \eta^2 T^2 (L^2 + \sigma_1^2 d) =: R_0^2.$$
Furthermore, since $K < 2/u^2$, we have $\sigma_1^2 d = 4 K L^2 u^2 < 8 L^2$, so $4(L^2 + \sigma_1^2 d) < 36 L^2$, while $\eta T = \eta K q = \frac{\sqrt{K}}{4\beta u} < \frac{\sqrt{2}}{4\beta u^2} = \frac{\sqrt{2}\,\rho n^2}{4\beta d}$. Thus
$$R_0 < \frac{3\sqrt{2}}{2}\frac{L \rho n^2}{\beta d} \implies \frac{\beta R_0 \sqrt{n}}{L} < 3 \frac{\rho n^{5/2}}{d} \le 3 n^{5/2} \quad (\text{since } \rho < 1 \text{ for } \varepsilon \le 1, \delta < 1/2).$$

*Step 2 (Peeled uniform convergence of gradients and normalized risk differences):* For any $R > 0$, define $Z_R := \sup_{w \in B_2(0, R)} \|\nabla F(w) - \nabla F_S(w)\|_2$ and let $\mathcal{N}_\gamma$ be a $\gamma$-net of $B_2(0, R)$ with $|\mathcal{N}_\gamma| \le (1 + 2R/\gamma)^d$. By $\beta$-smoothness of $F$ and $F_S$,
$$Z_R \le 2\beta \gamma + \frac{L}{\sqrt{n}} + M_R, \qquad M_R := \max_{u \in \mathcal{N}_\gamma} \max\!\big(0,\, h_u(S) - \mathbb{E}[h_u(S)]\big).$$
By Lemma 1A, each $h_u(S) - \mathbb{E}[h_u(S)]$ is $\sigma$-sub-Gaussian with $\sigma = \frac{L}{\sqrt{n}}$, so $\Pr[M_R \ge t] \le |\mathcal{N}_\gamma| e^{-t^2/(2\sigma^2)}$ for all $t > 0$. Integrating $\mathbb{E}[M_R^2] = \int_0^\infty 2t\Pr[M_R \ge t]\,dt$ and $\mathbb{E}[M_R^4] = \int_0^\infty 4t^3\Pr[M_R \ge t]\,dt$ with threshold $t_0^2 = 2\sigma^2 \ln |\mathcal{N}_\gamma|$ yields $\mathbb{E}[M_R^2] \le 2\sigma^2(\ln|\mathcal{N}_\gamma| + 1)$ and $\mathbb{E}[M_R^4] \le 12\sigma^4(\ln|\mathcal{N}_\gamma| + 1)^2$. Setting $\gamma = \frac{L}{\beta\sqrt{n}}$ gives
$$\sqrt{\mathbb{E}[Z_R^2]} \le O\!\left(L \sqrt{\frac{d \log(e + \beta R \sqrt{n}/L)}{n}}\right), \qquad \sqrt{\mathbb{E}[Z_R^4]} \le O\!\left(\frac{L^2 d \log(e + \beta R \sqrt{n}/L)}{n}\right).$$
Now let $W$ be any random vector with $\mathbb{E}[\|W\|_2^2] \le R_0^2$, and partition $\mathbb{R}^d$ into $A_0 = \{w : \|w\|_2 \le R_0\}$ and dyadic shells $A_j = \{w : 2^{j-1} R_0 < \|w\|_2 \le 2^j R_0\}$ ($j \ge 1$). By Markov's inequality, $\Pr[W \in A_j] \le 4^{-(j-1)}$. Applying Cauchy–Schwarz on each shell and using $\frac{\beta R_0 \sqrt{n}}{L} \le 3 n^{5/2}$:
$$\mathbb{E}\big[\|\nabla F(\hat{w}) - \nabla F_S(\hat{w})\|_2\big] \le \sqrt{\mathbb{E}[Z_{R_0}^2]} + \sum_{j=1}^\infty \sqrt{\mathbb{E}[Z_{2^j R_0}^2]} \cdot 2^{-(j-1)} = O\!\left(L \sqrt{\frac{d \log(e n)}{n}}\right).$$
Similarly, for the normalized risk difference $Y(w, S)$ of Lemma 1B, the fundamental theorem of calculus yields $|Y(w, S)| = \left|\int_0^1 \langle \nabla F(tw) - \nabla F_S(tw), w/\|w\|_2 \rangle\, dt\right| \le Z_{\|w\|_2}$. Peeling over the same dyadic shells for $w_T$ via Cauchy–Schwarz with $\sqrt{\mathbb{E}[Z_{2^j R_0}^4]}$ gives
$$\mathbb{E}\big[Y(w_T, S)^2\big] \le \mathbb{E}[Z_{R_0}^2] + \sum_{j=1}^\infty \sqrt{\mathbb{E}[Z_{2^j R_0}^4]} \cdot 2^{-(j-1)} = O\!\left(\frac{L^2 d \log(e n)}{n}\right).$$
Substituting this bound on $\mathbb{E}[Y(w_T, S)^2]$ into the AM-GM step of Lemma 1B replaces $\rho' + \frac{\ln 2}{n}$ by $O\!\left(\frac{d \log(en)}{n}\right)$ in (2), yielding
$$\mathbb{E}\big[\|\nabla F_S(\hat{w})\|_2\big] \le O\!\left(L \sqrt{\frac{d \log(e n)}{n}} + (\beta\Delta L)^{1/3}\left(\frac{\sqrt{d \log(1/\delta)}}{\varepsilon n}\right)^{2/3} + L\frac{\sqrt{d \log(1/\delta)}}{\varepsilon n}\right).$$
Adding the peeled generalization bound for $\mathbb{E}[\|\nabla F(\hat{w}) - \nabla F_S(\hat{w})\|_2]$ completes the proof. $\blacksquare$

#### Corollary (Unified Efficient Upper Bound for $\Delta$-Only Non-Convex DP-SCO)
Selecting among Algorithm 1 (Theorem 1), full-budget Algorithm 1 (Theorem 2), and Single-Pass DP-SPIDER (Arora et al., ICML 2023) using only public parameters $(n, d, \varepsilon, \delta, L, \beta, \Delta)$ gives an $(\varepsilon, \delta)$-DP polynomial-time algorithm achieving the minimum of all three rates. Writing $d = n^a$ and $\varepsilon = n^{-b}$ (with $\frac{a}{2} + b < 1$ and fixed $L, \beta, \Delta = \Theta(1)$), this **strictly improves** over Arora et al. (ICML 2023) in:
- **All low-to-moderate dimensions $a < 1/3$ ($d \ll n^{1/3}$), for all $\varepsilon > 0$** (via Theorem 2, improving on both $n^{-1/3}$ and $(\sqrt{d}/(\varepsilon n))^{1/2}$); and
- **All high-dimensional privacy-dominated regimes $a \ge 1/3$ with $b > \frac{1}{5} - \frac{a}{10}$ (i.e., $\varepsilon \ll (\sqrt{d}/n)^{1/5}$)** (via Theorem 1).

---

### 3.4 Theorem 3: Gradient-Norm Exponential Mechanism (Pure $(\varepsilon, 0)$-DP in the $\Delta$-Only Setting)

#### Theorem 3 (Pure $(\varepsilon, 0)$-DP Information-Theoretic Upper and Lower Bounds)
There exists a **pure $(\varepsilon, 0)$-DP** (computationally unbounded) algorithm $\mathcal{A}_{\mathrm{EM}}$ such that for any individually $L$-Lipschitz, $\beta$-smooth loss family on unconstrained $\mathbb{R}^d$ with $F(0) - F^* \le \Delta$:
1. **Non-Convex DP-ERM** (assuming $F_S(0) - F_S^* \le \Delta$):
   $$\mathbb{E}\big[\|\nabla F_S(\hat{w})\|_2\big] \le O\!\left( \frac{L d}{\varepsilon n} \ln\!\left(e + \frac{\beta \Delta \varepsilon^2 n^2}{L^2 d^2}\right) \right).$$
2. **Non-Convex DP-SCO:**
   $$\mathbb{E}\big[\|\nabla F(\hat{w})\|_2\big] \le O\!\left( L \sqrt{\frac{d}{n} \ln\!\left(e + \frac{\beta \Delta n}{L^2 d}\right)} + \frac{L d}{\varepsilon n} \ln\!\left(e + \frac{\beta \Delta \varepsilon^2 n^2}{L^2 d^2}\right) \right).$$
3. **Pure-DP Packing Lower Bound:** Let $L' := \min(L, \sqrt{\beta \Delta})$. Any $(\varepsilon, 0)$-DP algorithm for non-convex (or even convex) DP-SCO incurs, for all $n \ge 1, d \ge 1, \varepsilon > 0$,
   $$\mathbb{E}\big[\|\nabla F(\hat{w})\|_2\big] \ge \Omega\!\left(L' \left(\frac{1}{\sqrt{n}} + \min\!\left(1,\; \frac{d}{\varepsilon n}\ln\!\left(4 + \frac{\beta \Delta \varepsilon n}{(L')^2 d}\right)\right)\right)\right),$$
   and any $(\varepsilon, 0)$-DP algorithm for DP-ERM incurs (for $n \ge 16, \varepsilon \in (0, 1]$) the same privacy term $\Omega\!\left(L' \min\!\left(1,\; \frac{d}{\varepsilon n}\ln\!\left(4 + \frac{\beta \Delta \varepsilon n}{(L')^2 d}\right)\right)\right)$.

*(Tightness: Whenever $\beta\Delta \ge L^2$ so $L' = L$, the pure-DP ERM lower bound in (3) matches the upper bound in (1) **up to a universal constant factor**, including the logarithmic factor, because $\ln(e + \frac{\beta\Delta}{L^2}(\frac{\varepsilon n}{d})^2) \le 2\ln(e + \frac{\beta\Delta \varepsilon n}{L^2 d})$ for $\frac{\beta\Delta}{L^2} \ge 1$ and $\frac{\varepsilon n}{d} \ge 1$. When $\beta\Delta \ll L^2$, a gap of factor $\sqrt{\beta\Delta}/L$ remains between (1) and (3).)*

**Proof.**
*Step 1 (Existence of a localized near-stationary point):* For any $R > 0$, set $\lambda = \frac{2\Delta}{R^2}$ and let $w^* \in \arg\min_{w \in \mathbb{R}^d} \big(F(w) + \frac{\lambda}{2}\|w\|_2^2\big)$ (attained since $F \ge F^*$ and $\frac{\lambda}{2}\|w\|_2^2 \to \infty$). Since $F(w^*) + \frac{\lambda}{2}\|w^*\|_2^2 \le F(0)$, we have $\frac{\lambda}{2}\|w^*\|_2^2 \le F(0) - F^* \le \Delta$, so $\|w^*\|_2 \le \sqrt{2\Delta/\lambda} = R$. Moreover, $\nabla F(w^*) + \lambda w^* = 0$, hence
$$\|\nabla F(w^*)\|_2 = \lambda \|w^*\|_2 \le \frac{2\Delta}{R}.$$
Because $w^*$ is deterministic (independent of $S$), $\mathbb{E}_S[\|\nabla F_S(w^*)\|_2] \le \|\nabla F(w^*)\|_2 + \mathbb{E}_S[\|\nabla F_S(w^*) - \nabla F(w^*)\|_2] \le \frac{2\Delta}{R} + \frac{L}{\sqrt{n}}$. (For DP-ERM, apply the same localization directly to $F_S$, dropping $\frac{L}{\sqrt{n}}$; $w^*$ enters only the utility analysis, never the algorithm.)

*Step 2 (Global sensitivity of the gradient-norm score):* Define $g_S(w) := \|\nabla F_S(w)\|_2$. For **every** $w \in \mathbb{R}^d$ and neighboring $S \simeq S'$,
$$|g_S(w) - g_{S'}(w)| \le \|\nabla F_S(w) - \nabla F_{S'}(w)\|_2 = \frac{1}{n}\|\nabla f(w; z_i) - \nabla f(w; z_i')\|_2 \le \frac{2L}{n}.$$
Crucially, this sensitivity is **completely independent of the domain radius $R$**.

*Step 3 (Exponential Mechanism):* Given public parameters $\varepsilon' \in (0, \varepsilon]$, $r > 0$, $R > 0$, sample $\hat{w}$ from the data-independent ball $B_2(0, R + r)$ with density
$$p_S(w) \propto \exp\!\left(-\frac{\varepsilon' n}{4L}\, g_S(w)\right).$$
By McSherry & Talwar (2007), $\mathcal{A}_{\mathrm{EM}}$ is $(\varepsilon', 0)$-DP (hence $(\varepsilon, 0)$-DP). Since $w^* \in B_2(0, R)$, the ball $B_2(w^*, r)$ lies inside $B_2(0, R+r)$, has volume ratio $(r / (R+r))^d$, and by $\beta$-smoothness of $F_S$ satisfies $g_S(w) \le g_S(w^*) + \beta r$ for all $w \in B_2(w^*, r)$. By the standard Exponential Mechanism tail bound, for all $t > 0$,
$$\Pr\!\left[g_S(\hat{w}) \ge g_S(w^*) + \beta r + \frac{4L}{\varepsilon' n}\left(d \ln\!\left(1 + \frac{R}{r}\right) + t\right) \,\middle|\, S\right] \le e^{-t}.$$
Integrating over $t \ge 0$ and taking expectation over $S$:
$$\mathbb{E}\big[\|\nabla F_S(\hat{w})\|_2\big] \le \frac{2\Delta}{R} + \frac{L}{\sqrt{n}} + \beta r + \frac{4L}{\varepsilon' n}\left(d \ln\!\left(1 + \frac{R}{r}\right) + 1\right).$$
Choosing $r = \frac{4 L d}{\beta \varepsilon' n}$ and $R = \frac{\Delta \varepsilon' n}{2 L d}$ gives $\frac{R}{r} = \frac{\beta \Delta (\varepsilon' n)^2}{8 L^2 d^2}$ and
$$\mathbb{E}\big[\|\nabla F_S(\hat{w})\|_2\big] \le \frac{L}{\sqrt{n}} + \frac{4 L d}{\varepsilon' n}\left(\ln\!\left(1 + \frac{\beta \Delta (\varepsilon' n)^2}{8 L^2 d^2}\right) + 3\right).$$
For DP-ERM (1), drop $\frac{L}{\sqrt{n}}$ and set $\varepsilon' = \varepsilon$.

*Step 4 (DP-SCO Generalization — repairing the $\sqrt{\log}$ factor):* Since $(\varepsilon', 0)$-DP implies $\frac{1}{2}(\varepsilon')^2$-zCDP, Lemma 1A gives $\mathbb{E}[\|\nabla F(\hat{w}) - \nabla F_S(\hat{w})\|_2] \le \frac{L}{\sqrt{n}} + L\varepsilon'$. Define $\ell_0 := \ln\!\left(e + \frac{\beta \Delta n}{L^2 d}\right) \ge 1$ and set
$$\varepsilon' := \min\!\left(\varepsilon,\;\; \sqrt{\frac{d \ell_0}{n}}\right).$$
- If $\varepsilon' = \sqrt{\frac{d \ell_0}{n}} \le \varepsilon$, then $\frac{\beta\Delta(\varepsilon' n)^2}{8 L^2 d^2} = \frac{\beta\Delta n}{8 L^2 d}\,\ell_0$, so $\ln\!\left(1 + \frac{\beta\Delta n \ell_0}{8 L^2 d}\right) \le \ln\!\left(e + \frac{\beta\Delta n}{L^2 d}\right) + \ln \ell_0 \le 2\ell_0$. Hence $L\varepsilon' + \frac{4 L d}{\varepsilon' n}(2\ell_0 + 3) \le 21 L \sqrt{\frac{d \ell_0}{n}}$.
- If $\varepsilon' = \varepsilon < \sqrt{\frac{d \ell_0}{n}}$, then $L\varepsilon' < L\sqrt{\frac{d\ell_0}{n}}$ and the empirical term equals $\frac{4Ld}{\varepsilon n}\left(\ln\!\left(1 + \frac{\beta\Delta \varepsilon^2 n^2}{8 L^2 d^2}\right) + 3\right)$.
Combining both cases proves (2).

*Step 5 (Pure-DP Lower Bound via Huber Funnel Packing):* Set $L' := \min(L, \sqrt{\beta\Delta})$ and $A := \frac{\beta\Delta}{(L')^2} \ge 1$. Consider the Huber-funnel loss
$$f(w; u) := L'\left(\sqrt{\|w - u\|_2^2 + r_0^2} - r_0\right), \qquad r_0 := \frac{L'}{\beta},$$
together with a null point $\perp$ having $f(\cdot; \perp) \equiv 0$. For every $u \in \mathbb{R}^d$, $f(\cdot; u)$ is convex, $L'$-Lipschitz ($\le L$), and $\beta$-smooth, with $\|\nabla f(w; u)\|_2 \ge \frac{L'}{\sqrt{2}}$ whenever $\|w - u\|_2 \ge r_0$.

- *Privacy lower bound (DP-SCO):* For any $p \in (0, 1/8]$, set $R := \frac{\Delta}{p L'}$ and let $\mathcal{U} = \{u_1, \dots, u_M\} \subset B_2(0, R)$ be a maximal $2r_0$-packing of $B_2(0, R)$. By volume comparison, $M \ge \left(\frac{R}{2 r_0}\right)^d = \left(\frac{A}{2p}\right)^d$. Since $A \ge 1$ and $p \le \frac{1}{8}$, we have $\frac{A}{2p} \ge 4$, so $\ln(M/2) \ge d \ln(\frac{A}{2p}) - \ln 2 \ge \frac{d}{2}\ln(\frac{A}{2p})$ for all $d \ge 1$. For each $m \in [M]$, define $P_m = (1 - p)\delta_\perp + p \delta_{u_m}$, so $F_{P_m}(w) = p f(w; u_m)$ satisfies $F_{P_m}(0) - F_{P_m}^* \le p L' R = \Delta$ and $\|\nabla F_{P_m}(w)\|_2 \ge \frac{p L'}{\sqrt{2}}$ outside the disjoint balls $E_m := B_2(u_m, r_0)$.
  Suppose $\mathbb{E}_{S \sim P_m^n}[\|\nabla F_{P_m}(\mathcal{A}(S))\|_2] < \frac{p L'}{8\sqrt{2}}$ for every $m \in [M]$. By Markov's inequality, $\Pr[\mathcal{A}(S_m) \in E_m] > \frac{7}{8}$. Couple $S_1 \sim P_1^n$ and $S_m \sim P_m^n$ to share the exact same $N \sim \mathrm{Bin}(n, p)$ non-$\perp$ indices (so $d_H(S_1, S_m) = N$). By Markov's inequality, $\Pr[N > 4 p n] \le \frac{1}{4}$, hence $\Pr[\mathcal{A}(S_m) \in E_m,\, N \le 4 p n] > \frac{5}{8} > \frac{1}{2}$. By $(\varepsilon, 0)$-DP group privacy conditioned on the shared non-$\perp$ indices with $N \le 4 p n$,
  $$\Pr[\mathcal{A}(S_1) \in E_m] \ge e^{-4\varepsilon p n}\Pr[\mathcal{A}(S_m) \in E_m,\, N \le 4 p n] > \frac{1}{2} e^{-4\varepsilon p n}.$$
  Summing over the $M$ disjoint events $E_1, \dots, E_M$ yields $1 > \frac{M}{2} e^{-4\varepsilon p n}$, i.e., $4\varepsilon p n > \ln(M/2) \ge \frac{d}{2}\ln(\frac{A}{2p})$. Choosing $p := \min\!\left(\frac{1}{8},\; \frac{d}{16\varepsilon n}\ln\!\left(4 + \frac{A\varepsilon n}{d}\right)\right)$ contradicts this inequality in both branches (if $p = \frac{1}{8}$, then $\tilde{y} := \frac{4\varepsilon n}{d} \le 2\ln(4 + A\tilde{y})$ implies $\tilde{y} \le 4\ln(4A)$ and hence $4\varepsilon p n \le \frac{d}{2}\ln(4A)$; if $p < \frac{1}{8}$, then $z := \frac{A\varepsilon n}{d} > \ln 2$ satisfies $\sqrt{4+z}\ln(4+z) \le 8z$, giving $4\varepsilon p n \le \frac{d}{2}\ln(\frac{A}{2p})$). Hence $\max_m \mathbb{E}[\|\nabla F_{P_m}(\mathcal{A}(S))\|_2] \ge \frac{p L'}{8\sqrt{2}}$.
- *Privacy lower bound (DP-ERM):* Using deterministic datasets $S_m$ with $k$ copies of $u_m$ and $n - k$ copies of $\perp$ ($p = k/n$) eliminates the random $N$ coupling: $d_H(S_1, S_m) = k$, giving contradiction whenever $\varepsilon k \le \frac{d}{2}\ln(\frac{A}{2k/n})$. For $n \ge 16$ and $\varepsilon \in (0, 1]$, choosing $k = \max\!\left(1,\, \left\lfloor n \min\!\left(\frac{1}{8},\; \frac{d}{4\varepsilon n}\ln\!\left(4 + \frac{A\varepsilon n}{d}\right)\right)\right\rfloor\right)$ satisfies this inequality (verified analytically and across a parameter grid in `verify.py` Part 1), yielding $\max_m \mathbb{E}[\|\nabla F_{S_m}(\mathcal{A}(S_m))\|_2] \ge \frac{p L'}{2\sqrt{2}} = \Omega\!\left(L'\min\!\left(1,\; \frac{d}{\varepsilon n}\ln\!\left(4 + \frac{A\varepsilon n}{d}\right)\right)\right)$.
- *Statistical $\Omega(L'/\sqrt{n})$ lower bound (DP-SCO):* Embed in $d = 1$ along $e_1$ with $f(w; z) = \frac{L'}{2}(\sqrt{(w_1 - z r_0)^2 + r_0^2} - r_0)$ for $z \in \{\pm 1\}$, and $P_\pm$ putting mass $\frac{1 \pm \gamma}{2}$ on $z = +1$ with $\gamma = \frac{1}{2\sqrt{n}}$. Since $L' r_0 = \frac{(L')^2}{\beta} \le \Delta$, $F_\pm(0) - F_\pm^* \le \Delta$; for every $w \in \mathbb{R}^d$, $\max(\|\nabla F_+(w)\|_2, \|\nabla F_-(w)\|_2) \ge \frac{L'\gamma}{4\sqrt{2}}$ (on $|w_1| \le r_0$ via $|F_-'(w_1) - F_+'(w_1)| \ge \frac{L'\gamma}{2\sqrt{2}}$, and on $|w_1| > r_0$ since both $|F_\pm'(w_1)| \ge \frac{L'}{10}$). As $D_{\mathrm{KL}}(P_+^n \,\|\, P_-^n) = O(n\gamma^2) = O(1)$, Le Cam's two-point method yields $\Omega(L'/\sqrt{n})$. $\blacksquare$

#### Consequence of Theorem 3 (Refutation of Universal Lower Bounds in the $\Delta$-Only Setting)
Whenever $d \ll \sqrt{\varepsilon n}$,
$$\frac{d}{\varepsilon n} \ll \left(\frac{\sqrt{d}}{\varepsilon n}\right)^{2/3} \ll \left(\frac{\sqrt{d}}{\varepsilon n}\right)^{1/2}.$$
Thus, even in the **$\Delta$-only unconstrained setting without bounded $D$ or Hessian-Lipschitzness**, no information-theoretic $(\varepsilon, \delta)$-DP lower bound of the form $\Omega((\sqrt{d}/(\varepsilon n))^{2/3})$ or $\Omega((\sqrt{d}/(\varepsilon n))^{1/2})$ can hold uniformly over all $(n, d, \varepsilon)$: any such lower bound must require $d \gtrsim \sqrt{\varepsilon n}$ (or computational/oracle restrictions). *(In the bounded-$D$ setting, Lowy, Ullman, and Wright (ICML 2024) already push this information-theoretic threshold further, to $d \gtrsim \varepsilon n$.)*

---

## 4. Lower-Bound Barriers, Counterexamples & Observations

We analyzed four natural lower-bound strategies and one candidate upper-bound mechanism, proving four structural barriers (Propositions 4–7) and documenting two empirical/analytical observations (§4.3).

### 4.1 Proved Lower-Bound Barriers (Propositions 4–6)

#### Proposition 4 (No Local Needle-in-a-Haystack Lower Bound on Unconstrained $\mathbb{R}^d$)
Let $F_0 : \mathbb{R}^d \to \mathbb{R}$ be continuously differentiable with locally Lipschitz gradient (in particular, $\beta$-smooth) and $F_0(0) - \inf_w F_0(w) \le \Delta$. Let $F_m = F_0 + g_m$ ($m = 1, \dots, M$) where $\{g_m\}$ have pairwise disjoint supports. Then for every $\alpha > 0$, there exists a deterministic $(0, 0)$-DP algorithm (ignoring the data) whose output $w_0^*$ satisfies $\|w_0^*\|_2 \le \Delta/\alpha$ and $\Pr_{m \sim \mathrm{Unif}([M])}[\|\nabla F_m(w_0^*)\|_2 \le \alpha] \ge 1 - \frac{1}{M}$.

**Proof.**
Since $\nabla F_0$ is locally Lipschitz and $F_0$ is bounded below, the negative gradient flow $\dot{w}(t) = -\nabla F_0(w(t))$ with $w(0) = 0$ exists uniquely for all $t \ge 0$ (as $\|w(t)\|_2 \le \int_0^t \|\nabla F_0(w(s))\|_2\,ds \le \sqrt{t(F_0(0) - F_0(w(t)))} \le \sqrt{t\Delta}$ prevents finite-time blowup). Let $T := \inf\{t \ge 0 : \|\nabla F_0(w(t))\|_2 \le \alpha\}$ (finite since $\int_0^\infty \|\nabla F_0(w(t))\|_2^2\,dt \le \Delta$). Then $\Delta \ge F_0(0) - F_0(w(T)) = \int_0^T \|\nabla F_0(w(t))\|_2^2\,dt \ge \alpha \int_0^T \|\dot{w}(t)\|_2\,dt \ge \alpha \|w(T)\|_2$. Set $w_0^* = w(T)$. Because the supports of $g_1, \dots, g_M$ are pairwise disjoint, $w_0^*$ lies in at most one support, so $\nabla F_m(w_0^*) = \nabla F_0(w_0^*)$ for at least $M - 1$ indices $m$. $\blacksquare$

*(Remark: If $\nabla F_0$ is merely continuous rather than locally Lipschitz, applying quadratic regularization $w_0^* \in \arg\min_w \big(F_0(w) + \frac{\alpha^2}{4\Delta}\|w\|_2^2\big)$ avoids the ODE entirely and yields $\|\nabla F_0(w_0^*)\|_2 \le \alpha$ with radius $\|w_0^*\|_2 \le 2\Delta/\alpha$.)*

#### Proposition 5 (Linear-in-Data Fingerprinting Collapse)
Suppose $f(w; z) = f_0(w) + \langle \Phi(w), z \rangle$ where $z \in \{\pm 1\}^d$ has coordinates with fingerprinting bias $|\mathbb{E}[z_j]| \le \gamma = \Theta(\sqrt{d}/(\varepsilon n))$, and $\|\nabla f(w; z) - \nabla f_0(w)\|_2 \le L$ for all $w, z$. Then at every point $w \in \mathbb{R}^d$, the data-dependent population gradient satisfies
$$\|\nabla F(w) - \nabla f_0(w)\|_2 \le L \gamma = O\!\left(L \frac{\sqrt{d}}{\varepsilon n}\right).$$

**Proof.**
Write $\nabla_w \langle \Phi(w), z \rangle = J_\Phi(w)^\top z$ and $\mu = \mathbb{E}[z] \in [-\gamma, \gamma]^d$. Since $[-\gamma, \gamma]^d = \operatorname{conv}(\{\pm \gamma\}^d)$ and $v \mapsto \|J_\Phi(w)^\top v\|_2$ is convex, $\|J_\Phi(w)^\top \mu\|_2 \le \max_{v \in \{\pm\gamma\}^d} \|J_\Phi(w)^\top v\|_2 = \gamma \max_{z \in \{\pm 1\}^d} \|J_\Phi(w)^\top z\|_2 \le L \gamma$. $\blacksquare$

*(Heuristic remark on block-sparse sampling: Splitting into $B$ orthogonal blocks active with probability $1/B$ scales each block's population gradient norm to $\le L/B$, giving total $\ell_2$-norm $\le \sqrt{B(L/B)^2} = L/\sqrt{B}$; under standard $(\varepsilon, \delta)$-DP fingerprinting across $B$ blocks, $1/\sqrt{B}$ again caps at $\Theta(\sqrt{d}/(\varepsilon n))$.)*

#### Proposition 6 (One-Step Denoising Collapse Under Full-Rank $U^\perp$ Curvature)
Let $U \in \mathbb{R}^{d \times K}$ have orthonormal columns, and consider $F(w) = F_U(w) + \frac{\beta}{2}\|P_{U^\perp} w\|_2^2$, where $F_U(w) = g(U^\top w)$ is $\beta_U$-smooth with $\beta_U \le \beta$. Suppose a $\frac{\rho}{2}$-zCDP algorithm outputs $w_T \in \mathbb{R}^d$ satisfying $\mathbb{E}[\|\nabla F_U(w_T)\|_2] \le \alpha_U$ (regardless of how large $\|P_{U^\perp} w_T\|_2$ is). Then spending the remaining $\frac{\rho}{2}$-zCDP budget on a **single** final noisy gradient step
$$w_{\mathrm{final}} = w_T - \frac{1}{\beta}\big(\nabla F(w_T) + \xi_{\mathrm{final}}\big), \qquad \xi_{\mathrm{final}} \sim \mathcal{N}\!\left(0,\, \sigma_{\mathrm{final}}^2 I_d\right), \quad \sigma_{\mathrm{final}} = \frac{2 L}{\sqrt{\rho}\, n},$$
produces a $\rho$-zCDP output satisfying
$$\mathbb{E}\big[\|\nabla F(w_{\mathrm{final}})\|_2\big] \le 2\alpha_U + \frac{2 L \sqrt{d}}{\sqrt{\rho}\, n}.$$

**Proof.**
Because $F_U$ depends only on $P_U w$ and $\nabla(\frac{\beta}{2}\|P_{U^\perp} w\|_2^2) = \beta P_{U^\perp} w$, the update decouples orthogonally:
1. On $U^\perp$: $P_{U^\perp} w_{\mathrm{final}} = P_{U^\perp} w_T - \frac{1}{\beta}(\beta P_{U^\perp} w_T + P_{U^\perp}\xi_{\mathrm{final}}) = -\frac{1}{\beta} P_{U^\perp} \xi_{\mathrm{final}}$, so $\beta P_{U^\perp} w_{\mathrm{final}} = -P_{U^\perp} \xi_{\mathrm{final}}$ identically (canceling $P_{U^\perp} w_T$ completely).
2. On $U$: $P_U(w_{\mathrm{final}} - w_T) = -\frac{1}{\beta}(\nabla F_U(w_T) + P_U\xi_{\mathrm{final}})$. By $\beta_U$-smoothness of $F_U$ ($\beta_U \le \beta$),
   $$\|\nabla F_U(w_{\mathrm{final}})\|_2 \le \|\nabla F_U(w_T)\|_2 + \frac{\beta_U}{\beta}\big(\|\nabla F_U(w_T)\|_2 + \|P_U\xi_{\mathrm{final}}\|_2\big) \le 2\|\nabla F_U(w_T)\|_2 + \|P_U\xi_{\mathrm{final}}\|_2.$$
Combining both orthogonal components gives $\|\nabla F(w_{\mathrm{final}})\|_2 \le 2\|\nabla F_U(w_T)\|_2 + \|\xi_{\mathrm{final}}\|_2$, and taking expectations with $\mathbb{E}[\|\xi_{\mathrm{final}}\|_2] \le \sigma_{\mathrm{final}}\sqrt{d}$ completes the proof. $\blacksquare$

*(Implication: Adding full-rank curvature $\frac{\beta}{2}\|P_{U^\perp} w\|_2^2$ to a low-rank zero-chain raises $\operatorname{tr}(\nabla^2 F) = \Theta(d\beta)$ and stalls constant-step Noisy-GD, yet cannot sustain a $\Omega((\sqrt{d}/(\varepsilon n))^{1/2})$ lower bound against general noisy first-order methods; verified in `verify.py` Part 2.)*

---

### 4.2 Non-Privacy of Unregularized Objective Perturbation (Proposition 7)

#### Proposition 7 (Failure of Unregularized Objective Perturbation for Non-Convex Losses)
Let $d = 1$, $n \ge 2$, $L > 0$, $\beta > 0$, and consider the unregularized objective perturbation mechanism $\mathcal{A}_{\mathrm{OP}}(S) \in \arg\min_{w \in \mathbb{R}} (F_S(w) + b w)$ with $b \sim \mathcal{N}(0, \sigma^2)$ (returning $\perp$ if no finite global minimizer exists). For every $\sigma > 0$ and every $\tau \in (0, 1)$, there exist neighboring datasets $S \simeq S'$ of size $n$ whose individual losses are all $L$-Lipschitz and $\beta$-smooth on $\mathbb{R}$, and a measurable set $E \subset \mathbb{R}$, such that
$$\Pr\big[\mathcal{A}_{\mathrm{OP}}(S') \in E\big] = 0 \qquad \text{and} \qquad \Pr\big[\mathcal{A}_{\mathrm{OP}}(S) \in E\big] \ge \Pr\!\left[|b| \le \frac{L}{4}\right] - \tau.$$
In particular, $\mathcal{A}_{\mathrm{OP}}$ fails pure $(\varepsilon, 0)$-DP for **every** finite $\sigma > 0$, and in the nontrivial regime $\sigma \ll L$ (where a finite minimizer exists with high probability), it fails $(\varepsilon, \delta)$-DP with $\delta \ge 1 - 2 e^{-L^2/(32\sigma^2)} - \tau = 1 - o(1)$ for every $\varepsilon \ge 0$.

*(Remark on $\sigma \gg L$: For any $L$-Lipschitz loss family, whenever $|b| > L$ the objective $F_S(w) + b w$ is unbounded below under both $S$ and $S'$ and returns $\perp$. Consequently, the distinguishing advantage of $\mathcal{A}_{\mathrm{OP}}$ is always at most $\Pr[|b| \le L] = O(L/\sigma) \to 0$ as $\sigma/L \to \infty$, so arbitrarily large $\sigma$ makes the mechanism vacuous rather than private and useful.)*

**Proof.**
Set $s := \frac{L}{2\beta}$, let $\eta_0 \in \big(0, \min(\frac{\beta}{4\pi}, \frac{\beta}{2n})\big)$ be a small curvature parameter to be chosen below, and set $R_q := \frac{L}{2\eta_0}$. Define the $C^1$ Huberized weak quadratic
$$f_0(w) := \begin{cases} \dfrac{\eta_0}{2} w^2, & |w| \le R_q, \\[6pt] \dfrac{L}{2}\left(|w| - \dfrac{R_q}{2}\right), & |w| > R_q, \end{cases}$$
which is $\frac{L}{2}$-Lipschitz and $\eta_0$-smooth on $\mathbb{R}$. Form neighboring datasets $S = (z_0, \dots, z_0, z_a)$ and $S' = (z_0, \dots, z_0, z_b)$ of size $n$ with $f(w; z_0) = f(w; z_a) = f_0(w)$ and
$$f(w; z_b) := f_0(w) + \frac{\beta s^2}{2}\cos\!\left(\frac{w}{s}\right).$$
Since $\left|\frac{d}{dw}\left[\frac{\beta s^2}{2}\cos(w/s)\right]\right| \le \frac{\beta s}{2} = \frac{L}{4}$ and $\left|\frac{d^2}{dw^2}\left[\frac{\beta s^2}{2}\cos(w/s)\right]\right| \le \frac{\beta}{2}$, every individual loss in $S$ and $S'$ is strictly $(\frac{3}{4}L \le L)$-Lipschitz and $(\eta_0 + \frac{\beta}{2} \le \beta)$-smooth on $\mathbb{R}$.

Let $\kappa := \frac{n \eta_0}{\beta}$ and define the measurable set
$$E := \left\{ w \in \big[-(R_q - 2\pi s),\, R_q - 2\pi s\big] \;:\; \operatorname{dist}\!\left(\frac{w}{s},\, (2\mathbb{Z} + 1)\pi\right) > \pi^3 \kappa \right\}.$$

*Step 1 ($\Pr[\mathcal{A}_{\mathrm{OP}}(S') \in E] = 0$):* Suppose $w \in [-(R_q - 2\pi s), R_q - 2\pi s]$ is a global minimizer of $F_{S'}(u) + b u$ for some $b \in \mathbb{R}$, where $F_{S'}(u) = f_0(u) + \frac{\beta s^2}{2n}\cos(u/s)$. Write $\frac{w}{s} \equiv \theta \pmod{2\pi}$ with $\theta \in [-\pi, \pi]$, and let $\delta_+ := \pi - \theta$, $\delta_- := -\pi - \theta$, and $u_\pm := w + s\delta_\pm \in [-R_q, R_q]$ be the two adjacent troughs where $\cos(u_\pm/s) = -1$. With convex weights $\alpha_+ := \frac{\pi + \theta}{2\pi}$ and $\alpha_- := \frac{\pi - \theta}{2\pi}$, we have $\alpha_+ u_+ + \alpha_- u_- = w$, so the linear term $b u$ cancels in the global optimality inequality:
$$0 \le \alpha_+ F_{S'}(u_+) + \alpha_- F_{S'}(u_-) - F_{S'}(w) = \frac{\eta_0 s^2}{2}\big(\alpha_+ \delta_+^2 + \alpha_- \delta_-^2\big) - \frac{\beta s^2}{2n}(1 + \cos\theta).$$
Using the identity $\alpha_+ \delta_+^2 + \alpha_- \delta_-^2 = \pi^2 - \theta^2$ and setting $\phi := \pi - |\theta| = \operatorname{dist}(w/s, (2\mathbb{Z}+1)\pi) \in [0, \pi]$, we have $1 + \cos\theta = 2\sin^2(\phi/2) \ge \frac{2}{\pi^2}\phi^2$ and $\pi^2 - \theta^2 = \phi(2\pi - \phi) \le 2\pi\phi$, whence
$$\frac{2}{\pi^2}\phi^2 \le 2\pi \kappa \phi \implies \phi \le \pi^3 \kappa.$$
Hence no $w \in E$ can be a global minimizer of $F_{S'}(u) + b u$ for any $b \in \mathbb{R}$, so $\Pr[\mathcal{A}_{\mathrm{OP}}(S') \in E] = 0$.

*Step 2 (Lower bound on $\Pr[\mathcal{A}_{\mathrm{OP}}(S) \in E]$):* Under $S$, $F_S = f_0$, so whenever $|b| < \frac{L}{2}$ the unique global minimizer is $X := -b/\eta_0 \sim \mathcal{N}(0, \sigma_w^2)$ with $\sigma_w = \sigma/\eta_0$. Since $2\pi \eta_0 s = \frac{\pi \eta_0 L}{\beta} \le \frac{L}{4}$, we have $|X| \le R_q - 2\pi s$ whenever $|b| \le \frac{L}{4}$. Let $B := \{w \in \mathbb{R} : \operatorname{dist}(w/s, (2\mathbb{Z}+1)\pi) \le \pi^3 \kappa\}$, which occupies a fraction $\gamma_{\mathrm{bad}} := \pi^2 \kappa$ of every $2\pi s$-period $I_k = [2\pi k s, 2\pi (k+1) s]$. By unimodality of the Gaussian density $\varphi_{\sigma_w}$ (bounding the discrete sum of period maxima on $[0,\infty)$ and $(-\infty, 0]$ by the integral plus the two central periods of height $\varphi_{\sigma_w}(0) = \frac{1}{\sqrt{2\pi}\sigma_w}$),
$$\Pr[X \in B] \le \gamma_{\mathrm{bad}} \sum_{k \in \mathbb{Z}} 2\pi s \max_{x \in I_k} \varphi_{\sigma_w}(x) \le \gamma_{\mathrm{bad}}\left(1 + \frac{2\sqrt{2\pi}\, s}{\sigma_w}\right) = \pi^2 \frac{n \eta_0}{\beta}\left(1 + \frac{\sqrt{2\pi}\,\eta_0 L}{\beta \sigma}\right).$$
Therefore,
$$\Pr\big[\mathcal{A}_{\mathrm{OP}}(S) \in E\big] \ge \Pr\!\left[|b| \le \frac{L}{4}\right] - \pi^2 \frac{n \eta_0}{\beta}\left(1 + \frac{\sqrt{2\pi}\,\eta_0 L}{\beta \sigma}\right).$$
Choosing $\eta_0 > 0$ small enough that the second term is at most $\tau$ yields the claim. $\blacksquare$

---

### 4.3 Empirical Observations & Algorithmic Analysis Barriers

The following two observations are **not** general theorems (and are separated from Propositions 4–7 accordingly), but clarify why standard zero-chain constructions and single-pass analyses behave the way they do.

#### Empirical Observation 1 (Noisy-GD on Carmon's Zero-Chain at Linear Privacy Budget)
Consider the rotated Carmon–Duchi–Hinder–Sidford (2020) zero-chain $F_U(w) = \lambda h_K(U^\top w / \sigma)$ with orthonormal $U \in \mathbb{R}^{d \times K}$, $\Delta = \beta = 1$, $L_h = 152$, $\lambda = \frac{\Delta}{12K}$, $\sigma = \sqrt{\frac{\lambda L_h}{\beta}}$, and $\alpha = \frac{\lambda}{\sigma} = \frac{1}{\sqrt{12 L_h K}}$ (so $F_U$ is globally $\beta$-smooth with $F_U(0) - F_U^* \le \Delta$), queried via a Gaussian noisy gradient oracle $g_t = \nabla F_U(w_t) + \xi_t$, $\xi_t \sim \mathcal{N}(0, \sigma_t^2 I_d)$ with total zCDP budget $\sum_{t=1}^T \sigma_t^{-2} \le B_{\mathrm{tot}}$.

Empirically (`verify.py` Part 2, 5 seeds each, reporting the **private last iterate** rather than a non-private best iterate), plain Noisy-GD with $\eta = 1/\beta$ unlocks all $K$ links and drives the last-iterate gradient norm well below $\alpha$ at the **linear-rate budget** $B_{\mathrm{tot}} = 25 d / \alpha^2$ (corresponding to $\alpha = O(\sqrt{d / B_{\mathrm{tot}}}) = O(\frac{L\sqrt{d}}{\sqrt{\rho} n})$, rather than $(\frac{\sqrt{d}}{\varepsilon n})^{1/2}$): e.g., at $K = 60, d = 120$, 60/60 links unlock across all seeds with mean last-iterate $\|\nabla F_U(w_T)\|_2 / \alpha = 0.119$ (average iterate $0.593$). *Heuristic explanation:* along the trajectory, only $O(1)$ frontier coordinates lie in the curved transition interval $[0.5, 2]$, so $|\operatorname{tr}(\nabla^2 F_U(w_t))| \approx 0.006 \ll d\beta = 120$, suppressing the standard $\eta \sigma_t^2 \operatorname{tr}(\nabla^2 F_U)$ noise-accumulation term in descent lemmas.

#### Remark 1 (Why the Standard Variance Analysis of Single-Pass DP-SPIDER Stalls at Exponent $1/2$)
Compare with the oracle-barrier discussion in Arora et al. (ICML 2023, Appendix B.2): in single-pass DP-SPIDER (or Binary-Tree SPIDER) using $T = K q$ disjoint mini-batches of size $B_2 = n / (2T)$ and normalized steps $\|w_t - w_{t-1}\|_2 = \gamma$, the standard variance analysis bounds the per-step gradient-difference noise by $\tilde{\Theta}(\frac{\beta \gamma \sqrt{d}}{\varepsilon B_2}) = \tilde{\Theta}(\frac{\beta \gamma T \sqrt{d}}{\varepsilon n})$. The product of this noise bound with the descent term $\frac{\Delta}{\gamma T}$ is the $T$-invariant quantity $\frac{\Delta \beta \sqrt{d}}{\varepsilon n}$, so this *analysis* yields no better than $\tilde{O}((\frac{\Delta \beta \sqrt{d}}{\varepsilon n})^{1/2})$ regardless of how $(T, \gamma)$ are tuned. Multi-pass algorithms (Theorems 1–2) break this analytic invariant because advanced composition over $T$ full-batch steps replaces the linear factor $T$ by $\sqrt{T}$. (This is a barrier of the standard single-pass analysis, not an unconditional lower bound on all single-pass algorithms.)

---

## 5. Self-Audit & Remaining Open Bottlenecks

### Audit Summary
- **Individual $L$-Lipschitzness & $\beta$-smoothness:** Checked analytically and numerically across all constructions (Algorithm 1 privacy uses only individual $L$-Lipschitzness and $\beta$-smoothness; Huber funnel satisfies $\|\nabla f\| \le L' \le L$ and $\|\nabla^2 f\|_{\mathrm{op}} \le \beta$; Proposition 7's $f_0, f_b$ satisfy $|f'| \le \frac{3}{4}L \le L$ and $|f''| \le \eta_0 + \frac{\beta}{2} \le \beta$).
- **Unconstrained $\mathbb{R}^d$, no $f \ge 0$, no bounded $D$, no Hessian-Lipschitzness:** Verified in Theorems 1, 2, and 3.
- **All parameter corners & runtime:** Theorem 1's repaired throttle $\sqrt{\rho'} = \min\{\sqrt{\rho}, \max(m^{1/5} x^{2/5}, x^{1/2})\}$ and extra $L(\sqrt{d}/n)^{1/2}$ term cover tiny $\beta\Delta/L^2$; the vacuous-bound early exit ($u \ge 1$ or $m u^2 \ge 1$) guarantees $T < 4\rho' n^2/d \le O(n^2/d)$ unconditionally.
- **Constant consistency:** Lemma 1A uses the single sharp constant $\frac{L}{\sqrt{n}} + \sqrt{2}\, L\sqrt{\rho'}$ throughout the manuscript and `verify.py`.

### Exact Remaining Open Bottlenecks
1. **High-Dimensional Information-Theoretic Gap ($d \gtrsim \sqrt{\varepsilon n}$ in $\Delta$-only; $d \gtrsim \varepsilon n$ with bounded $D$):**
   For $(\varepsilon, \delta)$-DP non-convex DP-ERM at $d = \Theta(\varepsilon n)$, does the minimax rate equal $\tilde{\Theta}(\frac{\sqrt{d}}{\varepsilon n})$ (requiring a new non-convex $(\varepsilon, \delta)$-DP mechanism), or $\tilde{\Theta}((\frac{\sqrt{d}}{\varepsilon n})^{2/3})$ (requiring a genuinely nonlinear-in-data fingerprinting/selection hardness construction that bypasses Proposition 5)?
2. **Efficient $\Delta$-Only DP-SCO Gap for $d \in [n^{1/3}, n^2]$ and Large $\varepsilon \ge (\sqrt{d}/n)^{1/5}$:**
   Can a polynomial-time $(\varepsilon, \delta)$-DP algorithm eliminate the $(\sqrt{d}/n)^{2/5}$ generalization term of Theorem 1 and achieve $\tilde{O}(n^{-1/3} + (\sqrt{d}/(\varepsilon n))^{2/3})$ across the entire parameter space without Hessian-Lipschitzness?

---

## 6. Summary of `verify.py`

Selected numerical checks, corner-case simulations, and empirical barrier experiments are implemented in [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-13/verify.py) using only the Python 3 standard library (zero external dependencies; `python3 verify.py` exits with code 0, all assertions passing):
- **Part 1 (Potentials & Theorem 3(3) Packing):** Verified Carmon $h_K$ ($K=12$) analytic gradient (FD error $2.36 \times 10^{-9}$), Gershgorin Hessian norm $\le 137.56 \le L_h = 152$, $\min_{\text{incomplete}}\|\nabla h_K\|_2 = 1.4622 \ge 1.0$, Dead-Zone Huber Confined Chain ($d = 32$), Huber funnel individual $(L, \beta, \Delta)$ bounds, and the exact pure-DP ERM and SCO packing inequalities of Theorem 3(3) over a 4D grid of $(A, d, \varepsilon, n)$.
- **Part 2 (Observation 1 & Proposition 6):** Confirmed multi-seed (5 seeds) **last-iterate** Noisy-GD convergence on the exact $\beta = 1, \Delta = 1$ Carmon chain at linear budget $B_{\mathrm{tot}} = 25 d / \alpha^2$ ($K = 60, d = 120$: 60/60 links unlocked, last-iterate $\|\nabla F_U\|/\alpha = 0.119$, average $0.593$, $|\operatorname{tr}(\nabla^2 F_U)| = 0.006 \ll d\beta = 120$), and verified Proposition 6's one-step denoising collapse under full-rank $U^\perp$ curvature ($K = 60, d = 240$: $\|\nabla F\|/\alpha$ drops from $28.08 \to 0.224 \le$ Prop. 6 bound $0.453$).
- **Part 3 (Phase Diagram, Exhaustive Theorem 1 Check & Tiny-$\beta\Delta/L^2$ Corner Case):** Verified the $(a, b)$ phase diagram (including Lowy–Ullman–Wright 2024 bounded-$D$ ERM rates), checked the repaired Theorem 1 inequalities and $T < 4\rho' n^2/d$ across 576 $(m, x, \rho)$ grid points spanning $m \in [10^{-12}, 10^{12}]$, and directly simulated the $d = n, \Delta = 1/n$ corner case up to $n = d = 10^7$ (reproducing the unfloored throttle's breakdown ratio $30.74\times$, while the repaired throttle drops as $n^{-1/4}$ with bounded ratio $\le 1.45\times$).
- **Part 4 (Lemma 1A, Algorithm 1 / Theorem 2 Moments, Theorem 3 EM, Repaired Proposition 7):**
  - *4A:* Adversarial Exponential-Mechanism stress test of Lemma 1A ($M = 1000$ gaps, $n = 400$): empirical gap rises with $\varepsilon \in [0.05, 1.0]$ from $0.0393 \to 0.1603$, always below the sharp bound $L/\sqrt{n} + \sqrt{2} L\sqrt{\rho'}$.
  - *4B:* Full-budget Algorithm 1 run with its **actual theoretical** $(K=7, q=4, T=28, \eta=0.1802)$ parameters: confirmed $\eta^2 c_2^2 d = 0.0469 < \frac{1}{4q} = 0.0625$, $\max_t \mathbb{E}[\|v_t\|_2^2] = 0.869 \le 8.176$, and $\max_t \mathbb{E}[\|w_t\|_2^2] = 1.929 \le R_0^2 = 208.035$.
  - *4C:* 1D Gradient-Norm Exponential Mechanism (Theorem 3): verified score sensitivity $\le 2L/n$, exact pure-DP log-density ratio $\le \varepsilon'$, and $\mathbb{E}[|F'(\hat{w})|] = 0.2411 \le$ explicit bound $1.2734$.
  - *4D:* Repaired Proposition 7: verified individual $L$-Lipschitzness and $\beta$-smoothness of $f_a, f_b$, exact $\Pr_{S'}[E] = 0.000$ across all $\kappa$, and $\Pr_S[E]$ rising toward $1$ as $\kappa = n\eta_0/\beta \to 0$.

---

## 7. References

- **Arora, R., Bassily, R., González, T., Guzmán, C., Menart, M., & Ullah, E. (2023).** Faster Rates of Convergence to Stationary Points in Differentially Private Optimization. *ICML 2023* (`arXiv:2206.00846`).
- **Bassily, R., Guzmán, C., & Menart, M. (2021).** Differentially Private Stochastic Optimization: New Results in Convex and Non-Convex Settings. *NeurIPS 2021* (`arXiv:2107.05585`).
- **Bun, M., & Steinke, T. (2016).** Concentrated Differential Privacy: Simplifications, Extensions, and Lower Bounds. *TCC 2016*.
- **Carmon, Y., Duchi, J. C., Hinder, O., & Sidford, A. (2020).** Lower Bounds for Finding Stationary Points I. *Mathematical Programming* 184, 71–120.
- **Foster, D. J., Sekhari, A., & Sridharan, K. (2019).** Uniform Convergence of Gradients for Non-Convex Learning and Optimization. *NeurIPS 2019*.
- **Liu, D., & Talwar, K. (2024).** Private Stochastic Convex and Non-Convex Optimization (`arXiv:2410.07502`).
- **Liu, X., Kong, W., & Oh, S. (2023).** Differential Privacy and Robust Statistics in High Dimensions (`arXiv:2302.09699`).
- **Lowy, A., Ullman, J., & Wright, S. J. (2024).** How to Make the Gradients Small Privately: Improved Rates for Differentially Private Non-Convex Optimization. *ICML 2024* (`arXiv:2402.11173`).
- **McSherry, F., & Talwar, K. (2007).** Mechanism Design via Differential Privacy. *FOCS 2007*.
- **Mei, S., Bai, Y., & Montanari, A. (2018).** The Landscape of Empirical Risk for Nonconvex Losses. *Annals of Statistics* 46(6A), 2747–2774.
- **Murata, T., & Suzuki, T. (2023).** DIFF2: Differential Private Optimization via Gradient Differences for Nonconvex Distributed Learning. *ICML 2023*.
- **Tao, Y., et al. (2025).** Non-Convex Differentially Private Stochastic Optimization (`arXiv:2505.15647`).
- **Tran, H., & Cutkosky, A. (2022).** Momentum Aggregation for Private Non-Convex ERM. *NeurIPS 2022*.
- **Wang, D., & Xu, J. (2019).** Differentially Private Empirical Risk Minimization with Smooth Non-Convex Loss Functions: A Non-Stationary View. *AAAI 2019*.
- **Xu, Z., et al. (2026).** Differentially Private Non-Convex Stochastic Optimization (`arXiv:2602.01339`).
- **Zhou, Y., Chen, X., Hong, M., Wu, Z. S., & Wang, Y. (2020).** Private Stochastic Non-Convex Optimization: Adaptive Algorithms and Tighter Generalization Bounds (`arXiv:2006.13501`).
