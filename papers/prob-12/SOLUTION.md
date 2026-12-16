# Open Problem #12: Linear-Time ($O(n)$ Gradient Queries) Optimal Non-Smooth DP-SCO

**Verdict:** `OPEN (Partial Progress: Tighter Gradient Complexity Bounds & Sharp 2D SGD Stability Break)` — *The full conjecture (whether $\tilde{O}(n)$ first-order subgradient queries suffice for ALL dimensions $d$ under general $(\varepsilon,\delta)$-DP, or whether an unconditional $\omega(n)$ lower bound holds for general final-output-only DP algorithms) remains **OPEN** in the intermediate high-dimensional window $d \in (\sqrt{n},\, \varepsilon^2 n^2)$ (widest gap at $d = \Theta(n), \varepsilon = 1$: $\tilde{\Omega}(n)$ vs. $\tilde{O}(n^{4/3})$). We establish three rigorous new results (plus a cleaned-up noise-floor proposition and a cautionary remark on parallel-to-private templates):*

1. **Tighter Elementary Private-Proxy-Oracle Algorithm — Phased DP-AC-SA + Uniform Ball Smoothing (Theorem 1):** Pairing the algorithmic template of Kulkarni–Lee–Liu (NeurIPS 2021) with $(\varepsilon_0 \le 1)$ Gaussian subsampling amplification and advanced composition (Bassily–Smith–Thakurta 2014; Balle–Barthe–Gaboardi 2018; Dwork–Rothblum–Vadhan 2010) removes the artificial $\sigma_{\mathrm{rel}} = \Omega(1/\sqrt{\varepsilon})$ Rényi-DP floor. This elementary, self-contained **private-proxy-oracle** algorithm achieves optimal excess population risk in
   $$\tilde{O}\!\left(\min\!\left(n,\, \frac{\varepsilon^2 n^2}{d}\right) + \min\!\left(n^{3/4} d^{5/8},\; \frac{\varepsilon^{3/2} n^{3/2}}{d^{1/8}}\right)\right)$$
   subgradient queries (exact minimax risk $O(RL/\sqrt{n})$ throughout the statistical regime $d \le \frac{\varepsilon^2 n}{C\ln(n/\delta)\ln(2/\delta)}$, and up to $\sqrt{\ln(n/\delta)}$ globally; or $\times \varepsilon^{-1/2}$ queries under pure RDP for exact minimax risk everywhere). It **strictly improves KLL21 for all $d < n$** (and never exceeds KLL21 anywhere in $d \le \varepsilon^2 n^2$), **improves the best known private-proxy-oracle upper bound** (listed by Menart–Nikolov 2025/2026 as $\min(\text{AFKT21}, \text{KLL21})$) for all $d < n$, runs in **near-linear time $\tilde{O}(n)$ for $d \lesssim \min\!\left(n^{2/5},\, \varepsilon^2 n / \ln^2(n/\delta)\right)$**, and beats Carmon et al. (FOCS 2023) uniformly over all $d$ whenever $\varepsilon \lesssim n^{-1/15}$ (and at the peak $d = \varepsilon^2 n$ whenever $\varepsilon \ll n^{-1/22}$).
2. **Eliminating the $1/\varepsilon$ Penalty in ReSQue + Ball Acceleration (Theorem 2):** We give a complete, self-contained privacy-accounting and multilevel-estimator tightening of Carmon et al. (FOCS 2023)'s ReSQue + Ball Acceleration framework. Retaining sampling with replacement, we derive a unified subsampled/multi-epoch $(\varepsilon_{\mathrm{call}}, \delta_{\mathrm{call}})$-DP bound directly from Carmon et al. Lemma 5, extend the multilevel proximal estimator to $2^{j_{\max}} = \Theta(K)$ levels (simultaneously repairing a top-level bias gap in Carmon et al. arXiv v2 Prop. 9), and combine dataset-independent pre-sampling with heterogeneous advanced composition. This achieves excess population risk optimal up to $\operatorname{polylog}(n/\delta)$ factors in
   $$\tilde{O}\!\left(\min\!\left(n,\, \frac{\varepsilon^2 n^2}{d}\right) + \min\!\left((nd)^{2/3},\; \varepsilon^{4/3} n^{4/3}\right)\right)$$
   subgradient queries—**shaving a full $1/\varepsilon$ factor off the second term** of Carmon et al. (2023) and expanding the **near-linear-time $\tilde{O}(n)$ regime** from $d \lesssim \sqrt{n}\varepsilon^{3/2}$ to $d \lesssim \min\!\left(\sqrt{n},\, \varepsilon^2 n / \operatorname{polylog}(n/\delta)\right)$. Combined with the $\varepsilon$-free Phased Mini-Batch DP-SGD bound $\tilde{O}(\min(n\sqrt{d}, \varepsilon^2 n^2/\sqrt{d}))$ of Menart–Nikolov (2025/2026, Theorem 2) for $d > \varepsilon^{4/3} n^{4/3}$ (which Menart–Nikolov already proved matches their private-proxy-oracle lower bound for $d \gtrsim \varepsilon^{4/3} n^{4/3}$), this yields the best known query complexity across all $(d, n, \varepsilon)$.
3. **Sharp Dimensional Phase Transition of 1-Pass Non-Smooth SGD Argument Stability at $d = 2$ (Theorem 3):** In $d = 1$, 1-pass non-smooth projected SGD satisfies $|T_\eta(x)-T_\eta(x')| \le \max(|x-x'|, 2\eta L)$ for arbitrary subgradient selections, so FKT20 Phased SGD solves 1D non-smooth DP-SCO in **at most $n$ subgradient queries with zero smoothing and zero log factors** (sharpening Bassily–Guzmán–Menart 2021, Theorem 6, which achieves $O(n\log n)$ for 1D losses via GLM smoothing). Conversely, already in **$d = 2$**, an explicit zig-zag sequence on $B(0, R/2)$ with linear $f_1, f'_1$ and rotated $f_t(w) = L|\langle u_t, w\rangle|$ ($t \ge 2$) forces $(1-\epsilon)2\eta L\sqrt{T}$ last-iterate and rigorous finite-$T$ $(1-\epsilon)\frac{2\eta L}{T}(1 + \frac{2}{3}(T-1)^{3/2}) = (1-\epsilon)(1 - O(1/T))\frac{4}{3}\eta L\sqrt{T}$ averaged-iterate divergence (improving Bassily–Feldman–Guzmán–Talwar 2020's $d \ge \min\{T, 1/\eta^2\}$ construction to $d = 2$). *Note:* this is a sharp transition in worst-case **argument stability of 1-pass SGD**, not in DP-SCO query complexity (Theorems 1–2 are already near-linear at $d = 2$).

---

## Executive Summary & Literature Comparison

### Problem Setup
Let $\mathcal{W} \subset \mathbb{R}^d$ be a closed convex domain of Euclidean diameter $R = \sup_{u,v \in \mathcal{W}} \|u - v\|_2$, and let $S = (z_1, \dots, z_n) \stackrel{\text{i.i.d.}}{\sim} \mathcal{P}^n$. For every $z \in \mathcal{Z}$, $f(\cdot; z) : \mathcal{W} \to \mathbb{R}$ is convex and $L$-Lipschitz w.r.t. $\|\cdot\|_2$, with **no smoothness assumption** ($\beta = \infty$). The minimax-optimal excess population risk under $(\varepsilon, \delta)$-DP ($\varepsilon \in (0, 1]$, $\delta \in (0, 1/(2n))$) is
$$RL \cdot \alpha^*, \qquad \alpha^* := \frac{1}{\sqrt{n}} + \frac{\sqrt{d \ln(1/\delta)}}{\varepsilon n}.$$
The non-trivial parameter regime is $d \ln(1/\delta) \lesssim \varepsilon^2 n^2$ (otherwise $\alpha^* = \Omega(1)$ is trivial), with the statistical-to-privacy transition at $d \ln(1/\delta) \asymp \varepsilon^2 n$. (For smooth losses with $\beta = O(1)$, near-linear algorithms are known—see Feldman–Koren–Talwar 2020 and Choquette-Choo–Ganesh–Thakurta 2024; our focus here is strictly $\beta = \infty$.)

### Item-Level Non-Smooth DP-SCO Subgradient Query Complexity

(All bounds hide $\operatorname{polylog}(n, d, 1/\delta)$ factors in $\tilde{O}/\tilde{\Omega}$; for exact log tracking in excess risk and queries see Sections 3–5.)

| Algorithm / Lower Bound | Subgradient Queries $Q$ | Worst-Case over $d$ | Linear-Time Regime ($Q = \tilde{O}(n)$) | Model / Notes |
|---|---|---|---|---|
| **BFGT20** (Noisy SGD) | $O(n^2)$ | $O(n^2)$ | None | Direct non-smooth stability $\eta L \sqrt{T}$ |
| **AFKT21** (Phased Mini-Batch DP-SGD) | $\tilde{O}\!\left(\min\!\left(n^{3/2},\, \frac{\varepsilon n^2}{\sqrt{d}}\right)\right)$ | $\tilde{O}(n^{3/2})$ | None (for $d \le \varepsilon^2 n^2$) | Published rate (Asi–Feldman–Koren–Talwar 2021) |
| **MN26 Thm 2** (DP-SGD, re-tuned) | $\tilde{O}\!\left(\min\!\left(n\sqrt{d},\, \frac{\varepsilon^2 n^2}{\sqrt{d}}\right)\right)$ | $\tilde{O}(\varepsilon n^{3/2})$ at $d = \varepsilon^2 n$ | $d = \tilde{O}(1)$ | Private-proxy-oracle; matches MN26 LB for $d \ge \varepsilon^{4/3} n^{4/3}$ |
| **KLL21** (NeurIPS 2021) | $\tilde{O}\!\left(\min\!\left(n^{5/4} d^{1/8}\sqrt{\varepsilon},\, \frac{\varepsilon n^{3/2}}{d^{1/8}}\right)\right)$ | $\tilde{O}(\varepsilon^{3/4} n^{11/8})$ | None | Private-proxy-oracle; ball smoothing + AC-SA |
| **BGM21 Thm 6** (NeurIPS 2021, $d=1$) | $O(n \log n)$ | $O(n \log n)$ | $d = 1$ (all $\varepsilon$) | Via GLM reduction ($x = 1$) + smoothing |
| **GLL22** (COLT 2022, Exp. Mech.) | $\tilde{O}(n \min(d, n))$ | $\tilde{O}(n^2)$ | $d = \tilde{O}(1)$ | **0th-order** (value) queries; tight for 0th-order |
| **Carmon et al.** (FOCS 2023, ReSQue + Ball) | $\tilde{O}\!\left(\min\!\left(n, \frac{\varepsilon^2 n^2}{d}\right) + \min\!\left(\frac{(nd)^{2/3}}{\varepsilon},\, \varepsilon^{1/3} n^{4/3}\right)\right)$ | $\tilde{O}(\varepsilon^{1/3} n^{4/3})$ | $d \lesssim \sqrt{n}\varepsilon^{3/2}$ | Not oracle-private; $1/\varepsilon$ on 2nd term; $\tilde{O}$ risk |
| **Menart–Nikolov** (arXiv:2511.13999, **LB**) | $\tilde{\Omega}\!\left(\min\!\left(\frac{\sqrt{d}}{(\alpha^*)^2},\, d\right)\right)$ for $d \ge (\alpha^*)^{-2}$ | $\tilde{\Omega}(n^{4/3})$ at $d = n^{4/3}, \varepsilon=1$ | — | **Private-proxy-oracle model only** (not general DP) |
| **NEW — Theorem 3(1)** ($d = 1$ Exact) | **Exact $\le n$** (no log factors) | **$n$** | **$d = 1$ (all $\varepsilon$)** | FKT20 Phased SGD, zero smoothing; sharp stability break at $d=2$ |
| **NEW — Theorem 1** (Elem. Phased DP-AC-SA) | $\tilde{O}\!\left(\min\!\left(n, \frac{\varepsilon^2 n^2}{d}\right) + \min\!\left(n^{3/4} d^{5/8},\, \frac{\varepsilon^{3/2} n^{3/2}}{d^{1/8}}\right)\right)$ | $\tilde{O}(\varepsilon^{5/4} n^{11/8})$ | $d \lesssim \min\!\left(n^{2/5},\, \frac{\varepsilon^2 n}{\ln^2(n/\delta)}\right)$ | **Private-proxy-oracle**; beats KLL21 $\forall d < n$ & Carmon23 $\forall d$ if $\varepsilon \lesssim n^{-1/15}$ |
| **NEW — Theorem 2** (Tightened ReSQue + Ball) | $\tilde{O}\!\left(\min\!\left(n, \frac{\varepsilon^2 n^2}{d}\right) + \min\!\left((nd)^{2/3},\, \varepsilon^{4/3} n^{4/3}\right)\right)$ | $\tilde{O}(\varepsilon^{4/3} n^{4/3})$ | $d \lesssim \min\!\left(\sqrt{n},\, \frac{\varepsilon^2 n}{\operatorname{polylog}(n/\delta)}\right)$ | **Shaves $1/\varepsilon$ off 2nd term** of Carmon23; $\tilde{O}$ risk; combine w/ MN26 Thm 2 for $d > \varepsilon^{4/3} n^{4/3}$ |

*(Note on risk log factors: In Theorem 1 under Lemma 1(1), the excess risk is the **exact** minimax $O(RL/\sqrt{n})$ throughout $d \le \frac{\varepsilon^2 n}{C \ln(n/\delta)\ln(2/\delta)}$, and $O\!\left(RL(\frac{1}{\sqrt{n}} + \frac{\sqrt{d}\ln(n/\delta)}{\varepsilon n})\right)$ globally; switching Theorem 1 to Lemma 1(2) pure RDP yields exact minimax risk $O(RL(\frac{1}{\sqrt{n}} + \frac{\sqrt{d\ln(1/\delta)}}{\varepsilon n}))$ everywhere at cost $\varepsilon^{-1/2}$ in queries. Theorem 2 inherits polylogarithmic risk factors from the ReSQue + Ball Acceleration framework and achieves $O\!\left(RL(\frac{1}{\sqrt{n}} + \frac{\sqrt{d}\ln^{4.5}(n/\delta)}{\varepsilon n})\right)$ globally.)*

---

## 1. Exact Diagnosis of the Non-Smooth Bottleneck

Why do linear-time smooth DP-SCO algorithms collapse when $\beta = \infty$? Five distinct failure modes govern all known paradigms:

### 1.1 Phased SGD (Feldman–Koren–Talwar 2020): Exact Smoothness Threshold
In FKT20 Phased SGD, phase $i \in \{1, \dots, \lfloor \log_2 n \rfloor\}$ runs 1-pass SGD on a fresh slice $S_i$ of size $n_i = \lfloor n/2^i \rfloor$ with step size $\eta_i = 4^{-(i-1)} \eta$, averages the iterates to obtain $\bar{w}_i$, and adds Gaussian noise $\xi_i \sim \mathcal{N}(0, \sigma_i^2 I_d)$.
- When each $f(\cdot; z)$ is $\beta$-smooth and $\eta_i \le 2/\beta$, the gradient map $x \mapsto \Pi_{\mathcal{W}}(x - \eta_i \nabla f(x; z))$ is **non-expansive** (1-Lipschitz), keeping $\|x_t - x'_t\|_2 \le 2\eta_i L$ for all $t \ge j$ and yielding sensitivity $\Delta_i \le 2\eta_i L$.
- Telescoping the phase errors with $\sigma_i \asymp \frac{\eta_i L \sqrt{\ln(1/\delta)}}{\varepsilon}$ minimizes excess risk at $\eta \asymp \frac{R}{L}\min\!\left(\frac{1}{\sqrt{n}},\, \frac{\varepsilon}{\sqrt{d\ln(1/\delta)}}\right)$, imposing the **exact smoothness threshold**
  $$\beta \le \beta_{\mathrm{FKT}} \asymp \frac{L}{R}\max\!\left(\sqrt{n},\, \frac{\sqrt{d\ln(1/\delta)}}{\varepsilon}\right).$$
- **Non-smooth breakdown:** Without smoothness, monotonicity only gives $\|x_{t+1} - x'_{t+1}\|^2 \le \|x_t - x'_t\|^2 + 4\eta_i^2 L^2$, inflating sensitivity by $\sqrt{n_i}$ to $\Delta_i = \Theta(\eta_i L \sqrt{n_i})$ (which Theorem 3 proves is tight **already in $d = 2$**). Plugging $\sigma_i \propto \eta_i L \sqrt{n_i}$ cancels the $1/n_{i+1}$ factor in Phase $i+1$, degrading excess risk by $\sqrt{n}$; recovering optimal risk requires shrinking $\eta$ to $\frac{R}{Ln}$ and running $T = n^2$ steps (BFGT20).

### 1.2 Privacy Amplification by Iteration (PABI, Feldman–Mironov–Talwar–Thakurta 2018)
PABI tracks shifted Rényi divergence $D_\alpha^{(a_t)}(X_t \| X'_t)$ using 1-Lipschitzness of $\psi_t(x) = \Pi_{\mathcal{W}}(x - \eta \nabla f(x; z_t))$. For non-smooth $f(x, y) = L|y|$, points $(0, \pm \epsilon)$ separated by $2\epsilon \to 0$ jump to distance $|2\eta L - 2\epsilon| \to 2\eta L$, so $\operatorname{Lip}(\psi_t) = +\infty$ and additive expansion forces paying $\Delta_t = \Omega(\eta L)$ at every subsequent step.

### 1.3 Phased ERM (Output Perturbation on Regularized ERM)
In Phased ERM, strong convexity guarantees $\ell_2$-sensitivity $\|\hat{w}_i^*(S_i) - \hat{w}_i^*(S'_i)\|_2 \le \frac{2L}{\lambda_i n_i}$ without smoothness, but preserving this via triangle inequality requires $\|\tilde{w}_i - \hat{w}_i^*\|_2 \le \frac{L}{\lambda_i n_i}$, i.e., empirical suboptimality $\epsilon_{\mathrm{opt}} \le \frac{L^2}{2\lambda_i n_i^2}$. For a non-smooth $\lambda_i$-strongly convex objective, this costs $\Omega(n_i^2)$ stochastic subgradient queries via SGD, $\Omega(n_i^3)$ via deterministic GD, or $\tilde{O}(n_i d)$ via cutting-plane methods.

### 1.4 Moreau Envelope / Proximal Point Smoothing
The proximal map $\operatorname{prox}_{\gamma f(\cdot; z)}$ is firmly non-expansive (Minty 1962) for every convex $f$, so Phased Proximal Point solves non-smooth DP-SCO in $O(n)$ proximal calls. With only a subgradient oracle, however, approximating $\operatorname{prox}_{\gamma f(\cdot; z)}$ to distance $\delta_p \lesssim \frac{\gamma L}{n}$ requires $\Theta(n^2)$ queries per sample ($\Theta(n^3)$ total) via SGD or $\tilde{O}(d)$ per sample ($\tilde{O}(nd)$ total) via cutting-plane.

### 1.5 Randomized Convolution Smoothing (Gaussian / Uniform Ball): The $\sqrt{d}$ Invariant
For any $L$-Lipschitz convex $f$ smoothed by Gaussian convolution $f_\gamma(w) = \mathbb{E}_{u \sim \mathcal{N}(0, \gamma^2 I_d)}[f(w + u)]$ or uniform $\ell_2$-ball convolution $f_r(w) = \mathbb{E}_{u \sim \operatorname{Unif}(B(0, r))}[f(w + u)]$:
- **Gaussian ($\gamma$):** approximation error $\Delta_{\mathrm{sm}} \le \gamma L \sqrt{d}$, smoothness $\beta_{\mathrm{sm}} \le \sqrt{\frac{2}{\pi}}\frac{L}{\gamma}$.
- **Uniform ball ($r$):** approximation error $\Delta_{\mathrm{sm}} \le r L$, smoothness $\beta_{\mathrm{sm}} \le \frac{L\sqrt{d}}{r}$.

Both obey the **exact smoothing invariant** $\Delta_{\mathrm{sm}} \cdot \beta_{\mathrm{sm}} = \Theta(L^2 \sqrt{d})$. Setting $\Delta_{\mathrm{sm}} \le \alpha^* R L$ forces $\beta_{\mathrm{sm}} = \Theta(\frac{L\sqrt{d}}{\alpha^* R})$, which exceeds $\beta_{\mathrm{FKT}}$ by $\sqrt{d}$ in the statistical regime. Moreover, any finite Monte Carlo average $\frac{1}{m}\sum_{j=1}^m f(w + u_j; z)$ remains non-smooth, so randomized smoothing must be paired with per-step privatization (Theorem 1) or importance-reweighted drift control (ReSQue, Theorem 2).

---

## 2. Sharp Dimensional Phase Transition of Non-Smooth SGD Stability at $d = 2$

In $d = 1$, every convex loss $f(w; z)$ can be viewed as a generalized linear model (GLM) with scalar feature $x = 1$, for which Bassily–Guzmán–Menart (NeurIPS 2021, Theorem 6) already achieve minimax-optimal risk in $O(n \log n)$ subgradient queries via smoothing and localization. Part 1 of Theorem 3 removes both the $\log n$ factor and all smoothing via a 3-line argument-stability property of 1D subgradient descent. Part 2 shows that this argument stability breaks sharply already at $d = 2$, improving the $d \ge \min\{T, 1/\eta^2\}$ instability lower bound of Bassily–Feldman–Guzmán–Talwar (2020) to constant dimension $d = 2$. (We emphasize that this is a phase transition in worst-case **argument stability of 1-pass SGD**, not in DP-SCO query complexity: Theorems 1–2 already run in $\tilde{O}(n)$ time at $d = 2$.)

### Theorem 3 (Sharp Phase Transition of 1-Pass Non-Smooth SGD Stability at $d = 2$)
Let $\mathcal{W} \subset \mathbb{R}^d$ be closed and convex with Euclidean diameter $R$, and let $f(\cdot; z)$ be convex and $L$-Lipschitz on $\mathcal{W}$.
1. **($d = 1$ Exact Linear-Time Non-Smooth DP-SCO, Zero Smoothing):** For $d = 1$, any $\eta > 0$, and any subgradient selection $g(x) \in \partial f(x)$, the projected subgradient step $T_\eta(x) = \Pi_{\mathcal{W}}(x - \eta g(x))$ satisfies
   $$|T_\eta(x) - T_\eta(x')| \le \max\!\left(|x - x'|,\; 2\eta L\right) \qquad \forall x, x' \in \mathcal{W}.$$
   Consequently, 1-pass SGD on neighboring datasets $S, S'$ has last-iterate and averaged-iterate $\ell_2$-sensitivity $\le 2\eta L$ (independent of $T$ and $\beta$), and FKT20 Phased SGD achieves the minimax-optimal excess population risk
   $$\mathbb{E}[F(w_{\mathrm{out}}) - F(w^*)] = O\!\left(RL\left(\frac{1}{\sqrt{n}} + \frac{\sqrt{\ln(1/\delta)}}{\varepsilon n}\right)\right)$$
   under $(\varepsilon, \delta)$-DP using **at most $n$ stochastic subgradient evaluations** (exact $O(n)$, zero smoothing, no log factors).
2. **($d = 2$ Tight $\Theta(\eta L \sqrt{T})$ Breakdown):** Let $d = 2$ and $\mathcal{W} = B(0, R/2)$ (diameter $R$). For any $T \ge 1$, any $\eta \in (0, \frac{R}{4L\sqrt{T}}]$, and any $\epsilon \in (0, 1/4]$, there exist convex $L$-Lipschitz functions $f_1, f'_1, f_2, \dots, f_T : B(0, R/2) \to \mathbb{R}$—specifically linear $f_1(w) = -L w_1$, $f'_1(w) = +L w_1$, and $f_t(w) = L|\langle u_t, w\rangle|$ with $\|u_t\|_2 = 1$ for $t = 2, \dots, T$—such that 1-pass projected SGD from $x_0 = x'_0 = 0$ on $(f_1, f_2, \dots, f_T)$ vs. $(f'_1, f_2, \dots, f_T)$ never hits the boundary of $B(0, R/2)$ and satisfies
   $$\|x_T - x'_T\|_2 \ge (1 - \epsilon) \cdot 2\eta L \sqrt{T},$$
   $$\left\|\frac{1}{T}\sum_{t=1}^T (x_t - x'_t)\right\|_2 \ge (1 - \epsilon) \cdot \frac{2\eta L}{T}\!\left(1 + \frac{2}{3}(T - 1)^{3/2}\right) \ge (1 - \epsilon)\!\left(1 - \frac{3}{2T}\right)\frac{4}{3}\eta L \sqrt{T}.$$
   In particular, for every $\epsilon > 0$ there exists $T_0(\epsilon) = O(1/\epsilon)$ such that $\left\|\frac{1}{T}\sum_{t=1}^T (x_t - x'_t)\right\|_2 \ge (1 - \epsilon)\frac{4}{3}\eta L\sqrt{T}$ for all $T \ge T_0(\epsilon)$.

#### Proof of Theorem 3
**Part 1 ($d = 1$):** Since $\Pi_{\mathcal{W}}$ is 1-Lipschitz, assume WLOG $x \ge x'$ and set $\Delta = x - x' \ge 0$, $\delta_g = g(x) - g(x')$. If $x = x'$ (even with different subgradient selections at a kink), $|(x - \eta g(x)) - (x' - \eta g(x'))| = \eta |\delta_g| \le 2\eta L$. If $x > x'$, monotonicity of 1D convex subgradients (for every selection at kinks) and $L$-Lipschitzness give $0 \le \delta_g \le 2L$, so
$$\Delta - 2\eta L \le (x - \eta g(x)) - (x' - \eta g(x')) = \Delta - \eta \delta_g \le \Delta.$$
Taking absolute values yields $|\Delta - \eta \delta_g| \le \max(\Delta,\, 2\eta L - \Delta) \le \max(\Delta,\, 2\eta L)$.

For 1-pass SGD on neighboring $S_i, S'_i$ of size $n_i$ differing at index $j$, we have $x_t = x'_t$ for $t < j$, $|x_j - x'_j| \le 2\eta_i L$, and by induction $|x_t - x'_t| \le \max(|x_{t-1} - x'_{t-1}|, 2\eta_i L) = 2\eta_i L$ for all $t > j$. Hence $\bar{w}_i = \frac{1}{n_i}\sum_{t=1}^{n_i} x_t$ has $\ell_2$-sensitivity $\le 2\eta_i L$. Because the standard 1-pass SGD regret bound $\mathbb{E}[F(\bar{w}_i) - F(u)] \le \frac{\mathbb{E}[\|w_{i-1} - u\|^2]}{2\eta_i n_i} + \frac{\eta_i L^2}{2}$ requires no smoothness, FKT20 Phased SGD achieves optimal excess risk in $\sum_{i=1}^{\lfloor \log_2 n \rfloor} \lfloor n/2^i \rfloor \le n$ queries. $\square$

**Part 2 ($d = 2$):** Set $\epsilon' := \epsilon / 2 \in (0, 1/8]$ and choose $\tau := \frac{\epsilon'}{4 T^{3/2}}$. Set $f_1(w) = -L w_1$ and $f'_1(w) = +L w_1$ (both linear, hence convex and $L$-Lipschitz). From $x_0 = x'_0 = 0$, step 1 gives $x_1 = (\eta L, 0)$, $x'_1 = (-\eta L, 0)$, midpoint $c_1 := \frac{1}{2}(x_1 + x'_1) = 0$, and $v_1 := x_1 - x'_1 = (2\eta L, 0)$. Inductively at step $t \ge 1$, assuming $x_t + x'_t = 0$ and $v_t = x_t - x'_t \ne 0$:
1. Choose a unit vector $w_t \perp v_t$ such that $\langle -w_t, e_1\rangle \ge 0$ (possible since $\pm w_t$ are both orthogonal to $v_t$).
2. Define the unit vector $u_t := \frac{w_t + \tau \hat{v}_t}{\sqrt{1 + \tau^2}}$ ($\hat{v}_t := v_t / \|v_t\|_2$) and the convex $L$-Lipschitz loss $f_{t+1}(w) := L|\langle u_t, w\rangle|$.
3. Since $x_t = +\frac{1}{2}v_t$ and $x'_t = -\frac{1}{2}v_t$,
   $$\langle u_t, x_t\rangle = +\frac{\tau \|v_t\|_2}{2\sqrt{1+\tau^2}} > 0, \qquad \langle u_t, x'_t\rangle = -\frac{\tau \|v_t\|_2}{2\sqrt{1+\tau^2}} < 0,$$
   so $f_{t+1}$ is differentiable at both $x_t$ and $x'_t$ with $\nabla f_{t+1}(x_t) = +L u_t$ and $\nabla f_{t+1}(x'_t) = -L u_t$.
4. Thus $x_{t+1} + x'_{t+1} = 0$ is preserved, and $v_{t+1} = v_t - 2\eta L u_t$, giving
   $$\|v_{t+1}\|_2^2 = \|v_t\|_2^2 - \frac{4\eta L \tau \|v_t\|_2}{\sqrt{1+\tau^2}} + 4\eta^2 L^2.$$
   Inductively $\|v_t\|_2 \le 2\eta L\sqrt{t}$, so $\|x_t\|_2 = \|x'_t\|_2 = \frac{1}{2}\|v_t\|_2 \le \eta L \sqrt{T} \le R/4 < R/2$ and projection onto $B(0, R/2)$ never activates. Summing the negative term gives
   $$\|v_t\|_2^2 \ge 4\eta^2 L^2 t - 8\eta^2 L^2 \tau \sum_{s=1}^{t-1}\sqrt{s} \ge 4\eta^2 L^2 t\!\left(1 - 2\tau\sqrt{t}\right) \ge (1 - \epsilon')^2 \cdot 4\eta^2 L^2 t$$
   for all $1 \le t \le T$ (since $2\tau\sqrt{t} \le \frac{\epsilon'}{2T} \le \epsilon'$), proving $\|v_T\|_2 \ge (1 - \epsilon) 2\eta L\sqrt{T}$.
5. **Exact finite-$T$ angle & averaged-iterate bound:** Let $\theta_t \in (-\pi/2, \pi/2)$ be the signed angle of $v_t$ from $+e_1$ (with $\theta_1 = 0$). Decomposing $v_{t+1}$ in the orthonormal basis $(\hat{v}_t, -w_t)$ gives
   $$v_{t+1} = \underbrace{\left(\|v_t\|_2 - \frac{2\eta L\tau}{\sqrt{1+\tau^2}}\right)}_{a_t > 0}\hat{v}_t + \underbrace{\frac{2\eta L}{\sqrt{1+\tau^2}}}_{b_t > 0}(-w_t).$$
   Since $\langle -w_t, e_1\rangle \ge 0$, each step rotates $v_t$ toward $+e_1$ by angle $\phi_t = \arctan(b_t / a_t)$, so $|\theta_{t+1}| = \big||\theta_t| - \phi_t\big|$ when $\theta_t \ne 0$ (and $|\theta_{t+1}| = \phi_t$ when $\theta_t = 0$). Using $(1 - \epsilon') 2\eta L \sqrt{t} \le \|v_t\|_2 \le 2\eta L\sqrt{t}$ and $\tau \le \frac{\epsilon'}{4 T^{3/2}}$:
   $$\frac{1}{\sqrt{1+\tau^2}\sqrt{t}} \le \frac{b_t}{a_t} = \frac{2\eta L}{\sqrt{1+\tau^2}\|v_t\|_2 - 2\eta L\tau} \le \frac{1}{(1 - 2\epsilon')\sqrt{t}}.$$
   We claim by induction that $|\theta_t| \le \arctan\!\left(\frac{1}{(1 - 2\epsilon')\sqrt{t-1}}\right)$ for all $t \ge 2$. Base case $t = 2$: $|\theta_2| = \phi_1 \le \arctan\!\left(\frac{1}{(1-2\epsilon')\sqrt{1}}\right)$. Inductive step ($t \ge 2 \to t+1$): since $\epsilon' \le 1/8$, we verify $\arctan\!\left(\frac{1}{(1-2\epsilon')\sqrt{t-1}}\right) \le 2\arctan\!\left(\frac{1}{\sqrt{1+\tau^2}\sqrt{t}}\right) \le 2\phi_t$ (as $\frac{1}{2(1-2\epsilon')\sqrt{t-1}} \le \frac{2}{3\sqrt{t-1}} \le \frac{1}{\sqrt{1+\tau^2}\sqrt{t}}$ for all $t \ge 2$, and $\arctan$ is concave on $[0, \infty)$). Hence
   $$|\theta_{t+1}| = \big||\theta_t| - \phi_t\big| \le \max\!\left\{\arctan\!\left(\frac{1}{(1-2\epsilon')\sqrt{t-1}}\right) - \phi_t,\; \phi_t\right\} \le \max\{\phi_t, \phi_t\} \le \arctan\!\left(\frac{1}{(1-2\epsilon')\sqrt{t}}\right).$$
   Therefore, for every $t \ge 2$,
   $$\cos\theta_t \ge \frac{(1-2\epsilon')\sqrt{t-1}}{\sqrt{(1-2\epsilon')^2(t-1) + 1}} \ge (1 - 2\epsilon')\sqrt{\frac{t-1}{t}},$$
   and hence $\langle v_t, e_1\rangle = \|v_t\|_2 \cos\theta_t \ge (1 - \epsilon')(1 - 2\epsilon') 2\eta L \sqrt{t-1}$ (while $\langle v_1, e_1\rangle = 2\eta L$). Using $\sum_{k=1}^{T-1}\sqrt{k} \ge \int_0^{T-1}\sqrt{x}\,dx = \frac{2}{3}(T-1)^{3/2}$ and $(1-\epsilon')(1-2\epsilon') \ge 1 - 3\epsilon'$ (rescale $\epsilon' := \epsilon/3$):
   $$\left\|\frac{1}{T}\sum_{t=1}^T v_t\right\|_2 \ge \frac{1}{T}\sum_{t=1}^T \langle v_t, e_1\rangle \ge (1 - \epsilon)\cdot \frac{2\eta L}{T}\!\left(1 + \frac{2}{3}(T-1)^{3/2}\right).$$
   Finally, $(T-1)^{3/2} = T^{3/2}(1 - 1/T)^{3/2} \ge T^{3/2}(1 - \frac{3}{2T})$ by Bernoulli's inequality for all $T \ge 1$, completing the proof. $\square$

---

## 3. Eliminating the RDP Small-$\varepsilon$ Floor: Lemma 1 & Master Formula

It is well known since **Bassily–Smith–Thakurta (FOCS 2014, Theorem 2.1)** that combining the classical $(\varepsilon_0 \le 1, \delta_0)$-DP Gaussian mechanism with subsampling amplification and strong composition avoids any $1/\sqrt{\varepsilon}$ noise floor in the small-subsampling regime. In the non-smooth DP-SCO literature, however, later works using pure Rényi-DP accounting (e.g., KLL21 Lemma 4.4 requiring $\varepsilon \le c_1 B^2 T / N^2$, and Carmon et al. 2023 setting $\beta = \tilde{\Theta}(\varepsilon)$) incurred artificial $\varepsilon$-dependent penalties that are **artifacts of RDP order caps**, not intrinsic privacy barriers. Lemma 1 makes both accounting bounds completely explicit with derived constants and full proofs (note that between the $\sqrt{\ln(n/\delta)}$ upper floor in Part 1 and the $1/\sqrt{\ln(2/q)}$ lower floor in Proposition 4 there remains a $\ln(n/\delta)$ gap, which is absorbed in $\tilde{O}$).

### Lemma 1 (Subsampled Gaussian Accounting: BST14/BBG18+DRV10 vs. Pure RDP)
Consider a $T$-step adaptive mechanism ($T \ge 1$) where each step $t \in [T]$ forms a Poisson-$q$-subsampled minibatch $B_t \subseteq S$ ($q \in (0, 1/2]$), computes a sum with per-element $\ell_2$-norm $\le L$, divides by $B = qn$, and adds Gaussian noise $\mathcal{N}(0, (\frac{2L}{B}\sigma_{\mathrm{rel}})^2 I_d)$. Fix $\varepsilon \in (0, 1]$ and $\delta \in (0, 1/2)$.
1. **(BST14 / BBG18 + DRV10 — Zero $1/\varepsilon$ Floor):** Under replacement adjacency, the $T$-step mechanism is $(\varepsilon, \delta)$-DP whenever
   $$\sigma_{\mathrm{rel}} \ge \max\!\left\{\sqrt{\ln\!\left(\frac{8 \max(1, Tq)}{\delta}\right)},\;\; \frac{8 q \sqrt{T \ln(2/\delta) \ln(8 \max(1, Tq) / \delta)}}{\varepsilon}\right\}.$$
2. **(Pure RDP — Exact $\sqrt{\ln(1/\delta)}$ Composition Factor, $\varepsilon^{-1/2}$ Floor):** Under replacement adjacency, the $T$-step mechanism is $(\varepsilon, \delta)$-DP whenever
   $$\sigma_{\mathrm{rel}} \ge \max\!\left\{2,\;\; 8\sqrt{\frac{\ln(1/\delta)}{\varepsilon \ln(1/q)}},\;\; 26\,\frac{q \sqrt{T \ln(1/\delta)}}{\varepsilon}\right\}.$$
   *(This holds unconditionally for all $q \in (0, 1/2]$, $\varepsilon \in (0, 1]$, $\delta \in (0, 1/2)$, $T \ge 1$, including the regime $\frac{\ln(1/\delta)}{\varepsilon} \gg \frac{1}{q}$ outside the direct hypothesis range of Mironov–Talwar–Zhang 2019, Theorem 11.)*

#### Proof of Lemma 1
**Part 1 (BST14 / BBG18 + DRV10):** Write replacement adjacency $S \to S_0 := S \setminus \{z_1\} \to S'$ as two add/remove steps. For one add/remove step on the non-subsampled Gaussian mechanism with sensitivity $L/B$ and noise std $\frac{2L}{B}\sigma_{\mathrm{rel}}$, the signal-to-noise ratio is $\frac{1}{2\sigma_{\mathrm{rel}}}$. By Dwork–Roth (2014, Theorem A.1), for any $\varepsilon_0 \in (0, 1]$ and $\delta_0 \in (0, 1)$, it is $(\varepsilon_0, \delta_0)$-DP under add/remove whenever
$$\sigma_{\mathrm{rel}} \ge \frac{\sqrt{2\ln(1.25/\delta_0)}}{2\varepsilon_0}.$$
Apply Poisson subsampling at rate $q \in (0, 1/2]$ (BBG18, Theorem 8): let $\mu = (1-q)P + qQ$ and $\mu_0 = P$ where $Q \le e^{\varepsilon_0} P + \delta_0$ and $P \le e^{\varepsilon_0} Q + \delta_0$. For any measurable set $A$:
- Forward: $\mu(A) - (1 + q(e^{\varepsilon_0}-1)) P(A) = q(Q(A) - e^{\varepsilon_0} P(A)) \le q\delta_0$.
- Reverse: $Q(A) \ge e^{-\varepsilon_0}(P(A) - \delta_0)$ implies $\mu(A) \ge (1 - q(1 - e^{-\varepsilon_0}))P(A) - q e^{-\varepsilon_0}\delta_0$. Because $(1 + q(e^{\varepsilon_0}-1))(1 - q(1 - e^{-\varepsilon_0})) = 1 + q(1-q)(e^{\varepsilon_0}-1)(1-e^{-\varepsilon_0}) \ge 1$ and $\frac{e^{-\varepsilon_0}}{1 - q(1 - e^{-\varepsilon_0})} = \frac{1}{1 + (1-q)(e^{\varepsilon_0}-1)} \le 1$, we obtain $P(A) \le (1 + q(e^{\varepsilon_0}-1))\mu(A) + q\delta_0$.

Hence one add/remove step is $(\varepsilon_1, \delta_1)$-DP with $\varepsilon_1 = \ln(1 + q(e^{\varepsilon_0}-1)) \le 2q\varepsilon_0$ (using $e^{\varepsilon_0} - 1 \le (e-1)\varepsilon_0 < 2\varepsilon_0$ for $\varepsilon_0 \in (0, 1]$) and $\delta_1 = q\delta_0$. By 2-step group privacy ($S \to S_0 \to S'$), one replacement step is $(\tilde{\varepsilon}, \tilde{\delta})$-DP with
$$\tilde{\varepsilon} = 2\varepsilon_1 \le 4 q \varepsilon_0, \qquad \tilde{\delta} = (1 + e^{\varepsilon_1}) q\delta_0 \le 3 q \delta_0$$
(since $e^{\varepsilon_1} = 1 + q(e^{\varepsilon_0}-1) \le 1 + \frac{e-1}{2} < 2$).

Set $\delta_0 := \frac{\delta}{6 \max(1, Tq)} < \frac{1}{12}$ (so $T\tilde{\delta} \le 3 T q \delta_0 \le \delta/2$ for all $T, q$, including $Tq \le \delta$) and
$$\varepsilon_0 := \min\!\left\{1,\; \frac{\varepsilon}{8 q \sqrt{2 T \ln(2/\delta)}}\right\} \in (0, 1].$$
Then $\tilde{\varepsilon} \le \frac{\varepsilon}{2\sqrt{2 T \ln(2/\delta)}} < \frac{1}{2\sqrt{2\ln 4}} < 0.31$, so $e^{\tilde{\varepsilon}} - 1 \le 1.2\tilde{\varepsilon}$. By Advanced Composition (Dwork–Rothblum–Vadhan 2010) over $T$ adaptive steps with failure budget $\delta' = \delta/2$, total failure probability is $\le T\tilde{\delta} + \delta/2 \le \delta$, and total privacy loss is
$$\varepsilon_{\mathrm{tot}} \le \tilde{\varepsilon}\sqrt{2 T \ln(2/\delta)} + T \tilde{\varepsilon}(e^{\tilde{\varepsilon}} - 1) \le \frac{\varepsilon}{2} + 1.2 \cdot \frac{\varepsilon^2}{8\ln(2/\delta)} \le \frac{\varepsilon}{2} + 0.11\varepsilon < \varepsilon.$$
Finally, substituting $\delta_0$ and $\varepsilon_0$ into $\frac{\sqrt{2\ln(1.25/\delta_0)}}{2\varepsilon_0}$ yields
$$\frac{\sqrt{2\ln(7.5 \max(1, Tq)/\delta)}}{2\varepsilon_0} = \max\!\left\{\frac{1}{\sqrt{2}}\sqrt{\ln\!\left(\frac{7.5\max(1, Tq)}{\delta}\right)},\;\; \frac{8 q \sqrt{T \ln(2/\delta) \ln(7.5\max(1, Tq)/\delta)}}{\varepsilon}\right\},$$
which is strictly upper-bounded by the stated expression in Part 1. $\square$

**Part 2 (Self-Contained Pure RDP Proof):** Let $s := 2\sigma_{\mathrm{rel}}$ be the noise std relative to add/remove sensitivity $L/B$. For any integer $\lambda \ge 2$ and $q \in (0, 1/2]$, we first prove that whenever $s \ge \max\!\left\{4,\; \sqrt{\frac{24\lambda}{\ln(1/q)}}\right\}$, the single-step add/remove Rényi divergence satisfies
$$D_\lambda(\mu \| P) \le 42\,\frac{\lambda q^2}{s^2},$$
where $P = \mathcal{N}(0, s^2)$, $Q = \mathcal{N}(1, s^2)$, and $\mu = (1-q)P + qQ$ (and by Mironov–Talwar–Zhang 2019, Theorem 5, $D_\lambda(P \| \mu) \le D_\lambda(\mu \| P)$).

Write $\exp((\lambda - 1)D_\lambda(\mu \| P)) = \mathbb{E}_{Z \sim \mathcal{N}(0, 1)}\!\left[(1 + q Y)^\lambda\right]$ where $Y := e^{Z/s - 1/(2s^2)} - 1$ satisfies $\mathbb{E}[Y] = 0$. Note that for all $x \in [1, \ln(1/q)]$ (when $q \le e^{-1}$), the function $x \mapsto e^x / x^2$ is convex on $(0, \infty)$, so its maximum on $[1, \ln(1/q)]$ occurs at an endpoint:
$$\frac{q e^x}{x^2} \le \max\!\left\{e q,\; \frac{1}{\ln^2(1/q)}\right\} \le \frac{1}{\ln 2 \cdot \ln(1/q)} < \frac{1.45}{\ln(1/q)} \qquad (\text{using } q\ln(1/q) \le e^{-1}).$$
Hence, since $s^2 \ge \frac{24\lambda}{\ln(1/q)}$, for every $z \in [s, s\ln(1/q)]$ we have $\lambda q e^{z/s} \le \frac{1.45\lambda}{s^2 \ln(1/q)} z^2 \le \frac{1}{16} z^2$. Also, for all $u \le 1$, $e^u - 1 \le u + u^2$ and $|e^u - 1| \le e|u|$, and $\frac{\lambda q}{s^2} \le \frac{q\ln(1/q)}{24} \le \frac{1}{24e} < \frac{1}{64}$. Let $Z_1 := \min(s, s\ln(1/q))$ and split into two cases:

- **Case 1 ($\frac{\lambda q}{s} \le 1$):** Using $\mathbb{E}[Y] = 0$, write $\mathbb{E}[(1 + q Y)^\lambda] = 1 + \mathbb{E}[R_\lambda(q Y)]$, where for all $v \ge -1$,
  $$0 \le R_\lambda(v) := (1 + v)^\lambda - 1 - \lambda v = \lambda(\lambda - 1)\int_0^v (v - t)(1 + t)^{\lambda - 2}\,dt \le \frac{\lambda(\lambda - 1)}{2} v^2 \max\!\left\{1,\; (1 + v)^{\lambda - 2}\right\}.$$
  Bound $\mathbb{E}[R_\lambda(q Y)]$ on three regions of $Z$:
  1. *$Z \le Z_1$:* Here $u = \frac{Z}{s} - \frac{1}{2s^2} \le 1$, so $Y^2 \le \frac{e^2}{s^2}(|Z| + \frac{1}{8})^2$. If $Y \le 0$ then $\max(1, (1+qY)^{\lambda-2}) = 1$; if $Y > 0$ then $(1+qY)^{\lambda-2} \le e^{\lambda q(u + u^2)} \le e^{\frac{\lambda q}{s}Z + \frac{2\lambda q}{s^2}Z^2} \le e^{|Z| + Z^2/32}$ (using $\frac{\lambda q}{2s^4} \le \frac{\lambda q}{2s^2}$). Integrating numerically, $\frac{e^2}{2}\mathbb{E}[(|Z|+\frac{1}{8})^2 e^{|Z| + Z^2/32}] < 31.7$, giving $\le 31.7\frac{\lambda(\lambda-1)q^2}{s^2}$.
  2. *$Z_1 < Z \le s\ln(1/q)$* (empty if $q > e^{-1}$): Here $Z > s \ge 4$, so $Y^2 \le e^{2Z/s} \le e^{2Z^2/s^2} \le e^{Z^2/8}$ and $(1+qY)^{\lambda-2} \le e^{\lambda q e^{Z/s}} \le e^{Z^2/16}$. Thus $\frac{1}{2}\mathbb{E}[Y^2(1+qY)^{\lambda-2}\mathbf{1}_{Z_1 < Z \le s\ln(1/q)}] \le \frac{1}{2}\mathbb{E}[e^{3Z^2/16}\mathbf{1}_{Z>s}] \le \frac{1}{2}e^{-5s^2/16} \le \frac{1.6}{s^2}$, contributing $\le 1.6\frac{\lambda(\lambda-1)q^2}{s^2}$.
  3. *$Z > s\ln(1/q)$:* Here $q e^{Z/s} > 1$, so $1 + q Y \le 2 q e^{Z/s}$ and $q^2 Y^2(1+qY)^{\lambda-2} \le 2^{\lambda-2} q^\lambda e^{\lambda Z/s}$. Since $\frac{\lambda}{s} \le \frac{1}{24}s\ln(1/q)$,
     $$\mathbb{E}\!\left[e^{\lambda Z/s}\mathbf{1}_{Z > s\ln(1/q)}\right] = e^{\lambda^2/(2s^2)}\Pr\!\left[Z > s\ln(1/q) - \frac{\lambda}{s}\right] \le \exp\!\left(\frac{\lambda}{48}\ln(1/q) - \frac{529}{1152} s^2\ln^2(1/q)\right).$$
     Splitting $\frac{529}{1152} > \frac{1}{3} + \frac{1}{8}$ gives $2^{\lambda-2}q^\lambda \exp(\frac{\lambda}{48}\ln(1/q) - 8\lambda\ln(1/q)) \le q^{7\lambda} \le q^2$ (as $q \le 1/2, \lambda \ge 2$) and $\exp(-s^2\ln^2(1/q)/8) \le \frac{8}{(\ln 2)^2 s^2} < \frac{17}{s^2}$, contributing $\le 8.5\frac{\lambda(\lambda-1)q^2}{s^2}$.

  Summing the three regions yields $\mathbb{E}[(1+qY)^\lambda] \le 1 + 41.8\frac{\lambda(\lambda-1)q^2}{s^2}$, so $D_\lambda(\mu\|P) \le 42\frac{\lambda q^2}{s^2}$.

- **Case 2 ($\frac{\lambda q}{s} > 1$):** Bound $\mathbb{E}[(1+qY)^\lambda]$ directly:
  1. *$Z \le Z_1$:* $(1+qY)^\lambda \le e^{\lambda q(u+u^2)} \le e^{\frac{\lambda q}{s}Z + \frac{Z^2}{32}}$, whose Gaussian expectation is $\sqrt{\frac{16}{15}}\exp\!\left(\frac{8}{15}\frac{\lambda^2 q^2}{s^2}\right) \le 2\exp\!\left(\frac{16}{15}\frac{\lambda(\lambda-1)q^2}{s^2}\right)$ (since $\lambda^2 \le 2\lambda(\lambda-1)$).
  2. *$Z_1 < Z \le s\ln(1/q)$:* $\mathbb{E}[e^{Z^2/16}\mathbf{1}_{Z>s}] \le 2 e^{-7s^2/16} < 1$.
  3. *$Z > s\ln(1/q)$:* $\mathbb{E}[(2q e^{Z/s})^\lambda \mathbf{1}_{Z > s\ln(1/q)}] \le q^{7\lambda} < 1$.

  Since $\frac{\lambda(\lambda-1)q^2}{s^2} \ge \frac{1}{2}\frac{\lambda^2 q^2}{s^2} > \frac{1}{2}$, we get $\mathbb{E}[(1+qY)^\lambda] \le 4\exp\!\left(\frac{16}{15}\frac{\lambda(\lambda-1)q^2}{s^2}\right) \le \exp\!\left(4\frac{\lambda(\lambda-1)q^2}{s^2}\right)$, so $D_\lambda(\mu\|P) \le 4\frac{\lambda q^2}{s^2} \le 42\frac{\lambda q^2}{s^2}$.

Finally, lift to replacement adjacency via 2-step RDP group privacy (Mironov 2017, Prop. 2; by Hölder's inequality, for any integer $\alpha \ge 2$, $D_\alpha(P \| R) \le \frac{2\alpha-1}{2(\alpha-1)} D_{2\alpha}(P \| Q) + D_{2\alpha-1}(Q \| R) \le \frac{5}{2}\max\{D_{2\alpha}(P\|Q), D_{2\alpha}(Q\|R)\}$). Setting $\lambda = 2\alpha$ and $s = 2\sigma_{\mathrm{rel}}$ gives per-step replacement RDP
$$D_\alpha^{\mathrm{repl}} \le \frac{5}{2} \cdot 42 \cdot \frac{(2\alpha) q^2}{4\sigma_{\mathrm{rel}}^2} = 52.5\,\frac{\alpha q^2}{\sigma_{\mathrm{rel}}^2}$$
whenever $2\sigma_{\mathrm{rel}} \ge \max\{4, \sqrt{\frac{48\alpha}{\ln(1/q)}}\}$. Choose $\alpha := \left\lceil 1 + \frac{2\ln(1/\delta)}{\varepsilon}\right\rceil \ge 2$; since $\delta < 1/2$ and $\varepsilon \le 1$, $\alpha \le 2 + \frac{2\ln(1/\delta)}{\varepsilon} \le \frac{5\ln(1/\delta)}{\varepsilon}$ and $\frac{\ln(1/\delta)}{\alpha - 1} \le \frac{\varepsilon}{2}$. The condition on $\sigma_{\mathrm{rel}}$ holds whenever $\sigma_{\mathrm{rel}} \ge \max\!\left\{2,\; 8\sqrt{\frac{\ln(1/\delta)}{\varepsilon\ln(1/q)}}\right\}$ (since $\sqrt{12 \cdot 5} < 8$), and over $T$ adaptive steps RDP composition gives $T \cdot 52.5 \frac{\alpha q^2}{\sigma_{\mathrm{rel}}^2} \le \frac{\varepsilon}{2}$ whenever $\sigma_{\mathrm{rel}} \ge 26\frac{q\sqrt{T\ln(1/\delta)}}{\varepsilon}$ (since $\sqrt{2 \cdot 52.5 \cdot 5} = \sqrt{525} < 23 < 26$). Converting $(\alpha, \varepsilon/2)$-RDP to $(\varepsilon, \delta)$-DP finishes the proof. $\square$

### The Unified Master Parallel-to-Private Query Template
For any uniform-batch inner DP-ERM solver inside Iterative Localization achieving excess empirical risk $\Delta = \frac{L^2\alpha^2}{\lambda}$ in $T = T(\alpha, d)$ rounds with per-round gradient variance requirement $\frac{\sigma_{\mathrm{tot}}^2}{T} \lesssim \alpha^2 L^2$, plugging $\sigma_{\mathrm{tot}}^2 = L^2(\frac{1}{B} + \frac{4d\sigma_{\mathrm{rel}}^2}{B^2})$ with $\sigma_{\mathrm{rel}} = \Theta(\sigma_{\mathrm{floor}} + \frac{B\sqrt{T\ln(1/\delta)}}{\varepsilon n})$ yields $B \gtrsim \max(\frac{1}{\alpha^2 T}, \frac{\sigma_{\mathrm{floor}}\sqrt{d}}{\alpha\sqrt{T}})$ and total queries
$$Q = B T = \tilde{O}\!\left(\frac{1}{\alpha^2} + \frac{\sigma_{\mathrm{floor}}\sqrt{d}}{\alpha}\sqrt{T(\alpha, d)}\right).$$

---

## 4. Theorem 1: Elementary Private-Proxy-Oracle Phased DP-AC-SA + Uniform Ball Smoothing

Following the algorithmic template of **Kulkarni–Lee–Liu (NeurIPS 2021)**—uniform ball smoothing, composite strongly convex AC-SA, and iterative localization—but replacing KLL21's RDP constraint ($\varepsilon \le c_1 B^2 T / N^2$) with Lemma 1 gives a self-contained **private-proxy-oracle** algorithm that strictly beats KLL21 for all $d < n$ and improves the best previously known private-proxy-oracle rate listed in Menart–Nikolov (2025/2026) across the entire low-to-moderate-dimensional regime.

### Algorithm: Phased DP-AC-SA with Uniform Ball Smoothing
**Domain convention:** Either $f(\cdot; z)$ is defined, convex, and $L$-Lipschitz on $\mathcal{W} + B(0, r_1)$ (standard in KLL21 and Carmon et al. 2023), OR $\mathcal{W}$ contains a Euclidean ball $B(w_{\mathrm{in}}, r_0)$ of inradius $r_0 = \Omega(R)$ (e.g., $\mathcal{W} = B(0, R/2)$), in which case we replace $\mathcal{W}$ by $\mathcal{W}' = (1 - \frac{r_1}{r_0})\mathcal{W} + \frac{r_1}{r_0} w_{\mathrm{in}}$ (losing at most $O(\alpha_1 R L)$ in optimal value while ensuring $w + u \in \mathcal{W}$ deterministically for all $w \in \mathcal{W}', \|u\|_2 \le r_1$).

1. Partition $S$ into disjoint slices $S_1, \dots, S_k$ of sizes $n_i = \lfloor n / 2^i \rfloor$, $k = \lfloor \log_2 n \rfloor$. Initialize $w_0 \in \mathcal{W}'$.
2. Define $\alpha_i := \frac{1}{\sqrt{n_i}} + \frac{\sqrt{d}\ln(n/\delta)}{\varepsilon n_i}$ under Lemma 1(1) (or $\frac{1}{\sqrt{n_i}} + \frac{\sqrt{d\ln(1/\delta)}}{\varepsilon n_i}$ under Lemma 1(2) pure RDP), $\lambda_1 := \frac{L}{R}\alpha_1$, and $\lambda_i := \lambda_1 \cdot 8^{i-1}$.
3. **For** $i = 1, \dots, k$:
   - **Early stopping:** If $\alpha_i \ge 1$ or $n_i < 2$, **return** $w_{i-1}$.
   - Set $\Delta_i := \frac{L^2\alpha_i^2}{\lambda_i}$, smoothing radius $r_i := \frac{\Delta_i}{4L} = \frac{L\alpha_i^2}{4\lambda_i}$, smoothness $\beta_i := \frac{L\sqrt{d}}{r_i} = \frac{4\lambda_i\sqrt{d}}{\alpha_i^2}$, condition number $\kappa_i := \frac{\beta_i}{\lambda_i} = \frac{4\sqrt{d}}{\alpha_i^2}$, and $T_i := \lceil C_0\sqrt{\kappa_i}\ln(nd/\alpha_i)\rceil = \tilde{\Theta}(d^{1/4}/\alpha_i)$.
   - Compute target batch size
     $$B_i^{\mathrm{raw}} := \left\lceil C_3 \max\!\left\{1,\; \frac{1}{\alpha_i^2 T_i},\; \frac{\sigma_{\mathrm{floor}, i}\sqrt{d}}{\alpha_i\sqrt{T_i}}\right\}\right\rceil,$$
     where $\sigma_{\mathrm{floor}, i} = \sqrt{\ln(8 n / \delta)}$ (Lemma 1(1)) or $\max(2, 8\sqrt{\frac{\ln(1/\delta)}{\varepsilon\ln(2)}})$ (Lemma 1(2)).
   - **Subsampling vs. Full-Batch Switch:**
     - If $B_i^{\mathrm{raw}} \le n_i / 2$: set $B_i = B_i^{\mathrm{raw}}$, $q_i = B_i / n_i \le 1/2$, calibrate $\sigma_{\mathrm{rel}, i}$ via Lemma 1, and form Poisson-$q_i$ minibatches $B_t \subseteq S_i$.
     - If $B_i^{\mathrm{raw}} > n_i / 2$: set $B_i = n_i$ (deterministic full batch $B_t = S_i$), and calibrate $\sigma_{\mathrm{rel}, i} := \frac{2\sqrt{T_i \ln(2/\delta)}}{\varepsilon}$ (standard $T_i$-step Gaussian RDP composition).
   - Set $\sigma_{\mathrm{grad}, i} := \frac{2L}{B_i}\sigma_{\mathrm{rel}, i}$ and run $T_i$ iterations of **Composite Strongly Convex Multi-Stage AC-SA** (Ghadimi–Lan 2012, Prop. 7; 2013) initialized at $w_{i-1}$ on
     $$\hat{F}_{i, r_i}(w) := \frac{1}{n_i}\sum_{z \in S_i}\mathbb{E}_{u \sim \operatorname{Unif}(B(0, r_i))}[f(w + u; z)] + \frac{\lambda_i}{2}\|w - w_{i-1}\|_2^2 + \mathbb{I}_{\mathcal{W}'}(w),$$
     using stochastic gradient $\tilde{g}_t := \frac{1}{B_i}\sum_{j \in B_t} g_{t,j} + \xi_t$ ($u_{t,j} \stackrel{\text{i.i.d.}}{\sim} \operatorname{Unif}(B(0, r_i))$, $g_{t,j} \in \partial f(y_t + u_{t,j}; z_j)$, $\xi_t \sim \mathcal{N}(0, \sigma_{\mathrm{grad}, i}^2 I_d)$). Set $w_i$ to its output.
4. **Return** $w_k$.

### Theorem 1 (Guarantees of Phased DP-AC-SA + Uniform Ball Smoothing)
The Phased DP-AC-SA algorithm operates strictly in the **private-proxy-oracle** model, satisfies $(\varepsilon, \delta)$-DP under replacement adjacency, and achieves:
1. **(Exact Minimax Risk in Statistical Regime, Lemma 1(1)):** For all $d \le \frac{\varepsilon^2 n}{C \ln(n/\delta)\ln(2/\delta)}$,
   $$\mathbb{E}[F(w_{\mathrm{out}}) - F(w^*)] = O\!\left(\frac{RL}{\sqrt{n}}\right), \qquad \mathbb{E}[Q] = \tilde{O}\!\left(n + n^{3/4} d^{5/8}\right).$$
   In particular, for all $d \le c\, n^{2/5} / \operatorname{polylog}(n/\delta)$ (and $d \le \frac{\varepsilon^2 n}{C\ln(n/\delta)\ln(2/\delta)}$), the algorithm runs in **near-linear time $\tilde{O}(n)$**.
2. **(All Regimes, Lemma 1(1)):** For all $d, n, \varepsilon$,
   $$\mathbb{E}[F(w_{\mathrm{out}}) - F(w^*)] = O\!\left(RL\left(\frac{1}{\sqrt{n}} + \frac{\sqrt{d}\ln(n/\delta)}{\varepsilon n}\right)\right),$$
   $$\mathbb{E}[Q] = \tilde{O}\!\left(\min\!\left(n,\, \frac{\varepsilon^2 n^2}{d}\right) + \min\!\left(n^{3/4} d^{5/8},\; \frac{\varepsilon^{3/2} n^{3/2}}{d^{1/8}}\right)\right).$$
3. **(Exact Minimax Risk Everywhere, Lemma 1(2) Pure RDP):** Switching $\sigma_{\mathrm{rel}, i}$ to Lemma 1(2) yields exact minimax risk $O\!\left(RL(\frac{1}{\sqrt{n}} + \frac{\sqrt{d\ln(1/\delta)}}{\varepsilon n})\right)$ with expected query complexity
   $$\mathbb{E}[Q] = \tilde{O}\!\left(\min\!\left(n,\, \frac{\varepsilon^2 n^2}{d}\right) + \min\!\left(\frac{n^{3/4} d^{5/8}}{\sqrt{\varepsilon}},\; \frac{\varepsilon n^{3/2}}{d^{1/8}}\right)\right).$$

**Exact Comparison with Prior Work:**
- **Vs. KLL21** ($\tilde{O}(\min(n^{5/4} d^{1/8}\sqrt{\varepsilon},\, \varepsilon n^{3/2}/d^{1/8}))$): Theorem 1 (Part 2) never exceeds KLL21 anywhere in $d \le \varepsilon^2 n^2$ and **strictly improves KLL21 for all $d < n$** (and for all $d \le \varepsilon^2 n^2$ whenever $\varepsilon \ll 1$), thereby improving the best known private-proxy-oracle upper bound $\min(\text{AFKT21}, \text{KLL21})$ of Menart–Nikolov (2025/2026) across all $d < n$.
- **Vs. Carmon et al. (FOCS 2023)** ($\tilde{O}(\min(n, \frac{\varepsilon^2 n^2}{d}) + \min(\frac{(nd)^{2/3}}{\varepsilon}, \varepsilon^{1/3} n^{4/3}))$): Theorem 1 (Part 2) outperforms Carmon et al. **uniformly over all $d \in [1, \varepsilon^2 n^2]$ whenever $\varepsilon \lesssim n^{-1/15}$** (worst case at $d = n^{2/5}$). For larger $\varepsilon$, Theorem 1 beats Carmon et al. pointwise whenever $d \in (\varepsilon^{3/2}\sqrt{n}, n^{2/5}]$, or $d \in (\varepsilon^{24} n^2, \varepsilon^2 n]$ (which includes the peak $d = \varepsilon^2 n$ iff $\varepsilon \ll n^{-1/22}$), or $d \in (\varepsilon^{28/3} n^{4/3}, \varepsilon^2 n^2]$.

#### Proof of Theorem 1
**Step 1 (Privacy):** The slices $S_1, \dots, S_k$ are pairwise disjoint. Conditioned on $w_{i-1}$, Phase $i$ accesses $S_i$ only via $T_i$ adaptive queries $\tilde{g}_1, \dots, \tilde{g}_{T_i}$. When $B_i^{\mathrm{raw}} \le n_i/2$, Lemma 1 guarantees $(\varepsilon, \delta)$-DP on $S_i$. When $B_i^{\mathrm{raw}} > n_i/2$ (full batch $B_i = n_i$), each step adds Gaussian noise with std $\frac{2L}{n_i}\sigma_{\mathrm{rel}, i}$ to a function of replacement $\ell_2$-sensitivity $\frac{2L}{n_i}$; over $T_i$ steps, RDP composition gives $D_\alpha = \frac{T_i \alpha}{2\sigma_{\mathrm{rel}, i}^2} \le \frac{\varepsilon}{2}$ at $\alpha = 1 + \frac{2\ln(1/\delta)}{\varepsilon}$ since $\sigma_{\mathrm{rel}, i} = \frac{2\sqrt{T_i\ln(2/\delta)}}{\varepsilon}$, yielding $(\varepsilon, \delta)$-DP. By parallel composition over disjoint slices and post-processing, the full algorithm is $(\varepsilon, \delta)$-DP.

**Step 2 (Smoothed Oracle Properties):** By Rademacher's theorem, $f(\cdot; z)$ is differentiable a.e.; since $u \sim \operatorname{Unif}(B(0, r_i))$ is absolutely continuous w.r.t. Lebesgue measure, $\mathbb{E}_u[\nabla f(y + u; z)] = \nabla f_{r_i}(y; z)$ everywhere. By Yousefian–Nedić–Shanbhag (2012) / Duchi–Bartlett–Wainwright (2012, Lemma E.2), $0 \le f_{r_i}(w; z) - f(w; z) \le L r_i = \Delta_i/4$ and $F_{S_i, r_i}$ is convex and $\beta_i$-smooth with $\beta_i = L\sqrt{d}/r_i$. In both subsampled and full-batch branches, $\mathbb{E}[\tilde{g}_t \mid y_t] = \nabla F_{S_i, r_i}(y_t)$ and
$$\sigma_{\mathrm{tot}, i}^2 := \mathbb{E}[\|\tilde{g}_t - \nabla F_{S_i, r_i}(y_t)\|_2^2 \mid y_t] \le L^2\!\left(\frac{1}{B_i} + \frac{4 d \sigma_{\mathrm{rel}, i}^2}{B_i^2}\right).$$

**Step 3 (Phase-$i$ Empirical Excess Risk):** By Ghadimi–Lan (2012, Prop. 7; 2013) on $\hat{F}_{i, r_i}$, after $T_i = \lceil C_0\sqrt{\kappa_i}\ln(nd/\alpha_i)\rceil$ iterations,
$$\mathbb{E}[\hat{F}_{i, r_i}(w_i) - \hat{F}_{i, r_i}(\hat{w}_{i, r_i}^*)] \le \beta_i R^2 \exp\!\left(-c \frac{T_i}{\sqrt{\kappa_i}}\right) + O\!\left(\frac{\sigma_{\mathrm{tot}, i}^2}{\lambda_i T_i}\right).$$
With $C_0$ sufficiently large, the first term is $\le \Delta_i/4$. For the variance term $\frac{\sigma_{\mathrm{tot}, i}^2}{\lambda_i T_i} = \frac{L^2}{\lambda_i}(\frac{1}{B_i T_i} + \frac{4d\sigma_{\mathrm{rel}, i}^2}{B_i^2 T_i})$:
- In the subsampled branch ($B_i = B_i^{\mathrm{raw}} \le n_i/2$), since $T_i q_i \le T_i \le \operatorname{poly}(n)$, Lemma 1(1) gives
  $$\frac{4d\sigma_{\mathrm{rel}, i}^2}{B_i^2 T_i} \lesssim \frac{d\ln(n/\delta)}{B_i^2 T_i} + \frac{d \ln(2/\delta)\ln(n/\delta)}{\varepsilon^2 n_i^2}.$$
  The first term is $\le \alpha_i^2/16$ by choice of $B_i^{\mathrm{raw}}$. The second term is $\le \frac{1}{16 n_i} \le \frac{\alpha_i^2}{16}$ throughout the statistical regime $d \le \frac{\varepsilon^2 n_i}{C\ln(n/\delta)\ln(2/\delta)}$ (requiring NO assumption that $\varepsilon_0 = 1$!), and is $\le \frac{\alpha_i^2}{16}$ globally since $\ln(2/\delta)\ln(n/\delta) \le \ln^2(n/\delta)$. (Under Lemma 1(2) pure RDP, the second term is $O(\frac{d\ln(1/\delta)}{\varepsilon^2 n_i^2}) \le \frac{\alpha_i^2}{16}$ directly.)
- In the full-batch branch ($B_i = n_i < 2 B_i^{\mathrm{raw}}$), $\frac{1}{n_i T_i} < \frac{2}{B_i^{\mathrm{raw}} T_i}$ and $\frac{4d\sigma_{\mathrm{rel}, i}^2}{n_i^2 T_i} = \frac{16 d\ln(2/\delta)}{\varepsilon^2 n_i^2} \le \frac{\alpha_i^2}{8}$ (with constant absorbed into $\alpha_i$).

Thus $\frac{\sigma_{\mathrm{tot}, i}^2}{\lambda_i T_i} \le \Delta_i/4$. Adding the two-sided smoothing error $2(\Delta_i/4) = \Delta_i/2$ gives $\mathbb{E}[\hat{F}_i(w_i) - \hat{F}_i(\hat{w}_i^*)] \le \Delta_i = \frac{L^2\alpha_i^2}{\lambda_i}$.

**Step 4 (Iterative Localization & Early Stopping):** Let $\hat{w}_i^* = \arg\min_{w\in\mathcal{W}'} \hat{F}_i(w)$, $u_1 = w^*$, $u_i = \hat{w}_{i-1}^*$ ($i \ge 2$). By uniform stability of $\lambda_i$-strongly convex ERM (Shalev-Shwartz et al. 2009), $\mathbb{E}[F(\hat{w}_i^*) - F(u_i)] \le \frac{\lambda_i}{2}\mathbb{E}[\|u_i - w_{i-1}\|_2^2] + \frac{2L^2}{\lambda_i n_i}$, and strong convexity gives $\mathbb{E}[\|w_i - \hat{w}_i^*\|_2^2] \le \frac{2\Delta_i}{\lambda_i}$. Stopping at phase $k^*$ (either $k$ or the first index with $\alpha_{k^*+1} \ge 1$) and telescoping:
$$\mathbb{E}[F(w_{k^*}) - F(w^*)] \le L\sqrt{\frac{2\Delta_{k^*}}{\lambda_{k^*}}} + \frac{\lambda_1 R^2}{2} + \frac{2L^2}{\lambda_1 n_1} + \sum_{i=2}^{k^*}\left(\frac{\lambda_i}{\lambda_{i-1}}\Delta_{i-1} + \frac{2L^2}{\lambda_i n_i}\right).$$
With $n_i = \lfloor n/2^i \rfloor$ and $\lambda_i = \lambda_1 \cdot 8^{i-1}$:
- $\frac{2L^2}{\lambda_i n_i} = \Theta(\frac{L^2}{\lambda_1 n_1} 4^{-(i-1)})$ decays geometrically;
- $\frac{\lambda_i}{\lambda_{i-1}}\Delta_{i-1} = 8\frac{L^2\alpha_{i-1}^2}{\lambda_{i-1}} = O(\frac{L^2}{\lambda_1}(4^{-(i-1)} n_1^{-1} + 2^{-(i-1)} \frac{d\ln^2(n/\delta)}{\varepsilon^2 n_1^2}))$ decays geometrically;
- Residual term: $L\sqrt{2\Delta_{k^*}/\lambda_{k^*}} = \frac{\sqrt{2} L^2\alpha_{k^*}}{\lambda_{k^*}}$. If $k^* = k$, $\lambda_{k^*} = \Omega(\lambda_1 n^3)$. If early stopping triggered at $\alpha_{k^*+1} \ge 1$, then $2^{k^*} = \Omega(1/\alpha_1)$, so $\lambda_{k^*} = \Omega(\lambda_1 / \alpha_1^3) = \Omega(\frac{L}{R}\alpha_1^{-2})$, giving $O(RL\alpha_1^2) \le O(RL\alpha_1)$.

Setting $\lambda_1 = \frac{L}{R}\alpha_1$ gives $\mathbb{E}[F(w_{k^*}) - F(w^*)] = O(RL\alpha_1)$.

**Step 5 (Query Complexity):** Since $B_i \le 2 B_i^{\mathrm{raw}}$ in both branches, Phase $i$ makes expected queries
$$\mathbb{E}[Q_i] = B_i T_i = \tilde{O}\!\left(\frac{1}{\alpha_i^2} + \frac{\sigma_{\mathrm{floor}, i}\, d^{5/8}}{\alpha_i^{3/2}}\right).$$
Since $\alpha_i \ge 2^{(i-1)/2}\alpha_1$, $\mathbb{E}[Q_i]$ decays geometrically as $2^{-3(i-1)/4}$, so $\sum_{i=1}^{k^*} \mathbb{E}[Q_i] = O(\mathbb{E}[Q_1])$. Substituting $\alpha_1$ yields Parts 1–3. $\square$

---

## 5. Theorem 2: Tightened ReSQue + Ball Acceleration (Complete Self-Contained Proof)

In **Carmon, Jambulapati, Jin, Lee, Liu, Sidford, and Tian (FOCS 2023, `arXiv:2301.00457`)**, ReSQue (importance-reweighted Gaussian convolution gradients) coupled with Ball Acceleration reduces the sequential oracle depth to $K = \tilde{\Theta}((\kappa\sqrt{d})^{2/3})$. In their DP-ERM Theorem 3 (`thm:DP-ERM`), however, Carmon et al. set the inner privacy parameter to $\beta = \tilde{\Theta}(\varepsilon)$ in order to keep $\alpha = \frac{4\ln(2/\delta)}{\varepsilon}$ inside the truncated-CDP subsampling amplification range $\alpha \le \frac{1}{C_{\mathrm{priv}}\beta^2\log^2(1/\delta)}$ of Bun–Dwork–Rothblum–Steinke (2018), incurring an extra **$1/\varepsilon$** factor on the second term of their query complexity.

Below we eliminate this $1/\varepsilon$ penalty completely via a **self-contained, gap-free proof** that:
1. Retains Carmon et al.'s **sampling with replacement** (preserving conditional unbiasedness of sequential ReSQue steps),
2. Converts Carmon et al. Lemma 5 directly into a **unified $(\varepsilon_{\mathrm{call}}, \delta_{\mathrm{call}})$-DP bound** covering both subsampled ($N \le n/60$) and multi-epoch ($N > n/60$) budgets with NO $\beta = O(\varepsilon)$ restriction,
3. Extends Carmon et al.'s **multilevel proximal estimator** (Algorithm 4) up to $2^{j_{\max}} = \Theta(K)$ levels—simultaneously repairing a top-level bias gap in Carmon et al. arXiv v2 Prop. 9 (where $\beta_{j_{\max}} N_{j_{\max}} = \Theta(\beta\sqrt{Tn})$ rather than $\Theta(\beta n)$), and
4. Uses **dataset-independent pre-sampling** of the geometric level schedule together with **heterogeneous advanced composition** (Kairouz–Oh–Viswanath 2015; Murtagh–Vadhan 2016).

*(Honest scope note: This is a privacy-accounting and multilevel-estimator tightening of Carmon et al., not a new optimization primitive. It inherits $\operatorname{polylog}(n/\delta)$ factors in the excess risk, and does NOT claim pure-RDP exact minimax risk without extra logs.)*

### Theorem 2 (Eliminating the $1/\varepsilon$ Penalty in ReSQue + Ball Acceleration)
In the non-smooth DP-SCO setting on $\mathcal{W} = B(0, R/2)$ (or under the domain extension convention of Problem 2 in Carmon et al. 2023), for any $\varepsilon \in (0, 1]$ and $\delta \in (0, 1/6)$, there exists an $(\varepsilon, \delta)$-DP algorithm achieving excess population risk
$$\mathbb{E}[F(w_{\mathrm{out}}) - F(w^*)] = O\!\left(RL\left(\frac{1}{\sqrt{n}} + \frac{\sqrt{d}\ln^{4.5}(n/\delta)}{\varepsilon n}\right)\right)$$
using a **deterministic worst-case** number of subgradient queries
$$Q = \tilde{O}\!\left(\min\!\left(n,\, \frac{\varepsilon^2 n^2}{d}\right) + \min\!\left((nd)^{2/3},\; \varepsilon^{4/3} n^{4/3}\right)\right).$$
In particular, this **shaves a full $1/\varepsilon$ factor off the second term** of Carmon et al. (FOCS 2023) and expands the **near-linear-time $\tilde{O}(n)$ regime** from $d \lesssim \sqrt{n}\varepsilon^{3/2}$ to $d \lesssim \min\!\left(\sqrt{n},\, \varepsilon^2 n / \operatorname{polylog}(n/\delta)\right)$.

*(Combined high-dimensional bound: Whenever $d > \varepsilon^{4/3} n^{4/3}$, switching to the $\varepsilon$-free Phased Mini-Batch DP-SGD algorithm of **Menart–Nikolov (2025/2026, Theorem 2)**—whose query complexity $\tilde{O}(\min(n\sqrt{d}, \varepsilon^2 n^2/\sqrt{d}))$ also admits a self-contained proof up to polylogs via our Lemma 1(1)—yields combined complexity $\tilde{O}\!\left(\min(n, \frac{\varepsilon^2 n^2}{d}) + \min((nd)^{2/3}, \varepsilon^{4/3} n^{4/3}, \frac{\varepsilon^2 n^2}{\sqrt{d}})\right)$, which Menart–Nikolov already proved matches their private-proxy-oracle lower bound for $d \gtrsim \varepsilon^{4/3} n^{4/3}$.)*

---

#### Complete Proof of Theorem 2

##### Step 1: Unified Subsampled / Multi-Epoch $(\varepsilon_{\mathrm{call}}, \delta_{\mathrm{call}})$-DP Bound for Carmon et al. Algorithms 2-reg and 3

We first prove a unified approximate-DP guarantee for Carmon et al.'s regularized ReSQue solver (Algorithm 2-reg, `alg:subsample_convex_reg`) and its strongly-convex multi-restart wrapper (Algorithm 3, `alg:subsample_strong_convex`) that works for **any** query budget $N \in \mathbb{N}$ (both $N \le n/60$ and $N > n/60$), while preserving i.i.d. sampling with replacement from $[n]$.

**Lemma 2A (Unified $(\varepsilon_{\mathrm{call}}, \delta_{\mathrm{call}})$-DP for Algorithms 2-reg & 3).** *Let $\mathcal{M}_2(N, \beta)$ denote Algorithm 2-reg of Carmon et al. (2023) with query budget $N \in \mathbb{N}$ (drawing $N$ i.i.d. uniform indices from $[n]$ with replacement) and privacy parameter $\beta > 0$. Fix $\delta_{\mathrm{step}} \in (0, 1/6)$ and suppose $\frac{\rho}{r} \ge 1728\ln^2(\frac{16\ln N}{\delta_{\mathrm{step}}})$. There exist universal constants $c_0 > 0$ and $C_{\mathrm{amp}} > 0$ such that whenever*
$$\beta \cdot \max\!\left\{1,\; \frac{N}{n}\right\} \cdot \ln^{3/2}\!\left(\frac{4}{\delta_{\mathrm{step}}}\right) \le c_0,$$
*$\mathcal{M}_2(N, \beta)$ satisfies $(\varepsilon_{\mathrm{step}}, \delta_{\mathrm{step}})$-DP under replacement adjacency with*
$$\varepsilon_{\mathrm{step}} \le C_{\mathrm{amp}} \cdot \beta\,\frac{N}{n}\,\ln^{3/2}\!\left(\frac{4}{\delta_{\mathrm{step}}}\right) \le 1.$$
*Consequently, Algorithm 3 of Carmon et al. ($\mathcal{M}_3(N, \beta)$, which runs $k = \lceil \log_2\log_2 N \rceil$ calls to $\mathcal{M}_2(2^{i-1-k} N,\, 2^{(k-i+1)/2}\beta)$ for $i \in [k]$) satisfies $(\varepsilon_{\mathrm{call}}, \delta_{\mathrm{call}})$-DP with*
$$\varepsilon_{\mathrm{call}} \le 4 C_{\mathrm{amp}} \cdot \beta\,\frac{N}{n}\,\ln^{3/2}\!\left(\frac{4 k}{\delta_{\mathrm{call}}}\right)$$
*whenever $\beta \cdot \max\!\left\{\sqrt{2\log_2 N},\; \frac{N}{n}\right\} \cdot \ln^{3/2}\!\left(\frac{4k}{\delta_{\mathrm{call}}}\right) \le c_0$ and $\frac{\rho}{r} \ge 1728\ln^2(\frac{16 k \ln N}{\delta_{\mathrm{call}}})$.*

*Proof of Lemma 2A.* Let $\mathcal{D}, \mathcal{D}'$ be neighboring datasets differing in index $1$, and let $X \sim \operatorname{Bin}(\hat{N}-1, 1/n)$ be the number of times index $1$ is sampled during $\mathcal{M}_2(N, \beta)$ ($\hat{N} \le N$). Recall Carmon et al. Lemma 5 (`lem:group_privacy_convex`, and its regularized extension in Corollary 2 `cor:subsample_reg_bounds`): **for any $N \in \mathbb{N}$** (with no $N \le n/60$ hypothesis) and any fixed index sequence $\mathcal{I} \in [n]^{\hat{N}-1}$ containing $b$ occurrences of index $1$, provided $\frac{\rho}{r} \ge 1728\ln^2(\frac{\ln N}{\delta_1})$, the conditional output distributions $\mu_{\mathcal{I}}, \mu'_{\mathcal{I}}$ satisfy
$$D_{\alpha, \delta_1}(\mu_{\mathcal{I}} \| \mu'_{\mathcal{I}}) \le 1500 \alpha \beta^2 b^2 \qquad \forall \alpha > 1.$$
Set $\delta_1 := \delta_{\mathrm{step}}/16$ and $\delta_0 := \delta_{\mathrm{step}}/4$.

- **Case A (Subsampled regime, $N \le n/60$):** Let $b_{\max} := \lceil \ln(4/\delta_{\mathrm{step}}) \rceil$ and $\mathcal{E} := \{X \le b_{\max}\}$. Since $N/n \le 1/60$ and $e^4 < 60$, the union bound $\Pr[X \ge m] \le \binom{N}{m}n^{-m} \le (N/n)^m/m! \le (1/60)^m < e^{-4m}$ yields $\Pr[\mathcal{E}^c] \le e^{-4 b_{\max}} \le \delta_{\mathrm{step}}/4$. Conditioned on $\mathcal{E}$, write $\mathcal{M}_2(\mathcal{D})\mid\mathcal{E} = s P + (1-s) R$ and $\mathcal{M}_2(\mathcal{D}')\mid\mathcal{E} = s Q + (1-s) R$, where $\mathcal{E}_1 = \{1 \le X \le b_{\max}\}$, $P, Q$ condition on $\mathcal{E}_1$, $R$ conditions on $\{X = 0\}$, and
  $$s := \Pr[\mathcal{E}_1 \mid \mathcal{E}] \le \frac{\Pr[X \ge 1]}{1 - \delta_{\mathrm{step}}/4} \le \frac{N/n}{23/24} \le \frac{1.05 N}{n} \le \frac{1}{50}.$$
  By Carmon et al. Lemma 5 + the index coupling Lemma 6 (`lem:zero_one_couple`) + quasiconvexity of Rényi divergence, for **all** $P_1, P_2 \in \{P, Q, R\}$ and **all** $\alpha > 1$:
  $$D_{\alpha, \delta_1}(P_1 \| P_2) \le 1500 \alpha \beta^2 b_{\max}^2.$$
  Convert this approximate-RDP bound directly to $(\varepsilon_0, \tilde{\delta}_0)$-indistinguishability via Corollary 1 of Carmon et al. (`cor:approx_rdp`) with $\alpha := 1 + \sqrt{\frac{\ln(1/\delta_0)}{1500\beta^2 b_{\max}^2}} > 1$: setting $v := 1500\beta^2 b_{\max}^2$, we get $\varepsilon_0 = v + 2\sqrt{v\ln(1/\delta_0)}$ and $\tilde{\delta}_0 = \delta_0 + (1 + e^{\varepsilon_0})\delta_1$. Whenever $\beta b_{\max}\sqrt{\ln(4/\delta_{\mathrm{step}})} \le \frac{1}{120}$ (ensured by $c_0 \le 1/240$), we have $\varepsilon_0 \le 85\beta b_{\max}\sqrt{\ln(4/\delta_{\mathrm{step}})} \le 0.76 < 1$ and $\tilde{\delta}_0 \le \frac{\delta_{\mathrm{step}}}{4} + (1+e)\frac{\delta_{\mathrm{step}}}{16} < 0.49\,\delta_{\mathrm{step}}$.

  Now apply elementary mixture amplification to $\mu = sP + (1-s)R$ vs. $\mu' = sQ + (1-s)R$: for any measurable set $A$, $P(A) \le e^{\varepsilon_0} R(A) + \tilde{\delta}_0$ gives $\mu(A) \le (1 + s(e^{\varepsilon_0}-1)) R(A) + s\tilde{\delta}_0$, while $R(A) \le e^{\varepsilon_0} Q(A) + \tilde{\delta}_0$ gives $\mu'(A) \ge (1 - s(1 - e^{-\varepsilon_0}))R(A) - s e^{-\varepsilon_0}\tilde{\delta}_0$. Eliminating $R(A)$ (using $s \le 1/50, \varepsilon_0 \le 1$, so $\frac{1 + s(e^{\varepsilon_0}-1)}{1 - s(1-e^{-\varepsilon_0})} = 1 + \frac{s(e^{\varepsilon_0}-e^{-\varepsilon_0})}{1 - s(1-e^{-\varepsilon_0})} \le 1 + 2.4 s\varepsilon_0 \le e^{3s\varepsilon_0}$ and $s(1 + e^{3s\varepsilon_0} e^{-\varepsilon_0}) \le 3s$) yields
  $$\mu(A) \le e^{3 s \varepsilon_0} \mu'(A) + 3 s \tilde{\delta}_0.$$
  Unconditioning on $\mathcal{E}$ ($\Pr[\mathcal{E}^c] \le \delta_{\mathrm{step}}/4$, $3s\tilde{\delta}_0 \le \frac{3}{50}\delta_{\mathrm{step}}$) gives $(\varepsilon_{\mathrm{step}}, \delta_{\mathrm{step}})$-DP with
  $$\varepsilon_{\mathrm{step}} = 3 s \varepsilon_0 \le 3 \cdot \frac{1.05 N}{n} \cdot 85 \beta b_{\max}\sqrt{\ln(4/\delta_{\mathrm{step}})} \le C_{\mathrm{amp}} \beta \frac{N}{n}\ln^{3/2}\!\left(\frac{4}{\delta_{\mathrm{step}}}\right).$$

- **Case B (Multi-epoch regime, $N > n/60$):** Set $b_{\max}(N) := \lceil 2\frac{N}{n} + 3\ln(4/\delta_{\mathrm{step}}) \rceil$ and $\mathcal{E} := \{X \le b_{\max}(N)\}$. With $\mu_X = \mathbb{E}[X] \le N/n$ and $t := b_{\max}(N) - \mu_X \ge \mu_X + 3\ln(4/\delta_{\mathrm{step}})$, the multiplicative Chernoff bound gives $\Pr[\mathcal{E}^c] \le \exp(-\frac{t^2}{2\mu_X + t}) \le \exp(-t/3) \le \delta_{\mathrm{step}}/4$. Since $N/n > 1/60$ and $\ln(4/\delta_{\mathrm{step}}) > 3$, we have $b_{\max}(N) \le 215\frac{N}{n}\ln(4/\delta_{\mathrm{step}})$. Applying Lemma 5 directly to $\mathcal{M}_2(\mathcal{D})\mid\mathcal{E}$ vs. $\mathcal{M}_2(\mathcal{D}')\mid\mathcal{E}$ (no subsampling amplification needed!) and converting via Corollary 1 with $\delta_0 = \delta_{\mathrm{step}}/4$ gives—whenever $\beta b_{\max}(N)\sqrt{\ln(4/\delta_{\mathrm{step}})} \le \frac{1}{120}$ (ensured by $c_0 \le \frac{1}{26000}$)—that $\mathcal{M}_2(N, \beta)$ is $(\varepsilon_{\mathrm{step}}, \delta_{\mathrm{step}})$-DP with
  $$\varepsilon_{\mathrm{step}} \le 85 \beta b_{\max}(N)\sqrt{\ln(4/\delta_{\mathrm{step}})} \le C_{\mathrm{amp}} \beta\frac{N}{n}\ln^{3/2}\!\left(\frac{4}{\delta_{\mathrm{step}}}\right)$$
  (with $C_{\mathrm{amp}} = 20000$, covering both Case A and Case B!).

- **Algorithm 3 ($\mathcal{M}_3(N, \beta)$):** The $k = \lceil \log_2\log_2 N \rceil$ calls use $N_{i-1} = 2^{i-1-k} N$ and $\beta_{i-1} = 2^{(k-i+1)/2}\beta$, satisfying $\beta_{i-1} \le \sqrt{2\log_2 N}\,\beta$ and $\beta_{i-1} N_{i-1} = 2^{-(k-i+1)/2} \beta N$. Setting per-call failure $\delta_{\mathrm{step}} = \delta_{\mathrm{call}}/k$ and applying basic composition over the $k$ calls sums the geometric series $\sum_{i=1}^k 2^{-(k-i+1)/2} < \frac{1}{1 - 1/\sqrt{2}} < 4$, yielding $(\varepsilon_{\mathrm{call}}, \delta_{\mathrm{call}})$-DP with $\varepsilon_{\mathrm{call}} \le 4 C_{\mathrm{amp}} \beta \frac{N}{n} \ln^{3/2}(4k/\delta_{\mathrm{call}})$. $\square$

---

##### Step 2: Extended Multilevel Proximal Estimator $\mathcal{O}_{\mathrm{pg}}$ (Fixing the Top-Level Bias Gap)

In Carmon et al. arXiv v2 (Algorithm 4 & Prop. 9), the multilevel tower stopped at $2^{j_{\max}} T_3 \asymp n$ with $\tilde{\beta}_j = 2^{-j/2}\beta$; at the top level $j_{\max}$, $\tilde{\beta}_{j_{\max}} N_{j_{\max}} = \Theta(\beta\sqrt{T_3 n})$, giving bias $\Theta(\frac{L}{\lambda}\frac{\sqrt{d}}{\beta\sqrt{T_3 n}})$ rather than $\Theta(\frac{L}{\lambda}\frac{\sqrt{d}}{\beta n})$—which fails the ball-acceleration bias requirement $\frac{L}{\lambda\kappa}$ whenever $K T_3 \gg n$. Because Lemma 2A handles $N_j > n/60$ seamlessly, we simply extend the geometric tower to $2^{j_{\max}} = \Theta(K)$!

**Lemma 2B (Extended Multilevel Proximal Estimator).** *Given center $\bar{x}$, $(r, \rho, \beta, \lambda)$, base budget $T_3 \in \mathbb{N}$, and $j_{\max} := \lceil \log_2(C_{\mathrm{ml}} K) \rceil$ (for universal constant $C_{\mathrm{ml}} \ge 1$), run Algorithm 4 of Carmon et al. with level-$j$ calls $\mathcal{M}_3(N_j, \tilde{\beta}_j)$ where $N_j := 2^j T_3$ and $\tilde{\beta}_j := 2^{-j/2}\beta$ for $0 \le j \le j_{\max}$, averaging $j_{\max}$ independent draws $J_1, \dots, J_{j_{\max}} \stackrel{\text{i.i.d.}}{\sim} \operatorname{Geom}(1/2)$. Then:*
1. *(Utility & Bias):* *Let $x^* = \arg\min_{x \in B_{\bar{x}}(r)}\{\widehat{F_{\mathrm{erm}, \rho}}(x) + \frac{\lambda}{2}\|x - \bar{x}\|^2\}$. Independently of $N_j / n$,*
   $$\|\mathbb{E}[\hat{x}] - x^*\|_2 \le \frac{\sqrt{2 C_{\mathrm{sc}}} L}{\lambda \cdot 2^{j_{\max}/2}}\!\left(\frac{\sqrt{d}}{\beta T_3} + \frac{1}{\sqrt{T_3}}\right), \qquad \mathbb{E}[\|\hat{x} - x^*\|_2^2] \le \frac{16 C_{\mathrm{sc}} L^2}{\lambda^2}\!\left(\frac{d}{\beta^2 T_3^2} + \frac{1}{T_3}\right).$$
2. *(Per-Draw Privacy & Queries):* *If $J_m = j \in \{1, \dots, j_{\max}\}$, draw $m$ makes at most $3$ calls to $\mathcal{M}_3$ using at most $2^{j+1} T_3$ queries and (under the hypotheses of Lemma 2A at level $j$) is $(\varepsilon_{\mathrm{draw}}(j), 3\delta_{\mathrm{call}})$-DP with*
   $$\varepsilon_{\mathrm{draw}}(j) \le 12 C_{\mathrm{amp}} \cdot 2^{j/2}\,\beta\,\frac{T_3}{n}\,\ln^{3/2}\!\left(\frac{4 k_{\max}}{\delta_{\mathrm{call}}}\right),$$
   *where $k_{\max} = \lceil \log_2\log_2(2^{j_{\max}} T_3) \rceil$; if $J_m > j_{\max}$, it makes $1$ call ($T_3$ queries, $j = 0$ bound).*

*Proof of Lemma 2B.* The utility analysis of Carmon et al. Proposition 8 (`prop:subsample_strongly_convex_bounds`) relies only on i.i.d. uniform sampling with replacement from $[n]$ (which is valid for every $N_j \in \mathbb{N}$ regardless of whether $N_j > n$), giving $\mathbb{E}[\|x_j - x^*\|_2^2] \le \frac{2 C_{\mathrm{sc}} L^2}{\lambda^2}(\frac{d}{\tilde{\beta}_j^2 N_j^2} + \frac{1}{N_j}) = 2^{-j} \cdot \frac{2 C_{\mathrm{sc}} L^2}{\lambda^2}(\frac{d}{\beta^2 T_3^2} + \frac{1}{T_3})$. Since $\mathbb{E}[\hat{x}] = \mathbb{E}[x_{j_{\max}}]$, Jensen's inequality gives the exact bias bound above, and $\sum_{j=1}^{j_{\max}} 2^j \mathbb{E}[\|x_j - x_{j-1}\|_2^2] \le 6 C_{\mathrm{sc}} j_{\max} \frac{L^2}{\lambda^2}(\frac{d}{\beta^2 T_3^2} + \frac{1}{T_3})$ averaged over $j_{\max}$ independent draws gives the variance bound (exactly as in Carmon et al. Prop. 9). For privacy, level $j$ satisfies $\tilde{\beta}_j N_j = 2^{j/2}\beta T_3$, so applying Lemma 2A to the $\le 3$ calls ($x_0, x_{j-1}, x_j$) gives $\varepsilon_{\mathrm{draw}}(j) \le 12 C_{\mathrm{amp}} \cdot 2^{j/2} \beta \frac{T_3}{n} \ln^{3/2}(4 k_{\max}/\delta_{\mathrm{call}})$. $\square$

---

##### Step 3: Private ERM Calibration, Dataset-Independent Pre-Sampling, & Heterogeneous Composition

We now instantiate Carmon et al.'s Ball Acceleration framework (Proposition 2 / Theorem 3 of Carmon et al. 2023) for $(\varepsilon, \delta)$-DP convex ERM on $B(0, R/2)$ with target error
$$\epsilon_{\mathrm{tot}} := C L R \left(\frac{1}{\sqrt{n}} + \frac{\sqrt{d}\ln^4(n/\delta)}{\varepsilon n}\right), \qquad \kappa := \frac{LR}{\epsilon_{\mathrm{tot}}} \le \frac{1}{C}\min\!\left(\sqrt{n},\; \frac{\varepsilon n}{\sqrt{d}\ln^4(n/\delta)}\right),$$
smoothing parameters $\rho := \frac{\epsilon_{\mathrm{tot}}}{L\sqrt{d}}$, $r := \frac{\rho}{\sqrt{C}\ln^2(n/\delta)}$, and outer iteration count $K := (R/r)^{2/3} = \Theta\!\left((\kappa\sqrt{d})^{2/3}\ln^{4/3}(n/\delta)\right)$ (so Ball Acceleration makes $M_{\mathrm{out}} := C_{\mathrm{ba}} K \ln\kappa$ outer iterations). Crucially, instead of Carmon et al.'s $\beta = \tilde{\Theta}(\varepsilon)$, set
$$\beta := \min\!\left\{\frac{c_1}{\ln^2(n/\delta)},\;\; \frac{c_2\,\varepsilon n \sqrt{K}}{\kappa^2 \ln^4(n/\delta)}\right\},$$
where $c_1, c_2 > 0$ are sufficiently small universal constants. Instantiate the three oracles exactly as in Carmon et al. equations (17)–(19) with this $\beta$:
1. **Line-search oracle $\mathcal{O}_{\mathrm{ls}}$** (Algorithm 5 of Carmon et al., $m_{\mathrm{ls}} = 20\ln(1/\zeta)$ calls to $\mathcal{M}_3(T_1, \beta)$ with $\zeta = \frac{1}{\kappa M_{\mathrm{out}}}$):
   $$T_1 := \sqrt{C}\!\left(\frac{\kappa\sqrt{d}}{\beta\sqrt{K}\ln^2\kappa} + \frac{\kappa^2}{K\ln^3\kappa\ln(n/\delta)}\right).$$
2. **Ball optimization oracle $\mathcal{O}_{\mathrm{bo}}$** ($1$ call to $\mathcal{M}_3(T_2, \beta)$ per outer step):
   $$T_2 := \sqrt{C}\!\left(\frac{\kappa\sqrt{d}}{\beta\sqrt{K}\sqrt{\ln\kappa}} + \frac{\kappa^2}{K\ln\kappa}\right).$$
3. **Extended multilevel proximal oracle $\mathcal{O}_{\mathrm{pg}}$** (Lemma 2B with $j_{\max} = \lceil \log_2(C_{\mathrm{ml}} K) \rceil$):
   $$T_3 := \sqrt{C}\!\left(\frac{\kappa\sqrt{d}}{\beta\sqrt{K}} + \frac{\kappa^2}{K}\right).$$

**Oracle Correctness & Utility:** By the exact utility calculations in Carmon et al. Theorem 3, $\mathcal{O}_{\mathrm{ls}}$ and $\mathcal{O}_{\mathrm{bo}}$ meet their Proposition 2 error requirements for any $\beta > 0$. For $\mathcal{O}_{\mathrm{pg}}$, Lemma 2B gives variance $\le \frac{\epsilon_{\mathrm{tot}}^2 K}{C_{\mathrm{ba}}^2 \lambda^2 R^2}$ and—since $2^{j_{\max}/2} \ge \sqrt{C_{\mathrm{ml}} K}$ and $\frac{\sqrt{d}}{\beta T_3} \le \frac{\sqrt{K}}{\sqrt{C}\kappa}$, $\frac{1}{\sqrt{T_3}} \le \frac{\sqrt{K}}{C^{1/4}\kappa}$—bias
$$\|\mathbb{E}[\hat{x}] - x^*\|_2 \le \frac{\sqrt{2 C_{\mathrm{sc}}} L}{\lambda \sqrt{C_{\mathrm{ml}} K}}\cdot \frac{2\sqrt{K}}{C^{1/4}\kappa} \le \frac{L}{C_{\mathrm{ba}}\lambda\kappa} = \frac{\epsilon_{\mathrm{tot}}}{C_{\mathrm{ba}}\lambda R},$$
satisfying the bias condition in **every** parameter regime (including $K T_3 \gg n$)!

**Dataset-Independent Pre-Sampling (Deterministic Composition Schedule & Query Bound):** Before touching the dataset $S$, pre-sample all $M_{\mathrm{out}} \cdot j_{\max}$ i.i.d. $\operatorname{Geom}(1/2)$ random variables $\{J_{t,m}\}$. For each $j \in \{1, \dots, j_{\max}\}$, let $M_j$ be the count of draws equal to $j$, with $\mathbb{E}[M_j] = 2^{-j} C_{\mathrm{ba}} K \ln\kappa \cdot j_{\max} = \Omega(\ln^2\kappa)$ (even at $j = j_{\max}$, since $2^{-j_{\max}} K = \Theta(1)$!). Let $\mathcal{G}$ be the dataset-independent event that
$$M_j \le C'\, 2^{-j} K \ln\kappa \cdot j_{\max} \cdot \ln\!\left(\frac{n}{\delta}\right) \qquad \forall j \in \{1, \dots, j_{\max}\}.$$
By Chernoff and a union bound over $j_{\max} = O(\ln n)$ levels, taking $C'$ large enough makes $\Pr[\mathcal{G}^c] \le \min\!\left(\frac{\delta}{8},\, \frac{1}{10\kappa}\right)$. **If $\mathcal{G}^c$ occurs, abort immediately and output $0 \in B(0, R/2)$** (zero privacy loss, and adds at most $\Pr[\mathcal{G}^c] \cdot RL \le \frac{\epsilon_{\mathrm{tot}}}{10}$ to expected excess risk).

**Privacy Verification (Conditioned on $\mathcal{G}$):** Set per-call failure probability $\delta_{\mathrm{call}} := \frac{\delta}{8 M_{\mathrm{tot}}}$ where $M_{\mathrm{tot}} = O(K \ln^2 n)$ is the deterministic upper bound on total $\mathcal{M}_3$ calls across $\mathcal{O}_{\mathrm{ls}}, \mathcal{O}_{\mathrm{bo}}, \mathcal{O}_{\mathrm{pg}}$, so $\ln(4 k_{\max}/\delta_{\mathrm{call}}) = O(\ln(n/\delta))$ and $\sum \delta_{\mathrm{call}} \le \delta/8$. Check BOTH preconditions of Lemma 2A at every level $0 \le j \le j_{\max}$:
1. *Small-$\tilde{\beta}_j$:* $\tilde{\beta}_j \sqrt{2\log_2 N_j} \ln^{3/2}(4 k_{\max}/\delta_{\mathrm{call}}) \le \beta \cdot O(\ln^2(n/\delta)) \le c_0$ (choosing $c_1$ small enough, since $N_j \le 2^{j_{\max}} T_3 \le \operatorname{poly}(n)$).
2. *Large-budget / top-level privacy:* At $j = j_{\max}$ ($2^{j_{\max}} = \Theta(K)$),
   $$\tilde{\beta}_{j_{\max}}\frac{N_{j_{\max}}}{n}\ln^{3/2}\!\left(\frac{4 k_{\max}}{\delta_{\mathrm{call}}}\right) = O\!\left(\frac{\sqrt{K}\beta T_3}{n}\ln^{3/2}(n/\delta)\right) = O\!\left(\left(\frac{\kappa\sqrt{d}}{n} + \frac{\beta\kappa^2}{\sqrt{K}\, n}\right)\ln^{3/2}(n/\delta)\right).$$
   By our definitions of $\kappa \le \frac{\varepsilon n}{C\sqrt{d}\ln^4(n/\delta)}$ and $\beta \le \frac{c_2\varepsilon n\sqrt{K}}{\kappa^2 \ln^4(n/\delta)}$, BOTH terms are $O\!\left(\frac{\varepsilon}{\ln^{5/2}(n/\delta)}\right) \ll \varepsilon \le 1$, satisfying Lemma 2A's precondition (and ensuring $\varepsilon_{\mathrm{call}} \le 1$ on every call)!

Now sum $\varepsilon_{\mathrm{call}}^2$ across all calls on event $\mathcal{G}$:
- For $\mathcal{O}_{\mathrm{pg}}$ (which dominates $\mathcal{O}_{\mathrm{ls}}$ and $\mathcal{O}_{\mathrm{bo}}$):
  $$\sum_{j=0}^{j_{\max}} M_j \cdot \varepsilon_{\mathrm{draw}}(j)^2 \le \sum_{j=0}^{j_{\max}} \left(C'\, 2^{-j} K \ln\kappa \cdot j_{\max} \ln(n/\delta)\right) \cdot O\!\left(2^j \beta^2 \frac{T_3^2}{n^2}\ln^3(n/\delta)\right)$$
  $$= O\!\left((j_{\max}+1) j_{\max} \ln\kappa \ln^4(n/\delta) \cdot K\beta^2 \frac{T_3^2}{n^2}\right) = O\!\left(\frac{\ln^7(n/\delta)}{n^2}\left(\kappa^2 d + \frac{\beta^2 \kappa^4}{K}\right)\right).$$
- Plugging in $\kappa \le \frac{\varepsilon n}{C\sqrt{d}\ln^4(n/\delta)}$ and $\beta \le \frac{c_2\varepsilon n\sqrt{K}}{\kappa^2\ln^4(n/\delta)}$ makes both terms $O\!\left(\frac{\varepsilon^2}{\ln(n/\delta)}\right) \le \frac{\varepsilon^2}{16\ln(4/\delta)}$ (for $C$ large, $c_2$ small). Including the strictly smaller sums from $\mathcal{O}_{\mathrm{ls}}$ and $\mathcal{O}_{\mathrm{bo}}$ gives $\sum_{\text{all calls}} \varepsilon_m^2 \le \frac{\varepsilon^2}{8\ln(4/\delta)}$.
- By **heterogeneous advanced composition** (Kairouz–Oh–Viswanath 2015; Murtagh–Vadhan 2016, Theorem 3.5) with failure budget $\delta' = \delta/4$:
  $$\varepsilon_{\mathrm{tot}} \le \sum_m \varepsilon_m \frac{e^{\varepsilon_m}-1}{e^{\varepsilon_m}+1} + \sqrt{2\ln(1/\delta')\sum_m \varepsilon_m^2} \le \frac{1}{2}\sum_m \varepsilon_m^2 + \sqrt{2\ln(4/\delta)\sum_m \varepsilon_m^2} \le \frac{\varepsilon^2}{16\ln 4} + \frac{\varepsilon}{2} < \varepsilon,$$
  and total failure probability is $\le \delta/8 + \delta/4 < \delta$. Thus our Private ERM solver is unconditionally $(\varepsilon, \delta)$-DP!

---

##### Step 4: Deterministic Query Complexity Check (No $1/\varepsilon$ Reappears!)

On event $\mathcal{G}$ (and $0$ queries on $\mathcal{G}^c$), the total number of subgradient queries is
$$Q_{\mathrm{ERM}} = O\!\left(K \ln n \left(T_1\ln n + T_2 + T_3 j_{\max}\ln(n/\delta)\right)\right) = \tilde{O}\!\left(K T_3\right) = \tilde{O}\!\left(\frac{\kappa\sqrt{d}\sqrt{K}}{\beta} + \kappa^2\right).$$
Substitute $\frac{1}{\beta} = \tilde{O}\!\left(1 + \frac{\kappa^2}{\varepsilon n \sqrt{K}}\right)$:
$$\frac{\kappa\sqrt{d}\sqrt{K}}{\beta} = \tilde{O}\!\left(\kappa\sqrt{d}\sqrt{K} + \frac{\kappa^3 \sqrt{d}}{\varepsilon n}\right).$$
Because $\kappa \le \frac{\varepsilon n}{\sqrt{d}}$, we have $\frac{\kappa\sqrt{d}}{\varepsilon n} \le 1$, so the second term satisfies
$$\frac{\kappa^3 \sqrt{d}}{\varepsilon n} = \kappa^2 \cdot \frac{\kappa\sqrt{d}}{\varepsilon n} \le \kappa^2$$
and is completely absorbed into $\kappa^2$! Meanwhile, since $K = \tilde{\Theta}((\kappa\sqrt{d})^{2/3})$, the first term is $\kappa\sqrt{d}\sqrt{K} = \tilde{\Theta}(\kappa^{4/3} d^{2/3})$. Hence
$$Q_{\mathrm{ERM}} = \tilde{O}\!\left(\kappa^2 + \kappa^{4/3} d^{2/3}\right) = \tilde{O}\!\left(\min\!\left(n,\, \frac{\varepsilon^2 n^2}{d}\right) + \min\!\left((nd)^{2/3},\; \varepsilon^{4/3} n^{4/3}\right)\right).$$

---

##### Step 5: Strongly-Convex Regularized ERM & Disjoint-Slice SCO Reduction

Following Carmon et al. Corollary 3 (`cor:DP-ERM_strongly_convex`), extending the convex ERM solver to $\lambda$-strongly convex regularized objectives $F_S(w) + \frac{\lambda}{2}\|w - w_0\|^2$ takes $k_{\mathrm{sc}} = \lceil \log_2\log_2 n \rceil$ geometric restarts (splitting the privacy budget into $(\varepsilon / k_{\mathrm{sc}}, \delta / k_{\mathrm{sc}})$ per restart by basic composition, which adds a factor of $k_{\mathrm{sc}} = O(\ln\ln n) \ll \ln^{0.5}(n/\delta)$ to the risk, giving excess risk $O(\frac{L^2}{\lambda}(\frac{1}{n} + \frac{d\ln^9(n/\delta)}{\varepsilon^2 n^2}))$ and multiplying queries by at most $O(\ln\ln n)$). Finally, plugging this strongly-convex DP-ERM solver into disjoint-slice iterative localization (FKT20 / Theorem 1 Step 4, with $n_i = \lfloor n/2^i \rfloor$, $\lambda_i = \lambda_1 \cdot 8^{i-1}$, early stopping at $\alpha_{k^*+1} \ge 1$, and **parallel composition** so each phase runs at full $(\varepsilon, \delta)$-DP) achieves excess population risk $O\!\left(RL(\frac{1}{\sqrt{n}} + \frac{\sqrt{d}\ln^{4.5}(n/\delta)}{\varepsilon n})\right)$ with total queries $\sum_{i=1}^{k^*} Q_{\mathrm{ERM}}(n_i, d, \varepsilon, \delta) = O(Q_{\mathrm{ERM}}(n, d, \varepsilon, \delta))$ by geometric decay of $n_i^{2/3}$. $\square$

---

## 6. Lower Bounds, Subsampling Noise Floor (Proposition 4), & Open Bottleneck

### 6.1 Menart–Nikolov (2025/2026) Private-Proxy-Oracle Lower Bound & Landscape
Menart & Nikolov (`arXiv:2511.13999`) proved the first superlinear oracle lower bound for non-smooth DP-SCO in the **private proxy oracle model** (where the optimizer accesses the dataset only through private messages about minibatch gradients): for $d \ge (\alpha^*)^{-2}$, achieving excess risk $\alpha^*$ requires
$$Q = \Omega\!\left(\min\!\left\{\frac{\sqrt{d}}{(\alpha^*)^2},\;\; \frac{d}{\ln(1/\alpha^*)}\right\}\right).$$
- **Matching at high dimensions ($d \ge \varepsilon^{4/3} n^{4/3}$):** Menart & Nikolov (Theorem 2) already showed that Phased Mini-Batch DP-SGD achieves $Q = \tilde{O}(\sqrt{d}/(\alpha^*)^2) = \tilde{O}(\min(n\sqrt{d}, \varepsilon^2 n^2/\sqrt{d}))$ (no separate $1/\varepsilon$ penalty; our Lemma 1(1) also provides a self-contained proof up to polylogs) and tightly matches their lower bound for all $d \gtrsim \varepsilon^{4/3} n^{4/3}$.
- **Where our results move the frontier:**
  - *Inside the private-proxy-oracle model:* Theorem 1 is a genuine private-proxy-oracle algorithm and strictly improves the best previously known private-proxy-oracle bound $\min(\text{AFKT21}, \text{KLL21})$ for all $d < n$.
  - *Outside the private-proxy-oracle model:* As Menart & Nikolov note, Carmon et al.'s ReSQue algorithm is **not** oracle-private (it passes unnoised internal subgradients through a phased drift-controlled loop). Theorem 2 shaves $1/\varepsilon$ off its second term, pushing near-linear time to $d \lesssim \min(\sqrt{n}, \varepsilon^2 n/\operatorname{polylog})$.

### 6.2 Proposition 4 (Subsampling Noise Floor) & Remark on Uniform-Batch Parallel Templates

The following folklore-level lower bound shows why no per-step Poisson-subsampled Gaussian mechanism can drop $\sigma_{\mathrm{rel}}$ below $\Omega(1/\sqrt{\ln(2/q)})$:

**Proposition 4 (Unavoidable Subsampling Noise Floor).** *Consider a $T$-step Poisson-$q$-subsampled Gaussian mechanism with $q \in (0, 1/4]$, $T \ge \lceil 1/q \rceil$, unit per-step sensitivity along a fixed direction, and relative noise std $\sigma_{\mathrm{rel}} > 0$. If $\varepsilon \in (0, 1]$ and*
$$\sigma_{\mathrm{rel}} \le \frac{1}{2\sqrt{2\ln(2/q)}},$$
*then the mechanism violates $(\varepsilon, \delta)$-DP for every $\delta < \frac{2}{5}$ (in fact, its multi-step hockey-stick divergence exceeds $0.48$).*

*Proof.* Consider neighboring datasets where the differing element shifts the mean by $1$ whenever sampled, so each step's coordinate distribution is $\mu = (1-q)P + qQ$ vs. $P$, where $P = \mathcal{N}(0, \sigma^2)$ and $Q = \mathcal{N}(1, \sigma^2)$ ($\sigma := \sigma_{\mathrm{rel}}$). Let $C := \frac{e^\varepsilon - 1 + q}{q} > 1$. Since $q \le 1/4$ and $\varepsilon \le 1$, we have:
1. $e^\varepsilon - 1 + q \le e - 1 + 0.25 < 1.97 < 2 \implies C \le \frac{2}{q}$, and
2. $C = 1 + \frac{e^\varepsilon - 1}{q} \ge 1 + 4(e^\varepsilon - 1) = 4 e^\varepsilon - 3 \ge e^{2\varepsilon} \implies \frac{e^\varepsilon}{\sqrt{C}} \le 1$ (since $4y - 3 - y^2 = (y-1)(3-y) \ge 0$ for all $y = e^\varepsilon \in [1, e]$).

Define the single-step threshold event $A := \{x : \frac{d\mu}{dP}(x) > e^\varepsilon\} = \{x : x > x^*\}$, where
$$x^* = \frac{1}{2} + \sigma^2\ln C.$$
Since $C > 1$ and $\sigma^2 \le \frac{1}{8\ln(2/q)} \le \frac{1}{8\ln 8}$ (so $\sigma < 0.246 < \frac{1}{4}$), we have $\frac{1}{2} < x^* \le \frac{1}{2} + \frac{\ln(2/q)}{8\ln(2/q)} = \frac{5}{8}$. Therefore:
- Under $Q = \mathcal{N}(1, \sigma^2)$: $Q(A) = \Phi\!\left(\frac{1 - x^*}{\sigma}\right) \ge \Phi\!\left(\frac{3/8}{1/4}\right) = \Phi(1.5) > 0.933$, hence $\mu(A) \ge q Q(A) > 0.933 q$.
- Under $P = \mathcal{N}(0, \sigma^2)$: expanding the square in $(x^*)^2/(2\sigma^2)$ gives
  $$\frac{(x^*)^2}{2\sigma^2} = \frac{1}{8\sigma^2} + \frac{1}{2}\ln C + \frac{\sigma^2(\ln C)^2}{2} \ge \ln\!\left(\frac{2}{q}\right) + \frac{1}{2}\ln C.$$
  Using $u := \frac{x^*}{\sigma} > \frac{1/2}{1/4} = 2$ and the standard Gaussian tail bound $\Phi(-u) \le \frac{1}{\sqrt{2\pi} u} e^{-u^2/2}$:
  $$P(A) = \Phi\!\left(-\frac{x^*}{\sigma}\right) \le \frac{1}{2\sqrt{2\pi}}\exp\!\left(-\ln\!\left(\frac{2}{q}\right) - \frac{1}{2}\ln C\right) = \frac{q}{4\sqrt{2\pi}\sqrt{C}}.$$

Now, by post-processing, discard all outputs after the first $k := \lceil 1/q \rceil \le T$ steps (crucial so the null probability does not blow up when $T \gg 1/q$), and define the multi-step event $E := \bigcup_{t=1}^{k}\{X_t > x^*\}$.
- Under $\mu^{\otimes k}$: $\Pr_{\mu^{\otimes k}}[E] = 1 - (1 - \mu(A))^k \ge 1 - e^{-k \mu(A)} \ge 1 - e^{-0.933} > 0.606$.
- Under $P^{\otimes k}$: using $k = \lceil 1/q \rceil \le \frac{1}{q} + 1 \le \frac{5}{4q}$ (as $q \le 1/4$) and $\frac{e^\varepsilon}{\sqrt{C}} \le 1$:
  $$e^\varepsilon \Pr_{P^{\otimes k}}[E] \le e^\varepsilon \cdot k \cdot P(A) \le e^\varepsilon \cdot \frac{5}{4q} \cdot \frac{q}{4\sqrt{2\pi}\sqrt{C}} = \frac{5}{16\sqrt{2\pi}}\cdot\frac{e^\varepsilon}{\sqrt{C}} \le \frac{5}{16\sqrt{2\pi}} < 0.125.$$

Subtracting yields $\Pr_{\mu^{\otimes k}}[E] - e^\varepsilon \Pr_{P^{\otimes k}}[E] > 0.606 - 0.125 = 0.481 > \frac{2}{5}$, violating $(\varepsilon, \delta)$-DP for all $\delta < 2/5$. $\square$

**Remark 4 (Template Observation on Uniform-Batch Parallel Reductions — NOT a General Barrier).** Within the **uniform-batch master template** of Section 3—where every round $t \in [T]$ uses the *same* batch size $B$, per-step subsampled Gaussian noise $\sigma_{\mathrm{rel}} = \Omega(1/\sqrt{\ln(n/\delta)})$, and the algorithm's error is controlled by $\frac{\sigma_{\mathrm{tot}}^2}{T} \lesssim \alpha^2 L^2$—we have $B = \tilde{\Omega}(\frac{\sqrt{d}}{\alpha\sqrt{T}})$ and $Q = BT = \tilde{\Omega}(\frac{\sqrt{d}}{\alpha}\sqrt{T})$. Plugging in the non-private parallel depth lower bound $T = \tilde{\Omega}(\min(1/\alpha^2, \sqrt{d}))$ of Bubeck–Jiang–Lee–Li–Sidford (NeurIPS 2019) gives $Q = \tilde{\Omega}(n^{5/4})$ at $d = n, \alpha = 1/\sqrt{n}$.

**Why this is strictly a template observation and NOT an unconditional barrier (even for per-step subsampled Gaussian methods):**
1. *Variable batch sizes evade it:* On a linear instance, accurate averaging of heterogeneous rounds requires only $\sum_{t=1}^T B_t^2 \gtrsim d/\alpha^2$, which bounds $\sum_t B_t \ge \sqrt{\sum_t B_t^2} \gtrsim \sqrt{d}/\alpha$ with **no** $\sqrt{T}$ factor. Concrete schedule at $d = n, \alpha = 1/\sqrt{n}$: one round with $B_1 = n$ followed by $\sqrt{n}$ rounds with $B_t = \sqrt{n}$ satisfies both $\sum B_t^2 \ge n^2$ and depth $T = \sqrt{n}$ with total queries $Q \approx 2n \ll n^{5/4}$.
2. *No joint hard instance:* The variance condition $\sigma_{\mathrm{tot}}^2/T \lesssim \alpha^2 L^2$ is an upper-bound template assumption, and the statistical/variance lower bound and the parallel-depth lower bound come from different hard instances; an adaptive algorithm may vary its batch schedule across instances.
3. *Scope:* As noted in Section 6.1, Carmon et al.'s ReSQue algorithm is already outside the per-step private-oracle model. The sharpest rigorous lower bound in the private-proxy-oracle model at $d = n$ remains Menart–Nikolov's $\tilde{\Omega}(n)$.

### 6.3 Why the General (Final-Output-Only) Problem Remains Open
- **The internal-state loophole:** A general $(\varepsilon, \delta)$-DP algorithm sees exact, unnoised subgradients $\nabla f(w_t; z_i)$ internally and only privatizes its final output $\hat{w}$. Any data-independent Nemirovski/Woodworth–Srebro chaining instance is solved internally in $O(1/\alpha^2) \le O(n)$ queries.
- **Data-dependent chaining vs. additivity:** Because $F_S(w) = \frac{1}{n}\sum_{i=1}^n f(w; z_i)$ is additive over i.i.d. samples, individual losses cannot easily encode a hidden sequential chain depending on all other samples without already leaking signal per sample.
- **Remaining gap:** Breaking $\tilde{O}(n^{4/3})$ at $d = n$ requires either a few-pass non-oracle-private algorithm with implicit stability, or a new lower-bound technique uniting fingerprinting codes with adaptive first-order query complexity.

---

## 7. Self-Adversarial Audit Summary

1. **No hidden smoothness in Theorem 1:** Smoothness $\beta_i = L\sqrt{d}/r_i$ belongs purely to the exact uniform-ball convolution $F_{S_i, r_i}$; privacy uses per-step Gaussian noise (Lemma 1 for $B_i^{\mathrm{raw}} \le n_i/2$, full-batch Gaussian RDP for $B_i^{\mathrm{raw}} > n_i/2$).
2. **Lemma 1 constants & hypotheses fully closed:** Part 1's constant is derived verbatim with no degenerate $Tq \le \delta$ range; Part 2 is proved directly from the exact binomial/Gaussian-linearization RDP identity without relying on MTZ19 Theorem 11's restricted order range $\alpha \lesssim 1/q$.
3. **Theorem 2 gaps fully closed:** Sampling with replacement is preserved (no Poisson/with-replacement mismatch); Lemma 2A unifies subsampled ($N \le n/60$) and multi-epoch ($N > n/60$) DP directly from Carmon et al. Lemma 5; Lemma 2B extends the multilevel estimator to $2^{j_{\max}} = \Theta(K)$ to repair the top-level bias gap in Carmon et al. arXiv v2 Prop. 9; dataset-independent pre-sampling yields deterministic composition and worst-case query bounds; unsupported "exact minimax risk" claims have been removed.
4. **Theorem 3 precision:** Domain diameter $R$ ($B(0, R/2)$), linear $f_1, f'_1$, exact finite-$T$ angle bound $|\theta_t| \le \arctan(\frac{1}{(1-2\epsilon')\sqrt{t-1}})$, and finite-$T$ averaged-iterate bound all hold rigorously for every $T \ge 1$.
5. **Proposition 4 & Remark 4:** Proposition 4 fixes the tail exponent, proves $\frac{e^\varepsilon}{\sqrt{C}} \le 1$ for $q \le 1/4, \varepsilon \le 1$, and bounds the null probability via post-processing truncation to $\lceil 1/q \rceil$ steps; the former Corollary 4B barrier has been withdrawn and replaced by Remark 4.

---

## 8. Computational Verification Summary (`verify.py`)

All mathematical assertions and empirical illustrations are verified in [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-12/verify.py) using **pure Python standard library** (zero third-party dependencies; `python3 verify.py` completes in ~3.5s with exit code 0 and assertions on every experiment):

- **Exp 1A (Theorem 3, $d = 1$):** Random kink/hinge trials, adversarial oscillating-kink sequence (saturating $2\eta L$ at `1.000000` on every cycle without collapsing to 0), and alternating-slope sequence (saturating averaged gap at `1.0000`) all satisfy $|x_t - x'_t|/(2\eta L) \le 1.0$.
- **Exp 1B (Theorem 3, $d = 2$):** Across $T \in \{1, 2, 5, 10, 50, 200, 1000, 4000\}$, verified last-iterate $\ge (1-\epsilon)2\eta L\sqrt{T}$ (`1.0000` at $T = 4000$), exact finite-$T$ angle bound ($\max(\theta_t/\text{bd}) = 0.9968 \le 1$), exact finite-$T$ averaged-iterate bound (`1.0000` of $\frac{4}{3}\eta L\sqrt{T}$ at $T = 4000$), and Exact Proximal Point on the identical sequence ($\le 2\eta L$, reaching $0.00032 \le 0.02000$).
- **Exp 1C (Huber-Limit Threshold & 20-D Max-of-Linear):** Asserts stability $\le 1.00$ for $\beta \le 2/\eta = 100$, jump to $22.37\times$ at $\beta = 200$, saturation at $\sqrt{1000} = 31.62\times$ for $\beta = 10^9$, and `1.0000` saturation for 20-D max-of-linear losses.
- **Exp 2A (Lemma 1(1) Grid):** Asserts $\sigma_{\mathrm{stated}} \ge \sigma_{\mathrm{proof}}$, $\varepsilon_{\mathrm{tot}} \le \varepsilon$ ($\max \varepsilon_{\mathrm{tot}}/\varepsilon = 0.4319$), and $\delta_{\mathrm{tot}} \le \delta$ across 400 grid points including $Tq \ll \delta$. Exact-profile comparison transparently confirms RDP is tighter at $\varepsilon = 1$ ($1.10$ vs. $2.72$) while BBG+DRV stays $O(1)$ and beats RDP by $10.07\times$ at $\varepsilon = 10^{-3}$.
- **Exp 2B (Lemma 1(2) Grid):** Asserts $D_\lambda(\mu \| P) \le 42 \frac{\lambda q^2}{s^2}$ across 108 grid points up to $\lambda q = 1000 \gg 1$ (observed max ratio `0.5160 <= 42.0`).
- **Exp 2C (Proposition 4 Multi-Step Grid):** Asserts $\Pr_{\mu^{\otimes k}}[E] - e^\varepsilon \Pr_{P^{\otimes k}}[E] > 0.48$ across 75 grid points with $q \le 0.25, \varepsilon \le 1, k = \lceil 1/q \rceil$ (observed min gap `0.5990`), and illustrates null-probability inflation without truncation ($0.0034$ at $k = 1/q$ vs. $0.2913$ at $T = 100/q$ for $q = 10^{-3}, \varepsilon = 0.1$).
- **Exp 2D (Theorem 2 Multilevel Parameter Grid):** Asserts all 6 algebraic constraints (base $\beta \le 1$, top-level per-call privacy $\le \varepsilon$, squared privacy sum $\le \varepsilon^2$, top-level bias $\le 1/\kappa$, total queries $\le \max(\kappa^2, \kappa^{4/3}d^{2/3})$, and $T_3 \le n$) across 420 $(a, b)$ regime points with zero violations.
- **Exp 3A & 3B (End-to-End Empirical Illustrations):** Asserts 1D FKT uses $\le n$ queries with decreasing risk well below minimax scale; verifies ball-smoothing invariant $\beta(|w_1|)r/\sqrt{d} \approx \sqrt{2/\pi} \approx 0.798$; and illustrates Multi-D Phased DP-AC-SA ($d = 8$) using **exact Lemma 1(1) calibrated noise** (plus full-batch Gaussian when $B_i^{\mathrm{raw}} > n_i/2$), confirming monotonically decreasing excess risk tracking minimax scale (`0.124 -> 0.050 -> 0.015` for $n = 1024, 4096, 16384$).
- **Exp 4 (Formula Evaluation & Dominance Assertions):** Asserts Theorem 1 $\le$ KLL21 everywhere in $d \le \varepsilon^2 n^2$, Theorem 1 $\le$ Carmon23 uniformly for all $d$ when $\varepsilon \le n^{-1/15}$, and Theorem 2 $\le$ Carmon23 everywhere (shaving $1/\varepsilon$ off the second term), and tabulates exponents against corrected AFKT21, MN26 DP-SGD, KLL21, Carmon23, and MN26 LB.
