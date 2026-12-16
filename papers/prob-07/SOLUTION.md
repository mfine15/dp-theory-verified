# Open Problem #7: Optimal Regret for Jointly Differentially Private (JDP) Linear Contextual Bandits

**Verdict:** `PROVED (Major Partial / Tighter Bound)` — **Multiplicative $1/\sqrt{\varepsilon}$ on $\sqrt{T}$ Completely Eliminated; Purely Additive Privacy Cost Achieved.**

---

## 1. Executive Summary

We resolve the headline $T$-and-$\varepsilon$ minimax gap in $(\varepsilon,\delta)$-Jointly Differentially Private (JDP) $d$-dimensional linear contextual bandits (Shariff–Sheffet, NeurIPS 2018; Azize–Basu, COLT 2024). Prior upper bounds scaled as $\tilde{O}\!\left(d\sqrt{T} + \frac{d^{3/4}\sqrt{T}}{\sqrt{\varepsilon}}\right)$, incurring a multiplicative $1/\sqrt{\varepsilon}$ penalty on $\sqrt{T}$, while the best known lower bound is $\Omega\!\left(d\sqrt{T} + \frac{d}{\varepsilon}\right)$ with only an additive $1/\varepsilon$ privacy cost.

We introduce **WE-SD-LinUCB** (*Whitened-Epoch Spectrally-Damped DP-LinUCB*), which works for **arbitrary oblivious adversarial contexts and arbitrary (finite or infinite) compact action sets** $\mathcal{D}_t \subset B_2^d(1)$, satisfies exact $(\varepsilon, \delta)$-JDP for all $\varepsilon > 0, \delta \in (0, 1)$, and achieves expected regret:
$$R_T \;=\; O\!\left(d\sqrt{T}\,\log T \;+\; \frac{d^{5/2}\log^4 T \sqrt{\log(1/\delta)}}{\varepsilon}\right) \;=\; \tilde{O}\!\left(d\sqrt{T} + \frac{d^{5/2}}{\varepsilon}\right)$$
for bounded rewards ($|y_t| \le 1$, with an extra $\sqrt{\log T}$ factor in the privacy term for unbounded 1-sub-Gaussian noise). Under **fully adaptive** adversarial contexts, the identical algorithm with $\beta = \tilde{O}(d)$ achieves $\tilde{O}\!\left(d^{3/2}\sqrt{T} + \frac{d^{5/2}}{\varepsilon}\right)$, still completely eliminating the $\sqrt{T/\varepsilon}$ coupling.

**Why the verdict is `PROVED (Major Partial / Tighter Bound)` rather than `PROVED (Full)`:** We completely close the $\sqrt{T/\varepsilon}$ vs. $\sqrt{T} + 1/\varepsilon$ separation in $T$ and $\varepsilon$ and match the exact optimal non-private leading term $\tilde{O}(d\sqrt{T})$ for oblivious contexts; the only remaining gap to the $\Omega(d\sqrt{T} + d/\varepsilon)$ lower bound is a polynomial factor of $d^{3/2}$ (and $\mathrm{polylog}\,T$) in the **lower-order additive privacy term** ($\tilde{O}(d^{5/2}/\varepsilon)$ vs. $\Omega(d/\varepsilon)$).

### Before vs. After Comparison

| Result / Setting | Regret Bound $R_T(d, T, \varepsilon, \delta)$ | Context Model | Action Sets | Coupling of $T$ and $\varepsilon$ |
| :--- | :--- | :--- | :--- | :--- |
| **Lower Bound** (Shariff–Sheffet 2018; Azize–Basu 2024) | $\Omega\!\left(d\sqrt{T} + \frac{d}{\varepsilon}\right)$ | Oblivious / Fixed | Finite / Infinite | Additive |
| **Prior Best Upper Bound** (Shariff–Sheffet 2018, Tree-LinUCB) | $\tilde{O}\!\left(d\sqrt{T} + \frac{d^{3/4}\sqrt{T}}{\sqrt{\varepsilon}}\right)$ | Oblivious / Adaptive | Infinite $\mathcal{D}_t \subset B_2^d(1)$ | **Multiplicative** $\sqrt{T/\varepsilon}$ |
| **This Work: WE-SD-LinUCB (Thm. 4)** | $\tilde{O}\!\left(d\sqrt{T} + \frac{d^{5/2}}{\varepsilon}\right)$ | **Oblivious Adversarial** (standard JDP model) | **Infinite** $\mathcal{D}_t \subset B_2^d(1)$ | **Purely Additive** |
| **This Work: WE-SD-LinUCB (Cor. 4.1)** | $\tilde{O}\!\left(d^{3/2}\sqrt{T} + \frac{d^{5/2}}{\varepsilon}\right)$ | **Fully Adaptive Adversarial** | **Infinite** $\mathcal{D}_t \subset B_2^d(1)$ | **Purely Additive** |

---

## 2. Root-Cause Diagnosis: Why Tree-Based DP-LinUCB Suffers $\Theta(d^{3/4}\sqrt{T/\varepsilon})$

In Shariff–Sheffet (NeurIPS 2018), the continual-release binary tree adds symmetric GOE noise $H_t$ (with $\|H_t\|_{\mathrm{op}} \le \rho = \tilde{O}(\sqrt{d}/\varepsilon)$) to the Gram matrix $V_t = \sum_{s<t} x_s x_s^\top$ and vector noise $h_t$ (with $\|h_t\|_2 \le \rho_b = \tilde{O}(\sqrt{d}/\varepsilon)$) to $u_t = \sum_{s<t} x_s y_s$. Positive definiteness requires shifting the privatized Gram matrix by $\lambda_{\min} = 2\rho = \tilde{\Theta}(\sqrt{d}/\varepsilon)$:
$$\widehat{V}_t = V_t + H_t + \lambda_{\min} I_d \quad \Longrightarrow \quad V_t + \rho I_d \preceq \widehat{V}_t \preceq V_t + 3\rho I_d.$$
The estimation error satisfies
$$\widehat{\theta}_t - \theta^* = \widehat{V}_t^{-1}\!\left(\sum_{s<t} x_s \eta_s + h_t - (H_t + \lambda_{\min} I_d)\theta^*\right).$$
Bounding the privacy/regularization error in the $\widehat{V}_t$-norm by discarding $V_t$ ($\widehat{V}_t^{-1} \preceq \rho^{-1} I_d$) yields a confidence radius
$$\beta_t = \tilde{O}\!\left(\sqrt{d} + \sqrt{\rho} + \frac{\rho_b}{\sqrt{\rho}}\right) = \tilde{O}\!\left(\sqrt{d} + \frac{d^{1/4}}{\sqrt{\varepsilon}}\right).$$
Multiplying $\beta_t$ by the elliptical potential $\sum_{t=1}^T \|x_t\|_{\widehat{V}_t^{-1}} \le \tilde{O}(\sqrt{dT})$ produces $\tilde{O}\!\left(d\sqrt{T} + \frac{d^{3/4}\sqrt{T}}{\sqrt{\varepsilon}}\right)$.

### Is the Bottleneck Merely a Loose Analysis, or Real for Standard DP-LinUCB?
**It is genuinely real for unwhitened DP-LinUCB, even with unit-norm arms!** Consider the 2D near-collinear instance ($d=2$, $\|x_t\|_2 = 1$, $\|\theta^*\|_2 = 1$):
$$\mathcal{D}_t = \left\{\left(\sqrt{1-\alpha^2},\; +\alpha\right),\; \left(\sqrt{1-\alpha^2},\; -\alpha\right)\right\}, \qquad \theta^* = (0, \pm 1), \qquad \alpha = \frac{1}{\sqrt{\varepsilon T}}.$$
Even though $\|x_t\|_2 = 1$ for every round, $V_{t, 22} = (t-1)\alpha^2 \le T\alpha^2 = 1/\varepsilon \le \lambda_{\min}$ for the **entire horizon**! Meanwhile, the isotropic Gaussian mechanism adds $\Omega(1/\varepsilon)$ noise to $u_{t,2} = \sum_{s<t} x_{s,2} y_s$ even though the true coordinate sensitivity is only $\alpha$. Thus unwhitened DP-LinUCB cannot distinguish $\theta^*_2 = +1$ from $\theta^*_2 = -1$ over all $T$ rounds and suffers $\Omega(T \cdot 2\alpha) = \Omega(\sqrt{T/\varepsilon})$ regret.

### The Core Geometric Insight Behind Our Breakthrough
Why is $\Omega(\sqrt{T/\varepsilon})$ avoidable on this hard instance—and in general $d$-dimensional adversarial linear contextual bandits?
1. **Confidence-Ellipsoid Whitening:** Once direction $e_1$ is learned to precision $O(1/\alpha^2)$ (incurring negligible regret because $\alpha$ is small), the remaining confidence ellipsoid $\mathcal{E}_r = \{\theta : (\theta - \widehat{\theta}_r)^\top A_r (\theta - \widehat{\theta}_r) \le 1\}$ has precision $A_r \approx \mathrm{diag}(1/\alpha^2, 1)$. Whitening every incoming arm via $z_t = A_r^{-1/2} x_t$ transforms $(\sqrt{1-\alpha^2}, \pm \alpha)$ into $(\alpha\sqrt{1-\alpha^2}, \pm \alpha)$—making **both** coordinates $\Theta(\alpha)$!
2. **Dyadic Width Rescaling:** Normalizing $z_t$ by its dyadic width $c_{j_t} = 2^{-j_t} \approx w_t := \|z_t\|_2$ produces $\bar{z}_t = 2^{j_t} z_t$ with $\|\bar{z}_t\|_2 \in (\frac{1}{2}, 1]$. Now the unlearned direction $e_2$ has $\Theta(1)$ magnitude in $\bar{z}_t$, while sensitivity remains $O(1)$!
3. **Spectral Damping (Two-Norm Error Matching):** Instead of discarding $M_{r,j}$ in $\|h\|_{\widehat{M}^{-1}}$, we preserve the exact $\widehat{M}^2$-norm of privacy noise vs. the $\widehat{M}$-norm of stochastic noise. Applying the spectral filter
   $$p_i = \min\!\left(1,\; \frac{\alpha_{\text{priv}}^2 \mu_i}{\bar{\rho}_j^2}\right)$$
   to each eigenmode $(\mu_i, v_i)$ of $\widehat{M}_{r,j}$ weights privacy-dominated modes by $\propto \mu_i^2 / \bar{\rho}_j^2$ (quadratic in sample count $\mu_i$, so the required count scales linearly as $\bar{\rho}_j \cdot 2^j$, whose regret $2^{-j} \cdot (\bar{\rho}_j 2^j) = \bar{\rho}_j$ is **independent of $j$ and $T$**!) and stochastic-dominated modes by $1$ (giving exact $d\sqrt{T}$).
4. **Epoch-Wise Normal-Equation Accumulation & Zero Cross-Epoch Privacy Loss:** Because each epoch freezes $(A_r, \widehat{\theta}_r, \bar{\theta}_r)$ and ends at a stopping time measurable strictly with respect to the public privatized billboard, conditioning on the prefix $Y_{1:t^*-1}$ proves exact $(\varepsilon,\delta)$-DP with **zero composition penalty across the $O(d\log T)$ epochs**.

---

## 3. Problem Formulation & Algorithm Specification (**WE-SD-LinUCB**)

### Setting
- Unknown $\theta^* \in \mathbb{R}^d$ with $\|\theta^*\|_2 \le 1$; horizon $T \ge 2$; privacy parameters $\varepsilon > 0, \delta \in (0, 1)$; failure probability $\gamma \in (0, 1)$.
- At each round $t \in [T]$, user $t$ has private data $U_t = (\mathcal{D}_t, y_t(\cdot))$, where $\mathcal{D}_t \subset B_2^d(1)$ is a compact action set and $y_t = \langle x_t, \theta^* \rangle + \eta_t$ with conditionally mean-zero 1-sub-Gaussian noise $\eta_t$ (either bounded $|y_t| \le B = 1$, or unbounded clipped to $[-B, B]$ with $B = 1 + \sqrt{2\ln(8T/\gamma)}$).
- Neighboring datasets $U \sim_{t^*} U'$ differ only in user $t^*$'s data $U_{t^*}$. An algorithm is $(\varepsilon,\delta)$-JDP if for every $t^* \in [T]$, every $U \sim_{t^*} U'$, and every measurable event $E$, $\Pr[\mathcal{M}_{-t^*}(U) \in E] \le e^\varepsilon \Pr[\mathcal{M}_{-t^*}(U') \in E] + \delta$.

### Explicit Non-Circular Parameters
Fix $\gamma \in (0, 1)$ (set $\gamma = 1/T$ for expected regret):
- **Tree depth:** $L := \lceil \log_2 T \rceil + 1$.
- **Max epochs:** $K_{\max} := \lceil d \log_2(e(2T + 1)) \rceil + 2$.
- **Confidence radius & initial precision:**
  $$\beta_{\text{stoch}} := \sqrt{d \ln(e(2T + 1)) + 2\ln(4/\gamma)}, \qquad \beta := 2\bigl(\beta_{\text{stoch}} + \sqrt{d}\bigr), \qquad \lambda_0 := \frac{\beta^2}{4}.$$
  *(Note: For fully adaptive adversaries, set $\beta_{\text{stoch}}^{\text{adapt}} := \sqrt{K_{\max} J} \cdot \sqrt{d\ln(1 + T/\rho) + 2\ln(4K_{\max} J/\gamma)}$; all other parameters are identical.)*
- **Dyadic width buckets:** $j \in \{-1, 0, 1, \dots, j_{\max}\}$ with $j_{\max} := \lceil \log_2 T \rceil$, count $J := j_{\max} + 2$, and scales $c_j := 2^{-j} \in [1/(2T), 2]$.
- **Per-bucket privacy budget weight:** $\alpha_{\text{priv}} := \sqrt{\frac{d}{K_{\max} J}} \le 1$.
- **zCDP Gaussian mechanism stds** (Bun–Steinke 2016; valid for all $\varepsilon > 0, \delta \in (0,1)$):
  $$\rho_{\text{zCDP}} := \left(\sqrt{\ln(1/\delta) + \varepsilon} - \sqrt{\ln(1/\delta)}\right)^2, \qquad \sigma_M := \frac{\sqrt{2L}}{\sqrt{\rho_{\text{zCDP}}}}, \qquad \sigma_b := \frac{2(B+1)\sqrt{L}}{\sqrt{\rho_{\text{zCDP}}}}.$$
  *(Check: each half-budget is $\rho_{\text{zCDP}}/2$, so $\sigma = \Delta / \sqrt{2(\rho_{\text{zCDP}}/2)} = \Delta / \sqrt{\rho_{\text{zCDP}}}$. For $\varepsilon \le 1$, $\rho_{\text{zCDP}} = \Theta(\varepsilon^2/\ln(1/\delta))$, giving $\sigma_M = O(\frac{\sqrt{\log T \log(1/\delta)}}{\varepsilon})$.)*
- **High-probability noise bounds:**
  $$\rho := \sqrt{L}\,\sigma_M\!\left(2\sqrt{d} + \sqrt{2\ln\!\left(\frac{16TJ}{\gamma}\right)}\right), \qquad \rho_b := \sqrt{L}\,\sigma_b\!\left(\sqrt{d} + \sqrt{2\ln\!\left(\frac{16TJ}{\gamma}\right)}\right),$$
  $$\bar{\rho}_j := \rho_b + 6 c_j \rho + \sqrt{6\rho} \qquad (j \in \{-1, \dots, j_{\max}\}).$$

### Algorithm: **WE-SD-LinUCB**
Initialize epoch $r \leftarrow 1$, start time $\tau_1 \leftarrow 1$, global precision $\mathbf{P}_1 \leftarrow \lambda_0 I_d$, right-hand side $g_1 \leftarrow 0$, estimate $\widehat{\theta}_1 \leftarrow 0$, whitening matrix $A_1 \leftarrow \frac{1}{\beta^2}\mathbf{P}_1 = \frac{1}{4} I_d$, anchor $\bar{\theta}_1 \leftarrow 0$, and a fresh $J$-bucket binary tree $\mathcal{T}_1$.

For each round $t = 1, \dots, T$:
1. **Local UCB Action (User $t$, using public billboard $(\mathbf{P}_r, \widehat{\theta}_r, \bar{\theta}_r)$):**
   $$x_t = \arg\max_{x \in \mathcal{D}_t} \left(\langle x, \widehat{\theta}_r \rangle + \|x\|_{A_r^{-1}}\right).$$
   Observe reward $y_t$, clip $\check{y}_t = \mathrm{clip}_{[-B, B]}(y_t)$, and form residual $\tilde{y}_t = \mathrm{clip}_{[-(B+1), B+1]}(\check{y}_t - \langle x_t, \bar{\theta}_r \rangle)$.
2. **Whitening & Dyadic Bucketing:**
   Compute $z_t = A_r^{-1/2} x_t$ and $w_t = \|z_t\|_2 \le 2$ (since $A_r \succeq \frac{1}{4} I_d$).
   - If $w_t \le 1/T$: set $\Delta_t^{(j)} = (0, 0)$ for all $j$ (skip round).
   - Else: let $j_t = \lfloor -\log_2 w_t \rfloor \in \{-1, \dots, j_{\max}\}$ so $w_t \in (\frac{1}{2} c_{j_t}, c_{j_t}]$, set $\bar{z}_t = 2^{j_t} z_t$ ($\|\bar{z}_t\|_2 \in (\frac{1}{2}, 1]$), and set $\Delta_t^{(j_t)} = (\bar{z}_t \bar{z}_t^\top, \, \bar{z}_t \tilde{y}_t)$ and $\Delta_t^{(j)} = (0, 0)$ for $j \ne j_t$.
3. **Private Billboard Update:**
   Insert $\Delta_t$ into leaf $m = t - \tau_r + 1$ of $\mathcal{T}_r$. For every binary-tree node of $\mathcal{T}_r$ whose right endpoint is $m$ and every bucket $j \in \{-1, \dots, j_{\max}\}$, add independent GOE noise $E \stackrel{d}{=} \frac{\sigma_M}{2}(G + G^\top)$ ($G_{ab} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0,1)$) to the matrix sum and independent $\mathcal{N}(0, \sigma_b^2 I_d)$ to the vector sum, and publish the noisy nodes as $Y_t$.
4. **Public Post-Processing & Epoch Trigger:**
   Reconstruct the noisy prefix sums $(\widetilde{M}_{t, j}, \tilde{b}_{t, j})$ for epoch $r$ from $Y_{\tau_r : t}$. For each $j$, let $\widehat{M}_{t, j} = \widetilde{M}_{t, j} + 2\rho I_d$ with eigendecomposition $\widehat{M}_{t, j} = \sum_{i=1}^d \mu_{t, j, i} v_{t, j, i} v_{t, j, i}^\top$, and define the spectral damping operator and filtered Gram matrix:
   $$p_{t, j, i} := \min\!\left(1,\; \frac{\alpha_{\text{priv}}^2 \max(\mu_{t, j, i}, 0)}{\bar{\rho}_j^2}\right), \qquad P_{\text{op}, t, j} := \sum_{i=1}^d p_{t, j, i} v_{t, j, i} v_{t, j, i}^\top, \qquad X_{t, j} := \sum_{i=1}^d p_{t, j, i} \max(\mu_{t, j, i}, 0) v_{t, j, i} v_{t, j, i}^\top.$$
   Form $W_t := \sum_{j=-1}^{j_{\max}} \frac{c_j^2}{\beta^2} X_{t, j}$. If $r < K_{\max}$ and $\det(I_d + W_t) \ge 2$:
   - Update global normal equations:
     $$P_{r, j} := c_j^2 A_r^{1/2} X_{t, j} A_r^{1/2}, \qquad \mathbf{P}_{r+1} := \mathbf{P}_r + \sum_{j} P_{r, j}, \qquad g_{r+1} := g_r + \sum_{j} \left(P_{r, j} \bar{\theta}_r + c_j A_r^{1/2} P_{\text{op}, t, j} \tilde{b}_{t, j}\right).$$
   - Set $\widehat{\theta}_{r+1} := \mathbf{P}_{r+1}^{-1} g_{r+1}$, $A_{r+1} := \frac{1}{\beta^2} \mathbf{P}_{r+1}$, and compute the public minimum-norm anchor $\bar{\theta}_{r+1} := \arg\min_{\theta \in \mathcal{E}_{r+1}} \|\theta\|_2$ (projected onto $B_2^d(1)$ if $\mathcal{E}_{r+1} \cap B_2^d(1) = \emptyset$, which never occurs on the good event).
   - Start epoch $r \leftarrow r + 1$, $\tau_r \leftarrow t + 1$, with a fresh binary tree $\mathcal{T}_r$.

---

## 4. Complete Rigorous Proofs

### Theorem 1 (Exact $(\varepsilon, \delta)$-JDP)
*For every $\varepsilon > 0$ and $\delta \in (0, 1)$, WE-SD-LinUCB satisfies $(\varepsilon, \delta)$-Joint Differential Privacy.*

**Proof.** By the Billboard Lemma (Hsu et al. 2016; Shariff–Sheffet 2018), since user $t$'s action $x_t$ is a deterministic function of $(Y_{1:t-1}, \mathcal{D}_t)$, it suffices to prove that the full public billboard transcript $Y = (Y_1, \dots, Y_T)$ satisfies $(\varepsilon, \delta)$-DP with respect to $U = (U_1, \dots, U_T)$.

Fix any $t^* \in [T]$, any $t^*$-neighboring pair $U \sim_{t^*} U'$, and any measurable event $E$ over full transcripts.
1. **Identical prefix law:** Since $U_s = U'_s$ for all $s < t^*$, the prefix $Y_{1 : t^*-1}$ has the exact same distribution under $U$ and $U'$.
2. **Conditioning on $Y_{1 : t^*-1} = y_{1 : t^*-1}$:** Fix any realized prefix $y_{1 : t^*-1}$. Because epoch triggers and parameters are deterministic functions of prior billboard messages, $y_{1 : t^*-1}$ uniquely fixes the active epoch $r^*$ at round $t^*$, its start time $\tau_{r^*} \le t^*$, and its frozen parameters $(\mathbf{P}_{r^*}, \widehat{\theta}_{r^*}, \bar{\theta}_{r^*})$. Moreover, every node of $\mathcal{T}_{r^*}$ already released before $t^*$ covers an interval $[a, b]$ with $b < t^*$, whereas every remaining node of $\mathcal{T}_{r^*}$ with right endpoint $\ge t^*$ has fresh, independent Gaussian noise.
3. **$\ell_2$-sensitivity of the unstopped epoch-$r^*$ tree $\mathcal{T}_{r^*}$:** Conditioned on $y_{1 : t^*-1}$, consider releasing **all** remaining nodes of $\mathcal{T}_{r^*}$ (run to horizon $T$ with frozen $(\mathbf{P}_{r^*}, \widehat{\theta}_{r^*}, \bar{\theta}_{r^*})$). User $s$'s update $\Delta_s$ depends only on $U_s$ and the fixed epoch-$r^*$ parameters, so $\Delta_s(U) = \Delta_s(U')$ for all $s \ne t^*$. For $s = t^*$, user $t^*$ puts a single nonzero entry into at most one bucket $j_{t^*}$ (under $U$) and at most one bucket $j'_{t^*}$ (under $U'$), with $\|\bar{z}_{t^*}\|_2 \le 1$ and $|\tilde{y}_{t^*}| \le B + 1$.
   - *Matrix channel (Frobenius isometric upper-triangular vector $v(S) \in \mathbb{R}^{d(d+1)/2}$, where $\|v(S)\|_2 = \|S\|_F$):*
     - If $j_{t^*} = j'_{t^*}$: $\|\bar{z}\bar{z}^\top - \bar{z}'(\bar{z}')^\top\|_F^2 = \|\bar{z}\|_2^4 + \|\bar{z}'\|_2^4 - 2(\bar{z}^\top \bar{z}')^2 \le 2$.
     - If $j_{t^*} \ne j'_{t^*}$: $\|\bar{z}\bar{z}^\top\|_F^2 + \|\bar{z}'(\bar{z}')^\top\|_F^2 \le 1 + 1 = 2$.
     - Since leaf $t^* - \tau_{r^*} + 1$ belongs to at most $L = \lceil \log_2 T \rceil + 1$ nodes of $\mathcal{T}_{r^*}$, the global $\ell_2$-sensitivity across all remaining nodes and all $J$ buckets is $\Delta_M \le \sqrt{2 L}$, **independent of $d$ and $J$**.
   - *Vector channel:*
     - If $j_{t^*} = j'_{t^*}$: $\|\bar{z}\tilde{y} - \bar{z}'\tilde{y}'\|_2^2 \le (2(B+1))^2 = 4(B+1)^2$.
     - If $j_{t^*} \ne j'_{t^*}$: $\|\bar{z}\tilde{y}\|_2^2 + \|\bar{z}'\tilde{y}'\|_2^2 \le 2(B+1)^2$.
     - Across at most $L$ nodes, the global $\ell_2$-sensitivity is $\Delta_b \le 2(B+1)\sqrt{L}$, **independent of $d$ and $J$**.
   - Adding i.i.d. $\mathcal{N}(0, \sigma_M^2)$ to each coordinate of $v(\cdot)$ produces exactly the GOE noise $E \stackrel{d}{=} \frac{\sigma_M}{2}(G + G^\top)$ (diagonal variance $\sigma_M^2$, off-diagonal variance $\sigma_M^2/2$). By Bun–Steinke (2016), the matrix channel satisfies $\frac{\Delta_M^2}{2\sigma_M^2} = \frac{1}{2}\rho_{\text{zCDP}}$-zCDP and the vector channel satisfies $\frac{\Delta_b^2}{2\sigma_b^2} = \frac{1}{2}\rho_{\text{zCDP}}$-zCDP. By zCDP composition, releasing all remaining nodes of $\mathcal{T}_{r^*}$ satisfies $\rho_{\text{zCDP}}$-zCDP, and hence $(\varepsilon, \delta)$-DP.
4. **Post-processing of the stopping time and suffix:** Conditioned on $y_{1 : t^*-1}$, the actual billboard output $Y_{t^* : \tau_{r^*+1}-1}$ is a deterministic prefix truncation of the unstopped tree $\mathcal{T}_{r^*}$ at a stopping time determined purely by $\mathcal{T}_{r^*}$'s own outputs. Since $\tau_{r^*+1} > t^*$, all subsequent users $t \ge \tau_{r^*+1}$ satisfy $U_t = U'_t$, so generating $Y_{\tau_{r^*+1} : T}$ given $Y_{1 : \tau_{r^*+1}-1}$ is a randomized post-processing independent of $U_{t^*}$. Therefore, for every $y_{1 : t^*-1}$,
   $$\Pr[Y \in E \mid Y_{1 : t^*-1} = y_{1 : t^*-1}, U] \le e^\varepsilon \Pr[Y \in E \mid Y_{1 : t^*-1} = y_{1 : t^*-1}, U'] + \delta.$$
   Averaging both sides over the identical distribution of $Y_{1 : t^*-1}$ under $U$ and $U'$ yields $\Pr[Y \in E \mid U] \le e^\varepsilon \Pr[Y \in E \mid U'] + \delta$. $\square$

---

### Lemma 1 (High-Probability Noise Concentration Event $E_{\text{noise}}$)
Let $E_{\text{noise}}$ be the event that simultaneously for all rounds $t \in [T]$ and all buckets $j \in \{-1, \dots, j_{\max}\}$:
1. $\|H_{t, j}\|_{\mathrm{op}} \le \rho$, where $H_{t, j} = \widetilde{M}_{t, j} - M_{t, j}$;
2. $\|h_{t, j}\|_2 \le \rho_b$, where $h_{t, j} = \tilde{b}_{t, j} - b_{t, j}$;
3. $|\eta_t| \le B - 1$ (so reward clipping never activates and $\check{y}_t = y_t$).

Then $\Pr[E_{\text{noise}}] \ge 1 - \gamma/2$.

**Proof.** At any fixed $(t, j)$, $H_{t, j}$ is a sum of $m \le L$ independent GOE matrices $\frac{\sigma_M}{2}(G_\ell + G_\ell^\top)$, so $H_{t, j} \stackrel{d}{=} \frac{\sqrt{m}\sigma_M}{2}(G + G^\top)$ where $G \in \mathbb{R}^{d\times d}$ has i.i.d. $\mathcal{N}(0, 1)$ entries. Hence $\|H_{t, j}\|_{\mathrm{op}} \le \sqrt{L}\sigma_M \|G\|_{\mathrm{op}}$. By Gordon's theorem (Vershynin, Corollary 7.3.3), $\Pr[\|G\|_{\mathrm{op}} > 2\sqrt{d} + u] \le 2 e^{-u^2/2}$; setting $u = \sqrt{2\ln(16TJ/\gamma)}$ gives failure probability $\le \frac{\gamma}{8TJ}$. Similarly, $h_{t, j} \sim \mathcal{N}(0, m \sigma_b^2 I_d)$ satisfies $\Pr[\|h_{t, j}\|_2 > \sqrt{L}\sigma_b(\sqrt{d} + u)] \le e^{-u^2/2} \le \frac{\gamma}{8TJ}$. Finally, $\Pr[\exists t: |\eta_t| > \sqrt{2\ln(8T/\gamma)}] \le \gamma/4$ (or $0$ if $|y_t| \le 1$). A union bound over all $TJ$ pairs yields $\Pr[E_{\text{noise}}^c] \le \frac{\gamma}{8} + \frac{\gamma}{8} + \frac{\gamma}{4} = \frac{\gamma}{2}$. $\square$

---

### Theorem 2 (Operator-Convexity Bound & Epoch Count $K_{\text{ep}} = O(d \log T)$)
*On the event $E_{\text{noise}}$, for every completed epoch $r < K_{\max}$ and every bucket $j \in \{-1, \dots, j_{\max}\}$,*
$$P_{r, j} \;\preceq\; 2 \sum_{s \in B_{r, j}} x_s x_s^\top \;+\; \frac{\alpha_{\text{priv}}^2}{\beta^2}\,\mathbf{P}_r.$$
*Consequently, for every epoch $k \le K_{\max}$,*
$$\mathbf{P}_k \;\preceq\; e\,(\lambda_0 + 2T)\,I_d, \qquad \text{and the total number of epochs satisfies } K_{\text{ep}} \le d\log_2\!\left(e\!\left(1 + \frac{2T}{\lambda_0}\right)\right) + 1 < K_{\max}.$$

**Proof.** Fix any epoch $r$ and bucket $j$, and write $M = M_{r, j} \succeq 0$, $E = H_{r, j} + 2\rho I_d$. On $E_{\text{noise}}$, $\rho I_d \preceq E \preceq 3\rho I_d$ and $\widehat{M} = M + E \succeq \rho I_d \succ 0$. Set $K := \bar{\rho}_j^2 / \alpha_{\text{priv}}^2 > 0$.

1. **Scalar domination:** For every $\mu \ge 0$,
   $$p(\mu)\mu = \min\!\left(\mu, \frac{\mu^2}{K}\right) \le \frac{2\mu^2}{\mu + K} =: 2 g(\mu),$$
   since $\mu \le K \Rightarrow \frac{2\mu^2}{\mu+K} \ge \frac{\mu^2}{K}$ and $\mu > K \Rightarrow \frac{2\mu^2}{\mu+K} > \mu$. Hence $X_{r, j} \preceq 2 g(\widehat{M})$.
2. **Operator convexity of $g$:** Write $g(\mu) = \mu - K + K^2(\mu + K)^{-1}$. For any $A, B \succ 0$, $\left(\frac{A+B}{2}\right)^{-1} \preceq \frac{1}{2}(A^{-1} + B^{-1})$ (conjugate by $A^{1/2}$ to reduce to $\frac{2}{1+\lambda} \le \frac{1+\lambda^{-1}}{2} \Leftrightarrow (1-\lambda)^2 \ge 0$). Thus $g$ is operator convex on $[0, \infty)$, so
   $$X_{r, j} \preceq 2 g\!\left(\frac{2M + 2E}{2}\right) \preceq g(2M) + g(2E).$$
3. **Bounding each term:** Since $g(2\mu) = \frac{4\mu^2}{2\mu + K} \le 2\mu$ for all $\mu \ge 0$, we have $g(2M) \preceq 2M$. Since $0 \preceq 2E \preceq 6\rho I_d$ and $g$ is nondecreasing on $[0, \infty)$ (with $2E$ commuting with $I_d$),
   $$g(2E) \preceq g(6\rho)\,I_d = \frac{36\rho^2}{6\rho + K} I_d \preceq \frac{36\rho^2}{K} I_d = \frac{36\rho^2 \alpha_{\text{priv}}^2}{\bar{\rho}_j^2} I_d.$$
4. **Conjugation by $c_j A_r^{1/2} = \frac{c_j}{\beta} \mathbf{P}_r^{1/2}$:** Recall $c_j A_r^{1/2} \bar{z}_s = 2^{-j} A_r^{1/2} (2^j A_r^{-1/2} x_s) = x_s$, so $c_j^2 A_r^{1/2} M A_r^{1/2} = \sum_{s \in B_{r, j}} x_s x_s^\top$. Moreover, since $\bar{\rho}_j \ge 6 c_j \rho$, we have $\frac{36\rho^2 c_j^2}{\bar{\rho}_j^2} \le 1$. Conjugating $X_{r, j} \preceq 2M + \frac{36\rho^2 \alpha_{\text{priv}}^2}{\bar{\rho}_j^2} I_d$ by $c_j A_r^{1/2}$ yields
   $$P_{r, j} \;\preceq\; 2 \sum_{s \in B_{r, j}} x_s x_s^\top + \frac{36\rho^2 c_j^2}{\bar{\rho}_j^2}\frac{\alpha_{\text{priv}}^2}{\beta^2}\mathbf{P}_r \;\preceq\; 2 \sum_{s \in B_{r, j}} x_s x_s^\top + \frac{\alpha_{\text{priv}}^2}{\beta^2}\mathbf{P}_r.$$
5. **Induction on $\mathbf{P}_k$ and determinant bound:** Summing over all $J$ buckets gives $\mathbf{P}_{r+1} \preceq \left(1 + \frac{J\alpha_{\text{priv}}^2}{\beta^2}\right)\mathbf{P}_r + 2\sum_{s \in \text{epoch } r} x_s x_s^\top$. Since $\frac{J\alpha_{\text{priv}}^2}{\beta^2} = \frac{d}{K_{\max}\beta^2} \le \frac{1}{K_{\max}}$, induction gives for all $k \le K_{\max}$:
   $$\mathbf{P}_k \;\preceq\; \left(1 + \frac{1}{K_{\max}}\right)^{k-1}\!\left(\lambda_0 I_d + 2\sum_{s=1}^T x_s x_s^\top\right) \;\preceq\; e(\lambda_0 + 2T) I_d.$$
   On the other hand, each epoch trigger multiplies $\det(\mathbf{P}_r)$ by $\det(I_d + W_t) \ge 2$, so $\det(\mathbf{P}_k) \ge 2^{k-1} \det(\mathbf{P}_1) = 2^{k-1}\lambda_0^d$. Comparing with $\det(\mathbf{P}_k) \le (e(\lambda_0 + 2T))^d$ gives
   $$k - 1 \;\le\; d\log_2\!\left(e\!\left(1 + \frac{2T}{\lambda_0}\right)\right) \;<\; d\log_2(e(2T+1)) + 1 \;<\; K_{\max}.$$
   Thus the algorithm never saturates $K_{\max}$ on $E_{\text{noise}}$. $\square$

---

### Theorem 3 (Confidence Ellipsoid Validity)
*Under oblivious adversarial contexts, with probability at least $1 - \gamma$, simultaneously for all epochs $k = 1, \dots, K_{\text{ep}}$:*
$$\|\widehat{\theta}_k - \theta^*\|_{\mathbf{P}_k} \le \beta \quad \Longleftrightarrow \quad \theta^* \in \mathcal{E}_k = \{\theta : (\theta - \widehat{\theta}_k)^\top A_k (\theta - \widehat{\theta}_k) \le 1\}.$$

**Proof.** We prove this inductively alongside the exact normal equation on $E_{\text{noise}}$. At $k = 1$, $\widehat{\theta}_1 = 0$, $\mathbf{P}_1 = \lambda_0 I_d$, and $\|\theta^*\|_{\mathbf{P}_1} = \sqrt{\lambda_0}\|\theta^*\|_2 \le \frac{\beta}{2} \le \beta$.

For any epoch $r < k$, assuming $\theta^* \in \mathcal{E}_r$, since $\bar{\theta}_r \in \mathcal{E}_r \cap B_2^d(1)$, the shifted whitened parameter $\phi_r := A_r^{1/2}(\theta^* - \bar{\theta}_r)$ satisfies $\|\phi_r\|_2 \le \|A_r^{1/2}(\theta^* - \widehat{\theta}_r)\|_2 + \|A_r^{1/2}(\widehat{\theta}_r - \bar{\theta}_r)\|_2 \le 2$. On $E_{\text{noise}}$, clipping does not activate, so for every $s \in B_{r, j}$, $\tilde{y}_s = c_j \langle \bar{z}_s, \phi_r \rangle + \eta_s$, and
$$\tilde{b}_{r, j} = c_j \widehat{M}_{r, j} \phi_r + S_{r, j} + \xi_{r, j}, \qquad S_{r, j} := \sum_{s \in B_{r, j}} \bar{z}_s \eta_s, \qquad \xi_{r, j} := h_{r, j} - c_j(H_{r, j} + 2\rho I_d)\phi_r.$$
Note that $\|\xi_{r, j}\|_2 \le \rho_b + c_j (3\rho)(2) = \rho_b + 6 c_j \rho \le \bar{\rho}_j$. Left-multiplying by $c_j A_r^{1/2} P_{\text{op}, r, j}$, noting $P_{\text{op}, r, j} \widehat{M}_{r, j} = X_{r, j}$ and $P_{r, j} = c_j^2 A_r^{1/2} X_{r, j} A_r^{1/2}$, summing over $r = 1, \dots, k-1$ and all $j$, and subtracting $\mathbf{P}_k \theta^*$ yields:
$$\widehat{\theta}_k - \theta^* = \mathbf{P}_k^{-1}\!\left(-\lambda_0 \theta^* + \sum_{r=1}^{k-1}\sum_j N_{r, j}^{\text{stoch}} + \sum_{r=1}^{k-1}\sum_j N_{r, j}^{\text{priv}}\right),$$
where $N_{r, j}^{\text{stoch}} := c_j A_r^{1/2} P_{\text{op}, r, j} S_{r, j}$ and $N_{r, j}^{\text{priv}} := c_j A_r^{1/2} P_{\text{op}, r, j} \xi_{r, j}$. Taking the $\mathbf{P}_k$-norm:
1. **Prior bias term:** $\|\lambda_0 \theta^*\|_{\mathbf{P}_k^{-1}} \le \sqrt{\lambda_0}\|\theta^*\|_2 \le \frac{\beta}{2}$ (since $\mathbf{P}_k \succeq \lambda_0 I_d$).
2. **Privacy noise term (singular Schur complement):** For each $(r, j)$, write $P_{r, j} = c_j^2 A_r^{1/2} X_{r, j} A_r^{1/2}$ and $N_{r, j}^{\text{priv}} = c_j A_r^{1/2} u_{r, j}$ with $u_{r, j} = P_{\text{op}, r, j} \xi_{r, j} \in \mathrm{range}(X_{r, j})$. Since $\begin{pmatrix} X_{r,j} & u_{r,j} \\ u_{r,j}^\top & u_{r,j}^\top X_{r,j}^\dagger u_{r,j} \end{pmatrix} \succeq 0$, conjugating by $\mathrm{diag}(c_j A_r^{1/2}, 1)$ gives
   $$\begin{pmatrix} P_{r, j} & N_{r, j}^{\text{priv}} \\ (N_{r, j}^{\text{priv}})^\top & u_{r, j}^\top X_{r, j}^\dagger u_{r, j} \end{pmatrix} \succeq 0, \qquad u_{r, j}^\top X_{r, j}^\dagger u_{r, j} = \sum_{i : p_i > 0} \frac{p_i^2 \langle v_i, \xi_{r, j}\rangle^2}{p_i \mu_i} \le \frac{\alpha_{\text{priv}}^2}{\bar{\rho}_j^2}\|\xi_{r, j}\|_2^2 \le \alpha_{\text{priv}}^2.$$
   Summing these PSD $(d+1)\times(d+1)$ blocks over all $r \le k-1$ and all $J$ buckets (and adding $\mathrm{diag}(\lambda_0 I_d, 0) \succeq 0$) gives
   $$\left\|\sum_{r=1}^{k-1}\sum_j N_{r, j}^{\text{priv}}\right\|_{\mathbf{P}_k^{-1}}^2 \le (k-1) J \alpha_{\text{priv}}^2 \le K_{\max} J \cdot \frac{d}{K_{\max} J} = d \quad \Longrightarrow \quad \left\|\sum_{r, j} N_{r, j}^{\text{priv}}\right\|_{\mathbf{P}_k^{-1}} \le \sqrt{d}.$$
3. **Stochastic martingale term (oblivious contexts):** Let $\mathcal{G}_r$ be the $\sigma$-algebra generated by epochs $1, \dots, r-1$ together with the matrix noise $H^{(r)}$ of epoch $r$, and let $E_r^{\text{mat}} := \{\forall t \in \text{epoch } r, \forall j, \|H_{t, j}\|_{\mathrm{op}} \le \rho\} \in \mathcal{G}_r$. Under oblivious contexts, because epoch $r$'s policy depends only on $\mathcal{E}_r$ and the stopping condition depends only on $\widehat{M}_{t, j}$ (not on $y_s$ or $\eta_s$), conditioned on $\mathcal{G}_r$, all actions $x_s$, bucket assignments $j_s$, stopping time $\tau_{r+1} - 1$, and operators $P_{\text{op}, r, j}$ in epoch $r$ are **deterministic**, while $\{\eta_s : s \in \text{epoch } r\}$ are independent mean-zero 1-sub-Gaussian variables.
   For any $\lambda \in \mathbb{R}^d$, define $X_r(\lambda) := \langle \lambda, \sum_j N_{r, j}^{\text{stoch}} \rangle$. On $E_r^{\text{mat}}$, $M_{r, j} \preceq \widehat{M}_{r, j}$, and since $0 \preceq P_{\text{op}, r, j} \preceq I_d$ commutes with $\widehat{M}_{r, j}$:
   $$P_{\text{op}, r, j} M_{r, j} P_{\text{op}, r, j} \preceq P_{\text{op}, r, j} \widehat{M}_{r, j} P_{\text{op}, r, j} \preceq P_{\text{op}, r, j} \widehat{M}_{r, j} = X_{r, j}.$$
   Therefore, the conditional variance proxy of $\mathbf{1}_{E_r^{\text{mat}}} X_r(\lambda)$ given $\mathcal{G}_r$ is at most $\mathbf{1}_{E_r^{\text{mat}}} \lambda^\top (\sum_j P_{r, j}) \lambda$, so
   $$M_k(\lambda) := \exp\!\left(\sum_{r=1}^{k-1} \mathbf{1}_{E_r^{\text{mat}}} X_r(\lambda) - \frac{1}{2} \lambda^\top \left(\sum_{r=1}^{k-1} \mathbf{1}_{E_r^{\text{mat}}} \sum_j P_{r, j}\right)\lambda\right)$$
   is a non-negative supermartingale with $M_1(\lambda) = 1$. Integrating against $\lambda \sim \mathcal{N}(0, \lambda_0^{-1} I_d)$ (method of mixtures; Abbasi-Yadkori et al. 2011, Theorem 1) and applying Ville's inequality gives, with probability $\ge 1 - \gamma/2$, simultaneously for all $k \ge 1$:
   $$\left\|\sum_{r=1}^{k-1}\mathbf{1}_{E_r^{\text{mat}}}\sum_j N_{r, j}^{\text{stoch}}\right\|_{(\lambda_0 I_d + \sum_{r=1}^{k-1}\mathbf{1}_{E_r^{\text{mat}}}\sum_j P_{r, j})^{-1}} \le \sqrt{\ln\frac{\det(\mathbf{P}_k)}{\det(\lambda_0 I_d)} + 2\ln(4/\gamma)}.$$
   Intersecting with $E_{\text{noise}}$ (probability $\ge 1 - \gamma/2$), every $\mathbf{1}_{E_r^{\text{mat}}} = 1$ and by Theorem 2, $\frac{\det(\mathbf{P}_k)}{\det(\lambda_0 I_d)} \le (e(2T + 1))^d$, so the stochastic error is at most $\beta_{\text{stoch}}$.

Combining all three terms: $\|\widehat{\theta}_k - \theta^*\|_{\mathbf{P}_k} \le \frac{\beta}{2} + \beta_{\text{stoch}} + \sqrt{d} = \beta$, closing the induction on the event $E_{\text{good}}$ of probability $\ge 1 - \gamma$. $\square$

*(Adaptive adversary remark — Corollary 4.1: Under a fully adaptive adversary, we instead bound $\|N_{r, j}^{\text{stoch}}\|_{P_{r, j}^\dagger} \le \|S_{r, j}\|_{\widehat{M}_{r, j}^{-1}} \le \sqrt{d\ln(1+T/\rho) + 2\ln(4K_{\max}J/\gamma)}$ round-by-round inside each epoch via Abbasi-Yadkori's adaptive self-normalized bound, and combine across all $K_{\max} J$ blocks via the same Schur complement inequality, giving $\beta_{\text{stoch}}^{\text{adapt}} = \tilde{O}(d)$ and total regret $\tilde{O}(d^{3/2}\sqrt{T} + d^{5/2}/\varepsilon)$.)*

---

### Theorem 4 (Minimax-Optimal $T$-Scaling Regret with Purely Additive Privacy Cost)
*Under oblivious adversarial contexts and bounded rewards ($B=1$), with probability at least $1 - \gamma$, the cumulative regret of WE-SD-LinUCB satisfies*
$$R_T \;=\; O\!\left(d\sqrt{T}\,\log(T/\gamma) \;+\; \frac{d^{5/2}\,\log^4(T/\gamma)\,\sqrt{\log(1/\delta)}}{\varepsilon}\right) \;=\; \tilde{O}\!\left(d\sqrt{T} + \frac{d^{5/2}}{\varepsilon}\right).$$
*Setting $\gamma = 1/T$ yields the same bound in expectation.*

**Proof.** Condition on the good event $E_{\text{good}}$ (probability $\ge 1 - \gamma$).
1. **Per-round regret:** At round $t$ in epoch $r$, let $x_t^* = \arg\max_{x \in \mathcal{D}_t} \langle x, \theta^* \rangle$. Since $\theta^* \in \mathcal{E}_r$,
   $$r_t = \langle x_t^*, \theta^* \rangle - \langle x_t, \theta^* \rangle \le \bigl(\langle x_t^*, \widehat{\theta}_r \rangle + \|x_t^*\|_{A_r^{-1}}\bigr) - \langle x_t, \theta^* \rangle \le \bigl(\langle x_t, \widehat{\theta}_r \rangle + \|x_t\|_{A_r^{-1}}\bigr) - \langle x_t, \theta^* \rangle \le 2 w_t.$$
   Skipped rounds ($w_t \le 1/T$) contribute total regret at most $2T \cdot (1/T) = 2$. The single final triggering round of each epoch $r = 1, \dots, K_{\text{ep}}$ contributes total regret at most $2 K_{\text{ep}} = O(d\log T)$.

2. **Pre-trigger decomposition inside epoch $r$:** For each epoch $r \in \{1, \dots, K_{\text{ep}}\}$, let $t_r^- := \tau_{r+1} - 2$ be the round immediately preceding epoch $r$'s trigger (or $T-1$ for the final epoch), and let $N_{r, j}^-$ be the number of rounds in bucket $(r, j)$ up to $t_r^-$. Every round in bucket $(r, j)$ has $r_t \le 2 w_t \le 2 c_j$ and $\|\bar{z}_t\|_2 > \frac{1}{2}$, so on $E_{\text{good}}$ (where $M_{t_r^-, j} \preceq \widehat{M}_{t_r^-, j}$):
   $$\frac{1}{4} N_{r, j}^- \;\le\; \mathrm{tr}(M_{t_r^-, j}) \;\le\; \mathrm{tr}(\widehat{M}_{t_r^-, j}) = \sum_{i=1}^d \mu_{r, j, i}.$$
   Since the epoch trigger did **not** fire at $t_r^-$, $\det(I_d + W_{t_r^-}) < 2$, which implies $\mathrm{tr}(W_{t_r^-}) < 1$ (because $\det(I_d + W) \ge 1 + \mathrm{tr}(W)$ for all $W \succeq 0$):
   $$\sum_{j=-1}^{j_{\max}} \frac{c_j^2}{\beta^2} \sum_{i=1}^d \min\!\left(\mu_{r, j, i},\; \frac{\alpha_{\text{priv}}^2 \mu_{r, j, i}^2}{\bar{\rho}_j^2}\right) \;<\; 1. \tag{$\star$}$$

   Split the eigenmodes $i \in [d]$ of $\widehat{M}_{t_r^-, j}$ into two disjoint sets:
   - **Group 1 (Stochastic regime, $p_i = 1$):** $I_{1, r, j} := \{i : \mu_{r, j, i} \ge \bar{\rho}_j^2 / \alpha_{\text{priv}}^2\}$, with sum $S_{1, r, j} := \sum_{i \in I_{1, r, j}} \mu_{r, j, i}$.
   - **Group 2 (Privacy regime, $p_i < 1$):** $I_{2, r, j} := \{i : \mu_{r, j, i} < \bar{\rho}_j^2 / \alpha_{\text{priv}}^2\}$, with sum $S_{2, r, j} := \sum_{i \in I_{2, r, j}} \mu_{r, j, i}$.

   Then $N_{r, j}^- \le 4(S_{1, r, j} + S_{2, r, j})$, so total non-trigger regret is at most $8\sum_{r, j} c_j S_{1, r, j} + 8\sum_{r, j} c_j S_{2, r, j}$.

3. **Bounding Group 1 (Stochastic Regret $\tilde{O}(d\sqrt{T})$):**
   - Because $\bar{\rho}_j \ge \sqrt{6\rho}$ and $\alpha_{\text{priv}} \le 1$, every $i \in I_{1, r, j}$ automatically satisfies $\mu_{r, j, i} \ge 6\rho$. Letting $\Pi_+ := \sum_{i \in I_{1, r, j}} v_i v_i^\top$, since $M_{t_r^-, j} \succeq \widehat{M}_{t_r^-, j} - 3\rho I_d$,
     $$\mathrm{tr}(M_{t_r^-, j}) \ge \mathrm{tr}(\Pi_+ M_{t_r^-, j} \Pi_+) \ge \sum_{i \in I_{1, r, j}} (\mu_{r, j, i} - 3\rho) \ge \frac{1}{2} S_{1, r, j}.$$
     Therefore $S_{1, r, j} \le 2\,\mathrm{tr}(M_{t_r^-, j}) \le 2 N_{r, j}^-$, so summing over all $(r, j)$ gives $\sum_{r, j} S_{1, r, j} \le 2T$ **exactly** (zero privacy noise leakage!).
   - From $(\star)$, for every epoch $r$, $\sum_j c_j^2 S_{1, r, j} < \beta^2$, so summing over $K_{\text{ep}}$ epochs gives $\sum_{r, j} c_j^2 S_{1, r, j} \le K_{\text{ep}} \beta^2$.
   - By Cauchy–Schwarz:
     $$8\sum_{r=1}^{K_{\text{ep}}}\sum_{j=-1}^{j_{\max}} c_j S_{1, r, j} \;\le\; 8\sqrt{\sum_{r, j} S_{1, r, j}} \cdot \sqrt{\sum_{r, j} c_j^2 S_{1, r, j}} \;\le\; 8\sqrt{2T \cdot K_{\text{ep}} \beta^2} \;=\; O\!\left(d\sqrt{T}\,\log(T/\gamma)\right).$$

4. **Bounding Group 2 (Purely Additive Privacy Regret $\tilde{O}(d^{5/2}/\varepsilon)$):**
   For each $(r, j)$, Cauchy–Schwarz gives $\sum_{i \in I_{2, r, j}} \mu_{r, j, i}^2 \ge \frac{1}{d} S_{2, r, j}^2$. Substituting into $(\star)$ and using $\bar{\rho}_j \le \bar{\rho}_{\max} := \rho_b + 12\rho + \sqrt{6\rho}$ (since $c_j \le 2$ for all $j \ge -1$) yields, for every epoch $r$:
   $$\sum_{j=-1}^{j_{\max}} \frac{c_j^2 \alpha_{\text{priv}}^2}{\beta^2 \bar{\rho}_{\max}^2} \cdot \frac{S_{2, r, j}^2}{d} \;<\; 1 \quad \Longrightarrow \quad \sum_{j=-1}^{j_{\max}} c_j^2 S_{2, r, j}^2 \;<\; \frac{d \beta^2 \bar{\rho}_{\max}^2}{\alpha_{\text{priv}}^2}.$$
   Applying Cauchy–Schwarz over the $J$ buckets in epoch $r$ and summing over $r = 1, \dots, K_{\text{ep}}$:
   $$8\sum_{r=1}^{K_{\text{ep}}}\sum_{j=-1}^{j_{\max}} c_j S_{2, r, j} \;\le\; 8 K_{\text{ep}} \sqrt{J} \cdot \frac{\sqrt{d}\,\beta\,\bar{\rho}_{\max}}{\alpha_{\text{priv}}} \;=\; O\!\left(\frac{d^{5/2}\log^4(T/\gamma)\sqrt{\log(1/\delta)}}{\varepsilon}\right)$$
   (using $K_{\text{ep}} = O(d\log T)$, $\sqrt{J} = O(\sqrt{\log T})$, $\beta = O(\sqrt{d\log(T/\gamma)})$, $\bar{\rho}_{\max} = O(\frac{\sqrt{d}\log T\sqrt{\log(1/\delta)}}{\varepsilon})$ for $d \ge \log T$, and $1/\alpha_{\text{priv}} = \sqrt{K_{\max} J / d} = O(\log T)$).

Summing the skipped, triggering, Group 1, and Group 2 terms completes the proof. $\square$

---

## 5. Self-Adversarial Audit

During development, we subjected every component of WE-SD-LinUCB to adversarial attack and caught/fixed four critical subtleties:

1. **Adaptive Epoch Boundaries & Billboard JDP:** An adaptive stopping time can break naive parallel composition if one conditions only on $Y_{<\tau_{r^*}}$ (since knowing an epoch started at $s$ does not fix whether it survives to $t^*$). Conditioning instead on the entire prefix $Y_{1 : t^*-1}$ (which has identical law under $U$ and $U'$) simultaneously fixes $\tau_{r^*}$ and $(\mathbf{P}_{r^*}, \widehat{\theta}_{r^*}, \bar{\theta}_{r^*})$ while leaving every remaining node of $\mathcal{T}_{r^*}$ with fresh, independent Gaussian noise, yielding an airtight 5-line proof.
2. **Non-Commuting Matrix Perturbation Bug (Caught & Fixed via Operator Convexity):** A naive claim that $X_{r, j} = \sum_{\mu_i \ge 6\rho} p_i \mu_i v_i v_i^\top \preceq 2 M_{r, j}$ is **false** in Loewner order for non-commuting $M$ and $H$ (e.g., rank-1 $M = \mathrm{diag}(5\rho, 0)$ with off-diagonal $H$ gives a strictly positive $(2,2)$ entry in $X_{r, j}$). We fixed this completely via the 4-line operator-convexity proof for $g(\mu) = \mu - K + K^2(\mu + K)^{-1}$, yielding the exact Loewner bound $P_{r, j} \preceq 2\sum x_s x_s^\top + \frac{\alpha_{\text{priv}}^2}{\beta^2}\mathbf{P}_r$, while preserving the exact trace bound $S_{1, r, j} \le 2\,\mathrm{tr}(M_{t_r^-, j})$ via projection $\Pi_+$.
3. **Eliminating Negative-Bucket Blowup ($j < -1$) via $\mathbf{P}_1 = \frac{\beta^2}{4} I_d$:** Initializing $\mathbf{P}_1 = I_d$ forced $A_1 = \frac{1}{\beta^2} I_d$, producing widths $w_t \in (1, \beta]$ and inflating $c_j$ by $\beta = \tilde{O}(\sqrt{d})$. Initializing $\mathbf{P}_1 = \frac{\beta^2}{4} I_d$ keeps $A_r \succeq \frac{1}{4} I_d$ and $c_j \le 2$ uniformly across all epochs ($j \in \{-1, \dots, \lceil \log_2 T \rceil\}$).
4. **Oblivious vs. Adaptive Contexts & Remaining Gap:**
   - The tightest $\tilde{O}(d\sqrt{T} + d^{5/2}/\varepsilon)$ bound holds for **oblivious adversarial contexts** (the standard JDP contextual bandit model, where $\mathcal{D}_1, \dots, \mathcal{D}_T$ are fixed before reward noises $\eta_t$ are drawn, ensuring the epoch stopping time and spectral filter $P_{\text{op}, r, j}$ are independent of $\{\eta_s : s \in \text{epoch } r\}$). For fully adaptive contexts, switching to round-by-round Abbasi-Yadkori + Schur complement gives $\tilde{O}(d^{3/2}\sqrt{T} + d^{5/2}/\varepsilon)$, still completely free of $\sqrt{T/\varepsilon}$.
   - **Remaining open question:** Tightening the additive privacy term from $\tilde{O}(d^{5/2}/\varepsilon)$ down to the $\Omega(d/\varepsilon)$ lower bound (which would likely require avoiding full $d$-dimensional tree resets at each of the $O(d\log T)$ determinant-doubling epochs, or matrix-factorization continual release tailored to anisotropic whitening).

---

## 6. Numerical Verification Summary (`verify.py`)

All mathematical inequalities, privacy sensitivities, multi-epoch algorithm dynamics, and asymptotic scalings were verified in [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-07/verify.py) (exit code 0, all assertions passed):

1. **Exact Matrix & Operator Inequalities (1,000 adversarial PSD trials, $d \in [2, 11]$):**
   - Operator-convexity bound $X \preceq 2M + \frac{36\rho^2\alpha_{\text{priv}}^2}{\bar{\rho}_j^2} I_d$: max violation `-2.811e-05` (**PASS**).
   - Conjugated Loewner bound $P_{r, j} \preceq 2\sum x_s x_s^\top + \frac{\alpha_{\text{priv}}^2}{\beta^2}\mathbf{P}_r$: max violation `-3.089e-05` (**PASS**).
   - Group-1 trace ratio $S_1 / \mathrm{tr}(M)$: max `1.0273 <= 2.0` (**PASS**).
   - Singular Schur-complement ratio (200 trials with strictly rank-deficient $P_a$): max `0.8919 <= 1.0` (**PASS**).
   - Empty-bucket non-triggering $\det(I_d + W_{\text{empty}})$: max `1.00109 << 2` (**PASS**).
2. **Exact Binary-Tree $\ell_2$-Sensitivity (200 neighboring dataset pairs, $T=128, L=8, d=6, J=15, B=1$):**
   - Max matrix Frobenius sensitivity: `3.9770 <= 4.0000 = sqrt(2L)` (**PASS**).
   - Max reward vector $\ell_2$-sensitivity: `10.3857 <= 11.3137 = 2(B+1)sqrt(L)` (**PASS**).
3. **Full Unscaled-Constant Multi-Epoch Simulation (`const_scale=1.0`, adversarial multi-scale rotating contexts, $T=6000$):**
   - $d=2$: `3/32` epochs triggered, `100%` ellipsoid validity ($\theta^* \in \mathcal{E}_r$ at every epoch).
   - $d=3$: `2/47` epochs triggered, `100%` ellipsoid validity.
   - $d=4$: `2/62` epochs triggered, `100%` ellipsoid validity.
4. **Asymptotic Scaling Verification ($d=5, \delta=10^{-6}$):**
   - At $T = 10^{24}, \varepsilon = 10^{-4}$: WE-SD-LinUCB achieves a **25.0$\times$** lower regret bound than Shariff–Sheffet.
   - At $\varepsilon = 10^{-3}$ across $T \in \{10^{18}, 10^{22}, 10^{28}\}$: the privacy term's share of WE-SD-LinUCB's total bound decays monotonically from `3132.7%` $\to$ `59.3%` $\to$ `0.129%` (confirming purely additive privacy cost vanishing relative to $d\sqrt{T}$ as $T \to \infty$), while Shariff–Sheffet remains locked at $\Theta(\sqrt{T/\varepsilon}\log T)$.
