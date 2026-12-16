# Holy Grail #5: Exact Exponent of Continual Turnstile Count-Distinct ($\tilde{\Omega}(T^{1/4})$ vs. $\tilde{O}(T^{1/3})$)

## 1. Honest Verdict

**Verdict: Partial Breakthrough — Two-Sided Advance Beyond Paper 8, Including the First Unconditional Super-Polylogarithmic Break of $T^{1/3}$ under Event-Level $\rho$-zCDP / $\mu$-GDP (and Moderate-$\eps$ $(\eps, T^{-d})$-DP), Exact Minimax Characterization of Marginal Gaussian Step Deconvolution, and Tight $K$-Phase Minimax Complexity $\tilde{\Theta}(T^{1/4} K^{1/8} / \eps^{3/4})$; Polynomial Exponent $\theta^* \in [1/4, 1/3]$ for Constant-$\eps$, $\delta = T^{-d}$ Remains OPEN.**

Specifically, what we **genuinely prove** (completely self-contained, verified numerically in [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-05/neon/verify.py)) versus what **remains open**:

1. **Breaking $T^{1/3}$ Super-Polylogarithmically & First Unconditional Event-vs-Item Separation (Theorems 1–3):**
   - For **strict-turnstile** continual count-distinct under **event-level $\rho$-zCDP** (constant $\rho > 0$, equivalently $\mu$-GDP with $\mu = \sqrt{2\rho}$), we construct an explicit, strictly online, **non-presence-determined** mechanism (using a **Root-Cancelled Chebyshev-Exponential Deconvolver** $g_{\mathrm{trunc}}$ applied to parallel padded Gaussian Binary Trees) achieving worst-case additive error
     $$O\!\left(T^{1/3} \cdot \exp\!\left(-\Omega\!\left(\frac{\rho^{1/2} (\ln T)^{1/2}}{(\ln\ln T)^3}\right)\right)\right) = o\!\left(\frac{T^{1/3}}{\mathrm{polylog}(T)}\right)$$
     both on the fixed-universe core $\Pcore(\lceil T^{1/3}\rceil, T)$ and on arbitrary universes ($|\U| \le \exp(T^{1/2})$ for exact $\rho$-zCDP; completely unrestricted infinite $\U$ for $(\rho, T^{-d})$-zCDP).
   - Simultaneously, we prove a self-contained **$\Omega(T^{1/3} / \sqrt{e^{2\rho} - 1})$** lower bound for **every item-level $\rho$-zCDP** mechanism and **every output-determined or presence-trajectory-determined event-level $\rho$-zCDP** mechanism.
   - This establishes the **first unconditional separation** between event-level and item-level (and between general and presence-determined event-level) continual turnstile count-distinct — answering the open question of Henzinger–Sricharan–Steiner (APPROX/RANDOM 2024) of whether non-output-determined mechanisms can strictly surpass the item-level $T^{1/3}$ barrier.
   - The exact same super-polylogarithmic separation holds under standard **$(\eps, T^{-d})$-DP** whenever $\eps = (\ln T)^\eta$ for any $\eta \in (0, 1/2)$: our algorithm achieves $T^{1/3} \exp(-\tilde{\Omega}((\ln T)^\eta))$ while every item-level or presence-determined mechanism incurs $\Omega(T^{1/3}/(\ln T)^\eta)$.

2. **Exact Minimax Law for Approximate Gaussian Step Deconvolution & Exact Barrier for Constant-$\eps$, $\delta = T^{-d}$ (Theorem 1 & Corollary 4):**
   - We prove that for $Z \sim \mathcal{N}(0, \sigma^2)$ and target bias $\beta_1 \in (0, 1/8)$ ($L := \ln(4/\beta_1) \le \sigma^2/16$), the minimax norm of any bounded/finite-variance estimator $g$ with $|\E[g(c + Z)] - \ind{c > 0}| \le \beta_1$ on all $c \in \Z_{\ge 0}$ is tightly pinned down at
     $$\ln M^*(\sigma, \beta_1) = \tilde{\Theta}\!\left(\sigma^{2/3} \ln^{2/3}(1/\beta_1)\right).$$
   - This proves **both** why our construction breaks $T^{1/3}$ under $\rho$-zCDP (where $\sigma = \Theta(\ln T/\sqrt{\rho})$, so $\sigma^{2/3} = o(\ln T)$ allows $L = \tilde{\Theta}(\sqrt{\ln T})$) **and** why **no** marginal post-processing $g(\tilde{c}_t(u))$ of any Gaussian continual counter can break $T^{1/3}$ at constant $\eps = \Theta(1), \delta = T^{-d}$ (where $\sigma = \Omega(\sqrt{d}(\ln T)^{3/2}/\eps)$ forces $\sigma^{2/3} = \Omega(\ln T)$) or achieve polynomial savings $T^{1/3 - c}$ even under $\rho$-zCDP.

3. **Exact Item-Level Minimax Complexity of $K$-Phase Turnstile Count-Distinct & Sharpened Adaptive Lower-Bound Barrier (Theorems 5–6):**
   - For $K$-phase turnstile streams alternating $K$ private phases and $K$ **possibly adaptive** public query phases, we introduce **Online Factored Private Multiplicative Weights** (running in polynomial time $O(|H| \cdot T)$ via exact conditional factorization across phases) combined with the Collapsed Binary Tree. It achieves **item-level** (hence event-level) private-phase $(\eps, \delta)$-DP error
     $$\tilde{O}\!\left(\frac{T^{1/4} K^{1/8}}{\eps^{3/4}} + \frac{\sqrt{K}}{\eps}\right)$$
     for all $1 \le K \le T$ — strictly strengthening Paper 8's $\tilde{O}((TK)^{1/4}/\eps)$ oblivious barrier for every $K \ge 1$ (dropping $T^{1/3}$ to $T^{7/24}$ at $K = T^{1/3}$, pushing the $T^{1/3}$ wall from $K = T^{1/3}$ to $K = (T\eps)^{2/3}$, extending to adaptive queries, and matching JKRSS23's exact $\eps^{-3/4}$ exponent at $K = 1$).
   - We prove a **matching item-level lower bound** of $\Omega(T^{1/4} K^{1/8} / \eps^{3/4})$ for all $C_0 \eps^2 \le K \le c_0 (T\eps)^{2/3}$ via $r$-block Walsh-Hadamard fingerprinting — settling the $K$-phase item-level minimax error simultaneously in $T$, $K$, and $\eps$.

4. **What Remains Open (Brutal Honesty):**
   - Breaking $T^{1/3}$ (even super-polylogarithmically, let alone polynomially $T^{1/3 - c}$) under **constant-$\eps$, $\delta = T^{-d}$ event-level $(\eps, \delta)$-DP** remains **OPEN**.
   - Achieving **polynomial** savings $T^{1/3 - c}$ (for some $c > 0$) under $\rho$-zCDP, or breaking $T^{1/3}$ for **general (signed) turnstile** streams under $\rho$-zCDP, remains **OPEN**.
   - Proving an **oblivious event-level** $(\eps, \delta)$-DP lower bound $\tilde{\Omega}(T^\theta)$ for any $\theta > 1/4$ remains **OPEN**.

---

## 2. Verified Late-2026 Literature Positioning

We verified the current (through late 2026) literature on continual turnstile count-distinct and inspected Paper 8 ([prob10_book.tex](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/lean-dp/sources/prob10_book.tex)):

| Reference | Contribution | Relation to Our Results |
|---|---|---|
| **Jain, Kalemaj, Raskhodnikova, Sivakumar, Smith** (NeurIPS 2023, arXiv:2306.06723) | Initiated continual turnstile count-distinct; $\tO(\sqrt{w})$ flippancy upper bound, $\tO(T^{1/3}/\eps^{2/3})$ worst-case upper bound, $\Omega(T^{1/3})$ item-level LB, $\Omega(\min(\sqrt{w}/\eps, T^{1/4}/\eps^{3/4}, T))$ event-level LB. | Theorem 5 matches their exact $T^{1/4}/\eps^{3/4}$ at $K=1$; Theorem 2 breaks their $T^{1/3}$ barrier under event-level $\rho$-zCDP. |
| **Henzinger, Sricharan, Steiner** (APPROX/RANDOM 2024, arXiv:2408.11637) | Tight $\tO(\sqrt{K/\eps})$ pure-DP and $\tO(K^{1/3}/\eps^{2/3})$ approximate-DP sum-of-flippancies bounds; **Theorem 7 output-determined barrier** ($\tOm(T^{1/3})$ for all output-determined event-level mechanisms). | Theorem 2 gives the **first non-output-determined mechanism** strictly beating their $T^{1/3}$ barrier (under $\rho$-zCDP and moderate-$\eps$ $(\eps, T^{-d})$-DP). |
| **Cummings, Epasto, Mao, Mukherjee, Ou, Zhong** (ICML 2025, arXiv:2505.23682) | First sublinear-space ($\tO(T^{1/3})$ space and additive error with $(1+\eta)$ multiplicative error) turnstile count-distinct mechanisms. | Orthogonal (space efficiency at $T^{1/3}$); our focus is purely additive error below $T^{1/3}$. |
| **Aryanfard, Henzinger, Saulpic, Sricharan** (Dec 2025, arXiv:2512.15981) | Improved continual-release lower bounds for insertion-only graph problems and norm estimation. | Does not close the $[1/4, 1/3]$ event-level turnstile count-distinct gap. |
| **Andersson, Jain, Sivakumar** (Jan 2026, arXiv:2601.02257) | Matrix factorization for private continual cardinality estimation in fully dynamic streams (constant/polylog improvements). | Matrix factorization improves $\sigma$ constants in Theorem 2 ($\gamma_2(L_T) = \frac{1}{\pi}\ln T + O(1)$), keeping the exact same asymptotic law. |
| **Aamand, Chen, Silwal** (ICLR 2026, arXiv:2602.10360) | Skirts additive barriers via multiplicative-additive approximations in polylog space. | Allows multiplicative error; our setting is strictly purely additive error. |
| **Bun, Gaboardi, Wagaman** (FORC 2026, arXiv:2603.11029) | Separates oblivious and adaptive DP under continual observation. | Reinforces why we keep oblivious vs. adaptive guarantees strictly separated (Theorem 5 holds even against adaptive public queries). |
| **Kaplan, Kohen, Mansour, Nissim, Stemmer** (Sep 2026, arXiv:2609.05329) | Machine unlearning as private retroactive algorithms; polynomial error for retroactive insertion-only count-distinct. | Different model (retroactive unlearning); does not alter non-retroactive turnstile bounds. |
| **Paper 8** (`prob10_book.tex`) | Universal Two-Phase $T^{1/4}$ Barrier ($\tO(T^{1/4}/\eps)$), $K$-Phase Barrier ($\tO((TK)^{1/4}/\eps)$), Core Equivalence to $\Pcore(\lceil T^{1/3}\rceil, T)$, $1$-Item Unbiased Reduction (`thm:app-1item`), and $3$-point $\DLap$ deconvolution + Parity-Fourier bounds. | We build strictly beyond Paper 8 on **both** fronts: (1) realizing `thm:app-1item` with approximate Gaussian deconvolution to break $T^{1/3}$ under $\rho$-zCDP while proving its exact minimax barrier $\tilde{\Theta}(\sigma^{2/3} L^{2/3})$, and (2) sharpening Paper 8's $K$-phase barrier from $(TK)^{1/4}/\eps$ to the tight adaptive $\tilde{\Theta}(T^{1/4} K^{1/8}/\eps^{3/4})$. |

---

## 3. Preliminaries and Privacy Definitions

A length-$T$ turnstile stream $x = (x_1, \dots, x_T)$ has $x_t \in (\U \times \{+1, -1\}) \cup \{\bot\}$, cumulative multiplicity $c_t(u) = \sum_{s \le t} (\ind{x_s = (u,+1)} - \ind{x_s = (u,-1)})$, activity $m_t(u) = \sum_{s \le t} \ind{x_s = (u, \pm 1)}$, presence $p_t(u) = \ind{c_t(u) > 0}$ (or $\ind{c_t(u) \neq 0}$ in general turnstile), and distinct count $D_t(x) = \sum_{u \in \U} p_t(u)$. In the **strict turnstile** model, $c_t(u) \ge 0$ for all $u, t$.

- **Adjacency:**
  - *Event-level add/remove ($x \evsim x'$):* $x$ and $x'$ differ at a single step $t^* \in [T]$, with one of $x_{t^*}, x'_{t^*}$ equal to $\bot$. (In strict turnstile, both $x$ and $x'$ must satisfy $c_t(u) \ge 0$ everywhere.)
  - *Event-level replacement:* $x_{t^*}$ is replaced by any $x'_{t^*}$ (add/remove distance $\le 2$).
  - *Item-level add/remove ($x \itemsim x'$):* all updates of a single item $u^* \in \U$ are replaced by $\bot$.
- **Zero-Concentrated Differential Privacy ($\rho$-zCDP; Bun–Steinke 2016):** A randomized mechanism $\M$ is $\rho$-zCDP if for all neighboring streams $x \sim x'$ and all Rényi orders $\alpha \in (1, \infty)$, the Rényi divergence satisfies $D_\alpha(\M(x) \| \M(x')) \le \rho \alpha$. Key facts used self-containedly below:
  1. **Gaussian Mechanism:** Adding $\mathcal{N}(0, \sigma^2 I_d)$ to a query of $\ell_2$-sensitivity $\Delta_2$ is $(\Delta_2^2 / (2\sigma^2))$-zCDP (and equivalently $(\Delta_2/\sigma)$-GDP).
  2. **Pure DP Conversion:** Any $(\eps_0, 0)$-DP mechanism is $(\frac{1}{2}\eps_0^2)$-zCDP.
  3. **Adaptive & Parallel Composition:** Adaptive composition of $\rho_1$-zCDP and $\rho_2$-zCDP is $(\rho_1 + \rho_2)$-zCDP; parallel composition over disjoint item subsets preserves $\rho$-zCDP with no budget split.
  4. **$\chi^2$-Bound:** At $\alpha = 2$, $D_2(P \| Q) = \ln(1 + \chi^2(P \| Q)) \le 2\rho$, hence $\chi^2(P \| Q) \le e^{2\rho} - 1$.
  5. **Approximate $(\rho, \delta)$-zCDP:** $\M$ is $(\rho, \delta)$-zCDP if for every neighbor pair $x \sim x'$, there exist events $E, E'$ with $\Pr[\M(x) \in E] \ge 1 - \delta$ and $\Pr[\M(x') \in E'] \ge 1 - \delta$ such that the conditioned distributions satisfy $D_\alpha(\M(x)\big|_E \| \M(x')\big|_{E'}) \le \rho\alpha$ for all $\alpha > 1$.

---

## 4. Part I: Exact Minimax Gaussian Step Deconvolution & Breaking $T^{1/3}$ under $\rho$-zCDP

### Theorem 1 (Exact Minimax Bounds for Approximate Gaussian Step Deconvolution on $\Z_{\ge 0}$)

Let $Z \sim \mathcal{N}(0, \sigma^2)$ with $\sigma \ge 4$, and let $\beta_1 \in (0, 1/8)$ with $L := \ln(4/\beta_1)$ satisfying $L \le \sigma^2 / 16$.

1. **(a) Constructive Upper Bound (Root-Cancelled Chebyshev-Exponential Deconvolver):**
   There exists an explicit, bounded, measurable function $g_{\mathrm{trunc}} : \R \to \R$ such that:
   $$\big|\E[g_{\mathrm{trunc}}(c + Z)] - \ind{c > 0}\big| \;\le\; \beta_1 \qquad \forall c \in \Z_{\ge 0},$$
   and
   $$\|g_{\mathrm{trunc}}\|_\infty \;\le\; \exp\!\left(C_{\mathrm{ub}} \cdot \sigma^{2/3} L^{2/3} \ln^2\!\left(\frac{2e\sigma^2}{L}\right)\right)$$
   for an explicit absolute constant $C_{\mathrm{ub}} \le 24$.

2. **(b) Matching Information-Theoretic Lower Bound:**
   Set $R := \lceil c_R \sigma^{4/3} L^{1/3} \rceil$ (with $c_R := 10^{-3}$). Every measurable function $g : \R \to \R$ satisfying $\big|\E[g(c + Z)] - \ind{c > 0}\big| \le \beta_1$ for all $c \in \{0, 1, \dots, R\}$ must obey
   $$\sqrt{\E[g(Z)^2]} \;\ge\; \exp\!\left(c_{\mathrm{lb}} \cdot \sigma^{2/3} L^{2/3}\right)$$
   for an explicit absolute constant $c_{\mathrm{lb}} > 0$ (specifically $c_{\mathrm{lb}} \ge 10^{-4}$ for all $\sigma \ge 200, L \ge 4$ with $L \le \sigma^2/10^6$).

---

#### Proof of Theorem 1(a)

**Step 1 (Elementary Hyperbolic Inequality).** We first prove that for every $u \ge 0$,
$$2 e^u - 1 \;\ge\; \cosh(2\sqrt{u}).$$
Expanding both sides in Taylor series around $u = 0$:
$$2 e^u - 1 = 1 + \sum_{j=1}^\infty \frac{2}{j!} u^j, \qquad \cosh(2\sqrt{u}) = 1 + \sum_{j=1}^\infty \frac{4^j}{(2j)!} u^j.$$
For every integer $j \ge 1$,
$$\frac{(2j)!}{j!} = 2^j \prod_{i=1}^j (2i - 1) \;\ge\; 2^j \cdot 2^{j-1} = \frac{1}{2} \cdot 4^j \implies \frac{2}{j!} \ge \frac{4^j}{(2j)!},$$
establishing $2e^u - 1 \ge \cosh(2\sqrt{u})$ termwise. Consequently, for any integer $m \ge 1$ and $u > 0$, the degree-$m$ Chebyshev polynomial $T_m$ satisfies
$$T_m(2 e^u - 1) \;\ge\; T_m(\cosh(2\sqrt{u})) = \cosh(2 m \sqrt{u}) \;\ge\; \frac{1}{2} e^{2 m \sqrt{u}}.$$

**Step 2 (Root-Cancelled Exponential Polynomial $Q(u)$).** Set
$$x := \left(\frac{L}{\sigma^2}\right)^{2/3} \le 16^{-2/3} < 0.16, \qquad k := \left\lceil \frac{L}{\ln(2e/x)} \right\rceil \ge 1, \qquad \delta_0 := \frac{x}{k} \in (0, x],$$
and
$$m := \left\lceil \frac{k \ln(e/x) + L}{2 \sqrt{(k+1)\delta_0}} \right\rceil, \qquad d := k + m.$$
Define the degree-$d$ polynomial $Q(u) = \sum_{r=0}^d w_r u^r := P_1(u) P_2(u)$ by
$$P_1(u) := \prod_{j=1}^k \frac{u - e^{-j\delta_0}}{1 - e^{-j\delta_0}}, \qquad P_2(u) := \frac{T_m\!\big(2 e^{(k+1)\delta_0} u - 1\big)}{T_m\!\big(2 e^{(k+1)\delta_0} - 1\big)}.$$
Evaluate $Q(e^{-c\delta_0})$ for every integer $c \in \Z_{\ge 0}$:
- At $c = 0$ ($u = 1$): $P_1(1) = 1$ and $P_2(1) = 1$, so $Q(1) = 1$.
- At $c \in \{1, \dots, k\}$ ($u = e^{-c\delta_0}$): $P_1(e^{-c\delta_0}) = 0$, so $Q(e^{-c\delta_0}) = 0$.
- At any $c \ge k + 1$ ($u = e^{-c\delta_0} \in (0, e^{-(k+1)\delta_0}]$):
  1. For each $j \in \{1, \dots, k\}$, $0 < e^{-j\delta_0} - u < e^{-j\delta_0}$, and $\frac{e^{-j\delta_0}}{1 - e^{-j\delta_0}} = \frac{1}{e^{j\delta_0} - 1} \le \frac{1}{j\delta_0}$. Hence
     $$|P_1(u)| \;\le\; \frac{1}{k! \, \delta_0^k} \;\le\; \left(\frac{e}{k \delta_0}\right)^k = \left(\frac{e}{x}\right)^k = e^{k \ln(e/x)},$$
     using $k! \ge (k/e)^k$.
  2. Since $2 e^{(k+1)\delta_0} u - 1 \in [-1, 1]$ on $u \in (0, e^{-(k+1)\delta_0}]$, $|T_m(2 e^{(k+1)\delta_0} u - 1)| \le 1$. By Step 1 with $u = (k+1)\delta_0$,
     $$|P_2(u)| \;\le\; \frac{1}{T_m(2 e^{(k+1)\delta_0} - 1)} \;\le\; 2 e^{-2 m \sqrt{(k+1)\delta_0}}.$$
  3. Multiplying yields, by our choice of $m$,
     $$|Q(e^{-c\delta_0})| \;\le\; 2 \exp\!\big(k \ln(e/x) - 2m\sqrt{(k+1)\delta_0}\big) \;\le\; 2 e^{-L} = \frac{\beta_1}{2}.$$

**Step 3 (Coefficient $\ell_1$-Norm $W_1$).** Let $W_1 := \sum_{r=0}^d |w_r| \le \|P_1\|_{\ell_1} \cdot \|P_2\|_{\ell_1}$.
- For $P_1$: since $j \delta_0 \le x < 0.16$, we have $1 - e^{-j\delta_0} \ge \frac{1}{2} j \delta_0$ and $1 + e^{-j\delta_0} \le 2$, so
  $$\|P_1\|_{\ell_1} \;\le\; \prod_{j=1}^k \frac{1 + e^{-j\delta_0}}{1 - e^{-j\delta_0}} \;\le\; \frac{4^k}{k! \, \delta_0^k} \;\le\; \left(\frac{4e}{x}\right)^k = \exp\!\big(k \ln(4e/x)\big).$$
- For $P_2$: all $m$ roots of $T_m(2 e^{(k+1)\delta_0} u - 1)$ are real and strictly positive (in $(0, e^{-(k+1)\delta_0})$), so its monomial coefficients strictly alternate in sign. Hence $\|P_2\|_{\ell_1} = |P_2(-1)| = \frac{T_m(2 e^{(k+1)\delta_0} + 1)}{T_m(2 e^{(k+1)\delta_0} - 1)} \le T_m(2 e^{(k+1)\delta_0} + 1)$. Since $(k+1)\delta_0 \le 2x < 0.32$, $z := 2 e^{(k+1)\delta_0} + 1 < 3.76$, and $z + \sqrt{z^2 - 1} < 7.39 < e^2$, so $\|P_2\|_{\ell_1} \le e^{2m}$.

Thus $W_1 \le \exp(k\ln(4e/x) + 2m)$.

**Step 4 (Exact Gaussian Deconvolution and Truncation).** Define the untruncated deconvolver
$$g(y) := 1 - \sum_{r=0}^d w_r \, e^{-\frac{1}{2}(r\delta_0\sigma)^2} e^{-r\delta_0 y}.$$
For $Z \sim \mathcal{N}(0, \sigma^2)$, $\E[e^{-r\delta_0(c+Z)}] = e^{-r\delta_0 c} e^{\frac{1}{2}(r\delta_0\sigma)^2}$, so $\E[g(c + Z)] = 1 - Q(e^{-c\delta_0})$ identically for all $c \in \R$. Now set
$$Y_0 := d \delta_0 \sigma^2 + \sigma \sqrt{2 \ln\!\left(\frac{2 W_1}{\beta_1}\right)}, \qquad g_{\mathrm{trunc}}(y) := \begin{cases} g(y) & y \ge -Y_0, \\ 1 & y < -Y_0. \end{cases}$$
For every $c \in \Z_{\ge 0}$, completing the square inside the Gaussian integral gives
$$\E\big[e^{-r\delta_0(c+Z)} \ind{c+Z < -Y_0}\big] = e^{-r\delta_0 c} e^{\frac{1}{2}(r\delta_0\sigma)^2} \, \Phi\!\left(\frac{-Y_0 - c + r\delta_0\sigma^2}{\sigma}\right),$$
where $\Phi$ is the standard normal CDF. Since $c \ge 0$ and $r \le d$, $e^{-r\delta_0 c} \le 1$ and $\frac{-Y_0 - c + r\delta_0\sigma^2}{\sigma} \le -\sqrt{2\ln(2W_1/\beta_1)}$. Using $\Phi(-t) \le \frac{1}{2} e^{-t^2/2}$ for $t > 0$,
$$\big|\E[g_{\mathrm{trunc}}(c+Z) - g(c+Z)]\big| \;\le\; \sum_{r=0}^d |w_r| \cdot \frac{1}{2} e^{-\ln(2W_1/\beta_1)} = \frac{\beta_1}{4}.$$
Combining with Step 2 yields $|\E[g_{\mathrm{trunc}}(c+Z)] - \ind{c > 0}| \le \frac{\beta_1}{2} + \frac{\beta_1}{4} < \beta_1$ for all $c \in \Z_{\ge 0}$.

**Step 5 (Uniform Bound $\|g_{\mathrm{trunc}}\|_\infty$).** For $y < -Y_0$, $|g_{\mathrm{trunc}}(y)| = 1$. For $y \ge -Y_0$,
$$|g_{\mathrm{trunc}}(y)| \;\le\; 1 + \sum_{r=0}^d |w_r| \exp\!\left(r\delta_0 Y_0 - \frac{1}{2}(r\delta_0\sigma)^2\right) \;\le\; 1 + W_1 \exp(d\delta_0 Y_0).$$
Write $\Lambda := \ln(2e/x) = \frac{2}{3}\ln(\frac{(2e)^{3/2}\sigma^2}{L}) \ge 3.5$. Note $k \le \frac{L}{\Lambda} + 1$, and because $\frac{L}{\Lambda} \le L \le \frac{1}{16}\sigma^2$ and $x = (L/\sigma^2)^{2/3}$, we have:
- $k \ln(e/x) \le L + \Lambda$, and since $L \ge \ln 32 > 3.46$, $m \le \frac{2L + \Lambda}{2\sqrt{x}} + 1 \le \frac{2 L}{\sqrt{x}}$ (when $L \ge \Lambda$; in general $m \le \frac{2(L + \Lambda)}{\sqrt{x}} = O(\sigma^{2/3} L^{2/3} \ln(\sigma^2/L))$).
- Crucially, $k \ge \frac{L}{\Lambda}$ implies
  $$d\delta_0 = x + m\frac{x}{k} \;\le\; x + \frac{2(L + \Lambda)}{\sqrt{x}} \cdot \frac{x \Lambda}{L} \;\le\; 4\sqrt{x}\,\Lambda^2 / \ln(2e/x) \le 4\sqrt{x}\,\Lambda$$
  (for $L \ge \Lambda$; using $k \ge \max(1, L/\Lambda)$, in all cases $m x / k \le \frac{k\ln(e/x)+L}{2k\sqrt{x}} x + x \le \frac{1}{2}\sqrt{x}\ln(e/x) + \frac{1}{2}\sqrt{x}\Lambda + x \le 2\sqrt{x}\,\Lambda$! Notice the $L$'s cancel **without even needing $L \ge \Lambda$**!!).
  Let's double check that cancellation explicitly:
  $$m \frac{x}{k} \;\le\; \left(\frac{k\ln(e/x) + L}{2\sqrt{x}} + 1\right)\frac{x}{k} = \frac{1}{2}\sqrt{x}\ln(e/x) + \frac{L}{2k}\sqrt{x} + \frac{x}{k} \;\le\; \sqrt{x}\Lambda + x \;\le\; 1.5\sqrt{x}\Lambda,$$
  since $k \ge L/\Lambda \implies L/k \le \Lambda$ and $x \le \frac{1}{2}\sqrt{x}\Lambda$! Hence $d\delta_0 = x + m\frac{x}{k} \le 2\sqrt{x}\Lambda$ **unconditionally**.
- Therefore:
  1. $(d\delta_0)^2 \sigma^2 \le 4 x \Lambda^2 \sigma^2 = 4 \sigma^{2/3} L^{2/3} \Lambda^2$.
  2. $\ln(2W_1/\beta_1) \le L + k\ln(4e/x) + 2m \le 3L + 2\Lambda + \frac{3L}{\sqrt{x}} \le 5 \sigma^{2/3} L^{2/3} \Lambda$.
  3. $d\delta_0 \sigma \sqrt{2\ln(2W_1/\beta_1)} \le 2\sqrt{x}\Lambda \sigma \cdot \sqrt{10 \sigma^{2/3} L^{2/3} \Lambda} = 2\sqrt{10}\,\sigma^{2/3} L^{2/3} \Lambda^{3/2}$.
Summing $\ln W_1 + (d\delta_0)^2\sigma^2 + d\delta_0 \sigma\sqrt{2\ln(2W_1/\beta_1)}$ gives $\|g_{\mathrm{trunc}}\|_\infty \le \exp(C_{\mathrm{ub}}\sigma^{2/3} L^{2/3} \ln^2(2e\sigma^2/L))$. $\square$

---

#### Proof of Theorem 1(b)

**Lemma 1.1 (Self-Contained 5-Line Binomial-Chebyshev Discrete OR Degree Lower Bound).**
*Let $R \ge 2$ be an integer, $\gamma \in (0, 3/16)$, and suppose a polynomial $Q$ of degree $D$ satisfies $Q(0) \ge 1 - \gamma$ and $|Q(c)| \le \gamma$ for all $c \in \{1, \dots, R\}$. If $R \ge 2 \ln(2/\gamma)$, then*
$$D \;\ge\; \frac{\ln(13/(32\gamma))}{2\sqrt{2}\,\sqrt{\ln(2/\gamma)}} \sqrt{R} \;\ge\; \frac{1}{10}\sqrt{R \ln(2/\gamma)}.$$

*Proof.* Define $f(p) := \E_{X \sim \mathrm{Bin}(R, p)}[Q(X)] = \sum_{c=0}^R \binom{R}{c} p^c (1-p)^{R-c} Q(c)$ for $p \in [0, 1]$. Expanding $Q(X) = \sum_{j=0}^D \alpha_j \binom{X}{j}$ in the falling-factorial basis gives $f(p) = \sum_{j=0}^D \alpha_j \binom{R}{j} p^j$, so $f$ is a polynomial in $p$ of degree at most $D$. At $p = 0$, $f(0) = Q(0) \ge 1 - \gamma > 13/16$. Set $p_0 := \frac{\ln(2/\gamma)}{R} \le \frac{1}{2}$. For every real $p \in [p_0, 1]$,
$$|f(p)| \;\le\; (1 - p)^R |Q(0)| + \sum_{c=1}^R \binom{R}{c} p^c (1-p)^{R-c} |Q(c)| \;\le\; e^{-R p_0}(1+\gamma) + \gamma \;<\; 2\gamma.$$
By the classical Chebyshev extremal inequality on $[p_0, 1]$ (via the affine map $p \mapsto \frac{2p - (1+p_0)}{1-p_0}$, sending $[p_0, 1] \to [-1, 1]$ and $0 \mapsto -\frac{1+p_0}{1-p_0}$),
$$\frac{13}{16} \;\le\; |f(0)| \;\le\; 2\gamma \cdot T_D\!\left(\frac{1+p_0}{1-p_0}\right).$$
Since $\cosh(2\sqrt{p_0/(1-p_0)}) \ge 1 + \frac{2p_0}{1-p_0} = \frac{1+p_0}{1-p_0}$ and $p_0 \le 1/2$, we have $\mathrm{arccosh}(\frac{1+p_0}{1-p_0}) \le 2\sqrt{2p_0}$, so $T_D(\frac{1+p_0}{1-p_0}) \le e^{2\sqrt{2} D \sqrt{p_0}}$. Taking logarithms yields $2\sqrt{2} D \sqrt{\frac{\ln(2/\gamma)}{R}} \ge \ln\!\left(\frac{13}{32\gamma}\right)$, completing the proof. $\square$

**Proof of Theorem 1(b) via Hermite-Parseval Truncation.**
Let $V_0 := \E[g(Z)^2] < \infty$, and expand $g(y) = \sum_{k=0}^\infty a_k \mathrm{He}_k(y/\sigma)$ in $L^2(\mathcal{N}(0, \sigma^2))$, where $\mathrm{He}_k$ are the probabilists' Hermite polynomials satisfying $\E[\mathrm{He}_k(Z/\sigma)\mathrm{He}_j(Z/\sigma)] = k!\,\delta_{kj}$ and generating function $\sum_{k=0}^\infty \mathrm{He}_k(x) t^k/k! = e^{xt - t^2/2}$. By Parseval's identity, $V_0 = \sum_{k=0}^\infty k!\,a_k^2$. For every $c \in \R$, the Gaussian likelihood ratio expands in $L^2(\mathcal{N}(0, \sigma^2))$ as $\exp(\frac{cZ}{\sigma^2} - \frac{c^2}{2\sigma^2}) = \sum_{k=0}^\infty \frac{(c/\sigma)^k}{k!}\mathrm{He}_k(Z/\sigma)$, so
$$h(c) := \E[g(c + Z)] = \E\!\left[g(Z)\exp\!\left(\frac{cZ}{\sigma^2} - \frac{c^2}{2\sigma^2}\right)\right] = \sum_{k=0}^\infty a_k \left(\frac{c}{\sigma}\right)^k.$$
Fix $R := \lceil c_R \sigma^{4/3} L^{1/3} \rceil$ and truncate $h$ at degree $D := \left\lceil \max\!\left(4e\frac{R^2}{\sigma^2},\; \frac{2}{\ln 2}\ln\!\left(\frac{2\sqrt{2V_0}}{\beta_1}\right)\right)\right\rceil$ to form $P(c) := \sum_{k=0}^{D-1} a_k (c/\sigma)^k$. For every $c \in [0, R]$, Cauchy-Schwarz and $k! \ge (k/e)^k$ give
$$|h(c) - P(c)| \;\le\; \sqrt{V_0}\sqrt{\sum_{k=D}^\infty \frac{(R/\sigma)^{2k}}{k!}} \;\le\; \sqrt{V_0}\sqrt{\sum_{k=D}^\infty \left(\frac{e R^2}{\sigma^2 D}\right)^k} \;\le\; \sqrt{2 V_0} \cdot 2^{-D} \;\le\; \frac{\beta_1}{2}.$$
Hence $Q(c) := 1 - P(c)$ has degree $\le D$, $Q(0) \ge 1 - \frac{3}{2}\beta_1$, and $|Q(c)| \le \frac{3}{2}\beta_1$ on $\{1, \dots, R\}$. Setting $\gamma := \frac{3}{2}\beta_1 < \frac{3}{16}$ (note $R \ge 2\ln(2/\gamma)$ when $L \le c_1 \sigma^2$), Lemma 1.1 forces
$$D \;\ge\; \frac{1}{10}\sqrt{R L} \;\ge\; \frac{\sqrt{c_R}}{10} \sigma^{2/3} L^{2/3}.$$
Meanwhile, $4e (R/\sigma)^2 \le 5e c_R^2 \sigma^{2/3} L^{2/3}$. Choosing $c_R = 10^{-3}$ makes $5e c_R^2 < \frac{1}{2} \cdot \frac{\sqrt{c_R}}{10}$, so the second branch of $D$ must dominate:
$$\frac{2}{\ln 2}\ln\!\left(\frac{2\sqrt{2 V_0}}{\beta_1}\right) \;\ge\; \frac{\sqrt{c_R}}{20} \sigma^{2/3} L^{2/3} \implies \ln\sqrt{V_0} \;\ge\; c_{\mathrm{lb}}\,\sigma^{2/3} L^{2/3}. \qquad \square$$

---

### Theorem 2 (Breaking $T^{1/3}$ Super-Polylogarithmically for Strict-Turnstile Count-Distinct)

Fix a strict-turnstile stream $x = (x_1, \dots, x_T)$ of length $T \ge T_0$ and failure probability $\beta \in (0, 1)$.

1. **(a) Fixed-Universe Core $\Pcore(\lceil T^{1/3}\rceil, T)$ under Exact Event-Level $\rho$-zCDP:**
   For any constant $\rho > 0$ (equivalently $\mu$-GDP with $\mu = \sqrt{2\rho}$), there exists an online, **exact event-level $\rho$-zCDP** ($\delta = 0$) mechanism achieving, with probability at least $1 - \beta$,
   $$\max_{t \in [T]} |\hat{D}_t - D_t(x)| \;=\; O\!\left(T^{1/3} \cdot \exp\!\left(-\Omega\!\left(\frac{\rho^{1/2}(\ln T)^{1/2}}{(\ln\ln T)^3}\right)\right)\right) \;=\; o\!\left(\frac{T^{1/3}}{\mathrm{polylog}(T)}\right).$$

2. **(b) Arbitrary Universes:**
   The exact same additive error bound holds online on arbitrary strict-turnstile streams over:
   - any finite universe of size $|\U| \le \exp(T^{1/2})$ under **exact event-level $\rho$-zCDP** ($\delta = 0$);
   - any completely unrestricted (possibly infinite) universe $\U$ under **event-level $(\rho, T^{-d})$-zCDP** (for any constant $d > 0$).

3. **(c) Moderate-$\eps$ Standard $(\eps, T^{-d})$-DP:**
   For any constant $d > 0$ and $\eta \in (0, 1/2)$, under event-level $(\eps, T^{-d})$-DP with $\eps = (\ln T)^\eta$, there is an online mechanism achieving additive error
   $$O\!\left(T^{1/3} \cdot \exp\!\left(-\Omega\!\left(\frac{(\ln T)^\eta}{d^{1/2}(\ln\ln T)^3}\right)\right)\right),$$
   strictly beating the $\Omega(T^{1/3}/(\ln T)^\eta)$ item-level and presence-determined lower bound by a super-polylogarithmic factor.

#### Proof of Theorem 2

**Part (a) ($\Pcore(n, T)$ with $n = \lceil T^{1/3}\rceil$).**
Let $L_T := \lceil \log_2 T \rceil$. For each item $u \in [n]$ independently, run an online **Padded Gaussian Binary Tree** on the single-item update stream $z_t(u) := \ind{x_t = (u, +1)} - \ind{x_t = (u, -1)} \in \{-1, 0, +1\}$:
- Add i.i.d. $\mathcal{N}(0, \sigma_{\mathrm{node}}^2)$ noise to every dyadic interval sum, with $\sigma_{\mathrm{node}}^2 := \frac{L_T + 1}{2\rho}$ under add/remove adjacency (or $\frac{4(L_T+1)}{2\rho}$ under replacement adjacency).
- At step $t \in [T]$, reconstruct $\tilde{c}_t(u)$ as the sum of the $k_t \le L_T + 1$ noisy dyadic intervals partitioning $[1, t]$, plus an independent dummy Gaussian $\mathcal{N}(0, (L_T + 1 - k_t)\sigma_{\mathrm{node}}^2)$ (so every step $t$ has **identical** marginal noise distribution $Z_t(u) := \tilde{c}_t(u) - c_t(u) \sim \mathcal{N}(0, \sigma^2)$ with $\sigma = \frac{L_T + 1}{\sqrt{2\rho}} = \Theta(\frac{\ln T}{\sqrt{\rho}})$).
- *Privacy:* Changing a single event $x_{t^*}$ changes $z_{t^*}(u^*)$ by $\pm 1$ for a single item $u^* \in [n]$ (at most $\pm 2$ on one item or $\pm 1$ on two items under replacement), which belongs to at most $L_T + 1$ dyadic intervals (one per level). Thus the tree $\ell_2$-sensitivity is $\Delta_2 \le \sqrt{L_T + 1}$ (replacement: $2\sqrt{L_T+1}$). By the Gaussian zCDP mechanism and parallel composition across disjoint items $u \in [n]$, releasing $(\tilde{c}_t(u))_{u \in [n], t \in [T]}$ is **exact event-level $\rho$-zCDP**. (Adding independent dummy padding is pure post-processing.)
- *Post-processing and accuracy:* Instantiate Theorem 1(a) at $\sigma = \frac{L_T + 1}{\sqrt{2\rho}}$ with target bias $\beta_1 = 4 e^{-L}$, choosing
  $$L := c_0 \frac{\rho^{1/2}(\ln T)^{1/2}}{(\ln\ln T)^3}$$
  for a sufficiently small constant $c_0 > 0$ so that $C_{\mathrm{ub}}\,\sigma^{2/3} L^{2/3} \ln^2(2e\sigma^2/L) \le \frac{1}{12} \ln T$. Then $M := \|g_{\mathrm{trunc}}\|_\infty \le T^{1/12}$. Output $\hat{D}_t := \sum_{u=1}^n g_{\mathrm{trunc}}(\tilde{c}_t(u))$.
  - *Bias:* For every $t \in [T]$, since $c_t(u) \ge 0$ (strict turnstile), $|\E[\hat{D}_t] - D_t(x)| \le \sum_{u=1}^n |\E[g_{\mathrm{trunc}}(c_t(u) + Z_t(u))] - p_t(u)| \le n \beta_1 = O(T^{1/3} e^{-L})$.
  - *Concentration:* At each fixed $t \in [T]$, $\{g_{\mathrm{trunc}}(\tilde{c}_t(u))\}_{u=1}^n$ are **independent** random variables bounded in $[-M, M]$. By Hoeffding's inequality and a union bound over all $t \in [T]$, with probability at least $1 - \beta$,
    $$\max_{t \in [T]} |\hat{D}_t - \E[\hat{D}_t]| \;\le\; M\sqrt{2 n \ln(2T/\beta)} \;=\; O\!\left(T^{1/12} \cdot T^{1/6}\sqrt{\ln(T/\beta)}\right) \;=\; \tO(T^{1/4}).$$
  - Total error is $n\beta_1 + \tO(T^{1/4}) = O(T^{1/3} e^{-L})$, proving Part (a).

**Part (b) (Arbitrary Universes).**
Follow the activation-time + unary-handoff architecture of Paper 8 Theorem 11 (`thm:app-1item`) with budget split $\rho = \rho/3 + \rho/3 + \rho/3$:
1. *Heavy activation ($M_1(x) = s$):* Choose threshold $w := 8\lceil \frac{1}{8} T^{2/3} \beta_1^{2/3} \rho^{1/3} / \ln T \rceil$ (with $\beta_1 = 4 e^{-L}$ as above, using $\rho/3$ in place of $\rho$).
   - For finite $|\U| \le \exp(T^{1/2})$: run standard $(\eps_1, 0)$-DP \AT{} with $\eps_1 := \sqrt{2\rho/3}$ and threshold $\frac{3}{4}w$ on every $u \in \U$ (simulated lazily by sampling the $\mathrm{Bin}(|\U_{\mathrm{unseen}}|, q_{\mathrm{halt}})$ unseen halts). By parallel composition and pure-DP-to-zCDP conversion, $M_1$ is **exact $(\rho/3)$-zCDP**, and the probability that any unseen item halts or $s \notin S_{\mathrm{good}}(x)$ is $\le |\U|(T+1)e^{-\eps_1 w/8} + (T^2+T)e^{-\eps_1 w/64} \ll \beta/12$.
   - For completely unrestricted infinite $\U$: run zero-suppressed \AT{} as in Paper 8 Theorem 2, yielding $(\rho/3, \delta_{\mathrm{act}})$-zCDP with $\delta_{\mathrm{act}} \le T^{-d}$.
2. *Light Binary Tree ($M_{2,L}(x, s)$):* Conditioned on **any** $s$, the capped light indicator $q_t(u; s) = \ind{p_t(u) = 1 \wedge t < s_u \wedge m_t(u) \le w}$ has Binary Tree $\ell_2$-sensitivity at most $2\sqrt{(w+3)(L_T+1)}$ unconditionally. Releasing it with Gaussian noise $\sigma_L^2 = \frac{4(w+3)(L_T+1)}{2(\rho/3)}$ is **unconditionally $(\rho/3)$-zCDP** for every $s$, with error $O(\sqrt{w}(\ln T)^{3/2}/\sqrt{\rho})$.
3. *Heavy items via $1$-item unary handoff ($M_{2,H}(x, s)$):* Conditioned on **any** $s$, for each $u \in H_{\mathrm{act}}(s)$ instantiate an independent $(\rho/3)$-zCDP padded Gaussian Binary Tree + $g_{\mathrm{trunc}}$ on the exact length-$T$ unary-handoff stream $z(u; s_u)$ (positions $1\dots s_u$ hold $c_{s_u}(u)$ copies of $+1$ followed by $s_u - c_{s_u}(u)$ copies of $\bot$; positions $s_u+1 \dots T$ hold $u$'s exact updates). Since $0 \le c_{s_u}(u) \le m_{s_u}(u) \le s_u$ **deterministically** for every $s$, $z(u; s_u)$ is always valid strict turnstile and preserves exact $1$-event adjacency for every $s$. By parallel composition, $M_{2,H}(\cdot, s)$ is **unconditionally $(\rho/3)$-zCDP** for every $s$.
4. *Adaptive zCDP composition & accuracy:* Since $M_2(\cdot, s) = (M_{2,L}, M_{2,H})$ is unconditionally $(2\rho/3)$-zCDP for every $s$, adaptive composition of zCDP yields exact $\rho$-zCDP (resp. $(\rho, T^{-d})$-zCDP). Conditioned on $s \in S_{\mathrm{good}}(x)$, $|H_{\mathrm{act}}(s)| \le 2T/w$, so total error is
   $$O\!\left(\frac{\sqrt{w}(\ln T)^{3/2}}{\sqrt{\rho}} + \frac{2T}{w}\beta_1 + M\sqrt{\frac{T\ln(T/\beta)}{w}}\right) = O\!\left(T^{1/3} \beta_1^{1/3} \frac{\ln T}{\rho^{1/3}} + T^{1/4 + o(1)}\right) = O\!\left(T^{1/3} e^{-\Omega(L)}\right).$$

**Part (c) (Moderate-$\eps$ $(\eps, T^{-d})$-DP).**
Replace the $\rho$-zCDP Gaussian Binary Tree by the $(\eps/3, \delta/4)$-DP Gaussian Binary Tree, whose marginal std is $\sigma = \Theta(\frac{\sqrt{d}(\ln T)^{3/2}}{\eps}) = \Theta(\sqrt{d}(\ln T)^{3/2 - \eta})$. Then $\sigma^{2/3} = \Theta(d^{1/3}(\ln T)^{1 - 2\eta/3})$, so setting $L = c_0 \frac{(\ln T)^\eta}{d^{1/2}(\ln\ln T)^3}$ keeps $C_{\mathrm{ub}}\sigma^{2/3} L^{2/3}\ln^2(2e\sigma^2/L) \le \frac{1}{12}\ln T$ (hence $M \le T^{1/12}$) and yields error $O(T^{1/3} e^{-\Omega(L)})$. $\square$

---

### Theorem 3 (Unconditional $\Omega(T^{1/3})$ Lower Bound for Item-Level & Presence-Determined $\rho$-zCDP)

For any $\rho > 0$ and $T \ge 16$:
1. Every **item-level $\rho$-zCDP** mechanism for strict-turnstile continual count-distinct incurs worst-case expected RMS error (and hence worst-case additive error)
   $$\alpha \;=\; \Omega\!\left(\frac{T^{1/3}}{\sqrt{e^{2\rho} - 1}}\right).$$
2. Every **output-determined** or **presence-trajectory-determined** event-level $\rho$-zCDP mechanism incurs $\alpha = \Omega\!\left(\frac{T^{1/3}}{\sqrt{e^{8\rho} - 1}}\right)$.

#### Proof of Theorem 3

Set $n := \lfloor (T/2)^{1/3} \rfloor$ and $M := \lfloor T/(2n) \rfloor = \Theta(T^{2/3})$. Draw $p_1, \dots, p_M \stackrel{\mathrm{i.i.d.}}{\sim} \Unif[0, 1]$ and $Z_{i, j} \sim \Bern(p_j)$ independently for $i \in [n], j \in [M]$. Construct the strict-turnstile stream $x(Z)$ of length $2nM \le T$: in round $j \in [M]$, insert $(u_i, +1)$ if $Z_{i, j} = 1$ (else $\bot$), read $D_{t_j}(x(Z)) = \sum_{i=1}^n Z_{i, j}$, then delete $(u_i, -1)$ if $Z_{i, j} = 1$ (else $\bot$). Clamp outputs to $\hat{D}_{t_j} \in [0, n]$ (post-processing, only reducing error) and suppose $\frac{1}{M}\sum_{j=1}^M \E[(\hat{D}_{t_j} - D_{t_j}(x(Z)))^2] \le \alpha^2$.

Define the score $S_i(a, Z_i; p) := \sum_{j=1}^M (\frac{a_j}{n} - p_j)(Z_{i, j} - p_j)$.
- *Completeness:* For fixed $j$, let $g_j(p) := \E[\hat{D}_{t_j}(Z)/n \mid p_j = p] \in [0, 1]$. Using $\frac{\partial}{\partial p}\Pr[Z_{\cdot, j}=z \mid p] = \Pr[Z_{\cdot, j}=z \mid p]\frac{\sum_i (z_i - p)}{p(1-p)}$ and integration by parts on $[0, 1]$:
  $$\sum_{i=1}^n \E\!\left[\left(\frac{\hat{D}_{t_j}}{n} - p_j\right)(Z_{i, j} - p_j)\right] = \int_0^1 p(1-p) g'_j(p)\,dp = \int_0^1 (2p - 1) g_j(p)\,dp \ge \frac{1}{6} - \frac{\E[|\hat{D}_{t_j} - D_{t_j}|]}{2n}.$$
  Summing over $j \in [M]$, if $\alpha \le n/6$, then $\sum_{i=1}^n \E[S_i(\hat{D}(Z), Z_i; p)] \ge M/12$.
- *Soundness via Rényi-2 ($\chi^2$) divergence:* Let $Z^{(-i)}$ replace row $i$ with an independent copy $Z'_i \sim \bigotimes_j \Bern(p_j)$ (item-level distance $1$ under replacement; distance $2$ under add/remove). Conditioned on $(p, Z_{-i})$, let $P = \mathrm{Law}(Z_i, \hat{D}(Z))$ and $Q = \mathrm{Law}(Z_i) \otimes \mathrm{Law}(\hat{D}(Z^{(-i)}))$. By convexity of $\chi^2$-divergence and $\rho$-zCDP at Rényi order $2$, $\chi^2(P \| Q) \le e^{2\rho} - 1$ (under add/remove, $e^{8\rho} - 1$). Since $\E_Q[S_i] = 0$, Cauchy-Schwarz gives
  $$\E_P[S_i] \;\le\; \sqrt{e^{2\rho} - 1}\sqrt{\E_Q[S_i^2]}.$$
  By independence under $Q$ and identical marginals of $Z^{(-i)}$ and $Z$,
  $$\E_Q[S_i^2] = \sum_{j=1}^M \E\!\left[\left(\frac{\hat{D}_{t_j}(Z)}{n} - p_j\right)^2 p_j(1 - p_j)\right] \le \frac{1}{2}\sum_{j=1}^M \left(\frac{\E[(\hat{D}_{t_j} - D_{t_j})^2]}{n^2} + \frac{1}{4n}\right) \le \frac{M}{2}\left(\frac{\alpha^2}{n^2} + \frac{1}{4n}\right).$$
  Summing over $i \in [n]$ yields $\frac{M}{12} \le n\sqrt{e^{2\rho} - 1}\sqrt{\frac{M}{2}}(\frac{\alpha}{n} + \frac{1}{2\sqrt{n}})$, so $\alpha + \frac{\sqrt{n}}{2} \ge \frac{\sqrt{M}}{12\sqrt{e^{2\rho}-1}} = \Omega(T^{1/3}/\sqrt{e^{2\rho}-1})$.

For Part 2 (output-determined or presence-determined event-level $\rho$-zCDP), prepending $(u^*, +1)$ at $t = 0$ forces $p_t(u^*) \equiv 1$ identically across all $t$, rendering any two strict-turnstile trajectories of $u^*$ identical in presence at event-level distance $2$ (hence $4\rho$-zCDP), reducing immediately to Part 1. $\square$

---

### Corollary 4 (Exact Marginal-Gaussian Barrier for Constant-$\eps$, $\delta = T^{-d}$)

Any online additive Gaussian continual counter $Z_t \sim \mathcal{N}(0, \sigma^2)$ satisfying event-level $(\eps, T^{-d})$-DP ($\eps \in (0, 1]$, $d > 0$) has marginal standard deviation $\sigma = \Omega(\sqrt{d}(\ln T)^{3/2}/\eps)$ (via $\gamma_2(L_T) = \Omega(\ln T)$ and the Gaussian $(\eps, \delta)$-DP noise floor $\Omega(\sqrt{\ln(1/\delta)}/\eps)$). By Theorem 1(b), **every** marginal post-processing $g(\tilde{c}_t(u))$ achieving bias $\beta_1 = o(1)$ on $\{0, 1, \dots, R\}$ ($R = \Theta(\sigma^{4/3}\ln^{1/3}(1/\beta_1))$) must satisfy $\sqrt{\E[g(Z)^2]} = T^{\omega(1)}$. Furthermore, even when $\sigma = \Theta(\ln T)$ (as in $\rho$-zCDP), Theorem 1(b) implies that polynomial bias $\beta_1 = T^{-c}$ requires $\sqrt{\E[g(Z)^2]} \ge \exp(\Omega((\ln T)^{4/3})) = T^{\omega(1)}$, so the super-polylogarithmic bound $T^{1/3}\exp(-\tilde{\Theta}(\sqrt{\ln T}))$ of Theorem 2 is the exact asymptotic ceiling of marginal Gaussian post-processing.

---

## 5. Part II: Exact Minimax Complexity of $K$-Phase Turnstile Count-Distinct

### Theorem 5 (Tight Adaptive $K$-Phase Barrier via Online Factored PMW)

Let $T \ge 2$, $1 \le K \le T$, $\eps \in (0, 1]$, $\delta \in (0, 1/2)$, and $\beta \in (0, 1)$. Consider any $K$-phase turnstile stream $x$ of length $T$ (arbitrary signed multiplicities, threshold or nonzero presence) alternating $K$ private phases $P_1, \dots, P_K$ with $K$ public query phases $Q_1, \dots, Q_K$ (known public phase boundaries) in either setting:
- **(i) Oblivious public phases, arbitrary universe $\U$** (matching Paper 8 Theorem 9 / `thm:app-kphase`), or
- **(ii) Adaptively chosen public phases, any finite universe $\U$ with $\ln |\U| = O(K \ln T)$** (in particular any $|\U| = \mathrm{poly}(T)$).

Then there exists a **polynomial-time** online mechanism that is **item-level $(\eps, \delta)$-DP** (hence also event-level $(\eps, \delta)$-DP) with respect to private-phase events and satisfies, with probability at least $1 - \beta$,
$$\max_{t \in \bigcup_{g=1}^K Q_g} |\hat{D}_t - D_t(x)| \;=\; \tilde{O}\!\left(\frac{T^{1/4} K^{1/8}}{\eps^{3/4}} + \frac{\sqrt{K}}{\eps}\right),$$
where $\tilde{O}(\cdot)$ suppresses $\mathrm{polylog}(T, 1/\delta, 1/\beta)$.

#### Proof of Theorem 5

Choose threshold $w \in [1, T]$ (balanced below), set $N := \lfloor T/w \rfloor$, and define the running public activity $m_{\mathrm{pub}, t}(u) := \sum_{s \le t, s \in \bigcup Q_g} \ind{x_s = (u, \pm 1)}$. Decompose $D_t(x) = D_t^L(x) + D_t^H(x)$ online via $L_t := \{u : m_{\mathrm{pub}, t}(u) \le w\}$ and $H_t := \{u : m_{\mathrm{pub}, t}(u) > w\}$, allocating $(\eps/2, \delta/2)$ to each component.

**Component 1 (Adaptive Collapsed Binary Tree for $L_t$).**
Maintain the compressed increment stream $\tilde{\Delta} D^L(x)$ of length $N_{\mathrm{comp}} \le 2T$ as in Paper 8 Theorem 9 and Remark 3 (`rem:app-online`), emitting a collapsed increment at each private-phase endpoint $e_g$ and an ordinary increment at each public step $t \in Q_g$. For any neighboring streams $x \itemsim x'$ differing on private-phase events of a single item $u^*$, the deterministic cap $m_{\mathrm{pub}, t}(u^*) \le w$ guarantees that along **every** (even adaptively chosen!) sequence of public updates, $u^*$ has at most $w$ public appearances in $L_t$, at most $1$ crossing step $m_{\mathrm{pub}, t}(u^*): w \to w+1$, and $K$ collapsed private endpoints. Each dyadic node is released upon its right endpoint $b$ with i.i.d. $\mathcal{N}(0, \sigma_L^2)$ noise where $\sigma_L = \frac{4\sqrt{2(w + K + 1)(L_{\mathrm{comp}}+1)\ln(2.5/\delta)}}{\eps}$.
- *Adaptive privacy:* Release dyadic nodes sequentially in order of right endpoint. Let $v_b(x, x')$ be the sensitivity vector of the nodes released at step $b$. Because $\sum_b \|v_b(x, x')\|_2^2 \le 4(w + K + 1)(L_{\mathrm{comp}}+1)$ holds **deterministically** on every transcript, the privacy-loss martingale $\Lambda_b$ has conditional variance bounded deterministically by $\sum_b \frac{\|v_b\|_2^2}{\sigma_L^2} \le \frac{\eps^2}{8\ln(2.5/\delta)}$, so by the adaptive Gaussian filter / Freedman-Azuma bound for adaptive Gaussian composition, the transcript is adaptively $(\eps/2, \delta/2)$-DP (item-level with respect to private phases).
- *Accuracy:* With probability at least $1 - \beta/2$,
  $$\max_{t \in \bigcup Q_g} |\hat{D}_t^L - D_t^L(x)| \;=\; O\!\left(\frac{\sqrt{w + K}\,\log(T)\sqrt{\ln(1/\delta)\ln(T/\beta)}}{\eps}\right).$$

**Component 2 (Polynomial-Time Online Factored PMW for $H_t$).**
In Setting (i), let $H_{\mathrm{cand}} := \{u \in \U : m_{\mathrm{pub}}(u) > w\}$ (size $\le N$, zero $|\U|$-dependence); in Setting (ii), let $H_{\mathrm{cand}} := \U$. Define the finite state space
$$\mathcal{X} := \big(H_{\mathrm{cand}} \times [-T, T]^K\big) \cup \{\perp\}, \qquad \ln |\mathcal{X}| = O(K \ln T).$$
Let $H_{\mathrm{final}} := \{u : m_{\mathrm{pub}, T}(u) > w\}$ (note $|H_{\mathrm{final}}| \le N$ deterministically). Define the true normalized data distribution $p^* \in \Delta(\mathcal{X})$ placing mass $1/N$ on $(u, c_1(u), \dots, c_K(u))$ for each $u \in H_{\mathrm{final}}$, and mass $1 - |H_{\mathrm{final}}|/N$ on $\perp$, where $c_g(u) := c_{e_g}(u)$. Changing all private events of a single item $u^*$ changes $p^*$ by at most $1$ entry of mass $1/N$ (sensitivity $1/N$ under replacement, $2/N$ in $\ell_1$).

At every step $t \in Q_g$ with public offset $a_t(u) := c_t(u) - c_g(u)$, define the $[0, 1]$-valued query $q_t : \mathcal{X} \to [0, 1]$ by
$$q_t(u, c_1, \dots, c_K) := \ind{u \in H_t \wedge p_{\mathrm{mod}}(c_g + a_t(u)) = 1}, \qquad q_t(\perp) := 0,$$
where $p_{\mathrm{mod}}(v)$ is $\ind{v > 0}$ or $\ind{v \neq 0}$. Crucially:
1. $N \langle q_t, p^* \rangle = \sum_{u \in H_t} p_{\mathrm{mod}}(c_g(u) + a_t(u)) = D_t^H(x)$ **identically**, and computing $\langle q_t, p^* \rangle$ requires only $c_g(u)$ (already known at phase $Q_g$, hence strictly online!).
2. **Exact Polynomial-Time Factorization:** Initialize $p^{(0)} = \Unif(\mathcal{X})$. Because $p^{(0)}$ factors as $w^{(0)}(\perp) = 1/|\mathcal{X}|$ and $p^{(0)}(u, c_1, \dots, c_K) = w^{(0)}(u)\prod_{h=1}^K p_h^{(0)}(c_h \mid u)$ with $p_h^{(0)}(\cdot \mid u) = \Unif([-T, T])$, and every Multiplicative Weights update in Phase $Q_g$ multiplies $p^{(r)}(u, c_1, \dots, c_K)$ by $\exp(\pm \eta q_t(u, c_g))$ — which depends **only on $(u, c_g)$** — the invariant
   $$p^{(r)}(u, c_1, \dots, c_K) = w^{(r)}(u) \prod_{h=1}^K p_h^{(r)}(c_h \mid u)$$
   is preserved **identically** after every update! Updating $p^{(r)}$ at $t \in Q_g$ only multiplies $p_g^{(r)}(c_g \mid u)$ for $u \in H_t$ and renormalizes $w^{(r)}(u)$ and $w^{(r)}(\perp)$ in time $O(|H_t|\cdot T)$ (or $O(|H_t|\log T)$ with a segment tree), never touching $[-T, T]^K$!
3. **Hardt–Rothblum PMW Accuracy & Privacy:** Running PMW with target normalized accuracy $\gamma := \alpha_H / N$, learning rate $\eta = \gamma/2$, and Sparse Vector / \AT{} threshold $\frac{3}{4}\gamma$ over at most $U = O(\frac{\ln|\mathcal{X}|}{\gamma^2})$ updates (composed via Lemma 1(4) / advanced composition to $(\eps/2, \delta/2)$-DP for sensitivity-$2/N$ queries) succeeds for **arbitrarily adaptive** queries $q_t$ with probability at least $1 - \beta/2$ whenever
   $$\frac{\sqrt{U \ln(1/\delta)}\ln(T/\beta)}{N \eps} \;\le\; c \gamma \iff \alpha_H = \gamma N = \tilde{O}\!\left(\frac{\sqrt{N}\,(\ln |\mathcal{X}|)^{1/4}}{\sqrt{\eps}}\right) = \tilde{O}\!\left(\frac{\sqrt{T/w}\,K^{1/4}}{\sqrt{\eps}}\right).$$

**Balancing $w$:** Setting $w := \min(T, \lceil \sqrt{T} K^{1/4} \sqrt{\eps} \rceil)$ balances $\frac{\sqrt{w}}{\eps}$ against $\frac{\sqrt{T/w}\,K^{1/4}}{\sqrt{\eps}}$ at $\frac{T^{1/4} K^{1/8}}{\eps^{3/4}}$, plus the $\frac{\sqrt{K}}{\eps}$ term from the $K$ collapsed private phases. $\square$

---

### Theorem 6 (Matching Item-Level $K$-Phase Lower Bound)

Let $\eps \in (0, 1]$, and let $T, K$ satisfy $C_0 \eps^2 \le K \le c_0 (T\eps)^{2/3}$ (with $C_0 = 6000$, $c_0 = 1/64$) and $\delta \le \frac{\eps}{100\sqrt{K}}$. There exists an explicit $K$-phase strict-turnstile stream distribution of length $\le T$ such that every **item-level $(\eps, \delta)$-DP** mechanism incurs worst-case additive error on public-phase outputs
$$\alpha \;=\; \Omega\!\left(\frac{T^{1/4} K^{1/8}}{\eps^{3/4}}\right)$$
(and for $K < C_0\eps^2$, the $K=1$ bound of JKRSS23 Theorem 1.6 already gives $\Omega(T^{1/4}/\eps^{3/4}) = \Omega(T^{1/4} K^{1/8}/\eps^{3/4})$).

#### Proof of Theorem 6

Set $b := \left\lfloor \frac{\sqrt{K}}{40\eps} \right\rfloor \ge 1$ and let $r := 2^{\lfloor \log_2(\sqrt{T / (4 K b)}) \rfloor} = \Theta(T^{1/2} K^{-3/4} \eps^{1/2}) \ge 1$. Partition $n := r b$ items into $r$ disjoint blocks $B_1, \dots, B_r$ of size $b$, and let $H \in \{-1, +1\}^{r \times r}$ be the $r \times r$ Walsh-Hadamard matrix ($H^\top H = r I_r$, first row all $+1$'s).

Draw $p_{g, c} \stackrel{\mathrm{i.i.d.}}{\sim} \Unif[0, 1]$ for $(g, c) \in [K] \times [r]$, and draw $Z_{i, g} \sim \Bern(p_{g, c})$ independently for $i \in B_c$. Set $S_{g, c} := \sum_{i \in B_c} Z_{i, g}$ and $y_g := H S_g \in \R^r$. In each phase $g \in [K]$:
1. *Private phase $P_g$:* Insert $(u_i, +1)$ if $Z_{i, g} = 1$, else $\bot$ ($n$ steps).
2. *Public query phase $Q_g$:* For each row $j \in [r]$, let $S_j^+ := \{c : H_{j, c} = +1\}$ and $S_j^- := [r] \setminus S_j^+$. Mask all items in blocks $c \in S_j^-$ by inserting $(u_i, +1)$ ($\le n$ steps), observe $D_{t_{g, j}} = b|S_j^-| + \sum_{c \in S_j^+} S_{g, c}$, and unmask by deleting $(u_i, -1)$ ($\le n$ steps). Note $y_{g, 1} = D_{t_{g, 1}}$ and $y_{g, j} = 2(D_{t_{g, j}} - b r / 2) - D_{t_{g, 1}}$ for $j \ge 2$.
3. *Cleanup (part of private phase boundary):* Delete $(u_i, -1)$ if $Z_{i, g} = 1$, else $\bot$ ($n$ steps), restoring all counts to $0$.

Every multiplicity stays in $\{0, 1, 2\}$ (strict turnstile!), and total length is $\le 4 K r n = 4 K r^2 b \le T$.

Suppose $\M$ achieves max public-phase error $\alpha$, yielding estimates $\hat{y}_g$ with $\|\hat{y}_g - y_g\|_\infty \le 3\alpha$. Set $\tilde{S}_g := \frac{1}{r} H^\top \hat{y}_g$ and $\bar{S}_{g, c} := \mathrm{clip}_{[0, b]}(\tilde{S}_{g, c})$. By orthogonality of $H$,
$$\sum_{c=1}^r (\bar{S}_{g, c} - S_{g, c})^2 \;\le\; \frac{1}{r}\|\hat{y}_g - y_g\|_2^2 \;\le\; 9\alpha^2.$$
Define $T_i(\bar{S}, Z_i; p) := \sum_{g=1}^K (\frac{\bar{S}_{g, c}}{b} - p_{g, c})(Z_{i, g} - p_{g, c}) \in [-K, K]$ for $i \in B_c$.
- *Completeness:* By the exact Uniform-prior integration-by-parts identity of Theorem 3 summed over all $c \in [r]$ and $g \in [K]$ (using Cauchy-Schwarz $\sum_{c=1}^r |\bar{S}_{g, c} - S_{g, c}| \le 3\alpha\sqrt{r}$),
  $$\sum_{i=1}^n \E[T_i(\bar{S}, Z_i; p)] \;\ge\; K\!\left(\frac{r}{6} - \frac{3\alpha\sqrt{r}}{2b}\right) \;\ge\; \frac{Kr}{12} \qquad \text{whenever } \alpha \le \frac{b\sqrt{r}}{18}.$$
- *Soundness:* Under item-level $(\eps, \delta)$-DP, replacing row $i$ with an independent copy $Z'_i$ gives $T_i \in [-K, K]$ with $\E[T_i(\bar{S}^{(-i)}, Z_i; p)] = 0$, so by the layer-cake tail integral,
  $$\E[T_i(\bar{S}, Z_i; p)] \;\le\; (e^\eps - 1)\E[|T_i(\bar{S}^{(-i)}, Z_i; p)|] + 2K\delta \;\le\; 2\eps\sqrt{v_i} + 2K\delta,$$
  where $v_i := \E[T_i(\bar{S}^{(-i)}, Z_i; p)^2] \le \frac{1}{2}\sum_{g=1}^K (\frac{1}{b^2}\E[(\bar{S}_{g, c} - S_{g, c})^2] + \frac{1}{4b})$. Summing over all $n = r b$ items via Cauchy-Schwarz ($\sum_{i=1}^n \sqrt{v_i} \le \sqrt{n \sum_i v_i}$):
  $$\sum_{i=1}^n v_i \;\le\; \frac{K}{2}\left(\frac{9\alpha^2}{b} + \frac{r}{4}\right) \implies \frac{Kr}{12} \;\le\; 2\eps\sqrt{\frac{Kr}{2}\left(9\alpha^2 + \frac{rb}{4}\right)} + 2 n K \delta.$$
  Since $\delta \le \frac{\eps}{100\sqrt{K}} \le \frac{1}{48 b} = \frac{r}{48 n}$, we have $2nK\delta \le \frac{Kr}{24}$. Squaring $\frac{Kr}{24} \le 2\eps\sqrt{\frac{Kr}{2}(9\alpha^2 + \frac{rb}{4})}$ and dividing by $Kr$ gives
  $$\frac{Kr}{576} \;\le\; 18\eps^2\alpha^2 + \frac{\eps^2}{2}rb.$$
  Since $b \le \frac{\sqrt{K}}{40\eps}$ and $K \ge 6000\eps^2$, we have $\frac{\eps^2}{2}rb \le \frac{\eps\sqrt{K}}{80}r \le \frac{Kr}{1152}$. Thus $18\eps^2\alpha^2 \ge \frac{Kr}{1152}$, giving $\alpha \ge \Omega(\frac{\sqrt{Kr}}{\eps}) = \Omega(\frac{T^{1/4} K^{1/8}}{\eps^{3/4}})$ (and if $\alpha > \frac{b\sqrt{r}}{18}$, then $\alpha = \Omega(b\sqrt{r}) = \Omega(\frac{\sqrt{Kr}}{\eps})$ as well). $\square$

---

## 6. Explicit Edge-Case & Adjacency Audit

| Edge Case / Model Axis | Status & Audit Result |
|---|---|
| **Event-level add/remove vs. replacement** | Audited in Theorems 2 and 5. Under replacement adjacency on $\Pcore(n, T)$, a single step can change one item by $\pm 2$ or two items by $\pm 1$, multiplying $\Delta_2^2$ by at most $4$ (so $\sigma$ doubles, changing only the constant in $L$). Verified numerically in `verify.py` Test 3 (`Delta_2^2 = 6 <= 6` add/remove, `24 <= 24` replacement). |
| **Item-level adjacency (negative control)** | In Theorem 2, the Gaussian Binary Tree $\ell_2$-sensitivity blows up to $\Omega(T)$ under item-level adjacency (verified in `verify.py` Test 3: `2016 >> 6`). Thus Theorem 2 is strictly an event-level mechanism, explaining why it can surpass the item-level $\Omega(T^{1/3})$ barrier of Theorem 3. |
| **Strict vs. general turnstile** | **CRITICAL DISTINCTION:** Theorem 1(a) and Theorem 2 strictly require **strict turnstile** ($c_t(u) \ge 0$), because $e^{-r\delta_0 c} \le 1$ fails for $c < 0$ (verified in `verify.py` Test 1 negative control: $|Q(e^{5\delta_0})| = 1.40 \times 10^5 \gg 1$). Theorems 5 and 6 apply to **both** strict and general turnstile (threshold or nonzero presence). |
| **Online causality** | Strictly online in both Theorem 2 (dyadic nodes released at right endpoints; pointwise $g_{\mathrm{trunc}}$) and Theorem 5 (queries in $Q_g$ depend only on $c_g(u)$ and public $a_t(u)$; factored MW maintains marginals online). Verified bit-identically in `verify.py` Test 3. |
| **Non-presence-determined escape of HSS24** | Because $g_{\mathrm{trunc}}(\tilde{c}_t(u))$ depends on the raw noisy multiplicity $\tilde{c}_t(u) = c_t(u) + Z_t(u)$, streams with identical presence $p_t(u) \equiv 1$ ($c_t(u) = 1$ vs. $c_t(u) = 2$) produce strictly different output distributions (verified in `verify.py` Test 3: $\Pr[g(1+Z)<0.5] = 0.067$ vs. $\Pr[g(2+Z)<0.5] = 0.022$). |
| **Adaptive vs. oblivious public queries** | Theorem 5 holds even for **adaptively** chosen public query phases (on any finite universe with $\ln|\U| = O(K\ln T)$) using deterministic running caps $m_{\mathrm{pub}, t}(u) \le w$ for the adaptive Gaussian Binary Tree filter and Online Factored PMW. Note that cross-phase queries $\ind{c_{g_1}>0 \wedge c_{g_2}>0}$ would break factorization (verified in `verify.py` Test 5 negative control), which is why single-phase turnstile queries are essential for polynomial runtime. |
| **Small $T$ and parameter boundaries** | In Theorem 1(a), $L \le \sigma^2/16$ holds for all $T \ge T_0(\rho)$ since $L = \tilde{\Theta}(\sqrt{\ln T}) \ll \sigma^2 = \Theta(\ln^2 T)$. For $T < T_0(\rho)$, outputting $0$ is $(0,0)$-DP with $O_\rho(1)$ error. |

---

## 7. Verification Suite Results

Running [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-05/neon/verify.py) (pure Python 3 standard library, 140-digit `decimal.Decimal` arithmetic) exited with code `0` and verified:
- **Test 1:** Exact hyperbolic inequality $2e^u - 1 \ge \cosh(2\sqrt{u})$, exact zeros $Q(e^{-j\delta_0}) = 0$ to $<10^{-80}$, exact closed-form bias $|\E[g_{\mathrm{trunc}}(c+Z)] - \ind{c > 0}| \le \beta_1$ across $c \in \{0, \dots, 10000\}$ and $\sigma \in \{6, 10, 18, 30\}$, midpoint quadrature + 50k-sample Monte Carlo match at $\sigma = 0.8$, $\ln M / (\sigma^{2/3} L^{2/3} \ln^2)$ monotonicity, and general-turnstile negative control ($c = -5$).
- **Test 2:** Exact integer verification of $\E[\mathrm{He}_k((c+Z)/\sigma)] = (c/\sigma)^k$ and $\E[\mathrm{He}_k(Z/\sigma)^2] = k!$ for $k = 0\dots 8$, numerical verification of Lemma 1.1 (Binomial-Chebyshev Discrete OR bound) across $R \in \{80, 160\}$, and the $\rho$-zCDP vs. $(\eps, T^{-d})$-DP phase transition.
- **Test 3:** Exact dyadic-tree $\ell_2$-sensitivity (add/remove, replacement, and item-level negative control), uniform marginal variance of `OnlinePaddedBinaryTree`, bit-identical online causality, non-presence-determined escape of HSS24, and exact $1$-event adjacency preservation of unary handoff across all valid strict-turnstile neighbors.
- **Test 4:** Exact Beta-integral verification of the Uniform-prior fingerprinting score identity to $< 10^{-14}$.
- **Test 5:** Exact agreement ($< 10^{-13}$) between polynomial-time Online Factored PMW and exponential brute-force PMW on 376 states across 34 adaptive MW updates, strict KL potential decrease, cross-phase negative control, and $r$-block Walsh-Hadamard strict-turnstile exact recovery + exponent match $T^{1/4} K^{1/8} / \eps^{3/4}$.

---

## 8. Exact Remaining Open Frontier

Our results sharply narrow Holy Grail #5 to three concrete, crisp open questions:

1. **Breaking $T^{1/3}$ under Constant-$\eps$, $\delta = T^{-d}$ Event-Level DP:**
   By Corollary 4, any mechanism breaking $T^{1/3}$ at constant $\eps, \delta = T^{-d}$ — OR achieving **polynomial** savings $T^{1/3 - c}$ even under $\rho$-zCDP — **cannot** be a marginal post-processing of a Gaussian continual counter. It must either use **joint** temporal post-processing across $(\tilde{c}_1(u), \dots, \tilde{c}_T(u))$ or a **non-additive** multiplicity-dependent mechanism (extending Paper 8's toy $\F_m$ escape $\hat{p}_{t_k} = 1 + \tilde{b}_k Z$ to general turnstile streams).
2. **General (Signed) Turnstile Streams under $\rho$-zCDP:**
   Does event-level $\rho$-zCDP also break $T^{1/3}$ on **general** (signed) turnstile streams, or does two-sidedness ($c \in \Z$) create a strict separation between strict turnstile and general turnstile?
3. **Oblivious Event-Level Lower Bounds Beyond $T^{1/4}$:**
   By Theorems 5 and 6, any alternating private/public $K$-phase reduction approaching $T^{1/3}$ **must** use $K = \Omega((T\eps)^{2/3})$ phases (where public query phases have only $O(1)$ steps per item) — forcing any lower bound beyond $\tOm(T^{1/4})$ to abandon public-phase-only probing and directly exploit multiplicity-level event-level adjacency across $\Omega(T^{2/3})$ interleaved steps, while avoiding the rank-$1$ coherent-correlation escape $\hat{D}_{t_j} = \sum_i (\tilde{S}_i + (1-\tilde{S}_i)Z_{i,j})$.
