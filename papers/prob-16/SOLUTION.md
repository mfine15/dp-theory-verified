# Open Problem #16: Round-Complexity Hierarchy in Interactive Local Differential Privacy

**Verdict:** `PARTIAL RESOLUTION` — *Exact $k$-round hierarchy proved for Sparse $L$-Step Staircase Learning (against sequential and fully interactive blackboard LDP) and for a ReLU-gated SCO encoding; multi-round separations for natural convex optimization, halfspaces, and decision lists remain open.*

---

## Executive Summary

We establish a **$k$-round sample-complexity hierarchy**—separating **$r$ rounds from $r+1$ rounds for arbitrary $r \ge 1$**, and separating **$O(1)$ rounds from $\Omega(\log d)$ and $\Omega(d^\beta)$ rounds by a super-polynomial factor**—for **Sparse $L$-Step Staircase Regression / Supervised Learning** on $\{-1,+1\}^d \times \{-1,+1\}$ (Abbe–Boix-Adserà–Misiakiewicz, COLT 2022 / NeurIPS 2023), together with a **finite-dimensional ReLU-gated Stochastic Convex Optimization (SCO) encoding** over the simplex product $\Delta_d^L \subset \mathbb{R}^{Ld}$.

Our lower bounds hold for **all $1 \le k \le L$** (including the endpoints $k = 1$ and $k = L$) not only against **$k$-round sequentially interactive (batched) LDP** (where each user speaks at most once), but also against **$k$-round fully interactive (blackboard) LDP** (where every user may speak in all $k$ rounds with arbitrary persistent local memory, adaptive public-blackboard interaction, and arbitrary possibly *non-compositional* privacy allocation, subject only to total pure $\varepsilon$-LDP per user). Meanwhile, our matching upper bounds use only **$k$-round sequentially interactive pure $\varepsilon$-LDP** (every user sends a single randomized-response bit). Thus we simultaneously separate $(r+1)$-round *sequential* LDP from $r$-round *fully interactive blackboard* LDP for all $r \ge 1$.

**Scope and limitations stated upfront:**
1. **Naturalness & remaining open problems:** Staircase regression is a standard benchmark problem in statistical learning and feature-learning theory, while our SCO construction (Theorem 2) is a convex wrapper encoding staircase support identification whose accuracy threshold $\tau_L = 2^{-\Theta(L^2)}$ decays super-exponentially in $L$ (meaningful and $d$-independent for fixed $r$, but sub-polynomial for $L \gg \sqrt{\log d}$). Consequently, **this work does not settle** multi-round LDP lower bounds for natural convex optimization (without support-identification encoding) or for classic concept classes such as halfspaces and decision lists (explicitly left open by Daniely–Feldman 2019 and Dagan–Feldman 2020).
2. **Exact tightness regime:** For $\varepsilon \in (0, 1]$ and $q := \lceil L/k \rceil$, our bounds scale as $\binom{d}{q}/\varepsilon^2$ above and $\binom{d - (k-1)(q-1)}{q}/\varepsilon^2$ below. These match up to $\mathrm{poly}(L)\log d$ for **all $L \le d/4$ at the endpoints $k \in \{1, L\}$**, and for **all $1 \le k \le L$ whenever $q \cdot L = O(d \log L)$** (in particular, all $L \le \sqrt{d}$). Expressing the bound as $d^q$ rather than $\binom{d}{q}$ incurs a $q! = \lceil L/k \rceil!$ factor (which is super-polynomial in $L$ when $q = \omega(1)$), and in the extreme dense regime $q L = \omega(d \log L)$ (e.g., $k = 2, L = d/4$), $\binom{d}{q} / \binom{d-L}{q}$ can be $2^{\Omega(d)}$.
3. **Accuracy scaling:** Hardness arises from recovering the final step of the $L$-step staircase; the excess squared risk threshold $\frac{1}{8L^2}$ is a $\frac{1}{2L}$ fraction of the total signal $\|f_{\mathbf{j}}\|_{L^2}^2 = \frac{1}{4L}$. Thus for fixed $r$ (Corollary 1.1) the separation holds at constant accuracy $\Theta_r(1)$, whereas for growing $L$ (Corollaries 1.2–1.3) the separation holds at polynomial accuracy $1/\mathrm{poly}(L)$, not constant relative accuracy.

### Before vs. After Comparison

| Aspect | Prior State of Knowledge | Our Result |
| :--- | :--- | :--- |
| **$1$-round vs. interactive LDP** | Sharp separations known for statistical/learning tasks (Joseph–Mao–Neel–Roth 2019; Daniely–Feldman 2019; Duchi–Rogers 2019; Acharya–Canonne–Sun–Tyagi 2020; Edmonds–Nikolov–Ullman 2020). | Subsumed as $k = 1$ vs. $k = L$: $\widetilde{O}_L(d/\varepsilon^2)$ in $L$ sequential rounds vs. $\Omega_L(\binom{d}{L}/\varepsilon^2)$ in $1$ round. |
| **$r$-round vs. $(r+1)$-round ($r \ge 2$)** | Joseph–Mao–Roth (2020) proved an **exponential** $(k-1)$-vs.-$k$ separation on pointer chasing against *sequential* LDP. Gopi et al. (2020) showed a multi-round tradeoff for hypothesis selection with a *comparison-query* lower bound. Multi-round lower bounds against *all* (especially fully interactive) LDP protocols on recognized learning tasks were open. | **Proved for all $r \ge 1$** on Sparse $(r+1)$-Step Staircase Learning: $O(r^3 d \log d / \varepsilon^2)$ samples in $(r+1)$-round **sequential** LDP vs. $\Omega(r d^2 / \varepsilon^2)$ in $r$-round **fully interactive blackboard** LDP (and $\Omega(r^2 d^2 / \varepsilon^2)$ in $r$-round sequential LDP) for $\varepsilon \in (0, 1]$—a polynomial separation for fixed $r$ or $r \le d^{1/2 - c}$ and an $\omega(1)$ separation for $r = o(\sqrt{d / \log d})$. |
| **$\omega(1)$ rounds vs. $O(1)$ rounds** | Open whether $O(1)$ rounds suffice for standard Boolean supervised learning classes under unrestricted LDP. | **Super-polynomial gaps at $1/\mathrm{poly}(L)$ accuracy ($\varepsilon \in (0, 1]$):** For $L = \lceil \log_2 d \rceil$, $O(\log d)$ sequential rounds use $O(d \log^4 d / \varepsilon^2)$ samples while any $O(1)$ blackboard rounds require $d^{\Omega(\log d)}/\varepsilon^2$. For $L = \lfloor d^\beta \rfloor$ ($\beta \in (0,1)$), $O(d^\beta)$ sequential rounds use $\mathrm{poly}(d)/\varepsilon^2$ while any $o(d^\beta)$ blackboard rounds require $d^{\omega(1)}/\varepsilon^2$. |
| **Full $k$-round tradeoff ($1 \le k \le L$)** | Leap ($d$) and cover ($d^L$) endpoints known for staircases in SQ models (Joshi–Misiakiewicz–Srebro 2024); general $k$-round LDP interpolation open. | For $\varepsilon \in (0,1]$, $1 \le k \le L \le d/4$, $q = \lceil L/k \rceil$: $O\!\big(\frac{L^3 \log d}{\varepsilon^2}\binom{d}{q}\big)$ sequential upper bound vs. $\Omega\!\big(\frac{L^2}{\varepsilon^2}\binom{d-(k-1)(q-1)}{q}\big)$ sequential and $\Omega\!\big(\frac{L^2}{k\varepsilon^2}\binom{d-(k-1)(q-1)}{q}\big)$ blackboard lower bounds. **Matches up to $\mathrm{poly}(L)\log d$** for $k \in \{1, L\}$ (all $L \le d/4$) and for all $k$ when $q L = O(d \log L)$. |
| **Stochastic Convex Optimization (SCO)** | Non-interactive vs. interactive gap known (Smith–Thakurta–Upadhyay 2017); multi-round hierarchy for natural SCO open (Dagan–Feldman 2020). | **Proved for a contrived ReLU-gated SCO encoding** on $\Delta_d^{r+1}$ (jointly convex, $1$-Lipschitz in $\ell_1$) for every fixed $r \ge 1$ at $d$-independent accuracy $\tau_{r+1} = \Theta_r(1)$ ($\widetilde{O}_r(d/\varepsilon^2)$ vs. $\Omega_r(d^2/\varepsilon^2)$). **Natural SCO (and polynomial-accuracy $\omega(1)$-round SCO) remain open.** |
| **Approximate $(\varepsilon, \delta)$-LDP** | Multi-round lower bounds often restricted to pure $\varepsilon$-LDP. | **Extended to $(\varepsilon, \delta)$-LDP** in the $k$-round sequentially interactive model for all $1 \le k \le L$, $\varepsilon > 0$, and $\delta \le \frac{1 - e^{-\varepsilon}}{100 n}$ (covering both $n\varepsilon < 1/25$ and $n\min(\varepsilon, 1) \ge 1/25$). |

---

## 1. Exact Definitions of Interactive LDP Models

Let $\mathcal{X}$ be a data domain, and let $n$ users hold i.i.d. samples $X_1, \dots, X_n \sim P$. Protocols may use shared public randomness $U$ (independent of $X_1, \dots, X_n$), and each user $i \in [n]$ holds independent private randomness $R_i$.

### Definition 1.1 ($k$-Round Sequentially Interactive / Batched LDP)
A protocol $\Pi$ is **$k$-round sequentially interactive $(\varepsilon, \delta)$-LDP** (or pure $\varepsilon$-LDP when $\delta = 0$) if:
1. It proceeds in $k$ rounds $t = 1, \dots, k$. Before round $t$, a batch of users $S_t \subseteq [n]$ (possibly chosen adaptively as a measurable function of public randomness $U$ and prior transcripts $Z^{(\le t-1)} = (Z^{(1)}, \dots, Z^{(t-1)})$) is selected subject to the **single-participation constraint** that $S_1, \dots, S_k$ are pairwise disjoint ($\bigsqcup_{t=1}^k S_t \subseteq [n]$).
2. In round $t$, each user $i \in S_t$ applies a local randomizer $Q_i^{(t)}(\cdot \mid X_i; Z^{(\le t-1)}, U)$ to produce message $Z_i^{(t)}$, and $Z^{(t)} = (Z_i^{(t)})_{i \in S_t}$ is published.
3. **Privacy:** For every $t \in [k]$, every $i \in S_t$, every realization $(z^{(\le t-1)}, u)$, every measurable event $E$, and every $x, x' \in \mathcal{X}$:
   $$Q_i^{(t)}\big(E \mid x;\, z^{(\le t-1)}, u\big) \le e^\varepsilon \, Q_i^{(t)}\big(E \mid x';\, z^{(\le t-1)}, u\big) + \delta.$$

### Definition 1.2 ($k$-Round Fully Interactive / Blackboard LDP)
A protocol $\Pi$ is **$k$-round fully interactive (blackboard) $\varepsilon$-LDP** if:
1. In each round $t = 1, \dots, k$, **every** user $i \in [n]$ observes the public blackboard $Z^{(\le t-1)} = (Z^{(1)}, \dots, Z^{(t-1)})$ and public randomness $U$, and computes a round-$t$ message $Z_i^{(t)} = f_{i,t}(X_i, R_i, U, Z^{(\le t-1)}) \in \mathcal{Z}_{i,t}$ using their persistent private state/randomness $R_i$. All messages $Z^{(t)} = (Z_1^{(t)}, \dots, Z_n^{(t)})$ are written to the public blackboard. (An adaptive curator with private randomness can be modeled identically as an extra dummy user $0$ with $X_0 = \emptyset$.)
2. For fixed $(u, z_{-i}^{(\le t-1)})$, $x_i \in \mathcal{X}$, and any measurable set $E_i \subseteq \prod_{s=1}^t \mathcal{Z}_{i,s}$, define the user-$i$ transcript-consistency kernel
   $$\mathcal{Q}_{i, \le t}\big(E_i \mid x_i;\, z_{-i}^{(\le t-1)}, u\big) := \mathbb{P}_{R_i}\!\Big(\big(f_{i,1}(x_i, R_i, u),\, \dots,\, f_{i,t}(x_i, R_i, u, z^{(\le t-1)})\big) \in E_i\Big),$$
   where in the $s$-th coordinate, user $i$'s own previous messages are supplied consistently by the output tuple.
3. **Privacy:** For every user $i \in [n]$, every $u$, every sequence of other users' messages $z_{-i}^{(\le k-1)}$, every measurable event $E_i$ of user $i$'s transcript $Z_i^{(\le k)}$, and every $x_i, x_i' \in \mathcal{X}$:
   $$\mathcal{Q}_{i, \le k}\big(E_i \mid x_i;\, z_{-i}^{(\le k-1)}, u\big) \le e^\varepsilon \, \mathcal{Q}_{i, \le k}\big(E_i \mid x_i';\, z_{-i}^{(\le k-1)}, u\big).$$
   Equivalently, user $i$'s interactive mechanism across all $k$ rounds satisfies pure $\varepsilon$-LDP against any adaptive adversary (including any fixing of $X_{-i}$ and all other users' coins), without requiring any compositional per-round budget split.

*Measure-theoretic note (non-discrete message spaces and reachable transcripts):* Pure $\varepsilon$-LDP guarantees that for fixed $(z_{-i}^{(\le k-1)}, u)$, the probability measures $\{\mathcal{Q}_{i, \le k}(\cdot \mid x_i; z_{-i}^{(\le k-1)}, u)\}_{x_i \in \mathcal{X}}$ are all mutually absolutely continuous with respect to the common dominating measure $\nu_{i, \le k}(\cdot) := \mathbb{E}_{X \sim P_0}[\mathcal{Q}_{i, \le k}(\cdot \mid X; z_{-i}^{(\le k-1)}, u)]$. Consequently, Radon–Nikodym densities $\frac{d\mathcal{Q}_{i, \le k}(\cdot \mid x_i; z_{-i}^{(\le k-1)}, u)}{d\nu_{i, \le k}}(z_i^{(\le k)})$ exist and lie in $[e^{-\varepsilon}, e^\varepsilon]$ $\nu_{i, \le k}$-almost surely, and the pointwise likelihood-ratio inequality holds for all **reachable** transcripts (those in the common support of $\nu_{i, \le k}$, which is identical under $P_0$ and every $P_{\mathbf{j}}$). Clearly, every $k$-round sequentially interactive $\varepsilon$-LDP protocol is a special case of $k$-round fully interactive $\varepsilon$-LDP.

---

## 2. Related Work, Positioning, and Scope

To situate our results accurately in the interactive LDP literature:

- **Multi-round separations via pointer chasing (Joseph–Mao–Roth 2020, arXiv:1907.00813):** Proves a $(k-1)$-vs.-$k$-round **exponential** separation ($\Omega(\ell / (e^\varepsilon k^2))$ vs. $\widetilde{O}(k \log \ell / \varepsilon^2)$) for every $k \ge 2$ on an artificial graph/tree pointer-chasing problem. By contrast, our Corollary 1.1 yields a *polynomial* separation per extra round on a recognized supervised learning problem (staircase regression), and our Theorem 1(3) rules out *fully interactive (blackboard)* protocols (whereas Joseph–Mao–Roth's lower bound applies to sequentially interactive LDP only).
- **Multi-round hypothesis selection (Gopi–Kulkarni–Nikolov–Wu–Zhang 2020, arXiv:2002.09465):** Establishes a multi-round tradeoff for locally private hypothesis selection (a natural statistical task) with exponent roughly $1 + 1/(2^t - 1)$ in $t$ rounds. However, their matching multi-round lower bound is restricted to a *comparison-query* model rather than arbitrary LDP protocols; our lower bounds apply to *all* $k$-round sequential and fully interactive LDP protocols.
- **Staircase complexity in statistical-query models (Abbe–Boix-Adserà–Misiakiewicz 2022/2023; Joshi–Misiakiewicz–Srebro 2024, arXiv:2407.05622):** Joshi–Misiakiewicz–Srebro characterize staircase-type function classes in SQ/online-learning models via the *leap exponent* (adaptive, scaling as $d$) and *cover exponent* (non-adaptive, scaling as $d^L$). Our $\binom{d}{\lceil L/k \rceil}$ tradeoff interpolates between these two endpoints ($k = L$ and $k = 1$) in the $k$-round interactive LDP model.
- **Fully interactive LDP lower-bound techniques (Joseph–Mao–Neel–Roth 2019, arXiv:1904.03564; Duchi–Rogers 2019; Acharya–Canonne–Sun–Tyagi 2020, arXiv:2010.06562):**
  - Step 1 of our Section 4.4 (the exact per-user product / rectangle factorization of fully interactive transcripts) is a standard technique previously used to extend information-constrained lower bounds to fully interactive protocols in Acharya–Canonne–Sun–Tyagi (2020, Appendix A).
  - Joseph–Mao–Neel–Roth (2019) give a general simulation converting *compositional* fully interactive LDP protocols into sequentially interactive protocols. That simulation does not apply to *non-compositional* protocols (where users allocate privacy budget adaptively based on the blackboard history). Our direct combination of the round-dependent truncated progressive hybrid $\widetilde{\Pi}_{\mathbf{j}}$ with the posterior-ratio $\chi^2$ contraction in Section 4.4 handles persistent local state and non-compositional pure $\varepsilon$-LDP directly.
- **Open problems NOT resolved here (Daniely–Feldman 2019, arXiv:1809.09165; Dagan–Feldman 2020, arXiv:1911.04014; Smith–Thakurta–Upadhyay 2017):** Daniely–Feldman and Dagan–Feldman explicitly identify multi-round ($r$-vs.-$(r+1)$) LDP lower bounds for learning **halfspaces**, **decision lists**, and **natural stochastic convex optimization** as major open problems. Because our staircase task relies on high-order parity monomials and Theorem 2 wraps staircase support identification into a ReLU-gated convex objective, **those three questions remain open**.

---

## 3. Problem Formulation and Main Theorems

### Definition 3.1 ($L$-Step Sparse Staircase Regression Family)
Let $d \ge 4L$ with $L \ge 2$, and set $\mu := \frac{1}{2L}$. Let $\mathcal{J}_{d, L} := \{(j_1, \dots, j_L) \in [d]^L : j_1, \dots, j_L \text{ distinct}\}$ be the set of ordered $L$-tuples of distinct coordinates. For each $\mathbf{j} = (j_1, \dots, j_L) \in \mathcal{J}_{d, L}$, define the **$L$-step staircase regression function** $f_{\mathbf{j}} : \{-1, +1\}^d \to [-1/2, 1/2]$ by
$$f_{\mathbf{j}}(x) := \mu \sum_{s=1}^{L} \prod_{a=1}^{s} x_{j_a} = \frac{1}{2L}\Big(x_{j_1} + x_{j_1} x_{j_2} + \dots + x_{j_1} x_{j_2} \cdots x_{j_L}\Big).$$
Define the joint distribution $P_{\mathbf{j}}$ on $(X, Y) \in \{-1, +1\}^d \times \{-1, +1\}$ by
$$X \sim \mathrm{Unif}\big(\{-1, +1\}^d\big), \qquad \mathbb{P}_{P_{\mathbf{j}}}(Y = y \mid X = x) := \frac{1 + y \, f_{\mathbf{j}}(x)}{2} \in \left[\frac{1}{4}, \frac{3}{4}\right].$$
Given $n$ i.i.d. labeled examples $(X_1, Y_1), \dots, (X_n, Y_n) \sim P_{\mathbf{j}}$, the learner outputs a predictor $\hat{f} : \{-1, +1\}^d \to \mathbb{R}$, evaluated by its **excess population squared risk**
$$\mathcal{E}_{\mathrm{sq}}(\hat{f}; P_{\mathbf{j}}) := \mathbb{E}_{(X,Y) \sim P_{\mathbf{j}}}\big[(\hat{f}(X) - Y)^2\big] - \inf_{g} \mathbb{E}_{P_{\mathbf{j}}}\big[(g(X) - Y)^2\big] = \|\hat{f} - f_{\mathbf{j}}\|_{L^2(\mathrm{Unif})}^2.$$

*Remark:* Staircase functions are a recognized benchmark class in statistical learning theory and feature-learning theory (Abbe–Boix-Adserà–Misiakiewicz, COLT 2022 / NeurIPS 2023; Joshi–Misiakiewicz–Srebro 2024), modeling hierarchical multi-way feature interactions where higher-order monomials build sequentially on lower-order active features. Every example $(X_i, Y_i)$ is a Boolean feature vector with a binary label, and $\|f_{\mathbf{j}}\|_{L^2(\mathrm{Unif})}^2 = L \mu^2 = \frac{1}{4L}$.

---

### Theorem 1 ($k$-Round Hierarchy for Staircase Learning in Sequential and Blackboard LDP)
Let $L \ge 2$, $d \ge \max(4L, L + 5)$, $1 \le k \le L$, $q := \lceil L/k \rceil$, $m_{k-1} := (k-1)(q-1) \le L - 1$, and $\varepsilon > 0$. Set $\gamma_\varepsilon := \frac{e^\varepsilon - 1}{e^\varepsilon + 1}$.

1. **Upper Bound ($k$-Round Sequentially Interactive Pure $\varepsilon$-LDP, $1 \le k \le L$):**
   There exists a $k$-round sequentially interactive pure $\varepsilon$-LDP protocol for which
   $$n = k \left\lceil \frac{60 L^2}{\gamma_\varepsilon^2} \binom{d}{q} \ln\!\left(9 k \binom{d}{q}\right) \right\rceil = O\!\left(\frac{L^3 \log d}{\min(\varepsilon^2, 1)} \binom{d}{\lceil L/k \rceil}\right)$$
   samples suffice, for every $\mathbf{j} \in \mathcal{J}_{d, L}$, to recover $\mathbf{j}$ exactly—and hence output $\hat{f} = f_{\mathbf{j}}$ with **exact zero excess squared risk** $\mathcal{E}_{\mathrm{sq}}(\hat{f}; P_{\mathbf{j}}) = 0$—with probability at least $2/3$.

2. **Lower Bound ($k$-Round Sequentially Interactive Pure $\varepsilon$-LDP, all $1 \le k \le L$):**
   Any $k$-round sequentially interactive pure $\varepsilon$-LDP protocol (with arbitrary public randomness and adaptive batch sizes) that achieves $\mathcal{E}_{\mathrm{sq}}(\hat{f}; P_{\mathbf{j}}) < \frac{1}{8L^2}$ with probability at least $2/3$ uniformly over $\mathbf{j} \in \mathcal{J}_{d, L}$ requires
   $$n \ge \frac{4 L^2}{3 (e^\varepsilon - 1)^2} \binom{d - m_{k-1}}{q} \ge \frac{4 L^2}{3 (e^\varepsilon - 1)^2} \binom{d - L}{q}.$$

3. **Lower Bound ($k$-Round Fully Interactive / Blackboard Pure $\varepsilon$-LDP, all $1 \le k \le L$):**
   Any $k$-round fully interactive (blackboard) pure $\varepsilon$-LDP protocol (with arbitrary public randomness, persistent local memory, arbitrary possibly non-compositional privacy allocation, and all users speaking in all $k$ rounds) achieving $\mathcal{E}_{\mathrm{sq}}(\hat{f}; P_{\mathbf{j}}) < \frac{1}{8L^2}$ with probability at least $2/3$ requires
   $$n \ge \frac{L^2}{3 k \, e^{3\varepsilon} (e^\varepsilon - 1)^2} \binom{d - m_{k-1}}{q} \ge \frac{L^2}{3 k \, e^{3\varepsilon} (e^\varepsilon - 1)^2} \binom{d - L}{q}.$$

4. **Extension to Approximate $(\varepsilon, \delta)$-LDP ($k$-Round Sequentially Interactive, all $1 \le k \le L$):**
   For any $\varepsilon > 0$ and $0 \le \delta \le \frac{1 - e^{-\varepsilon}}{100 n}$, any $k$-round sequentially interactive $(\varepsilon, \delta)$-LDP protocol achieving $\mathcal{E}_{\mathrm{sq}}(\hat{f}; P_{\mathbf{j}}) < \frac{1}{8L^2}$ with probability at least $2/3$ requires
   $$n \ge \frac{L^2}{(e^{5\varepsilon} - 1)^2} \binom{d - m_{k-1}}{q} \ge \frac{L^2}{(e^{5\varepsilon} - 1)^2} \binom{d - L}{q}.$$

*Remark 3.1 (Exact Tightness Regime and the $\lceil L/k \rceil!$ Factor):*
Restrict to the standard high-privacy regime $\varepsilon \in (0, 1]$ (for $\varepsilon > 1$, the blackboard bound carries an additional $e^{-3\varepsilon}$ factor). Comparing Theorem 1(1) against Theorem 1(2)–(3):
- **Endpoints $k = 1$ and $k = L$ (all $L \le d/4$):** Here $m_{k-1} = (k-1)(q-1) = 0$, so $\binom{d - m_{k-1}}{q} = \binom{d}{q}$ identically! Thus at $k = 1$ ($q = L$) and $k = L$ ($q = 1$), upper and lower bounds match up to $O(L \log d)$ (sequential) and $O(k L \log d)$ (blackboard) for **all** $L \le d/4$.
- **Intermediate $1 < k < L$:** The ratio of binomial factors satisfies
  $$\frac{\binom{d}{q}}{\binom{d - m_{k-1}}{q}} \le \frac{\binom{d}{q}}{\binom{d - L}{q}} = \prod_{j=0}^{q-1}\frac{d - j}{d - L - j} \le \left(1 + \frac{L}{d - 2L}\right)^q \le \exp\!\left(\frac{2 q L}{d}\right)$$
  (using $d \ge 4L$ and $q \le L$). Therefore, whenever $\lceil L/k \rceil \cdot L = O(d \log L)$—which covers **every $1 \le k \le L$ for all $L \le \sqrt{d}$** (and more generally $L \le \sqrt{d \log d}$)—both $n_{\mathrm{seq}}(k; L)$ and $n_{\mathrm{bb}}(k; L)$ match $\binom{d}{\lceil L/k \rceil}/\varepsilon^2$ up to $\mathrm{poly}(L)\log d$. Outside this regime (e.g., $k = 2, L = d/4$), $\binom{d}{q} / \binom{d - m_{k-1}}{q}$ can grow as $2^{\Omega(d)}$.
- **Binomial vs. $d^{\lceil L/k \rceil}$:** Because $d^q / \binom{d}{q} \ge q!$, replacing $\binom{d}{\lceil L/k \rceil}$ by $d^{\lceil L/k \rceil}$ is tight up to $\mathrm{poly}(L)$ only when $q = O(1)$ (for instance, at $k = 1$ and $L = \log_2 d$, $q! = (\log_2 d)! = d^{\Theta(\log\log d)} \notin \mathrm{poly}(L)$). The true sample-complexity scaling is governed by the binomial coefficient $\binom{d}{\lceil L/k \rceil}$.

*Remark 3.2 (Accuracy Caveat):*
Hardness in Theorem 1 comes solely from identifying the final coordinate $j_L$ of the staircase. Since $\|f_{\mathbf{j}}\|_{L^2}^2 = \frac{1}{4L}$, the accuracy threshold $\frac{1}{8L^2}$ is a $\frac{1}{2L}$ fraction of the total signal. For fixed $L = r + 1$ (Corollary 1.1), both signal and threshold are $\Theta_r(1)$. For growing $L$ (Corollaries 1.2–1.3), the separation holds at polynomial accuracy $1/\mathrm{poly}(L)$ rather than constant relative accuracy (learning the first $L - 1$ steps already captures a $1 - 1/L$ fraction of the variance).

### Immediate Corollaries of Theorem 1 (for $\varepsilon \in (0, 1]$)

- **Corollary 1.1 ($r$-vs.-$(r+1)$ Round Hierarchy for Arbitrary $r \ge 1$):**
  Set $L = r + 1$ (for $d \ge 4(r+1)$). At accuracy threshold $\frac{1}{8(r+1)^2}$:
  - $(r+1)$ rounds of **sequentially interactive** pure $\varepsilon$-LDP suffice with $n = O\!\left(\frac{r^3 d \log d}{\varepsilon^2}\right)$ samples.
  - $r$ rounds of **fully interactive (blackboard)** pure $\varepsilon$-LDP require $n = \Omega\!\left(\frac{r d^2}{\varepsilon^2}\right)$ samples (and $r$ rounds of sequential LDP require $\Omega\!\left(\frac{r^2 d^2}{\varepsilon^2}\right)$).
  - Comparing $(r+1)$-round *sequential* LDP to $r$-round *blackboard* LDP gives a sample-complexity gap of $\Omega\!\left(\frac{d}{r^2 \log d}\right)$:
    - For any **fixed $r \ge 1$** (yielding $\widetilde{\Omega}_r(d)$) or any **$r \le d^{1/2 - c}$** ($c > 0$ constant), this is a **polynomial** separation of $\Omega(d^{2c} / \log d)$.
    - Across the broader range **$r = o(\sqrt{d / \log d})$**, this yields a diverging **$\omega(1)$** separation.
    (Between $r$-round and $(r+1)$-round *sequential* LDP, the gap is $\Omega\!\left(\frac{d}{r \log d}\right)$, which is polynomial for $r \le d^{1 - c}$ and $\omega(1)$ for $r = o(d / \log d)$.)

- **Corollary 1.2 (Super-Polynomial Separation: $O(1)$ vs. $\Omega(\log d)$ Rounds at $1/\mathrm{poly}(\log d)$ Accuracy):**
  Set $L = \lceil \log_2 d \rceil$ (accuracy threshold $\frac{1}{8L^2} = \Theta(1 / \log^2 d)$).
  - $L = O(\log d)$ rounds of sequential LDP achieve zero excess risk with $n = O\!\left(\frac{d \log^4 d}{\varepsilon^2}\right)$ samples.
  - Any $k = O(1)$ rounds of **fully interactive blackboard** LDP require $n = \Omega\!\left(\frac{1}{\varepsilon^2} (d / \log d)^{\lceil \log_2 d / k \rceil}\right) = d^{\Omega(\log d)} / \varepsilon^2$ samples.

- **Corollary 1.3 (Polynomial vs. Super-Polynomial Separation: $\Omega(d^\beta)$ Rounds Required at $1/\mathrm{poly}(d)$ Accuracy):**
  Fix any $\beta \in (0, 1)$ and set $L = \lfloor d^\beta \rfloor$ (accuracy threshold $\frac{1}{8L^2} = \Theta(d^{-2\beta})$).
  - $L = \lfloor d^\beta \rfloor$ rounds of sequential LDP succeed with $n = O\!\left(\frac{d^{1+3\beta} \log d}{\varepsilon^2}\right) = \mathrm{poly}(d)/\varepsilon^2$ samples.
  - Any $k = o(d^\beta)$ rounds of **blackboard** LDP satisfy $q = \lceil L/k \rceil = \omega(1)$, giving $\binom{d - L}{q} \ge \big(\frac{3d}{4 d^\beta}\big)^q = d^{(1-\beta)\omega(1)} = d^{\omega(1)}$, and therefore require $n = d^{\omega(1)} / \varepsilon^2$ (super-polynomial) samples.

---

### Theorem 2 (Round-Complexity Hierarchy for a ReLU-Gated Finite-Dimensional SCO Encoding)
Let $L \ge 2$, $d \ge \max(4L, L + 5)$, $1 \le k \le L$, $q := \lceil L/k \rceil$, $m_{k-1} := (k-1)(q-1) \le L - 1$, and define the convex domain $\mathcal{W} := \Delta_d^L \subset \mathbb{R}^{Ld}$ (the $L$-fold product of the $d$-dimensional probability simplex). Let each user $i \in [n]$ draw an i.i.d. sample $\xi_i = (X_i, T_i, Y_i) \sim P_{\mathbf{j}}^{\mathrm{tag}}$ where $X_i \sim \mathrm{Unif}(\{-1,+1\}^d)$, $T_i \sim \mathrm{Unif}([L])$ independently, and $Y_i = \prod_{a=1}^{T_i} X_{i, j_a} \in \{-1, +1\}$. Define the weights $\alpha_t := 2^{-(t-1)(t+6)/2}$ ($t = 1, \dots, L$) and the stochastic loss $f : \mathcal{W} \times (\{-1,+1\}^d \times [L] \times \{-1,+1\}) \to \mathbb{R}$ by
$$f(w; X, T, Y) := \begin{cases}
-\alpha_1 Y \langle w^{(1)}, X \rangle & \text{if } T = 1, \\
\alpha_t \, \mathrm{ReLU}\!\left(\sum_{s=1}^{t-1} \langle w^{(s)}, X \rangle - (t - 2) - \frac{1}{2} Y \langle w^{(t)}, X \rangle\right) & \text{if } T = t \ge 2,
\end{cases}$$
where $\mathrm{ReLU}(u) = \max(0, u)$. Then:
1. For every $\xi$, $f(\cdot; \xi)$ is **jointly convex** on $\mathcal{W}$ and **$1$-Lipschitz with respect to $\|\cdot\|_1$** ($\|\nabla_w f(w; \xi)\|_\infty \le 1$).
2. The population risk $F_{\mathbf{j}}(w) := \mathbb{E}_{\xi \sim P_{\mathbf{j}}^{\mathrm{tag}}}[f(w; \xi)]$ has unique minimizer $w^* = (e_{j_1}, \dots, e_{j_L}) \in \Delta_d^L$ and satisfies the global excess-risk bound
   $$F_{\mathbf{j}}(w) - F_{\mathbf{j}}(w^*) \ge \frac{1}{2L} \sum_{t=1}^{L} \alpha_t 2^{-t} \big(1 - w^{(t)}_{j_t}\big) \qquad \forall w \in \Delta_d^L.$$
3. Let $\tau_L := \frac{\alpha_L}{2^{L+2} L} = \frac{2^{-L(L+7)/2 + 1}}{L}$. For every $1 \le k \le L$ and $\varepsilon > 0$ (with $\gamma_\varepsilon = \frac{e^\varepsilon - 1}{e^\varepsilon + 1}$):
   - **$k$-round sequential LDP upper bound:**
     $$n = k \left\lceil \frac{15 L^2}{\gamma_\varepsilon^2} \binom{d}{q} \ln\!\left(9 k \binom{d}{q}\right) \right\rceil = O\!\left(\frac{L^3 \log d}{\min(\varepsilon^2, 1)} \binom{d}{\lceil L/k \rceil}\right)$$
     samples suffice to recover $\mathbf{j}$ exactly and output $\hat{w} = (e_{\hat{j}_1}, \dots, e_{\hat{j}_L})$ achieving **exact zero excess risk** $F_{\mathbf{j}}(\hat{w}) - F_{\mathbf{j}}(w^*) = 0$ with probability $\ge 2/3$.
   - **$k$-round sequential and blackboard LDP lower bounds (all $1 \le k \le L$):** Achieving $F_{\mathbf{j}}(\hat{w}) - F_{\mathbf{j}}(w^*) < \tau_L$ with probability $\ge 2/3$ requires
     $$n \ge \frac{L}{3(e^\varepsilon - 1)^2} \binom{d - m_{k-1}}{q} \quad \text{(sequential LDP)}, \qquad n \ge \frac{L}{12 k \, e^{3\varepsilon} (e^\varepsilon - 1)^2} \binom{d - m_{k-1}}{q} \quad \text{(blackboard LDP)},$$
     i.e., $\Omega\!\left(\frac{L}{\varepsilon^2} \binom{d - m_{k-1}}{q}\right)$ (sequential) and $\Omega\!\left(\frac{L}{k \varepsilon^2} \binom{d - m_{k-1}}{q}\right)$ (blackboard) for $\varepsilon \in (0, 1]$.

*Remark 3.3 (Scope and Limitations of Theorem 2):*
- **Meaningful for fixed $r$:** Setting $L = r + 1$, the accuracy threshold $\tau_{r+1}$ is a constant independent of $d$ ($\tau_2 \approx 2.0 \times 10^{-3}$, $\tau_3 \approx 2.0 \times 10^{-5}$, $\tau_4 \approx 1.2 \times 10^{-7}$, $\tau_5 \approx 3.7 \times 10^{-10}$, $\tau_6 \approx 6.1 \times 10^{-13}$), yielding a legitimate asymptotic $r$-vs.-$(r+1)$ separation ($\widetilde{O}_r(d/\varepsilon^2)$ vs. $\Omega_r(d^2/\varepsilon^2)$ as $d \to \infty$) for finite-dimensional $1$-Lipschitz SCO on $\Delta_d^{r+1}$.
- **Sub-polynomial accuracy for growing $L$:** Because $\tau_L = 2^{-\Theta(L^2)}$, for $L \gg \sqrt{\log d}$ the threshold falls below every $1/\mathrm{poly}(d)$, so Theorem 2 does **not** yield an $\omega(1)$-round SCO separation at $1/\mathrm{poly}(d)$ accuracy (in contrast to Theorem 1, which achieves polynomial accuracy $\frac{1}{8L^2}$ for all $L \le d/4$).
- **Contrived encoding, not natural SCO:** The loss $f(w; \xi)$ is explicitly engineered as a convex wrapper around staircase support identification, with corner minimizer $w^* = (e_{j_1}, \dots, e_{j_L})$, and the lower bound decodes only the final block. Accordingly, Theorem 2 should **not** be interpreted as settling the round complexity of natural stochastic convex optimization (e.g., standard $\ell_2$-Lipschitz SCO or GLMs; cf. Dagan–Feldman 2020), which remains open.

---

## 4. Full Proofs

### 4.1 Proof of Theorem 1(1): $k$-Round Sequentially Interactive Upper Bound

Let $q = \lceil L/k \rceil$, $\mu = \frac{1}{2L}$, and $\gamma_\varepsilon = \frac{e^\varepsilon - 1}{e^\varepsilon + 1}$. Partition $[L]$ into $k$ contiguous blocks of sizes $s_1, \dots, s_k \in \{\lfloor L/k \rfloor, q\}$ with $\sum_{t=1}^k s_t = L$, and let $b_t := \sum_{u=1}^t s_u$ ($b_0 = 0, b_k = L$). Set $n_0 := \left\lceil \frac{60 L^2}{\gamma_\varepsilon^2}\binom{d}{q}\ln\!\big(9k\binom{d}{q}\big) \right\rceil$ and $n := k n_0$, partitioning the $n$ users into $k$ disjoint batches $S_1, \dots, S_k$ of size $n_0$.

Maintain an ordered tuple $\hat{A}_{t-1} = (\hat{j}_1, \dots, \hat{j}_{b_{t-1}})$ (initially empty). In Round $t \in [k]$:
1. The curator broadcasts $\hat{A}_{t-1}$. Define the candidate extension family
   $$\mathcal{B}_t := \bigcup_{u=1}^{s_t} \binom{[d] \setminus \hat{A}_{t-1}}{u}.$$
   Since $s_t \le q \le L \le d/4$, consecutive binomial terms satisfy $\frac{\binom{d - b_{t-1}}{u-1}}{\binom{d - b_{t-1}}{u}} = \frac{u}{d - b_{t-1} - u + 1} \le \frac{L}{d - L + 1} < \frac{1}{3}$, so
   $$|\mathcal{B}_t| \le \binom{d}{s_t} \sum_{r=0}^{\infty} 3^{-r} = \frac{3}{2} \binom{d}{s_t} \le \frac{3}{2} \binom{d}{q}.$$
2. Each user $i \in S_t$ independently samples $B_i \sim \mathrm{Unif}(\mathcal{B}_t)$, computes $V_i := Y_i \prod_{a \in \hat{A}_{t-1} \cup B_i} X_{i, a} \in \{-1, +1\}$, and sends $(B_i, Z_i)$ where $Z_i \in \{-1, +1\}$ is $\varepsilon$-randomized response: $\mathbb{P}(Z_i = V_i \mid V_i) = \frac{e^\varepsilon}{e^\varepsilon + 1}$.
   - **Privacy:** Since $B_i$ is independent of $(X_i, Y_i)$ and $Z_i$ is $\varepsilon$-RR of a binary bit $V_i$, $(B_i, Z_i)$ is pure $\varepsilon$-LDP. Each user speaks in only one round.
3. For each $B \in \mathcal{B}_t$, the curator computes the unbiased Horvitz–Thompson estimator
   $$\widehat{\theta}_B := \frac{|\mathcal{B}_t|}{n_0 \gamma_\varepsilon} \sum_{i \in S_t} \mathbf{1}[B_i = B] \, Z_i.$$
   Conditioned on the induction event $\hat{A}_{t-1} = (j_1, \dots, j_{b_{t-1}})$, for every $B \in \mathcal{B}_t$ we have $\mathbb{E}[V_i \mid B_i = B] = \mathbb{E}[Y \prod_{a \in \hat{A}_{t-1} \cup B} X_a]$, which by orthogonality of Walsh characters equals $\mu$ if $B = B_u^* := \{j_{b_{t-1}+1}, \dots, j_{b_{t-1}+u}\}$ for some $u \in [s_t]$, and $0$ otherwise. Thus $\mathbb{E}[\widehat{\theta}_B] = \mu \mathbf{1}[B \in \{B_1^*, \dots, B_{s_t}^*\}]$.
4. **Concentration (Bernstein's inequality):** For fixed $B \in \mathcal{B}_t$, let $W_i := \mathbf{1}[B_i = B] Z_i$. Then $|W_i| \le 1$ and $\mathrm{Var}(W_i) \le \mathbb{E}[W_i^2] = \frac{1}{|\mathcal{B}_t|}$. Applying Bernstein's inequality with deviation $\tau = \frac{\mu}{2} = \frac{1}{4L}$:
   $$\mathbb{P}\!\left(|\widehat{\theta}_B - \mathbb{E}[\widehat{\theta}_B]| \ge \frac{\mu}{2}\right) \le 2 \exp\!\left(-\frac{\frac{1}{2}\big(\frac{n_0 \gamma_\varepsilon \mu}{2|\mathcal{B}_t|}\big)^2}{\frac{n_0}{|\mathcal{B}_t|} + \frac{1}{3}\cdot 2 \cdot \frac{n_0 \gamma_\varepsilon \mu}{2|\mathcal{B}_t|}}\right) = 2 \exp\!\left(-\frac{n_0 \gamma_\varepsilon^2}{32 L^2 |\mathcal{B}_t| \big(1 + \frac{\gamma_\varepsilon}{6L}\big)}\right) \le 2 \exp\!\left(-\frac{n_0 \gamma_\varepsilon^2}{40 L^2 |\mathcal{B}_t|}\right),$$
   since $\frac{\gamma_\varepsilon}{6L} < \frac{1}{12}$ and $32(1 + \frac{1}{12}) < 40$.
5. Taking a union bound over all $|\mathcal{B}_t|$ subsets in round $t$ and all $k$ rounds, the probability of any deviation $\ge \mu/2$ across all $k$ rounds is at most
   $$\sum_{t=1}^{k} 2 |\mathcal{B}_t| \exp\!\left(-\frac{n_0 \gamma_\varepsilon^2}{40 L^2 |\mathcal{B}_t|}\right) \le 3 k \binom{d}{q} \exp\!\left(-\frac{n_0 \gamma_\varepsilon^2}{60 L^2 \binom{d}{q}}\right) \le \frac{1}{3}$$
   by our choice of $n_0$. On this event, for each $u = 1, \dots, s_t$, the unique maximizer $\hat{B}_u \in \binom{[d]\setminus\hat{A}_{t-1}}{u}$ of $\widehat{\theta}_B$ equals $B_u^*$, so taking set differences $\hat{B}_u \setminus \hat{B}_{u-1}$ recovers $(\hat{j}_{b_{t-1}+1}, \dots, \hat{j}_{b_t}) = (j_{b_{t-1}+1}, \dots, j_{b_t})$ in exact order. Outputting $\hat{f} = f_{\hat{\mathbf{j}}}$ yields $\mathcal{E}_{\mathrm{sq}}(\hat{f}; P_{\mathbf{j}}) = 0$. Finally, since $d \ge 4L \ge 4k$, $\ln(9k\binom{d}{q}) = O(q \log d)$ and $k q = k\lceil L/k \rceil < 2L$, so $n = k n_0 = O\!\left(\frac{L^3 \log d}{\min(\varepsilon^2, 1)} \binom{d}{q}\right)$. $\square$

---

### 4.2 Key Technical Lemmas for the Lower Bounds

Let $P_0 := \mathrm{Unif}(\{-1, +1\}^d \times \{-1, +1\})$. For $\mathbf{j} \in \mathcal{J}_{d, L}$ and $m \in \{0, 1, \dots, L\}$, define the **$m$-truncated staircase distribution** $P_{\mathbf{j}}^{(\le m)}$ on $\{-1, +1\}^d \times \{-1, +1\}$ by
$$\frac{P_{\mathbf{j}}^{(\le m)}(x, y)}{P_0(x, y)} := 1 + \mu y \sum_{s=1}^{m} \prod_{a=1}^{s} x_{j_a}.$$
Observe three immediate properties:
- $P_{\mathbf{j}}^{(\le 0)} = P_0$ and $P_{\mathbf{j}}^{(\le L)} = P_{\mathbf{j}}$.
- $P_{\mathbf{j}}^{(\le m)}$ is a valid probability distribution (since $\mu m \le \frac{1}{2}$) depending **only** on the prefix $(j_1, \dots, j_m)$ (and independent of $\mathbf{j}$ when $m = 0$).
- The density difference is an exact linear combination of Walsh characters:
  $$\frac{P_{\mathbf{j}}(x, y) - P_{\mathbf{j}}^{(\le m)}(x, y)}{P_0(x, y)} = \mu \sum_{\ell = m+1}^{L} \chi_{\{Y, j_1, \dots, j_\ell\}}(x, y), \qquad \chi_{\{Y\} \cup S}(x, y) := y \prod_{a \in S} x_a.$$

#### Lemma 4.1 (Weighted-Parseval Fourier Contraction, all $1 \le k \le L$)
Let $d \ge 4L$, $1 \le k \le L$, $q = \lceil L/k \rceil \ge 1$, and fix $t \in [k]$. Set $m_{t-1} := (t-1)(q-1)$ and $m_t := t(q-1)$ (noting $m_k = k(q-1) \le L - 1$, and when $k = L$, $q = 1$ and $m_{t-1} = m_t = 0$). Fix any prefix $(j_1, \dots, j_{m_{t-1}})$ of distinct indices in $[d]$ (empty if $m_{t-1} = 0$), and let $(J_{m_{t-1}+1}, \dots, J_L)$ be drawn uniformly at random from ordered tuples of distinct indices in $R_{t-1} := [d] \setminus \{j_1, \dots, j_{m_{t-1}}\}$. Then for **every** measurable function $g : \{-1,+1\}^{d+1} \to \mathbb{R}$ (independent of $J_{m_{t-1}+1}, \dots, J_L$):
$$\mathbb{E}_{J_{m_{t-1}+1}, \dots, J_L}\!\left[\left(\mathbb{E}_{(X,Y) \sim P_0}\!\left[g(X, Y) \cdot \frac{P_{\mathbf{J}}(X, Y) - P_{\mathbf{J}}^{(\le m_t)}(X, Y)}{P_0(X, Y)}\right]\right)^2\right] \le \left(\mu^2 \sum_{\ell = m_t + 1}^{L} \frac{1}{\binom{d - m_{t-1}}{\ell - m_{t-1}}}\right) \|g\|_{L^2(P_0)}^2 \le \frac{3 \mu^2}{2 \binom{d - m_{t-1}}{q}} \, \|g\|_{L^2(P_0)}^2.$$
In particular, since $m_{t-1} \le m_{k-1} = (k-1)(q-1) \le L - 1$, the right-hand side is at most $\frac{3 \mu^2}{2 \binom{d - m_{k-1}}{q}} \|g\|_{L^2(P_0)}^2 \le \frac{3 \mu^2}{2 \binom{d - L}{q}} \|g\|_{L^2(P_0)}^2$.

**Proof.** Expand $g$ in the orthonormal Walsh-Fourier basis of $L^2(P_0)$:
$$\mathbb{E}_{P_0}\!\left[g \cdot \frac{P_{\mathbf{J}} - P_{\mathbf{J}}^{(\le m_t)}}{P_0}\right] = \mu \sum_{\ell = m_t + 1}^{L} \widehat{g}\big(\{Y, j_1, \dots, j_{m_{t-1}}, J_{m_{t-1}+1}, \dots, J_\ell\}\big).$$
For each $\ell \in \{m_t + 1, \dots, L\}$, set $s_\ell := \ell - m_{t-1}$. Notice that $s_{m_t + 1} = (m_t - m_{t-1}) + 1 = q \ge 1$ and $s_L = L - m_{t-1} \le L$. Apply weighted Cauchy–Schwarz with weights $w_\ell := \binom{d - m_{t-1}}{s_\ell}$:
$$\left(\mu \sum_{\ell = m_t + 1}^{L} \widehat{g}(\chi_\ell(\mathbf{J}))\right)^2 \le \mu^2 \left(\sum_{\ell = m_t + 1}^{L} \frac{1}{\binom{d - m_{t-1}}{s_\ell}}\right) \left(\sum_{\ell = m_t + 1}^{L} \binom{d - m_{t-1}}{s_\ell} \widehat{g}(\chi_\ell(\mathbf{J}))^2\right).$$
- **Bounding the expectation of the second factor:** As $(J_{m_{t-1}+1}, \dots, J_L)$ ranges uniformly over ordered distinct tuples in $R_{t-1}$ (which has $|R_{t-1}| = d - m_{t-1}$), the unordered subset $S_\ell := \{J_{m_{t-1}+1}, \dots, J_\ell\}$ is **uniformly distributed** over $\binom{R_{t-1}}{s_\ell}$. Therefore, for every $\ell$:
  $$\mathbb{E}\!\left[\binom{d - m_{t-1}}{s_\ell} \widehat{g}(\chi_\ell(\mathbf{J}))^2\right] = \sum_{S \in \binom{R_{t-1}}{s_\ell}} \widehat{g}\big(\{Y, j_1, \dots, j_{m_{t-1}}\} \cup S\big)^2.$$
  As $\ell$ varies over $\{m_t + 1, \dots, L\}$, the subset sizes $s_\ell = \ell - m_{t-1}$ are all distinct, so the resulting collections of Walsh characters are **pairwise disjoint**. By Parseval's identity, summing over $\ell = m_t + 1, \dots, L$ gives at most $\|g\|_{L^2(P_0)}^2$. (Indeed, the intermediate bound $\mu^2 \sum_{\ell=m_t+1}^L \binom{d - m_{t-1}}{s_\ell}^{-1}$ is the **exact** top eigenvalue of this quadratic form on $L^2(P_0)$, attained by setting $\widehat{g}(\{Y, j_1, \dots, j_{m_{t-1}}\} \cup S) = \binom{d - m_{t-1}}{|S|}^{-1}$ for all $|S| \in \{q, \dots, L - m_{t-1}\}$.)
- **Bounding the first factor:** For every $s \in \{q, \dots, L - m_{t-1} - 1\}$ (including $q = 1, m_{t-1} = 0$ when $k = L$), we have $m_{t-1} + s \le L - 1$, so since $d \ge 4L$:
  $$\frac{\binom{d - m_{t-1}}{s}}{\binom{d - m_{t-1}}{s+1}} = \frac{s + 1}{d - m_{t-1} - s} \le \frac{L}{d - L + 1} \le \frac{L}{3L + 1} < \frac{1}{3}.$$
  Hence the sum is bounded by the geometric series $\frac{1}{\binom{d - m_{t-1}}{q}} \sum_{r=0}^\infty 3^{-r} = \frac{3}{2 \binom{d - m_{t-1}}{q}}$. Finally, $m_{t-1} \le m_{k-1} \le L - 1 \implies \binom{d - m_{t-1}}{q} \ge \binom{d - m_{k-1}}{q} \ge \binom{d - L}{q}$. $\square$

#### Lemma 4.2 (Popoviciu Variance Bound for $\varepsilon$-LDP Ratios)
If $h : \mathcal{X} \to [e^{-\varepsilon}, e^\varepsilon]$ satisfies $\mathbb{E}_{P_0}[h(X)] = 1$, then $\mathbb{E}_{P_0}[(h(X) - 1)^2] \le e^{-\varepsilon}(e^\varepsilon - 1)^2$.

**Proof.** Let $W = h(X) - 1 \in [a, b]$ with $a = e^{-\varepsilon} - 1 \le 0$, $b = e^\varepsilon - 1 \ge 0$, and $\mathbb{E}[W] = 0$. Since $(b - W)(W - a) \ge 0$ pointwise, $W^2 \le (a + b)W - ab$; taking expectations yields $\mathbb{E}[W^2] \le -ab = (e^\varepsilon - 1)(1 - e^{-\varepsilon}) = e^{-\varepsilon}(e^\varepsilon - 1)^2$. $\square$

#### Lemma 4.3 (Packing / Error Lower Bound Under Ignorance of $J_L$)
For any fixed predictor $\hat{f} : \{-1, +1\}^d \to \mathbb{R}$ and any fixed prefix $(j_1, \dots, j_{L-1})$, at most one index $j_L \in [d] \setminus \{j_1, \dots, j_{L-1}\}$ satisfies $\|\hat{f} - f_{(j_1, \dots, j_L)}\|_{L^2}^2 < \frac{1}{2}\mu^2 = \frac{1}{8L^2}$.

**Proof.** If two distinct $k_1 \ne k_2$ in $[d] \setminus \{j_1, \dots, j_{L-1}\}$ both satisfied $\|\hat{f} - f_{k_r}\|_{L^2} < \frac{\mu}{\sqrt{2}}$, then by the $L^2$ triangle inequality $\|f_{k_1} - f_{k_2}\|_{L^2} < \sqrt{2}\,\mu$. However, $f_{k_1}(x) - f_{k_2}(x) = \mu (\prod_{a=1}^{L-1} x_{j_a})(x_{k_1} - x_{k_2})$, whose $L^2$ norm is exactly $\sqrt{2}\,\mu$, a contradiction. $\square$

---

### 4.3 Proof of Theorem 1(2): $k$-Round Sequentially Interactive Lower Bound (all $1 \le k \le L$)

Let $\mathbf{J} \sim \mathrm{Unif}(\mathcal{J}_{d, L})$, fix public randomness $U = u$, and set $m_t := t(q - 1)$ for $t = 0, 1, \dots, k$ (where $q = \lceil L/k \rceil \ge 1$). Note that $m_k = k(q - 1) \le L - 1$ for every $1 \le k \le L$: writing $L = ak + b$ with $a \ge 1, 0 \le b \le k - 1$, if $b = 0$ then $k(a - 1) = L - k \le L - 1$, and if $b \ge 1$ then $k a = L - b \le L - 1$. In particular, when $k = L$ ($q = 1$), $m_t = 0$ for all $t$, so $P_{\mathbf{j}}^{(\le m_t)} = P_0$ in every round.

**Progressive Hybrid Construction.** For each $\mathbf{j} \in \mathcal{J}_{d, L}$, let $\Pi_{\mathbf{j}}(Z^{(\le k)})$ be the transcript distribution under the true data distribution $P_{\mathbf{j}}$. Define the **progressive hybrid** transcript distribution $\widetilde{\Pi}_{\mathbf{j}}(Z^{(\le k)})$ by running the exact same $k$-round protocol, except that in each round $t \in [k]$, every user $i \in S_t(Z^{(\le t-1)}, u)$ draws their sample from the truncated distribution $P_{\mathbf{j}}^{(\le m_t)}$ instead of $P_{\mathbf{j}}$:
$$\widetilde{\Pi}_{\mathbf{j}}\big(z^{(t)} \mid z^{(\le t-1)}\big) := \prod_{i \in S_t(z^{(\le t-1)}, u)} \big(Q_i^{(t)}(\cdot \mid \cdot;\, z^{(\le t-1)}, u) P_{\mathbf{j}}^{(\le m_t)}\big)(z_i^{(t)}).$$
By induction on $t$:
1. $\widetilde{\Pi}_{\mathbf{j}}(Z^{(\le t)})$ depends **only** on $(j_1, \dots, j_{m_t})$ (and is independent of $\mathbf{j}$ when $k = L$, where $m_t = 0$). Hence at the start of round $t$, $Z^{(\le t-1)}$ under $\widetilde{\Pi}_{\mathbf{J}}$ is **independent of $(J_{m_{t-1}+1}, \dots, J_L)$** conditioned on $(J_1, \dots, J_{m_{t-1}})$.
2. At the end of round $k$, since $m_k \le L - 1$, the full transcript $Z^{(\le k)}$ under $\widetilde{\Pi}_{\mathbf{J}}$ is **completely independent of $J_L$** conditioned on $(J_1, \dots, J_{L-1})$.

**KL Chain Rule + Single-User Contraction.** By the chain rule for KL divergence:
$$\mathbb{E}_{\mathbf{J}}\!\left[D_{\mathrm{KL}}\!\big(\widetilde{\Pi}_{\mathbf{J}}(Z^{(\le k)}) \,\|\, \Pi_{\mathbf{J}}(Z^{(\le k)})\big)\right] = \sum_{t=1}^{k} \mathbb{E}_{\mathbf{J}} \, \mathbb{E}_{z \sim \widetilde{\Pi}_{\mathbf{J}}(Z^{(\le t-1)})}\!\left[\sum_{i \in S_t(z, u)} D_{\mathrm{KL}}\!\Big(Q_i^{(t)} P_{\mathbf{J}}^{(\le m_t)} \,\Big\|\, Q_i^{(t)} P_{\mathbf{J}}\Big)\right].$$
Fix $t \in [k]$, $(J_1, \dots, J_{m_{t-1}})$, and $z = z^{(\le t-1)}$ (which fixes $S_t(z, u)$ and each channel $Q := Q_i^{(t)}(\cdot \mid \cdot; z, u)$). For any $i \in S_t(z, u)$, let $\nu := Q P_0$ be the dominating measure (by pure $\varepsilon$-LDP, $Q(\cdot \mid x, y) \ll \nu$ with density $q(z' \mid x, y) := \frac{dQ(\cdot \mid x, y)}{d\nu}(z') \in [e^{-\varepsilon}, e^\varepsilon]$ $\nu$-a.s., and $\frac{d(Q P_{\mathbf{J}})}{d\nu}(z') \ge e^{-\varepsilon}$). Then
$$D_{\mathrm{KL}}\big(Q P_{\mathbf{J}}^{(\le m_t)} \,\|\, Q P_{\mathbf{J}}\big) \le \chi^2\big(Q P_{\mathbf{J}}^{(\le m_t)} \,\|\, Q P_{\mathbf{J}}\big) \le e^\varepsilon \int \left(\frac{d(Q P_{\mathbf{J}})}{d\nu}(z') - \frac{d(Q P_{\mathbf{J}}^{(\le m_t)})}{d\nu}(z')\right)^2 d\nu(z').$$
Defining $g_{z'}(x, y) := q(z' \mid x, y) - 1$, we have $\mathbb{E}_{P_0}[g_{z'}] = 0$, $g_{z'} + 1 \in [e^{-\varepsilon}, e^\varepsilon]$, and
$$\frac{d(Q P_{\mathbf{J}})}{d\nu}(z') - \frac{d(Q P_{\mathbf{J}}^{(\le m_t)})}{d\nu}(z') = \mathbb{E}_{P_0}\!\left[g_{z'}(X, Y) \cdot \frac{P_{\mathbf{J}}(X, Y) - P_{\mathbf{J}}^{(\le m_t)}(X, Y)}{P_0(X, Y)}\right].$$
Taking expectation over $(J_{m_{t-1}+1}, \dots, J_L)$ and applying Lemmas 4.1 and 4.2:
$$\mathbb{E}_{J_{m_{t-1}+1}, \dots, J_L}\!\left[D_{\mathrm{KL}}\big(Q P_{\mathbf{J}}^{(\le m_t)} \,\|\, Q P_{\mathbf{J}}\big)\right] \le e^\varepsilon \int \frac{3 \mu^2}{2 \binom{d - m_{k-1}}{q}} \mathbb{E}_{P_0}[g_{z'}^2] \, d\nu(z') \le \frac{3 \mu^2 (e^\varepsilon - 1)^2}{2 \binom{d - m_{k-1}}{q}},$$
where the factor $e^\varepsilon$ cancels $e^{-\varepsilon}$ from Lemma 4.2 identically. Summing over $i \in S_t(z, u)$ and $t = 1, \dots, k$ using $\sum_{t=1}^k |S_t(z, u)| \le n$ (even for adaptive batch sizes) and $\mu = \frac{1}{2L}$ yields
$$\mathbb{E}_{\mathbf{J}}\!\left[D_{\mathrm{KL}}\!\big(\widetilde{\Pi}_{\mathbf{J}}(Z^{(\le k)}) \,\|\, \Pi_{\mathbf{J}}(Z^{(\le k)})\big)\right] \le \frac{3 n (e^\varepsilon - 1)^2}{8 L^2 \binom{d - m_{k-1}}{q}}.$$

**Reduction to Excess Risk.** By Lemma 4.3 and independence of $Z^{(\le k)}$ from $J_L$ under $\widetilde{\Pi}_{\mathbf{J}}$, $\mathbb{P}_{\mathbf{J}, \widetilde{\Pi}_{\mathbf{J}}}(\mathcal{E}_{\mathrm{sq}}(\hat{f}; P_{\mathbf{J}}) < \frac{1}{8L^2}) \le \frac{1}{d - L + 1} \le \frac{1}{6}$ (for $d \ge L + 5$). By Pinsker's inequality and Jensen's inequality:
$$\frac{2}{3} \le \mathbb{P}_{\mathbf{J}, \Pi_{\mathbf{J}}}\!\left(\mathcal{E}_{\mathrm{sq}}(\hat{f}; P_{\mathbf{J}}) < \frac{1}{8L^2}\right) \le \frac{1}{6} + \sqrt{\frac{1}{2} \mathbb{E}_{\mathbf{J}}\!\left[D_{\mathrm{KL}}\big(\widetilde{\Pi}_{\mathbf{J}} \,\|\, \Pi_{\mathbf{J}}\big)\right]} \implies \mathbb{E}_{\mathbf{J}}\!\left[D_{\mathrm{KL}}\big(\widetilde{\Pi}_{\mathbf{J}} \,\|\, \Pi_{\mathbf{J}}\big)\right] \ge \frac{1}{2}.$$
Substituting our KL bound yields $n \ge \frac{4 L^2}{3 (e^\varepsilon - 1)^2} \binom{d - m_{k-1}}{q} \ge \frac{4 L^2}{3 (e^\varepsilon - 1)^2} \binom{d - L}{q}$. $\square$

---

### 4.4 Proof of Theorem 1(3): $k$-Round Fully Interactive (Blackboard) Lower Bound (all $1 \le k \le L$)

To handle persistent user samples $X_i$, persistent local memory $R_i$, and arbitrary (possibly non-compositional) pure $\varepsilon$-LDP mechanisms across all $k$ rounds, we combine the standard per-user rectangle factorization of blackboard transcripts (Acharya–Canonne–Sun–Tyagi 2020, Appendix A) with a round-dependent progressive hybrid and posterior-ratio $\chi^2$ contraction.

For readability we write sums over discrete messages $z'$; for arbitrary non-discrete measurable message spaces, every step holds verbatim by replacing point masses $\mathcal{Q}_{i, \le t}(z_i^{(\le t)} \mid x_i; \dots)$ with their Radon–Nikodym densities $\frac{d\mathcal{Q}_{i, \le t}(\cdot \mid x_i; \dots)}{d\nu_{i, \le t}}(z_i^{(\le t)})$ (which exist and lie in $[e^{-\varepsilon}, e^\varepsilon]$ a.s. by pure $\varepsilon$-LDP; see Definition 1.2) and sums with integrals over reachable transcripts.

**Step 1: Exact Rectangle Factorization and Marginal Consistency (Acharya–Canonne–Sun–Tyagi 2020, Appendix A).**
Fix public randomness $U = u$ and any $\mathbf{j} \in \mathcal{J}_{d, L}$. Because private coins $R_1, \dots, R_n$ are independent across users, for every round $t \in [k]$ and every reachable transcript $z^{(\le t)}$,
$$\mathbb{P}_{R_1, \dots, R_n}\big(Z^{(\le t)} = z^{(\le t)} \mid X_1 = x_1, \dots, X_n = x_n, U = u\big) = \prod_{i=1}^{n} \mathcal{Q}_{i, \le t}\big(z_i^{(\le t)} \mid x_i;\, z_{-i}^{(\le t-1)}, u\big).$$
Since $X_1, \dots, X_n \stackrel{\text{i.i.d.}}{\sim} P_{\mathbf{j}}$, taking expectations over $X_1, \dots, X_n$ yields
$$\Pi_{\mathbf{j}}\big(z^{(\le t)}\big) = \prod_{i=1}^{n} \mathbb{E}_{X_i \sim P_{\mathbf{j}}}\!\left[\mathcal{Q}_{i, \le t}\big(z_i^{(\le t)} \mid X_i;\, z_{-i}^{(\le t-1)}, u\big)\right].$$
Dividing $\Pi_{\mathbf{j}}(z^{(\le t)})$ by $\Pi_{\mathbf{j}}(z^{(\le t-1)})$, the round-$t$ conditional transition kernel factorizes **exactly** across users:
$$\Pi_{\mathbf{j}}\big(z^{(t)} \mid z^{(\le t-1)}\big) = \prod_{i=1}^{n} \Pi_{\mathbf{j}, i}\big(z_i^{(t)} \mid z^{(\le t-1)}\big), \qquad \Pi_{\mathbf{j}, i}\big(z' \mid z^{(\le t-1)}\big) := \frac{\mathbb{E}_{P_{\mathbf{j}}}\big[\mathcal{Q}_{i, \le t}(z_i^{(\le t-1)}, z' \mid X;\, z_{-i}^{(\le t-1)}, u)\big]}{\mathbb{E}_{P_{\mathbf{j}}}\big[\mathcal{Q}_{i, \le t-1}(z_i^{(\le t-1)} \mid X;\, z_{-i}^{(\le t-2)}, u)\big]}.$$
Moreover, for every fixed $(x_i, u, z^{(\le t-1)})$, the events $\{R_i \in \mathcal{R}_{i, \le t}(x_i, (z^{(\le t-1)}, z'), u)\}$ over $z'$ partition $\{R_i \in \mathcal{R}_{i, \le t-1}(x_i, z^{(\le t-1)}, u)\}$, so
$$\sum_{z'} \mathcal{Q}_{i, \le t}\big(z_i^{(\le t-1)}, z' \mid x_i;\, z_{-i}^{(\le t-1)}, u\big) = \mathcal{Q}_{i, \le t-1}\big(z_i^{(\le t-1)} \mid x_i;\, z_{-i}^{(\le t-2)}, u\big) \qquad \forall x_i.$$
By induction backwards from $k$ to $t$, marginalizing the pure $\varepsilon$-LDP condition $\mathcal{Q}_{i, \le k}(\cdot \mid x) \le e^\varepsilon \mathcal{Q}_{i, \le k}(\cdot \mid x')$ over future messages $z_i^{(k)}, \dots, z_i^{(t+1)}$ implies that **for every $t \in [k]$ and every reachable prefix $z^{(\le t)}$**:
$$\mathcal{Q}_{i, \le t}\big(z_i^{(\le t)} \mid x;\, z_{-i}^{(\le t-1)}, u\big) \le e^\varepsilon \, \mathcal{Q}_{i, \le t}\big(z_i^{(\le t)} \mid x';\, z_{-i}^{(\le t-1)}, u\big) \qquad \forall x, x' \in \mathcal{X}.$$

**Step 2: Blackboard Progressive Hybrid $\widetilde{\Pi}_{\mathbf{j}}$.**
Set $m_t := t(q-1)$ ($1 \le k \le L$, so $m_k \le L - 1$, and $m_t = 0$ for all $t$ when $k = L$). Define the progressive hybrid transcript distribution $\widetilde{\Pi}_{\mathbf{j}}$ sequentially over $t = 1, \dots, k$ by specifying its round-$t$ conditional kernel $\widetilde{\Pi}_{\mathbf{j}}(z^{(t)} \mid z^{(\le t-1)}) := \prod_{i=1}^n \widetilde{\Pi}_{\mathbf{j}, i}(z_i^{(t)} \mid z^{(\le t-1)})$ where
$$\widetilde{\Pi}_{\mathbf{j}, i}\big(z' \mid z^{(\le t-1)}\big) := \frac{\mathbb{E}_{P_{\mathbf{j}}^{(\le m_t)}}\big[\mathcal{Q}_{i, \le t}(z_i^{(\le t-1)}, z' \mid X;\, z_{-i}^{(\le t-1)}, u)\big]}{\mathbb{E}_{P_{\mathbf{j}}^{(\le m_t)}}\big[\mathcal{Q}_{i, \le t-1}(z_i^{(\le t-1)} \mid X;\, z_{-i}^{(\le t-2)}, u)\big]}.$$
By the marginal-consistency identity $\sum_{z'} \mathcal{Q}_{i, \le t} = \mathcal{Q}_{i, \le t-1}$ above, $\sum_{z'} \widetilde{\Pi}_{\mathbf{j}, i}(z' \mid z^{(\le t-1)}) = 1$ identically (with identical support to $\Pi_{\mathbf{j}}$ by pure $\varepsilon$-LDP), so $\widetilde{\Pi}_{\mathbf{j}}$ is a valid joint probability distribution on $Z^{(\le k)}$ whose prefix $Z^{(\le t)}$ depends **only** on $(j_1, \dots, j_{m_t})$. (When $k = L$, $P_{\mathbf{j}}^{(\le m_t)} = P_0$ for all $t$, so $\widetilde{\Pi}_{\mathbf{j}}$ is completely independent of $\mathbf{j}$.)

**Step 3: Per-User, Per-Round Posterior-Ratio KL Bound.**
Fix $t \in [k]$, $i \in [n]$, $(J_1, \dots, J_{m_{t-1}})$, and a reachable prefix $z = z^{(\le t-1)}$. Abbreviate $A(x) := \mathcal{Q}_{i, \le t-1}(z_i^{(\le t-1)} \mid x; z_{-i}^{(\le t-2)}, u)$ and $C(z', x) := \mathcal{Q}_{i, \le t}(z_i^{(\le t-1)}, z' \mid x; z_{-i}^{(\le t-1)}, u)$. Define the probability distribution $p_0(z') := \frac{\mathbb{E}_{P_0}[C(z', X)]}{\mathbb{E}_{P_0}[A(X)]}$ and the normalized functions (all fixed given $z$, hence independent of $J_{m_{t-1}+1}, \dots, J_L$):
$$a(x) := \frac{A(x)}{\mathbb{E}_{P_0}[A(X)]} \in [e^{-\varepsilon}, e^\varepsilon], \qquad c_{z'}(x) := \frac{C(z', x)}{\mathbb{E}_{P_0}[C(z', X)]} \in [e^{-\varepsilon}, e^\varepsilon],$$
with $\mathbb{E}_{P_0}[a] = \mathbb{E}_{P_0}[c_{z'}] = 1$. Setting $\alpha := \mathbb{E}_{P_{\mathbf{J}}}[a]$, $\tilde{\alpha} := \mathbb{E}_{P_{\mathbf{J}}^{(\le m_t)}}[a]$, $\gamma_{z'} := \mathbb{E}_{P_{\mathbf{J}}}[c_{z'}]$, and $\tilde{\gamma}_{z'} := \mathbb{E}_{P_{\mathbf{J}}^{(\le m_t)}}[c_{z'}]$ (all in $[e^{-\varepsilon}, e^\varepsilon]$; when $k = L$, $\tilde{\alpha} = \tilde{\gamma}_{z'} = 1$), we have
$$\Pi_{\mathbf{J}, i}(z' \mid z) = p_0(z') \frac{\gamma_{z'}}{\alpha}, \qquad \widetilde{\Pi}_{\mathbf{J}, i}(z' \mid z) = p_0(z') \frac{\tilde{\gamma}_{z'}}{\tilde{\alpha}}.$$
Using $\frac{\tilde{\gamma}_{z'}}{\tilde{\alpha}} - \frac{\gamma_{z'}}{\alpha} = \frac{1}{\tilde{\alpha}}\big((\tilde{\gamma}_{z'} - \gamma_{z'}) - \frac{\gamma_{z'}}{\alpha}(\tilde{\alpha} - \alpha)\big)$ and $(u - v)^2 \le 2u^2 + 2v^2$:
$$\frac{\big(\widetilde{\Pi}_{\mathbf{J}, i}(z' \mid z) - \Pi_{\mathbf{J}, i}(z' \mid z)\big)^2}{\Pi_{\mathbf{J}, i}(z' \mid z)} = p_0(z') \frac{\alpha}{\gamma_{z'} \tilde{\alpha}^2} \left((\tilde{\gamma}_{z'} - \gamma_{z'}) - \frac{\gamma_{z'}}{\alpha}(\tilde{\alpha} - \alpha)\right)^2 \le 2 p_0(z') e^{4\varepsilon}\Big((\tilde{\gamma}_{z'} - \gamma_{z'})^2 + (\tilde{\alpha} - \alpha)^2\Big),$$
since both $\frac{\alpha}{\gamma_{z'} \tilde{\alpha}^2} \le \frac{e^\varepsilon}{e^{-\varepsilon} e^{-2\varepsilon}} = e^{4\varepsilon}$ and $\frac{\gamma_{z'}}{\alpha \tilde{\alpha}^2} \le e^{4\varepsilon}$. Notice that $\gamma_{z'} - \tilde{\gamma}_{z'} = \mathbb{E}_{P_0}\big[(c_{z'} - 1) \frac{P_{\mathbf{J}} - P_{\mathbf{J}}^{(\le m_t)}}{P_0}\big]$ and $\alpha - \tilde{\alpha} = \mathbb{E}_{P_0}\big[(a - 1) \frac{P_{\mathbf{J}} - P_{\mathbf{J}}^{(\le m_t)}}{P_0}\big]$. Applying Lemmas 4.1 and 4.2 to both terms and summing over $z'$ (using $\sum_{z'} p_0(z') = 1$):
$$\mathbb{E}_{J_{m_{t-1}+1}, \dots, J_L}\!\left[D_{\mathrm{KL}}\!\big(\widetilde{\Pi}_{\mathbf{J}, i}(\cdot \mid z) \,\|\, \Pi_{\mathbf{J}, i}(\cdot \mid z)\big)\right] \le 2 e^{4\varepsilon} \cdot 2 \cdot \frac{3 \mu^2}{2 \binom{d - m_{k-1}}{q}} e^{-\varepsilon}(e^\varepsilon - 1)^2 = \frac{6 e^{3\varepsilon} (e^\varepsilon - 1)^2 \mu^2}{\binom{d - m_{k-1}}{q}}.$$

**Step 4: Chain Rule over All $k$ Rounds and $n$ Users.**
Summing over $t = 1, \dots, k$ and $i = 1, \dots, n$ (via the exact KL chain rule and the round-$t$ product factorization) with $\mu = \frac{1}{2L}$ gives
$$\mathbb{E}_{\mathbf{J}}\!\left[D_{\mathrm{KL}}\!\big(\widetilde{\Pi}_{\mathbf{J}}(Z^{(\le k)}) \,\|\, \Pi_{\mathbf{J}}(Z^{(\le k)})\big)\right] \le \frac{3 k n \, e^{3\varepsilon} (e^\varepsilon - 1)^2}{2 L^2 \binom{d - m_{k-1}}{q}}.$$
Requiring $\mathbb{E}_{\mathbf{J}}[D_{\mathrm{KL}}(\widetilde{\Pi}_{\mathbf{J}} \| \Pi_{\mathbf{J}})] \ge \frac{1}{2}$ (by Lemma 4.3 and Pinsker, identical to Section 4.3) yields $n \ge \frac{L^2}{3 k \, e^{3\varepsilon} (e^\varepsilon - 1)^2} \binom{d - m_{k-1}}{q} \ge \frac{L^2}{3 k \, e^{3\varepsilon} (e^\varepsilon - 1)^2} \binom{d - L}{q}$. $\square$

---

### 4.5 Proof of Theorem 1(4): Approximate $(\varepsilon, \delta)$-LDP Extension (all $1 \le k \le L$)

#### Lemma 4.4 (Truncation Simulation of $(\varepsilon, \delta)$-LDP Channels)
Let $Q : \mathcal{X} \to \mathcal{Z}$ be $(\varepsilon, \delta)$-LDP with $\delta \le \frac{1}{4}\min(\varepsilon, 1)(1 - e^{-\varepsilon})$, and let $P_0$ be any distribution on $\mathcal{X}$. Define $h(z \mid x) := \min\big(e^{2\varepsilon} Q P_0(z), \max(e^{-2\varepsilon} Q P_0(z), Q(z \mid x))\big)$ and $\widetilde{Q}(z \mid x) := h(z \mid x) / Z(x)$ where $Z(x) := \int h(z \mid x)\,dz$. Then:
1. $\widetilde{Q}$ is pure $5\varepsilon$-LDP; and
2. $D_{\mathrm{TV}}(Q(\cdot \mid x), \widetilde{Q}(\cdot \mid x)) \le \frac{2\delta}{1 - e^{-\varepsilon}}$ for every $x \in \mathcal{X}$.

**Proof.** For any $x$, averaging $Q(E \mid x) \le e^\varepsilon Q(E \mid x') + \delta$ over $x' \sim P_0$ yields $Q(E \mid x) \le e^\varepsilon Q P_0(E) + \delta$, and symmetrically $Q P_0(E) \le e^\varepsilon Q(E \mid x) + \delta$. On $B_x := \{z : Q(z \mid x) > e^{2\varepsilon} Q P_0(z)\}$, we have $Q P_0(B_x) \le e^{-2\varepsilon} Q(B_x \mid x)$, so $Q(B_x \mid x) \le e^{-\varepsilon} Q(B_x \mid x) + \delta \implies Q(B_x \mid x) \le \frac{\delta}{1 - e^{-\varepsilon}}$. Symmetrically, on $S_x := \{z : Q(z \mid x) < e^{-2\varepsilon} Q P_0(z)\}$, $Q P_0(S_x) \le \frac{\delta}{1 - e^{-\varepsilon}}$. Thus $\int |Q(z \mid x) - h(z \mid x)| dz \le Q(B_x \mid x) + e^{-2\varepsilon} Q P_0(S_x) \le \frac{(1 + e^{-2\varepsilon})\delta}{1 - e^{-\varepsilon}}$, and $|1 - Z(x)| \le \frac{\delta}{1 - e^{-\varepsilon}}$. Hence:
- $D_{\mathrm{TV}}(Q(\cdot \mid x), \widetilde{Q}(\cdot \mid x)) \le \frac{1}{2}\int |Q - h| + \frac{1}{2}|1 - Z(x)| \le \frac{2\delta}{1 - e^{-\varepsilon}}$.
- For all $x, x', z$: $\frac{\widetilde{Q}(z \mid x)}{\widetilde{Q}(z \mid x')} = \frac{h(z \mid x)}{h(z \mid x')} \cdot \frac{Z(x')}{Z(x)} \le e^{4\varepsilon} \cdot \frac{1 + \eta}{1 - \eta} \le e^{4\varepsilon + 4\eta} \le e^{5\varepsilon}$ where $\eta = \frac{\delta}{1 - e^{-\varepsilon}} \le \frac{\min(\varepsilon, 1)}{4}$. $\square$

**Proof of Theorem 1(4).** Fix any $k$-round sequentially interactive $(\varepsilon, \delta)$-LDP protocol $\Pi$ with $\varepsilon > 0$ and $0 \le \delta \le \frac{1 - e^{-\varepsilon}}{100 n}$ achieving $\mathcal{E}_{\mathrm{sq}}(\hat{f}; P_{\mathbf{j}}) < \frac{1}{8L^2}$ with probability $\ge 2/3$. We consider two exhaustive cases:

- **Case 1 ($n \min(\varepsilon, 1) < \frac{1}{25}$, which occurs only when $\varepsilon < 1$ and $n\varepsilon < \frac{1}{25}$):**
  We show that no such protocol can exist. For any $(\varepsilon, \delta)$-LDP channel $Q$, any measurable event $E$, and any $x, x' \in \mathcal{X}$, let $p := Q(E \mid x)$ and $q := Q(E \mid x')$. Adding the two privacy inequalities $p \le e^\varepsilon q + \delta$ and $1 - q \le e^\varepsilon (1 - p) + \delta$ gives $(e^\varepsilon + 1)(p - q) \le (e^\varepsilon - 1) + 2\delta$, hence
  $$p - q \le \frac{e^\varepsilon - 1}{e^\varepsilon + 1} + \frac{2\delta}{e^\varepsilon + 1} = \tanh(\varepsilon / 2) + \frac{2\delta}{e^\varepsilon + 1} \le \frac{\varepsilon}{2} + \delta.$$
  Taking the supremum over $E$ yields $D_{\mathrm{TV}}(Q(\cdot \mid x), Q(\cdot \mid x')) \le \frac{\varepsilon}{2} + \delta$, and by convexity $D_{\mathrm{TV}}(Q P_{\mathbf{j}}, Q P_0) \le \frac{\varepsilon}{2} + \delta$. Let $\Pi_0$ be the transcript distribution when all $n$ users draw samples from $P_0$. Since each user speaks at most once, telescoping TV distance across the $n$ users gives
  $$D_{\mathrm{TV}}(\Pi_{\mathbf{j}}, \Pi_0) \le n \left(\frac{\varepsilon}{2} + \delta\right) \le \frac{n\varepsilon}{2} + \frac{1 - e^{-\varepsilon}}{100} < \frac{1}{50} + \frac{1}{100} = \frac{3}{100},$$
  using $n\varepsilon < \frac{1}{25}$ and $1 - e^{-\varepsilon} \le \varepsilon < 1$. Under $\Pi_0$, the transcript is independent of $\mathbf{J}$, so Lemma 4.3 gives $\mathbb{P}_{\mathbf{J}, \Pi_{\mathbf{J}}}(\mathcal{E}_{\mathrm{sq}}(\hat{f}; P_{\mathbf{J}}) < \frac{1}{8L^2}) \le \frac{1}{6} + \frac{3}{100} < \frac{1}{5} < \frac{2}{3}$, a contradiction.

- **Case 2 ($n \min(\varepsilon, 1) \ge \frac{1}{25}$):**
  Then $\delta \le \frac{1 - e^{-\varepsilon}}{100 n} \le \frac{1}{4}\min(\varepsilon, 1)(1 - e^{-\varepsilon})$, so Lemma 4.4's hypothesis holds for every channel in $\Pi$. Replace each user $i$'s channel $Q_i^{(t)}(\cdot \mid \cdot; z^{(\le t-1)}, u)$ with its pure $5\varepsilon$-LDP simulation $\widetilde{Q}_i^{(t)}$ from Lemma 4.4 to obtain a pure $5\varepsilon$-LDP protocol $\Pi^{\mathrm{sim}}$. By telescoping TV distance over the $n$ users (since each user speaks at most once), $D_{\mathrm{TV}}(\Pi_{\mathbf{j}}, \Pi_{\mathbf{j}}^{\mathrm{sim}}) \le \frac{2 n \delta}{1 - e^{-\varepsilon}} \le \frac{1}{50}$. Thus $\Pi^{\mathrm{sim}}$ achieves $\mathcal{E}_{\mathrm{sq}}(\hat{f}; P_{\mathbf{J}}) < \frac{1}{8L^2}$ with probability at least $\frac{2}{3} - \frac{1}{50} = \frac{97}{150}$. Applying Pinsker's inequality and Lemma 4.3 to $\Pi^{\mathrm{sim}}$ and its progressive hybrid $\widetilde{\Pi}$ gives $\sqrt{\frac{1}{2}\mathbb{E}_{\mathbf{J}}[D_{\mathrm{KL}}(\widetilde{\Pi}_{\mathbf{J}} \| \Pi_{\mathbf{J}}^{\mathrm{sim}})]} \ge \frac{97}{150} - \frac{1}{6} = \frac{12}{25}$, i.e., $\mathbb{E}_{\mathbf{J}}[D_{\mathrm{KL}}(\widetilde{\Pi}_{\mathbf{J}} \| \Pi_{\mathbf{J}}^{\mathrm{sim}})] \ge \frac{288}{625}$. Combining this with the Section 4.3 upper bound at privacy parameter $5\varepsilon$:
  $$\frac{3 n (e^{5\varepsilon} - 1)^2}{8 L^2 \binom{d - m_{k-1}}{q}} \ge \frac{288}{625} \implies n \ge \frac{768}{625} \frac{L^2}{(e^{5\varepsilon} - 1)^2} \binom{d - m_{k-1}}{q} \ge \frac{L^2}{(e^{5\varepsilon} - 1)^2} \binom{d - m_{k-1}}{q}. \qquad \square$$

---

### 4.6 Proof of Theorem 2 (ReLU-Gated Stochastic Convex Optimization Encoding)

1. **Convexity & Lipschitzness:** For $T = 1$, $f(w; \xi) = -\alpha_1 Y \langle w^{(1)}, X \rangle$ is linear in $w$ with $\|\nabla_w f\|_\infty = \alpha_1 = 1$. For $T = t \ge 2$, $f(w; \xi)$ is $\alpha_t \cdot \mathrm{ReLU}(\text{affine}(w))$, hence jointly convex on $\mathbb{R}^{Ld}$, and its subgradients satisfy $\|\nabla_w f(w; \xi)\|_\infty \le \alpha_t \le 1$.
2. **Exact Slice Expectation & Telescoping Lower Bound:** Write $F_{\mathbf{j}}(w) = \frac{1}{L}\big(-\alpha_1 w^{(1)}_{j_1} + \sum_{t=2}^L \alpha_t G_t(w^{(1)}, \dots, w^{(t)})\big)$. Fix $t \ge 2$ and evaluate $G_t$ at $(e_{j_1}, \dots, e_{j_{t-1}}, w^{(t)})$ for arbitrary $w^{(t)} \in \Delta_d$. Because $|\frac{1}{2} Y \langle w^{(t)}, X \rangle| \le \frac{1}{2}$:
   - If $X_{j_1} = \dots = X_{j_{t-1}} = +1$, then $\sum_{s=1}^{t-1} X_{j_s} - (t - 2) = +1$, so the ReLU argument is $\ge \frac{1}{2} > 0$ and $\mathrm{ReLU}(\cdot) = 1 - \frac{1}{2} Y \langle w^{(t)}, X \rangle$.
   - Otherwise, $\sum_{s=1}^{t-1} X_{j_s} \le t - 3$, so the ReLU argument is $\le -1 + \frac{1}{2} = -\frac{1}{2} < 0$ and $\mathrm{ReLU}(\cdot) = 0$.
   On the event $E_{t-1} := \{X_{j_1} = \dots = X_{j_{t-1}} = +1\}$ (which has probability $2^{-(t-1)}$), we have $Y = \prod_{s=1}^t X_{j_s} = X_{j_t}$, and $X_{j_t}$ is independent of $E_{t-1}$. Thus for every $a \in [d]$:
   $$\mathbb{E}\big[\mathbf{1}_{E_{t-1}} Y X_a\big] = \begin{cases} 2^{-(t-1)} & a = j_t, \\ \mathbb{E}[\mathbf{1}_{E_{t-1}} X_{j_t}] = 0 & a \in \{j_1, \dots, j_{t-1}\}, \\ \mathbb{E}[\mathbf{1}_{E_{t-1}}]\,\mathbb{E}[X_{j_t} X_a] = 0 & a \notin \{j_1, \dots, j_t\}. \end{cases}$$
   Therefore $G_t(e_{j_1}, \dots, e_{j_{t-1}}, w^{(t)}) = 2^{-(t-1)} - 2^{-t} w^{(t)}_{j_t}$ identically.
   Now telescope $F_{\mathbf{j}}(w) - F_{\mathbf{j}}(w^*)$ by replacing $w^{(1)}, \dots, w^{(L)}$ with $e_{j_1}, \dots, e_{j_L}$ one block at a time:
   - Replacing $w^{(t)}$ by $e_{j_t}$ (with blocks $1, \dots, t-1$ already at $e_{j_1}, \dots, e_{j_{t-1}}$) decreases $\frac{\alpha_t}{L} G_t$ by at least $\frac{\alpha_t 2^{-t}}{L}(1 - w^{(t)}_{j_t})$ (for $t=1$, by $\frac{\alpha_1}{L}(1 - w^{(1)}_{j_1}) > \frac{\alpha_1 2^{-1}}{L}(1 - w^{(1)}_{j_1})$), does not affect $G_1, \dots, G_{t-1}$, and increases each $G_s$ ($s > t$) by at most $\|w^{(t)} - e_{j_t}\|_1 = 2(1 - w^{(t)}_{j_t})$.
   - Since $\alpha_t = 2^{-(t-1)(t+6)/2}$ satisfies $\alpha_{t+1} = 2^{-(t+3)} \alpha_t$, we have $2 \sum_{s=t+1}^L \alpha_s < 4 \alpha_{t+1} = \frac{1}{2} \cdot 2^{-t} \alpha_t$.
   Hence $F_{\mathbf{j}}(w) - F_{\mathbf{j}}(w^*) \ge \frac{1}{2L} \sum_{t=1}^L \alpha_t 2^{-t}(1 - w^{(t)}_{j_t})$. In particular, $F_{\mathbf{j}}(\hat{w}) - F_{\mathbf{j}}(w^*) < \tau_L = \frac{\alpha_L}{2^{L+2} L}$ implies $\hat{w}^{(L)}_{j_L} > \frac{1}{2}$, which uniquely identifies $j_L$ (since $\hat{w}^{(L)} \in \Delta_d$).
3. **Upper and Lower Bounds for $P_{\mathbf{j}}^{\mathrm{tag}}$ (all $1 \le k \le L$):**
   - **Lower bound:** Relative to $P_0^{\mathrm{tag}} = \mathrm{Unif}(\{-1,+1\}^d \times [L] \times \{-1,+1\})$, we have $\frac{P_{\mathbf{j}}^{\mathrm{tag}}(x, t, y) - P_{\mathbf{j}}^{\mathrm{tag},(\le m)}(x, t, y)}{P_0^{\mathrm{tag}}(x, t, y)} = \mathbf{1}[t > m] \, y \prod_{a=1}^t x_{j_a}$. Repeating Lemma 4.1 on the slices $g_\ell(x, y) := g(x, \ell, y)$ gives
     $$\mathbb{E}\!\left[\left(\frac{1}{L}\sum_{\ell=m_t+1}^L \widehat{g_\ell}(\chi_\ell(\mathbf{J}))\right)^2\right] \le \frac{1}{L^2} \cdot \frac{3}{2\binom{d - m_{t-1}}{q}} \sum_{\ell=m_t+1}^L \|g_\ell\|_{L^2(P_0)}^2 \le \frac{3}{2 L \binom{d - m_{k-1}}{q}} \|g\|_{L^2(P_0^{\mathrm{tag}})}^2,$$
     using $\sum_{\ell=1}^L \|g_\ell\|_{L^2(P_0)}^2 = L \|g\|_{L^2(P_0^{\mathrm{tag}})}^2$. Substituting this contraction factor (in place of $\frac{3 \mu^2}{2 \binom{d - m_{k-1}}{q}} = \frac{3}{8 L^2 \binom{d - m_{k-1}}{q}}$) into Sections 4.3 and 4.4 yields $\mathbb{E}[D_{\mathrm{KL}}] \le \frac{3 n (e^\varepsilon - 1)^2}{2 L \binom{d - m_{k-1}}{q}}$ (sequential) and $\mathbb{E}[D_{\mathrm{KL}}] \le \frac{6 k n e^{3\varepsilon}(e^\varepsilon - 1)^2}{L \binom{d - m_{k-1}}{q}}$ (blackboard), giving $n \ge \frac{L}{3(e^\varepsilon - 1)^2}\binom{d - m_{k-1}}{q}$ and $n \ge \frac{L}{12 k e^{3\varepsilon}(e^\varepsilon - 1)^2}\binom{d - m_{k-1}}{q}$ respectively for all $1 \le k \le L$.
   - **Upper bound:** In round $t \in [k]$ of the $k$-round sequential protocol, let $\mathcal{B}_t := \bigcup_{u=1}^{s_t} \binom{[d] \setminus \hat{A}_{t-1}}{u}$ exactly as in Section 4.1 (so $|\mathcal{B}_t| \le \frac{3}{2}\binom{d}{q}$). Each user $i \in S_t$ (with $|S_t| = n_0$) independently samples **$B_i \sim \mathrm{Unif}(\mathcal{B}_t)$** (uniformly over the *union* $\mathcal{B}_t$, independent of $(X_i, T_i, Y_i)$—not sampling $u_i$ uniformly first, which would lose a factor of $q$ on size-$q$ subsets!), sets $u_i := |B_i| \in [s_t]$, defines
     $$V_i := \begin{cases} Y_i \prod_{a \in \hat{A}_{t-1} \cup B_i} X_{i, a} & \text{if } T_i = b_{t-1} + u_i, \\ R_i' \sim \mathrm{Unif}(\{-1,+1\}) & \text{otherwise}, \end{cases}$$
     and sends $(B_i, Z_i)$ where $Z_i = \mathrm{RR}_\varepsilon(V_i)$. Privacy is pure $\varepsilon$-LDP because $B_i$ is independent of the data and $Z_i$ is $\varepsilon$-RR of a binary bit. Conditioned on $\hat{A}_{t-1} = (j_1, \dots, j_{b_{t-1}})$ and $B_i = B$ (with $u = |B|$), we have $\mathbb{E}[V_i \mid B_i = B] = \mathbb{P}(T_i = b_{t-1} + u) \cdot \mathbf{1}[B = B_u^*] = \frac{1}{L} \mathbf{1}[B = B_u^*]$ (twice the signal $\mu = \frac{1}{2L}$ of Theorem 1(1)). Applying Bernstein's inequality to the Horvitz–Thompson estimator $\widehat{\theta}_B = \frac{|\mathcal{B}_t|}{n_0 \gamma_\varepsilon} \sum_{i \in S_t} \mathbf{1}[B_i = B] Z_i$ with deviation $\tau = \frac{1}{2L}$ yields
     $$\mathbb{P}\!\left(|\widehat{\theta}_B - \mathbb{E}[\widehat{\theta}_B]| \ge \frac{1}{2L}\right) \le 2 \exp\!\left(-\frac{n_0 \gamma_\varepsilon^2}{8 L^2 |\mathcal{B}_t|\big(1 + \frac{\gamma_\varepsilon}{3L}\big)}\right) \le 2 \exp\!\left(-\frac{n_0 \gamma_\varepsilon^2}{10 L^2 |\mathcal{B}_t|}\right),$$
     since $\frac{\gamma_\varepsilon}{3L} < \frac{1}{6}$ and $8(1 + \frac{1}{6}) < 10$. Union bounding over $|\mathcal{B}_t| \le \frac{3}{2}\binom{d}{q}$ and all $k$ rounds shows that $n_0 = \left\lceil \frac{15 L^2}{\gamma_\varepsilon^2} \binom{d}{q} \ln\!\big(9k\binom{d}{q}\big) \right\rceil$ (hence $n = k n_0 = O\!\big(\frac{L^3 \log d}{\min(\varepsilon^2, 1)} \binom{d}{q}\big)$) recovers $\mathbf{j}$ exactly with probability $\ge 2/3$, and outputting $\hat{w} = (e_{\hat{j}_1}, \dots, e_{\hat{j}_L})$ achieves exact zero excess risk. $\square$

---

## 5. Self-Adversarial Audit

We stress-tested our constructions and proofs against eight potential failure modes:

1. **Tightness vs. $\lceil L/k \rceil!$ and $\binom{d}{q}/\binom{d-L}{q}$ gaps:**
   - *Checked:* Expressing bounds in terms of $d^q$ loses $q!$, and comparing $\binom{d}{q}$ to $\binom{d-L}{q}$ loses up to $2^{\Omega(d)}$ at $k=2, L=d/4$. Keeping $\binom{d - m_{k-1}}{q}$ per round eliminates the binomial gap completely at $k = 1$ and $k = L$ for all $L \le d/4$, and we explicitly restrict the $\mathrm{poly}(L)\log d$ tightness claim to $\varepsilon \in (0, 1]$ and $q L = O(d \log L)$ (or $k \in \{1, L\}$).
2. **Can a $1$-round LDP algorithm bypass the lower bound via brute-force histogram or Walsh estimation?**
   - *Checked:* The domain $\{-1, +1\}^d \times \{-1, +1\}$ has size $2^{d+1}$. Non-interactive estimation of all degree-$\le L$ Walsh-Fourier coefficients requires $\Theta\big(\binom{d}{L}/\varepsilon^2\big)$ samples—matching our $k = 1$ lower bound $\Omega(L^2 \binom{d}{L} / \varepsilon^2)$ for all $L \le d/4$.
3. **Can a single user $i$ locally deduce $j_1$ (or higher coordinates) from their own sample $(X_i, Y_i)$?**
   - *Checked:* Under $P_{\mathbf{j}}$, $X_i \sim \mathrm{Unif}(\{-1, +1\}^d)$ is independent of $\mathbf{j}$, and $Y_i \in \{-1, +1\}$ is a single noisy bit with $\mathbb{P}(Y_i = \pm 1 \mid X_i) \in [1/4, 3/4]$, so $I(\mathbf{J}; (X_i, Y_i)) \le 1$ bit.
4. **In the tagged SCO model, could multiple labels per user leak $X_{j_t} = Y^{(t)} Y^{(t-1)}$ in $1$ round?**
   - *Checked:* Each user receives only a single random level $T_i \sim \mathrm{Unif}([L])$ and single label $Y_i = \prod_{a=1}^{T_i} X_{i, j_a}$, so no user observes two levels simultaneously and the density ratio has zero cross-level products.
5. **In Theorem 2(3)'s upper bound, does sampling $u_i$ uniformly first lose a factor of $q$?**
   - *Checked & Fixed:* Sampling $u_i \sim \mathrm{Unif}([s_t])$ before $B_i$ starves size-$q$ subsets by a factor of $q$. Sampling $B_i \sim \mathrm{Unif}(\mathcal{B}_t)$ directly and setting $u_i = |B_i|$ eliminates the extra factor of $q$.
6. **In Theorem 1(4), what if $n\varepsilon < 1/25$ so Lemma 4.4's hypothesis fails?**
   - *Checked & Fixed:* Explicitly proved Case 1 via the exact single-user $(\varepsilon, \delta)$-LDP TV bound $D_{\mathrm{TV}}(Q(\cdot\mid x), Q(\cdot\mid x')) \le \frac{\varepsilon}{2} + \delta$, showing $D_{\mathrm{TV}}(\Pi_{\mathbf{j}}, \Pi_0) < 0.03$, so no protocol can succeed with probability $\ge 2/3$ when $n\varepsilon < 1/25$.
7. **In fully interactive blackboard LDP, do non-compositional protocols and persistent hidden state $R_i$ preserve conditional product factorization and hybrid validity?**
   - *Checked rigorously (Section 4.4 & `verify.py` Test 2):* Fixing $U = u$ and $\mathbf{J} = \mathbf{j}$, independence of $(X_i, R_i)$ across users yields the exact product factorization even with cross-user adaptivity and hidden state $R_i$, and marginalizing pure $\varepsilon$-LDP over future messages gives $\mathcal{Q}_{i, \le t}(\cdot \mid x) \le e^\varepsilon \mathcal{Q}_{i, \le t}(\cdot \mid x')$ without assuming any compositional budget split.
8. **Does $k = L$ ($q = 1, m_t = 0$) work without modification across all lower bounds?**
   - *Checked rigorously (Lemma 4.1, Sections 4.3–4.6, and `verify.py` Tests 1–3):* At $k = L$, $m_t = 0$, $P_{\mathbf{j}}^{(\le 0)} = P_0$, $\tilde{\alpha} = \tilde{\gamma}_{z'} = 1$, and Lemma 4.1's geometric ratio $\frac{s+1}{d-s} \le \frac{L}{d - L + 1} < \frac{1}{3}$ holds for $d \ge 4L$.

---

## 6. Summary of Numerical & Empirical Verification (`verify.py`)

We implemented a pure-Python verification suite in [`verify.py`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-16/verify.py) (zero external dependencies) that directly tests the core mathematical lemmas, structural identities, and upper-bound protocols (running strictly inside the theorem hypothesis $d \ge 4L$ wherever asymptotic bounds are tested):

1. **Test 1 (Exact Spectral Norm of Lemma 4.1, Lemma 4.2 Sharpness, & Exact KL inside $d \ge 4L$):**
   - Built the exact sparse quadratic-form operator $M$ on the full subset basis $\bigcup_{r=q}^{L-m_{t-1}} \binom{R_{t-1}}{r}$ (without assuming symmetry) across $10$ configurations strictly satisfying $d \ge 4L$ ($d \in \{8, 12, 16\}$, $L \in \{2, 3, 4\}$, covering $k = 1$, $1 < k < L$, and $k = L$). Computed $\lambda_{\max}(M)$ via power iteration: in every case it matched the exact formula $\mu^2 \sum_{\ell=m_t+1}^L \binom{d - m_{t-1}}{\ell - m_{t-1}}^{-1}$ to $< 10^{-11}$ relative error and achieved ratios **$0.6667$–$0.8667$** of the Lemma 4.1 constant $\frac{3\mu^2}{2\binom{d - m_{t-1}}{q}}$ (showing the lemma is tight within $1.5\times$).
   - Verified Lemma 4.2 (Popoviciu variance bound) is attained with exact equality (ratio **$1.000000$**) on the extremal $2$-point distribution.
   - Computed exact single-user sequential $\mathbb{E}[\mathrm{KL}]$ over all $2^{d+1} = 512$ inputs and all $56$ ordered tuples for $(d, L) = (8, 2)$ ($d \ge 4L$) at both $k = 1$ and $k = L = 2$, confirming compliance with Theorem 1(2).
2. **Test 2 (Non-Tautological Brute-Force Cross-User Adaptive Blackboard Factorization & Full Multi-Round KL):**
   - Constructed $2$-user, $2$-round fully interactive blackboard mechanisms with **true cross-user adaptivity** (round-2 channels depending on both $z_1^{(1)}$ and $z_2^{(1)}$), **persistent hidden private state $R_i \in \{0, 1\}$** (not revealed in round 1), and **non-compositional history-dependent privacy budget splits** ($0.65\varepsilon$ when $z_1^{(1)} = z_2^{(1)}$ vs. $0.45\varepsilon$ otherwise), verified to satisfy exact global pure $\varepsilon$-LDP.
   - Independently enumerated all input pairs $(x_0, x_1) \in \mathcal{X}^2$ to verify round-1 marginal factorization, round-2 conditional kernel normalization and factorization (no algebraic cancellation), and full-transcript factorization (max error $5.2 \times 10^{-14}$ on $d = 8, L = 2, k = 2$ and $3.9 \times 10^{-16}$ on $d = 5, L = 3, k = 2$).
   - Verified the exact multi-round KL chain-rule identity to $< 10^{-16}$, verified exact $J_L$-independence of the full progressive hybrid $\widetilde{\Pi}_{\mathbf{J}}$ to $< 10^{-14}$ (together with a negative test confirming that truncating at $m_2 = L$ breaks $J_L$-independence by $> 10^{-3}$), and confirmed full multi-round $\mathbb{E}[\mathrm{KL}]$ satisfies the Theorem 1(3) / geometric-sum bounds.
3. **Test 3 (ReLU-Gated SCO Objective inside $d \ge 4L$ & Tagged Contraction Spectral Norm):**
   - Evaluated $F_{\mathbf{j}}(w)$ exactly over all $2^d$ hypercube points for $(d, L) = (8, 2)$ and $(12, 3)$ ($d \ge 4L$): verified exact slice identity $G_t = 2^{-(t-1)} - 2^{-t} w^{(t)}_{j_t}$ to $< 10^{-14}$, convexity and $1$-Lipschitzness in $\|\cdot\|_1$, telescoping excess-risk lower bound, and sharpness (exact ratio $2.000000$ on block-$L$ perturbations and $\min(\text{excess}/\text{LB}) = 1.9423$ on $(12, 3)$).
   - Verified the tagged contraction factor in Theorem 2(3) achieves ratios $0.6667$–$0.8667$ of $\frac{3}{2 L \binom{d - m_{t-1}}{q}}$ (including $k = L$).
4. **Test 4 (Approximate $(\varepsilon, \delta)$-LDP — Both Regimes of Theorem 1(4)):**
   - Verified Lemma 4.4 truncation to pure $5\varepsilon$-LDP and $D_{\mathrm{TV}} \le \frac{2\delta}{1 - e^{-\varepsilon}}$.
   - Verified the small-$n\varepsilon$ TV bound $D_{\mathrm{TV}}(Q(\cdot \mid x), Q(\cdot \mid x')) \le \frac{e^\varepsilon - 1}{e^\varepsilon + 1} + \frac{2\delta}{e^\varepsilon + 1} \le \frac{\varepsilon}{2} + \delta$ on extremal $(\varepsilon, \delta)$-LDP channels (including $\varepsilon = 0.001, n = 10, \delta = \frac{1 - e^{-\varepsilon}}{100 n} \approx 10^{-6}$), confirming $n(\varepsilon/2 + \delta) = 0.0050 < 0.03$.
5. **Test 5 (Raw-Data User-by-User Verification of Upper-Bound Protocols):**
   - Simulated raw i.i.d. user samples $(X_i, Y_i) \sim P_{\mathbf{j}}$ and $(X_i, T_i, Y_i) \sim P_{\mathbf{j}}^{\mathrm{tag}}$ with actual per-user $\varepsilon$-RR (no normal approximation or Fourier-mean shortcut) across $15$ trials each ($\varepsilon = 1.0$, all $d \ge 4L$), confirming **$15/15$ ($100.0\%$)** exact recovery for both Theorem 1(1) ($(d,L,k) \in \{(8,2,2), (8,2,1), (12,3,3)\}$) and the repaired uniform-over-$\mathcal{B}_t$ Theorem 2(3) protocol ($(d,L,k) \in \{(8,2,2), (8,2,1), (12,3,2)\}$, directly testing $q = 2$).
