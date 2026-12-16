# Open Problem #29: Adaptive Lower Bounds for Private Online Prediction from Experts and Proper Online Classification (with Companion Analysis of Continual-Release OCO)

## Executive Summary & Scope

**Core Contribution.** Our main result (**Theorem 1**) determines the dependence on the number of experts $N$ in the adaptive-adversary $(\varepsilon, \delta)$-DP regret lower bound for Online Prediction from Experts (DP-OPE) and continuous Online Linear Optimization on the simplex (DP-OLO on $\Delta_N$). Via a compactly-supported $\mathrm{Beta}(\alpha, \alpha)$ Stein fingerprinting proof with an adaptive burn adversary, we prove that for $T \ge 64$, $N \ge 200T$, $\varepsilon \in (0, 1]$, and $\delta \le \frac{\varepsilon}{4\sqrt{T}}$, every adaptively $(\varepsilon, \delta)$-DP algorithm suffers expected regret
$$\mathbb{E}[R_T] \ge \min\!\left(0.053\, T,\;\; 0.0155\, \frac{\sqrt{T} \ln\!\left(\frac{N}{64 T}\right)}{\varepsilon}\right) - 2.$$
While Li & Ye (NeurIPS 2026, `arXiv:2610.29575`, Thm 1.3) already established the $\Omega(\min(T, \frac{\sqrt{T}}{\varepsilon \log T}))$ rate in $T$ and $\varepsilon$ (and proved it even at $L^\star = 0$, whereas our construction has $L^\star \approx T/2$), Theorem 1 pins down the **linear $\log(N/T)$ factor** without $1/\log T$ loss, relaxes $\delta \le T^{-3}$ to $\delta \le \varepsilon/(4\sqrt{T})$, provides explicit constants, and matches Jain & Thakurta's (ICML 2014) adaptive MWU + Advanced Composition upper bound $O(\sqrt{T\log N} + \frac{\sqrt{T\log(1/\delta)}\log N}{\varepsilon})$ up to $\sqrt{\log(1/\delta)}$ whenever $N \ge (64T)^2$. Two immediate consequences follow:
- **Corollary 1.1:** An $\Omega(\min(T, \frac{\sqrt{kT}\ln(N/(64T))}{\varepsilon}))$ lower bound for $k$-contribution user-level adaptive DP-OPE / DP-OLO on $\Delta_N$.
- **Theorem 2:** Via the standard experts-to-finite-class embedding, an $\Omega(\min(T, \frac{d_L \sqrt{T}}{\varepsilon}))$ adaptive lower bound for **proper** private agnostic online classification of classes with Littlestone dimension $d_L \ge 2\log_2(64T)$, matching the leading $d_L\sqrt{T}/\varepsilon$ scaling of MWU + Advanced Composition (and Li–Wang–Ye `arXiv:2510.00574` Thm 1.2 for improper learners).

**Companion Results (Secondary).** To contextualize Theorem 1 and map the surrounding landscape of Problem #29, Sections 4.2–6 also record three complementary observations with full attribution to prior work:
1. **Proposition 3 (Stochastic Private Online Classification):** Combining doubling-epoch parallel composition with Moran & Yan (Oct 2026, `arXiv:2610.23160`) and the realizable-to-agnostic reduction of Li, Wang & Ye (COLT 2025, Thm 3.6) gives additive stochastic regret $\tilde{O}(\sqrt{\mathrm{VC}(\mathcal{C})\cdot T} + \frac{d_L \log d_L \log T}{\varepsilon})$.
2. **Proposition 4 & Corollary 4.1 (Log-$T$-Free Proof of the KMS+21 Rate & Small-$N$ Regime):** Blocked Noisy OGD gives a short, $\log T$-free proof with explicit constants, improved $\log^{1/4}(1/\delta)$ dependence, and $k$-user-level extension of the known $\tilde{O}(DG\sqrt{T} + DG\,d^{1/4}\sqrt{T}/\sqrt{\varepsilon})$ adaptive non-smooth DP-OCO rate of Kairouz et al. (ICML 2021, `arXiv:2103.00039`, Thm 5.1 / Thm C.1), attaining $O(DG\sqrt{T} + DG\,d^{1/4}\sqrt{T}\log^{1/4}(1/\delta)/\sqrt{\varepsilon})$. Its simplex analogue (Blocked Noisy Hedge, Corollary 4.1) proves that a condition of the form $N = \tilde{\Omega}(1/\varepsilon^2)$ is necessary for $\Omega(\min(T, \sqrt{T}/\varepsilon))$ adaptive lower bounds.
3. **Proposition 5a & Theorem 5b (Oblivious vs. Adaptive Separation for Binary Tree + FTRL):** Crediting Agarwal & Singh (ICML 2017, `arXiv:1701.07953`, Thm 3.4) for the additive oblivious OLO bound $O(\sqrt{T} + \frac{\sqrt{d}\log T\sqrt{\log(1/\delta)}}{\varepsilon})$ of Padded Gaussian Binary Tree + FTRL (matched up to logs by a self-contained i.i.d. Stein fingerprinting lower bound), Theorem 5b proves via an explicit level-1 dyadic correlation attack that the *same* algorithm (both unpadded and padded) suffers $\tilde{\Omega}(\min(T, \sqrt{T/\varepsilon}))$ adaptive regret in $d = 1$ for every learning rate $\eta > 0$.

### Summary of Main and Companion Results

| Result (Role) | Setting & Adversary | Privacy Model | Bound Established | Relationship to Prior Art (through Dec 2026) |
|---|---|---|---|---|
| **Theorem 1** *(Main)* | DP-OPE & Continuous DP-OLO on $\Delta_N$ ($N \ge 200T$), Adaptive | Event-level $(\varepsilon,\delta)$-DP, $\delta \le \frac{\varepsilon}{4\sqrt{T}}$ | $\mathbb{E}[R_T] \ge \min\!\left(0.053\,T,\, 0.0155\frac{\sqrt{T}\ln(N/(64T))}{\varepsilon}\right) - 2$ | Improves Li–Ye (`2610.29575`, Thm 1.3: $\Omega(\min(T, \frac{\sqrt{T}}{\varepsilon\log T}))$ at $L^\star=0$) by $\sim \log(N/T)\log T$ and relaxes $\delta \le T^{-3}$; improves AFKT23 COLT Thm 9 & Thm 11 in rate (for $L^\star \approx T/2$, whereas their constructions achieve $L^\star = 0$); matches Jain–Thakurta (2014) up to $\sqrt{\log(1/\delta)}$ for $N \ge (64T)^2$. |
| **Corollary 1.1** *(Main)* | DP-OPE & DP-OLO on $\Delta_N$ ($N \ge 200T$), Adaptive | $k$-contrib. User-level $(\varepsilon,\delta)$-DP, $\delta \le \frac{\varepsilon}{4\sqrt{kT}}$ | $\mathbb{E}[R_T] \ge \min\!\left(0.053\,T,\, 0.0155\frac{\sqrt{kT}\ln(N/(64T))}{\varepsilon}\right) - 2$ | $\sqrt{k}$-amplified adaptive user-level lower bound (a $\sqrt{k}$ gap remains vs. MWU + group privacy). |
| **Theorem 2** *(Main Corollary)* | Proper Online Classification ($\operatorname{Ldim}(\mathcal{C}) = d_L \ge 2\log_2(64T)$), Adaptive | Event-level $(\varepsilon,\delta)$-DP, $\delta \le \frac{\varepsilon}{4\sqrt{T}}$ | $\mathbb{E}[R_T] \ge \Omega\!\left(\min\!\left(T,\, \frac{d_L \sqrt{T}}{\varepsilon}\right)\right)$ | Direct experts-to-finite-class corollary of Thm 1; matches MWU+AC (Jain–Thakurta 2014) up to $\sqrt{\log(1/\delta)}$ and Li–Wang–Ye (`2510.00574`, Thm 1.2) leading adaptive term $\tilde{O}(d_L\sqrt{T}/\varepsilon)$. |
| **Proposition 3** *(Companion)* | Agnostic Online Classification (arbitrary $\operatorname{Ldim}(\mathcal{C})=d_L$), Stochastic (i.i.d.) | Event-level $(\varepsilon,\delta)$-DP | $\tilde{O}\!\left(\sqrt{\mathrm{VC}(\mathcal{C})\cdot T} + \frac{d_L \log d_L \log T}{\varepsilon}\right)$ | Doubling-epoch parallel composition + Moran–Yan (`2610.23160`) + Li–Wang–Ye (COLT 2025, Thm 3.6); matches worst-case $\Omega(\sqrt{\mathrm{VC}\cdot T} + \mathrm{VC}/\varepsilon)$ on classes with $\mathrm{VC} = \Theta(d_L)$. |
| **Proposition 4** *(Companion)* | Non-Smooth DP-OCO on $B_2^d(0,D)$, Adaptive | Event-level & $k$-User-level $(\varepsilon,\delta)$-DP | $O\!\left(DG\sqrt{T} + DG\frac{d^{1/4}\sqrt{kT}\log^{1/4}(1/\delta)}{\sqrt{\varepsilon}}\right)$ | Simple $\log T$-free proof with explicit constants, $\log^{1/4}(1/\delta)$ dependence, and $k$-user-level extension of the known DP-FTRL rate of Kairouz et al. (ICML 2021, `2103.00039`, Thm 5.1 / Thm C.1; cf. AKLT24 Table 1). |
| **Corollary 4.1** *(Companion)* | Small-$N$ Adaptive DP-OPE, Adaptive | Event-level $(\varepsilon,\delta)$-DP | $O\!\left(\sqrt{T\log N} + \frac{N^{1/4}\sqrt{T\log N}\log^{1/4}(1/\delta)}{\sqrt{\varepsilon}}\right)$ | Proved via Gaussian MGF; shows $N = \tilde{\Omega}(1/\varepsilon^2)$ is necessary for $\Omega(\min(T, \sqrt{T}/\varepsilon))$ adaptive lower bounds. |
| **Prop. 5a & Thm 5b** *(Companion)* | OLO on $B_2^d(0,1)$ (Oblivious vs. Adaptive for Binary Tree + FTRL) | Event-level $(\varepsilon,\delta)$-DP | Oblivious: $\tilde{\Theta}(\sqrt{T} + \min(T, \frac{\sqrt{d}}{\varepsilon}))$; Adaptive ($d=1$): $\tilde{\Omega}(\min(T, \sqrt{T/\varepsilon}))$ for all $\eta > 0$ | Oblivious upper bound follows from Agarwal–Singh (ICML 2017, Thm 3.4); Thm 5b gives an all-$\eta$ level-1 dyadic attack on both unpadded and padded Binary Tree + FTRL. |

---

## 1. Verified Literature Landscape (through December 2026)

### 1.1 Private Online Classification (Littlestone Dimension $d_L$)
1. **Golowich & Livni (NeurIPS 2021, `arXiv:2106.13513`)** — *Littlestone Classes are Privately Online Learnable*: Proved that finite Littlestone dimension $d_L$ suffices for $(\varepsilon,\delta)$-DP realizable online learning, achieving mistake bound $\tilde{O}(2^{2^{O(d_L)}} \frac{\log T}{\varepsilon})$ against oblivious adversaries and $\tilde{O}_{d_L}(\sqrt{T}/\varepsilon)$ against adaptive adversaries.
2. **Cohen, Lyu, Nelson, Sarlós & Stemmer (`arXiv:2403.00028`)** & **Dmitriev, Szabó & Sanyal (COLT 2024, `arXiv:2402.16778`)** & **Li, Wang & Ye (NeurIPS 2024, `arXiv:2411.05483`)**: Established foundational lower bounds and structural limits for differentially private online learning and continual-release classification.
3. **Li, Wang & Ye (COLT 2025)** — *Private realizable-to-agnostic transformation with near-optimal sample complexity*: Provided in Theorem 3.6 a general $(\varepsilon,\delta)$-DP realizable-to-agnostic PAC transformation preserving the near-optimal $\varepsilon$-dependence (unlike the constant-$\varepsilon$ reduction of Alon–Beimel–Moran–Stemmer, ICML 2020, Thm 2.4).
4. **Xin Lyu (STOC 2026, `arXiv:2510.00076`)** — *Private Learning of Littlestone Classes, Revisited*: Doubly-exponentially improved the realizable oblivious mistake bound to $\tilde{O}(d_L^{9.5} \log T)$ (polynomial in $d_L$).
5. **Bo Li, Wei Wang & Peng Ye (Oct 2025, `arXiv:2510.00574`)** — *Private Online Learning against an Adaptive Adversary: Realizable and Agnostic Settings*: Closed the realizable adaptive mistake bound to $\tilde{O}_{d_L}(\log T)$, and in Theorem 1.2 / Corollary E.13 established improper agnostic $(\varepsilon,\delta)$-DP online learning bounds of:
   - Oblivious adversary: $O(\sqrt{d_L T \log T}) + \tilde{O}_{d_L}(T^{1/3}/\varepsilon^{2/3})$,
   - Adaptive adversary: $\tilde{O}(d_L \sqrt{T}/\varepsilon) + \tilde{O}_{d_L}(T^{1/3}/\varepsilon^{2/3})$.
   (In both bounds, the lower-order $T^{1/3}/\varepsilon^{2/3}$ term carries a dependence on dual Littlestone dimensions rather than $\mathrm{poly}(d_L)$.)
6. **Amartya Sanyal (Oct 2026, `arXiv:2610.06822`)** — *Private online learning and prediction for Littlestone classes*: Proved that for any class with $d_L \ge 2$, under $\delta \le \min\{\varepsilon^2, 1/4\}$ and $T \ge (d_L/\varepsilon)^2$, every $(\varepsilon,\delta)$-DP online learner (releasing hypotheses $h_t$) suffers $\Omega(\min\{\frac{d_L}{\varepsilon}(\log T)^{2/3}, \frac{d_L}{\delta}\})$ mistakes on a deterministic realizable oblivious stream, separating private online *learning* from jointly private online *prediction* (which achieves $O((\log\log T)^2)$ mistakes for fixed parameters).
7. **Shay Moran & Chao Yan (Oct 2026, `arXiv:2610.23160`)** — *Nearly Linear Private Learning of Littlestone Classes*: Reduced the $(\varepsilon,\delta)$-DP realizable PAC sample complexity of general Littlestone classes to $O((d_L\log(d_L/(\alpha\varepsilon\delta)) + \log(1/\beta))/(\alpha\varepsilon))$ via a structural exponential mechanism, and noted in Appendix B the agnostic extension via Li–Wang–Ye (COLT 2025, Thm 3.6).
8. **Dharangutte & Sanyal (`arXiv:2610.41980`)** — *New Lower Bounds for Private PAC Learning*: Showed that VC and Littlestone dimensions do not by themselves characterize private PAC sample complexity in general.

### 1.2 Private Prediction from Experts (DP-OPE) & Private OCO (DP-OCO)
1. **Guha Thakurta & Smith (NeurIPS 2013)** & **Jain & Thakurta (ICML 2014)**: Introduced continual-release binary tree aggregation (Chan–Shi–Song 2011; Dwork–Naor–Pitassi–Rothblum 2010) with FTRL/FTAL for private online learning, and established the adaptive $(\varepsilon,\delta)$-DP-OPE upper bound $O(\sqrt{T\log N} + \frac{\sqrt{T\log(1/\delta)}\log N}{\varepsilon})$ via Multiplicative Weights (MWU) + Advanced Composition.
2. **Agarwal & Singh (ICML 2017, `arXiv:1701.07953`)** — *The Price of Differential Privacy for Online Learning*: Proved in Theorem 3.4 that for oblivious full-information online linear optimization (OLO), binary-tree-perturbed FTRL with any common noise distribution $\mathcal{D}$ has expected regret bounded by the non-private FTRL regret plus $\mathbb{E}_{Z \sim \mathcal{D}}[\max_x \langle Z, x\rangle - \min_x \langle Z, x\rangle]$, yielding additive privacy cost $O(\sqrt{T} + \frac{\sqrt{d}\log T\sqrt{\log(1/\delta)}}{\varepsilon})$ under Gaussian tree noise on $B_2^d(0, 1)$ (and $O(\sqrt{T} + \frac{\mathrm{poly}(d)\log^2 T}{\varepsilon})$ under pure $\varepsilon$-DP).
3. **Kairouz, McMahan, Song, Thakkar, Thakurta & Xu (ICML 2021, `arXiv:2103.00039`, Theorem 5.1 & Theorem C.1)** — *Practical and Private (Deep) Learning without Sampling or Shuffling* (**KMS+21**): Proved that DP-FTRL achieves adaptive $(\varepsilon,\delta)$-DP regret $\tilde{O}(DG\sqrt{T} + DG\cdot \frac{d^{1/4}\sqrt{T}\log(1/\delta)}{\sqrt{\varepsilon}})$ for arbitrary $G$-Lipschitz convex losses without smoothness assumptions (with $\log T$ factors appearing explicitly in the detailed bound, Theorem C.1).
4. **Jain, Raskhodnikova, Sivakumar & Smith (ICML 2023, `arXiv:2112.00828`)** — *The Price of Differential Privacy under Continual Observation*: Established foundational $\tilde{\Omega}(T^{1/3})$ lower bounds for continual-release selection / maximum of sums (holding already for non-adaptive streams), while formulating the adaptive continual-observation model for upper bounds.
5. **Asi, Feldman, Koren & Talwar (COLT 2023, `arXiv:2210.13537`)** — *Private Online Prediction from Experts: Separations and Faster Rates* (**AFKT23**):
   - Oblivious $(\varepsilon,\delta)$-DP-OPE: $\tilde{O}(\sqrt{T\log N} + \frac{T^{1/3}\log N}{\varepsilon})$; stochastic: $\tilde{O}(\sqrt{T\log N} + \frac{\log N}{\varepsilon})$.
   - Adaptive lower bound (**COLT Thm 9 / arXiv v3 Thm 4**): For $N \ge 2T$, $\varepsilon \le 1$, $\delta \le 1/T^3$, $\mathbb{E}[R_T] \ge \Omega(\min(T, \frac{1}{(\varepsilon\log T)^2}))$ (holding at $L^\star = 0$ by construction whenever $\varepsilon < \log T / T^{1/4}$, where the proof does not switch to the non-private bound); and for pure $\varepsilon$-DP ($\delta=0$), $\Omega(T)$ whenever $\varepsilon \le 1/10$.
   - Adaptive $N$-dependent lower bound (**COLT Thm 11 / arXiv v3 Thm 6**): For $N = 2^{\Theta(k\log p)}$, $T = p/k$, and small $\varepsilon \le \sqrt{k/T}/(200\rho\log T)$, $\mathbb{E}[R_T] \ge \Omega(\frac{\sqrt{T\log N}}{\varepsilon\log^{3/2} T})$ (likewise holding at $L^\star = 0$ by construction).
6. **Asi, Feldman, Koren & Talwar (ICML 2023, `arXiv:2302.14154`)** — *Near-Optimal Algorithms for Private Online Optimization in the Realizable Regime*: Realizable DP-OPE $\tilde{O}(\varepsilon^{-1}\log^{1.5} N)$, realizable general DP-OCO $\tilde{O}(\varepsilon^{-1} d^{1.5})$, smooth realizable DP-OCO $\tilde{O}((\varepsilon^{-2} d T)^{1/3})$.
7. **Agarwal, Kale, Singh & Guha Thakurta (ICML 2024, `arXiv:2312.11534`)** — *Improved Differentially Private and Lazy Online Convex Optimization: Lower Regret without Smoothness Requirements* (**AKST24**): Removed smoothness assumptions for lazy/private DP-OCO using strongly log-concave sampling and Log-Sobolev Inequalities, obtaining $\tilde{O}(\sqrt{T} + \frac{\sqrt{d}\,T^{1/3}}{\varepsilon} + \frac{\sqrt{d}\,T^{3/8}}{\varepsilon^{3/4}})$, while crediting KMS+21 for $\tilde{O}(d^{1/4}\sqrt{T}/\sqrt{\varepsilon})$ in its Table 1.
8. **Asi, Koren, Liu & Talwar (NeurIPS 2024, `arXiv:2406.03620`)** — *Private Online Learning via Lazy Algorithms* (**AKLT24**): Unified Lazy-to-Private (L2P) black-box transformation achieving oblivious DP-OPE regret $\tilde{O}(\sqrt{T\log N} + \frac{T^{1/3}\log N}{\varepsilon^{2/3}})$ and oblivious non-smooth DP-OCO regret $\tilde{O}(\sqrt{T} + \frac{\sqrt{d}\,T^{1/3}}{\varepsilon^{2/3}})$, plus matching lower bounds for a natural class of low-switching private algorithms. Its Table 1 explicitly lists the prior-art DP-OCO rate as $\min\{d^{1/4}\sqrt{T}/\sqrt{\varepsilon},\, \sqrt{T} + \dots\}$, crediting KMS+21.
9. **Asi, Raman & Saha (ICML 2025, `arXiv:2503.09889`)** — *Tracking the Best Expert Privately*: Dynamic regret ($S$ switches) for oblivious ($\tilde{O}(\sqrt{ST\log(NT)} + S T^{1/3}\log(NT)/\varepsilon^{2/3})$) and adaptive adversaries (linear regret when $\varepsilon \le \sqrt{S/T}$).
10. **Bo Li & Peng Ye (NeurIPS 2026, `arXiv:2610.29575`)** — *Private Online Prediction from Experts with Small Losses*: Proved oblivious small-loss bounds $\tilde{O}(\sqrt{L^\star})$ and, in **Theorem 1.3 / C.6**, proved that for $N \ge 2T$, $\varepsilon \le 1$, and $\delta \le 1/T^3$, every adaptively $(\varepsilon,\delta)$-DP OPE algorithm suffers expected regret
    $$\mathbb{E}[R_T] = \Omega\!\left(\min\!\left(T,\;\; \frac{\sqrt{T}}{\varepsilon \log T}\right)\right),$$
    holding **even when $L^\star = 0$**.

---

## 2. Formal Models & Precise Privacy Definitions

We distinguish **four** orthogonal axes:

1. **Adversary Model:**
   - **Stochastic (i.i.d.):** Inputs $z_1, \dots, z_T \stackrel{\text{i.i.d.}}{\sim} \mathcal{D}$ are drawn from a fixed unknown distribution.
   - **Oblivious:** The input sequence $(z_1, \dots, z_T)$ is chosen arbitrarily in advance, independent of the learner's outputs $(a_1, \dots, a_T)$.
   - **Adaptive:** At round $t$, the adversary chooses $z_t$ as an arbitrary (possibly randomized) function of the past history $(z_1, \dots, z_{t-1}, a_1, \dots, a_{t-1})$, *before* seeing $a_t$; then the learner outputs $a_t$ and suffers loss $\ell(a_t, z_t)$.

2. **Granularity of Privacy (Event-Level vs. User-Level):**
   - **Event-level $(\varepsilon,\delta)$-DP:** Two streams $Z, Z' \in \mathcal{Z}^T$ are adjacent if they differ in at most **one** round $t^\star \in [T]$.
   - **$k$-contribution User-level $(\varepsilon,\delta)$-DP:** Each user $u$ controls a subset $I_u \subseteq [T]$ of size $|I_u| \le k$ (with $I_1, \dots, I_U$ partitioning $[T]$). Two streams are adjacent if they differ arbitrarily on the rounds $I_{u^\star}$ of at most **one** user $u^\star$. Event-level DP is the special case $k=1$.

3. **Adaptive Differential Privacy (Interactive Continual-Release DP; JRSS23 / AFKT23 Def. 2.2):**
   An online algorithm $\mathcal{A}$ is **adaptively $(\varepsilon, \delta)$-DP** (at event-level, or $k$-user-level) if for every interactive adversary $\mathcal{B}$ that at each round $t \in [T]$ (given past outputs $a_1, \dots, a_{t-1}$) outputs a pair $(z_t^{(0)}, z_t^{(1)})$ satisfying $|\{t \in [T] : z_t^{(0)} \ne z_t^{(1)}\}| \le 1$ (resp., $\{t : z_t^{(0)} \ne z_t^{(1)}\} \subseteq I_{u^\star}$ for one user $u^\star$), the full output transcript $\mathrm{View}^{(0)} = (a_1, \dots, a_T)$ when $\mathcal{A}$ receives $z_t^{(0)}$ is $(\varepsilon, \delta)$-indistinguishable from $\mathrm{View}^{(1)}$ when $\mathcal{A}$ receives $z_t^{(1)}$:
   $$\Pr[\mathrm{View}^{(0)} \in E] \le e^\varepsilon \Pr[\mathrm{View}^{(1)} \in E] + \delta \quad \text{and} \quad \Pr[\mathrm{View}^{(1)} \in E] \le e^\varepsilon \Pr[\mathrm{View}^{(0)} \in E] + \delta$$
   for every measurable event $E$. Our lower bounds use only a **non-adaptively chosen** differing round $t^\star$ (resp. user $u^\star$), the weakest standard form of adaptive DP.

4. **Output Model for Online Classification:**
   - **Private Online Learning (Proper / Improper):** At round $t$, the learner releases a full hypothesis $h_t : \mathcal{X} \to \{0,1\}$ (proper: $h_t \in \mathcal{C}$; improper: arbitrary $h_t$), and $(h_1, \dots, h_T)$ is $(\varepsilon,\delta)$-DP.
   - **Jointly Private Online Prediction:** The learner receives $x_t$ and releases only $\hat{y}_t \in \{0,1\}$; for every $t^\star$, $\hat{y}_{-t^\star}$ is $(\varepsilon,\delta)$-DP with respect to $(x_{t^\star}, y_{t^\star})$.

---

## 3. Main Result: Theorem 1 — Sharp $N$-Dependence in Adaptive DP-OPE and Continuous DP-OLO on $\Delta_N$

### Positioning Against Prior Adaptive Lower Bounds

Earlier adaptive lower bounds for $(\varepsilon,\delta)$-DP-OPE left open the sharp dependence on the number of experts $N$ across all $\varepsilon \in (0, 1]$:

| Result | Adaptive Lower Bound | $\delta$ Condition | $N$ Condition | Holds at $L^\star = 0$? | Constants |
|---|---|---|---|---|---|
| **AFKT23** (COLT Thm 9 / arXiv v3 Thm 4) | $\Omega\!\left(\min\!\left(T,\, \frac{1}{(\varepsilon\log T)^2}\right)\right)$ | $\delta \le T^{-3}$ | $N \ge 2T$ | **Yes** (by construction, for $\varepsilon < \frac{\log T}{T^{1/4}}$) | Asymptotic |
| **AFKT23** (COLT Thm 11 / arXiv v3 Thm 6) | $\Omega\!\left(\frac{\sqrt{T\log N}}{\varepsilon \log^{3/2} T}\right)$ (for $\varepsilon \le \frac{\sqrt{k/T}}{200\rho\log T}$) | $\delta \le T^{-3}$ | $N = 2^{\Theta(k\log p)}$ | **Yes** (by construction) | Asymptotic |
| **Li–Ye** (NeurIPS 2026, Thm 1.3 / C.6) | $\Omega\!\left(\min\!\left(T,\, \frac{\sqrt{T}}{\varepsilon \log T}\right)\right)$ | $\delta \le T^{-3}$ | $N \ge 2T$ | **Yes** | Asymptotic |
| **Theorem 1 (this work)** | $\min\!\left(0.053\, T,\, 0.0155\frac{\sqrt{T}\ln(N/(64T))}{\varepsilon}\right) - 2$ | $\delta \le \frac{\varepsilon}{4\sqrt{T}}$ | $N \ge 200T$ | No ($L^\star \approx T/2$) | **Explicit** |

Li & Ye (NeurIPS 2026, Thm 1.3) already settled the polynomial dependence $\sqrt{T}/(\varepsilon \log T)$ in $T$ and $\varepsilon$, and both Li–Ye Thm 1.3 and AFKT23 (COLT Thm 9 for $\varepsilon < \log T / T^{1/4}$, and COLT Thm 11) hold by construction even in the realizable ($L^\star = 0$) regime, whereas our construction has $L^\star \approx T/2$; thus neither Theorem 1 nor these prior bounds (Li–Ye Thm 1.3, AFKT23 COLT Thm 9 & Thm 11) strictly dominates the other. AFKT23 (COLT Thm 11 / arXiv v3 Thm 6) gives an $N$-dependent lower bound in the small-$\varepsilon$ regime (which, even if combined with Li–Ye's amplification lemma to extend to larger $\varepsilon$, carries $\sqrt{\log N}$ and $\log^{-3/2} T$ factors). **Theorem 1 determines the exact linear $\log N$ dependence up to $\sqrt{\log(1/\delta)}$ for all $N \ge T^{1+\Omega(1)}$**, gaining a factor of $\sim \log(N/T)\log T$ over Li–Ye Thm 1.3, relaxing $\delta \le T^{-3}$ to $\delta \le \varepsilon/(4\sqrt{T})$, giving explicit constants, and matching the adaptive MWU + Advanced Composition upper bound $O(\sqrt{T\log N} + \frac{\sqrt{T\log(1/\delta)}\log N}{\varepsilon})$ of Jain & Thakurta (ICML 2014) up to $\sqrt{\log(1/\delta)}$ whenever $N \ge (64T)^2$.

The proof uses a **compactly-supported $\mathrm{Beta}(\alpha,\alpha)$ Stein fingerprinting** identity paired with a zero-Phase-1 adaptive burn adversary, and applies simultaneously to discrete experts ($a_t \in [N]$) and continuous DP-OLO on the simplex ($p_t \in \Delta_N$).

### Lemma 1.1 (Exact Compactly-Supported $\mathrm{Beta}(\alpha,\alpha)$ Stein Identity)
For any real $\alpha \ge 2$, let $\pi_\alpha$ be the symmetric $\mathrm{Beta}(\alpha, \alpha)$ distribution on $[-1, 1]$ with density
$$\pi_\alpha(u) = \frac{1}{Z_\alpha}(1 - u^2)^{\alpha - 1}, \qquad Z_\alpha = \int_{-1}^1 (1 - u^2)^{\alpha - 1}\,du = B\!\left(\tfrac{1}{2}, \alpha\right).$$
Let $p = \frac{1}{2} - \Delta u \in [\frac{1}{2}-\Delta, \frac{1}{2}+\Delta]$ with $\Delta = \frac{1}{4}$, so $p \in [\frac{1}{4}, \frac{3}{4}]$ almost surely. Let $X = (X_1, \dots, X_T) \stackrel{\text{i.i.d.}}{\sim} \mathrm{Bern}(p)$ conditioned on $u$, and let $f : \{0,1\}^T \to \mathbb{R}$ be any bounded function. Then:
$$\mathbb{E}_{u \sim \pi_\alpha,\, X \mid u}\!\left[\left(\tfrac{1}{2} - p\right) f(X)\right] = \mathbb{E}_{u \sim \pi_\alpha,\, X \mid u}\!\left[f(X) \cdot w(u) \sum_{t=1}^T (p - X_t)\right],$$
where the weight function satisfies
$$w(u) := \frac{\Delta^2 (1 - u^2)}{2\alpha \, p(1 - p)} \in \left[0,\; \frac{1}{6\alpha}\right] \quad \text{deterministically for all } u \in [-1, 1].$$

**Proof.** Define $g(u) := \mathbb{E}_{X \sim \mathrm{Bern}(p(u))^T}[f(X)]$, which is a polynomial in $u$ and hence $C^\infty$ on $[-1, 1]$. Since $\frac{d}{du}[(1 - u^2)^\alpha] = -2\alpha u (1 - u^2)^{\alpha - 1}$ and $(1 - u^2)^\alpha = 0$ at $u = \pm 1$, integration by parts yields:
$$\mathbb{E}_{u \sim \pi_\alpha}[u \cdot g(u)] = -\frac{1}{2\alpha Z_\alpha} \int_{-1}^1 \frac{d}{du}\!\left[(1 - u^2)^\alpha\right] g(u)\,du = \frac{1}{2\alpha Z_\alpha} \int_{-1}^1 (1 - u^2)^\alpha g'(u)\,du = \frac{1}{2\alpha}\,\mathbb{E}_{u \sim \pi_\alpha}\!\left[(1 - u^2) g'(u)\right].$$
On the other hand, since $\Pr_u[X = x] = \prod_{t=1}^T p^{x_t}(1-p)^{1-x_t}$ and $\frac{dp}{du} = -\Delta$, differentiating under the finite sum over $x \in \{0,1\}^T$ gives:
$$g'(u) = \sum_{x \in \{0,1\}^T} f(x) \Pr_u[X = x] \cdot (-\Delta) \sum_{t=1}^T \frac{x_t - p}{p(1-p)} = \mathbb{E}_{X \mid u}\!\left[f(X) \cdot \Delta \sum_{t=1}^T \frac{p - X_t}{p(1-p)}\right].$$
Multiplying the integration-by-parts identity by $\Delta$ (noting $\Delta u = \frac{1}{2} - p$) and substituting $g'(u)$ gives the stated identity. Finally, since $p \in [\frac{1}{4}, \frac{3}{4}]$, we have $p(1-p) \ge \frac{3}{16}$ and $0 \le 1 - u^2 \le 1$, hence $0 \le w(u) \le \frac{(1/16)}{2\alpha (3/16)} = \frac{1}{6\alpha}$. $\square$

### Lemma 1.2 (Exact Tail Lower Bound for $\pi_\alpha$)
For all $\alpha \ge 2$ and all $r \in [0, \frac{1}{2}]$,
$$\Pr_{u \sim \pi_\alpha}[u \ge r] \ge \frac{1}{16}\, e^{-3\alpha r^2}.$$

**Proof.** First, since $1 - u^2 \le e^{-u^2}$ on $[-1, 1]$ and $\alpha - 1 \ge \frac{\alpha}{2}$ for $\alpha \ge 2$:
$$Z_\alpha = \int_{-1}^1 (1 - u^2)^{\alpha - 1}\,du \le \int_{-\infty}^\infty e^{-(\alpha - 1) u^2}\,du = \sqrt{\frac{\pi}{\alpha - 1}} \le \sqrt{\frac{2\pi}{\alpha}} < \frac{2.51}{\sqrt{\alpha}}.$$
Set $h := \frac{1}{4\sqrt{\alpha}}$. Since $\alpha \ge 2$, $h \le \frac{1}{4\sqrt{2}} < 0.177$, so for any $r \in [0, \frac{1}{2}]$, we have $r + h < 0.677$ and $(r + h)^2 < 0.459 < \frac{1}{2}$. For every $x \in [0, \frac{1}{2}]$, convexity of $-\ln(1-x)$ implies $-\ln(1-x) \le (2\ln 2) x < 1.4 x$, so $1 - x \ge e^{-1.4 x}$. Moreover, $(r + h)^2 \le 2r^2 + 2h^2 = 2r^2 + \frac{1}{8\alpha}$. Therefore:
$$\Pr[u \ge r] \ge \frac{1}{Z_\alpha} \int_r^{r+h} (1 - u^2)^{\alpha - 1}\,du \ge \frac{h}{Z_\alpha} (1 - (r+h)^2)^{\alpha - 1} \ge \frac{1/(4\sqrt{\alpha})}{2.51/\sqrt{\alpha}} e^{-1.4\alpha(2r^2 + \frac{1}{8\alpha})} = \frac{e^{-0.175}}{10.04} e^{-2.8\alpha r^2} > \frac{1}{16} e^{-3\alpha r^2}. \quad \square$$

### Lemma 1.3 (Bounded-Range Expectation Transfer under $(\varepsilon,\delta)$-DP)
Let $Z, Z'$ be real-valued random variables supported on $[-M, M]$ whose laws are $(\varepsilon, \delta)$-indistinguishable with $\varepsilon \in (0, 1]$, and suppose $\mathbb{E}[Z'] = 0$. Then:
$$\mathbb{E}[Z] \le 2\varepsilon \sqrt{\mathbb{E}[(Z')^2]} + 2\delta M.$$

**Proof.** Write $Z = Z_+ - Z_-$ where $Z_+ = \max(Z, 0) \in [0, M]$ and $Z_- = \max(-Z, 0) \in [0, M]$. By layer-cake integration and $(\varepsilon, \delta)$-indistinguishability:
$$\mathbb{E}[Z_+] = \int_0^M \Pr[Z > u]\,du \le \int_0^M \left(e^\varepsilon \Pr[Z' > u] + \delta\right) du = e^\varepsilon \mathbb{E}[Z'_+] + \delta M,$$
$$\mathbb{E}[Z_-] = \int_0^M \Pr[Z < -u]\,du \ge \int_0^M e^{-\varepsilon}\left(\Pr[Z' < -u] - \delta\right) du = e^{-\varepsilon}\mathbb{E}[Z'_-] - e^{-\varepsilon}\delta M.$$
Subtracting and using $\mathbb{E}[Z'_+] - \mathbb{E}[Z'_-] = \mathbb{E}[Z'] = 0$ together with $e^\varepsilon - 1 \le 2\varepsilon$ and $1 - e^{-\varepsilon} \le \varepsilon$ (valid for $\varepsilon \in (0, 1]$):
$$\mathbb{E}[Z] \le (e^\varepsilon - 1)\mathbb{E}[Z'_+] + (1 - e^{-\varepsilon})\mathbb{E}[Z'_-] + (1 + e^{-\varepsilon})\delta M \le 2\varepsilon \mathbb{E}[|Z'|] + 2\delta M \le 2\varepsilon \sqrt{\mathbb{E}[(Z')^2]} + 2\delta M. \quad \square$$

---

### Theorem 1 (Adaptive Lower Bound with Linear $\log N$ Dependence for DP-OPE and Continuous DP-OLO on $\Delta_N$)
Let $T \ge 64$, $N \ge 200 T$, $\varepsilon \in (0, 1]$, and $0 \le \delta \le \frac{\varepsilon}{4\sqrt{T}}$. For **any** adaptively $(\varepsilon, \delta)$-differentially private online algorithm $\mathcal{A}$ outputting probability vectors $p_t \in \Delta_N$ (including discrete expert learners $p_t = \mathbf{e}_{a_t}$), there exists an adaptive adversary choosing binary loss vectors $\ell_t \in \{0, 1\}^N$ such that:
$$\mathbb{E}\!\left[\sum_{t=1}^T \langle \ell_t, p_t \rangle - \min_{i \in [N]} \sum_{t=1}^T \ell_t(i)\right] \ge \min\!\left(0.053\, T,\;\; 0.0155\, \frac{\sqrt{T} \ln\!\left(\frac{N}{64 T}\right)}{\varepsilon}\right) - 2.$$
In particular, whenever $N \ge (64 T)^2$, combining with the non-private lower bound $\Omega(\min(T, \sqrt{T\log N}))$ gives:
$$\mathbb{E}[R_T] = \Omega\!\left(\min\!\left(T,\;\; \sqrt{T \log N} + \frac{\sqrt{T} \log N}{\varepsilon}\right)\right).$$

**Proof.** Set $L := \ln\!\left(\frac{N}{64 T}\right) \ge \ln(200/64) > 1.13$, and choose the prior shape parameter
$$\alpha := \max\!\left(2 L,\;\; \frac{24 \, \varepsilon^2 T}{L}\right) \ge 2.$$
Draw $u_1, \dots, u_N \stackrel{\text{i.i.d.}}{\sim} \pi_\alpha$, set $p_i := \frac{1}{2} - \frac{1}{4} u_i \in [\frac{1}{4}, \frac{3}{4}]$, and draw an i.i.d. table $X = (X_{t, i})_{t \in [T],\, i \in [N]}$ with $X_{t, i} \sim \mathrm{Bern}(p_i)$ independently.

**The Zero-Phase-1 Adaptive Burn Adversary $\mathcal{B}(X)$:** At each round $t = 1, \dots, T$, define the cumulative weight placed on expert $i$ prior to round $t$ as $W_{t, i} := \sum_{s=1}^{t-1} p_s(i)$, and define the **burned set**
$$B_t := \{i \in [N] : W_{t, i} \ge 1\}.$$
Note that $\sum_{i=1}^N W_{t, i} = t - 1 < T$, so $|B_t| \le t - 1$ for all $t \in [T]$, and $|B_{T+1}| \le T$ deterministically. The adversary reveals the binary loss vector:
$$\ell_t(i) := \begin{cases} 1 & \text{if } i \in B_t, \\ X_{t, i} & \text{if } i \notin B_t. \end{cases}$$

**Step 1 (Unburned Good Comparator).** Set $r := \sqrt{\frac{L}{3\alpha}}$. Since $\alpha \ge 2 L$, we have $r \le \frac{1}{\sqrt{6}} < \frac{1}{2}$. Define the empirical good set
$$G_{\text{emp}} := \left\{i \in [N] : u_i \ge r \;\text{ and }\; \sum_{t=1}^T X_{t, i} \le \lceil T p_i \rceil\right\}.$$
For every $i \in [N]$, conditioned on $u_i$, the median of $\mathrm{Bin}(T, p_i)$ is at most $\lceil T p_i \rceil$ (Kaas–Buhrman 1980), so $\Pr[\sum_{t=1}^T X_{t, i} \le \lceil T p_i \rceil \mid u_i] \ge \frac{1}{2}$. By Lemma 1.2,
$$\Pr[i \in G_{\text{emp}}] \ge \frac{1}{2} \Pr[u_i \ge r] \ge \frac{1}{32} e^{-3\alpha r^2} = \frac{1}{32} e^{-L} = \frac{2 T}{N}.$$
Because the events $\{i \in G_{\text{emp}}\}$ are independent across $i \in [N]$ and $\mathbb{E}[|G_{\text{emp}}|] \ge 2 T$, the multiplicative Chernoff bound gives $\Pr[|G_{\text{emp}}| \le T] \le \exp(-\frac{2T \cdot (1/2)^2}{2}) = e^{-T/4}$. Whenever $|G_{\text{emp}}| > T$, since $|B_{T+1}| \le T$, there exists an unburned expert $i^\star \in G_{\text{emp}} \setminus B_{T+1}$. Because $i^\star \notin B_t$ for all $t \in [T]$, we have $\ell_t(i^\star) = X_{t, i^\star}$ for all $t$, and thus
$$\min_{i \in [N]} \sum_{t=1}^T \ell_t(i) \le \sum_{t=1}^T X_{t, i^\star} \le \lceil T p_{i^\star} \rceil \le T\!\left(\frac{1}{2} - \frac{r}{4}\right) + 1.$$
Since the minimum loss is always at most $T$ and $T e^{-T/4} \le 1$ for $T \ge 64$, taking expectations yields:
$$\mathbb{E}\!\left[\min_{i \in [N]} \sum_{t=1}^T \ell_t(i)\right] \le \frac{T}{2} - \frac{T r}{4} + 2. \tag{1}$$

**Step 2 (Exact Decomposition of Learner Loss).** Define the unburned usage vector $q = (q_1, \dots, q_N)$ as a deterministic post-processing of the output transcript $(p_1, \dots, p_T)$:
$$q_i := \sum_{t=1}^T p_t(i)\,\mathbf{1}[i \notin B_t].$$
Let $t_i$ be the last round with $i \notin B_{t_i}$ (if any). Since $W_{t_i, i} < 1$ and $p_{t_i}(i) \le 1$, we have $0 \le q_i = W_{t_i, i} + p_{t_i}(i) < 2$ deterministically (and $q_i \in \{0, 1\}$ for discrete experts). Moreover, $\sum_{i=1}^N q_i \le \sum_{t=1}^T \sum_{i=1}^N p_t(i) = T$, which implies $\sum_{i=1}^N q_i^2 \le 2 \sum_{i=1}^N q_i \le 2 T$.

At each round $t$, conditioned on $u$ and the history $\mathcal{F}_{t-1}$ (which determines $B_t$ and $p_t$), $X_{t, i}$ is independent of $(B_t, p_t)$ with $\mathbb{E}[X_{t, i} \mid u, \mathcal{F}_{t-1}] = p_i$. Hence:
$$\mathbb{E}\!\left[\sum_{t=1}^T \langle \ell_t, p_t \rangle\right] = \mathbb{E}\!\left[\sum_{t=1}^T \sum_{i \notin B_t} p_t(i) p_i + \sum_{t=1}^T \sum_{i \in B_t} p_t(i)\right] = \mathbb{E}\!\left[\sum_{i=1}^N q_i p_i + \left(T - \sum_{i=1}^N q_i\right)\right].$$
Writing $1 - p_i = \frac{1}{2} + (\frac{1}{2} - p_i)$ and using $T - \sum_{i=1}^N q_i \ge 0$:
$$\mathbb{E}\!\left[\sum_{t=1}^T \langle \ell_t, p_t \rangle\right] = \frac{T}{2} + \frac{1}{2}\mathbb{E}\!\left[T - \sum_{i=1}^N q_i\right] - \mathbb{E}\!\left[\sum_{i=1}^N q_i\!\left(\frac{1}{2} - p_i\right)\right] \ge \frac{T}{2} - \mathbb{E}\!\left[\sum_{i=1}^N q_i\!\left(\frac{1}{2} - p_i\right)\right]. \tag{2}$$
Combining (1) and (2) gives:
$$\mathbb{E}[R_T] \ge \frac{T r}{4} - \mathbb{E}\!\left[\sum_{i=1}^N q_i(X)\!\left(\frac{1}{2} - p_i\right)\right] - 2. \tag{3}$$

**Step 3 (Exact Fingerprinting Identity & Unconditional Adaptive DP Upper Bound).** Applying Lemma 1.1 coordinate-wise to $q_i(X)$ (conditioning on $u_{-i}$, $X_{\cdot, -i}$, and $\mathcal{A}$'s internal randomness) and summing over $i = 1, \dots, N$ yields the exact identity:
$$\mathbb{E}\!\left[\sum_{i=1}^N q_i(X)\!\left(\frac{1}{2} - p_i\right)\right] = \sum_{t=1}^T \mathbb{E}[S_t], \qquad S_t := \sum_{i=1}^N q_i(X)\, w(u_i)\,(p_i - X_{t, i}). \tag{4}$$
For each $t \in [T]$, let $X^{(-t)}$ be the table obtained by replacing row $X_t$ with an independent fresh sample $X'_t \sim \mathrm{Bern}(p)$, and define
$$S'_t := \sum_{i=1}^N q_i(X^{(-t)})\, w(u_i)\,(p_i - X_{t, i}).$$
**Adaptive DP Coupling:** Fix any realization of $(u, X_{-t}, X_t, X'_t)$. Consider the interactive DP adversary $\mathcal{B}_t$ that at every round $s \ne t$ submits $\ell_s^{(0)} = \ell_s^{(1)}$ defined by $\ell_s(i) = \mathbf{1}[i \in B_s] + \mathbf{1}[i \notin B_s] X_{s, i}$ (where $B_s$ is computed from the realized outputs $p_1, \dots, p_{s-1}$), and at round $t$ submits $\ell_t^{(0)}$ (using $X_t$) versus $\ell_t^{(1)}$ (using $X'_t$). Then $\ell_s^{(0)} = \ell_s^{(1)}$ for all $s \ne t$, while the transcript in world $0$ (resp. world $1$) has the exact law of running $\mathcal{A}$ on $\mathcal{B}(X)$ (resp. $\mathcal{B}(X^{(-t)})$). Since $q$ is a deterministic post-processing of the transcript, adaptive $(\varepsilon, \delta)$-DP of $\mathcal{A}$ implies that conditioned on every fixed realization of $(u, X_{-t}, X_t, X'_t)$, the scalar random variables $S_t$ and $S'_t$ are $(\varepsilon, \delta)$-indistinguishable. Because the mixing distribution of $(u, X_{-t}, X_t, X'_t)$ is identical in both worlds, averaging over $(u, X_{-t}, X_t, X'_t)$ implies that $S_t$ and $S'_t$ are **unconditionally** $(\varepsilon, \delta)$-indistinguishable: for every measurable $E \subseteq \mathbb{R}$,
$$\Pr[S_t \in E] = \mathbb{E}\!\left[\Pr[S_t \in E \mid u, X_{-t}, X_t, X'_t]\right] \le e^\varepsilon \mathbb{E}\!\left[\Pr[S'_t \in E \mid u, X_{-t}, X_t, X'_t]\right] + \delta = e^\varepsilon \Pr[S'_t \in E] + \delta,$$
and symmetrically with $S_t$ and $S'_t$ swapped.

Moreover, deterministically:
$$|S_t|,\; |S'_t| \le \sum_{i=1}^N q_i \cdot \frac{1}{6\alpha} \cdot 1 \le \frac{T}{6\alpha} =: M.$$
Because $q(X^{(-t)})$ is independent of $X_t$ given $u$, we have $\mathbb{E}[S'_t] = \mathbb{E}[\mathbb{E}[S'_t \mid u, X^{(-t)}]] = 0$, and
$$\mathbb{E}[(S'_t)^2] = \mathbb{E}\!\left[\sum_{i=1}^N q_i(X^{(-t)})^2 w(u_i)^2\, p_i(1-p_i)\right] \le (2 T) \cdot \frac{1}{36\alpha^2} \cdot \frac{1}{4} = \frac{T}{72\alpha^2}.$$
Thus $\sqrt{\mathbb{E}[(S'_t)^2]} \le \frac{\sqrt{T}}{6\sqrt{2}\,\alpha} < \frac{\sqrt{T}}{8\alpha}$. Applying Lemma 1.3 once, **unconditionally**, to $(S_t, S'_t)$ and using $\delta \le \frac{\varepsilon}{4\sqrt{T}}$:
$$\mathbb{E}[S_t] \le 2\varepsilon \cdot \frac{\sqrt{T}}{8\alpha} + 2\delta \cdot \frac{T}{6\alpha} = \frac{\varepsilon \sqrt{T}}{4\alpha} + \frac{\delta T}{3\alpha} \le \frac{\varepsilon \sqrt{T}}{3\alpha}.$$
Summing over $t = 1, \dots, T$ and substituting into (3)–(4):
$$\mathbb{E}[R_T] \ge \frac{T}{4}\sqrt{\frac{L}{3\alpha}} - \frac{\varepsilon T^{3/2}}{3\alpha} - 2.$$

**Step 4 (Evaluating at $\alpha = \max(2L, 24\varepsilon^2 T / L)$).** Since $\alpha \ge \frac{24\varepsilon^2 T}{L}$, we have $\frac{\varepsilon \sqrt{T}}{\sqrt{\alpha}} \le \sqrt{\frac{L}{24}}$, hence
$$\frac{\varepsilon T^{3/2}}{3\alpha} = \frac{\varepsilon \sqrt{T}}{3\sqrt{\alpha}} \cdot \frac{T}{\sqrt{\alpha}} \le \frac{1}{6\sqrt{6}}\, T \sqrt{\frac{L}{\alpha}} < 0.0681\, T \sqrt{\frac{L}{\alpha}},$$
while $\frac{1}{4\sqrt{3}} > 0.1443$. Subtracting yields $\mathbb{E}[R_T] \ge 0.0762\, T \sqrt{\frac{L}{\alpha}} - 2$. Checking both branches of $\alpha$:
- If $\frac{24\varepsilon^2 T}{L} \ge 2L$: $0.0762\, T \sqrt{\frac{L^2}{24\varepsilon^2 T}} = \frac{0.0762}{\sqrt{24}} \frac{\sqrt{T}\, L}{\varepsilon} > 0.0155\, \frac{\sqrt{T}\, L}{\varepsilon}$.
- If $\frac{24\varepsilon^2 T}{L} < 2L$: $0.0762\, T \sqrt{\frac{L}{2L}} = \frac{0.0762}{\sqrt{2}}\, T > 0.0538\, T$.

This proves Theorem 1. $\square$

### Corollary 1.1 ($k$-Contribution User-Level Adaptive DP Lower Bound)
Suppose $T = U k$ rounds are partitioned into $U$ users $I_1, \dots, I_U$ each contributing $k$ rounds ($|I_u| = k$), and $\mathcal{A}$ is adaptively $(\varepsilon, \delta)$-user-level DP with $\varepsilon \in (0, 1]$ and $\delta \le \frac{\varepsilon}{4\sqrt{k T}}$. Then for $T \ge 64$ and $N \ge 200 T$:
$$\mathbb{E}[R_T] \ge \min\!\left(0.053\, T,\;\; 0.0155\, \frac{\sqrt{k T} \ln\!\left(\frac{N}{64 T}\right)}{\varepsilon}\right) - 2.$$

**Proof.** In the same setup as Theorem 1, group the $T$ summands of (4) into $U = T / k$ user scores $S_u^{\text{user}} := \sum_{t \in I_u} S_t$. Let $X^{(-I_u)}$ replace all $k$ rows $X_{I_u}$ of user $u$ simultaneously by fresh i.i.d. draws $X'_{I_u} \sim \mathrm{Bern}(p)^k$, and define $(S_u^{\text{user}})' := \sum_{t \in I_u} \sum_{i=1}^N q_i(X^{(-I_u)}) w(u_i)(p_i - X_{t, i})$. Conditioned on every fixed realization of $(u, X_{-I_u}, X_{I_u}, X'_{I_u})$, replacing $X_{I_u}$ by $X'_{I_u}$ is a single user-level neighbor in the adaptive DP game, so $S_u^{\text{user}}$ and $(S_u^{\text{user}})'$ are $(\varepsilon, \delta)$-indistinguishable; averaging over $(u, X_{-I_u}, X_{I_u}, X'_{I_u})$ yields **unconditional** $(\varepsilon, \delta)$-indistinguishability. Unconditionally, $\mathbb{E}[(S_u^{\text{user}})'] = 0$, $|S_u^{\text{user}}|, |(S_u^{\text{user}})'| \le \frac{k T}{6\alpha}$, and by conditional independence of the $k$ rows in $I_u$ given $u$, $\mathbb{E}[((S_u^{\text{user}})')^2] = k \cdot \mathbb{E}[(S'_t)^2] \le \frac{k T}{72\alpha^2}$. Applying Lemma 1.3 unconditionally and summing over $U = T/k$ users yields:
$$\sum_{u=1}^U \mathbb{E}[S_u^{\text{user}}] \le \frac{T}{k}\left(\frac{\varepsilon \sqrt{k T}}{4\alpha} + \frac{\delta k T}{3\alpha}\right) = \frac{\varepsilon T^{3/2}}{4\alpha\sqrt{k}} + \frac{\delta T^2}{3\alpha} \le \frac{\varepsilon T^{3/2}}{3\alpha\sqrt{k}}$$
whenever $\delta \le \frac{\varepsilon}{4\sqrt{k T}}$. Choosing $\alpha := \max\!\left(2 L,\, \frac{24 \varepsilon^2 T}{k L}\right)$ gives the claimed bound. $\square$

> **Remark (Open Gap in User-Level Adaptive DP-OPE):** Corollary 1.1 establishes a $\sqrt{k}$-amplified adaptive user-level lower bound, whereas the straightforward upper bound—MWU with group privacy (rescaling $\varepsilon \mapsto \varepsilon/k$)—achieves $O(\sqrt{T\log N} + \frac{k\sqrt{T\log(1/\delta)}\log N}{\varepsilon})$. Closing this $\sqrt{k}$ gap between $\sqrt{kT}/\varepsilon$ and $k\sqrt{T}/\varepsilon$ against adaptive adversaries (where holding actions fixed across blocks does not directly help because an adaptive adversary can punish stale actions) remains open.

---

## 4. Private Agnostic Online Classification: Proper Adaptive Lower Bound (Theorem 2) and Companion Upper Bounds

### 4.1 Theorem 2 (Adaptive Lower Bound for Proper Private Online Classification)
For every $T \ge 64$ and every integer $d_L \ge \lceil \log_2(200 T) \rceil$, there exists a concept class $\mathcal{C}$ of Littlestone dimension $\operatorname{Ldim}(\mathcal{C}) = d_L$ such that for all $\varepsilon \in (0, 1]$ and $\delta \le \frac{\varepsilon}{4\sqrt{T}}$, **every proper** $(\varepsilon, \delta)$-adaptively DP online classifier suffers expected regret:
$$\mathbb{E}[R_T] \ge \Omega\!\left(\min\!\left(T,\;\; \frac{(d_L - \log_2(64 T))\sqrt{T}}{\varepsilon}\right)\right).$$
In particular, for $d_L \ge 2 \log_2(64 T)$,
$$\mathbb{E}[R_T] \ge \Omega\!\left(\min\!\left(T,\;\; \frac{d_L \sqrt{T}}{\varepsilon}\right)\right).$$
This bound follows directly from Theorem 1 via the standard experts-to-finite-class embedding. For classes of size $|\mathcal{C}| = 2^{d_L}$, it matches the adaptive proper upper bound $O(\sqrt{d_L T} + \frac{d_L \sqrt{T\log(1/\delta)}}{\varepsilon})$ of MWU + Advanced Composition (Jain–Thakurta 2014) up to $\sqrt{\log(1/\delta)}$—as well as the leading adaptive term $\tilde{O}(d_L\sqrt{T}/\varepsilon)$ of Li, Wang & Ye (`arXiv:2510.00574`, Thm 1.2) for improper learners—and rules out both additive privacy cost $\tilde{O}(\sqrt{d_L T} + \mathrm{poly}(d_L)/\varepsilon)$ and $\tilde{O}(\sqrt{d_L T/\varepsilon})$ for proper adaptive classifiers.

**Proof.** Let $N = 2^{d_L} \ge 200 T$, let $\mathcal{X} = \{0, 1\}^N$, and let $\mathcal{C} = \{h_1, \dots, h_N\}$ where $h_i(x) = x_i$. Since $|\mathcal{C}| = 2^{d_L}$, we have $\operatorname{Ldim}(\mathcal{C}) \le d_L$; conversely, recursively bisecting $[N]$ along balanced indicator vectors constructs a shattered Littlestone tree of depth $d_L$, so $\operatorname{Ldim}(\mathcal{C}) = d_L$. Given any binary expert loss sequence $\ell_t \in \{0, 1\}^N$ from Theorem 1's adversary, present $x_t := \ell_t$ and $y_t := 0$. Every proper learner outputs a hypothesis $h_{a_t} \in \mathcal{C}$ (equivalently a distribution $p_t \in \Delta(\mathcal{C})$), incurring loss $\mathbf{1}[h_{a_t}(x_t) \ne y_t] = x_{t, a_t} = \ell_t(a_t)$, which preserves event-level adjacency and matches Theorem 1 with $\ln(N/(64 T)) = (\ln 2)(d_L - \log_2(64 T))$. $\square$

> **Remark on Improper Learners:** In the reduction above, setting $y_t = 0$ allows an *improper* learner to output $h_t \equiv 0$. Even under label symmetrization ($y_t \sim \mathrm{Unif}(\{0,1\})$, $x_{t,i} = y_t \oplus \ell_t(i)$), on $\mathcal{X} = \{0,1\}^N$ an improper learner can take a majority vote over $k$ coordinates with $p_i < \frac{1}{2}$ to achieve classification error $\frac{1}{2} - \Theta(\sqrt{k}\gamma)$, outperforming every single concept in $\mathcal{C}$ (negative regret). Proving an $\Omega(\min(T, \sqrt{d_L T}/\varepsilon))$ or $\Omega(\min(T, d_L\sqrt{T}/\varepsilon))$ lower bound for **improper** adaptive agnostic Littlestone learners (on a class immune to majority-vote boosting) remains open.

### 4.2 Companion Upper Bounds Across Adversary Models

For arbitrary (possibly infinite) Littlestone classes, the best known agnostic regret bounds across the three adversary models are:
- **Stochastic (i.i.d.) adversary:** Additive privacy cost via doubling epochs and private agnostic PAC learning (**Proposition 3** below).
- **Oblivious adversary:** $O(\sqrt{d_L T \log T}) + \tilde{O}_{d_L}(T^{1/3}/\varepsilon^{2/3})$ (improper), established by **Li, Wang & Ye (Oct 2025, `arXiv:2510.00574`, Thm 1.2 / Cor. E.13)**. (Note: a generic block-uniform subsampling wrapper around a $(1, B\delta)$-DP oblivious learner would yield only $\tilde{O}_{d_L}(\sqrt{T/\varepsilon})$, which is strictly superseded by Li–Wang–Ye's $T^{1/3}/\varepsilon^{2/3}$ term whenever $\varepsilon T \ge 1$.)
- **Adaptive adversary:** $\tilde{O}(d_L \sqrt{T}/\varepsilon) + \tilde{O}_{d_L}(T^{1/3}/\varepsilon^{2/3})$ (improper, Li–Wang–Ye `2510.00574`, Thm 1.2), and $\Omega(\min(T, d_L\sqrt{T}/\varepsilon))$ for proper learners on finite classes (**Theorem 2**).

Together, Theorem 2 and the stochastic/oblivious **proper** upper bounds on finite classes (namely AFKT23's proper oblivious OPE bound $\tilde{O}(\sqrt{T\log N} + T^{1/3}\log N/\varepsilon)$ and AKLT24's proper oblivious bound $\tilde{O}(\sqrt{T\log N} + T^{1/3}\log N/\varepsilon^{2/3})$) exhibit a **two-way separation for proper learners on finite classes** (adaptive vs. stochastic/oblivious, building on AFKT23's oblivious-vs-adaptive separation for OPE). Whether oblivious adversaries are strictly harder than stochastic adversaries remains open (Section 7, item 1).

#### Proposition 3 (Additive Privacy Cost for Stochastic Agnostic Private Online Classification)
Let $\mathcal{C}$ be an arbitrary (possibly infinite) concept class of finite Littlestone dimension $d_L < \infty$ and VC dimension $d_{\mathrm{VC}} := \mathrm{VC}(\mathcal{C}) \le d_L$. Under any fixed unknown distribution $\mathcal{D}$ over $\mathcal{X} \times \{0,1\}$, there exists an $(\varepsilon, \delta)$-DP online learner releasing hypotheses $(h_1, \dots, h_T)$ whose expected agnostic regret against the best concept in hindsight $\min_{c \in \mathcal{C}} \sum_{t=1}^T \mathbf{1}[c(x_t) \ne y_t]$ satisfies:
$$\mathbb{E}[R_T] = \tilde{O}\!\left(\sqrt{d_{\mathrm{VC}}\, T} + \frac{d_L \log d_L \cdot \log T}{\varepsilon}\right) \le \tilde{O}\!\left(\sqrt{d_L T} + \frac{d_L \log d_L \cdot \log T}{\varepsilon}\right).$$
For worst-case classes with $d_{\mathrm{VC}} = \Theta(d_L)$, this matches the $\Omega(\sqrt{d_{\mathrm{VC}} T} + d_{\mathrm{VC}}/\varepsilon)$ lower bound up to $\mathrm{polylog}(d_L, T, 1/\delta)$. (For arbitrary classes with $d_{\mathrm{VC}} \ll d_L$, such as thresholds on a domain of size $2^{d_L}$ where $d_{\mathrm{VC}} = 1$ and private PAC sample complexity scales with $\log^\star |\mathcal{X}|$, VC and Littlestone dimensions do not characterize private PAC sample complexity in general; see Dharangutte & Sanyal `arXiv:2610.41980`.)

**Proof.** Partition $[T]$ into $K = \lceil \log_2(T+1) \rceil$ disjoint epochs $E_0, E_1, \dots, E_{K-1}$ of lengths $n_k = 2^k$ (truncating the last epoch). On epoch $0$, play an arbitrary fixed $h^{(0)} \in \mathcal{C}$. At the end of each epoch $k \ge 0$, run a private agnostic PAC learner $\mathcal{M}_{\text{PAC}}$ on the $n_k$ fresh i.i.d. samples in $E_k$ with privacy budget $(\varepsilon, \delta)$ to produce $h^{(k+1)}$, and play $h^{(k+1)}$ throughout epoch $E_{k+1}$.
- **Privacy:** Since the epochs $E_0, \dots, E_{K-1}$ are pairwise disjoint, **parallel composition** implies that releasing $(h^{(1)}, \dots, h^{(K)})$ is $(\varepsilon, \delta)$-DP.
- **Excess Risk per Epoch:** Combining Moran & Yan (Oct 2026, `arXiv:2610.23160`), whose realizable $(\varepsilon,\delta)$-DP PAC learner has sample complexity $O((d_L\log(d_L/(\alpha\varepsilon\delta)) + \log(1/\beta))/(\alpha\varepsilon))$, with the $(\varepsilon,\delta)$-DP realizable-to-agnostic transformation of **Li, Wang & Ye (COLT 2025, Theorem 3.6)** (as applied in Moran–Yan, Appendix B), the expected excess population risk of $h^{(k+1)}$ trained on $n_k$ i.i.d. samples against $c^\star \in \arg\min_{c \in \mathcal{C}} \mathrm{err}_{\mathcal{D}}(c)$ is:
  $$\mathbb{E}[\mathrm{err}_{\mathcal{D}}(h^{(k+1)}) - \mathrm{err}_{\mathcal{D}}(c^\star)] \le \tilde{O}\!\left(\sqrt{\frac{d_{\mathrm{VC}}}{n_k}} + \frac{d_L \log d_L}{\varepsilon n_k}\right).$$
- **Total Regret (Population and Hindsight Comparators):** Summing over epochs (noting $|E_{k+1}| \le 2 n_k$ and $\sum_{k=0}^{K-1} \sqrt{n_k} = O(\sqrt{T})$) bounds the expected regret against the population-optimal concept $c^\star$:
  $$\mathbb{E}\!\left[\sum_{t=1}^T \left(\ell_t(h_t) - \ell_t(c^\star)\right)\right] \le 1 + \sum_{k=0}^{K-1} 2 n_k \cdot \tilde{O}\!\left(\sqrt{\frac{d_{\mathrm{VC}}}{n_k}} + \frac{d_L \log d_L}{\varepsilon n_k}\right) = \tilde{O}\!\left(\sqrt{d_{\mathrm{VC}}\, T} + \frac{d_L \log d_L \cdot \log T}{\varepsilon}\right).$$
  Finally, converting from the population comparator $c^\star$ to the best concept in hindsight adds the standard uniform-convergence / Rademacher complexity term
  $$\mathbb{E}\!\left[\sum_{t=1}^T \ell_t(c^\star) - \min_{c \in \mathcal{C}} \sum_{t=1}^T \ell_t(c)\right] \le \mathbb{E}\!\left[\sup_{c \in \mathcal{C}} \sum_{t=1}^T \left(\mathrm{err}_{\mathcal{D}}(c) - \ell_t(c)\right)\right] = O\!\left(\sqrt{d_{\mathrm{VC}}\, T}\right),$$
  which is absorbed into the leading term. $\square$

---

## 5. Companion Analysis: Blocked Noisy OGD (Log-$T$-Free Proof of the KMS+21 Rate) and Small-$N$ Adaptive DP-OPE

For non-smooth DP-OCO over a compact convex domain $\mathcal{K} \subset \mathbb{R}^d$ of $\ell_2$-diameter $D$ with $G$-Lipschitz convex losses against an adaptive adversary, **Kairouz, McMahan, Song, Thakkar, Thakurta & Xu (ICML 2021, `arXiv:2103.00039`, Theorem 5.1 & Theorem C.1)** established via DP-FTRL the rate $\tilde{O}(DG\sqrt{T} + DG\cdot d^{1/4}\sqrt{T}\log(1/\delta)/\sqrt{\varepsilon})$ without smoothness assumptions (with the $\log T$ factors appearing explicitly in Theorem C.1). As already recorded in **AKLT24** (`arXiv:2406.03620`, Table 1) and **AKST24** (`arXiv:2312.11534`, Table 1), this $d^{1/4}\sqrt{T}/\sqrt{\varepsilon}$ rate is smaller than AKLT24's oblivious $\tilde{O}(\sqrt{d}\,T^{1/3}/\varepsilon^{2/3})$ rate whenever $\varepsilon T < d^{3/2}$ (and smaller than AKST24's $\tilde{O}(\sqrt{d}\,T^{1/3}/\varepsilon + \sqrt{d}\,T^{3/8}/\varepsilon^{3/4})$ in the corresponding high-dimensional regime).

Below we give a short, elementary proof of the KMS+21 rate via **Blocked Noisy OGD** that eliminates $\log T$ factors, sharpens the $\delta$-dependence from $\log(1/\delta)$ to $\log^{1/4}(1/\delta)$, yields explicit constants, requires $O(d)$ work per round, and extends directly to $k$-contribution user-level DP. We then apply the same blocking idea on the simplex (**Corollary 4.1**) to establish a necessary condition on $N$ for Theorem 1.

### Algorithm: Blocked Noisy OGD (BN-OGD)
**Parameters:** Block length $B \in \{1, \dots, T\}$, number of blocks $K = \lceil T / B \rceil$, noise scale $\sigma > 0$, step size $\eta > 0$, deterministic initial point $x^{(1)} \in \mathcal{K}$.
1. For each block $j = 1, \dots, K$:
   - Play the constant iterate $x_t = x^{(j)}$ for all rounds $t$ in block $B_j$ (length $|B_j| \le B$).
   - After observing $f_t$ for each $t \in B_j$, choose any deterministic subgradient $g_t \in \partial f_t(x^{(j)})$ with $\|g_t\|_2 \le G$.
   - Compute the block subgradient sum $v_j := \sum_{t \in B_j} g_t$, draw fresh $\zeta_j \sim \mathcal{N}(0, \sigma^2 I_d)$, and release $\tilde{v}_j := v_j + \zeta_j$.
   - Update $x^{(j+1)} := \Pi_{\mathcal{K}}\!\left(x^{(j)} - \eta \tilde{v}_j\right)$.

### Proposition 4 (Log-$T$-Free Proof of the KMS+21 Adaptive Non-Smooth DP-OCO Rate, with $k$-User-Level Extension)
Let $\varepsilon \in (0, 1]$, $\delta \in (0, 1)$, and suppose each user controls at most $k \ge 1$ rounds arbitrarily placed in $[T]$ ($k = 1$ is event-level DP). Set
$$\sigma := \frac{2 k G \sqrt{2\ln(1.25/\delta)}}{\varepsilon}, \qquad B := \min\!\left(T,\; \max\!\left(1,\; \left\lceil \frac{\sqrt{d}\,\sigma}{G} \right\rceil\right)\right), \qquad \eta := \frac{D}{\sqrt{K(B^2 G^2 + d\sigma^2)}}.$$
Then **Blocked Noisy OGD** satisfies:
1. **Adaptive User-Level Privacy:** The full iterate sequence $(x_1, \dots, x_T)$ is **adaptively $(\varepsilon, \delta)$-DP** at $k$-contribution user-level for arbitrary non-smooth $G$-Lipschitz convex losses.
2. **Expected Regret ($\log T$-Free):** Against any adaptive adversary,
   $$\mathbb{E}[R_T] \le 3 D G \sqrt{T} + 5 D G \cdot \left(\frac{2\sqrt{2\ln(1.25/\delta)}\, k \sqrt{d}}{\varepsilon}\right)^{1/2} \sqrt{T} = O\!\left(D G \sqrt{T} + D G \cdot \frac{d^{1/4} \sqrt{k T} \log^{1/4}(1/\delta)}{\sqrt{\varepsilon}}\right).$$
   Moreover, if each user contributes at most $k$ rounds across **distinct** blocks ($\le 1$ round per block), $\sigma$ improves by $\sqrt{k}$, yielding $O(D G \sqrt{T} + D G \cdot \frac{d^{1/4} k^{1/4} \sqrt{T} \log^{1/4}(1/\delta)}{\sqrt{\varepsilon}})$. (In the worst case where all $k$ contributions fall in one block, $\sigma \propto k$ matches standard group privacy applied to the event-level KMS+21 rate.)

**Proof.**
**1. Adaptive Privacy (No Smoothness Required):** Fix any interactive adaptive adversary $\mathcal{B}$ submitting neighboring loss streams differing on a set $I_{u^\star}$ of at most $k$ rounds. Let $k_j := |I_{u^\star} \cap B_j|$ be the number of differing rounds in block $j$, so $\sum_{j=1}^K k_j \le k$. We analyze the privacy of the released noisy block gradients $(\tilde{v}_1, \dots, \tilde{v}_K)$ (since $(x_1, \dots, x_T)$ is a deterministic post-processing).

Condition on the realized prefix $(\tilde{v}_1, \dots, \tilde{v}_{j-1})$ prior to block $j$. Because $x^{(j)}$ is a deterministic function of $(\tilde{v}_1, \dots, \tilde{v}_{j-1})$, $x^{(j)}$ is identical in World 0 and World 1 throughout all rounds of block $j$. Therefore, for every round $t \in B_j \setminus I_{u^\star}$, we have $f_t^{(0)} = f_t^{(1)}$ and hence $g_t^{(0)} = g_t^{(1)}$ identically (no gradient-drift cascade, even for non-smooth convex losses). Consequently, conditioned on $(\tilde{v}_1, \dots, \tilde{v}_{j-1})$, the $\ell_2$-difference of block $j$'s subgradient sum satisfies:
$$\|v_j^{(0)} - v_j^{(1)}\|_2 \le \sum_{t \in I_{u^\star} \cap B_j} \|g_t^{(0)} - g_t^{(1)}\|_2 \le 2 k_j G.$$
Since $\zeta_1, \dots, \zeta_K \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma^2 I_d)$ are drawn independently of the past, adaptive Gaussian composition (Denisov et al., NeurIPS 2022; Dong–Roth–Su 2022) implies that the privacy loss distribution of the full transcript $(\tilde{v}_1, \dots, \tilde{v}_K)$ is **dominated by** that of a single Gaussian release with $\ell_2$-sensitivity
$$\Delta_2 := \sqrt{\sum_{j=1}^K (2 k_j G)^2} \le 2 G \sum_{j=1}^K k_j \le 2 k G$$
(and $\Delta_2 \le 2\sqrt{k}\, G$ when $k_j \in \{0, 1\}$ for all $j$). By the standard Gaussian mechanism calibration $\sigma = \frac{\Delta_2 \sqrt{2\ln(1.25/\delta)}}{\varepsilon}$, the mechanism is adaptively $(\varepsilon, \delta)$-DP.

**2. Adaptive Regret Analysis:** By convexity of each $f_t$, for any comparator $u \in \mathcal{K}$ (which may depend adaptively on the entire transcript):
$$\sum_{t=1}^T \left(f_t(x_t) - f_t(u)\right) = \sum_{j=1}^K \sum_{t \in B_j} \left(f_t(x^{(j)}) - f_t(u)\right) \le \sum_{j=1}^K \langle v_j, x^{(j)} - u \rangle.$$
Write $v_j = \tilde{v}_j - \zeta_j$. By the deterministic OGD regret bound on the sequence $(\tilde{v}_1, \dots, \tilde{v}_K)$:
$$\sum_{j=1}^K \langle \tilde{v}_j, x^{(j)} - u \rangle \le \frac{D^2}{2\eta} + \frac{\eta}{2}\sum_{j=1}^K \|\tilde{v}_j\|_2^2.$$
Thus, for the random adaptive comparator $u^\star \in \arg\min_{u \in \mathcal{K}} \sum_{t=1}^T f_t(u)$, writing $u^\star = (u^\star - x^{(1)}) + x^{(1)}$ gives the exact pathwise inequality:
$$R_T \le \frac{D^2}{2\eta} + \frac{\eta}{2}\sum_{j=1}^K \|\tilde{v}_j\|_2^2 - \sum_{j=1}^K \langle \zeta_j, x^{(j)} \rangle + \left\langle \sum_{j=1}^K \zeta_j,\; u^\star - x^{(1)} \right\rangle + \left\langle \sum_{j=1}^K \zeta_j,\; x^{(1)} \right\rangle.$$
Now take expectations term by term:
- **Martingale and initial-point cancellation:** For every $j$, $x^{(j)}$ is $\mathcal{F}_{j-1}$-measurable and $\zeta_j \sim \mathcal{N}(0, \sigma^2 I_d)$ is drawn *after* block $j$, independently of $\mathcal{F}_{j-1}$, so $\mathbb{E}[\langle \zeta_j, x^{(j)} \rangle] = 0$. Likewise, since $x^{(1)}$ is deterministic and $\mathbb{E}[\zeta_j] = 0$, $\mathbb{E}[\langle \sum_{j=1}^K \zeta_j, x^{(1)} \rangle] = 0$.
- **Comparator noise term:** Since $\|u^\star - x^{(1)}\|_2 \le D$, Cauchy–Schwarz and Jensen's inequality yield:
  $$\mathbb{E}\!\left[\left\langle \sum_{j=1}^K \zeta_j,\; u^\star - x^{(1)} \right\rangle\right] \le D\,\mathbb{E}\!\left[\left\|\sum_{j=1}^K \zeta_j\right\|_2\right] \le D\sqrt{\mathbb{E}\!\left[\left\|\sum_{j=1}^K \zeta_j\right\|_2^2\right]} = D\sqrt{K d}\,\sigma.$$
- **Quadratic term:** Since $\zeta_j \perp v_j$ and $\|v_j\|_2 \le B G$, $\mathbb{E}[\|\tilde{v}_j\|_2^2] = \mathbb{E}[\|v_j\|_2^2] + d\sigma^2 \le B^2 G^2 + d\sigma^2$.

Substituting $\eta = \frac{D}{\sqrt{K(B^2 G^2 + d\sigma^2)}}$ gives:
$$\mathbb{E}[R_T] \le D\sqrt{K(B^2 G^2 + d\sigma^2)} + D\sqrt{K d}\,\sigma \le D G \sqrt{K B^2} + 2 D\sqrt{K d}\,\sigma.$$
Checking the three regimes of $B = \min(T, \max(1, \lceil \sqrt{d}\sigma/G \rceil))$:
- **Case 1 ($\sqrt{d}\sigma \le G$):** $B = 1$ and $K = T$, giving $\mathbb{E}[R_T] \le D\sqrt{T(G^2 + G^2)} + D G\sqrt{T} = (\sqrt{2}+1) D G \sqrt{T} < 3 D G \sqrt{T}$.
- **Case 2 ($G < \sqrt{d}\sigma \le G T$):** Here $B \in [\sqrt{d}\sigma/G,\, 2\sqrt{d}\sigma/G]$ and $K = \lceil T/B \rceil \le \frac{2T}{B}$. Substituting into $\mathbb{E}[R_T] \le \sqrt{2}\, D G \sqrt{T B} + 2\sqrt{2}\, D\sqrt{\frac{T d}{B}}\,\sigma$ yields
  $$\mathbb{E}[R_T] \le \sqrt{2}\, D G \sqrt{T \cdot \frac{2\sqrt{d}\sigma}{G}} + 2\sqrt{2}\, D\sqrt{T \cdot \frac{d\sigma^2}{\sqrt{d}\sigma/G}} = (2 + 2\sqrt{2})\, D\sqrt{G T}\, d^{1/4}\sqrt{\sigma} < 5\, D\sqrt{G T}\, d^{1/4}\sqrt{\sigma}.$$
- **Case 3 ($\sqrt{d}\sigma > G T$):** Here $B = T$ and $K = 1$, and by $G$-Lipschitzness on diameter $D$ we have the trivial bound $R_T \le D G T$. Since $\sqrt{d}\sigma/G > T$, we have $D G T \le D G \sqrt{T}\cdot d^{1/4}\sqrt{\sigma/G}$, which is again bounded by $5 D\sqrt{G T}\, d^{1/4}\sqrt{\sigma}$. $\square$

### Corollary 4.1 (Small-$N$ Adaptive DP-OPE via Blocked Noisy Hedge — Necessary Condition on $N$ in Theorem 1)
For event-level $(\varepsilon,\delta)$-DP-OPE with binary/bounded losses $\ell_t \in [0, 1]^N$, running **Blocked Noisy Hedge** on $K = \lceil T/B \rceil$ blocks of length at most $B$—playing $p^{(j)}_i \propto \exp(-\eta \sum_{r=1}^{j-1} \tilde{v}_{r, i})$ throughout block $B_j$, releasing $\tilde{v}_j = v_j + \zeta_j$ with $v_j = \sum_{t \in B_j} \ell_t$ and $\zeta_j \sim \mathcal{N}(0, \sigma^2 I_N)$, with $\sigma := \frac{\sqrt{N \cdot 2\ln(1.25/\delta)}}{\varepsilon}$, $B := \min(T, \max(1, \lceil \sigma \rceil))$, and $\eta := \sqrt{\frac{2\ln N}{K(B^2/4 + \sigma^2)}}$—is adaptively $(\varepsilon, \delta)$-DP and achieves expected regret against **any adaptive adversary**:
$$\mathbb{E}[R_T] \le 4\sqrt{T \ln N} + 6\left(2\ln(1.25/\delta)\right)^{1/4}\frac{N^{1/4}\sqrt{T \ln N}}{\sqrt{\varepsilon}} = O\!\left(\sqrt{T \log N} + \frac{N^{1/4}\sqrt{T \log N}\log^{1/4}(1/\delta)}{\sqrt{\varepsilon}}\right).$$

**Proof (via Gaussian MGF).**
1. **Privacy:** Changing a single round's loss vector $\ell_{t^\star} \in [0, 1]^N$ alters $v_j$ in $\ell_2$-norm by at most $\Delta_2 = \sqrt{N}$. By the same adaptive Gaussian composition argument as Proposition 4 (with $p^{(j)}$ depending only on $(\tilde{v}_1, \dots, \tilde{v}_{j-1})$), $\sigma = \frac{\sqrt{N \cdot 2\ln(1.25/\delta)}}{\varepsilon}$ guarantees adaptive $(\varepsilon, \delta)$-DP.
2. **Exact Potential & Gaussian MGF Bound:** Define the Hedge potential $\Phi_j := -\frac{1}{\eta}\ln \sum_{i=1}^N \exp(-\eta \sum_{r=1}^j \tilde{v}_{r, i})$ with $\Phi_0 = -\frac{\ln N}{\eta}$. For every $i \in [N]$, $\Phi_K \le \sum_{j=1}^K \tilde{v}_{j, i}$, so
   $$\Phi_K - \Phi_0 \le \min_{i \in [N]} \sum_{j=1}^K \tilde{v}_{j, i} + \frac{\ln N}{\eta}.$$
   For each block $j \in \{1, \dots, K\}$, $\Phi_j - \Phi_{j-1} = -\frac{1}{\eta}\ln \sum_{i=1}^N p^{(j)}_i e^{-\eta(v_{j, i} + \zeta_{j, i})}$. Conditioned on the history $\mathcal{F}_{j-1}$ and the realized block loss $v_j$, the fresh Gaussian $\zeta_j \sim \mathcal{N}(0, \sigma^2 I_N)$ is independent of $(p^{(j)}, v_j)$ and satisfies $\mathbb{E}_{\zeta_j}[e^{-\eta \zeta_{j, i}}] = e^{\frac{1}{2}\eta^2 \sigma^2}$ for every $i$. By **Jensen's inequality** applied to the convex function $z \mapsto -\frac{1}{\eta}\ln z$:
   $$\mathbb{E}_{\zeta_j}[\Phi_j - \Phi_{j-1} \mid \mathcal{F}_{j-1}, v_j] \ge -\frac{1}{\eta}\ln\!\left(\sum_{i=1}^N p^{(j)}_i e^{-\eta v_{j, i}} \mathbb{E}_{\zeta_j}[e^{-\eta \zeta_{j, i}}]\right) = -\frac{1}{\eta}\ln\!\left(\sum_{i=1}^N p^{(j)}_i e^{-\eta v_{j, i}}\right) - \frac{\eta \sigma^2}{2}.$$
   Since $v_{j, i} \in [0, B]$ for all $i \in [N]$, Hoeffding's lemma gives $-\frac{1}{\eta}\ln \sum_{i=1}^N p^{(j)}_i e^{-\eta v_{j, i}} \ge \langle p^{(j)}, v_j \rangle - \frac{\eta B^2}{8}$. Summing over $j = 1, \dots, K$ and taking total expectation:
   $$\mathbb{E}\!\left[\sum_{j=1}^K \langle p^{(j)}, v_j \rangle - \min_{i \in [N]} \sum_{j=1}^K \tilde{v}_{j, i}\right] \le \frac{\ln N}{\eta} + \frac{\eta K}{2}\left(\frac{B^2}{4} + \sigma^2\right).$$
3. **Comparator Noise & Block Optimization:** For the random adaptive comparator $i^\star \in \arg\min_{i \in [N]} \sum_{j=1}^K v_{j, i}$,
   $$\min_{i \in [N]} \sum_{j=1}^K \tilde{v}_{j, i} \le \sum_{j=1}^K v_{j, i^\star} + \max_{i \in [N]} \sum_{j=1}^K \zeta_{j, i}.$$
   Because each $\sum_{j=1}^K \zeta_{j, i} \sim \mathcal{N}(0, K\sigma^2)$, the standard Gaussian maximum inequality yields $\mathbb{E}[\max_{i \in [N]} \sum_{j=1}^K \zeta_{j, i}] \le \sigma\sqrt{2 K \ln N}$. Substituting $\eta = \sqrt{\frac{2\ln N}{K(B^2/4 + \sigma^2)}}$ gives:
   $$\mathbb{E}[R_T] \le \sqrt{2 K \ln N \left(\frac{B^2}{4} + \sigma^2\right)} + \sigma\sqrt{2 K \ln N} \le \frac{1}{\sqrt{2}} B \sqrt{K \ln N} + 2\sqrt{2}\, \sigma \sqrt{K \ln N}.$$
   Checking the three regimes of $B = \min(T, \max(1, \lceil \sigma \rceil))$:
   - If $\sigma \le 1$: $B = 1, K = T$, giving $(\frac{1}{\sqrt{2}} + 2\sqrt{2})\sqrt{T\ln N} < 4\sqrt{T\ln N}$.
   - If $1 < \sigma \le T$: $B \in [\sigma, 2\sigma]$ and $K \le \frac{2T}{B}$, giving $\sqrt{T B \ln N} + 4\sigma\sqrt{\frac{T\ln N}{B}} \le (\sqrt{2} + 4)\sqrt{T\sigma\ln N} < 6\sqrt{T\sigma\ln N}$.
   - If $\sigma > T$: $B = T$, and $R_T \le T \le \sqrt{T\sigma} \le 6\sqrt{T\sigma\ln N}$ (for $N \ge 2$).

   Substituting $\sigma = \frac{\sqrt{N \cdot 2\ln(1.25/\delta)}}{\varepsilon}$ completes the proof. $\square$

> **Consequence for the $N$-Condition in Theorem 1:** Corollary 4.1 achieves strictly smaller adaptive regret than $\Omega(\sqrt{T}/\varepsilon)$ whenever $N = o\!\left(\frac{1}{\varepsilon^2 \log^2 N \log(1/\delta)}\right)$. Thus a condition of the form $N = \tilde{\Omega}(1/\varepsilon^2)$ is **necessary** for an $\Omega(\min(T, \sqrt{T}/\varepsilon))$ adaptive lower bound; in particular, no condition $N = o(T/\mathrm{polylog}\,T)$ can suffice uniformly across all $\varepsilon \in [1/\sqrt{T}, 1]$ (for example, at $N = 2$ and $\varepsilon = T^{-1/2}$, Blocked Noisy Hedge achieves $\tilde{O}(T^{3/4}) \ll T$).

---

## 6. Companion Separation: Oblivious vs. Adaptive Regret for Binary Tree + FTRL on $B_2^d(0, 1)$

Why does **Padded Gaussian Binary Tree + FTRL** achieve **additive** privacy cost $\tilde{\Theta}(\sqrt{T} + \min(T, \frac{\sqrt{d}}{\varepsilon}))$ for oblivious online linear optimization (OLO) on $B_2^d(0, 1)$, yet suffer $\tilde{\Omega}(\min(T, \sqrt{T/\varepsilon}))$ against an adaptive adversary even in $d = 1$? Below we record both sides for the **exact same algorithm** (crediting Agarwal & Singh 2017 for the oblivious upper bound and proving an unconditional all-$\eta$ adaptive lower bound in Theorem 5b).

### Proposition 5a (Optimal Additive Rate for Oblivious OLO on $B_2^d(0, 1)$ — via Agarwal & Singh 2017, Thm 3.4)
Let $\mathcal{K} = B_2^d(0, 1)$ ($d \ge 1$) and let $g_1, \dots, g_T \in B_2^d(0, 1)$ be an **oblivious** linear loss sequence. Consider **Padded Gaussian Binary Tree + FTRL** with $\ell_2$-regularizer $R(x) = \frac{1}{2\eta}\|x\|_2^2$ ($\eta = \frac{1}{\sqrt{T}}$): at round $t$, form the binary-tree prefix sum $G_{t-1} + \xi_{t-1}^{\text{tree}}$ using $m_t \le L := \lceil \log_2(T+1) \rceil$ dyadic nodes with i.i.d. node noises $Z_{j, k} \sim \mathcal{N}(0, \sigma_{\text{node}}^2 I_d)$, $\sigma_{\text{node}} := \frac{2\sqrt{L \cdot 2\ln(1.25/\delta)}}{\varepsilon}$; add $(L - m_t)$ independent fresh dummy $\mathcal{N}(0, \sigma_{\text{node}}^2 I_d)$ vectors so the total noise $\xi_{t-1}^{\text{pad}} \sim \mathcal{N}(0, L\sigma_{\text{node}}^2 I_d)$ has a time-invariant marginal law; and play
$$x_t := \arg\min_{x \in B_2^d(0, 1)} \left\{\langle G_{t-1} + \xi_{t-1}^{\text{pad}},\, x \rangle + \frac{1}{2\eta}\|x\|_2^2\right\} = \Pi_{B_2^d(0, 1)}\!\left(-\eta\left(G_{t-1} + \xi_{t-1}^{\text{pad}}\right)\right).$$
Then the algorithm is $(\varepsilon, \delta)$-DP and satisfies:
$$\mathbb{E}[R_T] \le \sqrt{T} + 2\sqrt{d L}\,\sigma_{\text{node}} = O\!\left(\sqrt{T} + \frac{\sqrt{d}\log T \sqrt{\log(1/\delta)}}{\varepsilon}\right).$$
Conversely, for $\varepsilon \in (0, 1]$ and $\delta \le \frac{1}{8T}$, every $(\varepsilon,\delta)$-DP algorithm for oblivious OLO on $B_2^d(0, 1)$ suffers $\mathbb{E}[R_T] = \Omega(\sqrt{T} + \min(T, \frac{\sqrt{d}}{\varepsilon}))$ (with explicit privacy lower bound $\mathbb{E}[R_T] \ge \frac{1}{32}\min(T, \frac{\sqrt{d}}{\varepsilon})$).

**Proof.**
- **Upper bound (Agarwal & Singh, ICML 2017, `arXiv:1701.07953`, Theorem 3.4):** Because each round $t \in [T]$ belongs to at most $L$ dyadic tree nodes and each $g_t \in B_2^d(0, 1)$ has $\ell_2$-sensitivity $2$, the binary tree is $(\varepsilon,\delta)$-DP, and adding fresh independent padding is a post-processing. Because the adversary is oblivious and $\xi_{t-1}^{\text{pad}}$ has the common marginal law $\mathcal{D} = \mathcal{N}(0, L\sigma_{\text{node}}^2 I_d)$ for all $t$, linearity of expectation equates the expected loss to single-perturbation FTRL with one draw $Z \sim \mathcal{D}$. Directly applying Agarwal & Singh (2017, Theorem 3.4) with $R(x) = \frac{1}{2\eta}\|x\|_2^2$ ($\eta = 1/\sqrt{T}$, diameter $\le 2$, $\|g_t\|_2 \le 1$) gives:
  $$\mathbb{E}[R_T] \le \frac{1}{2\eta} + \frac{\eta T}{2} + \mathbb{E}_{Z \sim \mathcal{D}}\!\left[\max_{x \in \mathcal{K}} \langle Z, x \rangle - \min_{x \in \mathcal{K}} \langle Z, x \rangle\right] = \sqrt{T} + 2\mathbb{E}[\|Z\|_2] \le \sqrt{T} + 2\sqrt{d L}\,\sigma_{\text{node}}.$$
- **Matching lower bound (self-contained i.i.d. $\mathrm{Beta}(2,2)$ Stein fingerprinting):** The $\Omega(\sqrt{T})$ term is the classical non-private lower bound. For the privacy term, set $s := \min\!\left(\frac{1}{2}, \frac{\sqrt{d}}{2\varepsilon T}\right) \in (0, \frac{1}{2}]$, draw $u_1, \dots, u_d \stackrel{\text{i.i.d.}}{\sim} \pi_2$ on $[-1, 1]$ (symmetric $\mathrm{Beta}(2, 2)$ with density $\frac{3}{4}(1 - u^2)$), and conditioned on $u$ draw $y_{t, j} \in \{-1, +1\}$ independently across $t \in [T]$ and $j \in [d]$ with mean $\mathbb{E}[y_{t, j} \mid u] = s u_j$. Feed the oblivious (i.i.d. given $u$) losses $g_t := -v_t$ where $v_{t, j} := y_{t, j}/\sqrt{d}$ (so $v_t \in B_2^d(0, 1)$ with conditional mean $\mu := \frac{s}{\sqrt{d}} u$). Let $\bar{x} := \frac{1}{T}\sum_{t=1}^T x_t \in B_2^d(0, 1)$, which is $(\varepsilon, \delta)$-DP by post-processing. Conditioned on $u$, $x_t$ is independent of $v_t$, and by Jensen's inequality $\mathbb{E}[\min_{x \in \mathcal{K}} \sum_{t=1}^T \langle -v_t, x \rangle \mid u] = -\mathbb{E}[\|\sum_{t=1}^T v_t\|_2 \mid u] \le -T\|\mu\|_2$, so
  $$\mathbb{E}[R_T] \ge T\left(\mathbb{E}[\|\mu\|_2] - \mathbb{E}[\langle \mu, \bar{x} \rangle]\right).$$
  First, by Cauchy–Schwarz ($\|u\|_2 \ge \|u\|_1/\sqrt{d}$),
  $$\mathbb{E}[\|\mu\|_2] = \frac{s}{\sqrt{d}}\,\mathbb{E}[\|u\|_2] \ge \frac{s}{d}\sum_{j=1}^d \mathbb{E}[|u_j|] = s \cdot 2\int_0^1 \frac{3}{4} u(1 - u^2)\,du = \frac{3s}{8}.$$
  Second, applying the $\mathrm{Beta}(2, 2)$ integration-by-parts identity from Lemma 1.1 ($\alpha = 2$, $p_j = \frac{1+s u_j}{2}$, $\frac{d}{du_j}\ln \Pr_{u_j}[y_{t,j}] = \frac{s(y_{t,j} - s u_j)}{1 - s^2 u_j^2}$) coordinate-wise to $\bar{x}_j(y)$, multiplying by $\frac{s}{\sqrt{d}}$, and summing over $j \in [d]$ yields:
  $$\mathbb{E}[\langle \mu, \bar{x} \rangle] = \sum_{t=1}^T \mathbb{E}[S_t], \qquad S_t := \frac{s^2}{\sqrt{d}} \sum_{j=1}^d \bar{x}_j(y)\, w_j\, (y_{t, j} - s u_j), \qquad w_j := \frac{1 - u_j^2}{4(1 - s^2 u_j^2)} \in \left[0,\, \frac{1}{4}\right].$$
  For each $t \in [T]$, let $y^{(-t)}$ replace row $y_t$ by an independent fresh draw $y'_t$, and set $S'_t := \frac{s^2}{\sqrt{d}}\sum_{j=1}^d \bar{x}_j(y^{(-t)}) w_j (y_{t, j} - s u_j)$. As in Theorem 1 Step 3, averaging $(\varepsilon, \delta)$-indistinguishability over $(u, y_{-t}, y_t, y'_t)$ makes $S_t$ and $S'_t$ unconditionally $(\varepsilon, \delta)$-indistinguishable. Since $\bar{x}(y^{(-t)}) \perp y_t \mid u$, $\|\bar{x}\|_2 \le 1$, $w_j \le \frac{1}{4}$, and $|y_{t, j} - s u_j| \le 2$, we have $\mathbb{E}[S'_t] = 0$,
  $$\mathbb{E}[(S'_t)^2] = \frac{s^4}{d}\,\mathbb{E}\!\left[\sum_{j=1}^d \bar{x}_j(y^{(-t)})^2 w_j^2 (1 - s^2 u_j^2)\right] \le \frac{s^4}{16 d}, \qquad |S_t|, |S'_t| \le \frac{s^2}{\sqrt{d}} \|\bar{x}\|_2 \cdot \frac{1}{4} \cdot 2\sqrt{d} = \frac{s^2}{2}.$$
  Applying Lemma 1.3 unconditionally gives $\mathbb{E}[S_t] \le 2\varepsilon \cdot \frac{s^2}{4\sqrt{d}} + 2\delta \cdot \frac{s^2}{2} = s^2(\frac{\varepsilon}{2\sqrt{d}} + \delta)$. Summing over $t \in [T]$ and using $s \le \frac{\sqrt{d}}{2\varepsilon T}$, $s \le \frac{1}{2}$, and $\delta \le \frac{1}{8T}$:
  $$\mathbb{E}[R_T] \ge T s\left(\frac{3}{8} - \frac{s T \varepsilon}{2\sqrt{d}} - s T \delta\right) \ge T s\left(\frac{3}{8} - \frac{1}{4} - \frac{1}{16}\right) = \frac{T s}{16} = \frac{1}{32}\min\!\left(T,\; \frac{\sqrt{d}}{\varepsilon}\right). \quad \square$$

> **Remark (Padded Gaussian Binary Tree + FTPL):** The same $O(\sqrt{T} + \frac{\sqrt{d}\log T\sqrt{\log(1/\delta)}}{\varepsilon})$ oblivious upper bound holds for Padded Gaussian Binary Tree + FTPL ($x_t = -\frac{G_{t-1} + \xi_{t-1}}{\|G_{t-1} + \xi_{t-1}\|_2}$ with $\xi_{t-1} \sim \mathcal{N}(0, (\sigma_0^2 + L\sigma_{\text{node}}^2) I_d)$) via the potential $\Phi(G) = \mathbb{E}_Z[\|G+Z\|_2]$ of **Abernethy, Lee, Sinha & Tewari (COLT 2014)**: for $d \ge 2$, Anderson's unimodality theorem and $\mathbb{E}[\|Z\|_2^{-1}] = \frac{\Gamma((d-1)/2)}{\sqrt{2}\,\sigma\,\Gamma(d/2)} \le \frac{2}{\sqrt{d}\,\sigma}$ yield $\nabla^2 \Phi(G) \preceq \frac{2}{\sqrt{d}\,\sigma} I_d$, so $\mathbb{E}[R_T] \le \sqrt{d}\,\sigma + \frac{T}{\sqrt{d}\,\sigma}$; for $d = 1$, embedding $g_t \mapsto (g_t, 0) \in B_2^2(0, 1)$ reduces $d = 1$ directly to the $d = 2$ bound with $\mathbb{E}[\|Z\|_2^{-1}] = \sqrt{\pi/2}/\sigma$.

### Theorem 5b (All-$\eta$ Adaptive Level-1 Dyadic Attack on Binary Tree + FTRL)
Against an **adaptive** adversary in dimension $d = 1$ ($\mathcal{K} = [-1, 1]$), for any $T \ge 16$, any node noise scale $\sigma_{\text{node}} > 0$, and **every** fixed learning rate $\eta > 0$:
1. **Standard (Unpadded) Binary Tree + FTRL** ($x_t = \Pi_{[-1, 1]}(-\eta(G_{t-1} + \xi_{t-1}^{\text{tree}}))$) suffers expected adaptive regret
   $$\sup_{\mathcal{B}} \mathbb{E}[R_T] \ge \min\!\left(0.018\, T,\;\; 0.047 \sqrt{T \sigma_{\text{node}}}\right) = \Omega\!\left(\min\!\left(T,\; \frac{\sqrt{T}(\log T \log(1/\delta))^{1/4}}{\sqrt{\varepsilon}}\right)\right).$$
2. **Padded Binary Tree + FTRL** (Proposition 5a, with $L = \lceil \log_2(T+1) \rceil$ nodes per prefix) suffers expected adaptive regret
   $$\sup_{\mathcal{B}} \mathbb{E}[R_T] \ge \min\!\left(\frac{0.0036}{L}\, T,\;\; \frac{0.021}{\sqrt{L}} \sqrt{T \sigma_{\text{node}}}\right) = \Omega\!\left(\min\!\left(\frac{T}{\log T},\; \frac{\sqrt{T}\log^{1/4}(1/\delta)}{\sqrt{\varepsilon}\log^{1/4} T}\right)\right) = \tilde{\Omega}\!\left(\min\!\left(T,\; \sqrt{\frac{T}{\varepsilon}}\right)\right).$$

**Proof.** Fix any $\eta > 0$ and compare two adaptive adversaries $\mathcal{B}_{\text{const}}$ and $\mathcal{B}_{\text{dyad}}$ choosing $g_t \in \{-1, 0, +1\}$.

**1. Constant Adversary ($\mathcal{B}_{\text{const}}$):** Play $g_t = 1$ for all $t \in [T]$, so $G_{t-1} = t - 1$. Against comparator $u = -1$, $R_T \ge \sum_{t=1}^T (1 + x_t)$, where $1 + x_t \ge 0$ for every $t$. Let $T_0 := \min(T, \lfloor \frac{1}{2\eta} \rfloor + 1)$. For every $1 \le t \le T_0$, we have $\eta(t - 1) \le \frac{1}{2}$. Because the total noise $\xi_{t-1}$ (whether unpadded or padded) is centered Gaussian (or $0$ at $t=1$), $\Pr[\xi_{t-1} \le 0] \ge \frac{1}{2}$, and on the event $\{\xi_{t-1} \le 0\}$ we have $-\eta(t - 1 + \xi_{t-1}) \ge -\frac{1}{2}$ and hence $1 + x_t \ge \frac{1}{2}$. Therefore, for every $\eta > 0$:
$$\mathbb{E}_{\mathcal{B}_{\text{const}}}[R_T] \ge \sum_{t=1}^{T_0} \frac{1}{2}\Pr[\xi_{t-1} \le 0] \ge \frac{T_0}{4} \ge \frac{1}{8}\min\!\left(T,\; \frac{1}{\eta}\right). \tag{5}$$
(Indeed, if $\frac{1}{2\eta} < 1$, then $T_0 = 1$ and at $t = 1$ we have $x_1 = 0$ with $1 + x_1 = 1 \ge \frac{1}{4} > \frac{1}{8\eta}$ when $\eta > \frac{1}{2}$; if $\frac{1}{2\eta} \ge 1$, then $\lfloor \frac{1}{2\eta} \rfloor + 1 > \frac{1}{2\eta}$.)

**2. Level-1 Dyadic Persistence Adversary ($\mathcal{B}_{\text{dyad}}$):** Partition $[T]$ into $M := \lfloor T/4 \rfloor$ blocks of length $4$: for each $m = 0, 1, \dots, M - 1$, the rounds in block $m$ are $4m+1, 4m+2, 4m+3, 4m+4$. The adversary sets $g_{4m+1} = g_{4m+2} = g_{4m+3} = 0$ (and $g_t = 0$ on any leftover rounds $t > 4M$), observes $x_{4m+3}$, and sets
$$g_{4m+4} := \operatorname{sign}(x_{4m+3}) \in \{-1, +1\}$$
with the tie-breaking rule $\operatorname{sign}(0) := +1$ (an event of probability $0$, as verified below).

In the standard binary tree, each dyadic interval $I_{j, k} = (k\cdot 2^j,\, (k+1)\cdot 2^j]$ has an independent noise $Z_{j, k} \sim \mathcal{N}(0, \sigma_{\text{node}}^2)$, and $\xi_n^{\text{tree}}$ sums the minimal dyadic partition of $[1, n]$. For **every** integer $m \ge 0$ (both odd and even):
- $[1, 4m]$ decomposes into nodes of level $j \ge 2$; let $\xi_{4m}^{\text{tree}}$ be their sum.
- $[1, 4m+2] = [1, 4m] \cup I_{1, 2m}$ where $I_{1, 2m} = \{4m+1, 4m+2\}$, so $\xi_{4m+2}^{\text{tree}} = \xi_{4m}^{\text{tree}} + Z_{1, 2m}$.
- $[1, 4m+3] = [1, 4m] \cup I_{1, 2m} \cup I_{0, 4m+2}$ where $I_{0, 4m+2} = \{4m+3\}$, so $\xi_{4m+3}^{\text{tree}} = \xi_{4m}^{\text{tree}} + Z_{1, 2m} + Z_{0, 4m+2}$.

Let $\mathcal{H}_m$ be the $\sigma$-algebra generated by all tree nodes contained in $[1, 4m]$ and all dummy padding noises used prior to round $4m+3$. Because every earlier nonzero gradient $g_{4r+4}$ ($r < m$) depends only on $x_{4r+3}$ (which uses only tree nodes in $[1, 4r+2] \subseteq [1, 4m]$ and earlier padding), and $g_{4m+1} = g_{4m+2} = g_{4m+3} = 0$, the quantity $Y_m := G_{4m+2} + \xi_{4m}^{\text{tree}} = G_{4m+3} + \xi_{4m}^{\text{tree}}$ is **$\mathcal{H}_m$-measurable**. Neither $I_{1, 2m}$ nor $I_{0, 4m+2}$ is contained in $[1, 4m]$, so $Z_{1, 2m}$ and $Z_{0, 4m+2}$ are independent $\mathcal{N}(0, \sigma_{\text{node}}^2)$ variables jointly independent of $\mathcal{H}_m$.

Set $S_m := Y_m + Z_{1, 2m}$. Both algorithms (unpadded and padded) have the unified representation:
$$x_{4m+3} = \Pi_{[-1, 1]}\!\left(-\eta(S_m + W_1)\right), \qquad x_{4m+4} = \Pi_{[-1, 1]}\!\left(-\eta(S_m + W_2)\right),$$
where $W_1 \sim \mathcal{N}(0, v_1 \sigma_{\text{node}}^2)$ and $W_2 \sim \mathcal{N}(0, v_2 \sigma_{\text{node}}^2)$ are independent of each other and of $(Y_m, Z_{1, 2m})$, with:
- **Unpadded tree:** $v_1 = 0$ ($W_1 \equiv 0$) and $v_2 = 1$ ($W_2 = Z_{0, 4m+2}$);
- **Padded tree:** $v_1 = L - m_{4m+2} \in [0, L-1]$ and $v_2 = 1 + (L - m_{4m+3}) = L - m_{4m+2} \in [1, L]$ (since $m_{4m+3} = m_{4m+2} + 1$).

Notice that since $S_m + W_1$ has a continuous Gaussian component $Z_{1, 2m}$, $\Pr[x_{4m+3} = 0] = \Pr[S_m + W_1 = 0] = 0$, and almost surely $g_{4m+4} = \operatorname{sign}(x_{4m+3}) = -\operatorname{sign}(S_m + W_1)$. Conditioned on $S_m$, $W_1$ and $W_2$ are independent, so:
$$\mathbb{E}[g_{4m+4} x_{4m+4} \mid S_m] = \mathbb{E}\!\left[-\operatorname{sign}(S_m + W_1) \;\middle|\; S_m\right] \cdot \mathbb{E}\!\left[\Pi_{[-1, 1]}\!\left(-\eta(S_m + W_2)\right) \;\middle|\; S_m\right].$$
By symmetry of $W_1, W_2$ and oddness of $\operatorname{sign}(\cdot)$ and $\Pi_{[-1, 1]}(\cdot)$, both factors have the exact sign $-\operatorname{sign}(S_m)$, so their signs multiply to $+1$:
$$\mathbb{E}[g_{4m+4} x_{4m+4} \mid S_m] = \psi_{v_1}\!\left(\frac{|S_m|}{\sigma_{\text{node}}}\right) \cdot h_{v_2}\!\left(\eta |S_m|\right) \ge 0,$$
where $\psi_0(z) := 1$, $\psi_v(z) := 2\Phi(z/\sqrt{v}) - 1$ for $v > 0$, and $h_v(a) := \mathbb{E}_{N \sim \mathcal{N}(0, 1)}[\Pi_{[-1, 1]}(a + \eta\sigma_{\text{node}}\sqrt{v}\, N)]$. Since both $\psi_{v_1}$ and $h_{v_2}$ are non-negative and non-decreasing in $|S_m|$, restricting to the event $\{|S_m| \ge \sigma_{\text{node}}\}$ yields:
$$\mathbb{E}[g_{4m+4} x_{4m+4}] \ge \Pr[|S_m| \ge \sigma_{\text{node}}] \cdot \psi_{v_1}(1) \cdot h_{v_2}(\eta\sigma_{\text{node}}).$$
We lower-bound each of the three factors uniformly over **all** $Y_m \in \mathbb{R}$ and **all** $\eta > 0$:
- **Factor 1 (Anti-concentration of $S_m$):** Conditioned on $Y_m = y$, $S_m = y + Z_{1, 2m} \sim \mathcal{N}(y, \sigma_{\text{node}}^2)$. Since $\frac{d}{dy}\int_{-\sigma}^{\sigma} \frac{1}{\sigma}\phi((x-y)/\sigma)\,dx = \frac{1}{\sigma}\!\left(\phi(-1 - y/\sigma) - \phi(1 - y/\sigma)\right)$ has the sign of $-y$, the mass in $[-\sigma_{\text{node}}, \sigma_{\text{node}}]$ is maximized at $y = 0$. Hence, for every $y \in \mathbb{R}$,
  $$\Pr[|S_m| \ge \sigma_{\text{node}} \mid Y_m = y] \ge \Pr[|N| \ge 1] > 0.317.$$
- **Factor 2 ($\psi_{v_1}(1)$):** For the unpadded tree, $\psi_0(1) = 1$. For the padded tree ($v_1 \le L$), using $2\Phi(t) - 1 = 2\int_0^t \phi(u)\,du \ge 2\phi(1)\,t > 0.48\, t$ for $t \in (0, 1]$, we have $\psi_{v_1}(1) \ge \frac{0.48}{\sqrt{L}}$.
- **Factor 3 ($h_{v_2}(\eta\sigma_{\text{node}})$):** Write $c := \eta\sigma_{\text{node}} > 0$ and $U := 1 + \sqrt{v_2}\, N$, so $h_{v_2}(c) = \mathbb{E}[\Pi_{[-1, 1]}(c U)]$. Pairing $+u$ with $-u$ for $u > 0$:
  $$h_{v_2}(c) = \int_0^\infty \min(1, c u)\,\frac{\phi((u - 1)/\sqrt{v_2}) - \phi((u + 1)/\sqrt{v_2})}{\sqrt{v_2}}\,du.$$
  For every $u > 0$, $\phi((u-1)/\sqrt{v_2}) > \phi((u+1)/\sqrt{v_2})$, and $\min(1, c u) \ge \min(1, c)\min(1, u)$, whence $h_{v_2}(c) \ge \min(1, c)\, h_{v_2}(1)$. Restricting the integral for $h_{v_2}(1)$ to $u \ge \frac{1}{2}$ (where $\min(1, u) \ge \frac{1}{2}$) gives:
  $$h_{v_2}(1) \ge \frac{1}{2}\!\left(\Phi\!\left(\frac{1}{2\sqrt{v_2}}\right) + \Phi\!\left(\frac{3}{2\sqrt{v_2}}\right) - 1\right).$$
  - For $v_2 = 1$ (unpadded): $h_1(1) \ge \frac{1}{2}(\Phi(0.5) + \Phi(1.5) - 1) > \frac{1}{2}(0.691 + 0.933 - 1) = 0.312 > 0.31$ (in fact $h_1(1) \approx 0.6095$).
  - For $v_2 \le L$ (padded): $\Phi(a) + \Phi(3a) - 1 \ge 2\Phi(a) - 1 \ge 2\phi(1)\,a$ for $a = \frac{1}{2\sqrt{v_2}} \le \frac{1}{2}$, so $h_{v_2}(1) \ge \frac{\phi(1)}{2\sqrt{v_2}} > \frac{0.12}{\sqrt{L}}$.

Finally, for **any** sequence $g_1, \dots, g_T$, the regret on $[-1, 1]$ satisfies the exact identity
$$R_T = \sum_{t=1}^T g_t x_t - \min_{u \in [-1, 1]} u G_T = \sum_{t=1}^T g_t x_t + |G_T| \ge \sum_{t=1}^T g_t x_t.$$
Summing over $m = 0, \dots, M - 1$ (noting $M = \lfloor T/4 \rfloor \ge \frac{T}{5}$ for $T \ge 16$):
- **Unpadded:** $\mathbb{E}_{\mathcal{B}_{\text{dyad}}}[R_T] \ge (0.317)(1)(0.31) M \min(1, \eta\sigma_{\text{node}}) > 0.09 M \min(1, \eta\sigma_{\text{node}}) \ge 0.018\, T \min(1, \eta\sigma_{\text{node}})$.
- **Padded:** $\mathbb{E}_{\mathcal{B}_{\text{dyad}}}[R_T] \ge (0.317)\frac{0.48}{\sqrt{L}}\frac{0.12}{\sqrt{L}} M \min(1, \eta\sigma_{\text{node}}) > \frac{0.018}{L} M \min(1, \eta\sigma_{\text{node}}) \ge \frac{0.0036}{L}\, T \min(1, \eta\sigma_{\text{node}})$.

**3. Combining $\mathcal{B}_{\text{const}}$ and $\mathcal{B}_{\text{dyad}}$ for all $\eta > 0$:** Write $\mathbb{E}_{\mathcal{B}_{\text{dyad}}}[R_T] \ge \gamma\, T \min(1, \eta\sigma_{\text{node}})$ (with $\gamma = 0.018$ unpadded, $\gamma = \frac{0.0036}{L}$ padded). Combining with (5):
- If $\eta \le \frac{1}{T}$: $\mathbb{E}_{\mathcal{B}_{\text{const}}}[R_T] \ge \frac{1}{8} T \ge \gamma T$.
- If $\eta \ge \frac{1}{\sigma_{\text{node}}}$: $\mathbb{E}_{\mathcal{B}_{\text{dyad}}}[R_T] \ge \gamma T$.
- If $\frac{1}{T} < \eta < \frac{1}{\sigma_{\text{node}}}$: $\max(\frac{1}{8\eta},\, \gamma T \eta \sigma_{\text{node}}) \ge \sqrt{\frac{\gamma}{8}\, T \sigma_{\text{node}}}$.

Evaluating $\sqrt{\frac{0.018}{8}} = 0.0474\dots > 0.047$ (unpadded) and $\sqrt{\frac{0.0036}{8 L}} = \frac{0.0212\dots}{\sqrt{L}} > \frac{0.021}{\sqrt{L}}$ (padded) completes the proof for every $\eta > 0$. $\square$

---

## 7. Remaining Open Questions (Honest Boundaries)

1. **Oblivious DP-OPE & Non-Smooth DP-OCO ($T^{1/3}/\varepsilon^{2/3}$ vs. $1/\varepsilon$):** Against an *oblivious* adversary, AKLT24 (`arXiv:2406.03620`) achieves $\tilde{O}(\sqrt{T\log N} + T^{1/3}\log N/\varepsilon^{2/3})$ for DP-OPE, and combining AKLT24 with KMS+21 (`arXiv:2103.00039`, Thm 5.1; cf. Proposition 4) gives $\tilde{O}(\sqrt{T} + \min(\sqrt{d} T^{1/3}/\varepsilon^{2/3},\, d^{1/4}\sqrt{T}/\sqrt{\varepsilon}))$ for oblivious non-smooth DP-OCO. Whether an unconditional lower bound of $\tilde{\Omega}(T^{1/3}/\varepsilon^{2/3})$ holds for **all** oblivious $(\varepsilon,\delta)$-DP algorithms (removing AKLT24's low-switching restriction)—or whether a non-lazy oblivious algorithm can achieve additive $\tilde{O}(\sqrt{T\log N} + \log N/\varepsilon)$—remains open.
2. **Improper Adaptive Agnostic Littlestone Classification:** Against adaptive adversaries, Li, Wang & Ye (`arXiv:2510.00574`, Thm 1.2) achieve improper agnostic regret $\tilde{O}(d_L \sqrt{T}/\varepsilon) + \tilde{O}_{d_L}(T^{1/3}/\varepsilon^{2/3})$. Our Theorem 2 establishes a matching $\Omega(\min(T, d_L\sqrt{T}/\varepsilon))$ lower bound for **proper** learners, but for **improper** learners (which can boost via majority vote on the hypercube class), proving an $\Omega(\min(T, \sqrt{d_L T}/\varepsilon))$ or $\Omega(\min(T, d_L\sqrt{T}/\varepsilon))$ lower bound on a boosting-immune Littlestone class remains open.
3. **Polynomial-$d_L$ Dependence for Oblivious Agnostic Littlestone Classes:** Li, Wang & Ye (`arXiv:2510.00574`, Thm 1.2) already attain $O(\sqrt{d_L T\log T}) + \tilde{O}_{d_L}(T^{1/3}/\varepsilon^{2/3})$ in $T$ and $\varepsilon$ against oblivious adversaries, but the lower-order factor depends on dual Littlestone dimensions rather than $\mathrm{poly}(d_L)$. Determining whether this factor can be reduced to $\mathrm{poly}(d_L)$ (and whether the $T^{1/3}/\varepsilon^{2/3}$ term can be improved) remains open.
4. **Adaptive $k$-Contribution User-Level DP-OPE:** Closing the $\sqrt{k}$ gap between Corollary 1.1's $\Omega(\min(T, \frac{\sqrt{kT}\log(N/T)}{\varepsilon}))$ lower bound and MWU + group privacy's $O(\sqrt{T\log N} + \frac{k\sqrt{T\log(1/\delta)}\log N}{\varepsilon})$ upper bound remains open.
