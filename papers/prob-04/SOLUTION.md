# Open Problem #4: Tight Sample Complexity of $(\varepsilon,\delta)$-DP PAC Learning

**Verdict:** `NEW BARRIER / CONDITIONAL RESULT` *(Revised)*

---

## 1. Problem Formulation and State of the Art (Dec 2026)

Let $\mathcal{C} \subseteq \{0, 1\}^{\mathcal{X}}$ be a **total** binary concept class with VC dimension $d_{\mathrm{VC}} = \mathrm{VC}(\mathcal{C})$ and Littlestone dimension $d_L = \mathrm{LD}(\mathcal{C})$. Let $n_{\mathrm{DP}}(\mathcal{C}; \alpha, \beta, \varepsilon, \delta)$ denote the minimax sample complexity of (possibly improper) realizable $(\alpha, \beta)$-PAC learning of $\mathcal{C}$ under $(\varepsilon, \delta)$-differential privacy.

Open Problem #4 (framed around Nissim–Stemmer–Tsfadia, COLT 2026, *"Does Differential Privacy Make PAC Learning Much Harder?"*) centers on two quantitative questions for total binary classes:
1. **Worst-case $d_L$-dependence (now settled):** Pin down the worst-case $(\varepsilon, \delta)$-DP PAC sample complexity as a function of $d_L$. Combining **Moran–Yan (`arXiv:2610.23160`, Oct 2026)**'s general $O(d_L \log d_L)$ upper bound with **Stemmer–Tsfadia (`arXiv:2611.39890`, Nov/Dec 2026, Theorem 1.1)**'s matching $\Omega(d_L \log d_L)$ lower bound at $d_{\mathrm{VC}} \le 2$ (for $\delta \approx n^{-1.1}$), the worst-case $d_L$-dependence is now **settled at $\Theta(d_L \log d_L)$**, even for classes of VC dimension at most $2$.
2. **Large-gap constant-VC total classes (NST COLT 2026, Open Question 2 — still open):** Does there exist a sequence of finite **total** binary concept classes $\mathcal{C}_k$ with $d_{\mathrm{VC}}(\mathcal{C}_k) = O(1)$ (starting at $d_{\mathrm{VC}} = 2$) whose $(\varepsilon, \delta)$-DP PAC sample complexity grows as $\Omega(\log |\mathcal{C}_k|)$?

### Literature Baseline (Through December 2026)

| Regime | Upper Bound | Lower Bound | Key References |
| :--- | :--- | :--- | :--- |
| General total $\mathcal{C}$ (in $d_L$) | $2^{2^{O(d_L)}} \to \tilde{O}(d_L^6) \to \tilde{O}(d_L^5) \to O(d_L \log d_L)$ | $\Omega(d_L \log d_L)$ (even at $d_{\mathrm{VC}} \le 2$, $\delta \approx n^{-1.1}$) | **Settled at $\Theta(d_L \log d_L)$:** BLM'20; GGKM'21; Lyu (STOC'26, `arXiv:2510.00076`); Moran–Yan (`arXiv:2610.23160`); Stemmer–Tsfadia (`arXiv:2611.39890`, Thm 1.1) |
| Finite total $\mathcal{C}$ (in $\|\mathcal{C}\|$) | $O\!\left(\frac{\log |\mathcal{C}| + \log(1/\beta)}{\alpha\varepsilon}\right)$ (pure $\varepsilon$-DP) | $\Omega(\log^* d_L)$ | KLNRS'08; ALMM'19 |
| Total classes with $d_{\mathrm{VC}} = 1$ | $\tilde{O}_{\alpha,\beta,\varepsilon,\delta}(\log^* d_L)$ | $\Omega(\log^* d_L)$ | **Settled:** Yan (`arXiv:2505.06581`); ALMM'19 |
| Total classes with $d_{\mathrm{VC}} = 2$ (in $\|\mathcal{C}\|$) | $O(\min(d_L \log d_L, \log |\mathcal{C}|))$ | $\Omega(\log\log\log |\mathcal{C}|)$ (and $\Omega(d_L \log d_L)$ in $d_L$) | Moran–Yan (`arXiv:2610.23160`); Stemmer–Tsfadia (`arXiv:2611.39890`, Thms 1.1 & 1.2) |
| Subspaces of dim $\le d$ over $\mathbb{F}_p^D$ | $O\!\left(\frac{d \log(1/\delta + 1/(\alpha\varepsilon)) + \log(1/\beta)}{\alpha\varepsilon}\right)$ ($\varepsilon \le 1$, proper, zero $D$-dependence) | $\Omega\!\left(\frac{d \min\{\log p,\, \log(\varepsilon/\delta)\}}{\alpha\varepsilon}\right)$ | Kaplan et al.'25 ($O(d^2)$); Moran–Yan (`arXiv:2610.23160`, Thm 3); Dharangutte–Sanyal (`arXiv:2610.41980`); **Theorem 3** extends to all rank-$\le d$ matroid flats & $k$-unions |
| Contradiction / conflict graphs | Fractional / cover characterizations for pure & approximate DP | — | Beimel–Nissim–Stemmer'13; Alon–Moran–Schefler–Yehudayoff (COLT'24, `arXiv:2304.03996`) |

**Exact Remaining Frontier:**
- As a function of $d_L$ alone, worst-case minimax complexity is settled at $\Theta(d_L \log d_L)$, and this worst case is already witnessed at $d_{\mathrm{VC}} \le 2$ (Stemmer–Tsfadia, Theorem 1.1). In particular, removing the $\log d_L$ factor in general is impossible.
- The **remaining exponential gap** for Open Question 2 (NST'26) is in terms of **$\log |\mathcal{C}|$** at bounded VC dimension (starting at $d_{\mathrm{VC}} = 2$):
  $$\Omega(\log\log\log |\mathcal{C}|) \quad \text{vs.} \quad O(\log |\mathcal{C}|),$$
  together with characterizing which structured classes (beyond subspaces and matroid flats) beat the worst-case $\Theta(d_L \log d_L)$ bound.

---

## 2. Main Contributions

This note makes one primary novel contribution on the lower-bound / packing side (**Theorems 1a–1b & Corollary 1**), followed by a clean, self-contained extension of **Moran–Yan (`arXiv:2610.23160`, Theorems 2–3)** on the upper-bound side (**Theorems 2–3**).

| Component | Contribution & Scope | Attribution / Novelty |
| :--- | :--- | :--- |
| **Theorem 1a & 1b** *(Primary contribution)* | **Universal Distributional Packing Theorem:** For *every* total binary class $\mathcal{C}$ with $d_{\mathrm{VC}}(\mathcal{C}) = v \ge 1$ and every $\gamma \in (0, 1]$, any family of pairs $(D_1, c_1), \dots, (D_M, c_M)$ (with *arbitrary, distinct* distributions $D_i$ on $\mathcal{X}$) satisfying pairwise disagreement overlap $\Delta(D_i, c_i; D_j, c_j) \ge \gamma$ has cardinality $M \le 2 K^T = \exp\!\left(O\!\left(\frac{v}{\gamma}\log\frac{e}{\gamma}\right)\right)$, **independent of $|\mathcal{X}|$, $|\mathcal{C}|$, and $d_L(\mathcal{C})$**. **Theorem 1b** gives a matching $2^{\frac{v}{32\gamma}}$ construction (tight up to $\log(e/\gamma)$ in the exponent). | **Novel.** Extends Haussler's fixed-distribution packing lemma to arbitrary per-concept distributions without merging measures or paying $|\mathcal{X}|, |\mathcal{C}|$, or $d_L$. |
| **Corollary 1** *(Scoped barrier)* | **Unique-Decoding / Integral Packing Barrier:** Using the sharp conflict implication $\alpha\text{-conflict} \Rightarrow \Delta > \alpha$ (**Lemma 1**), any black-box reduction from an estimation/packing problem in $(\mathcal{M}, \rho)$ with a hypothesis decoder $\Phi : \{0, 1\}^{\mathcal{X}} \to \mathcal{M}$ recovering $p \in \mathcal{P}$ within radius $r$ satisfies $\mathcal{M}(\mathcal{P}, 2r) \le \exp\!\left(O\!\left(\frac{v}{\alpha}\log\frac{e}{\alpha}\right)\right)$. Explicitly contrasted with **fractional/measure packings** (e.g., lines over $\mathbb{F}_p^2$), which bypass this barrier even at $d_{\mathrm{VC}} = 2$. | **Novel, narrowly scoped** to integral packings / unique decoding (complementary to the fractional clique framework of Alon–Moran–Schefler–Yehudayoff, COLT 2024). |
| **Theorems 2 & 3** *(Extension of Moran–Yan)* | **One-Sided Rank-Penalized Structural Exponential Mechanism:** Adapts the structural exponential mechanism of **Moran–Yan (`arXiv:2610.23160`, Theorem 2)** to one-sided error stability with explicit substitution-DP constants for all $\varepsilon > 0, \delta \in (0, 1)$, yielding proper DP PAC learners with zero ambient-dimension dependence for **all flats of rank $\le d$ in an arbitrary-rank matroid** (covering linear subspaces of dim $\le d$ and affine subspaces of dim $\le d$ via rank $\le d+1$) and **all unions of $k$ matroid flats of rank $\le d$** (where positives-only scoring fails and both one-sided error stability and a direct growth-function uniform convergence argument are required). | **Extension of Moran–Yan (`arXiv:2610.23160`)**: attributes the core mechanism and subspace result to Moran–Yan; contributes one-sided stability, arbitrary-$\varepsilon$ substitution constants, general rank-capped matroid flats, and $k$-unions. |

---

## 3. Primary Contribution: Universal Distributional Packing Theorem

### Setup: $\alpha$-Conflict Graph $G_\alpha(\mathcal{C})$ and $\gamma$-Overlap Graph $H_\gamma(\mathcal{C})$

For a concept class $\mathcal{C} \subseteq \{0, 1\}^{\mathcal{X}}$ and accuracy $\alpha \in (0, 1/2)$, consider realizable PAC tasks $(D, c)$ where $D$ is a probability distribution on $\mathcal{X}$ and $c \in \mathcal{C}$. Two tasks $(D_1, c_1)$ and $(D_2, c_2)$ **$\alpha$-conflict** if no single (possibly improper) measurable hypothesis $h : \mathcal{X} \to \{0, 1\}$ satisfies both $\mathrm{err}_{D_1, c_1}(h) \le \alpha$ and $\mathrm{err}_{D_2, c_2}(h) \le \alpha$.

- Let $G_\alpha(\mathcal{C})$ denote the **$\alpha$-conflict graph** on vertex set $\{(D, c) : c \in \mathcal{C}\}$, with an edge between $(D_1, c_1)$ and $(D_2, c_2)$ iff they $\alpha$-conflict.
- For $\gamma \in (0, 1]$, let $H_\gamma(\mathcal{C})$ denote the **$\gamma$-overlap graph** on the same vertex set, with an edge iff $\Delta(D_1, c_1; D_2, c_2) \ge \gamma$ (defined below).

**Lemma 1 (Exact Conflict Characterization).**
Let $\mu$ be any dominating measure for $D_1, D_2$ (for discrete $\mathcal{X}$, $\mu$ is counting measure) and define the **disagreement overlap**
$$\Delta(D_1, c_1;\, D_2, c_2) := \int_{\{x \in \mathcal{X} : c_1(x) \neq c_2(x)\}} \min\!\left(\frac{dD_1}{d\mu}(x),\, \frac{dD_2}{d\mu}(x)\right) d\mu(x).$$
Then:
$$\inf_{h : \mathcal{X} \to \{0, 1\}} \big(\mathrm{err}_{D_1, c_1}(h) + \mathrm{err}_{D_2, c_2}(h)\big) = \Delta(D_1, c_1;\, D_2, c_2).$$
Consequently, for every $\alpha \in (0, 1/2)$,
$$\Delta(D_1, c_1;\, D_2, c_2) > 2\alpha \;\Longrightarrow\; (D_1, c_1) \text{ and } (D_2, c_2)\text{ }\alpha\text{-conflict} \;\Longrightarrow\; \Delta(D_1, c_1;\, D_2, c_2) > \alpha.$$
Both implications are sharp; in particular, every clique of $G_\alpha(\mathcal{C})$ is a clique of $H_\alpha(\mathcal{C})$ (so $\omega(G_\alpha(\mathcal{C})) \le \omega(H_\alpha(\mathcal{C}))$).

*Proof.* Pointwise at each $x \in \mathcal{X}$: if $c_1(x) = c_2(x)$, setting $h^*(x) = c_1(x)$ contributes $0$; if $c_1(x) \neq c_2(x)$, choosing $h^*(x) = c_1(x)$ pays $\frac{dD_2}{d\mu}(x)$ while $h^*(x) = c_2(x)$ pays $\frac{dD_1}{d\mu}(x)$, so choosing the smaller of the two densities pays $\min\!\big(\frac{dD_1}{d\mu}(x), \frac{dD_2}{d\mu}(x)\big)$. Integrating over $\mathcal{X}$ yields the identity, achieved by the measurable minimizer $h^*$.
- *First implication:* If some $h$ satisfies $\mathrm{err}_{D_1, c_1}(h) \le \alpha$ and $\mathrm{err}_{D_2, c_2}(h) \le \alpha$, then $\Delta \le \mathrm{err}_{D_1, c_1}(h) + \mathrm{err}_{D_2, c_2}(h) \le 2\alpha$. Contrapositively, $\Delta > 2\alpha$ implies $\alpha$-conflict.
- *Second implication:* Since $\mathrm{err}_{D_1, c_1}(h^*) + \mathrm{err}_{D_2, c_2}(h^*) = \Delta$ and both errors are non-negative, we have $\max(\mathrm{err}_{D_1, c_1}(h^*), \mathrm{err}_{D_2, c_2}(h^*)) \le \Delta$. Hence if $\Delta \le \alpha$, then $h^*$ achieves error $\le \alpha$ on both tasks, so they do not $\alpha$-conflict. Contrapositively, $\alpha$-conflict implies $\Delta > \alpha$.
- *Sharpness:* For $\alpha = 1/5$, $\mathcal{X} = \{a, b\}$, $D_1 = D_2$ with $D(a) = 3/10$, and $c_1 \neq c_2$ only at $a$, every hypothesis errs at $a$ on one of the two tasks (incurring error $3/10 > 1/5$), so the tasks $\alpha$-conflict while $\Delta = 3/10 \in (\alpha, 2\alpha]$. Letting $D(a) = \alpha + \eta$ for $\eta \downarrow 0$ shows the threshold $\Delta > \alpha$ is sharp. $\blacksquare$

By Haussler's Packing Lemma (1995), if all distributions are *identical* ($D_1 = \dots = D_M = D$), then $\Delta(D, c_i; D, c_j) = D(\{c_i \neq c_j\}) \ge \gamma$ implies $M \le e(v+1)(2e/\gamma)^v$. What if $D_1, \dots, D_M$ are **completely arbitrary, distinct probability distributions**?

---

### Theorem 1a (Universal Distributional Packing Upper Bound)

Let $\mathcal{C} \subseteq \{0, 1\}^{\mathcal{X}}$ be any **total** binary concept class with $d_{\mathrm{VC}}(\mathcal{C}) = v$, and let $\gamma \in (0, 1]$. Suppose $(D_1, c_1), \dots, (D_M, c_M)$ are probability distributions on $\mathcal{X}$ and concepts in $\mathcal{C}$ such that
$$\forall 1 \le i < j \le M, \qquad \Delta(D_i, c_i;\, D_j, c_j) \ge \gamma.$$
Then $M \le 1$ if $v = 0$, and for every $v \ge 1$, setting $T := \lceil 2 / \gamma \rceil$ and $K := e(v+1)\left(\frac{32 e T}{\gamma}\right)^v$,
$$M \le 2 K^T = \exp\!\left(O\!\left(\frac{v}{\gamma}\log\frac{e}{\gamma}\right)\right).$$
Crucially, this bound is **completely independent of $|\mathcal{X}|$, $|\mathcal{C}|$, and $d_L(\mathcal{C})$**.

*Remark on mechanism of proof.* The distributions are never merged into a single reference measure for covering: $\mu = \sum_{i=1}^M D_i$ is used only to define densities. Instead, each round takes a Haussler net under a *single pivot's* normalized residual measure $\bar{D}_t$, where Haussler's bound is domain-free, and then peels off the pivot-overlapping mass in a way that cannot destroy pairwise overlap inside the surviving cluster.

*Proof.* If $v = 0$, then $|\mathcal{C}| \le 1$, so no two concepts disagree at any $x$ and $M \le 1$. Assume $v \ge 1$. Let $\mu = \sum_{i=1}^M D_i$ and identify each non-negative measure $D_i$ with its Radon–Nikodym density $D_i(x) = \frac{dD_i}{d\mu}(x) \ge 0$ (all integrals are with respect to $\mu$).

First, we establish an elementary **peeling inequality**: for all real numbers $0 \le a' \le a$ and $0 \le b' \le b$,
$$\min(a - a',\, b - b') \ge \min(a, b) - \min(a', b) - \min(a, b'). \tag{1}$$
Indeed, if $a - a' \le b - b'$, then $\min(a, b) - (a - a') \le a - (a - a') = a'$ and also $\min(a, b) - (a - a') \le b$ (since $a - a' \ge 0$), hence $\min(a, b) - (a - a') \le \min(a', b) \le \min(a', b) + \min(a, b')$. The case $b - b' < a - a'$ is symmetric.

Set $\eta := \frac{\gamma}{8T}$. We construct a nested sequence of subsets $S_0 \supseteq S_1 \supseteq \dots \supseteq S_T$ with $S_0 = [M]$ and non-negative residual measures $\{D_i^{(t)} : i \in S_t\}$ (starting at $D_i^{(0)} = D_i$) maintaining three invariants for $t \in \{0, 1, \dots, T\}$:
- **(I1)** $D_i^{(t)}(\mathcal{X}) \le W_t$, where $W_0 = 1$ and $W_{t+1} = W_t - (\gamma_t - \eta)$.
- **(I2)** For all distinct $i, j \in S_t$, $\Delta(D_i^{(t)}, c_i; D_j^{(t)}, c_j) \ge \gamma_t := \gamma - 2t\eta$.
- **(I3)** $|S_{t+1}| \ge \frac{|S_t| - 1}{K}$ whenever $|S_t| \ge 2$.

Note that for all $0 \le t \le T - 1$, since $2T\eta = \gamma/4$, we have $\gamma_t \ge \frac{3}{4}\gamma$ and $\gamma_t - \eta \ge \frac{5}{8}\gamma$.

**Inductive step ($t \to t+1$, assuming $|S_t| \ge 2$):**
1. Fix an arbitrary pivot $i_t \in S_t$. Pick any $j \in S_t \setminus \{i_t\}$; by (I2), the total mass $w_t := D_{i_t}^{(t)}(\mathcal{X})$ satisfies $w_t \ge \Delta(D_{i_t}^{(t)}, c_{i_t}; D_j^{(t)}, c_j) \ge \gamma_t > 0$. Also $w_t \le W_t \le 1$. Define the normalized probability distribution $\bar{D}_t := D_{i_t}^{(t)} / w_t$.
2. Because $\mathcal{C}$ is **total** with $d_{\mathrm{VC}}(\mathcal{C}) = v$, Haussler's Packing Lemma (1995, Theorem 1) states that any $(\eta/2)$-separated set in $(\mathcal{C}, L_1(\bar{D}_t))$ has cardinality at most
   $$e(v+1)\left(\frac{2e}{\eta/2}\right)^v = e(v+1)\left(\frac{32 e T}{\gamma}\right)^v = K.$$
   Let $\{h_1, \dots, h_m\}$ ($m \le K$) be a maximal $(\eta/2)$-separated subset of $\{c_j : j \in S_t \setminus \{i_t\}\}$ under $L_1(\bar{D}_t)$. Every $c_j$ lies within $L_1(\bar{D}_t)$-distance $\le \eta/2$ of at least one $h_a$. Assigning each $j \in S_t \setminus \{i_t\}$ to such an $a$ partitions $S_t \setminus \{i_t\}$ into at most $K$ clusters, each of $L_1(\bar{D}_t)$-diameter at most $\eta$ by the triangle inequality.
3. Let $S_{t+1}$ be a largest cluster, so $|S_{t+1}| \ge \frac{|S_t| - 1}{K}$ (establishing (I3)). Since $w_t \le 1$, for all $j, k \in S_{t+1}$,
   $$D_{i_t}^{(t)}\big(\{x : c_j(x) \neq c_k(x)\}\big) = w_t \cdot \bar{D}_t\big(\{x : c_j(x) \neq c_k(x)\}\big) \le \eta. \tag{2}$$
4. Fix an arbitrary representative $j_0 \in S_{t+1}$. For each $j \in S_{t+1}$, define
   $$B_j := \{x : c_j(x) \neq c_{j_0}(x)\}, \qquad E_j := \{x : c_j(x) \neq c_{i_t}(x) \text{ and } c_j(x) = c_{j_0}(x)\},$$
   and define the peeled measure
   $$\tilde{D}_j(x) := \min\!\big(D_{i_t}^{(t)}(x),\, D_j^{(t)}(x)\big) \cdot \mathbf{1}[x \in E_j], \qquad D_j^{(t+1)}(x) := D_j^{(t)}(x) - \tilde{D}_j(x) \ge 0.$$
5. **Verifying (I1) (Mass Drop):** Since $\{x : c_j(x) \neq c_{i_t}(x)\} \subseteq E_j \cup B_j$ and $\min(D_{i_t}^{(t)}, D_j^{(t)}) \le D_{i_t}^{(t)}$,
   $$\tilde{D}_j(\mathcal{X}) \ge \Delta(D_{i_t}^{(t)}, c_{i_t}; D_j^{(t)}, c_j) - \int_{B_j} \min\!\big(D_{i_t}^{(t)}, D_j^{(t)}\big)\, d\mu \ge \gamma_t - D_{i_t}^{(t)}(B_j) \ge \gamma_t - \eta$$
   by (I2) and (2). Thus $D_j^{(t+1)}(\mathcal{X}) = D_j^{(t)}(\mathcal{X}) - \tilde{D}_j(\mathcal{X}) \le W_t - (\gamma_t - \eta) = W_{t+1}$.
6. **Verifying (I2) (Overlap Preservation):** Fix distinct $j, k \in S_{t+1}$. For any $x$ with $c_j(x) \neq c_k(x)$, if $x \in E_j$ then $c_j(x) = c_{j_0}(x)$, which forces $c_k(x) \neq c_{j_0}(x)$, i.e., $x \in B_k$. Since $\tilde{D}_j(x) = 0$ outside $E_j$ and $\tilde{D}_j(x) \le D_{i_t}^{(t)}(x)$ on $E_j$,
   $$\int_{\{c_j \neq c_k\}} \min\!\big(\tilde{D}_j, D_k^{(t)}\big)\, d\mu \le \int_{B_k} D_{i_t}^{(t)}\, d\mu = D_{i_t}^{(t)}(B_k) \le \eta.$$
   Symmetrically, $\int_{\{c_j \neq c_k\}} \min(D_j^{(t)}, \tilde{D}_k)\, d\mu \le D_{i_t}^{(t)}(B_j) \le \eta$. Integrating (1) over $\{x : c_j(x) \neq c_k(x)\}$ yields
   $$\Delta(D_j^{(t+1)}, c_j; D_k^{(t+1)}, c_k) \ge \Delta(D_j^{(t)}, c_j; D_k^{(t)}, c_k) - \eta - \eta \ge \gamma_t - 2\eta = \gamma_{t+1}.$$

**Termination:** If $|S_T| \ge 2$, then by (I1) every $j \in S_T$ has non-negative residual mass satisfying
$$0 \le D_j^{(T)}(\mathcal{X}) \le W_T = 1 - \sum_{t=0}^{T-1} (\gamma_t - \eta) \le 1 - T \cdot \frac{5}{8}\gamma \le 1 - \frac{2}{\gamma} \cdot \frac{5}{8}\gamma = -\frac{1}{4} < 0,$$
a contradiction. Therefore $|S_T| \le 1$. Unrolling $|S_t| \le K |S_{t+1}| + 1$ over $t = T-1, \dots, 0$ (using $K \ge 2$) gives
$$M = |S_0| \le K^T + K^{T-1} + \dots + 1 = \frac{K^{T+1} - 1}{K - 1} \le 2 K^T.$$
Since $T \le 3/\gamma$ and $\ln K = 1 + \ln(v+1) + v \ln(32eT/\gamma) = O(v \log(e/\gamma))$ for all $v \ge 1$ and $\gamma \in (0, 1]$, we obtain $2 K^T = \exp\!\left(O\!\left(\frac{v}{\gamma}\log\frac{e}{\gamma}\right)\right)$. $\blacksquare$

---

### Theorem 1b (Matching Lower Bound: Tightness up to $\log(e/\gamma)$ in the Exponent)

For every $v \ge 1$ and every $\gamma \in (0, 1/8]$, there exists a total binary concept class $\mathcal{C}$ with $d_{\mathrm{VC}}(\mathcal{C}) = v$ and $M \ge 2^{\frac{v}{32\gamma}}$ pairs $(D_i, c_i)$ satisfying $\Delta(D_i, c_i; D_j, c_j) \ge \gamma$ for all $i \neq j$.

*Proof.* Set $k := \lfloor \frac{1}{4\gamma} \rfloor \ge 2$ and $q := 2^k$. Let $\mathcal{X} = [v] \times \{0, 1, \dots, q-2\}$ and let $\mathcal{C} = (\mathrm{Thresh}_{q-1})^{\times v}$ be the $v$-fold disjoint product of thresholds: for $t = (t_1, \dots, t_v) \in \{0, \dots, q-1\}^v$, define $c_t(r, x) = \mathbf{1}[x < t_r]$. Clearly $\mathcal{C}$ is total binary and $d_{\mathrm{VC}}(\mathcal{C}) = v$.

Construct a $q$-ary code $\mathcal{W} \subseteq \{0, \dots, q-1\}^v$ of minimum Hamming distance $d_{\min} := \lceil v / 4 \rceil$:
- If $v \in \{1, 2, 3\}$, $d_{\min} = 1$, so $\mathcal{W} = \{0, \dots, q-1\}^v$ has size $M = q^v = 2^{vk} \ge 2^{v/(8\gamma)}$ and $d_{\min}/(vk) = 1/(vk) \ge 1/(3k) \ge \frac{4}{3}\gamma > \gamma$.
- If $v \ge 4$, the Hamming ball of radius $\le d_{\min} - 1 \le \lfloor v/4 \rfloor$ in $\{0, \dots, q-1\}^v$ has size at most $\sum_{j=0}^{\lfloor v/4 \rfloor} \binom{v}{j} (q-1)^j \le 2^v q^{v/4}$. By the greedy Gilbert–Varshamov bound, there exists a code $\mathcal{W}$ with $d_{\min} = \lceil v/4 \rceil$ and size
  $$M = |\mathcal{W}| \ge \frac{q^v}{2^v q^{v/4}} = 2^{\left(\frac{3}{4}k - 1\right) v} \ge 2^{\frac{vk}{4}} \ge 2^{\frac{v}{32\gamma}} \qquad (\text{since } k \ge 2 \text{ and } k \ge \tfrac{1}{8\gamma}).$$

For each $t \in \mathcal{W}$, view $\{0, \dots, q-1\}$ as the leaves of a complete binary tree of depth $k$, where the internal node at level $\ell \in \{0, \dots, k-1\}$ with binary prefix $p \in \{0, \dots, 2^\ell - 1\}$ is associated with its splitting midpoint $m(\ell, p) := p \cdot 2^{k-\ell} + 2^{k-\ell-1} - 1 \in \{0, \dots, q-2\}$. Define $D_t$ on $\mathcal{X}$ by placing probability $\frac{1}{vk}$ on $(r, m(\ell, \lfloor t_r / 2^{k-\ell} \rfloor))$ for each $r \in [v]$ and $\ell \in \{0, \dots, k-1\}$.

For any distinct $t, t' \in \mathcal{W}$, they differ in at least $d_{\min}$ coordinates $r \in [v]$. In each coordinate $r$ where $t_r \neq t'_r$, let $\ell^*$ be the most significant bit at which $t_r$ and $t'_r$ differ (so their level-$\ell^*$ prefix $p^*$ agrees); at the shared ancestor midpoint $m^* = m(\ell^*, p^*)$, we have $D_t(r, m^*) = D_{t'}(r, m^*) = \frac{1}{vk}$ and $c_t(r, m^*) \neq c_{t'}(r, m^*)$. Summing over all differing coordinates gives
$$\Delta(D_t, c_t; D_{t'}, c_{t'}) \ge \frac{d_{\min}}{vk} \ge \frac{1}{4k} \ge \gamma. \qquad \blacksquare$$

---

### Corollary 1 (Unique-Decoding / Integral Packing Barrier)

Let $\mathcal{C} \subseteq \{0, 1\}^{\mathcal{X}}$ be any total binary concept class with $d_{\mathrm{VC}}(\mathcal{C}) = v \ge 1$ and let $\alpha \in (0, 1/2)$. Suppose a reduction from a parameter-recovery or packing problem in a metric space $(\mathcal{M}, \rho)$ specifies a family of realizable PAC tasks $\{(D_p, c_p) : p \in \mathcal{P}\}$ ($c_p \in \mathcal{C}$) together with a deterministic or randomized **unique-decoding hypothesis decoder** $\Phi : \{0, 1\}^{\mathcal{X}} \to \mathcal{M}$ such that every $\alpha$-accurate (possibly improper) hypothesis $h$ for $(D_p, c_p)$ satisfies $\Pr_\Phi[\rho(\Phi(h), p) < r] > 1/2$. Then the $2r$-packing number of $\mathcal{P}$ in $(\mathcal{M}, \rho)$ satisfies
$$\mathcal{M}(\mathcal{P}, 2r) \le \exp\!\left(O\!\left(\frac{v}{\alpha} \log\frac{e}{\alpha}\right)\right).$$

*Proof.* Let $\mathcal{P}_0 \subseteq \mathcal{P}$ be any $2r$-separated subset. By the triangle inequality, for any distinct $p, p' \in \mathcal{P}_0$, the events $\{\rho(\Phi(h), p) < r\}$ and $\{\rho(\Phi(h), p') < r\}$ are disjoint, so no single $h : \mathcal{X} \to \{0, 1\}$ can satisfy both $\Pr_\Phi[\rho(\Phi(h), p) < r] > 1/2$ and $\Pr_\Phi[\rho(\Phi(h), p') < r] > 1/2$. Hence $(D_p, c_p)$ and $(D_{p'}, c_{p'})$ must $\alpha$-conflict. By **Lemma 1**, $\Delta(D_p, c_p; D_{p'}, c_{p'}) > \alpha$ for all distinct $p, p' \in \mathcal{P}_0$. Applying **Theorem 1a** with $\gamma = \alpha$ gives $|\mathcal{P}_0| \le \exp\!\left(O\!\left(\frac{v}{\alpha}\log\frac{e}{\alpha}\right)\right)$. $\blacksquare$

### Scope, Limitations, and Contrast with Fractional Packings

It is essential to state precisely what Corollary 1 rules out—and what it does **not** rule out:

1. **What Corollary 1 rules out (integral packings / unique decoding):** Any reduction that embeds a $2r$-separated target set $\mathcal{P}_0$ into realizable PAC tasks of a total VC-$v$ class and uniquely recovers $p \in \mathcal{P}_0$ to within radius $< r$ from the output hypothesis $h$ alone is restricted to $\log |\mathcal{P}_0| \le O\!\left(\frac{v}{\alpha}\log\frac{e}{\alpha}\right)$, regardless of $|\mathcal{X}|$, $|\mathcal{C}|$, $d_L(\mathcal{C})$, or how $D_p$ varies with $p$. Note that Corollary 1 bounds $\log \mathcal{M}(\mathcal{P}, 2r)$ (the log integral packing size), **not** sample complexity directly without privacy parameters: even a $v$-cube packing gives sample complexity $\Omega(v/(\alpha\varepsilon))$ at small $\delta$, which exceeds $\frac{v}{\alpha}\log\frac{e}{\alpha}$ once $\varepsilon \ll 1/\log(e/\alpha)$.
2. **What Corollary 1 does NOT rule out (fractional / measure packings and weak decoders):** Output-only lower bounds that do *not* require pairwise $\alpha$-conflicts bypass Corollary 1 completely, even at $d_{\mathrm{VC}} \le 2$:
   - *Lines over $\mathbb{F}_p^2$ (VC $= 2$):* Taking $D_\ell = \frac{1}{2}\mathrm{Unif}(\ell) + \frac{1}{2}\mathrm{Unif}(\mathbb{F}_p^2)$ and $\alpha = 1/10$, any $\alpha$-accurate $h$ for line $\ell$ has ambient density $\le 2\alpha + 1/p$ yet covers $\ge (1 - 2\alpha)p$ points of $\ell$. A second-moment count shows any single $h$ is $\alpha$-good for at most an $O(1/p)$ fraction of all lines. Group privacy (Feldman–Xiao; Beimel et al.; stated explicitly for lines/subspaces by **Dharangutte–Sanyal, `arXiv:2610.41980`**) then yields $n = \Omega(\log p / \varepsilon)$ for pure DP and $\Omega(\min\{\log p, \log(\varepsilon/\delta)\}/\varepsilon)$ for approximate DP—an output-only argument that grows unboundedly as $p \to \infty$ and $\delta \to 0$ even though $v = 2$ and $\alpha = 1/10$ make $\frac{v}{\alpha}\log\frac{e}{\alpha} = O(1)$.
   - *Weak / list decoders:* For $\mathcal{P} = \{0, 1\}^d$ under normalized Hamming distance and any constant $1/4 < r < 1/2$, the Plotkin bound already gives $\mathcal{M}(\mathcal{P}, 2r) = O(1)$, so Corollary 1 is vacuous, yet a radius-$r$ ball has exponentially small measure $2^{-\Omega(d)}$ and yields a large fractional packing.
   - *Integral vs. fractional clique number:* As formalized by **Alon–Moran–Schefler–Yehudayoff (COLT 2024, `arXiv:2304.03996`)**, integral clique number governs pairwise-conflict packings, whereas pure-DP-style output-only bounds are governed by **fractional clique number** and **cover number / representation dimension** (Beimel–Nissim–Stemmer 2013), which are already unbounded at $d_{\mathrm{VC}} = 1$ (e.g., thresholds).
3. **Why graph chromatic number $\chi(G_\alpha)$ does NOT control covers (no Helly property):** An independent set (color class) in $G_\alpha(\mathcal{C})$ is only *pairwise* compatible and need not admit a single common $\alpha$-good hypothesis:
   - *3-point example:* On $\mathcal{X} = [3]$ with uniform $D$ and $\alpha = 1/3$, the four concepts $\{000, 110, 101, 011\}$ are pairwise compatible ($\chi(G_{1/3}) = 1$), yet no single $h \in \{0, 1\}^3$ has error $\le 1/3$ on all four.
   - *Unbounded gap at $d_{\mathrm{VC}} \le 2$:* On $\mathcal{X} = \mathbb{F}_q^2$, let each of the $q^2 + q$ lines $\ell$ carry a uniformly random subset $c_\ell \subseteq \ell$ ($0$ elsewhere) and $D_\ell = \mathrm{Unif}(\ell)$. Then $d_{\mathrm{VC}} \le 2$ (three shattered points would lie on a single line $\ell$, and only $c_\ell$ can contain two of them), and any two lines meet in at most one point, so $\Delta \le 1/q$: for $\alpha \ge 1/q$, $G_\alpha$ has **no edges** ($\chi(G_\alpha) = 1$). Yet by a union bound over all $2^{q^2}$ hypotheses, no single $h$ achieves error $\le 1/4$ on more than $O(q)$ lines, so any $1/4$-cover requires $\Omega(q)$ hypotheses.

---

## 4. Extensions of Moran–Yan's Structural Exponential Mechanism

We now present a self-contained adaptation of the **Structural Exponential Mechanism** of **Moran–Yan (`arXiv:2610.23160`, Theorems 2 & 3)**, clearly delineating attribution and new ingredients:
- **Attributed to Moran–Yan (`arXiv:2610.23160`):** The core mechanism—sampling data-dependent candidates $h \in \mathcal{K}(S)$ with weights $\exp(-\varepsilon'\,\mathrm{err}_S(h) - \Lambda r(h))$, unconditional privacy via a rank-dropping parent map $\pi_z$ with bounded preimage multiplicity $B$, and proper $O\!\left(\frac{d\log(1/(\alpha\varepsilon\delta)) + \log(1/\beta)}{\alpha\varepsilon}\right)$ learning of subspace indicators over any field.
- **New ingredients in Theorems 2 & 3 below:**
  1. *One-sided error stability* ($\mathrm{err}_S(h) \ge \mathrm{err}_S(\pi_z(h)) - \Delta$) replacing two-sided score preservation / positives-only scoring. While positives-only scoring suffices for a single subspace, it **fails for unions of $k$ flats** because spans mixing positive examples from different flats introduce false positives; one-sided stability handles false positives in the harmless direction.
  2. *Direct substitution-DP constants* valid for all $\varepsilon > 0$ and $\delta \in (0, 1)$.
  3. *Rank-capped matroid flats* ($\mathrm{rank}(F) \le d$ in an arbitrary, possibly infinite-rank matroid) and **unions of $k$ matroid flats of rank $\le d$**, paired with a direct growth-function uniform convergence bound (**Lemma 2**) that avoids losing a $\log k \cdot \log(1/\alpha)$ product and improves over the generic $O(d_L \log d_L)$ learner by logarithmic factors.

### Lemma 2 (Relative Uniform Convergence via Growth Function)

Let $\mathcal{H} \subseteq \{0, 1\}^{\mathcal{X}}$ be a (permissible) hypothesis class with growth function $\Pi_{\mathcal{H}}(m)$, and let $P$ be any distribution on $\mathcal{X} \times \{0, 1\}$. For any $\alpha \in (0, 1)$ and any integer $n \ge 32 / \alpha$,
$$\Pr_{S \sim P^n}\!\left[\exists h \in \mathcal{H} : \mathrm{err}_P(h) > \alpha \text{ and } \mathrm{err}_S(h) < \frac{\alpha n}{2}\right] \le 2\, \Pi_{\mathcal{H}}(2n)\, \exp\!\left(-\frac{3\alpha n}{200}\right).$$

*Proof.* Let $A$ be the bad event on $S$. On $A$, fix $h_S \in \mathcal{H}$ with $p := \mathrm{err}_P(h_S) > \alpha$ and $\mathrm{err}_S(h_S) < \frac{\alpha n}{2} < \frac{pn}{2}$. Draw an independent ghost sample $S' \sim P^n$. Since $\mathrm{err}_{S'}(h_S) \sim \mathrm{Bin}(n, p)$ has variance $\le pn$, Chebyshev's inequality gives $\Pr_{S'}[\mathrm{err}_{S'}(h_S) < \frac{3}{4} pn \mid S] \le \frac{16}{pn} < \frac{16}{\alpha n} \le \frac{1}{2}$. Whenever $X := \mathrm{err}_S(h_S) < \frac{1}{2} pn$ and $Y := \mathrm{err}_{S'}(h_S) \ge \frac{3}{4} pn$, we have $X + Y \ge \frac{3}{4} \alpha n$ and $3X < 2Y$, whence $5(Y - X) - (X + Y) = 2(2Y - 3X) > 0$, i.e., $Y - X > \frac{1}{5}(X + Y)$. Thus
$$\Pr_S[A] \le 2 \Pr_{S, S'}\!\left[\exists h \in \mathcal{H} : \mathrm{err}_S(h) + \mathrm{err}_{S'}(h) \ge \frac{3\alpha n}{4} \text{ and } \mathrm{err}_{S'}(h) - \mathrm{err}_S(h) > \frac{1}{5}\big(\mathrm{err}_S(h) + \mathrm{err}_{S'}(h)\big)\right].$$
Independently swap each pair $(z_i, z'_i)$ according to i.i.d. uniform signs $\sigma_i \in \{\pm 1\}$ and condition on $(S, S')$. On these $2n$ points, $\mathcal{H}$ induces at most $\Pi_{\mathcal{H}}(2n)$ distinct error vectors $(a_1, \dots, a_n, b_1, \dots, b_n) \in \{0, 1\}^{2n}$. For each fixed vector, $m_h := \sum_{i=1}^n (a_i + b_i)$ and $L := |\{i : a_i \neq b_i\}| \le m_h$ are invariant under $\sigma$, while $\mathrm{err}_{\tilde{S}'}(h) - \mathrm{err}_{\tilde{S}}(h) = \sum_{i : a_i \neq b_i} \sigma_i (b_i - a_i)$. If $m_h \ge \frac{3\alpha n}{4}$ and $L \ge 1$, Hoeffding's inequality gives
$$\Pr_\sigma\!\left[\mathrm{err}_{\tilde{S}'}(h) - \mathrm{err}_{\tilde{S}}(h) > \frac{m_h}{5}\right] \le \exp\!\left(-\frac{(m_h / 5)^2}{2L}\right) \le \exp\!\left(-\frac{m_h}{50}\right) \le \exp\!\left(-\frac{3\alpha n}{200}\right).$$
A union bound over the at most $\Pi_{\mathcal{H}}(2n)$ restrictions completes the proof. $\blacksquare$

---

### Definition ($(B, \Delta)$-Rank-Stable Candidate System)

Let $\mathcal{H} \subseteq \{0, 1\}^{\mathcal{X}}$ be a hypothesis class. A data-dependent candidate map $\mathcal{K}$ assigning to every finite dataset (multiset) $S \in (\mathcal{X} \times \{0, 1\})^*$ a finite non-empty set $\mathcal{K}(S)$ of candidate descriptions (each representing a hypothesis $h \in \mathcal{H}$), together with a rank function $r : \bigcup_S \mathcal{K}(S) \to \{0, 1, \dots, R\}$, is **one-sided $(B, \Delta)$-rank-stable** if for every dataset $S$, every record $z \in S$ (letting $S_0 = S \setminus \{z\}$ be $S$ with one copy of $z$ removed), and every disappearing candidate $h \in \mathcal{K}(S) \setminus \mathcal{K}(S_0)$, there exists a parent $\pi_z(h) \in \mathcal{K}(S) \cap \mathcal{K}(S_0)$ such that:
1. *(Monotonicity)* $\mathcal{K}(S_0) \subseteq \mathcal{K}(S)$;
2. *(Rank drop)* $r(\pi_z(h)) \le r(h) - 1$;
3. *(One-sided error stability)* $\mathrm{err}_S(h) \ge \mathrm{err}_S(\pi_z(h)) - \Delta$, where $\mathrm{err}_S(h) := \sum_{(x, y) \in S} \mathbf{1}[h(x) \neq y]$;
4. *(Bounded preimage multiplicity)* For every $h' \in \mathcal{K}(S_0)$, $|\{h \in \mathcal{K}(S) \setminus \mathcal{K}(S_0) : \pi_z(h) = h'\}| \le B$.

---

### Theorem 2 (One-Sided Structural Exponential Mechanism — after Moran–Yan, `arXiv:2610.23160`)

Let $(\mathcal{K}, r)$ be a one-sided $(B, \Delta)$-rank-stable candidate system over $\mathcal{H}$ with maximum rank $R \ge 1$ ($B \ge 1, \Delta \ge 0$) and VC dimension $v = d_{\mathrm{VC}}(\mathcal{H})$. Assume:
- *(Realizability coverage)* For every $\mathcal{C}$-realizable dataset $S$, there exists $h^* \in \mathcal{K}(S)$ with $\mathrm{err}_S(h^*) = 0$.
- *(Rank counting bound)* For every dataset $S$ of size $n$ and every $k \in \{0, \dots, R\}$, $|\{h \in \mathcal{K}(S) : r(h) = k\}| \le \frac{(A n)^k}{k!}$ for a parameter $A \ge 1$.

For any $\varepsilon > 0$ and $\delta \in (0, 1)$, define $\mathcal{M}(S)$ to sample $h \in \mathcal{K}(S)$ with probability proportional to
$$w_S(h) := \exp\!\big(-\varepsilon' \cdot \mathrm{err}_S(h) - \Lambda \cdot r(h)\big),$$
where $\varepsilon' := \frac{\varepsilon}{2}$ and (as a function of the public sample size $n$)
$$\Lambda := \max\!\left(\varepsilon' \Delta + \ln\!\frac{(e^\varepsilon + 1) B}{\delta},\; \ln\!\frac{A n}{R}\right).$$
Then:
1. **Unconditional $(\varepsilon, \delta)$-DP:** $\mathcal{M}$ satisfies $(\varepsilon, \delta)$-differential privacy under **substitution adjacency** for *all* datasets $S, S' \in (\mathcal{X} \times \{0, 1\})^n$ (including non-realizable datasets), for all $\varepsilon > 0$ and $\delta \in (0, 1)$.
2. **PAC Sample Complexity:** $\mathcal{M}$ is an $(\alpha, \beta)$-PAC learner for $\mathcal{C}$ whenever
   $$n \ge C \cdot \left(\frac{R \!\left(\varepsilon \max(\Delta, 1) + \log\frac{2B}{\delta} + \log\!\left(2 + \frac{A}{\alpha\varepsilon}\right)\right) + \log(2/\beta)}{\alpha \varepsilon} + n_{\mathrm{UC}}(\mathcal{H}; \alpha, \beta/2)\right)$$
   for an absolute constant $C > 0$, where $n_{\mathrm{UC}}(\mathcal{H}; \alpha, \beta/2)$ is any sample size ensuring $2\, \Pi_{\mathcal{H}}(2n) e^{-3\alpha n/200} \le \beta/2$ (and $n \ge 32/\alpha$); in particular, $n_{\mathrm{UC}}(\mathcal{H}; \alpha, \beta/2) = O\!\left(\frac{v \log(2/\alpha) + \log(2/\beta)}{\alpha}\right)$.

*Proof.*
**Part 1 (Privacy).** Consider first add/remove adjacency: $S_0 = S \setminus \{z\}$ for arbitrary $S$ and $z \in S$. By (1), $\mathcal{K}(S_0) \subseteq \mathcal{K}(S)$; let $\mathcal{K}_{\mathrm{new}} := \mathcal{K}(S) \setminus \mathcal{K}(S_0)$. Define $Z(S_0) := \sum_{h' \in \mathcal{K}(S_0)} w_{S_0}(h')$, $Z_{\mathrm{surv}} := \sum_{h' \in \mathcal{K}(S_0)} w_S(h')$, $Z_{\mathrm{new}} := \sum_{h \in \mathcal{K}_{\mathrm{new}}} w_S(h)$, and $Z(S) = Z_{\mathrm{surv}} + Z_{\mathrm{new}}$.

For every $h' \in \mathcal{K}(S_0)$, adding $z$ increases $\mathrm{err}(h')$ by $0$ or $1$, so
$$e^{-\varepsilon'} w_{S_0}(h') \le w_S(h') \le w_{S_0}(h'), \qquad\text{and hence}\qquad e^{-\varepsilon'} Z(S_0) \le Z_{\mathrm{surv}} \le Z(S_0). \tag{3}$$
For every $h \in \mathcal{K}_{\mathrm{new}}$, properties (2)–(3) give
$$w_S(h) = e^{-\varepsilon' \mathrm{err}_S(h) - \Lambda r(h)} \le e^{-\varepsilon'(\mathrm{err}_S(\pi_z(h)) - \Delta) - \Lambda(r(\pi_z(h)) + 1)} = e^{\varepsilon' \Delta - \Lambda} w_S(\pi_z(h)).$$
Summing over $h \in \mathcal{K}_{\mathrm{new}}$ and applying property (4),
$$Z_{\mathrm{new}} \le B e^{\varepsilon' \Delta - \Lambda} Z_{\mathrm{surv}} \le \eta_0 Z_{\mathrm{surv}}, \qquad \text{where } \eta_0 := \frac{\delta}{e^\varepsilon + 1}. \tag{4}$$
Now let $E$ be any measurable subset of outputs.
- *(Removal $S \to S_0$):* Using (3) and (4),
  $$\Pr[\mathcal{M}(S) \in E] = \frac{w_S(E \cap \mathcal{K}(S_0)) + w_S(E \cap \mathcal{K}_{\mathrm{new}})}{Z_{\mathrm{surv}} + Z_{\mathrm{new}}} \le \frac{w_{S_0}(E \cap \mathcal{K}(S_0))}{e^{-\varepsilon'} Z(S_0)} + \frac{Z_{\mathrm{new}}}{Z_{\mathrm{surv}}} \le e^{\varepsilon'} \Pr[\mathcal{M}(S_0) \in E] + \eta_0.$$
- *(Addition $S_0 \to S$):* Using (3) and (4),
  $$\Pr[\mathcal{M}(S_0) \in E] = \frac{w_{S_0}(E \cap \mathcal{K}(S_0))}{Z(S_0)} \le \frac{e^{\varepsilon'} w_S(E \cap \mathcal{K}(S_0))}{Z_{\mathrm{surv}}} = e^{\varepsilon'}\!\left(1 + \frac{Z_{\mathrm{new}}}{Z_{\mathrm{surv}}}\right)\frac{w_S(E \cap \mathcal{K}(S_0))}{Z(S)} \le e^{\varepsilon'}(1 + \eta_0) \Pr[\mathcal{M}(S) \in E] \le e^{\varepsilon'} \Pr[\mathcal{M}(S) \in E] + e^{\varepsilon'} \eta_0.$$
- *(Substitution $S \to S_0 \to S' = S_0 \cup \{z'\}$):* Composing the two inequalities gives
  $$\Pr[\mathcal{M}(S) \in E] \le e^{\varepsilon'}\big(e^{\varepsilon'} \Pr[\mathcal{M}(S') \in E] + e^{\varepsilon'} \eta_0\big) + \eta_0 = e^{2\varepsilon'} \Pr[\mathcal{M}(S') \in E] + (e^{2\varepsilon'} + 1)\eta_0 = e^\varepsilon \Pr[\mathcal{M}(S') \in E] + \delta.$$

**Part 2 (Utility).** Let $S \sim (D, c^*)^n$ be realizable. By **Lemma 2**, for $n \ge n_{\mathrm{UC}}(\mathcal{H}; \alpha, \beta/2)$, the event $\mathcal{E}_{\mathrm{UC}}$ that every $h \in \mathcal{H}$ with $\mathrm{err}_D(h) > \alpha$ satisfies $\mathrm{err}_S(h) \ge \frac{\alpha n}{2}$ holds with probability at least $1 - \beta/2$. Condition on $\mathcal{E}_{\mathrm{UC}}$.

By realizability coverage, there exists $h^* \in \mathcal{K}(S)$ with $\mathrm{err}_S(h^*) = 0$ and $r(h^*) \le R$, so $Z(S) \ge w_S(h^*) \ge e^{-\Lambda R}$. Every bad candidate $h \in \mathcal{K}_{\mathrm{bad}}(S) := \{h \in \mathcal{K}(S) : \mathrm{err}_D(h) > \alpha\}$ satisfies $w_S(h) \le e^{-\varepsilon' \alpha n / 2 - \Lambda r(h)}$. Setting $u := e^\Lambda \ge \frac{A n}{R}$, the conditional probability of outputting a bad hypothesis is at most
$$\frac{\sum_{k=0}^R \frac{(A n)^k}{k!} e^{-\varepsilon' \alpha n / 2} u^{-k}}{u^{-R}} = e^{-\varepsilon' \alpha n / 2} u^R \sum_{k=0}^R \frac{(A n / u)^k}{k!} \le e^{-\varepsilon' \alpha n / 2} u^R \sum_{k=0}^\infty \frac{R^k}{k!} = e^{-\varepsilon' \alpha n / 2} (e u)^R.$$
This is at most $\beta/2$ whenever $\frac{\alpha\varepsilon n}{4} \ge R(1 + \Lambda) + \ln(2/\beta)$. Write $\Lambda = \max(\Lambda_1, \Lambda_2)$ where $\Lambda_1 = \frac{\varepsilon}{2}\Delta + \ln\frac{(e^\varepsilon+1)B}{\delta} \le \frac{3}{2}\varepsilon \max(\Delta, 1) + \ln\frac{2B}{\delta}$ (using $\ln(e^\varepsilon + 1) \le \varepsilon + \ln 2$) and $\Lambda_2 = \ln(A n / R)$.
- For the $\Lambda_1$ branch, $\frac{\alpha\varepsilon n}{4} \ge R(1 + \Lambda_1) + \ln(2/\beta)$ holds directly from the first term of $n$.
- For the $\Lambda_2$ branch, let $x := n/R$ and $u_0 := \frac{\alpha\varepsilon}{8} x > 0$. Using $1 + \ln u_0 \le u_0$, we have
  $$1 + \ln(Ax) + \frac{\ln(2/\beta)}{R} = \ln\!\left(\frac{8A}{\alpha\varepsilon}\right) + (1 + \ln u_0) + \frac{\ln(2/\beta)}{R} \le \ln\!\left(2 + \frac{8A}{\alpha\varepsilon}\right) + u_0 + \frac{\ln(2/\beta)}{R},$$
  which is $\le 2 u_0 = \frac{\alpha\varepsilon}{4} x$ whenever $n = R x \ge \frac{8}{\alpha\varepsilon}\!\left(R \ln\!\left(2 + \frac{8A}{\alpha\varepsilon}\right) + \ln(2/\beta)\right)$.

A union bound with $\neg \mathcal{E}_{\mathrm{UC}}$ gives total failure probability $\le \beta$. $\blacksquare$

---

### Theorem 3 (Proper Linear-in-Rank DP PAC Learners for Rank-$\le d$ Matroid Flats and $k$-Unions)

Let $M = (\mathcal{X}, \mathrm{cl})$ be **any** matroid of **arbitrary (finite or infinite) rank** on a finite or infinite ground set $\mathcal{X}$, and fix an integer $d \ge 1$. Let
$$\mathcal{F}_{\le d}(M) := \{\mathbf{1}_F : F \text{ is a flat of } M \text{ with } \mathrm{rank}(F) \le d\}$$
be the class of flat indicators of rank at most $d$ (which satisfies $d_{\mathrm{VC}}(\mathcal{F}_{\le d}(M)) \le d$ and $d_L(\mathcal{F}_{\le d}(M)) \le d$).

1. **(Rank-$\le d$ Matroid Flats):** The mechanism of Theorem 2 on the rank-capped candidate set $\mathcal{K}_1(S) := \{\mathrm{cl}(A) : A \subseteq S^+,\, \mathrm{rank}(A) \le d\}$ with $r(F) = \mathrm{rank}(F) \in \{0, \dots, d\}$ is one-sided $(1, 1)$-rank-stable with $A = 1$, satisfies **unconditional $(\varepsilon, \delta)$-DP** under substitution adjacency for all $\varepsilon > 0$ and $\delta \in (0, 1)$, and for **$\varepsilon \in (0, 1]$** properly $(\alpha, \beta)$-PAC learns $\mathcal{F}_{\le d}(M)$ with sample complexity
   $$n = O\!\left(\frac{d \log\!\left(\frac{1}{\delta} + \frac{1}{\alpha\varepsilon}\right) + \log(1/\beta)}{\alpha \varepsilon}\right).$$
   *(For general $\varepsilon > 0$, the additive non-private term $O\!\left(\frac{d\log(2/\alpha) + \log(2/\beta)}{\alpha}\right)$ is retained, or one runs the mechanism with $\min(\varepsilon, 1)$.)*

   **Special cases (with zero ambient-dimension dependence):**
   - *Linear subspaces of dimension $\le d$ in $\mathbb{F}^D$* (arbitrary ambient dimension $D$, any field $\mathbb{F}$): flats of rank $\le d$ of the vector matroid on $\mathbb{F}^D$ (recovering **Moran–Yan `arXiv:2610.23160`, Theorem 3**; for large $\mathbb{F}_p$, this matches the $\Omega\!\left(\frac{d \min\{\log p, \log(\varepsilon/\delta)\}}{\alpha\varepsilon}\right)$ lower bound of **Dharangutte–Sanyal `arXiv:2610.41980`**).
   - *Affine subspaces of dimension $\le d$ in $\mathbb{F}^D$*: flats of **rank $\le d + 1$** of the **affine matroid** on $\mathbb{F}^D$ (equivalently the vector matroid on $\{1\} \times \mathbb{F}^D \subseteq \mathbb{F}^{D+1}$, where $\emptyset$ has rank $0$, points have rank $1$, and affine $d$-flats have rank $d+1$).
   - *Graphic matroids (rank-$\le d$ flats of arbitrary multigraphs, including loops and parallel edges), algebraic matroids, and $(d-1)$-point functions.*

2. **(Unions of $k$ Rank-$\le d$ Matroid Flats):** For $k \ge 1$, let $\mathcal{F}_{k, \le d}(M) := \{\mathbf{1}_{F_1 \cup \dots \cup F_k} : F_1, \dots, F_k \in \mathcal{F}_{\le d}(M)\}$. Running the mechanism on ordered $k$-tuples $\mathcal{K}_k(S) := (\mathcal{K}_1(S))^k$ with $r(F_1, \dots, F_k) = \sum_{j=1}^k \mathrm{rank}(F_j) \in \{0, \dots, kd\}$, $\varepsilon' = \varepsilon/2$, and
   $$\Lambda := \max\!\left(\frac{\varepsilon}{2} + \ln\!\frac{2k(e^\varepsilon + 1)}{\delta},\; \ln\!\frac{n}{d}\right)$$
   is **unconditionally $(\varepsilon, \delta)$-DP** under substitution adjacency for all $\varepsilon > 0, \delta \in (0, 1)$, and for **$\varepsilon \in (0, 1]$** properly $(\alpha, \beta)$-PAC learns $\mathcal{F}_{k, \le d}(M)$ with sample complexity
   $$n = O\!\left(\frac{kd \log\!\left(\frac{k}{\delta} + \frac{k}{\alpha\varepsilon}\right) + \log(1/\beta)}{\alpha \varepsilon}\right).$$

*Remark on $\log d$ vs. $\log(1/\delta)$:* Neither bound contains an explicit $\log d$ factor (improving over generic $O(d_L \log d_L)$ learners for $k$-unions or moderate $\delta$); note, however, that in the standard cryptographic regime $\delta \ll 1/n$, the $\log(1/\delta)$ factor already exceeds $\log d$.

*Proof.*
**Part 1 (Rank-$\le d$ Matroid Flats).** First verify $d_{\mathrm{VC}}(\mathcal{F}_{\le d}(M)) \le d$: any shattered set $X \subseteq \mathcal{X}$ of size $d+1$ would lie inside some flat $F \in \mathcal{F}_{\le d}(M)$, forcing $\mathrm{rank}(X) \le \mathrm{rank}(F) \le d < |X|$; hence $X$ is dependent, so some $x \in X$ lies in $\mathrm{cl}(X \setminus \{x\})$, making it impossible for any flat to realize $1$ on $X \setminus \{x\}$ and $0$ on $x$. (Similarly $d_L(\mathcal{F}_{\le d}(M)) \le d$, as predicting $0$ outside the closure of seen positives incurs at most $d$ mistakes.)

Next verify one-sided $(1, 1)$-rank stability of $(\mathcal{K}_1, \mathrm{rank})$, where $S^+ := \{x \in \mathcal{X} : (x, 1) \in S\}$ is the set of distinct points appearing with label $1$ in the multiset $S$:
- Let $S_0 = S \setminus \{z\}$ (removing one copy of $z$). If $z = (x, 0)$, or if $z = (x, 1)$ appears at least twice in $S$, then $S_0^+ = S^+$, so $\mathcal{K}_1(S_0) = \mathcal{K}_1(S)$ and $\mathcal{K}_{\mathrm{new}} = \emptyset$.
- Otherwise $z = (x, 1)$ occurs exactly once in $S$, so $S^+ = S_0^+ \cup \{x\}$ with $x \notin S_0^+$. Take any $F \in \mathcal{K}_1(S) \setminus \mathcal{K}_1(S_0)$, and write $F = \mathrm{cl}(A)$ for some $A \subseteq S^+$ with $\mathrm{rank}(A) \le d$. Necessarily $x \in A$, and $W := \mathrm{cl}(A \setminus \{x\})$ satisfies $x \notin W$ (else $F = W \in \mathcal{K}_1(S_0)$) and $\mathrm{rank}(W) = \mathrm{rank}(F) - 1 \le d - 1 < d$, so $W \in \mathcal{K}_1(S_0)$ preserves the rank cap and $F = \mathrm{cl}(W \cup \{x\})$.
- **Steinitz Exchange:** We claim $S_0^+ \cap F \subseteq W$. Suppose for contradiction there exists $x' \in S_0^+ \cap (F \setminus W)$. Since $x' \in \mathrm{cl}(W \cup \{x\}) \setminus W$, the Steinitz exchange axiom implies $x \in \mathrm{cl}(W \cup \{x'\})$, whence $F = \mathrm{cl}(W \cup \{x\}) = \mathrm{cl}((A \setminus \{x\}) \cup \{x'\})$. Because $(A \setminus \{x\}) \cup \{x'\} \subseteq S_0^+$ has rank equal to $\mathrm{rank}(F) \le d$, this yields $F \in \mathcal{K}_1(S_0)$, a contradiction.
- **One-sided error stability ($\Delta = 1$):** Since $W \subseteq F$, every false positive of $W$ on $S^-$ (including any negative copies $(x, 0)$ in $S$) is also a false positive of $F$. Since $S_0^+ \cap F \subseteq W$ and $(x, 1)$ appears only once in $S$, $F$ covers at most one positive example of $S$ not covered by $W$ (namely the single removed record $(x, 1)$). Thus $\mathrm{err}_S(F) \ge \mathrm{err}_S(W) - 1$.
- **Multiplicity ($B = 1$):** Given $W \in \mathcal{K}_1(S_0)$ and the fixed removed point $x$, $F = \mathrm{cl}(W \cup \{x\})$ is uniquely determined.
- **Counting bound ($A = 1$):** Every flat of rank $r \in \{0, \dots, d\}$ in $\mathcal{K}_1(S)$ is spanned by an independent $r$-subset of $S^+$, giving at most $\binom{n}{r} \le \frac{n^r}{r!}$ candidates.
- **Realizability coverage & properness:** If $S$ is realizable by a flat $F^*$ of rank $\le d$, then $S^+ \subseteq F^*$, so $\mathrm{rank}(S^+) \le \mathrm{rank}(F^*) \le d$, hence $h^* := \mathrm{cl}(S^+) \in \mathcal{K}_1(S)$ satisfies $S^+ \subseteq h^* \subseteq F^*$ and $\mathrm{err}_S(h^*) = 0$. Every $F \in \mathcal{K}_1(S)$ has $\mathrm{rank}(F) \le d$, so the learner is proper.
Applying Theorem 2 (with $\varepsilon \in (0, 1]$ so the VC term $O(\frac{d\log(2/\alpha) + \log(2/\beta)}{\alpha})$ is absorbed) gives Part 1.

**Part 2 (Unions of $k$ Rank-$\le d$ Matroid Flats).** For $S_0 = S \setminus \{z\}$, again $\mathcal{K}_k(S) \setminus \mathcal{K}_k(S_0) = \emptyset$ unless $z = (x, 1)$ occurs once in $S$ with $x \notin S_0^+$. For any $H = (F_1, \dots, F_k) \in \mathcal{K}_k(S) \setminus \mathcal{K}_k(S_0)$, let $J = \{j \in [k] : F_j \notin \mathcal{K}_1(S_0)\}$ ($s := |J| \ge 1$). Define $\pi_x(H) = (W_1, \dots, W_k) \in \mathcal{K}_k(S_0)$ by taking $W_j$ to be the Part 1 parent of $F_j$ for $j \in J$ and $W_j = F_j$ for $j \notin J$.
- **Privacy:** We have $r(\pi_x(H)) = r(H) - s$. Since $S_0^+ \cap F_j \subseteq W_j$ and $W_j \subseteq F_j$ for every $j \in [k]$, we have $S_0^+ \cap \bigcup_j F_j = S_0^+ \cap \bigcup_j W_j$ and $\bigcup_j W_j \subseteq \bigcup_j F_j$, hence $\mathrm{err}_S(H) \ge \mathrm{err}_S(\pi_x(H)) - 1$ (note that false positives from mixing flats increase from $\pi_x(H)$ to $H$, which goes in the harmless direction). Given $H' = (W_1, \dots, W_k) \in \mathcal{K}_k(S_0)$ and $x$, each preimage $H$ with $|J| = s$ is uniquely determined by the $s$-subset $J \subseteq [k]$ expanded via $W_j \mapsto \mathrm{cl}(W_j \cup \{x\})$. Summing over all $H$ with $\pi_x(H) = H'$,
  $$\sum_{H : \pi_x(H) = H'} w_S(H) \le \sum_{s=1}^k \binom{k}{s} e^{\varepsilon' - \Lambda s} w_S(H') = e^{\varepsilon'}\big((1 + e^{-\Lambda})^k - 1\big) w_S(H').$$
  Since $k e^{-\Lambda} \le \frac{\delta}{2(e^\varepsilon + 1) e^{\varepsilon'}} < \frac{1}{4}$, the inequality $(1 + t)^k - 1 \le e^{kt} - 1 \le 2kt$ (valid for $0 \le kt \le 1$) gives $Z_{\mathrm{new}} \le \frac{\delta}{e^\varepsilon + 1} Z_{\mathrm{surv}}$. Unconditional substitution $(\varepsilon, \delta)$-DP for all $\varepsilon > 0, \delta \in (0, 1)$ then follows identically to Theorem 2, Part 1.
- **Growth-function uniform convergence (repaired):** By Sauer–Shelah–Perles, since $d_{\mathrm{VC}}(\mathcal{F}_{\le d}(M)) \le d$, for all $2n \ge d$ we have $\Pi_{\mathcal{F}_{\le d}(M)}(2n) \le \left(\frac{2en}{d}\right)^d$. Because each hypothesis in $\mathcal{F}_{k, \le d}(M)$ is the bitwise OR of $k$ hypotheses in $\mathcal{F}_{\le d}(M)$,
  $$\Pi_{\mathcal{F}_{k, \le d}(M)}(2n) \le \big(\Pi_{\mathcal{F}_{\le d}(M)}(2n)\big)^k \le \left(\frac{2en}{d}\right)^{kd}.$$
  Applying **Lemma 2**, $\Pr[\neg \mathcal{E}_{\mathrm{UC}}] \le 2 \left(\frac{2en}{d}\right)^{kd} e^{-3\alpha n / 200} \le \beta/2$ holds whenever $\frac{3\alpha n}{200} \ge kd \ln\!\left(\frac{2en}{d}\right) + \ln(4/\beta)$. Setting $x := \frac{n}{kd}$ and $u := \frac{3\alpha}{400} x$, using $\ln u \le u - 1$ gives $\ln(2ekx) = \ln\!\left(\frac{800 ek}{3\alpha}\right) + \ln u \le \ln\!\left(\frac{800 k}{3\alpha}\right) + u$, so it suffices that $u \ge \ln\!\left(\frac{800 k}{3\alpha}\right) + \frac{\ln(4/\beta)}{kd}$, i.e.,
  $$n_{\mathrm{UC}}(\mathcal{F}_{k, \le d}(M); \alpha, \beta/2) = O\!\left(\frac{kd \log(2k/\alpha) + \log(2/\beta)}{\alpha}\right)$$
  (which automatically satisfies $2n \ge d$ and $\alpha n \ge 32$, and avoids any $\log k \cdot \log(1/\alpha)$ product).
- **Multinomial counting & realizability coverage:** The number of tuples $(F_1, \dots, F_k) \in \mathcal{K}_k(S)$ of total rank $r \in \{0, \dots, kd\}$ is at most
  $$\sum_{\substack{r_1 + \dots + r_k = r \\ 0 \le r_j \le d}} \prod_{j=1}^k \binom{n}{r_j} \le \frac{n^r}{r!} \sum_{r_1 + \dots + r_k = r} \binom{r}{r_1, \dots, r_k} = \frac{(k n)^r}{r!}.$$
  If $S$ is realizable by $F_1^* \cup \dots \cup F_k^*$, then $h^* = (\mathrm{cl}(S^+ \cap F_1^*), \dots, \mathrm{cl}(S^+ \cap F_k^*)) \in \mathcal{K}_k(S)$ satisfies $\mathrm{err}_S(h^*) = 0$ and $r(h^*) \le kd$. Taking $R = kd$, $A = k$, and $u = e^\Lambda \ge \frac{n}{d} = \frac{kn}{R}$ in Theorem 2's utility proof gives conditional bad-output probability $\le e^{-\alpha\varepsilon n / 4}(eu)^{kd} \le \beta/2$, and for $\varepsilon \in (0, 1]$ the growth-function term $O\!\left(\frac{kd\log(2k/\alpha) + \log(2/\beta)}{\alpha}\right)$ is absorbed into $O\!\left(\frac{kd\log(k/\delta + k/(\alpha\varepsilon)) + \log(1/\beta)}{\alpha\varepsilon}\right)$. Post-processing $(F_1, \dots, F_k) \mapsto \mathbf{1}_{\bigcup_j F_j}$ preserves DP and yields a proper learner. $\blacksquare$

---

## 5. Updated Landscape and Remaining Open Directions

Combining our results with the December 2026 literature isolates the genuinely open questions around Open Problem #4:

1. **Worst-case $d_L$-dependence is settled at $\Theta(d_L \log d_L)$:** Moran–Yan (`arXiv:2610.23160`) and Stemmer–Tsfadia (`arXiv:2611.39890`, Theorem 1.1) establish that $O(d_L \log d_L)$ is tight even for total binary classes with $d_{\mathrm{VC}} \le 2$. Removing the $\log d_L$ factor in general is impossible, and VC-$2$ classes already realize the worst-case $d_L$-dependence.
2. **NST Open Question 2 ($\log |\mathcal{C}|$ gap at $d_{\mathrm{VC}} = 2$) remains wide open:** For finite total VC-$2$ classes, the best lower bound as a function of $|\mathcal{C}|$ is $\Omega(\log\log\log |\mathcal{C}|)$ (Stemmer–Tsfadia, Theorem 1.2), leaving an exponential gap to $O(\log |\mathcal{C}|)$.
   - **What Theorem 1a + Corollary 1 clarify:** Any lower-bound construction for VC-$2$ classes cannot rely on an integral (pairwise-conflict / unique-decoding) packing of size exceeding $\exp(O(\frac{1}{\alpha}\log\frac{e}{\alpha}))$, even with arbitrary per-concept distributions. Stronger lower bounds must therefore use either **fractional/measure packings** (large cover number / representation dimension or fractional clique number, as in lines over $\mathbb{F}_p^2$ and Alon–Moran–Schefler–Yehudayoff COLT'24) or **sample-level privacy tracing** (as in Stemmer–Tsfadia).
3. **Structured classes beating $\Theta(d_L \log d_L)$:** Theorem 3 shows that Steinitz exchange (rank-$\le d$ matroid flats and their $k$-unions) eliminates the ambient dimension and yields $O(kd \log(k/\delta + k/(\alpha\varepsilon)) / (\alpha\varepsilon))$ proper learning without a $\log d$ factor. Characterizing broader geometric or model-theoretic families that avoid the worst-case $\Theta(d_L \log d_L)$ penalty remains an attractive open direction.

---

## 6. Self-Adversarial Audit

1. **Totality of all concept classes:** Theorem 1a explicitly assumes $\mathcal{C} \subseteq \{0, 1\}^{\mathcal{X}}$ is total (used in Step 2 via Haussler's Packing Lemma on $\bar{D}_t$). Theorem 1b uses $(\mathrm{Thresh}_{q-1})^{\times v}$ (total binary). Theorem 3 uses flat indicators $\mathbf{1}_F$ and their $k$-unions (total binary).
2. **Sharpness and edge cases in Lemma 1 & Theorem 1a:**
   - Lemma 1's corrected implication $\Delta > 2\alpha \Rightarrow \alpha\text{-conflict} \Rightarrow \Delta > \alpha$ is sharp (verified analytically and numerically on the 2-point example $\Delta = 3/10 \le 2/5$ at $\alpha = 1/5$, plus 2,000 random trials).
   - Theorem 1a handles $v = 0$ ($M \le 1$), $v \ge 1$, and $\gamma \to 1$ via $\log(e/\gamma)$. Both the scalar peeling inequality (1) and the full one-step peeling recursion invariants (I1)–(I2) are verified numerically in `verify.py`.
   - Corollary 1 invokes Theorem 1a with $\gamma = \alpha$ (not $2\alpha$) and is strictly scoped to unique-decoding / integral packing reductions; all $\chi(G_\alpha)$-cover claims have been removed and refuted by explicit counterexamples.
3. **Edge cases in Theorems 2 & 3:**
   - **Privacy for all $\varepsilon > 0, \delta \in (0, 1)$ on non-realizable data:** Realizability is never used in Part 1 of Theorem 2 or Theorem 3. Duplicate records $(x, 1)$ leave $S_0^+ = S^+$ ($\mathcal{K}_{\mathrm{new}} = \emptyset$); contradictory labels $(x, 0)$ and loops only increase false positives in the harmless direction.
   - **Rank cap & properness:** Restricting $\mathcal{K}_1(S)$ to $\mathrm{rank}(A) \le d$ preserves parent closure ($\mathrm{rank}(W) = \mathrm{rank}(F) - 1 \le d - 1$) and ensures every output belongs to $\mathcal{F}_{\le d}(M)$ with zero ambient-dimension dependence.
   - **Sample complexity constants:** Theorem 2 uses $\max(\Delta, 1)$ and $\log(2 + A/(\alpha\varepsilon))$ so large $\varepsilon$ and $\Delta = 0$ are handled cleanly. Theorem 3 explicitly assumes $\varepsilon \in (0, 1]$ for the simplified sample bounds and uses Lemma 2's growth-function bound $\Pi_{\mathcal{F}_{k, \le d}}(2n) \le (2en/d)^{kd}$ to avoid any $\log k \cdot \log(1/\alpha)$ loss.

---

## 7. Verification Summary (`verify.py`)

Executed [`verify.py`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-04/verify.py) (exit 0, ~5.6 s):
- **Combinatorial Dimensions:** Computed exact VC, Dual VC, Littlestone, and Threshold dimensions across 10 canonical total classes (`Points_6`, `Thresh_7/15`, `Intervals_5`, `LowerHalfplanes(3x3/4x3)`, `PG(2,2)`, `PG(2,3)`, and linear subspaces over $\mathbb{F}_2^3$).
- **Lemma 1 & $\chi(G_\alpha)$ Counterexample Checks:** Verified the 2-point sharpness example ($\alpha = 0.2$, $\min_h \max(\mathrm{err}_1, \mathrm{err}_2) = 0.30 > 0.2$, $\Delta = 0.30 \in (0.2, 0.4]$), exact identity $\inf_h(\mathrm{err}_1 + \mathrm{err}_2) = \Delta$ and $(\Delta > 2\alpha \Rightarrow \text{conflict} \Rightarrow \Delta > \alpha)$ across 2,000 random trials, and the 3-point $\chi(G_{1/3}) = 1$ non-coverable example $\{000, 110, 101, 011\}$.
- **Exact LP, Peeling Recursion, and Theorem 1b Checks:** Solved exact LPs for $\gamma^*(\mathcal{C})$ on Thresholds ($1/\gamma^* = \log_2 M$ for $M \in \{2, 4, 8, 16\}$), Points, Intervals, `PG(2,q)`, and Cubes; verified inequality (1) across 200,000 random trials (`min(LHS - RHS) = 1.648e-06 >= 0`); verified **Theorem 1a's actual one-step peeling recursion** across 1,500 random instances (13,427 surviving pairs, worst I1 mass-drop slack `3.041e-02`, worst I2 overlap slack `0.000e+00`); verified Theorem 1b's Dyadic ECC construction achieving exact $\gamma = d_{\min}/(vk)$ for $v \in \{1, 2, 4, 6\}$.
- **Randomized & Adversarial Non-Realizable Hockey-Stick DP Audit (Exact $\varepsilon' = \varepsilon / 2$):** Audited exact hockey-stick divergence across 700 neighboring pairs (including 579 explicitly verified non-realizable pairs, plus deterministic contradictory-label / duplicate / loop instances) covering:
  - Linear subspaces ($k = 1$ on $\mathbb{F}_2^4, \mathbb{F}_2^5$ and $k = 2$ on $\mathbb{F}_2^3$) at $(\varepsilon, \delta) \in \{(1.0, 0.05), (0.3, 0.20), (3.0, 0.50), (1.0, 0.90)\}$: max substitution divergence `0.01327 <= 0.05` ($k=1, \delta=0.05$), `0.19488 <= 0.90` ($k=1, \delta=0.90$), `0.00669 <= 0.05` ($k=2, \delta=0.05$), `0.01171 <= 0.50` ($k=2, \varepsilon=3.0$).
  - Affine subspaces ($\dim \le 1$, rank $\le 2$ in the affine matroid on $\mathbb{F}_2^4$, $\varepsilon=1.0, \delta=0.05$, 62/80 non-realizable): max divergence `0.01327 <= 0.05`.
  - Graphic matroid with a self-loop and parallel edges (rank $\le 2$, $(\varepsilon, \delta) \in \{(1.0, 0.05), (3.0, 0.50)\}$, 140/160 non-realizable): max divergence `0.01327 <= 0.05` and `0.02316 <= 0.50`.
- **Empirical PAC Ambient-Invariance (Exact $\varepsilon' = \varepsilon / 2$, $k = 1$ and $k = 2$):** Tested $D \in \{4, 8, 12, 16\}$ ($|\mathcal{X}| = 16$ to $65{,}536$) for both Theorem 3.1 ($k = 1, d = 2$, fixed $n = 240$) and Theorem 3.2 ($k = 2, d = 2$ with hard cross-sum negatives inducing mixed-flat false positives, fixed $n = 600$): both achieved `mean true err = 0.00000` and `Pr[err <= 0.05] = 1.00` uniformly across all $D$.
