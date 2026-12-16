# Open Problem #1: Polynomial-Time Differentially Private Release of 2-Way, 3-Way, and $\omega(1)$-Way Marginals

**Verdict:** `PROVED (Major Partial / Tighter Bound)` — **Regime 1 ($k = 3$, sublinear sample complexity $n = o(d)$, $\ell_\infty$ error $\alpha = o(1)$, $\mathrm{poly}(d, n)$ time) is FULLY PROVED**, answering **Vadhan's Open Problem 7.9** (*The Complexity of Differential Privacy*, §7.3) in the affirmative, together with a $d^{1/4}$ sample-complexity improvement for all constant odd $k = 2r+1 \ge 3$ in $\ell_\infty$ error. As an immediate consequence of our core degree-4 (and degree-$4r$) SoS certificate, we also obtain **polynomial-time strong refutation of semi-random 3-XOR (and odd $k$-XOR) with $\tilde{O}_k(d^{k/2}/\varepsilon^2)$ constraints**, resolving the optimal $1/\varepsilon^2$ dependence at constant SoS degree (asked in Hsieh–Kothari–Mohanty, SODA 2023, Remark 4.2). Regime 2 ($k = \omega(1)$ with $n = \mathrm{poly}(d)$, Vadhan's Open Problem 7.8) and closing the $d^{3/4}$ vs. $d^{1/2}$ gap for $k = 3$ remain open; exact SoS and mechanism-specific barriers are characterized below.

---

## 1. Exact Problem Formulation & Corrected State-of-the-Art Audit

Let $D = (x_1, \dots, x_n) \in (\{-1, +1\}^d)^n$ (equivalently $(\{0,1\}^d)^n$ via $b \mapsto 2b - 1$). Two datasets $D, D'$ are *neighbors* if they differ in a single row. A **$k$-way marginal query** $q_{S, b}(D)$ is specified by a subset $S \subseteq [d]$ of size $|S| \le k$ and a pattern $b \in \{-1, +1\}^S$:
$$q_{S, b}(D) := \frac{1}{n} \sum_{i=1}^n \mathbf{1}\!\left[x_{i, j} = b_j \ \forall j \in S\right] = \frac{1}{2^{|S|}} \left(1 + \sum_{\emptyset \neq U \subseteq S} \left(\prod_{j \in U} b_j\right) \mu_U(D)\right),$$
where $\mu_U(D) := \frac{1}{n} \sum_{i=1}^n \prod_{j \in U} x_{i, j} \in [-1, 1]$ is the empirical parity on $U$. Let $\mathcal{Q}_{\le k} := \{U \subseteq [d] : 1 \le |U| \le k\}$ and $\mathcal{Q}_s := \{U \subseteq [d] : |U| = s\}$. Estimating every $\mu_U(D)$ ($U \in \mathcal{Q}_{\le k}$) to additive $\ell_\infty$ error $\alpha$ immediately answers every $k$-way marginal query $q_{S, b}(D)$ to $\ell_\infty$ error at most $(1 - 2^{-|S|})\alpha < \alpha$ (independent of $k$, with no $2^k$ loss).

### Careful Verification of Prior Bounds (Before vs. After)

A literature audit clarifies an important distinction between $k = 2$, $k = 3$, and $k = \omega(1)$:

1. **$k = 2$ was already resolved in Regime 1 by Dwork–Nikolov–Talwar (SoCG 2014 / DCG 2015, arXiv:1308.1385):**
   Building on the geometric projection framework of Nikolov–Talwar–Zhang (STOC 2013), DNT15 uses weighted Gaussian perturbation + projection onto the elliptope $\mathcal{E}_{d+1} = \{Y \succeq 0 : Y_{aa} = 1\}$. Grothendieck's inequality bounds the weighted Gaussian width by $O(\sqrt{d})$ for *every* query distribution $W$. Combining with Dwork–Rothblum–Vadhan (FOCS 2010) private boosting yields a $\mathrm{poly}(d, n)$-time $(\varepsilon, \delta)$-DP data structure answering all 2-way marginals to $\ell_\infty$ error $\alpha$ with sample complexity $n = \tilde{O}(\sqrt{d}\log(1/\delta) / (\varepsilon \alpha^2)) = o(d)$ (for $\alpha = \omega(d^{-1/4}\mathrm{polylog}(d))$).
2. **$k = 3$ in Regime 1 ($n = o(d)$ in $\ell_\infty$ error) — Vadhan's Open Problem 7.9 (2017) — was genuinely OPEN:**
   - Naive Gaussian mechanism requires $n = \tilde{O}(d^{3/2} / (\varepsilon \alpha))$.
   - Dwork–Nikolov–Talwar (2015) flattens the 3-tensor into a $d \times d^2$ matrix and applies Grothendieck's inequality, giving weighted width $O(d)$ and sample complexity $n = \tilde{O}(d / (\varepsilon \alpha^2)) = \tilde{\Omega}(d)$ — **not $o(d)$**.
   - Cohen-Addad, d'Orsi, Epasto, Mirrokni, and Zhong (*Perturb-and-Project: Differentially Private Similarities and Marginals*, ICML 2024, arXiv:2406.04868) used degree-4 Sum-of-Squares (SoS) certificates for **i.i.d. Gaussian tensors** to obtain $n = \tilde{O}(d^{3/4} / (\varepsilon \alpha^2))$ for **uniform average ($\ell_2$) error** over all 3-way marginals — **not** for arbitrary query distributions $W$ and **not** for worst-case ($\ell_\infty$) error.
   - Thaler–Ullman–Vadhan (ICALP 2012) runs in time $d^{O(\sqrt{k})}$ with $n = d^{O(\sqrt{k})}$, which gives no sublinear improvement for fixed $k = 3$ and remains super-polynomial for $k = \omega(1)$ (Vadhan's Open Problem 7.8).
3. **Connection to Semi-Random CSP Refutation:**
   Obtaining a degree-4 SoS Gaussian width bound $O(d^{3/4} \mathrm{polylog}(d))$ for **arbitrary** query distributions $W$ (not just uniform $W$) is mathematically equivalent to strongly refuting **semi-random 3-XOR** (arbitrary hypergraph structure, random signs) at the sharp $1/\varepsilon^2$ clause-complexity scaling. Prior semi-random 3-XOR refutation works achieved $m = \tilde{O}(d^{3/2} / \varepsilon^5)$ (Abascal–Guruswami–Kothari, SODA 2022; Guruswami–Kothari–Manohar, STOC 2022) and $m = \tilde{O}(d^{3/2} / \varepsilon^4)$ (Hsieh–Kothari–Mohanty, SODA 2023, Remark 4.2), leaving $1/\varepsilon^2$ open for odd arity. Our Lemma 1 resolves this $1/\varepsilon^2$ dependence at constant SoS degree via a truncated Matrix Bernstein argument on the single-slice Kronecker summands.

| Regime / $k$ | Naive Gaussian ($\ell_\infty$) | DNT15 ($\ell_\infty$, poly-time) | Cohen-Addad et al. 2024 (uniform $\ell_2$ only!) | **This Work ($\ell_\infty$, poly-time)** | Information-Theoretic (PMW, exp-time) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $k = 2$ | $\tilde{O}(d/\alpha)$ | $\tilde{O}(d^{1/2}/\alpha^2)$ | $\tilde{O}(d^{1/2}/\alpha^2)$ | $\tilde{O}(d^{1/2}/\alpha^2)$ | $\tilde{O}(d^{1/2}/\alpha^2)$ |
| **$k = 3$** | $\tilde{O}(d^{3/2}/\alpha)$ | $\tilde{O}(d/\alpha^2)$ *(not $o(d)$)* | $\tilde{O}(d^{3/4}/\alpha^2)$ *($\ell_2$ only)* | **$\tilde{O}(d^{3/4}/\alpha^2) = o(d)$** | $\tilde{O}(d^{1/2}/\alpha^2)$ |
| $k = 4$ | $\tilde{O}(d^2/\alpha)$ | $\tilde{O}(d/\alpha^2)$ | $\tilde{O}(d/\alpha^2)$ | $\tilde{O}(d/\alpha^2)$ | $\tilde{O}(d^{1/2}/\alpha^2)$ |
| **$k = 5$** | $\tilde{O}(d^{5/2}/\alpha)$ | $\tilde{O}(d^{3/2}/\alpha^2)$ | $\tilde{O}(d^{5/4}/\alpha^2)$ *($\ell_2$ only)* | **$\tilde{O}(d^{5/4}/\alpha^2)$** | $\tilde{O}(d^{1/2}/\alpha^2)$ |
| **Odd $k = 2r+1$** | $\tilde{O}(d^{k/2}/\alpha)$ | $\tilde{O}(d^{(k+1)/4}/\alpha^2)$ | $\tilde{O}(d^{k/4}/\alpha^2)$ *($\ell_2$ only)* | **$\tilde{O}_k(d^{k/4}/\alpha^2)$** | $\tilde{O}(k d^{1/2}/\alpha^2)$ |
| $k = \omega(1)$ | $d^{\Theta(k)}$ | $d^{\Theta(k)}$ | $d^{\Theta(k)}$ | Open (TUV12: $d^{O(\sqrt{k})}$) | $\tilde{O}(k d^{1/2}/\alpha^2)$ |

*(All sample complexities omit $1/\varepsilon$ and $\log(1/\delta)$ factors in the table; exact dependencies are stated in Theorems 1–3 below.)*

---

## 2. Main Results

Let $\mathcal{K}_{\mathrm{SoS}, 2\ell}^{(k)} \subset \mathbb{R}^{\mathcal{Q}_{\le k}}$ denote the **degree-$2\ell$ Sum-of-Squares relaxation** of the parity polytope $\mathrm{conv}\{(\prod_{j \in U} y_j)_{U \in \mathcal{Q}_{\le k}} : y \in \{-1, +1\}^d\}$:
$$\mathcal{K}_{\mathrm{SoS}, 2\ell}^{(k)} := \left\{\left(\tilde{\mathbb{E}}\!\left[\prod_{j \in U} y_j\right]\right)_{U \in \mathcal{Q}_{\le k}} : \tilde{\mathbb{E}} \text{ is a degree-}2\ell \text{ pseudoexpectation on } \mathbb{R}[y_1, \dots, y_d] \text{ satisfying } \{y_i^2 = 1 \ \forall i \in [d]\}\right\}.$$
Equivalently, $Y \in \mathcal{K}_{\mathrm{SoS}, 2\ell}^{(k)}$ iff there exists a PSD moment matrix $M \in \mathbb{S}_+^N$ indexed by subsets $I, J \subseteq [d]$ of size $\le \ell$ (so $N = \sum_{s=0}^\ell \binom{d}{s} = O(d^\ell)$) such that $M_{\emptyset, \emptyset} = 1$, $M_{I, J}$ depends only on the symmetric difference $I \oplus J$, and $Y_U = M_{I, J}$ whenever $I \oplus J = U$. Throughout, we write $\log d := \ln(2d)$ inside asymptotic expressions (so $\log d > 1$ for every $d \ge 2$).

### Theorem 1 (Uniform Weighted Degree-4 SoS Gaussian Width for Arbitrary Distributions on $\mathcal{Q}_{\le 3}$)
*There exists an absolute constant $C_1 > 0$ such that for every integer $d \ge 2$, every probability distribution $W$ on $\mathcal{Q}_{\le 3} = \{U \subseteq [d] : 1 \le |U| \le 3\}$ ($\sum_{U \in \mathcal{Q}_{\le 3}} W_U = 1$, $W_U \ge 0$), and independent centered Gaussian random variables $\widetilde{G}_U \sim \mathcal{N}(0, W_U)$,*
$$\mathbb{E}_{\widetilde{G}}\!\left[\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{U \in \mathcal{Q}_{\le 3}} \widetilde{G}_U Y_U\right] \le C_1 \, d^{3/4} \log^3 d.$$

### Corollary 1 (Polynomial-Time Strong Refutation of Semi-Random 3-XOR with $1/\varepsilon^2$ Clause Complexity)
*Let $\mathcal{I} = (H, \xi)$ be a semi-random 3-XOR instance on $d \ge 3$ Boolean variables, consisting of an **arbitrary** sequence of $m$ hyperedges $H = (e_1, \dots, e_m)$ with $e_r \in \binom{[d]}{3}$ (allowing arbitrary edge multiplicities) and independent uniform signs $\xi_1, \dots, \xi_m \in \{-1, +1\}$. Define the degree-4 SoS refutation value*
$$\mathrm{alg}(\mathcal{I}) := \frac{1}{2} + \frac{1}{2m} \sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{r=1}^m \xi_r Y_{e_r}.$$
*Then $\mathrm{alg}(\mathcal{I}) \ge \mathrm{val}(\mathcal{I}) := \max_{y \in \{-1, +1\}^d} \frac{1}{m}\sum_{r=1}^m \mathbf{1}[\prod_{i \in e_r} y_i = \xi_r]$ holds deterministically, $\mathrm{alg}(\mathcal{I})$ can be upper-bounded to additive error $\varepsilon/2$ in $\mathrm{poly}(d, \log(1/\varepsilon))$ time via SDP, and there exist absolute constants $C_{\mathrm{simp}}, C_{\mathrm{multi}} > 0$ such that for every $\varepsilon \in (0, 1/2)$ and $\delta_{\mathrm{fail}} \in (0, 1)$, $\Pr_\xi[\mathrm{alg}(\mathcal{I}) \le \frac{1}{2} + \varepsilon] \ge 1 - \delta_{\mathrm{fail}}$ whenever:*
1. *(Simple hypergraph $H \subseteq \binom{[d]}{3}$)* $m \ge C_{\mathrm{simp}} \cdot \dfrac{d^{3/2} \log^5 d + \ln(1/\delta_{\mathrm{fail}})}{\varepsilon^2}$;
2. *(Arbitrary multi-hypergraph $H$)* $m \ge C_{\mathrm{multi}} \cdot \dfrac{d^{3/2} \log^6 d + \ln(1/\delta_{\mathrm{fail}})}{\varepsilon^2}$.

*(Note: This resolves the optimal $1/\varepsilon^2$ dependence for polynomial-time / constant-degree-4 SoS strong refutation of semi-random 3-XOR, improving on $1/\varepsilon^5$ in AGK'22 / GKM'22 and $1/\varepsilon^4$ in HKM'23. It applies to the constant-degree SoS end of the trade-off and does not address the super-constant Kikuchi hierarchy trade-off.)*

### Theorem 2 ($\mathrm{poly}(d, n)$-Time $(\varepsilon, \delta)$-DP Release of All 3-Way Marginals in $\ell_\infty$ Error with $n = o(d)$)
*There exists an absolute constant $C_2 > 0$ and an $(\varepsilon, \delta)$-differentially private algorithm $\mathcal{A}$ (for $\varepsilon \in (0, 1]$, $\delta \in (0, 1/4)$) that, given $D \in (\{-1, +1\}^d)^n$ ($d \ge 2$), $\alpha \in (0, 1)$, and $\beta \in (0, 1/2)$, runs in time $\mathrm{poly}(d, n, \log(1/\beta))$ and outputs a data structure of size $O(d^3 \log d)$ (evaluating any 3-way marginal query in $O(\log d)$ time) which answers **all** 3-way marginal queries simultaneously to additive $\ell_\infty$ error at most $\alpha$ with probability at least $1 - \beta$, whenever*
$$n \ge C_2 \cdot \frac{d^{3/4} \log^{9/2} d \sqrt{\log(1/\delta)} + d^{3/4} \log^{7/2} d \, L_\delta + \log^{3/2} d \sqrt{\log((\log d)/\beta)} \, L_\delta}{\varepsilon \alpha^2},$$
*where $L_\delta := \sqrt{\log(1/\delta) \log((\log d)/\delta)}$ (note $L_\delta = \Theta(\log(1/\delta))$ whenever $\delta \le 1/\log d$). In particular, for every $\alpha = \omega\!\left(d^{-1/8} \log^{9/4} d \, \varepsilon^{-1/2} L_\delta^{1/2}\right)$ (e.g., $\alpha = 1/\mathrm{polylog}(d)$ or $\alpha = d^{-1/10}$), $\mathcal{A}$ achieves **sublinear sample complexity $n = o(d)$** in $\mathrm{poly}(d, n)$ time, affirmatively resolving Vadhan's Open Problem 7.9.*

### Theorem 3 (Extension to All Constant Odd $k = 2r + 1$)
*There exists an absolute constant $C_0 > 0$ such that for every odd integer $k = 2r + 1 \ge 3$ and every $d \ge 2$, using the degree-$4r$ SoS relaxation $\mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}$ gives:*
1. *(Weighted SoS Width)* *For every probability distribution $W$ on $\mathcal{Q}_{\le k}$ and independent $\widetilde{G}_U \sim \mathcal{N}(0, W_U)$,*
   $$\mathbb{E}_{\widetilde{G}}\!\left[\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}} \langle \widetilde{G}, Y \rangle\right] \le C_0 \, k^3 e^k \, d^{k/4} \log^3 d.$$
2. *(Semi-Random Odd $k$-XOR Refutation)* *Degree-$4r$ SoS strongly refutes semi-random $k$-XOR on any multi-hypergraph of $m$ clauses in $\binom{[d]}{k}$ in time $d^{O(k)} \mathrm{poly}(\log(1/\varepsilon))$ with probability $\ge 1 - \delta_{\mathrm{fail}}$ whenever $m \ge C_0' \cdot \frac{k^6 e^{2k} d^{k/2} \log^6 d + \ln(1/\delta_{\mathrm{fail}})}{\varepsilon^2}$ (and $m \ge C_0'' \cdot \frac{k^5 e^k d^{k/2} \log^5 d + \ln(1/\delta_{\mathrm{fail}})}{\varepsilon^2}$ for simple hypergraphs).*
3. *(Worst-Case $\ell_\infty$ DP Release)* *A $d^{O(k)} \mathrm{poly}(n, \log(1/\beta))$-time $(\varepsilon, \delta)$-DP data structure answering all $k$-way marginals to $\ell_\infty$ error $\alpha$ with probability $\ge 1 - \beta$ whenever*
   $$n \ge C_0''' \cdot \frac{k^{9/2} e^k d^{k/4} \log^{9/2} d \sqrt{\log(1/\delta)} + k^{7/2} e^k d^{k/4} \log^{7/2} d \, L_{\delta, k} + k^{3/2} \log^{3/2} d \sqrt{\log((k\log d)/\beta)} \, L_{\delta, k}}{\varepsilon \alpha^2},$$
   *where $L_{\delta, k} := \sqrt{\log(1/\delta)\log((k\log d)/\delta)}$. For every fixed odd $k \ge 3$, this improves Dwork–Nikolov–Talwar (2015) by a full factor of $d^{1/4}$ and upgrades Cohen-Addad et al. (ICML 2024) from uniform $\ell_2$ error to worst-case $\ell_\infty$ error.*

---

## 3. Complete Self-Contained Proof of Theorem 1 & Corollary 1

### Step 1: Reduction to Simple Tripartite 3-Uniform Hypergraphs with Rademacher Signs

Split $\mathcal{Q}_{\le 3} = \mathcal{Q}_1 \sqcup \mathcal{Q}_2 \sqcup \mathcal{Q}_3$ by cardinality $|U|$. By subadditivity of $\sup$:
$$\mathbb{E}\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \langle \widetilde{G}, Y \rangle \le \sum_{s=1}^3 \mathbb{E}\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{U \in \mathcal{Q}_s} \widetilde{G}_U Y_U.$$

- **Degree 1 ($s = 1$):** Every $Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}$ satisfies $|Y_{\{a\}}| \le \sqrt{M_{\{a\},\{a\}} M_{\emptyset,\emptyset}} = 1$. Hence
  $$\mathbb{E}\sup_Y \sum_{a=1}^d \widetilde{G}_{\{a\}} Y_{\{a\}} \le \sum_{a=1}^d \mathbb{E}[|\widetilde{G}_{\{a\}}|] \le \sum_{a=1}^d \sqrt{W_{\{a\}}} \le \sqrt{d \sum_a W_{\{a\}}} \le \sqrt{d}.$$

- **Degree 2 ($s = 2$):** For any $Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}$, the $(d \times d)$ submatrix $(M_{\{a\}, \{b\}})_{a,b \in [d]}$ is PSD with diagonal $1$, so $Y_{\{a, b\}} = \langle u_a, u_b \rangle$ for unit vectors $u_a \in \mathbb{R}^N$. By Grothendieck's inequality (with real constant $K_G < 1.783$),
  $$\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{a < b} \widetilde{G}_{\{a, b\}} Y_{\{a, b\}} \le K_G \max_{u, v \in \{-1, +1\}^d} \sum_{a < b} \widetilde{G}_{\{a, b\}} u_a v_b.$$
  For each fixed $(u, v) \in \{-1, +1\}^{2d}$, the sum is centered Gaussian with variance $\sum_{a < b} W_{\{a, b\}} \le 1$. By the standard Gaussian maximum bound over $2^{2d}$ pairs, $\mathbb{E}\sup_{Y} \sum_{U \in \mathcal{Q}_2} \widetilde{G}_U Y_U \le K_G \sqrt{2 \ln(2^{2d})} = O(\sqrt{d})$.

- **Degree 3 ($s = 3$) — Tripartite Decoupling:** Assign each $i \in [d]$ independently and uniformly to $c(i) \in \{1, 2, 3\}$, and define $S_r := \{i \in [d] : c(i) = r\}$. For any fixed $U \in \binom{[d]}{3}$, the probability that $U$ has exactly one element in each of $S_1, S_2, S_3$ is $3!/3^3 = 2/9$. Therefore,
  $$\sum_{U \in \mathcal{Q}_3} \widetilde{G}_U Y_U = \frac{9}{2} \, \mathbb{E}_{S_1, S_2, S_3}\!\left[\sum_{(a, b, c) \in S_1 \times S_2 \times S_3} \widetilde{G}_{\{a, b, c\}} Y_{\{a, b, c\}}\right],$$
  and moving $\sup$ inside $\mathbb{E}_{S_1, S_2, S_3}$ gives
  $$\mathbb{E}_{\widetilde{G}}\sup_{Y} \sum_{U \in \mathcal{Q}_3} \widetilde{G}_U Y_U \le \frac{9}{2} \, \mathbb{E}_{S_1, S_2, S_3} \mathbb{E}_{\widetilde{G}}\sup_{Y} \sum_{(a,b,c) \in S_1 \times S_2 \times S_3} \widetilde{G}_{\{a,b,c\}} Y_{\{a,b,c\}}.$$
  Fix any partition $(S_1, S_2, S_3)$. Because $S_1, S_2, S_3$ are pairwise disjoint, every $(a,b,c) \in S_1 \times S_2 \times S_3$ maps to a distinct unordered triple $\{a,b,c\}$, so the Gaussians $\widetilde{G}_{abc} := \widetilde{G}_{\{a,b,c\}} \sim \mathcal{N}(0, W_{abc})$ are **mutually independent** with $\sum_{(a,b,c) \in S_1 \times S_2 \times S_3} W_{abc} \le 1$.

- **Dyadic Weight Bucketing & Integral Gaussian-to-Rademacher Reduction:**
  Partition $S_1 \times S_2 \times S_3$ into a tail set $E_{\mathrm{tail}} := \{(a,b,c) : W_{abc} \le d^{-5}\}$ and $R := \lceil 5 \log_2 d \rceil$ dyadic buckets
  $$E_r := \left\{(a,b,c) \in S_1 \times S_2 \times S_3 : W_{abc} \in (2^{-(r+1)}, 2^{-r}]\right\}, \qquad r = 0, 1, \dots, R-1.$$
  On $E_{\mathrm{tail}}$, $|Y_{\{a,b,c\}}| = |M_{\{a,b\},\{c\}}| \le \sqrt{M_{\{a,b\},\{a,b\}} M_{\{c\},\{c\}}} = 1$ gives
  $$\mathbb{E}\sup_Y \sum_{e \in E_{\mathrm{tail}}} \widetilde{G}_e Y_e \le \sum_{e \in E_{\mathrm{tail}}} \sqrt{W_e} \le d^3 \cdot d^{-5/2} = \sqrt{d}.$$
  On each bucket $E_r$, let $m_r := |E_r|$ and $w_r := \sum_{e \in E_r} W_e \ge m_r 2^{-(r+1)}$ (so $\sum_r w_r \le 1$ and $2^{-r} \le 2 w_r / m_r$ whenever $m_r \ge 1$). Write $\widetilde{G}_e = \sqrt{2^{-r}} \cdot a_e \cdot \xi_e$ where $\xi_e := \mathrm{sgn}(\widetilde{G}_e) \in \{-1, +1\}$ are i.i.d. Rademacher signs independent of the nonnegative magnitudes $a_e := \sqrt{W_e / 2^{-r}} |g_e|$ ($g_e \sim \mathcal{N}(0,1)$ i.i.d., so $a_e \le |g_e|$). Using the exact identity $a_e = \int_0^\infty \mathbf{1}[a_e \ge t]\,dt$:
  $$\mathbb{E}_{\widetilde{G}}\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{e \in E_r} \widetilde{G}_e Y_e \le \sqrt{2^{-r}} \, \mathbb{E}_{|g|} \int_0^\infty \left(\mathbb{E}_\xi \sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{e \in E_{r, t}} \xi_e Y_e\right) dt,$$
  where $E_{r, t} := \{e \in E_r : a_e \ge t\} \subseteq E_r$ depends only on $|g|$ and is therefore independent of $\xi$. Suppose **Lemma 1 (below)** proves that for *every* tripartite simple hypergraph $E \subseteq S_1 \times S_2 \times S_3$ with $m = |E| \ge 0$ edges,
  $$\mathbb{E}_\xi \sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{e \in E} \xi_e Y_e \le B_0 \cdot \sqrt{m} \cdot d^{3/4} \log^{5/2} d. \tag{$\star$}$$
  Then applying $(\star)$ to $E_{r, t}$, interchanging $\mathbb{E}_{|g|}$ and $\int_0^\infty$ by Tonelli's theorem, and applying Jensen's inequality $\mathbb{E}[\sqrt{|E_{r,t}|}] \le \sqrt{\mathbb{E}[|E_{r,t}|]} \le \sqrt{m_r \Pr[|g| \ge t]}$ yields:
  $$\mathbb{E}_{\widetilde{G}}\sup_Y \sum_{e \in E_r} \widetilde{G}_e Y_e \le \sqrt{2^{-r}} B_0 d^{3/4} \log^{5/2} d \cdot \sqrt{m_r} \underbrace{\int_0^\infty \sqrt{\Pr[|g| \ge t]}\,dt}_{C_g \approx 1.3038 < 2} \le 2\sqrt{2} \, B_0 \, d^{3/4} \log^{5/2} d \cdot \sqrt{w_r}.$$
  Summing over $r = 0, \dots, R-1$ and applying Cauchy–Schwarz ($\sum_{r=0}^{R-1} \sqrt{w_r} \le \sqrt{R \sum_r w_r} \le \sqrt{R} = O(\sqrt{\log d})$) gives
  $$\mathbb{E}_{\widetilde{G}}\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \langle \widetilde{G}, Y \rangle \le O\!\left(d^{3/4} \log^3 d\right),$$
  completing Theorem 1 once we prove Lemma 1.

---

### Step 2: Proof of Lemma 1 (Degree-4 SoS Bound for Arbitrary Simple 3-Uniform Hypergraphs)

**Lemma 1.** *There is an absolute constant $B_0 > 0$ such that for every integer $d \ge 2$, any pairwise disjoint subsets $S_1, S_2, S_3 \subseteq [d]$, any subset $E \subseteq S_1 \times S_2 \times S_3$ with $m = |E| \ge 0$ edges, and i.i.d. Rademacher signs $\xi_e \in \{-1, +1\}$ ($e \in E$),*
$$\mathbb{E}_\xi \sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{(a,b,c) \in E} \xi_{abc} Y_{\{a,b,c\}} \le B_0 \sqrt{m} \, d^{3/4} \log^{5/2} d.$$

**Proof.** If $m \le d^{3/2}$ (including $m = 0$), then $|Y_{\{a,b,c\}}| \le 1$ gives the trivial bound $\sum_{e \in E} \xi_e Y_e \le m \le \sqrt{m} \, d^{3/4}$. Assume henceforth that $m > d^{3/2}$ (which also forces $d \ge 3$, since $E$ is nonempty), and define the pair-degree and vertex-degree thresholds:
$$D := \frac{m}{d^{3/2}} > 1, \qquad L := \frac{m}{d^{1/2}}.$$

#### Part A: Minimal Disjoint Peeling of Heavy Mode-1 Pairs and Heavy Mode-2/3 Vertices (via Degree-4 Grothendieck)
Let $\Delta_{12}(a, b) := |\{c \in S_3 : (a,b,c) \in E\}|$ and $\Delta_{13}(a,c) := |\{b \in S_2 : (a,b,c) \in E\}|$. Define:
- $P_{12} := \{(a, b) \in S_1 \times S_2 : \Delta_{12}(a, b) > D\}$, so $|P_{12}| < m / D = d^{3/2}$;
- $P_{13} := \{(a, c) \in S_1 \times S_3 : \Delta_{13}(a, c) > D\}$, so $|P_{13}| < m / D = d^{3/2}$.

Partition $E$ disjointly into $E_{P12} := \{(a,b,c) \in E : (a,b) \in P_{12}\}$, $E_{P13} := \{(a,b,c) \in E \setminus E_{P12} : (a,c) \in P_{13}\}$, and $E_{\mathrm{mid}} := E \setminus (E_{P12} \cup E_{P13})$.

For $E_{P12}$: for any $Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}$ with degree-4 moment matrix $M \succeq 0$, the rows/columns indexed by the $|P_{12}|$ degree-2 monomials $\{y_a y_b : (a,b) \in P_{12}\}$ and the $|S_3| \le d$ degree-1 monomials $\{y_c : c \in S_3\}$ form a PSD principal submatrix with all diagonal entries equal to $1$ (since $\tilde{\mathbb{E}}[y_a^2 y_b^2] = 1$). Hence there exist unit vectors $U_{(a,b)}, V_c$ with $Y_{\{a,b,c\}} = \tilde{\mathbb{E}}[(y_a y_b) y_c] = \langle U_{(a,b)}, V_c \rangle$. By Grothendieck's inequality:
$$\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{(a,b,c) \in E_{P12}} \xi_{abc} Y_{\{a,b,c\}} \le K_G \max_{u \in \{\pm 1\}^{|P_{12}|}, v \in \{\pm 1\}^{|S_3|}} \sum_{(a,b,c) \in E_{P12}} \xi_{abc} u_{(a,b)} v_c.$$
For each fixed $(u, v)$, the sum is sub-Gaussian with variance proxy $|E_{P12}| \le m$. By the standard sub-Gaussian maximum inequality over $K = 2^{|P_{12}| + |S_3|} \le 2^{d^{3/2} + d}$ sign pairs,
$$\mathbb{E}_\xi \sup_{Y} \sum_{e \in E_{P12}} \xi_e Y_e \le K_G \sqrt{2 m \ln(2^{d^{3/2} + d})} \le K_G \sqrt{4 \ln 2} \cdot \sqrt{m} \, d^{3/4} = O\!\left(\sqrt{m} \, d^{3/4}\right).$$
An identical bound holds for $E_{P13}$.

Next, on $E_{\mathrm{mid}}$ (which has $|E_{\mathrm{mid}}| \le m$), define the heavy vertex sets in modes 2 and 3 only:
$$V_2 := \{b \in S_2 : \deg_{E_{\mathrm{mid}}}(b) > L\}, \qquad V_3 := \{c \in S_3 : \deg_{E_{\mathrm{mid}}}(c) > L\},$$
each of size $|V_2|, |V_3| < m / L = d^{1/2}$. Partition $E_{\mathrm{mid}}$ disjointly into $E_{V2} := \{(a,b,c) \in E_{\mathrm{mid}} : b \in V_2\}$, $E_{V3} := \{(a,b,c) \in E_{\mathrm{mid}} \setminus E_{V2} : c \in V_3\}$, and the residue $E' := E_{\mathrm{mid}} \setminus (E_{V2} \cup E_{V3})$.

For each fixed $b \in V_2$, let $E_{V2, b} := \{(a, c) : (a, b, c) \in E_{V2}\}$. For any $Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}$, the $(|S_1| + |S_3|) \times (|S_1| + |S_3|)$ moment submatrix of $\{y_a y_b : a \in S_1\} \cup \{y_c : c \in S_3\}$ is PSD with diagonal $1$, so Grothendieck's inequality and the sub-Gaussian maximum bound over $2^{|S_1| + |S_3|} \le 2^d$ sign pairs yield:
$$\mathbb{E}_\xi \sup_{Y} \sum_{(a, c) \in E_{V2, b}} \xi_{abc} Y_{\{a, b, c\}} \le K_G \sqrt{2 |E_{V2, b}| d \ln 2}.$$
Summing over $b \in V_2$ and applying Cauchy–Schwarz:
$$\mathbb{E}_\xi \sup_{Y} \sum_{e \in E_{V2}} \xi_e Y_e \le K_G \sqrt{2 d \ln 2} \sum_{b \in V_2} \sqrt{|E_{V2, b}|} \le K_G \sqrt{2 d \ln 2} \sqrt{|V_2| \sum_{b \in V_2} |E_{V2, b}|} \le O\!\left(\sqrt{m} \, d^{3/4}\right).$$
An identical bound holds for $E_{V3}$ (pairing $\{y_a y_c : a \in S_1\}$ with $\{y_b : b \in S_2\}$).

*(Remark: Notice that heavy $(b, c)$ pairs and heavy mode-1 vertices $a \in S_1$ do **not** need to be peeled; Parts B–C below use only the four degree bounds just established, mirroring the general odd-$k$ proof in Section 5.)*

The remaining hypergraph $E' \subseteq S_1 \times S_2 \times S_3$ satisfies $|E'| \le m$, **$\Delta_{12, E'}(a, b) \le D$ and $\Delta_{13, E'}(a, c) \le D$** for all pairs, and **$\deg_{2, E'}(b) \le L$ and $\deg_{3, E'}(c) \le L$** for all $b \in S_2, c \in S_3$.

#### Part B: Mode-1 Degree Bucketing and Degree-4 SoS Cauchy–Schwarz
Partition the active vertices $\{a \in S_1 : \deg_{E'}(a) \ge 1\}$ into at most $J := \lceil 2 \log_2 d \rceil + 1$ dyadic buckets:
$$A_j := \left\{a \in S_1 : 2^{j-1} < \deg_{E'}(a) \le 2^j\right\} \quad (j \ge 1), \qquad A_0 := \{a \in S_1 : \deg_{E'}(a) = 1\}.$$
Let $E_j := \{(a,b,c) \in E' : a \in A_j\}$, $s_j := |A_j| \le d$, and $m_j := |E_j| \le m$. Because every $a \in A_j$ has degree within a factor of $2$ of $2^j$, we have $m_j \ge s_j \cdot 2^{j-1}$ (for $j \ge 1$; exact equality $m_0 = s_0$ for $j = 0$), and hence:
$$\sum_{a \in A_j} \deg_{E_j}(a)^2 \le s_j \cdot (2^j)^2 \le \frac{4 m_j^2}{s_j}. \tag{1}$$

Fix a bucket $j$ with $s_j \ge 1$ and write $F_j(y) := \sum_{(a,b,c) \in E_j} \xi_{abc} y_a y_b y_c$. For each $a \in A_j$, let $p_a(y) := \sum_{(b,c) \in E_{j,a}} \xi_{abc} y_b y_c$ (a degree-2 polynomial). For any degree-4 pseudoexpectation $\tilde{\mathbb{E}}$ satisfying $\{y_i^2 = 1\}$, $\sum_{a \in A_j} (t y_a - p_a(y))^2$ is a degree-4 Sum of Squares for every $t \in \mathbb{R}$, so its discriminant gives SoS Cauchy–Schwarz:
$$\tilde{\mathbb{E}}[F_j(y)]^2 = \left(\sum_{a \in A_j} \tilde{\mathbb{E}}[y_a p_a(y)]\right)^2 \le \left(\sum_{a \in A_j} \tilde{\mathbb{E}}[y_a^2]\right) \left(\sum_{a \in A_j} \tilde{\mathbb{E}}[p_a(y)^2]\right)$$
$$= s_j \, \tilde{\mathbb{E}}\!\left[\sum_{b, b' \in S_2} \sum_{c, c' \in S_3} \left(\sum_{a \in A_j} \xi_{abc} \xi_{ab'c'} \mathbf{1}[(a,b,c), (a,b',c') \in E_j]\right) y_b y_{b'} y_c y_{c'}\right].$$
Split the double sum over $(b, b') \in S_2^2$ and $(c, c') \in S_3^2$ into the four disjoint cases:
$$\tilde{\mathbb{E}}[F_j(y)]^2 \le Q_1^{(j)} + Q_2^{(j)} + Q_3^{(j)} + Q_4^{(j)},$$
corresponding to (1) $b = b', c = c'$; (2) $b = b', c \neq c'$; (3) $b \neq b', c = c'$; and (4) $b \neq b', c \neq c'$.

- **Term 1 ($b = b', c = c'$):** Modulo $\{y_b^2 = y_c^2 = 1\}$, $Q_1^{(j)} = s_j \sum_{(a,b,c) \in E_j} \xi_{abc}^2 = s_j m_j \le d m$.

- **Term 2 ($b = b', c \neq c'$):** Modulo $\{y_b^2 = 1\}$, $Q_2^{(j)} = s_j \, \tilde{\mathbb{E}}[y_{S_3}^\top M^{(3)} y_{S_3}] \le s_j |S_3| \|M^{(3)}\|_{\mathrm{op}} \le s_j d \|M^{(3)}\|_{\mathrm{op}}$, where $M^{(3)} = \sum_{a \in A_j, b \in S_2} X_{ab}$, $X_{ab} := u_{ab} u_{ab}^\top - \mathrm{diag}(u_{ab} u_{ab}^\top)$, and $(u_{ab})_c := \xi_{abc}\mathbf{1}[(a,b,c) \in E_j]$.
  Because $E_j$ is tripartite, the matrices $\{X_{ab}\}$ are **mutually independent** and mean-zero. On the support of $u_{ab}$ of size $k = \Delta_{12, E_j}(a, b)$, $X_{ab}$ is orthogonally similar (via diagonal sign conjugation) to $J_k - I_k$, whose eigenvalues are $k - 1$ (multiplicity $1$) and $-1$ (multiplicity $k - 1$), and $0$ when $k \le 1$; hence deterministically $\|X_{ab}\|_{\mathrm{op}} = \max(\Delta_{12, E_j}(a, b) - 1, 0) \le D$. Moreover, $\mathbb{E}[X_{ab}^2]$ is diagonal with $(c, c)$-entry $\mathbf{1}[(a,b,c) \in E_j] \max(\Delta_{12, E_j}(a,b) - 1, 0) \le D \cdot \mathbf{1}[(a,b,c) \in E_j]$. Summing over $(a,b)$ gives variance parameter
  $$\sigma_3^2 := \left\|\sum_{a, b} \mathbb{E}[X_{ab}^2]\right\|_{\mathrm{op}} \le D \cdot \max_{c \in S_3} \deg_{3, E_j}(c) \le D \cdot L = \frac{m}{d^{3/2}} \cdot \frac{m}{d^{1/2}} = \frac{m^2}{d^2}.$$
  By Tropp's Matrix Bernstein inequality (2015, Theorem 6.1.1),
  $$\mathbb{E}[\|M^{(3)}\|_{\mathrm{op}}] \le \sqrt{2 \sigma_3^2 \ln(2d)} + \frac{D}{3}\ln(2d) \le \frac{m}{d}\sqrt{2\ln(2d)} + \frac{m}{3 d^{3/2}}\ln(2d) = O\!\left(\frac{m}{d}\sqrt{\log d}\right),$$
  hence $\mathbb{E}[Q_2^{(j)}] \le s_j d \left(\frac{m}{d}\sqrt{2\ln(2d)} + \frac{m}{3 d^{3/2}}\ln(2d)\right) = O(d m \sqrt{\log d}) \ll m d^{3/2}$.

- **Term 3 ($b \neq b', c = c'$):** By exact symmetry with Term 2 (using $\Delta_{13, E_j}(a,c) \le D$ and $\deg_{2, E_j}(b) \le L$), $\mathbb{E}[Q_3^{(j)}] \le O(d m \sqrt{\log d}) \ll m d^{3/2}$.

#### Part C: Term 4 ($b \neq b', c \neq c'$) via Variance-Bucketed Row/Column Matrix Bernstein
Let $\mathcal{I}_2 := \{(b, b') \in S_2^2 : b \neq b'\}$ and $\mathcal{I}_3 := \{(c, c') \in S_3^2 : c \neq c'\}$, and define the $|\mathcal{I}_2| \times |\mathcal{I}_3|$ matrix
$$N_{\mathrm{off}} := \sum_{a \in A_j} B^{(a)}, \qquad B^{(a)}_{(b,b'), (c,c')} := \xi_{abc} \xi_{ab'c'} \mathbf{1}[(a,b,c), (a,b',c') \in E_j].$$
For each $(b, b') \in \mathcal{I}_2$ and $(c, c') \in \mathcal{I}_3$, define the deterministic (depending only on $E_j$, not on $\xi$) row/column variance profiles:
$$V_1(b, b') := \sum_{a \in A_j} \Delta_{12, E_j}(a, b) \Delta_{12, E_j}(a, b'), \qquad V_2(c, c') := \sum_{a \in A_j} \Delta_{13, E_j}(a, c) \Delta_{13, E_j}(a, c').$$
By (1), the total variance mass satisfies
$$\sum_{(b, b') \in \mathcal{I}_2} V_1(b, b') \le \sum_{a \in A_j} \left(\sum_{b \in S_2} \Delta_{12, E_j}(a, b)\right)^2 = \sum_{a \in A_j} \deg_{E_j}(a)^2 \le \frac{4 m_j^2}{s_j}, \tag{2}$$
and identically $\sum_{(c, c') \in \mathcal{I}_3} V_2(c, c') \le \frac{4 m_j^2}{s_j}$.

Set the baseline average variance $\Lambda_0 := \frac{m_j^2}{s_j d^2}$. Partition $\mathcal{I}_2$ into dyadic row buckets $R_0 := \{(b, b') \in \mathcal{I}_2 : V_1(b, b') \le \Lambda_0\}$ and
$$R_p := \left\{(b, b') \in \mathcal{I}_2 : 2^{p-1} \Lambda_0 < V_1(b, b') \le 2^p \Lambda_0\right\} \quad (p \ge 1),$$
and symmetrically partition $\mathcal{I}_3$ into $C_0, C_1, \dots, C_Q$. Since $V_1(b, b') \le d^3$ and $m_j \ge s_j \ge 1$ implies $\Lambda_0 = \frac{m_j^2}{s_j d^2} \ge \frac{s_j}{d^2} \ge d^{-2}$, we have $V_1(b, b') / \Lambda_0 \le d^5$, so $P, Q \le \lceil 5 \log_2 d \rceil$. Crucially, by Markov's inequality on (2), for every $p \ge 0$ and $q \ge 0$:
$$|R_p| \le \frac{8 d^2}{2^p}, \qquad |C_q| \le \frac{8 d^2}{2^q}. \tag{3}$$
(For $p = 0$, $|R_0| \le d^2 \le 8 d^2$; for $p \ge 1$, $|R_p| \le \frac{4 m_j^2 / s_j}{2^{p-1} m_j^2 / (s_j d^2)} = \frac{8 d^2}{2^p}$.)

**Degree-4 SoS block bound:** For each $(p, q)$ with $R_p, C_q \neq \emptyset$, let $y_{R_p} := (y_b y_{b'})_{(b,b') \in R_p}$ and $z_{C_q} := (y_c y_{c'})_{(c,c') \in C_q}$, and set $\lambda_{p,q} := \sqrt{|C_q| / |R_p|}$. Because the block matrix $\begin{pmatrix} \lambda_{p,q} \|N_{R_p, C_q}\|_{\mathrm{op}} I & -N_{R_p, C_q} \\ -N_{R_p, C_q}^\top & \lambda_{p,q}^{-1} \|N_{R_p, C_q}\|_{\mathrm{op}} I \end{pmatrix}$ is PSD (by Schur complement), the polynomial
$$\frac{1}{2} \|N_{R_p, C_q}\|_{\mathrm{op}} \left(\lambda_{p,q} \|y_{R_p}\|_2^2 + \lambda_{p,q}^{-1} \|z_{C_q}\|_2^2\right) - y_{R_p}^\top N_{R_p, C_q} z_{C_q}$$
is a **degree-4 Sum of Squares**. Modulo $\{y_i^2 = 1\}$, $\|y_{R_p}\|_2^2 = |R_p|$ and $\|z_{C_q}\|_2^2 = |C_q|$, so the first term simplifies identically to $\|N_{R_p, C_q}\|_{\mathrm{op}} \sqrt{|R_p| |C_q|}$. Summing over all $(p, q)$ gives, for every $\tilde{\mathbb{E}} \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}$:
$$Q_4^{(j)} \le s_j \sum_{p=0}^P \sum_{q=0}^Q \|N_{R_p, C_q}\|_{\mathrm{op}} \sqrt{|R_p| |C_q|}. \tag{4}$$

**Bounding $\mathbb{E}[\|N_{R_p, C_q}\|_{\mathrm{op}}]$ via Truncated Matrix Bernstein:** Write $N_{R_p, C_q} = \sum_{a \in A_j} B^{(a)}_{R_p, C_q}$.
1. *Exact diagonal variance:* For $(b_1, b_2), (b_3, b_4) \in R_p$,
   $$\mathbb{E}\!\left[\left(B^{(a)}_{R_p, C_q} (B^{(a)}_{R_p, C_q})^\top\right)_{(b_1, b_2), (b_3, b_4)}\right] = \sum_{(c_1, c_2) \in C_q} \mathbb{E}[\xi_{a,b_1,c_1}\xi_{a,b_3,c_1}] \mathbb{E}[\xi_{a,b_2,c_2}\xi_{a,b_4,c_2}] \mathbf{1}[\text{4 edges in } E_j],$$
   which factors because $c_1 \neq c_2$ and $E_j$ is tripartite (no $c_1$-edge can coincide with any $c_2$-edge), and vanishes unless $(b_1, b_2) = (b_3, b_4)$. Hence $\sum_{a \in A_j} \mathbb{E}[B^{(a)}_{R_p, C_q}(B^{(a)}_{R_p, C_q})^\top]$ is **strictly diagonal** with $(b_1, b_2)$-entry at most $V_1(b_1, b_2) \le 2^p \Lambda_0$. Symmetrically, $\sum_{a \in A_j} \mathbb{E}[(B^{(a)}_{R_p, C_q})^\top B^{(a)}_{R_p, C_q}]$ is strictly diagonal with entries at most $2^q \Lambda_0$. Thus
   $$\sigma_{p, q}^2 \le \max(2^p, 2^q) \, \Lambda_0 = \max(2^p, 2^q) \, \frac{m_j^2}{s_j d^2}.$$
2. *Single-summand truncation:* Let $A^{(a)} \in \{-1, 0, +1\}^{|S_2| \times |S_3|}$ have entries $A^{(a)}_{b,c} = \xi_{abc}\mathbf{1}[(a,b,c) \in E_j]$. Since $B^{(a)}_{R_p, C_q} = P_{R_p} (A^{(a)} \otimes A^{(a)}) P_{C_q}$ where $P_{R_p}, P_{C_q}$ are coordinate projections, we have $\|B^{(a)}_{R_p, C_q}\|_{\mathrm{op}} \le \|A^{(a)} \otimes A^{(a)}\|_{\mathrm{op}} = \|A^{(a)}\|_{\mathrm{op}}^2$. Every row and column of $A^{(a)}$ has at most $\min(D, d)$ nonzero $\pm 1$ entries, so $A^{(a)} = \sum_{(b,c) \in E_{j,a}} \xi_{abc} e_b e_c^\top$ is a sum of independent mean-zero rank-1 matrices with unit norm and matrix variance at most $D$. Set
   $$R_0 := \sqrt{40 D \ln(2d)} + 20 \ln(2d).$$
   By rectangular Matrix Bernstein (Tropp 2015, Theorem 6.1.1, dimension $|S_2| + |S_3| \le 2d$),
   $$\Pr\!\left[\|A^{(a)}\|_{\mathrm{op}} > R_0\right] \le (2d)\exp\!\left(-\frac{R_0^2 / 2}{D + R_0 / 3}\right) \le (2d)^{-9},$$
   since in Case 1 ($D \ge R_0/3$), $D + R_0/3 \le 2D$ gives $\frac{R_0^2 / 2}{D + R_0 / 3} \ge \frac{R_0^2}{4D} \ge 10\ln(2d)$, while in Case 2 ($D < R_0/3$), $D + R_0/3 < \frac{2}{3} R_0$ gives $\frac{R_0^2 / 2}{D + R_0 / 3} > \frac{3}{4} R_0 \ge 15\ln(2d) > 10\ln(2d)$. Using $D > 1$ and $\ln(2d) > 1$, we have $R_0 \le (\sqrt{40} + 20)\sqrt{D}\ln(2d) < 27 \sqrt{D}\ln(2d)$, so $2 R_0^2 \le 1400 D \ln^2(2d)$.

   Let $\mathcal{E}_a := \{\|A^{(a)}\|_{\mathrm{op}} \le R_0\}$, and define $\widetilde{B}^{(a)} := B^{(a)}_{R_p, C_q} \mathbf{1}[\mathcal{E}_a]$ and $\overline{B}^{(a)} := \widetilde{B}^{(a)} - \mathbb{E}[\widetilde{B}^{(a)}]$. Then:
   - $\{\overline{B}^{(a)} : a \in A_j\}$ are mutually independent (each depends only on $A^{(a)}$), mean-zero, and deterministically bounded by $\|\overline{B}^{(a)}\|_{\mathrm{op}} \le 2 R_0^2 \le 1400 D \ln^2(2d)$;
   - Their matrix variance is no larger: $\sum_a \mathbb{E}[\overline{B}^{(a)}(\overline{B}^{(a)})^\top] \preceq \sum_a \mathbb{E}[\widetilde{B}^{(a)}(\widetilde{B}^{(a)})^\top] \preceq \sum_a \mathbb{E}[B^{(a)}_{R_p, C_q}(B^{(a)}_{R_p, C_q})^\top] \preceq \sigma_{p,q}^2 I$ (since $B B^\top \mathbf{1}[\mathcal{E}_a] \preceq B B^\top$ pointwise), and symmetrically for the transpose;
   - Deterministically, $\|B^{(a)}_{R_p, C_q}\|_{\mathrm{op}} \le \|A^{(a)}\|_{\mathrm{op}}^2 \le \min(D, d)^2 \le d^2$ (as $A^{(a)}$ has dimension $|S_2| \times |S_3|$ with $|S_2|, |S_3| \le d$ and row/column $\ell_1$-norms at most $\min(D, d)$). Because $\mathbb{E}[B^{(a)}_{R_p, C_q}] = 0$, we have $N_{R_p, C_q} - \sum_a \overline{B}^{(a)} = \sum_a (B^{(a)}_{R_p, C_q}\mathbf{1}[\mathcal{E}_a^c] - \mathbb{E}[B^{(a)}_{R_p, C_q}\mathbf{1}[\mathcal{E}_a^c]])$, so the truncation error in expectation is at most $2 \sum_{a \in A_j} d^2 \Pr[\mathcal{E}_a^c] \le 2 d^3 (2d)^{-9} \le d^{-6}$.
3. Applying Tropp's Matrix Bernstein inequality (Theorem 6.1.1, matrix dimension $|R_p| + |C_q| \le 2 d^2$) to $\sum_{a \in A_j} \overline{B}^{(a)}$ and adding the $d^{-6}$ truncation error gives:
   $$\mathbb{E}[\|N_{R_p, C_q}\|_{\mathrm{op}}] \le O\!\left(\max(2^{p/2}, 2^{q/2}) \frac{m_j}{\sqrt{s_j} d} \sqrt{\log d} + D \log^3 d\right).$$

**The Exact Cancellation:** Plugging this and (3) into (4):
$$\mathbb{E}[Q_4^{(j)}] \le s_j \sum_{p=0}^P \sum_{q=0}^Q \frac{8 d^2}{2^{p/2} 2^{q/2}} \cdot O\!\left(\max(2^{p/2}, 2^{q/2}) \frac{m_j}{\sqrt{s_j} d} \sqrt{\log d} + D \log^3 d\right).$$
Observe that $\frac{\max(2^{p/2}, 2^{q/2})}{2^{p/2} 2^{q/2}} = 2^{-\min(p, q)/2}$, whose double sum over $0 \le p \le P, 0 \le q \le Q$ is at most $(P + Q + 2) \sum_{t=0}^\infty 2^{-t/2} = O(\log d)$, while $\sum_{p,q \ge 0} 2^{-p/2} 2^{-q/2} = O(1)$. Therefore:
$$\mathbb{E}[Q_4^{(j)}] \le O\!\left(\sqrt{s_j} \, d \, m_j \log^{3/2} d + s_j \, d^2 D \log^3 d\right).$$
Using $s_j \le d$, $m_j \le m$, and $D = m/d^{3/2}$:
$$\mathbb{E}[Q_4^{(j)}] \le O\!\left(m d^{3/2} \log^3 d\right).$$

Finally, combining Terms 1–4 and applying Jensen's inequality $\mathbb{E}[\sqrt{Z}] \le \sqrt{\mathbb{E}[Z]}$ gives
$$\mathbb{E}_\xi \sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{e \in E_j} \xi_e Y_e \le \sqrt{\mathbb{E}[Q_1^{(j)} + Q_2^{(j)} + Q_3^{(j)} + Q_4^{(j)}]} \le O\!\left(\sqrt{m} \, d^{3/4} \log^{3/2} d\right).$$
Summing over the $J = O(\log d)$ degree buckets $j$ yields $O(\sqrt{m} \, d^{3/4} \log^{5/2} d)$, proving Lemma 1 and hence Theorem 1. $\blacksquare$

---

### Step 3: Proof of Corollary 1 (Semi-Random 3-XOR Strong Refutation) & Comparison with AGK/GKM/HKM

**Proof of Corollary 1.**
*Soundness:* Every Boolean assignment $y \in \{-1, +1\}^d$ defines a rank-1 PSD moment matrix $M_{I, J} = (\prod_{i \in I} y_i)(\prod_{j \in J} y_j)$ giving a feasible point $Y(y) \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}$ with $Y(y)_U = \prod_{i \in U} y_i$. Hence $\mathrm{val}(\mathcal{I}) = \frac{1}{2} + \frac{1}{2m} \max_{y \in \{\pm 1\}^d} \sum_{r=1}^m \xi_r \prod_{i \in e_r} y_i \le \mathrm{alg}(\mathcal{I})$ holds deterministically. Because $M = I_N$ is strictly feasible ($\lambda_{\min}(I_N) = 1$) and $|M_{I,J}| \le 1$, standard interior-point or ellipsoid SDP solvers compute an upper bound within additive $\varepsilon / 2$ of $\mathrm{alg}(\mathcal{I})$ in $\mathrm{poly}(d, \log(1/\varepsilon))$ time while preserving deterministic soundness.

*Expectation bound:* Let $Z(\xi) := \sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{r=1}^m \xi_r Y_{e_r}$.
1. **Simple hypergraph $H \subseteq \binom{[d]}{3}$ ($|H| = m$):** Draw a uniformly random 3-coloring $c : [d] \to \{1, 2, 3\}$ forming disjoint sets $S_1, S_2, S_3$, and let $E(S) := \{(a,b,c) \in S_1 \times S_2 \times S_3 : \{a,b,c\} \in H\}$. Since $\Pr_S[\{a,b,c\} \in E(S)] = 2/9$ for every $e \in H$, decoupling + Lemma 1 + Jensen's inequality give:
   $$\mathbb{E}_\xi[Z(\xi)] \le \frac{9}{2} \, \mathbb{E}_S\!\left[\mathbb{E}_\xi \sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{e \in E(S)} \xi_e Y_e\right] \le \frac{9}{2} B_0 \, \mathbb{E}_S[\sqrt{|E(S)|}] \, d^{3/4} \log^{5/2} d \le \frac{3}{\sqrt{2}} B_0 \sqrt{m} \, d^{3/4} \log^{5/2} d.$$
2. **Arbitrary multi-hypergraph $H = (e_1, \dots, e_m)$:** Let $k_U := |\{r \in [m] : e_r = U\}|$ be the multiplicity of $U \in \binom{[d]}{3}$, and define the probability distribution $W_U := k_U / m$ ($\sum_U W_U = 1$). Let $g_1, \dots, g_m \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, 1)$ be independent of $\xi$. Using $\mathbb{E}[|g_r|] = \sqrt{2/\pi}$, Jensen's inequality on the convex supremum, and $\xi_r |g_r| \stackrel{d}{=} g_r$:
   $$\mathbb{E}_\xi[Z(\xi)] = \mathbb{E}_\xi\!\left[\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{r=1}^m \xi_r \sqrt{\frac{\pi}{2}} \mathbb{E}_{|g|}[|g_r|] Y_{e_r}\right] \le \sqrt{\frac{\pi}{2}} \, \mathbb{E}_g\!\left[\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{r=1}^m g_r Y_{e_r}\right].$$
   Grouping repeated scopes, $\sum_{r : e_r = U} g_r \stackrel{d}{=} \sqrt{m} \, \widetilde{G}_U$ where $\widetilde{G}_U \sim \mathcal{N}(0, W_U)$ independently. Applying Theorem 1 gives
   $$\mathbb{E}_\xi[Z(\xi)] \le \sqrt{\frac{\pi}{2}} C_1 \sqrt{m} \, d^{3/4} \log^3 d.$$

*High-probability concentration:* Flipping any single sign $\xi_r \in \{-1, +1\}$ changes $\sum_{r=1}^m \xi_r Y_{e_r}$ by at most $2|Y_{e_r}| \le 2$ for every $Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}$, so $Z(\xi)$ satisfies bounded differences with $c_r = 2$. By McDiarmid's inequality ($\sum_{r=1}^m c_r^2 = 4m$),
$$\Pr_\xi\!\left[Z(\xi) \ge \mathbb{E}_\xi[Z(\xi)] + \sqrt{2 m \ln(1/\delta_{\mathrm{fail}})}\right] \le \delta_{\mathrm{fail}}.$$
Dividing by $2m$, with probability at least $1 - \delta_{\mathrm{fail}}$, $\mathrm{alg}(\mathcal{I}) \le \frac{1}{2} + \frac{\mathbb{E}_\xi[Z(\xi)]}{2m} + \sqrt{\frac{\ln(1/\delta_{\mathrm{fail}})}{2m}} \le \frac{1}{2} + \varepsilon$ under the stated lower bounds on $m$. $\blacksquare$

**Technical comparison with AGK'22, GKM'22, and HKM'23:**
Abascal–Guruswami–Kothari (SODA 2022, §5.4, Theorem 4.2) and Guruswami–Kothari–Manohar (STOC 2022, Theorem 5.1) already employ the same combinatorial variance-bucketing and exact-cancellation skeleton for semi-random 3-XOR (obtaining $m = \tilde{O}(d^{3/2}/\varepsilon^5)$), while Hsieh–Kothari–Mohanty (SODA 2023, Theorem 4.1) sharpen this to $\tilde{O}(d^{3/2}/\varepsilon^4)$ and explicitly pose $1/\varepsilon^2$ for odd arity as an open problem (Remark 4.2). The extra $1/\varepsilon$ factors in AGK'22 stem from their deterministic single-summand norm bound (AGK'22, Lemma 5.13, bounding $\|B^{(a)}\|_{\mathrm{op}}$ via row $\ell_1$-norms), which forces a much larger threshold to keep the Matrix Bernstein norm term below the variance term. By observing that $B^{(a)}_{R_p, C_q}$ is a submatrix of $A^{(a)} \otimes A^{(a)}$ and hence $\|B^{(a)}_{R_p, C_q}\|_{\mathrm{op}} \le \|A^{(a)}\|_{\mathrm{op}}^2 \lesssim D \log d$ with probability $1 - (2d)^{-9}$, and applying standard truncation + centering (which preserves independence, zero mean, and PSD-dominated matrix variance $\sum_a \mathbb{E}[\overline{B}^{(a)} (\overline{B}^{(a)})^\top] \preceq \sigma_{p,q}^2 I$), the Bernstein norm parameter drops to $\tilde{O}(D) = \tilde{O}(m / d^{3/2})$. Plugging into the double sum over $(p, q)$ gives $s_j d^2 D \log^3 d \le m d^{3/2} \log^3 d$ with **zero extra $1/\varepsilon$ loss**.

---

## 4. Complete Proof of Theorem 2 (Weighted Projection + DRV10 Private Boosting)

### Algorithm $\mathcal{A}(D; \varepsilon, \delta, \alpha, \beta)$
Let $m_{\mathcal{Q}} := |\mathcal{Q}_{\le 3}| = d + \binom{d}{2} + \binom{d}{3} \le d^3$, $\eta := 1/2$, $T := \lceil 11 \ln m_{\mathcal{Q}} \rceil = \Theta(\log d)$,
$$S := \left\lceil C_S \left(\frac{d^{3/2} \log^6 d}{\alpha^2} + \ln(4T/\beta)\right) \right\rceil, \qquad \varepsilon_{\mathrm{base}} := \frac{\varepsilon}{4\sqrt{2 T \ln(4/\delta)}}, \qquad \delta_{\mathrm{base}} := \frac{\delta}{4 T},$$
and $\sigma_0 := \frac{2\sqrt{2\ln(1.25/\delta_{\mathrm{base}})}}{\varepsilon_{\mathrm{base}} n}$, where $C_S > 0$ is a sufficiently large absolute constant (e.g., $C_S \ge 5 \cdot 10^5 \cdot C_1^2$). Precompute the true parity vector $\mu(D) \in [-1, 1]^{\mathcal{Q}_{\le 3}}$.

For $t = 1, \dots, T$:
1. **Score & Distribution Update:** For each $U \in \mathcal{Q}_{\le 3}$, define the ramp loss of round $r < t$:
   $$\ell_U^{(r)}(D) := \mathrm{clip}_{[0, 1]}\!\left(\frac{|\hat{T}_U^{(r)} - \mu_U(D)| - \alpha/2}{\alpha/4}\right),$$
   cumulative score $s_U^{(t)}(D) := \sum_{r=1}^{t-1} \ell_U^{(r)}(D)$, and distribution $W_U^{(t)}(D) := \frac{\exp(\eta s_U^{(t)}(D))}{\sum_{U'} \exp(\eta s_{U'}^{(t)}(D))}$.
2. **Private Query Sampling:** Draw $S$ i.i.d. queries $U_1^{(t)}, \dots, U_S^{(t)} \sim W^{(t)}(D)$, and let $\widehat{W}_U^{(t)} := \frac{1}{S} |\{i \in [S] : U_i^{(t)} = U\}|$ be their empirical distribution.
3. **Weighted Gaussian Perturbation:** For each $U \in \mathcal{Q}_{\le 3}$ with $\widehat{W}_U^{(t)} > 0$, release $\tilde{T}_U^{(t)} := \mu_U(D) + G_U^{(t)}$ where $G_U^{(t)} \sim \mathcal{N}\!\left(0, \sigma_0^2 / \widehat{W}_U^{(t)}\right)$ independently.
4. **Degree-4 SoS Weighted Projection (SDP):** Compute an $(\alpha^2 / 10^4)$-approximate minimizer $\hat{T}^{(t)} \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}$ of
   $$\min_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_{U : \widehat{W}_U^{(t)} > 0} \widehat{W}_U^{(t)} \left(Y_U - \tilde{T}_U^{(t)}\right)^2.$$

**Output & Evaluation:** Output $(\hat{T}^{(1)}, \dots, \hat{T}^{(T)})$. To answer any 3-way marginal $q_{S_q, b}$, compute $\bar{T}_U := \mathrm{median}(\hat{T}_U^{(1)}, \dots, \hat{T}_U^{(T)})$ for the at most $7$ nonempty subsets $U \subseteq S_q$, and return $\frac{1}{2^{|S_q|}}(1 + \sum_{\emptyset \neq U \subseteq S_q} (\prod_{j \in U} b_j) \bar{T}_U)$.

### Privacy Analysis
Consider the full transcript $\mathcal{M}(D) := ((U_1^{(t)}, \dots, U_S^{(t)}, \tilde{T}^{(t)})_{t=1}^T)$; the output is pure post-processing of $\mathcal{M}(D)$. Conditioning on rounds $1, \dots, t-1$, changing one row of $D$ changes every $\mu_U(D)$ by at most $2/n$, hence changes each $\ell_U^{(r)}(D)$ by at most $8/(\alpha n)$ and $s_U^{(t)}(D)$ by at most $8(t-1)/(\alpha n) \le 8T/(\alpha n)$. Thus every ratio $W_U^{(t)}(D) / W_U^{(t)}(D')$ lies in $[e^{-\varepsilon_{\mathrm{draw}}}, e^{\varepsilon_{\mathrm{draw}}}]$ with $\varepsilon_{\mathrm{draw}} := 2\eta \cdot \frac{8T}{\alpha n} = \frac{8T}{\alpha n}$.

- **Composition of $M := S \cdot T$ Exponential-Mechanism draws:** By DRV10 Advanced Composition, they jointly satisfy $(\varepsilon', \delta/2)$-DP with $\varepsilon' = \sqrt{2 M \ln(2/\delta)} \varepsilon_{\mathrm{draw}} + M \varepsilon_{\mathrm{draw}}(e^{\varepsilon_{\mathrm{draw}}} - 1)$. Using $\sqrt{S} \le O\!\left(\frac{d^{3/4} \log^3 d}{\alpha} + \sqrt{\ln(4T/\beta)}\right)$ and $T = \Theta(\log d)$, the first term satisfies $\sqrt{2 S T \ln(2/\delta)} \frac{8T}{\alpha n} \le \varepsilon / 4$ whenever
  $$n \ge C' \cdot \left(\frac{d^{3/4} \log^{9/2} d \sqrt{\log(1/\delta)}}{\varepsilon \alpha^2} + \frac{\log^{3/2} d \sqrt{\log((\log d)/\beta)} \sqrt{\log(1/\delta)}}{\varepsilon \alpha}\right),$$
  which is implied by the stated lower bound on $n$ (since $\alpha < 1$ and $\sqrt{\log(1/\delta)} \le L_\delta$). Moreover, $\sqrt{2 M \ln(2/\delta)} \varepsilon_{\mathrm{draw}} \le \varepsilon / 4$ (with $\varepsilon \le 1$, $\ln(2/\delta) > 2$, $M \ge 1$) automatically implies $\varepsilon_{\mathrm{draw}} < 1/8 < 1/2$ (so $e^{\varepsilon_{\mathrm{draw}}} - 1 \le 2\varepsilon_{\mathrm{draw}}$) and $M \varepsilon_{\mathrm{draw}}(e^{\varepsilon_{\mathrm{draw}}} - 1) \le 2 M \varepsilon_{\mathrm{draw}}^2 \le \frac{\varepsilon^2}{16\ln(2/\delta)} < \frac{\varepsilon}{4}$, yielding $\varepsilon' \le \varepsilon / 2$.

- **Composition of $T$ Weighted Gaussian Releases:** Conditioned on $\widehat{W}^{(t)}$, the noise-normalized $\ell_2$ sensitivity of $(\mu_U(D))_{\widehat{W}_U^{(t)} > 0}$ is $\sqrt{\sum_U \widehat{W}_U^{(t)} (\mu_U(D) - \mu_U(D'))^2 / \sigma_0^2} \le \frac{2}{\sigma_0 n} = \frac{\varepsilon_{\mathrm{base}}}{\sqrt{2\ln(1.25/\delta_{\mathrm{base}})}}$. Since $\varepsilon \le 1$, $T \ge 11\ln 3 > 12$, and $\ln(4/\delta) > 2.77$, we have $\varepsilon_{\mathrm{base}} < 0.04 < 1$, so each release is $(\varepsilon_{\mathrm{base}}, \delta_{\mathrm{base}})$-DP. By DRV10 Advanced Composition with slack $\delta / 4$, all $T$ releases jointly satisfy $(\varepsilon/2, T\delta_{\mathrm{base}} + \delta/4) = (\varepsilon/2, \delta/2)$-DP (since $\sqrt{2T\ln(4/\delta)}\varepsilon_{\mathrm{base}} = \varepsilon/4$ and $2T\varepsilon_{\mathrm{base}}^2 = \frac{\varepsilon^2}{16\ln(4/\delta)} < \frac{\varepsilon}{4}$).

- Summing both components gives $(\varepsilon, \delta)$-DP.

### Accuracy Analysis
Fix $t \in [T]$ and condition on rounds $1, \dots, t-1$ (so $W^{(t)}(D)$ is fixed and $U_1^{(t)}, \dots, U_S^{(t)} \stackrel{\mathrm{i.i.d.}}{\sim} W^{(t)}(D)$).

1. **Empirical Error on $\widehat{W}^{(t)}$:** Define $\widetilde{G}_U^{(t)} := \widehat{W}_U^{(t)} G_U^{(t)}$ and $\overline{G}_U^{(t)} := \widetilde{G}_U^{(t)} / \sigma_0 \sim \mathcal{N}(0, \widehat{W}_U^{(t)})$ independently (with $\widetilde{G}_U^{(t)} = \overline{G}_U^{(t)} = 0$ if $\widehat{W}_U^{(t)} = 0$). Since $\mu(D) \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}$ and $\hat{T}^{(t)}$ is an $(\alpha^2 / 10^4)$-approximate minimizer of $f(Y) = \|Y - \mu(D) - G^{(t)}\|_{\widehat{W}^{(t)}}^2$, the inequality $f(\hat{T}^{(t)}) \le f(\mu(D)) + \alpha^2 / 10^4$ rearranges directly to
   $$\|\hat{T}^{(t)} - \mu(D)\|_{\widehat{W}^{(t)}}^2 \le 2 \langle \widetilde{G}^{(t)}, \hat{T}^{(t)} - \mu(D) \rangle + \frac{\alpha^2}{10^4} \le 2 \sigma_0 \left(\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \langle \overline{G}^{(t)}, Y \rangle + \sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \langle -\overline{G}^{(t)}, Y \rangle\right) + \frac{\alpha^2}{10^4}.$$
   (Splitting into $\sup_Y \langle \overline{G}^{(t)}, Y \rangle + \sup_Y \langle -\overline{G}^{(t)}, Y \rangle$ avoids any false assumption of sign symmetry for even-degree parities.) Writing $\overline{G}_U^{(t)} = \sqrt{\widehat{W}_U^{(t)}} g_U$ ($g_U \sim \mathcal{N}(0,1)$), the functional $g \mapsto \sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \sum_U \sqrt{\widehat{W}_U^{(t)}} g_U Y_U$ is $1$-Lipschitz in $\ell_2$ (since $|Y_U| \le 1$ and $\sum_U \widehat{W}_U^{(t)} = 1$). By Theorem 1 and Borell–TIS Gaussian concentration (applied to both $\overline{G}^{(t)}$ and $-\overline{G}^{(t)}$ with failure probability $\beta / (4T)$ each), with probability $\ge 1 - \beta/(2T)$:
   $$\|\hat{T}^{(t)} - \mu(D)\|_{\widehat{W}^{(t)}}^2 \le 4 \sigma_0 \left(C_1 d^{3/4} \log^3 d + \sqrt{2 \ln(4T/\beta)}\right) + \frac{\alpha^2}{10^4}.$$
   Substituting $\sigma_0 = \frac{8 \sqrt{2 T \ln(4/\delta)} \cdot \sqrt{2 \ln(5 T / \delta)}}{\varepsilon n} = O\!\left(\frac{\sqrt{\log d} \, L_\delta}{\varepsilon n}\right)$ (where $L_\delta = \sqrt{\log(1/\delta)\log((\log d)/\delta)}$), the right-hand side is at most $\frac{\alpha^2}{1024}$ whenever
   $$n \ge C'' \cdot \frac{d^{3/4} \log^{7/2} d \, L_\delta + \sqrt{\log d} \sqrt{\log((\log d)/\beta)} \, L_\delta}{\varepsilon \alpha^2},$$
   which is again implied by the stated lower bound on $n$. By Jensen's inequality, $\frac{1}{S}\sum_{i=1}^S |\hat{T}_{U_i^{(t)}}^{(t)} - \mu_{U_i^{(t)}}(D)| \le \frac{\alpha}{32}$, and since $\ell_U^{(t)}(D) \le \frac{4}{\alpha}|\hat{T}_U^{(t)} - \mu_U(D)|$ pointwise, $\frac{1}{S}\sum_{i=1}^S \ell_{U_i^{(t)}}^{(t)}(D) \le \frac{4}{\alpha} \cdot \frac{\alpha}{32} = \frac{1}{8}$.

2. **Uniform Generalization from $\widehat{W}^{(t)}$ to $W^{(t)}$:** Let $\phi_U(z) := \mathrm{clip}_{[0, 1]}(\frac{|z - \mu_U(D)| - \alpha/2}{\alpha/4})$, which is $(4/\alpha)$-Lipschitz and takes values in $[0, 1]$. Shifting $\tilde{\phi}_U(z) := \phi_U(z) - \phi_U(0)$ (so $\tilde{\phi}_U(0) = 0$) and applying symmetrization, Ledoux–Talagrand contraction, and Rademacher-to-Gaussian comparison:
   $$\mathbb{E}\!\left[\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \left|\mathbb{E}_{W^{(t)}}[\phi_U(Y_U)] - \frac{1}{S}\sum_{i=1}^S \phi_{U_i}(Y_{U_i})\right|\right] \le \frac{1}{2\sqrt{S}} + \frac{16}{\alpha} \sqrt{\frac{\pi}{2}} \, \mathbb{E}_{U, g}\!\left[\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}} \left|\frac{1}{S}\sum_{i=1}^S g_i Y_{U_i}\right|\right].$$
   Because $0 \in \mathcal{K}_{\mathrm{SoS}, 4}^{(3)}$ (realized by the uniform distribution on $\{-1, +1\}^d$, moment matrix $M = I_N$), we have $\sup_Y |\langle g, Y \rangle| \le \sup_Y \langle g, Y \rangle + \sup_Y \langle -g, Y \rangle$. Conditioned on $(U_1, \dots, U_S)$, $\frac{1}{S} \sum_{i=1}^S g_i Y_{U_i} \stackrel{d}{=} \frac{1}{\sqrt{S}} \sum_U \overline{G}_U Y_U$ with $\overline{G}_U \sim \mathcal{N}(0, \widehat{W}_U^{(t)})$, so Theorem 1 bounds the expectation by $\frac{1}{2\sqrt{S}} + \frac{32\sqrt{\pi/2} C_1 d^{3/4} \log^3 d}{\alpha \sqrt{S}} \le \frac{1}{16}$ for our choice of $S$. By McDiarmid's inequality (each $U_i$ shifts the supremum by at most $1/S$), with probability $\ge 1 - \beta/(2T)$ the deviation above the mean is at most $\sqrt{\frac{\ln(2T/\beta)}{2S}} \le \frac{1}{16}$, so the uniform generalization gap is at most $\frac{1}{8}$.

3. **Boosting Potential Argument:** By a union bound over all $T$ rounds, with probability $\ge 1 - \beta$, every round satisfies $\sum_{U \in \mathcal{Q}_{\le 3}} W_U^{(t)}(D) \ell_U^{(t)}(D) \le \frac{1}{8} + \frac{1}{8} = \frac{1}{4}$. Let $\Phi^{(t)} := \sum_{U \in \mathcal{Q}_{\le 3}} \exp(\eta s_U^{(t)}(D))$ with $\eta = 1/2$. Using $e^{\eta z} \le 1 + (e^\eta - 1) z$ for $z \in [0, 1]$:
   $$\Phi^{(t+1)} = \Phi^{(t)} \sum_U W_U^{(t)} e^{\eta \ell_U^{(t)}} \le \Phi^{(t)} \left(1 + \frac{e^{1/2} - 1}{4}\right) \implies \Phi^{(T+1)} \le m_{\mathcal{Q}} \exp\!\left(T \ln\!\left(1 + \frac{e^{1/2}-1}{4}\right)\right).$$
   Suppose some $U^* \in \mathcal{Q}_{\le 3}$ has $|\bar{T}_{U^*} - \mu_{U^*}(D)| > \alpha$. Since $\bar{T}_{U^*}$ is the median of $(\hat{T}_{U^*}^{(1)}, \dots, \hat{T}_{U^*}^{(T)})$, at least $T/2$ rounds have $|\hat{T}_{U^*}^{(t)} - \mu_{U^*}(D)| > \alpha$, so $\ell_{U^*}^{(t)}(D) = 1$ in those rounds and $s_{U^*}^{(T+1)}(D) \ge T/2$. Hence
   $$\exp\!\left(\frac{T}{4}\right) \le \Phi^{(T+1)} \le m_{\mathcal{Q}} \exp(0.1503 \, T) \implies 0.0997 \, T \le \ln m_{\mathcal{Q}},$$
   contradicting $T = \lceil 11 \ln m_{\mathcal{Q}} \rceil$. Thus $\|\bar{T} - \mu(D)\|_\infty \le \alpha$.

### Runtime Analysis
The SDP over $\mathcal{K}_{\mathrm{SoS}, 4}^{(3)}$ has matrix dimension $N = 1 + d + \binom{d}{2} = O(d^2)$, $O(d^4)$ affine equality constraints, bounded entries $|M_{I, J}| \le 1$, and strictly feasible interior point $M = I_N$ with $\lambda_{\min}(I_N) = 1$. By interior-point or ellipsoid methods, each SDP solves to additive error $\alpha^2 / 10^4$ in time $\mathrm{poly}(d, \log(1/\alpha))$. Since $S = \tilde{O}(d^{3/2}/\alpha^2 + \log(1/\beta)) = \tilde{O}(d^{3/4} n + \log(1/\beta))$, total runtime is $\mathrm{poly}(d, n, \log(1/\beta))$. $\blacksquare$

---

## 5. Complete Proof of Theorem 3 (All Constant Odd $k = 2r + 1$)

Let $k = 2r + 1 \ge 3$ be an odd integer ($r \ge 1$). The moment matrix $M \in \mathbb{S}_+^N$ of $\mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}$ is indexed by subsets $I \subseteq [d]$ of size $|I| \le 2r$, so $N = \sum_{s=0}^{2r} \binom{d}{s} = O(d^{2r})$.

### Step 1: Lower-Degree Terms ($1 \le |U| < k$)
Split $\mathcal{Q}_{\le k} = \bigsqcup_{s=1}^k \mathcal{Q}_s$.
- **Degree $s = 1$:** As in Theorem 1, $\mathbb{E}\sup_{Y} \sum_{U \in \mathcal{Q}_1} \widetilde{G}_U Y_U \le \sqrt{d} \ll d^{k/4}$.
- **Even degrees $s = 2t$ ($2 \le 2t \le 2r$):** Assign each $i \in [d]$ uniformly to $S_1, \dots, S_{2t}$ (each $U \in \binom{[d]}{2t}$ has one element per part with probability $(2t)! / (2t)^{2t} \ge e^{-2t}$), and group into $B := S_1 \times \dots \times S_t$ ($|B| \le d^t$) and $C := S_{t+1} \times \dots \times S_{2t}$ ($|C| \le d^t$). Because $t \le r \le 2r$, the monomials $\{y_b : b \in B\}$ and $\{y_c : c \in C\}$ index a PSD principal submatrix of $M$ with unit diagonal. By decoupling, Grothendieck's inequality, and the Gaussian maximum bound over $2^{|B| + |C|} \le 2^{2 d^t}$ sign pairs:
  $$\mathbb{E}_{\widetilde{G}}\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}} \sum_{U \in \mathcal{Q}_{2t}} \widetilde{G}_U Y_U \le e^{2t} K_G \sqrt{2 \ln(2^{2 d^t})} = O\!\left(e^{2t} d^{t/2}\right) = O\!\left(e^s d^{s/4}\right).$$
- **Odd degrees $s = 2t + 1$ ($3 \le s < k$):** Because the restriction of any degree-$4r$ pseudoexpectation to degree $\le 4t$ is a valid degree-$4t$ pseudoexpectation ($\mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}|_{\mathcal{Q}_{\le s}} \subseteq \mathcal{K}_{\mathrm{SoS}, 4t}^{(s)}$), the odd-$s$ bound established in Steps 2–3 below gives $O(s^3 e^s d^{s/4} \log^3 d)$. Summing over all $1 \le s \le k$ is dominated by the top degree $s = k$: $\sum_{s=1}^k O(s^3 e^s d^{s/4} \log^3 d) = O(k^3 e^k d^{k/4} \log^3 d)$.

### Step 2: General Odd-$k$ Simple Hypergraph Bound (Lemma 2)

**Lemma 2.** *There is an absolute constant $B_1 > 0$ such that for every odd $k = 2r + 1 \ge 3$, every $d \ge 2$, any pairwise disjoint subsets $S_1, \dots, S_k \subseteq [d]$, writing $A := S_1$ ($|A| \le d$), $B := S_2 \times \dots \times S_{r+1}$ ($|B| \le d^r$), and $C := S_{r+2} \times \dots \times S_{2r+1}$ ($|C| \le d^r$), any subset $E \subseteq A \times B \times C$ with $m = |E| \ge 0$ edges, and i.i.d. Rademacher signs $\xi_e \in \{-1, +1\}$ ($e \in E$),*
$$\mathbb{E}_\xi \sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}} \sum_{(a, b, c) \in E} \xi_{abc} Y_{\{a\} \cup b \cup c} \le B_1 \, k^{5/2} \sqrt{m} \, d^{k/4} \log^{5/2} d.$$

**Proof.** Note that because $S_1, \dots, S_k$ are pairwise disjoint, every triple $(a, b, c) \in A \times B \times C$ uniquely identifies a $k$-subset $\{a\} \cup b \cup c \in \binom{[d]}{k}$. Since $r \ge 1$, we have $r + 1 \le 2r$, so $y_a y_b$ (degree $r + 1$) and $y_c$ (degree $r$) both lie in the degree-$\le 2r$ moment basis; hence $|Y_{\{a\} \cup b \cup c}| = |M_{\{a\} \cup b, c}| \le 1$.

If $m \le d^{r + 1/2} = d^{k/2}$, then $\sum_{e \in E} \xi_e Y_e \le m \le \sqrt{m} \, d^{k/4}$. Assume $m > d^{r + 1/2}$ (so $d \ge 3$ and $\ln(2 d^r) > 1$), and set
$$D := \frac{m}{d^{r + 1/2}} > 1, \qquad L := \frac{m}{d^{1/2}}.$$

- **Part A (Heavy Pairs & Heavy Vertices):** Let $\Delta_{AB}(a, b) := |\{c \in C : (a,b,c) \in E\}|$ and $\Delta_{AC}(a, c) := |\{b \in B : (a,b,c) \in E\}|$.
  - Peel $P_{AB} := \{(a, b) \in A \times B : \Delta_{AB}(a, b) > D\}$ ($|P_{AB}| < m / D = d^{r + 1/2}$) and $P_{AC} := \{(a, c) \in A \times C : \Delta_{AC}(a, c) > D\}$ ($|P_{AC}| < d^{r + 1/2}$), leaving $E_{\mathrm{mid}} := E \setminus (E_{P_{AB}} \cup E_{P_{AC}})$. Because $\deg(y_a y_b) = r + 1 \le 2r$ and $\deg(y_c) = r \le 2r$, the $(|P_{AB}| + |C|)$-dimensional submatrix of $M$ indexed by $\{y_a y_b : (a,b) \in P_{AB}\} \cup \{y_c : c \in C\}$ is PSD with unit diagonal. Grothendieck's inequality + sub-Gaussian maximum over $2^{|P_{AB}| + |C|} \le 2^{d^{r+1/2} + d^r}$ sign pairs gives
    $$\mathbb{E}_\xi \sup_Y \sum_{e \in E_{P_{AB}}} \xi_e Y_e \le K_G \sqrt{2 m \ln(2^{d^{r+1/2} + d^r})} = O\!\left(\sqrt{m} \, d^{k/4}\right),$$
    and symmetrically for $E_{P_{AC}}$.
  - On $E_{\mathrm{mid}}$, peel $V_B := \{b \in B : \deg_{E_{\mathrm{mid}}}(b) > L\}$ and $V_C := \{c \in C : \deg_{E_{\mathrm{mid}}}(c) > L\}$ ($|V_B|, |V_C| < d^{1/2}$), leaving $E'$. For each fixed $b \in V_B$, pairing $\{y_a y_b : a \in A\}$ (degree $r + 1 \le 2r$) with $\{y_c : c \in C\}$ (degree $r \le 2r$) gives a PSD submatrix of size $|A| + |C| \le d + d^r \le 2 d^r$; Grothendieck + union bound over $2^{2 d^r}$ sign pairs gives $O(\sqrt{|E_{V_B, b}| \cdot d^r})$, and summing over $b \in V_B$ via Cauchy–Schwarz yields $O(d^{r/2} \sqrt{|V_B| m}) = O(\sqrt{m} \, d^{k/4})$, and symmetrically for $V_C$.
  - On $E'$, we have $\Delta_{AB, E'}(a, b), \Delta_{AC, E'}(a, c) \le D$ and $\deg_{B, E'}(b), \deg_{C, E'}(c) \le L$.

- **Part B (Mode-$A$ Degree Bucketing & Degree-$4r$ SoS Cauchy–Schwarz):** Since $\deg_{E'}(a) \le |B||C| \le d^{2r}$, partition active $a \in A$ into at most $J := \lceil 2r \log_2 d \rceil + 1 = O(k \log d)$ dyadic buckets $A_j$ ($s_j := |A_j| \le d$, $m_j := |E_j| \le m$), satisfying $\sum_{a \in A_j} \deg_{E_j}(a)^2 \le 4 m_j^2 / s_j$.
  For each $a \in A_j$, $p_a(y) := \sum_{(b,c) \in E_{j,a}} \xi_{abc} y_b y_c$ has degree $2r$ (where $y_b := \prod_{u \in b} y_u$ and $y_c := \prod_{v \in c} y_v$). Thus $p_a(y)^2$ has degree $4r$, so SoS Cauchy–Schwarz holds in $\mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}$:
  $$\tilde{\mathbb{E}}[F_j(y)]^2 \le s_j \, \tilde{\mathbb{E}}\!\left[\sum_{b, b' \in B} \sum_{c, c' \in C} \left(\sum_{a \in A_j} \xi_{abc} \xi_{ab'c'} \mathbf{1}[(a,b,c), (a,b',c') \in E_j]\right) y_b y_{b'} y_c y_{c'}\right] = Q_1^{(j)} + Q_2^{(j)} + Q_3^{(j)} + Q_4^{(j)}.$$
  - **Term 1 ($b = b', c = c'$):** $y_b^2 y_c^2 = 1 \bmod \{y_i^2 = 1\}$, so $Q_1^{(j)} = s_j m_j \le d m \ll m d^{r+1/2}$.
  - **Term 2 ($b = b', c \neq c'$):** $y_b^2 = 1$, and $y_C := (y_c)_{c \in C}$ is a vector of degree-$r$ monomials with $\|y_C\|_2^2 = |C| \le d^r \bmod \{y_i^2 = 1\}$, so $Q_2^{(j)} \le s_j |C| \|M^{(C)}\|_{\mathrm{op}} \le d^{r+1} \|M^{(C)}\|_{\mathrm{op}}$. Even when distinct $r$-tuples $c \neq c' \in C$ share some coordinates, the $k$-tuples $\{a\}\cup b \cup c$ and $\{a\}\cup b \cup c'$ are distinct, so $\{X_{ab}\}$ are independent, mean-zero, $\|X_{ab}\|_{\mathrm{op}} = \max(\Delta_{AB, E_j}(a,b) - 1, 0) \le D$, and $\sigma_C^2 \le D \cdot L = m^2 / d^{r+1}$. By Matrix Bernstein (dimension $2|C| \le 2 d^r$),
    $$\mathbb{E}[Q_2^{(j)}] \le d^{r+1} \left(\frac{m}{d^{(r+1)/2}} \sqrt{2 \ln(2 d^r)} + \frac{D}{3}\ln(2 d^r)\right) = O\!\left(m d^{(r+1)/2} \sqrt{r \log d} + m d^{1/2} r \log d\right) \ll r^3 m d^{k/2} \log^3 d.$$
  - **Term 3 ($b \neq b', c = c'$):** Symmetric to Term 2.

- **Part C (Term 4: $b \neq b', c \neq c'$):** Let $\mathcal{I}_B := \{(b, b') \in B^2 : b \neq b'\}$ and $\mathcal{I}_C := \{(c, c') \in C^2 : c \neq c'\}$. Define $V_1(b, b') := \sum_{a \in A_j} \Delta_{AB, E_j}(a,b)\Delta_{AB, E_j}(a, b')$ and $V_2(c, c') := \sum_{a \in A_j} \Delta_{AC, E_j}(a,c)\Delta_{AC, E_j}(a, c')$, each summing to at most $4 m_j^2 / s_j$. Set $\Lambda_0 := \frac{m_j^2}{s_j d^{2r}} \ge d^{-2r}$ (since $m_j \ge s_j \ge 1$). Since $V_1(b, b') \le d^{2r+1}$, there are $P, Q \le \lceil (4r + 1)\log_2 d \rceil = O(r \log d)$ dyadic buckets $R_p, C_q$ satisfying Markov bounds $|R_p| \le 8 d^{2r} / 2^p$ and $|C_q| \le 8 d^{2r} / 2^q$.
  - *Degree-$4r$ SoS block bound (handling overlapping tuples):* For every $(b, b') \in R_p$, the product $y_b y_{b'}$ reduces modulo $\{y_i^2 = 1\}$ to a monomial of degree $\le 2r$ (even if $b$ and $b'$ share coordinates!), and $(y_b y_{b'})^2 = 1 \bmod \{y_i^2 = 1\}$. Thus $y_{R_p} = (y_b y_{b'})_{(b,b') \in R_p}$ and $z_{C_q} = (y_c y_{c'})_{(c,c') \in C_q}$ consist of degree-$\le 2r$ monomials with $\|y_{R_p}\|_2^2 = |R_p|$ and $\|z_{C_q}\|_2^2 = |C_q|$, so the Schur-complement degree-$4r$ SoS polynomial yields
    $$Q_4^{(j)} \le s_j \sum_{p=0}^P \sum_{q=0}^Q \|N_{R_p, C_q}\|_{\mathrm{op}} \sqrt{|R_p| |C_q|}.$$
  - *Exact diagonal variance (even for overlapping tuples):* For $(b_1, b_2), (b_3, b_4) \in R_p$ and $(c_1, c_2) \in C_q$, because $c_1 \neq c_2$ as $r$-tuples and $S_1, \dots, S_k$ are pairwise disjoint, no $k$-tuple $\{a\}\cup b \cup c_1$ can equal any $k$-tuple $\{a\}\cup b' \cup c_2$. Hence the 4-way Rademacher expectation factors into $\mathbb{E}[\xi_{a, b_1, c_1}\xi_{a, b_3, c_1}] \mathbb{E}[\xi_{a, b_2, c_2}\xi_{a, b_4, c_2}] = \mathbf{1}[b_1 = b_3]\mathbf{1}[b_2 = b_4]$, so $\sum_a \mathbb{E}[B^{(a)}_{R_p, C_q}(B^{(a)}_{R_p, C_q})^\top]$ is strictly diagonal with entries $\le 2^p \Lambda_0$, and $\sigma_{p,q}^2 \le \max(2^p, 2^q) \frac{m_j^2}{s_j d^{2r}}$.
  - *Truncated Matrix Bernstein:* For $A^{(a)} \in \{-1, 0, +1\}^{|B| \times |C|}$ ($|B| + |C| \le 2 d^r$), set $R_0 := \sqrt{40 D \ln(2 d^r)} + 20 \ln(2 d^r) \le 27 \sqrt{D}\ln(2 d^r)$. By the same two-case Bernstein bound, $\Pr[\|A^{(a)}\|_{\mathrm{op}} > R_0] \le (2 d^r)^{-9}$. Deterministically $\|B^{(a)}_{R_p, C_q}\|_{\mathrm{op}} \le \|A^{(a)}\|_{\mathrm{op}}^2 \le |B||C| \le d^{2r}$, so the truncation error is at most $2 s_j d^{2r} (2 d^r)^{-9} \le 2 d^{2r+1} (2 d^r)^{-9} \le d^{-6}$. Centered truncated summands satisfy $\|\overline{B}^{(a)}\|_{\mathrm{op}} \le 2 R_0^2 \le 1400 D \ln^2(2 d^r) = O(r^2 D \log^2 d)$, and Matrix Bernstein on dimension $|R_p| + |C_q| \le 2 d^{2r}$ ($\ln(2 d^{2r}) = O(r \log d)$) yields:
    $$\mathbb{E}[\|N_{R_p, C_q}\|_{\mathrm{op}}] \le O\!\left(\max(2^{p/2}, 2^{q/2}) \frac{m_j}{\sqrt{s_j} d^r} \sqrt{r \log d} + r^3 D \log^3 d\right).$$
  - *Exact cancellation:* Substituting $\sqrt{|R_p||C_q|} \le \frac{8 d^{2r}}{2^{(p+q)/2}}$, using $\sum_{p=0}^P \sum_{q=0}^Q 2^{-\min(p,q)/2} = O(P + Q + 2) = O(r \log d)$, $s_j \le d$, $m_j \le m$, and $D = m / d^{r + 1/2}$:
    $$\mathbb{E}[Q_4^{(j)}] \le O\!\left(\sqrt{s_j} d^r m_j \cdot r^{3/2} \log^{3/2} d + s_j d^{2r} r^3 D \log^3 d\right) \le O\!\left(r^3 m d^{k/2} \log^3 d\right).$$

Taking the square root via Jensen's inequality gives $O(r^{3/2} \sqrt{m} d^{k/4} \log^{3/2} d)$ per bucket $j$, and summing over $J = O(r \log d)$ buckets proves Lemma 2 with factor $O(r^{5/2} \sqrt{m} d^{k/4} \log^{5/2} d) = O(k^{5/2} \sqrt{m} d^{k/4} \log^{5/2} d)$. $\blacksquare$

### Step 3: Completing Parts 1, 2, and 3 of Theorem 3
1. **Weighted SoS Width (Part 1):** Decouple $\binom{[d]}{k}$ into $k$ uniform random parts $S_1, \dots, S_k$ (factor $k^k / k! \le e^k$). Set the tail cutoff to $W_e \le d^{-2k}$, contributing $\sum_{e \in E_{\mathrm{tail}}} \sqrt{W_e} \le d^k \cdot d^{-k} = 1$. The remaining weights partition into $R := \lceil 2k \log_2 d \rceil = O(k \log d)$ dyadic buckets. Applying the integral Gaussian-to-Rademacher reduction, Lemma 2, and Cauchy–Schwarz across the $R$ buckets multiplies by $C_g \sqrt{2 R} = O(\sqrt{k \log d})$, yielding
   $$\mathbb{E}_{\widetilde{G}}\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}} \sum_{U \in \mathcal{Q}_k} \widetilde{G}_U Y_U \le O\!\left(e^k \cdot k^{5/2} d^{k/4} \log^{5/2} d \cdot \sqrt{k \log d}\right) = O\!\left(k^3 e^k d^{k/4} \log^3 d\right).$$
   Combining with Step 1 proves Part 1.
2. **Semi-Random Odd $k$-XOR Refutation (Part 2):** Follows identically to Corollary 1, using Part 1 for multi-hypergraphs (Rademacher-to-Gaussian comparison + McDiarmid) and decoupling ($k^k / k! \cdot \sqrt{k! / k^k} = \sqrt{k^k / k!} \le e^{k/2}$) + Lemma 2 + McDiarmid for simple hypergraphs.
3. **Worst-Case $\ell_\infty$ DP Release (Part 3):** Run the exact boosting algorithm of Section 4 over $\mathcal{Q}_{\le k}$ ($m_{\mathcal{Q}} = |\mathcal{Q}_{\le k}| \le d^k$, $T = \lceil 11 \ln m_{\mathcal{Q}} \rceil = O(k \log d)$) and $\mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}$. Because $I \oplus J = \emptyset \iff I = J$ for all subsets $I, J \subseteq [d]$ of size $\le 2r$, the identity matrix $M = I_N$ is strictly feasible in $\mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}$ with $\lambda_{\min}(I_N) = 1$, and $0 \in \mathcal{K}_{\mathrm{SoS}, 4r}^{(k)}$. Each degree-$4r$ SDP has dimension $N = O(d^{2r})$ and $O(d^{4r})$ affine constraints, solving to additive error $\alpha^2 / 10^4$ in $d^{O(k)} \mathrm{poly}(\log(1/\alpha))$ time. Setting $S = \Theta\!\left(\frac{k^6 e^{2k} d^{k/2} \log^6 d}{\alpha^2} + \ln(4T/\beta)\right)$ and repeating the privacy and accuracy calculations of Section 4 verbatim yields the stated sample complexity and runtime, and parity-to-marginal conversion preserves $\ell_\infty$ error $\le (1 - 2^{-k})\alpha < \alpha$. $\blacksquare$

---

## 6. Barriers and Limitations for Remaining Open Frontiers

1. **Why Constant-Degree SoS Perturb-and-Project Cannot Beat $d^{3/4}$ for $k = 3$:**
   By Sum-of-Squares lower bounds for random 3-XOR / random 3-tensors (Kothari–Mori–O'Donnell–Witmer, STOC 2017; Bhattiprolu–Guruswami–Lee, SODA 2017; Hopkins–Kothari–Potechin–Raghavendra–Schramm–Steurer, FOCS 2017), for uniform $W$ on $\binom{[d]}{3}$, every constant-degree $\ell = O(1)$ SoS relaxation satisfies $\mathbb{E}_{\widetilde{G}}[\sup_{Y \in \mathcal{K}_{\mathrm{SoS}, \ell}^{(3)}} \langle \widetilde{G}, Y \rangle] = \tilde{\Omega}(d^{3/4})$ (random Gaussian 3-tensor SoS value $\tilde{\Theta}(d^{9/4})$ divided by $\sqrt{\binom{d}{3}} = \Theta(d^{3/2})$). Thus closing the gap from $d^{3/4}$ to the information-theoretic $d^{1/2}$ requires either super-constant SoS degree (super-polynomial time) or a fundamentally non-SoS-projection mechanism.
2. **Why $1/\alpha^2$ Is Tight for Euclidean Perturb-and-Project (A Mechanism-Specific Limitation, Not a Problem Lower Bound):**
   Even for $k = 2$, the $1/\alpha^2$ dependence is inherent to Euclidean Perturb-and-Project onto the elliptope $\mathcal{E}_d$ rather than a loose analysis. At $T = I_d \in \mathcal{E}_d$ under uniform weights $W_{ab} = 1/d^2$, taking the top $r = \lfloor 1/\alpha^2 \rfloor$ eigenvectors $V \in \mathbb{R}^{d \times r}$ of $\widetilde{G}$ and forming the diagonal-normalized rank-$r$ Gram matrix $Y = D^{-1/2} V V^\top D^{-1/2} \in \mathcal{E}_d$ achieves $\|Y - I_d\|_W = \Theta(\alpha)$ while $\langle \widetilde{G}, Y - I_d \rangle = \Theta(\sigma_0 \sqrt{d})$ (verified numerically in `verify.py` Test 4). Hence the localized Gaussian width of $\mathcal{E}_d$ around $T = I_d$ does not shrink linearly with $\alpha$, blocking a $1/\alpha$ sample-complexity bound for this projection mechanism (this is a limitation of Perturb-and-Project, not an information-theoretic or computational lower bound for DP marginal release itself).
3. **Remark on Regime 2 ($k = \omega(1)$, $n = \mathrm{poly}(d)$, $\mathrm{poly}(d, n)$ Time — Vadhan's Open Problem 7.8):**
   - **Algorithmic barrier:** Constant-degree SoS fails at $k = \omega(1)$ (degree $\ge 2k - 2$ gives runtime $d^{\Omega(k)}$ and width $d^{\Omega(k)}$). Polynomial approximation (TUV12) is bottlenecked by the $\Theta(\sqrt{k})$ approximate degree of $\mathrm{OR}_k$ (Paturi 1992; Nisan–Szegedy 1994), giving $d^{\Theta(\sqrt{k})}$.
   - **Informal barrier for existing cryptographic hardness frameworks (non-synthetic data structures):** All known non-synthetic hardness proofs (Ullman, STOC 2013; Bun–Zhandry, TCC 2016; Kowalczyk–Malkin–Ullman–Zhandry, TCC 2016 / CRYPTO 2018) reduce from traitor tracing / fingerprinting codes whose tracing or decryption predicate lies inside the query class. Extending those reductions directly to $k = O(\log d)$-way marginals would require embedding a secure cryptographic primitive (such as a PRF or traitor-tracing decryption predicate) inside $k$-conjunctions; however, $k$-conjunctions of arity $k = O(\log d)$ have Fourier weight concentrated on low degree and admit quasipolynomial-time learning/distinguishing heuristics, so no known cryptographic construction fits inside this class. Thus both polynomial-time algorithms and non-synthetic hardness for $k = O(\log d)$-way marginals remain open.

---

## 7. Self-Adversarial Audit & Numerical Verification (`verify.py`)

### Audit & Revision Checklist
- **Symmetry of $\mathcal{K}_{\mathrm{SoS}, 4}^{(3)}$ for even-degree parities:** Explicitly split $\langle \widetilde{G}, \hat{T} - \mu(D) \rangle \le \sup_Y \langle \widetilde{G}, Y \rangle + \sup_Y \langle -\widetilde{G}, Y \rangle$ rather than assuming sign symmetry.
- **Tail cutoff in dyadic bucketing:** Cutoff $d^{-5}$ (general odd $k$: $d^{-2k}$) ensures tail contribution $\le \sqrt{d}$ (general odd $k$: $\le 1$).
- **Minimal peeling in Lemma 1:** Removed unused peels $P_{23}$ and $V_1$; verified that only $P_{12}, P_{13}, V_2, V_3$ are needed downstream.
- **Exact $\|X_{ab}\|_{\mathrm{op}}$, truncation tail constant, and deterministic norm bound:** Proved $\|X_{ab}\|_{\mathrm{op}} = \max(\Delta_{12, E_j}(a,b) - 1, 0) \le D$; repaired truncation threshold to $R_0 = \sqrt{40 D \ln(2d)} + 20 \ln(2d)$ so $\Pr[\|A^{(a)}\|_{\mathrm{op}} > R_0] \le (2d)^{-9}$ holds rigorously; repaired deterministic norm bound to $\|B^{(a)}_{R_p, C_q}\|_{\mathrm{op}} \le \|A^{(a)}\|_{\mathrm{op}}^2 \le \min(D, d)^2 \le d^2$ (valid even when $m > d^{5/2}$ and $D > d$).
- **Theorem 2 exact $\beta$- and $\delta$-dependence:** Repaired the third term of the sample-complexity lower bound to $\log^{3/2} d \sqrt{\log((\log d)/\beta)} L_\delta$ (capturing the $T^{3/2} \sqrt{\ln(4T/\beta)}$ sampling-composition term) and tracked $L_\delta = \sqrt{\log(1/\delta)\log((\log d)/\delta)}$ for all $\delta \in (0, 1/4)$.
- **Full proof of Theorem 3 & Semi-Random 3-XOR Corollary:** Promoted Theorem 3 from sketch to complete proof (including lower degrees $|U| < k$, overlapping tuples in $B^2, C^2$, explicit $k^3 e^k$ factor, and $I_N$ strict feasibility) and proved Corollary 1 for both simple and multi-hypergraph semi-random 3-XOR.

### `verify.py` Results (executed via `uv run --with numpy --with scipy python3 verify.py`)
All 5 test suites passed with exit code `0`:
1. **Test 1 (Exact Constants, Repaired Bounds & Algebraic Identities):** Verified $C_g = 1.303785 < 2$; boosting contraction gap $0.099702$ ($T = \lceil 11 \ln m_{\mathcal{Q}} \rceil$); exact parity-to-marginal conversion for $k = 3$ ($\le \frac{7}{8}\alpha$) and $k = 5$ ($\le \frac{31}{32}\alpha$); repaired truncation threshold $R_0 = \sqrt{40 D \ln(2 d^r)} + 20 \ln(2 d^r)$ achieving tail $\le (2 d^r)^{-9}$ and $2 R_0^2 \le 1400 D \ln^2(2 d^r)$; exact $\|u u^\top - \mathrm{diag}(u u^\top)\|_{\mathrm{op}} = \max(\Delta - 1, 0)$; and all 4 privacy/accuracy inequalities of repaired Theorem 2 across standard and extreme regimes ($\delta = 0.1$, $\beta = e^{-200}$).
2. **Test 2 (Adversarial Hypergraph Stress Test of Repaired Lemma 1 — 13 Families):** Tested 13 hypergraph families (original 6 plus asymmetric $a \times b \times c$ blocks `1×√d×d`, `√d×√d×d`, `√d×d×d`, `d^{1/4}×d^{3/4}×d`, `d^{3/4}-cube + random`, `two_slices_union`, and `√d Latin-square layers`) for $d \in \{12, 18, 24\}$ using **only** the minimal peels $P_{12}, P_{13}, V_2, V_3$. Every degree-bucketing inequality (1), deterministic norm bound $\|A^{(a)}\|_{\mathrm{op}}^2 \le \min(D, d)^2 \le d^2$, bucket-count bound $P, Q \le \lceil 5 \log_2 d \rceil$, and Markov inequality (3) held (max bucket ratio $0.1667 < 1$), and the empirical degree-4 SoS certificate normalized by $\sqrt{m} d^{3/4}$ stayed uniformly bounded in $[0.67, 2.23]$ with no growth in $d$.
3. **Test 3 (Exact Degree-4 SoS ADMM Projection & Small-$d$ Boosting Pipeline Smoke Test):** Verified exact $16 \times 16$ moment-matrix PSD feasibility ($d = 5$), verified $\|\hat{T} - T\|_W^2 \le 2\langle \widetilde{G}, \hat{T} - T \rangle$ on uniform and skewed $W$ (cutting weighted MSE from $1.13 \to 0.14$ and $1.08 \to 0.20$), and executed an end-to-end small-$d$ algorithmic **smoke test** of the full sampling + weighted Gaussian + ADMM projection + median boosting loop ($d = 5, n = 600, T = 7, S = 400$; all iterates PSD-feasible in $[-1, 1]$, boosted $\ell_\infty$ error $0.678 < 1$).
4. **Test 4 (Mechanism-Specific $1/\alpha^2$ Tightness Gadget at $T = I_d$, $k = 2$, $d = 200$):** Verified across $\alpha \in \{0.35, 0.25, 0.18, 0.12\}$ that $\|Y - I_d\|_W / \alpha \in [0.81, 0.99]$ while $\langle \widetilde{G}, Y - I_d \rangle / (\sigma_0 \sqrt{d}) \in [1.11, 1.71]$.
5. **Test 5 (Semi-Random 3-XOR Corollary & Theorem 3 $k = 5$ Structural Verification):** Verified deterministic soundness ($\mathrm{exact\_bias} \le \mathrm{SoS}_4\mathrm{\_bias}$ against brute-force optimization over all $2^6$ assignments) and $1/\sqrt{m}$ scaling ($\mathrm{SoS}_4 / (\sqrt{m} d^{3/4}) \in [0.44, 0.52]$) on both simple and $10\times / 50\times$ skewed multi-hypergraphs ($d = 6, N = 22$); verified strict feasibility of $I_{31}$ in degree-$8$ SoS ($k = 5, d = 5$) and strictly diagonal matrix covariance even in the presence of overlapping $r$-tuples in $B^2$.
