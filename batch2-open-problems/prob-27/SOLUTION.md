# Theoretical DP Open Problem #27: Explicit Small Constants for Polynomial-Time Private High-Dimensional Euclidean Clustering ($k$-Means & $k$-Median) with Linear-in-$k$ Additive Error

---

## Executive Summary & Scope of Contribution

**Problem.** Given $n$ points $X = \{x_1, \dots, x_n\} \subset B_2^d(1)$ and $k \ge 1$, design a **polynomial-time** $(\varepsilon, \delta)$-differentially private (DP) algorithm for high-dimensional Euclidean $k$-means ($p=2$) and $k$-median ($p=1$) outputting $k$ centers $\hat{C} = \{\hat{c}_1, \dots, \hat{c}_k\} \subset B_2^d(1)$ with
$$\mathrm{cost}_2^p(X; \hat{C}) := \sum_{i=1}^n \min_{c \in \hat{C}} \|x_i - c\|_2^p \;\le\; \gamma \cdot \mathrm{OPT}_{k,p}(X) + \mathrm{Add}_p(k, d, n, \varepsilon, \delta)$$
achieving small explicit constant multiplicative approximation $\gamma = O(1)$ alongside linear-in-$k$ and $\tilde{O}(k\sqrt{d}/\varepsilon)$ additive error.

**Relationship to Prior Work (Honest Positioning).**
Prior work already achieved $O(1)$ multiplicative approximation in polynomial time with linear-in-$k$ and $\tilde{O}(k\sqrt{d}/\varepsilon)$ additive error: **Chaturvedi–Nguyen–Xu** (AAAI'21, `arXiv:2009.01220`) for Euclidean $k$-means ($O((k\log^2 n \log(1/\delta) + k\sqrt{d\log(1/\delta)})/\varepsilon)$), and **Dupré la Tour–Henzinger–Saulpic** (ICML'24 Oral, `arXiv:2406.11649`, Lemma F.1) for general $(k,z)$-clustering, including both $k$-means and $k$-median ($O(k\sqrt{d}\cdot\mathrm{polylog}(n/\delta)/\varepsilon)$ in $k^{O(1)}\cdot n\log^2 n$ time). Moreover, in the high-dimensional regime $d \ge \mathrm{poly}_\alpha(k)$, **Ghazi–Kumar–Manurangsi** (NeurIPS'20, `arXiv:2008.08007`, Theorem 13) already obtain the stronger multiplicative ratio $w^*(1+\alpha)$—strictly better than $2w^*+1$ and $4w^*+1$—with additive error $\tilde{O}(k\sqrt{d}/\varepsilon) + k^{O_\alpha(1)}/\varepsilon$ (which is $\tilde{O}(k\sqrt{d}/\varepsilon)$ whenever $d \ge \mathrm{poly}_\alpha(k)$); our result holds uniformly across **all** $(k, d)$ without requiring $d \ge \mathrm{poly}_\alpha(k)$. In **finite** metric spaces with an explicit candidate set $V$, **Jones–Nguyen–Nguyen** (AAAI'21, `arXiv:2008.12388`, Lemma 4.7) already obtained the multiplicative factor $2w^* + 1 + O(\eta)$ for $k$-median (quoting $6.35$ in their introduction) using a small-to-large coverage and bicriteria-snapping pipeline analyzed via the round-independent privacy technique of **Gupta–Ligett–McSherry–Roth–Talwar** (SODA'10, `arXiv:0903.4510`, Theorems 6.3 and 8.3), and extended their pipeline to $k$-means (and general $\ell_2^p$) in Lemma 5.3 with multiplicative factor $O(2^{p-1} w^* (1+\eta)^p)$.

**What This Work Contributes.**
Our contribution is narrower and concrete: we obtain **explicit small multiplicative constants**—**$2w^* + 1 + \eta$** for Euclidean $k$-median and **$4w^* + 1 + \eta$** for Euclidean $k$-means—in **continuous high-dimensional Euclidean space** $B_2^d(1)$ uniformly for **all** $(k, d)$, with **linear-in-$k$** and $O(k\sqrt{d\log(1/\delta)}/\varepsilon)$ dimension-dependent additive error in polynomial time. Relative to prior work:
1. We lift the finite-metric $2w^*+1$ $k$-median pipeline of Jones–Nguyen–Nguyen (`2008.12388`, Lemma 4.7) into continuous high-dimensional Euclidean space and sharpen their $k$-means extension (Lemma 5.3, $O(2^{p-1}w^*(1+\eta)^p)$) to the explicit constant $4w^*+1+\eta$ via an exact Pythagorean decomposition in Stage 3, using constant-radius JL clipping, an exact volume-cancellation lattice with worst-case polynomial-time per-step sampling (colexicographic unranking), and a multi-scale ring-net greedy stage.
2. Compared to Dupré la Tour–Henzinger–Saulpic (`2406.11649`), constant-radius JL clipping eliminates the $\sqrt{2\log(n/\beta)}$ projected radius blowup. For lifting $k$-median without a $2^z$ multiplicative loss, prior work already achieves this via private convex ERM (**Bassily–Smith–Thakurta** FOCS'14, `arXiv:1405.7085`)—specifically **Ghazi–Kumar–Manurangsi** (`2008.08007`, Appendix D.1, Algorithm 10 & Corollary 55, giving $\sqrt{d}\cdot\mathrm{polylog}(n/(\delta\beta))/\varepsilon$ additive error) and **Nguyen** (`2009.13317`, Theorem 4, step 5). Our parallel DP-PGD $k$-median lift (Theorem 2.4(2)) sharpens these logarithmic factors to an explicit $O(R(m\sqrt{d\log(1/\delta)} + m\sqrt{\log(m/\beta)\log(1/\delta)})/\varepsilon)$ bound with a self-contained parallel analysis covering empty and collocated clusters.
3. **Comparison of the $d$-independent term with Chaturvedi–Nguyen–Xu (`2009.01220`):** Our Stage 1a term $\eta \cdot k \log(k/\beta) \log n \log\log n \log((\log\log n)/\delta)/\varepsilon$ compares to CNX's $k\log^2 n \log(1/\delta)/\varepsilon$ for $k$-means with two important caveats: first, the inequality $\log_2(k/\beta) < \log_2 n / \log_2\log_2 n$ constrains $k/\beta$ (giving $k/\beta < 25$ at $n = 10^6$ and $k/\beta < 69$ at $n = 10^9$), so for $\beta < 1/2$ this requires $k \le 12$ and $k \le 34$, and at $\beta = 0.05$ only $k \le 1$ and $k \le 3$; second, CNX Theorem 1.1 holds with failure probability polynomially small in $n$, and at matched failure probability $\beta = n^{-c}$ we have $\log(k/\beta) = \Theta(\log n)$, making our Stage 1a term larger than $k\log^2 n$ by a $\log\log n$ factor (plus $\log((\log\log n)/\delta)$ vs. $\log(1/\delta)$) for **every** $k$, apart from the $\eta$ prefactor (which trades directly against Stage 2's $\eta^{-2}$ term). Any reduction over CNX's $d$-independent term therefore requires both constant $\beta$ and very small $k$.

---

### Main Results

1. **Theorem 1 (Polynomial-Time $(\varepsilon, \delta)$-DP High-Dimensional Euclidean $k$-Means & $k$-Median with Explicit Small Constants).**
   Let $p \in \{1, 2\}$, $\eta \in (0, 1/4)$, $\beta \in (0, 1/2)$, $\delta \in (0, 1/2)$, and $\varepsilon > 0$. Given any black-box non-private polynomial-time $w^*$-approximation solver $\mathcal{B}$ for weighted Euclidean $k$-median ($p=1$) or $k$-means ($p=2$), there is an **explicit polynomial-time algorithm** outputting $k$ centers $\hat{C} \subset B_2^d(1)$ that is **$(\varepsilon, \delta)$-DP under add/remove adjacency** for **all** $\varepsilon > 0, \delta \in (0, 1)$ and **all** datasets (including degenerate, collocated, and empty instances). Under **substitution adjacency**, invoking the same algorithm with parameters $(\varepsilon', \delta') := (\varepsilon/2, \delta/(1 + e^{\varepsilon/2}))$ guarantees $(\varepsilon, \delta)$-DP with the same asymptotic utility bound.

   Whenever **$\varepsilon \in (0, \ln(1/\delta)]$**, with probability at least $1 - \beta$ (accounting for both the mechanism and any internal randomness of $\mathcal{B}$):
   $$\mathrm{cost}_2^p(X; \hat{C}) \;\le\; \gamma_p \cdot \mathrm{OPT}_{k,p}(X) + O\!\left(\frac{k \sqrt{d \log(1/\delta)}}{\varepsilon} + \frac{k \log(k/(\eta\beta)) \log(1/\eta) \log(1/\delta)}{\eta^2 \varepsilon} + \frac{\eta \cdot k \log(k/\beta) \log n \log\log n \log((\log\log n)/\delta)}{\varepsilon}\right),$$
   where (plugging in current non-private polynomial-time Euclidean baselines through late 2026):
   - **Euclidean $k$-median ($p=1$):** $\gamma_1 = \mathbf{2 w^* + 1 + \eta}$, yielding:
     - $\gamma_1 \approx \mathbf{4.44}$ via Byrka et al. (`arXiv:2610.31229`, $w^* = 1.71955$);
     - $\gamma_1 = 5 + \eta$ via Cohen-Addad–Grandoni–Lee–Schwiegelshohn–Svensson (`arXiv:2503.10972`, $w^* = 2 + \epsilon$);
     - $\gamma_1 \le 5.82$ via Cohen-Addad–Esfandiari–Mirrokni–Narayanan (STOC'22, `arXiv:2204.04828`, $w^* = 2.406$);
     - $\gamma_1 = 3 + \eta$ given an exact/PTAS solver ($w^* = 1$).
   - **Euclidean $k$-means ($p=2$):** $\gamma_2 = \mathbf{4 w^* + 1 + \eta}$, yielding:
     - $\gamma_2 \approx \mathbf{15.67}$ via Byrka et al. (`arXiv:2610.31229`, $w^* = 11/3 + \epsilon$);
     - $\gamma_2 \approx 15.78$ via Anand et al. (`arXiv:2607.14654`, $w^* = 3 + \ln 2 + \epsilon \approx 3.694$);
     - $\gamma_2 = 17 + \eta$ via Charikar et al. (STOC'26, $w^* = 4 + \epsilon$);
     - $\gamma_2 \le 24.65$ via Cohen-Addad–Esfandiari–Mirrokni–Narayanan (STOC'22, `arXiv:2204.04828`, $w^* = 5.912$);
     - $\gamma_2 = 5 + \eta$ given an exact/PTAS solver ($w^* = 1$).
   - **Runtime (High-Probability & Expected):** Because $\hat{n}$ in Step 0a contains unbounded Laplace noise, the discretization depths $L, L_2 = O(\log(\hat{n}/\eta))$ and DP-PGD step count $T = \max(1, \lceil 2\rho\hat{n}^2/d\rceil)$ are random. Conditioned on $\hat{n}$, every subroutine runs in worst-case polynomial time under the standard real-RAM arithmetic model for exponential weights; both on the $1 - \beta$ good event ($\hat{n} \le n + \frac{32\ln(16/\beta)}{\varepsilon}$) and in expectation over the Laplace draw, the runtime for $\varepsilon \in (0, \ln(1/\delta)]$ is $\mathrm{poly}\!\left(n, d, \log(1/\varepsilon), (k/(\eta\beta))^{O(\eta^{-2}\log(1/\eta))}\right)$—strictly polynomial in $(n, d, k, 1/\beta, \log(1/\varepsilon))$ for every fixed constant $\eta > 0$, with no $\mathrm{poly}(1/\varepsilon)$ blowup as $\varepsilon \to 0$ (since $\rho \hat{n}^2 = O(\rho n^2 + \log^2(1/\beta)/\log(1/\delta))$). *(Practicality caveat: as noted in Stage 2, the exponent $O(\eta^{-2}\log(1/\eta))$ makes $|\mathcal{F}|$ astronomical at small $\eta$, so Theorem 1 is a theoretical polynomial-time guarantee rather than a practical constant-factor algorithm.)*

2. **Technical Components:**
   - **Constant-Radius JL Clipping Lemma (Lemma 2.1):** Clipping random Johnson–Lindenstrauss projections $\Pi x_i \in \mathbb{R}^{d'}$ ($d' = O(\eta^{-2}\log(k/(\eta\beta)))$) deterministically to the **constant-radius ball $B_2^{d'}(5)$** perturbs clustering cost by at most $O(\eta^3)\mathrm{OPT}_{k,p}(X)$ for both $p=1$ and $p=2$, avoiding the $\sqrt{2\log(n/\beta)}$ radius blowup of Dupré la Tour et al. (`2406.11649`).
   - **Exact Volume-Cancellation Lattice & Worst-Case Polynomial-Time Sampling (Lemma 2.2):** On the cubic lattice $\Lambda_r = \frac{r}{\sqrt{d'}}\mathbb{Z}^{d'} \cap [-5,5]^{d'}$, the $(d')^{-d'/2}$ factor in cell volume cancels the $(d')^{-d'/2}$ factor in Euclidean ball volume, yielding covering radius $r/2$, local packing bound $|\Lambda_r \cap B_2^{d'}(x, cr)| \le (\sqrt{2\pi e}(c + 1/2))^{d'}$, exact branch-and-bound DFS enumeration in $O(d'\cdot(\sqrt{2\pi e}(c+1/2))^{d'})$ worst-case time, and worst-case polynomial-time exact sampling via deterministic colexicographic unranking.
   - **Adaptive Hazard / Supermartingale Privacy Bound (Theorem 2.3 — Restatement & Sharpening of GLMRT SODA'10):** A clean, self-contained restatement of the round-independent privacy argument of Gupta–Ligett–McSherry–Roth–Talwar (SODA'10, `0903.4510`, Theorems 6.3 & 8.3)—also adapted to clustering in Jones–Nguyen–Nguyen (`2008.12388`, Lemma 4.1), Chaturvedi–Nguyen–Xu (`2009.01220`, Lemma 6.2), Dupré la Tour et al. (`2406.11649`, Lemma F.2), and Chaturvedi–Nguyen–Zakynthinou (`2005.14717`)—with a slightly sharper constant ($1/(1 - e^{-1}) \approx 1.58$ vs. $e - 1 \approx 1.72$) and history-dependent base measures $\pi_j$. Applied to Smallest-Radius-First Mettu–Plaxton with dummy stop-option $\bot_\ell$ (Stage 1a) and Multi-Scale Ring-Net Submodular Bicriteria Refinement (Stage 2).
   - **Parallel Lifting for Both $k$-Means and $k$-Median — Optimal up to $\sqrt{\log(1/\delta)}$ (Theorem 2.4):** Parallel Gaussian sum/count lifting ($p=2$) and parallel full-batch DP-PGD with a data-independent deterministic step size ($p=1$, sharpening the $\mathrm{polylog}(n/(\delta\beta))$ factors of the private-ERM $k$-median lifts in Ghazi–Kumar–Manurangsi `2008.08007` Alg. 10 / Cor. 55 and Nguyen `2009.13317` Thm 4 via Bassily–Smith–Thakurta `1405.7085`, while handling collocated points and empty clusters cleanly) lift the low-dimensional Voronoi partition back to $B_2^d(1)$ with zero multiplicative loss and $O(k\sqrt{d\log(1/\delta)}/\varepsilon)$ additive error.

3. **Theorem 2 (Self-Contained Gaussian Fingerprinting Lower Bound Refining Peter–Tsfadia–Ullman COLT'24).**
   **Peter–Tsfadia–Ullman** (COLT'24, `arXiv:2307.07604`, Theorem 7.5) already established that for $(k,z)$-clustering, unless $k$ is exponentially large in $d/\lambda^{2/z}$, any private algorithm succeeding even with probability $\beta$ at multiplicative factor $\lambda$ incurs additive error $\xi \ge 2^{-O(z)}\cdot k\sqrt{d/\lambda^{2/z}} / \log^{1.5}(kd/(\beta\lambda^{2/z}))$ (i.e., $k\sqrt{d/\gamma}/\log^{1.5}$ for $k$-means and $k\sqrt{d}/(\gamma\log^{1.5})$ for $k$-median). Theorem 2 removes the $\log^{1.5}$ factor, makes the $1/\varepsilon$ dependence explicit, and gives a short self-contained Gaussian Stein-identity proof under stronger hypotheses—specifically requiring an **expected-cost** guarantee (whereas PTU excludes algorithms that succeed only with probability $\beta$) as well as stronger conditions on $n$, $d$, $\delta$, and $\gamma$:
   For $p \in \{1, 2\}$, $k \ge 1$, $\varepsilon \in (0, 2]$, $d \ge C_0 \log(k/\varepsilon)$, $1 \le \gamma \le (c_\gamma \sqrt{d}/\varepsilon)^p$, and $\delta \ln(1/\delta) \le \frac{c_\delta \varepsilon}{\sqrt{d}}$, any $(\varepsilon, \delta)$-DP algorithm under substitution adjacency (and hence any $(\varepsilon, \delta)$-DP add/remove algorithm for $\varepsilon \in (0, 1]$, via $(2\varepsilon, (1+e^\varepsilon)\delta)$) on $B_2^d(1)$ achieving expected cost $\le \gamma \cdot \mathrm{OPT}_{k,p}(X) + A$ on all datasets of size $n = \Theta\!\left(\frac{k\sqrt{d}}{\varepsilon \gamma^{1/p}}\right)$ must satisfy
   $$A = \Omega\!\left(\frac{k \sqrt{d}}{\varepsilon \sqrt{\gamma}}\right) \quad (p=2, \; k\text{-means}), \qquad A = \Omega\!\left(\frac{k \sqrt{d}}{\varepsilon \gamma}\right) \quad (p=1, \; k\text{-median}).$$

4. **What Remains Open.**
   Two sharper frontiers remain open (discussed in Section 5):
   - Achieving $\gamma = w^* + \eta$ in polynomial time with strictly linear-in-$k$ and $\tilde{O}(k\sqrt{d}/\varepsilon)$ additive error **for all $(k, d)$** (without requiring $d \ge \mathrm{poly}_\eta(k)$ as in Ghazi–Kumar–Manurangsi NeurIPS'20, Theorem 13, and without the $2\times$/$4\times$ bicriteria snapping overhead).
   - Eliminating the residual $\log n \log\log n \log((\log\log n)/\delta)$ factor in the $d$-independent term (which is already dominated by the $k\sqrt{d\log(1/\delta)}/\varepsilon$ term whenever $d \ge \Omega(\eta^2 \log^2(k/\beta)\log^2 n (\log\log n)^2 \log(1/\delta))$ for $\delta \le 1/\log\log n$).

---

## 1. Verified State-of-the-Art Literature Survey (Through Late 2026)

| Work | Venue / ID | Problem | Time | Multiplicative $\gamma$ | Additive Error in $B_2^d(1)$ |
|---|---|---|---|---|---|
| **Gupta, Ligett, McSherry, Roth, Talwar** (2010) | SODA'10, [`arXiv:0903.4510`](https://arxiv.org/abs/0903.4510) | Finite-metric $k$-median (local search) + Thms 6.3, 8.3 (GLMRT hazard DP) | Poly | $6$ | $\tilde{O}(k^2 \log^2 n / \varepsilon)$ |
| **Kaplan & Stemmer** (2018) | NeurIPS'18, [`arXiv:1804.08001`](https://arxiv.org/abs/1804.08001) | Euclidean $k$-means | Poly | $O(1)$ | $\tilde{O}\!\left((k^{1.01} d^{0.51} + k^{1.5})/\varepsilon\right)$ |
| **Chaturvedi, Nguyen, Zakynthinou** (2020) | [`arXiv:2005.14717`](https://arxiv.org/abs/2005.14717) | Decomposable submodular maximization (GLMRT-style privacy) | Poly | $1 - 1/e$ (monotone) | $\tilde{O}(\text{rank}/\varepsilon)$ |
| **Ghazi, Kumar, Manurangsi** (2020) | NeurIPS'20, [`arXiv:2008.08007`](https://arxiv.org/abs/2008.08007) | Euclidean $k$-means & $k$-median (incl. App. D.1 Alg. 10 / Cor. 55 BST'14 lift) | Poly | $w^*(1+\alpha)$ | Thm 13: $\tilde{O}(k\sqrt{d}/\varepsilon) + k^{O_\alpha(1)}/\varepsilon$ (near-optimal when $d \ge \mathrm{poly}_\alpha(k)$) |
| **Jones, Nguyen, Nguyen** (2020/21) | AAAI'21, [`arXiv:2008.12388`](https://arxiv.org/abs/2008.12388) | Finite-metric $k$-median & Euclidean $k$-means | Poly | **$2M + 1 + O(\alpha)$** ($k$-med, Lem. 4.7, quoted $6.35$); **$O(2^{p-1}M(1+\alpha)^p)$** ($k$-means, Lem. 5.3) | Finite $k$-med: $O\!\left(\frac{Mk\Delta}{\varepsilon}(\dots + \ln n\ln(e/\delta))\right)$; Euclidean $k$-means: $\tilde{O}\!\left((k\log n + d^{0.51}k^{1.01})/\varepsilon\right)$ |
| **Chaturvedi, Nguyen, Xu** (2020/21) | AAAI'21, [`arXiv:2009.01220`](https://arxiv.org/abs/2009.01220) | Euclidean $k$-means | Poly | $O(1)$ | $O\!\left(\frac{k\log^2 n \log(1/\delta) + k\sqrt{d\log(1/\delta)}}{\varepsilon}\right)$ |
| **Nguyen** (2020) | [`arXiv:2009.13317`](https://arxiv.org/abs/2009.13317) | Euclidean $k$-means & $k$-median (reduction to $w^*(1+\alpha)$; Thm 4 step 5 BST'14 $1$-median lift) | Poly | $w^*(1+\alpha)$ | $\mathrm{poly}(k/\alpha)^{O(\log(1/\alpha)/\alpha^2)} \cdot \tilde{O}(d/\varepsilon)$ (via private net/coreset) |
| **Cohen-Addad, Epasto, Mirrokni, Narayanan, Zhong** (2022) | NeurIPS'22, OpenReview `9lQmaKMxIUD` | Euclidean $k$-means & $k$-median (MPC) | Poly (MPC) | $O(1)$ / $1+\eta$ | $\tilde{O}((k^{2.5} + k^{1.01}\sqrt{d})/\varepsilon)$ / $\mathrm{poly}(k,d)/\varepsilon$ |
| **Cohen-Addad et al.** (2022) | KDD'22, [`arXiv:2206.08646`](https://arxiv.org/abs/2206.08646) | Euclidean $k$-means & $k$-median (HST) | Near-linear | **$O(d^{3/2}\log n)$** | **$O(k d^2 \log^2 n / \varepsilon^2)$** |
| **Epasto, Mukherjee, Zhong** (2023/26) | AISTATS'26 (PMLR 300), [`arXiv:2307.07449`](https://arxiv.org/abs/2307.07449) | Continual-release streaming $k$-means/$k$-median | Sublinear space | $O(1)$ / $1+\eta$ | $\mathrm{poly}(k, d, \log T)/\varepsilon$ |
| **Peter, Tsfadia, Ullman** (2023/24) | COLT'24, [`arXiv:2307.07604`](https://arxiv.org/abs/2307.07604) | Lower bounds for $(k,z)$-clustering (Thm 7.5) | Any | Any $\lambda \ge 1$ | $\Omega_z\!\left(\frac{k\sqrt{d/\lambda^{2/z}}}{\log^{1.5}(kd/(\beta\lambda^{2/z}))}\right)$ (for $k$ sub-exponential in $d/\lambda^{2/z}$) |
| **Dupré la Tour, Henzinger, Saulpic** (2024) | ICML'24 Oral, [`arXiv:2406.11649`](https://arxiv.org/abs/2406.11649) | Unified Euclidean $(k,z)$-clustering | Poly ($k^{O(1)} n\log^2 n$) | Lemma F.1: $O(1)$; Informal Thm 1.1 (Thm 4.3 / Cor 4.4): $w^*(1+\alpha)$ ($k$-means) / $w^*(2^z+\alpha)$ (general) | Lemma F.1: $O(k\sqrt{d}\cdot\mathrm{polylog}(n/\delta)/\varepsilon)$; Informal Thm 1.1 (Table 1): $\tilde{O}((k^{O_\alpha(1)} + k\sqrt{d})/\varepsilon)$ (JL radius $\sqrt{2\log(n/\beta)}$) |
| **Ghazi, Guzmán, Kamath, Knop, Kumar, Manurangsi** (2026) | FORC'26, [`arXiv:2602.17488`](https://arxiv.org/abs/2602.17488) | Private coresets (OWF hardness) | Poly (OWF) | $\ell_\infty$ ($k=3$, const $\alpha$) / $\ell_2$ ($\alpha = \Theta(d^{-2})$) | Cryptographic impossibility of poly-time private coresets |
| **Humphries, Lin, Yekhanin** (2026) | [`arXiv:2606.00342`](https://arxiv.org/abs/2606.00342) | Empirical DP $k$-means (PE-means) | Poly | Empirical | Private evolution histograms |
| **Cohen et al.** (2026) | NeurIPS'26, [`arXiv:2608.27896`](https://arxiv.org/abs/2608.27896) | Online consistent DP clustering | Online | $O(1)$ | $\tilde{O}(k^{2.5}\sqrt{d})$ at constant $\varepsilon$ (semi-coreset) |
| **This Work (Theorem 1)** | — | **Euclidean $k$-median ($p=1$) & $k$-means ($p=2$)** | **Poly** | **$2w^*+1+\eta \approx 4.44$ ($p=1$)**<br>**$4w^*+1+\eta \approx 15.67$ ($p=2$)** | **$O\!\left(\frac{k\sqrt{d\log(1/\delta)}}{\varepsilon} + \frac{k\log(k/(\eta\beta))\log(1/\eta)\log(1/\delta)}{\eta^2\varepsilon} + \frac{\eta k\log(k/\beta)\log n \log\log n \log((\log\log n)/\delta)}{\varepsilon}\right)$** |

Non-private polynomial-time Euclidean baselines used as black boxes:
- **$k$-median:** Cohen-Addad–Esfandiari–Mirrokni–Narayanan (STOC'22, [`arXiv:2204.04828`](https://arxiv.org/abs/2204.04828), $w^* = 2.406$); Cohen-Addad–Grandoni–Lee–Schwiegelshohn–Svensson ([`arXiv:2503.10972`](https://arxiv.org/abs/2503.10972), $w^* = 2 + \epsilon$); Byrka et al. ([`arXiv:2610.31229`](https://arxiv.org/abs/2610.31229), $w^* = 1.71955$).
- **$k$-means:** Cohen-Addad–Esfandiari–Mirrokni–Narayanan (STOC'22, [`arXiv:2204.04828`](https://arxiv.org/abs/2204.04828), $w^* = 5.912$); Charikar–Cohen-Addad–Gao–Grandoni–Lee–van Wijland (STOC'26, $w^* = 4 + \epsilon$); Anand–Charikar–Cohen-Addad–Gao–Grandoni–Lee–Sharma–van Wijland ([`arXiv:2607.14654`](https://arxiv.org/abs/2607.14654), $w^* = 3 + \ln 2 + \epsilon \approx 3.694$); Byrka et al. ([`arXiv:2610.31229`](https://arxiv.org/abs/2610.31229), $w^* = 11/3 + \epsilon$).
- **JL dimensionality reduction:** Makarychev–Makarychev–Razenshteyn (STOC'19, [`arXiv:1811.03195`](https://arxiv.org/abs/1811.03195), Theorem 1.3): $d' = O(\eta^{-2}\log(k/(\eta\beta)))$ preserves all $k$-partitions for both $k$-means and $k$-median up to $1 \pm \eta$.

Full paper titles and bibliographic citations appear in the References section at the end of this document.

---

## 2. Core Technical Lemmas

### Preliminaries & Adjacency
Let $\mathcal{X} = B_2^d(1) = \{x \in \mathbb{R}^d : \|x\|_2 \le 1\}$. Datasets $D, D' \in \mathcal{X}^*$ are **add/remove neighbors** ($D \sim_{\mathrm{ar}} D'$) if $D' = D \cup \{x^*\}$ or $D = D' \cup \{x^*\}$ for a single point $x^* \in \mathcal{X}$ (multisets; collocated/duplicate points allowed). Datasets $D, D' \in \mathcal{X}^n$ are **substitution neighbors** ($D \sim_{\mathrm{sub}} D'$) if they differ in at most one record ($x_i \mapsto x_i'$). A randomized mechanism $\mathcal{M}$ is $(\varepsilon, \delta)$-DP if $\Pr[\mathcal{M}(D) \in E] \le e^\varepsilon \Pr[\mathcal{M}(D') \in E] + \delta$ for all measurable $E$ and all neighboring $D, D'$. Any $(\varepsilon', \delta')$-DP mechanism under add/remove adjacency is $(2\varepsilon', (1 + e^{\varepsilon'})\delta')$-DP under substitution adjacency; conversely, setting $(\varepsilon', \delta') := (\varepsilon/2, \delta/(1 + e^{\varepsilon/2}))$ converts an add/remove mechanism into an $(\varepsilon, \delta)$-DP substitution mechanism. Note that whenever $\varepsilon \in (0, \ln(1/\delta)]$ and $\delta \in (0, 1/2)$, we have $\varepsilon' = \varepsilon/2 \le \ln(1/\delta')$ and $\ln(1/\delta') = \ln(1/\delta) + \ln(1 + e^{\varepsilon/2}) \le 2\ln(1/\delta) + \ln 2 = \Theta(\ln(1/\delta))$.

For a dataset $Y = \{y_1, \dots, y_n\} \subset \mathbb{R}^m$, $p \in \{1, 2\}$, a center set $C \subset \mathbb{R}^m$, and a partition $\mathcal{P} = (P_1, \dots, P_r)$ of $[n]$:
$$\mathrm{cost}_2^p(Y; C) := \sum_{i=1}^n \min_{c \in C} \|y_i - c\|_2^p, \qquad \mathrm{cost}_2^p(Y; \mathcal{P}) := \sum_{j=1}^r \min_{c \in \mathbb{R}^m} \sum_{i \in P_j} \|y_i - c\|_2^p, \qquad \mathrm{OPT}_{k,p}(Y) := \min_{|C|=k} \mathrm{cost}_2^p(Y; C).$$
Note that for $Y \subset B_2^m(R)$, every optimal center $c_j^*$ lies in $\mathrm{conv}(Y) \subseteq B_2^m(R)$ because Euclidean projection $\mathrm{Proj}_{B_2^m(R)}$ onto the closed convex ball $B_2^m(R)$ is $1$-Lipschitz and strictly contracts distances from outside $B_2^m(R)$ to points inside $B_2^m(R)$.

---

### Lemma 2.1 (Data-Oblivious JL + Constant-Radius Clipping Lemma)
Let $p \in \{1, 2\}$, $\eta \in (0, 1/4]$, $\beta \in (0, 1/2)$, and $m \ge k$. Let $\Pi \in \mathbb{R}^{d' \times d}$ have i.i.d. $\mathcal{N}(0, 1/d')$ entries with
$$d' \;\ge\; C_{\mathrm{JL}} \cdot \frac{\log(m / (\eta \beta))}{\eta^2}$$
for a sufficiently large absolute constant $C_{\mathrm{JL}} > 0$. For any dataset $X = \{x_1, \dots, x_n\} \subset B_2^d(1)$, define the deterministically clipped projected dataset
$$\tilde{y}_i := \mathrm{Proj}_{B_2^{d'}(5)}(\Pi x_i) \in B_2^{d'}(5) \qquad (i = 1, \dots, n).$$
Then with probability at least $1 - \beta$ over $\Pi$ (using zero privacy budget):
1. **(Partition Preservation — MMR STOC'19):** For **every** $r$-partition $\mathcal{P}$ of $[n]$ with $r \le m$:
   $$(1 - \eta)\,\mathrm{cost}_2^p(X; \mathcal{P}) \;\le\; \mathrm{cost}_2^p(\Pi X; \mathcal{P}) \;\le\; (1 + \eta)\,\mathrm{cost}_2^p(X; \mathcal{P}).$$
2. **(Zero-Blowup Clipping Distortion):**
   $$\mathrm{OPT}_{k,p}(\tilde{Y}) \;\le\; (1 + \eta)\,\mathrm{OPT}_{k,p}(X) \qquad \text{and} \qquad \sum_{i=1}^n \|\Pi x_i - \tilde{y}_i\|_2^p \;\le\; \eta^4\,\mathrm{OPT}_{k,p}(X).$$
3. **(Cost Transfer & Reverse OPT Bound):** For **every** finite center set $\tilde{C} \subset \mathbb{R}^{d'}$ with $|\tilde{C}| \le m$ inducing Voronoi partition $\mathcal{Q}(\tilde{C})$ on $\tilde{Y}$:
   $$\mathrm{cost}_2^p(X; \mathcal{Q}(\tilde{C})) \;\le\; \frac{1 + \eta}{1 - \eta}\,\mathrm{cost}_2^p(\tilde{Y}; \tilde{C}) + \frac{2\eta^3}{1 - \eta}\,\mathrm{OPT}_{k,p}(X).$$
   In particular, taking $\tilde{C}$ to be an optimal $k$-center set for $\tilde{Y}$ yields
   $$\mathrm{OPT}_{k,p}(X) \;\le\; \frac{1 + \eta}{1 - \eta - 2\eta^3}\,\mathrm{OPT}_{k,p}(\tilde{Y}) \;\le\; \frac{40}{23}\,\mathrm{OPT}_{k,p}(\tilde{Y}).$$

#### Proof
Item (1) is Theorem 1.3 of Makarychev–Makarychev–Razenshteyn (STOC 2019, `arXiv:1811.03195`) applied with failure probability $\beta/3$.

For the first inequality of Item (2) (covering **both** $p = 1$ and $p = 2$ without needing event $E$), let $\mathcal{P}^* = (P_1^*, \dots, P_k^*)$ be an optimal $k$-partition of $X$, and let $u_1, \dots, u_k \in \mathbb{R}^{d'}$ be optimal centers for the projected clusters $\Pi P_1^*, \dots, \Pi P_k^*$ in $\mathbb{R}^{d'}$ (so $\sum_{j=1}^k \sum_{i \in P_j^*} \|\Pi x_i - u_j\|_2^p = \mathrm{cost}_2^p(\Pi X; \mathcal{P}^*)$). Since $\mathrm{Proj}_{B_2^{d'}(5)}$ is $1$-Lipschitz, placing $k$ centers at $\tilde{u}_j := \mathrm{Proj}_{B_2^{d'}(5)}(u_j) \in B_2^{d'}(5)$ yields
$$\mathrm{OPT}_{k,p}(\tilde{Y}) \;\le\; \sum_{j=1}^k \sum_{i \in P_j^*} \|\mathrm{Proj}_{B_2^{d'}(5)}(\Pi x_i) - \mathrm{Proj}_{B_2^{d'}(5)}(u_j)\|_2^p \;\le\; \sum_{j=1}^k \sum_{i \in P_j^*} \|\Pi x_i - u_j\|_2^p \;=\; \mathrm{cost}_2^p(\Pi X; \mathcal{P}^*) \;\le\; (1 + \eta)\,\mathrm{OPT}_{k,p}(X),$$
where the last inequality uses Item (1).

For the second inequality of Item (2), fix an optimal $k$-center set $C^* = \{c_1^*, \dots, c_k^*\} \subset B_2^d(1)$ for $X$, and let $\Delta_i := x_i - c^*(x_i)$ where $c^*(x_i) \in C^*$ is closest to $x_i$. Then $\|\Delta_i\|_2 \le \|x_i\|_2 + \|c^*(x_i)\|_2 \le 2$ and $\sum_{i=1}^n \|\Delta_i\|_2^p = \mathrm{OPT}_{k,p}(X)$.
Define the event $E := \{ \forall j \in [k],\; \|\Pi c_j^*\|_2 \le 3/2 \}$. For each $j \in [k]$, since $\|c_j^*\|_2 \le 1$, $\|\Pi c_j^*\|_2^2$ is stochastically dominated by $\frac{1}{d'}\chi^2_{d'}$. By the Laurent–Massart tail bound ($\Pr[\chi^2_{d'} \ge d' + 2\sqrt{d' t} + 2t] \le e^{-t}$) with $t = 0.15 d'$, we have $1 + 2\sqrt{0.15} + 0.30 \approx 2.075 < 2.25 = (3/2)^2$, so $\Pr[\|\Pi c_j^*\|_2 > 3/2] \le e^{-0.15 d'}$. By a union bound over $j \in [k]$, $\Pr[E^c] \le k e^{-0.15 d'} \le \beta/3$ for $d' \ge 7 \ln(3k/\beta)$.

On event $E$, by the triangle inequality $\|\Pi x_i\|_2 \le \|\Pi c^*(x_i)\|_2 + \|\Pi \Delta_i\|_2 \le \frac{3}{2} + \|\Pi \Delta_i\|_2$, so
$$\|\Pi x_i - \tilde{y}_i\|_2 = (\|\Pi x_i\|_2 - 5)_+ \le (\|\Pi \Delta_i\|_2 - 3.5)_+ \le \|\Pi \Delta_i\|_2 \cdot \mathbf{1}_{\{\|\Pi \Delta_i\|_2 > 3.5\}}.$$
Since $\|\Delta_i\|_2 \le 2$, the event $\{\|\Pi \Delta_i\|_2 > 3.5\}$ implies $\{\|\Pi \Delta_i\|_2 > 1.75 \|\Delta_i\|_2\}$ (and is empty if $\Delta_i = 0$). For $\Delta_i \neq 0$, $Z_i := d' \|\Pi \Delta_i\|_2^2 / \|\Delta_i\|_2^2 \sim \chi^2_{d'}$, and $1.75^2 = 3.0625$. For $Z \sim \chi^2_{d'}$ and any $p \in \{1, 2\}$, Cauchy–Schwarz plus Laurent–Massart ($1 + 2\sqrt{0.35} + 0.70 \approx 2.883 < 3.0625$, so $\Pr[Z > 3.0625 d'] \le e^{-0.35 d'}$) yields
$$\mathbb{E}\!\left[(Z/d')^{p/2}\,\mathbf{1}_{\{Z > 3.0625 d'\}}\right] \;\le\; \sqrt{\mathbb{E}[(Z/d')^p] \cdot \Pr[Z > 3.0625 d']} \;\le\; \sqrt{3} \cdot e^{-0.175 d'},$$
using $\mathbb{E}[(Z/d')^2] = 1 + 2/d' \le 3$ and $\mathbb{E}[Z/d'] = 1$. By linearity of expectation,
$$\mathbb{E}\!\left[\mathbf{1}_E \sum_{i=1}^n \|\Pi x_i - \tilde{y}_i\|_2^p\right] \;\le\; \sqrt{3}\,e^{-0.175 d'} \sum_{i=1}^n \|\Delta_i\|_2^p = \sqrt{3}\,e^{-0.175 d'}\,\mathrm{OPT}_{k,p}(X).$$
By Markov's inequality, with probability at least $1 - \beta/3$ (in addition to $E$ and Item (1), total failure probability $\le \beta/3 + \beta/3 + \beta/3 = \beta$),
$$\sum_{i=1}^n \|\Pi x_i - \tilde{y}_i\|_2^p \;\le\; \frac{3\sqrt{3}}{\beta} e^{-0.175 d'}\,\mathrm{OPT}_{k,p}(X) \;\le\; \eta^4\,\mathrm{OPT}_{k,p}(X)$$
whenever $d' \ge 6 \ln(6/(\beta \eta^4))$.

For Item (3), let $\mathcal{Q} = (Q_1, \dots, Q_{|\tilde{C}|})$ be the Voronoi partition of $\tilde{Y}$ induced by $\tilde{C} = \{\tilde{c}_1, \dots, \tilde{c}_{|\tilde{C}|}\}$. By Item (1) and optimality of cluster centers in $\mathbb{R}^{d'}$,
$$(1 - \eta)\,\mathrm{cost}_2^p(X; \mathcal{Q}) \le \mathrm{cost}_2^p(\Pi X; \mathcal{Q}) \le \sum_{j=1}^{|\tilde{C}|} \sum_{i \in Q_j} \|\Pi x_i - \tilde{c}_j\|_2^p.$$
For $p=1$, the triangle inequality gives $\|\Pi x_i - \tilde{c}_j\|_2 \le \|\tilde{y}_i - \tilde{c}_j\|_2 + \|\Pi x_i - \tilde{y}_i\|_2$; for $p=2$, $(a+b)^2 \le (1+\eta)a^2 + (1+1/\eta)b^2$ gives $\|\Pi x_i - \tilde{c}_j\|_2^2 \le (1+\eta)\|\tilde{y}_i - \tilde{c}_j\|_2^2 + (1+1/\eta)\|\Pi x_i - \tilde{y}_i\|_2^2$. In both cases, summing over $i$ and invoking Item (2) gives
$$(1-\eta)\,\mathrm{cost}_2^p(X; \mathcal{Q}) \le (1+\eta)\,\mathrm{cost}_2^p(\tilde{Y}; \tilde{C}) + (1+1/\eta)\eta^4\,\mathrm{OPT}_{k,p}(X) \le (1+\eta)\,\mathrm{cost}_2^p(\tilde{Y}; \tilde{C}) + 2\eta^3\,\mathrm{OPT}_{k,p}(X).$$
Finally, choosing $\tilde{C} = \tilde{C}^* \subset B_2^{d'}(5)$ optimal for $\tilde{Y}$ gives $\mathrm{OPT}_{k,p}(X) \le \mathrm{cost}_2^p(X; \mathcal{Q}(\tilde{C}^*)) \le \frac{1+\eta}{1-\eta}\mathrm{OPT}_{k,p}(\tilde{Y}) + \frac{2\eta^3}{1-\eta}\mathrm{OPT}_{k,p}(X)$. Rearranging yields $(1 - \eta - 2\eta^3)\mathrm{OPT}_{k,p}(X) \le (1+\eta)\mathrm{OPT}_{k,p}(\tilde{Y})$; for $\eta \in (0, 1/4]$, $1 - \eta - 2\eta^3 \ge 23/32$, so $\frac{1+\eta}{1-\eta-2\eta^3} \le \frac{40}{23}$. $\square$

---

### Lemma 2.2 (Exact Volume-Cancellation Lattice, DFS Enumeration & Worst-Case Unranking)
Fix dimension $d' \ge 1$ and scale $r > 0$. Set step $s := r / \sqrt{d'}$ and half-width integer $M_r := \lceil 5\sqrt{d'}/r \rceil$, and define the cubic lattice covering $[-5, 5]^{d'}$:
$$\Lambda_r := \left\{ s \cdot m : m \in \{-M_r, \dots, M_r\}^{d'} \right\}, \qquad |\Lambda_r| = (2 M_r + 1)^{d'}.$$
Then:
1. **(Covering Radius $r/2$):** For every $x \in [-5, 5]^{d'}$, rounding each coordinate to the nearest grid point in $\Lambda_r$ yields $z \in \Lambda_r$ with $\|x - z\|_2 \le \frac{s\sqrt{d'}}{2} = \frac{r}{2}$.
2. **(Dimension-Free Local Packing):** For every $x \in \mathbb{R}^{d'}$ and every multiplier $c > 0$,
   $$\left|\Lambda_r \cap B_2^{d'}(x, c r)\right| \;\le\; \left(\sqrt{2\pi e}\,\left(c + \tfrac{1}{2}\right)\right)^{d'} \;\le\; \left(4.14\,\left(c + \tfrac{1}{2}\right)\right)^{d'}.$$
3. **(Exact Worst-Case DFS Enumeration):** Recursive coordinate-by-coordinate branch-and-bound (maintaining partial squared distance $\sum_{t=1}^j (z_t - x_t)^2 \le (cr)^2$) enumerates the closed ball $\Lambda_r \cap B_2^{d'}(x, cr)$ **exactly** in worst-case time $O\!\left(d' \cdot \left(4.14(c + 1/2)\right)^{d'}\right)$.
4. **(Worst-Case Uniform Sampling Outside an Excluded Set):** Given any explicit subset $U \subsetneq \Lambda_r$ of size $|U| < |\Lambda_r|$, a uniform random element of $\Lambda_r \setminus U$ can be sampled in **worst-case** time $O(|U|\,d'\,\log(2M_r+1) + |U|\log|U|)$ via colexicographic unranking.

#### Proof
(1) Since $M_r s = \lceil 5/s \rceil s \ge 5$, every coordinate $x_t \in [-5, 5]$ lies within $s/2$ of a grid coordinate $s m_t$ with $m_t \in \{-M_r, \dots, M_r\}$. Hence $\|x - z\|_\infty \le s/2$ and $\|x - z\|_2 \le \frac{s\sqrt{d'}}{2} = \frac{r}{2}$.

(2) Around each $z \in \Lambda_r \cap B_2^{d'}(x, cr)$, the open cube $Q_z = z + (-s/2, s/2)^{d'}$ has volume $s^{d'}$, the cubes $\{Q_z\}$ are pairwise disjoint, and every point $w \in Q_z$ satisfies $\|w - x\|_2 \le \|w - z\|_2 + \|z - x\|_2 \le \frac{s\sqrt{d'}}{2} + cr = (c + 1/2)r$. Thus $\bigcup_z Q_z \subseteq B_2^{d'}(x, (c + 1/2)r)$, giving
$$|\Lambda_r \cap B_2^{d'}(x, cr)| \le \frac{\mathrm{Vol}(B_2^{d'}((c+1/2)r))}{s^{d'}} = \frac{\pi^{d'/2}}{\Gamma(d'/2 + 1)}\,(d')^{d'/2}\,(c + 1/2)^{d'}.$$
By Stirling's bound $\Gamma(u + 1) \ge \sqrt{2\pi u}\,(u/e)^u$ (valid for all $u \ge 1/2$), with $u = d'/2$:
$$\frac{\pi^{d'/2} (d')^{d'/2}}{\Gamma(d'/2 + 1)} \le \frac{(\pi d')^{d'/2}}{\sqrt{\pi d'}\,(d'/(2e))^{d'/2}} = \frac{(2\pi e)^{d'/2}}{\sqrt{\pi d'}} \le (\sqrt{2\pi e})^{d'} \le (4.14)^{d'}.$$

(3) At DFS depth $j \in \{1, \dots, d'\}$, every visited prefix $(z_1, \dots, z_j)$ lies in $s\mathbb{Z}^j \cap B_2^j((x_1,\dots,x_j), cr)$. By the same volume argument in $\mathbb{R}^j$ (where each $j$-cube has half-diagonal $\frac{s\sqrt{j}}{2} \le \frac{r}{2}$), the number of depth-$j$ nodes is at most
$$N_j \le \frac{\mathrm{Vol}(B_2^j((c+1/2)r))}{s^j} \le \left(\sqrt{2\pi e}\,(c + 1/2)\,\sqrt{\frac{d'}{j}}\right)^j =: \left(A\sqrt{\frac{d'}{j}}\right)^j,$$
where $A = \sqrt{2\pi e}(c+1/2) > 2.06 > \sqrt{e}$. Since $\frac{d}{dj}\left[j \ln A + \frac{j}{2}\ln(d'/j)\right] = \ln A + \frac{1}{2}\ln(d'/j) - \frac{1}{2} > \frac{1}{2}\ln(d'/j) \ge 0$ for all $j \in [1, d']$, $N_j$ is strictly increasing in $j$, so $N_j \le N_{d'} \le A^{d'}$ for all $j$, and the entire DFS tree has at most $d' \cdot A^{d'}$ nodes.

(4) Identify each $s \cdot m \in \Lambda_r$ bijectively with its base-$B_r$ colexicographic integer rank $\mathrm{rank}(m) := \sum_{t=1}^{d'} (m_t + M_r) B_r^{t-1} \in \{0, 1, \dots, |\Lambda_r| - 1\}$ where $B_r := 2M_r + 1$ (using $O(d'\log B_r)$-bit exact integers). Compute and sort the list of distinct ranks $R_U = (r_0 < r_1 < \dots < r_{|U|-1})$ of $U$. Draw a uniform integer $u \in \{0, 1, \dots, |\Lambda_r| - |U| - 1\}$. By binary search over $i \in \{0, \dots, |U|\}$, find the smallest $i$ such that $r_i > u + i$ (with sentinel $r_{|U|} := |\Lambda_r|$); then $r^* := u + i$ is the exact $u$-th element of $\{0, \dots, |\Lambda_r|-1\} \setminus R_U$. Converting $r^*$ back to base $B_r$ yields a uniform sample from $\Lambda_r \setminus U$ in worst-case polynomial time. $\square$

*(Arithmetic Model Note: Throughout Stage 1a and Stage 2, "exact" sampling from the Exponential Mechanism assumes the standard real-RAM arithmetic model for computing and normalizing $e^{\varepsilon_0 q}$; under finite-precision arithmetic with $O(\mathrm{poly}(n, \log(1/\delta)))$ bits of precision, the resulting total variation error is negligible and absorbed into $\delta$.)*

---

### Theorem 2.3 (Adaptive Hazard / Supermartingale Privacy Bound — Restatement & Refinement of GLMRT SODA'10)
**Attribution.** This privacy argument originates with **Gupta–Ligett–McSherry–Roth–Talwar** (SODA'10, `arXiv:0903.4510`, Theorem 6.3 / Lemma 6.4 for set cover and Theorem 8.3 for fractional-gain submodular combinatorial public projects), and has been transferred to differentially private clustering and decomposable submodular maximization in **Chaturvedi–Nguyen–Zakynthinou** (`2005.14717`), **Jones–Nguyen–Nguyen** (`2008.12388`, Lemma 4.1), **Chaturvedi–Nguyen–Xu** (`2009.01220`, Lemma 6.2), and **Dupré la Tour–Henzinger–Saulpic** (`2406.11649`, Lemma F.2). We give a self-contained statement and proof allowing history-dependent base measures $\pi_j(\cdot \mid h_{j-1})$ (needed for Stage 1a's scale-dependent base measures) and tightening the constant slightly from $e - 1 \approx 1.72$ (GLMRT Theorem 8.3) to $1/(1 - e^{-1}) \approx 1.58$.

Let $\mathcal{U}$ be a finite universe. Consider a $K$-round adaptive mechanism $\mathcal{M}(D)$ outputting $\mathbf{u} = (u_1, \dots, u_K) \in \mathcal{U}^K$: in round $j = 1, \dots, K$, given history $h_{j-1} = (u_1, \dots, u_{j-1})$, a non-empty data-independent eligible set $\mathcal{E}_j(h_{j-1}) \subseteq \mathcal{U}$ and a data-independent, history-dependent base probability measure $\pi_j(\cdot \mid h_{j-1})$ on $\mathcal{E}_j(h_{j-1})$ ($\pi_j(u \mid h_{j-1}) > 0$, $\sum_{u \in \mathcal{E}_j(h_{j-1})} \pi_j(u \mid h_{j-1}) \le 1$) are fixed, each $u \in \mathcal{E}_j(h_{j-1})$ is assigned score
$$q_j(D; u \mid h_{j-1}) = q_j^{\mathrm{base}}(u \mid h_{j-1}) + \sum_{x \in D} g_j(x; u \mid h_{j-1})$$
where $q_j^{\mathrm{base}}$ is data-independent and $g_j(x; u \mid h_{j-1}) \ge 0$ is non-negative, and $u_j \in \mathcal{E}_j(h_{j-1})$ is sampled with probability
$$p_j(u \mid D, h_{j-1}) = \frac{\pi_j(u \mid h_{j-1})\,\exp(\varepsilon_0\,q_j(D; u \mid h_{j-1}))}{Z_j(D \mid h_{j-1})}.$$
Suppose there exists a deterministic constant $M > 0$ such that for **every** $x \in \mathcal{X}$:
1. $0 \le g_j(x; u \mid h_{j-1}) \le M$ for all $j$, all valid histories $h_{j-1}$, and all $u \in \mathcal{E}_j(h_{j-1})$; and
2. $\sum_{j=1}^K g_j(x; u_j \mid h_{j-1}) \le M$ for **every** valid transcript $\mathbf{u} = (u_1, \dots, u_K)$.

Then for any $\varepsilon > 0$ and $\delta \in (0, 1)$, setting
$$B_\delta := \frac{1 + \ln(1/\delta)}{1 - e^{-1}}, \qquad \varepsilon_0 := \frac{\ln(1 + \varepsilon / B_\delta)}{M},$$
the mechanism $\mathcal{M}$ is **$(\varepsilon, \delta)$-DP under add/remove adjacency** (for **arbitrary** $K \ge 1$). Moreover, whenever $\varepsilon \le \ln(1/\delta)$, we have $\varepsilon / B_\delta < 1 - e^{-1} < 1$, and hence $\varepsilon_0 \ge \frac{\ln 2}{M B_\delta}\,\varepsilon = \Theta\!\left(\frac{\varepsilon}{M \log(1/\delta)}\right)$.

#### Proof
Fix any add/remove neighboring datasets $D$ and $D' = D \cup \{x^*\}$. Note that $\varepsilon_0 M = \ln(1 + \varepsilon / B_\delta) \le \varepsilon / B_\delta < \varepsilon$ (since $B_\delta > 1.58$), and $(e^{\varepsilon_0 M} - 1) B_\delta = \varepsilon$. For any valid history $h_{j-1}$ and $u \in \mathcal{E}_j(h_{j-1})$, define $Y_j(u \mid h_{j-1}) := g_j(x^*; u \mid h_{j-1}) / M \in [0, 1]$. By Assumption (2), $\sum_{j=1}^K Y_j(u_j \mid h_{j-1}) \le 1$ deterministically for every valid transcript $\mathbf{u}$.

**Direction 1 ($D' \to D$, pure $\varepsilon$-DP):** Since $g_j(x^*; u \mid h_{j-1}) \ge 0$ for all $u \in \mathcal{E}_j(h_{j-1})$, we have $Z_j(D' \mid h_{j-1}) \ge Z_j(D \mid h_{j-1})$ in every round $j$. Because $\pi_j(u_j \mid h_{j-1})$ is data-independent, it cancels in every likelihood ratio, giving
$$\frac{\Pr[\mathcal{M}(D') = \mathbf{u}]}{\Pr[\mathcal{M}(D) = \mathbf{u}]} = \prod_{j=1}^K \left(e^{\varepsilon_0 M Y_j(u_j \mid h_{j-1})}\,\frac{Z_j(D \mid h_{j-1})}{Z_j(D' \mid h_{j-1})}\right) \le \exp\!\left(\varepsilon_0 M \sum_{j=1}^K Y_j(u_j \mid h_{j-1})\right) \le e^{\varepsilon_0 M} \le e^\varepsilon.$$
Summing over any event $E \subseteq \mathcal{U}^K$ yields $\Pr[\mathcal{M}(D') \in E] \le e^\varepsilon \Pr[\mathcal{M}(D) \in E]$.

**Direction 2 ($D \to D'$, $(\varepsilon, \delta)$-DP):** Let $\mu_j(h_{j-1}) := \mathbb{E}_{u \sim p_j(\cdot \mid D, h_{j-1})}[Y_j(u \mid h_{j-1})] \in [0, 1]$. By convexity of $t \mapsto e^{\varepsilon_0 M t}$ on $[0, 1]$, we have $e^{\varepsilon_0 M Y_j} \le 1 + (e^{\varepsilon_0 M} - 1) Y_j$. Taking expectation over $u \sim p_j(\cdot \mid D, h_{j-1})$ yields
$$\frac{Z_j(D' \mid h_{j-1})}{Z_j(D \mid h_{j-1})} = \mathbb{E}_{u \sim p_j(\cdot \mid D, h_{j-1})}\!\left[e^{\varepsilon_0 M Y_j(u \mid h_{j-1})}\right] \le 1 + (e^{\varepsilon_0 M} - 1)\mu_j(h_{j-1}) \le \exp\!\left((e^{\varepsilon_0 M} - 1)\mu_j(h_{j-1})\right).$$
Since $e^{-\varepsilon_0 M Y_j(u_j \mid h_{j-1})} \le 1$, every valid transcript $\mathbf{u}$ satisfies
$$\frac{\Pr[\mathcal{M}(D) = \mathbf{u}]}{\Pr[\mathcal{M}(D') = \mathbf{u}]} \le \exp\!\left((e^{\varepsilon_0 M} - 1)\sum_{j=1}^K \mu_j(h_{j-1})\right).$$
Define the good set $G := \{\mathbf{u} : \sum_{j=1}^K \mu_j(h_{j-1}) \le B_\delta\}$. On $G$, $\Pr[\mathcal{M}(D) = \mathbf{u}] \le e^{(e^{\varepsilon_0 M} - 1) B_\delta}\Pr[\mathcal{M}(D') = \mathbf{u}] = e^\varepsilon \Pr[\mathcal{M}(D') = \mathbf{u}]$.

To bound $\Pr_{\mathcal{M}(D)}[G^c]$, define the adapted process $W_0 := 1$ and
$$W_t := \exp\!\left(\sum_{j=1}^t \left((1 - e^{-1})\mu_j(h_{j-1}) - Y_j(u_j \mid h_{j-1})\right)\right) \qquad (t = 1, \dots, K).$$
By convexity of $y \mapsto e^{-y}$ on $[0, 1]$, $e^{-Y_t} \le 1 - (1 - e^{-1}) Y_t$, hence
$$\mathbb{E}[e^{-Y_t(u_t \mid h_{t-1})} \mid h_{t-1}] \le 1 - (1 - e^{-1})\mu_t(h_{t-1}) \le \exp\!\left(-(1 - e^{-1})\mu_t(h_{t-1})\right),$$
so $\mathbb{E}[W_t \mid h_{t-1}] \le W_{t-1}$ and by induction $\mathbb{E}_{\mathcal{M}(D)}[W_K] \le 1$. Since $\sum_{j=1}^K Y_j(u_j \mid h_{j-1}) \le 1$ deterministically, $W_K \ge e^{-1}\exp\!\left((1 - e^{-1})\sum_{j=1}^K \mu_j(h_{j-1})\right)$. By Markov's inequality,
$$\Pr_{\mathcal{M}(D)}[\mathbf{u} \notin G] = \Pr_{\mathcal{M}(D)}\!\left[(1 - e^{-1})\sum_{j=1}^K \mu_j(h_{j-1}) > 1 + \ln(1/\delta)\right] \le e^{-(1 + \ln(1/\delta))} \cdot e \cdot \mathbb{E}_{\mathcal{M}(D)}[W_K] \le \delta.$$
Hence for every event $E \subseteq \mathcal{U}^K$,
$$\Pr[\mathcal{M}(D) \in E] \le \Pr[\mathcal{M}(D) \in E \cap G] + \Pr[\mathcal{M}(D) \in G^c] \le e^\varepsilon \Pr[\mathcal{M}(D') \in E] + \delta.$$
Finally, when $\varepsilon \le \ln(1/\delta)$, $\frac{\varepsilon}{B_\delta} = \frac{(1 - e^{-1})\varepsilon}{1 + \ln(1/\delta)} < 1 - e^{-1} < 1$, and concavity of $\ln(1 + t)$ on $[0, 1]$ gives $\ln(1 + t) \ge (\ln 2)\,t$. $\square$

---

### Theorem 2.4 (Parallel Lifting to $B_2^d(R)$ for Both $k$-Means and $k$-Median — Optimal up to $\sqrt{\log(1/\delta)}$)
**Attribution.** Lifting a low-dimensional clustering partition to $B_2^d(R)$ for $k$-median without a $2^z$ multiplicative loss via private convex ERM (**Bassily–Smith–Thakurta**, FOCS'14, `arXiv:1405.7085`) is already used in **Ghazi–Kumar–Manurangsi** (NeurIPS'20, `arXiv:2008.08007`, Appendix D.1, Algorithm 10 & Corollary 55, yielding $\sqrt{d}\cdot\mathrm{polylog}(n/(\delta\beta))/\varepsilon$ additive error) and **Nguyen** (`arXiv:2009.13317`, Theorem 4, step 5). The contribution of Item (2) below is sharpening the logarithmic factors to an explicit $O(R(m\sqrt{d\log(1/\delta)} + m\sqrt{\log(m/\beta)\log(1/\delta)})/\varepsilon)$ bound (optimal in $m, d, \varepsilon$ up to $\sqrt{\log(1/\delta)}$) with a self-contained parallel analysis handling empty and collocated clusters.

Let $R > 0$, let $Q = (Q_1, \dots, Q_m)$ be a partition of $X \subset B_2^d(R)$ determined by a data-independent (already-private) mapping $x \mapsto j(x) \in \{1, \dots, m\}$, and let $\hat{n} \ge 1$ be a public/private integer count bound. Given privacy parameters $\varepsilon > 0$, $\delta \in (0, 1/2)$, and failure probability $\beta \in (0, 1/2)$, set exact zCDP budget
$$\rho := \left(\sqrt{\ln(1/\delta) + \varepsilon} - \sqrt{\ln(1/\delta)}\right)^2$$
(note that for $\varepsilon \in (0, \ln(1/\delta)]$, $\frac{\varepsilon^2}{(1+\sqrt{2})^2\ln(1/\delta)} \le \rho \le \frac{\varepsilon^2}{4\ln(1/\delta)}$, so $1/\sqrt{\rho} = \Theta(\sqrt{\ln(1/\delta)}/\varepsilon)$).
1. **($k$-Means, $p=2$, Parallel Gaussian Mean Lift):** Set $\sigma_n := 1/\sqrt{\rho}$, $\sigma_s := R/\sqrt{\rho}$, and threshold
   $$\tau := 4\sigma_n \sqrt{2\ln(8m/\beta)}.$$
   Release $\hat{s}_j = \sum_{x \in Q_j} x + g_j$ ($g_j \sim \mathcal{N}(0, \sigma_s^2 I_d)$) and $\hat{n}_j = |Q_j| + \nu_j$ ($\nu_j \sim \mathcal{N}(0, \sigma_n^2)$) independently for $j = 1, \dots, m$. Set $\hat{c}_j := \mathrm{Proj}_{B_2^d(R)}(\hat{s}_j / \hat{n}_j)$ if $\hat{n}_j \ge \tau$, else $\hat{c}_j := 0$.
   - This mechanism is **$(\varepsilon, \delta)$-DP** for all $\varepsilon > 0, \delta \in (0, 1)$ and all datasets (regardless of $\hat{n}$, empty clusters, or collocated points), runs in $O((n + m)d)$ time, and for $\varepsilon \in (0, \ln(1/\delta)]$, with probability at least $1 - \beta$:
     $$\mathrm{cost}_2^2(X; \hat{C}) \;\le\; \mathrm{cost}_2^2(X; Q) + O\!\left(R^2 \cdot \frac{m \sqrt{d \log(1/\delta)} + m \sqrt{\log(m/\beta)\log(1/\delta)}}{\varepsilon}\right).$$
2. **($k$-Median, $p=1$, Parallel Deterministic-Step-Size DP-PGD Lift):** Set
   $$T := \max\!\left(1,\;\left\lceil \frac{2\rho\,\hat{n}^2}{d}\right\rceil\right), \qquad \sigma := \sqrt{\frac{T}{2\rho}}, \qquad \alpha := \frac{R}{\sqrt{T(\hat{n}^2 + d\sigma^2)}}.$$
   For each $j \in [m]$ in parallel, start at $c_j^{(1)} = 0 \in B_2^d(R)$ and iterate for $t = 1, \dots, T$:
   $$c_j^{(t+1)} = \mathrm{Proj}_{B_2^d(R)}\!\left(c_j^{(t)} - \alpha\!\left(\sum_{x \in Q_j} g(c_j^{(t)}; x) + z_j^{(t)}\right)\right), \qquad z_j^{(t)} \sim \mathcal{N}(0, \sigma^2 I_d)\text{ i.i.d.},$$
   where $g(c; x) := \frac{c - x}{\|c - x\|_2}$ if $c \neq x$ and $g(x; x) := 0$ (valid subgradient of $\|\cdot - x\|_2$ with $\|g(c; x)\|_2 \le 1$). Output $\hat{c}_j := \frac{1}{T}\sum_{t=1}^T c_j^{(t)} \in B_2^d(R)$.
   - This mechanism is **$(\varepsilon, \delta)$-DP** unconditionally for all $\varepsilon > 0, \delta \in (0, 1)$ (even if $\hat{n} < n$ or clusters are empty/collocated), runs in $O((n + m)d + \rho \hat{n}^2 (n + m))$ time (note that for $\hat{n} = O(n + \log(1/\beta)/\varepsilon)$ and $\varepsilon \in (0, \ln(1/\delta)]$, $\rho \le \varepsilon^2 / (4\ln(1/\delta))$ gives $\rho \hat{n}^2 = O(\rho n^2 + \log^2(1/\beta)/\log(1/\delta))$, avoiding any $1/\varepsilon$ blowup as $\varepsilon \to 0$), and whenever $\hat{n} \ge n$ and $\varepsilon \in (0, \ln(1/\delta)]$, satisfies both in expectation and with probability at least $1 - \beta$:
     $$\mathbb{E}[\mathrm{cost}_2^1(X; \hat{C})] \;\le\; \mathrm{cost}_2^1(X; Q) + O\!\left(R \cdot \frac{m \sqrt{d \log(1/\delta)}}{\varepsilon}\right),$$
     $$\Pr\!\left[\mathrm{cost}_2^1(X; \hat{C}) \le \mathrm{cost}_2^1(X; Q) + O\!\left(R \cdot \frac{m \sqrt{d \log(1/\delta)} + m \sqrt{\log(m/\beta)\log(1/\delta)}}{\varepsilon}\right)\right] \ge 1 - \beta.$$

#### Proof
**(1) $k$-Means Lift:** Under add/remove adjacency, one point $x^* \in B_2^d(R)$ changes exactly one cluster sum $s_{j^*}$ by $x^*$ ($\|x^*\|_2 \le R$) and one cluster count $n_{j^*}$ by $1$. Rescaling sums by $1/R$, the joint release satisfies $\frac{\|x^*\|_2^2}{2\sigma_s^2} + \frac{1^2}{2\sigma_n^2} \le \frac{R^2}{2R^2/\rho} + \frac{1}{2/\rho} = \rho$-zCDP. By Bun–Steinke (TCC 2016, Prop. 1.3), $\rho$-zCDP implies $(\rho + 2\sqrt{\rho\ln(1/\delta)}, \delta)$-DP; by definition of $\rho$, $\rho + 2\sqrt{\rho\ln(1/\delta)} = (\sqrt{\ln(1/\delta)+\varepsilon}-\sqrt{\ln(1/\delta)})^2 + 2(\sqrt{\ln(1/\delta)+\varepsilon}-\sqrt{\ln(1/\delta)})\sqrt{\ln(1/\delta)} = \varepsilon$, so the release is exact $(\varepsilon, \delta)$-DP.

For utility, let $n_j = |Q_j|$ and $\mu_j = \frac{1}{n_j}\sum_{x \in Q_j} x \in B_2^d(R)$ (for $n_j > 0$). By the Pythagorean identity, $\mathrm{cost}_2^2(X; \hat{C}) \le \mathrm{cost}_2^2(X; Q) + \sum_{j=1}^m n_j \|\hat{c}_j - \mu_j\|_2^2$. Define $E_1 := \{ \forall j \in [m],\; |\nu_j| \le \tau/4 \}$. Since $\tau/4 = \sigma_n \sqrt{2\ln(8m/\beta)}$ and $\nu_j \sim \mathcal{N}(0, \sigma_n^2)$, the Gaussian tail bound gives $\Pr[|\nu_j| > \tau/4] \le 2\exp(-(\tau/4)^2/(2\sigma_n^2)) = \frac{\beta}{4m}$, so by a union bound $\Pr[E_1^c] \le \beta/4 < \beta/2$. On $E_1$:
- If $n_j < 2\tau$: since $\hat{c}_j, \mu_j \in B_2^d(R)$, $n_j \|\hat{c}_j - \mu_j\|_2^2 \le 4 R^2 n_j < 8 R^2 \tau = O(R^2 \sigma_n \sqrt{\log(m/\beta)})$.
- If $n_j \ge 2\tau$: then $\hat{n}_j \ge n_j - \tau/4 > \tau$ and $\hat{n}_j \ge n_j/2$. Since $\mathrm{Proj}_{B_2^d(R)}$ is $1$-Lipschitz and fixes $\mu_j \in B_2^d(R)$,
  $$\|\hat{c}_j - \mu_j\|_2 \le \left\|\frac{\hat{s}_j}{\hat{n}_j} - \frac{s_j}{n_j}\right\|_2 \le \frac{\|g_j\|_2 + \|\mu_j\|_2 |\nu_j|}{\hat{n}_j} \le \frac{2(\|g_j\|_2 + R|\nu_j|)}{n_j}.$$
  Combined with $\|\hat{c}_j - \mu_j\|_2 \le 2R$, we obtain the geometric-mean bound:
  $$n_j \|\hat{c}_j - \mu_j\|_2^2 \le \min\!\left(4 R^2 n_j,\;\frac{8(\|g_j\|_2^2 + R^2\nu_j^2)}{n_j}\right) \le \sqrt{4 R^2 n_j \cdot \frac{8(\|g_j\|_2^2 + R^2\nu_j^2)}{n_j}} \le 4\sqrt{2}\,R\,(\|g_j\|_2 + R|\nu_j|).$$
Summing over $j = 1, \dots, m$, $\sum_{j=1}^m \|g_j\|_2 \le \sqrt{m \sum_{j=1}^m \|g_j\|_2^2}$; since $\sum_{j=1}^m \|g_j\|_2^2 \sim \sigma_s^2 \chi^2_{md}$, Laurent–Massart gives $\sum_{j=1}^m \|g_j\|_2 \le \sigma_s \sqrt{m(md + 2\sqrt{md\ln(4/\beta)} + 2\ln(4/\beta))} = O(m R \sigma_n \sqrt{d} + R \sigma_n \sqrt{m\log(1/\beta)})$ with probability $\ge 1 - \beta/4$. Combining with $E_1$ (total failure probability $\le \beta/2 < \beta$) and adding the small-cluster terms $8 R^2 m \tau$ yields the claimed bound.

**(2) $k$-Median Lift:** Under add/remove adjacency, one point $x^*$ belongs to at most one cluster $Q_{j^*}$ and adds a subgradient $g(c_{j^*}^{(t)}; x^*)$ of $\ell_2$-norm $\le 1$ at each step $t \in [T]$. Hence the joint subgradient vector $(S_1^{(t)}, \dots, S_m^{(t)}) \in \mathbb{R}^{md}$ has $\ell_2$-sensitivity $\Delta_2 = 1$ at every step $t$. By adaptive composition of zCDP (Bun–Steinke 2016, Lemma 2.3), $T$ steps of the Gaussian mechanism with variance $\sigma^2 = T/(2\rho)$ satisfy $T \cdot \frac{1}{2\sigma^2} = \rho$-zCDP, hence exact $(\varepsilon, \delta)$-DP—unconditionally, even if $\hat{n} < n$.

For utility when $\hat{n} \ge n$, fix any cluster $j \in [m]$ and let $G_j(c) := \sum_{x \in Q_j} \|c - x\|_2$ with minimizer $c_j^* \in B_2^d(R)$. Since $\mathrm{Proj}_{B_2^d(R)}$ is non-expansive and $S_j^{(t)} \in \partial G_j(c_j^{(t)})$,
$$\|c_j^{(t+1)} - c_j^*\|_2^2 \le \|c_j^{(t)} - c_j^*\|_2^2 - 2\alpha\langle S_j^{(t)} + z_j^{(t)}, c_j^{(t)} - c_j^*\rangle + \alpha^2 \|S_j^{(t)} + z_j^{(t)}\|_2^2.$$
Using $\langle S_j^{(t)}, c_j^{(t)} - c_j^*\rangle \ge G_j(c_j^{(t)}) - G_j(c_j^*)$, telescoping $t = 1, \dots, T$, applying Jensen's inequality to $\bar{c}_j = \frac{1}{T}\sum_{t=1}^T c_j^{(t)}$, and noting $\|c_j^{(1)} - c_j^*\|_2 = \|c_j^*\|_2 \le R$:
$$G_j(\bar{c}_j) - G_j(c_j^*) \le \frac{R^2}{2\alpha T} + \frac{\alpha}{2T}\sum_{t=1}^T \|S_j^{(t)} + z_j^{(t)}\|_2^2 - \frac{1}{T}\sum_{t=1}^T \langle z_j^{(t)}, c_j^{(t)} - c_j^*\rangle.$$
In expectation: $\mathbb{E}[\langle z_j^{(t)}, c_j^{(t)} - c_j^*\rangle] = 0$ and $\mathbb{E}[\|S_j^{(t)} + z_j^{(t)}\|_2^2] \le |Q_j|^2 + d\sigma^2 \le \hat{n}^2 + d\sigma^2$. Substituting $\alpha = \frac{R}{\sqrt{T(\hat{n}^2 + d\sigma^2)}}$ and $T \ge \frac{2\rho \hat{n}^2}{d}$ (so $\frac{\hat{n}^2}{T} \le \frac{d}{2\rho}$ and $\frac{d\sigma^2}{T} = \frac{d}{2\rho}$):
$$\mathbb{E}[G_j(\bar{c}_j) - G_j(c_j^*)] \le R\sqrt{\frac{\hat{n}^2 + d\sigma^2}{T}} \le R\sqrt{\frac{d}{\rho}} = O\!\left(R\cdot\frac{\sqrt{d\log(1/\delta)}}{\varepsilon}\right).$$
For high probability, let $u := \ln(4m/\beta)$ and consider two cases:
- *Case A ($u \le T^2 d$):* (a) $\sum_{t=1}^T \|S_j^{(t)} + z_j^{(t)}\|_2^2 \le 2 T \hat{n}^2 + 2\sum_{t=1}^T \|z_j^{(t)}\|_2^2$, where $\sum_{t=1}^T \|z_j^{(t)}\|_2^2 \sim \sigma^2 \chi^2_{Td}$. By Laurent–Massart ($\Pr[\chi^2_{Td} \ge Td + 2\sqrt{Td\,u} + 2u] \le e^{-u} = \frac{\beta}{4m}$) and AM–GM ($2\sqrt{Td\,u} \le Td + u$), we have $\frac{1}{T}\sum_{t=1}^T \|z_j^{(t)}\|_2^2 \le 2d\sigma^2 + \frac{3\sigma^2 u}{T}$ with probability $\ge 1 - \frac{\beta}{4m}$. Plugging this and $\alpha = \frac{R}{\sqrt{T(\hat{n}^2 + d\sigma^2)}}$ into the telescoping bound gives $\frac{R^2}{2\alpha T} + \frac{\alpha}{2}(2\hat{n}^2 + 4d\sigma^2) \le \frac{5}{2}R\sqrt{\frac{\hat{n}^2 + d\sigma^2}{T}} \le \frac{5}{2}R\sqrt{\frac{d}{\rho}}$, while the leftover $\ln(4m/\beta)$ term satisfies
  $$\frac{\alpha}{2}\cdot\frac{6\sigma^2 u}{T} = \frac{3 R \sigma^2 u}{T\sqrt{T(\hat{n}^2 + d\sigma^2)}} \le \frac{3 R \sigma u}{T^{3/2}\sqrt{d}} = \frac{3 R u}{T\sqrt{2 d \rho}} = 3R\sqrt{\frac{u}{T^2 d}}\cdot\sqrt{\frac{u}{2\rho}} \le 3R\sqrt{\frac{u}{2\rho}},$$
  using $u \le T^2 d$ in the last step.
  (b) The martingale $M_j := -\frac{1}{T}\sum_{t=1}^T \langle z_j^{(t)}, c_j^{(t)} - c_j^*\rangle$ has conditionally Gaussian increments with variance $\le 4 R^2 \sigma^2 / T^2$ (since $\|c_j^{(t)} - c_j^*\|_2 \le 2R$), so $M_j$ is sub-Gaussian with variance proxy $\frac{4R^2\sigma^2}{T} = \frac{2R^2}{\rho}$, hence $|M_j| \le R\sqrt{\frac{4u}{\rho}}$ with probability $\ge 1 - \frac{\beta}{2m}$. Union bounding (a) and (b) gives failure probability $\le \frac{3\beta}{4m} < \frac{\beta}{m}$ per cluster.
- *Case B ($u > T^2 d$):* Since $\bar{c}_j, c_j^* \in B_2^d(R)$ and $|Q_j| \le n \le \hat{n}$, the deterministic bound $G_j(\bar{c}_j) - G_j(c_j^*) \le 2R|Q_j| \le 2R\hat{n}$ holds with probability $1$. Because $T \ge \frac{2\rho\hat{n}^2}{d}$, we have $\hat{n} \le \sqrt{\frac{dT}{2\rho}}$; moreover, $u > T^2 d$ implies $dT = \sqrt{d \cdot T^2 d} < \sqrt{d u} \le \frac{d + u}{2}$ (by AM–GM), so $\sqrt{dT} \le \sqrt{d/2} + \sqrt{u/2}$, and hence
  $$G_j(\bar{c}_j) - G_j(c_j^*) \le 2R\hat{n} \le 2R\sqrt{\frac{dT}{2\rho}} \le R\sqrt{\frac{d}{\rho}} + R\sqrt{\frac{u}{\rho}}.$$
In both cases, summing over $j = 1, \dots, m$ (total failure probability $\le \beta$) completes the proof. $\square$

---

## 3. Main Algorithm & Proof of Theorem 1

### Overview of the 4-Stage Algorithm $\mathcal{A}_{\mathrm{DP\text{-}Clust}}(X, k, p, \eta, \varepsilon, \delta, \beta)$

Privacy and failure-probability budget split (stated for **add/remove adjacency**; for **substitution adjacency**, call $\mathcal{A}_{\mathrm{DP\text{-}Clust}}$ with $(\varepsilon', \delta') = (\varepsilon/2, \delta/(1+e^{\varepsilon/2}))$):

| Stage | Privacy Budget $(\varepsilon_s, \delta_s)$ | Failure Probability $\beta_s$ |
|---|---|---|
| **Step 0a (Private Count $\hat{n}$)** | $(\varepsilon/16,\; 0)$ | $\beta/16$ |
| **Step 0b (JL Matrices $\Pi_0, \Pi$)** | $(0,\; 0)$ | $\beta/16 + \beta/16$ |
| **Stage 1a ($\mathsf{SRF\text{-}MP}$ Binary Search in $\mathbb{R}^{d_0'}$)** | $(\varepsilon/4,\; \delta/4)$ | $\beta/16$ |
| **Stage 1b (Lift $C_0$ to $\mathbb{R}^{d'}$)** | $(\varepsilon/16,\; \delta/8)$ | $\beta/8$ |
| **Stage 2 (Multi-Scale Ring-Net Submodular Greedy in $\mathbb{R}^{d'}$)** | $(\varepsilon/4,\; \delta/4)$ | $\beta/8$ |
| **Stage 3a (Private Weighted Summary on $C_{\mathrm{bi}}$)** | $(\varepsilon/8,\; \delta/8)$ | $\beta/8$ |
| **Stage 3b (Black-Box Non-Private $w^*$-Solver $\mathcal{B}$)** | $(0,\; 0)$ | $\beta/8$ *(0 if deterministic)* |
| **Stage 4 (Parallel Lift to $B_2^d(1)$, Optimal up to $\sqrt{\log(1/\delta)}$)** | $(\varepsilon/4,\; \delta/4)$ | $\beta/4$ |
| **Total** | **$(\varepsilon,\; \delta)$** | **$\le \beta$** |

---

### Step 0: Private Count Upper Bound & Independent Random Projections
1. Compute $\hat{n} := \max\!\left(1, \left\lceil n + \mathrm{Lap}(16/\varepsilon) + \frac{16\ln(16/\beta)}{\varepsilon}\right\rceil\right)$.
   - Pure $(\varepsilon/16, 0)$-DP. With probability $\ge 1 - \beta/16$: $n \le \hat{n} \le n + \frac{32\ln(16/\beta)}{\varepsilon}$.
2. Set global discretization depths
   $$L := \left\lceil \log_2(320 \max(\hat{n}, k)) \right\rceil, \qquad L_2 := \left\lceil \log_2(320 \max(\hat{n}, k) / \eta) \right\rceil,$$
   with geometric scales $r_\ell := 10 \cdot 2^{-\ell}$ for $\ell = 0, 1, \dots, L_2$ (so $r_L \le \frac{1}{32 \max(\hat{n}, k)}$ and $r_{L_2} \le \frac{\eta}{32 \max(\hat{n}, k)}$).
3. Sample two **independent** data-oblivious Gaussian JL matrices (each via Lemma 2.1 with $m = 2k$ and failure probability $\beta/16$):
   - $\Pi_0 \in \mathbb{R}^{d_0' \times d}$ with $d_0' := \lceil C_{\mathrm{JL}} \cdot 16 \ln(128 k / \beta) \rceil = O(\log(k/\beta))$ (constant distortion $\eta_0 = 1/4$).
   - $\Pi \in \mathbb{R}^{d' \times d}$ with $d' := \lceil C_{\mathrm{JL}} \cdot \eta^{-2} \ln(32 k / (\eta \beta)) \rceil = O(\eta^{-2}\log(k/(\eta\beta)))$ (distortion $\eta$).
   Define deterministically clipped datasets $\tilde{Y}_0 := \{\mathrm{Proj}_{B_2^{d_0'}(5)}(\Pi_0 x_i)\}_{i=1}^n \subset B_2^{d_0'}(5)$ and $\tilde{Y} := \{\mathrm{Proj}_{B_2^{d'}(5)}(\Pi x_i)\}_{i=1}^n \subset B_2^{d'}(5)$.

---

### Stage 1a: Smallest-Radius-First Private Mettu–Plaxton with Dummy Stop-Option $\bot_\ell$

#### Subroutine $\mathsf{SRF\text{-}MP}(\tilde{Y}_0, k, T, \varepsilon_1, \delta_1)$
Given threshold $T > 0$ and budget $(\varepsilon_1, \delta_1)$:
- Set $M_p := 10^p$, $B_{\delta_1} := \frac{1 + \ln(1/\delta_1)}{1 - e^{-1}}$, and $\varepsilon_0 := \frac{\ln(1 + \varepsilon_1 / B_{\delta_1})}{M_p}$.
- Initialize $C \leftarrow \emptyset$, $\ell \leftarrow L$ (smallest radius first).
- **While** $\ell \ge 0$ **and** $|C| < 2k$:
  1. Eligible set (strict exclusion of closed balls, matching the sampler exactly):
     $$\mathcal{E}_\ell(C) := \left\{ z \in \Lambda_{r_\ell} : d(z, C) > 8 r_\ell \right\} \cup \{\bot_\ell\} \;=\; \left(\Lambda_{r_\ell} \setminus \bigcup_{c \in C} B_2^{d_0'}(c, 8 r_\ell)\right) \cup \{\bot_\ell\},$$
     where $\Lambda_{r_\ell} \subset \mathbb{R}^{d_0'}$ is the Lemma 2.2 lattice covering $[-5, 5]^{d_0'}$.
  2. Scale-dependent (history-dependent) base measure: $\pi_\ell(\bot_\ell) = 1/2$, and $\pi_\ell(z) = \frac{1}{2 |\Lambda_{r_\ell}|}$ for all $z \in \Lambda_{r_\ell} \cap \mathcal{E}_\ell(C)$.
  3. Scores: $q_\ell(\tilde{Y}_0; \bot_\ell) := T$, and for $z \in \Lambda_{r_\ell} \cap \mathcal{E}_\ell(C)$:
     $$q_\ell(\tilde{Y}_0; z) := \mathrm{val}_{\tilde{Y}_0}(z, r_\ell) := \sum_{i=1}^n \max\!\left(0, \; r_\ell^p - \|\tilde{y}_{0,i} - z\|_2^p\right).$$
  4. Sample $a \in \mathcal{E}_\ell(C)$ with probability $\propto \pi_\ell(a) \exp(\varepsilon_0\,q_\ell(\tilde{Y}_0; a))$ **exactly** in **worst-case** polynomial time using Lemma 2.2:
     - Enumerate $S_{\mathrm{pos}} := \bigcup_{i=1}^n (\Lambda_{r_\ell} \cap B_2^{d_0'}(\tilde{y}_{0,i}, r_\ell))$ (size $\le n \cdot (6.21)^{d_0'}$) and excluded points $\mathcal{X}_{\mathrm{exc}} := \bigcup_{c \in C} (\Lambda_{r_\ell} \cap B_2^{d_0'}(c, 8 r_\ell))$ (size $\le 2k \cdot (35.2)^{d_0'}$).
     - Let $U := \mathcal{X}_{\mathrm{exc}} \cup S_{\mathrm{pos}}$. Compute exact positive-score weights $W_{\mathrm{pos}} = \sum_{z \in S_{\mathrm{pos}} \setminus \mathcal{X}_{\mathrm{exc}}} \pi_\ell(z) e^{\varepsilon_0 q_\ell(z)}$, dummy weight $W_\bot = \frac{1}{2} e^{\varepsilon_0 T}$, and zero-score weight $W_{\mathrm{zero}} = \frac{|\Lambda_{r_\ell}| - |U|}{2|\Lambda_{r_\ell}|}$.
     - Sample the bucket ($\mathrm{pos} / \bot / \mathrm{zero}$) proportional to $(W_{\mathrm{pos}}, W_\bot, W_{\mathrm{zero}})$. If $\mathrm{zero}$, draw uniformly from $\Lambda_{r_\ell} \setminus U$ using **deterministic colexicographic unranking** (Lemma 2.2(4)) in worst-case polynomial time.
  5. If $a = \bot_\ell$, decrement $\ell \leftarrow \ell - 1$; else set $C \leftarrow C \cup \{a\}$.
- Return $(C, \text{finished} := (\ell < 0))$.

#### Lemma 3.1 (Privacy & Utility of $\mathsf{SRF\text{-}MP}$)
1. **(Exact Privacy):** $\mathsf{SRF\text{-}MP}$ is **$(\varepsilon_1, \delta_1)$-DP** under add/remove adjacency for all $\varepsilon_1 > 0, \delta_1 \in (0, 1)$ and all datasets (including collocated and empty datasets).
2. **(Utility):** Let $\theta_1 := \frac{\ln(2 |\Lambda_{r_L}| (L + 2k + 1) / \beta_1)}{\varepsilon_0}$. Whenever $\varepsilon_1 \le \ln(1/\delta_1)$, we have $\theta_1 = O\!\left(\frac{(d_0' \log \hat{n} + \log(k/\beta_1))\log(1/\delta_1)}{\varepsilon_1}\right)$. With probability at least $1 - \beta_1$:
   - Every center $z_j$ added at radius $r_j$ satisfies $\mathrm{val}_{\tilde{Y}_0}(z_j, r_j) \ge T - \theta_1$;
   - Every scale $\ell$ exited via $\bot_\ell$ satisfies $\max_{z \in \Lambda_{r_\ell} : d(z, C) > 8 r_\ell} \mathrm{val}_{\tilde{Y}_0}(z, r_\ell) \le T + \theta_1$;
   - Whenever $T \ge \frac{2 \cdot 2^{-p}\,\mathrm{OPT}_{k,p}(\tilde{Y}_0)}{k} + 2\theta_1$, the run **must** finish with $|C| \le 2k - 1$;
   - Whenever a run finishes with $|C| \le 2k - 1$ at any $T \ge 2\theta_1$, setting $C := \{0\}$ if $C = \emptyset$, we have $C \subset B_2^{d_0'}(15)$ and
     $$\mathrm{cost}_2^p(\tilde{Y}_0; C) \;\le\; 129^p\,\mathrm{OPT}_{k,p}(\tilde{Y}_0) + 4 \cdot 33^p\,k (T + \theta_1) + 2.$$

#### Proof
**(1) Privacy:** The total number of loop iterations is deterministically bounded by $K = L + 1 + 2k$ (each step either decrements $\ell$ or increments $|C|$). Fix $D' = D \cup \{x^*\}$. At step $t$, the contribution of $x^*$ to $a = \bot_\ell$ is $0$, and to $z \in \Lambda_{r_\ell}$ is $g_t(x^*; z) = \max(0, r_\ell^p - \|x^* - z\|_2^p) \in [0, 10^p]$. Suppose $t^*$ is the **first** step in which $a_{t^*} = z^* \in \Lambda_{r_{\ell^*}}$ has $g_{t^*}(x^*; z^*) > 0$ (so $\|x^* - z^*\|_2 < r_{\ell^*}$). Then $z^*$ is added to $C$. In **every** subsequent step $t > t^*$, the scale $\ell$ satisfies $\ell \le \ell^*$ and hence $r_\ell \ge r_{\ell^*}$. Every eligible $z \in \Lambda_{r_\ell}$ at step $t > t^*$ obeys $\|z - z^*\|_2 > 8 r_\ell$, so by the triangle inequality:
$$\|x^* - z\|_2 \ge \|z - z^*\|_2 - \|x^* - z^*\|_2 > 8 r_\ell - r_{\ell^*} \ge 7 r_\ell > r_\ell,$$
which forces $g_t(x^*; z) = 0$ for **all** $t > t^*$ and **all** eligible $z$. Therefore $\sum_{t=1}^K g_t(x^*; a_t) \le g_{t^*}(x^*; z^*) \le 10^p = M_p$ deterministically on every valid transcript. Theorem 2.3 (with history-dependent base measure $\pi_\ell$) immediately yields $(\varepsilon_1, \delta_1)$-DP.

**(2) Utility:** At any single step $t$, let $a^*$ maximize $q_\ell(\tilde{Y}_0; a)$ over $\mathcal{E}_\ell(C)$. Since $\pi_\ell(a^*) \ge \frac{1}{2|\Lambda_{r_L}|}$ and $\sum_{a \in \mathcal{E}_\ell(C)} \pi_\ell(a) \le 1$, the Exponential Mechanism tail bound gives
$$\Pr\!\left[q_\ell(\tilde{Y}_0; a_t) < q_\ell(\tilde{Y}_0; a^*) - \theta_1\right] \le \frac{e^{-\varepsilon_0 \theta_1}}{\pi_\ell(a^*)} \le 2|\Lambda_{r_L}| e^{-\varepsilon_0 \theta_1} = \frac{\beta_1}{L + 2k + 1}.$$
By a union bound over all $\le L + 2k + 1$ steps, with probability $\ge 1 - \beta_1$, every step has additive suboptimality at most $\theta_1$. On this event:
- Picking $z_j$ over $\bot_\ell$ implies $\mathrm{val}(z_j, r_j) \ge q_\ell(\bot_\ell) - \theta_1 = T - \theta_1$. When $T \ge 2\theta_1$, $\mathrm{val}(z_j, r_j) \ge \theta_1 > 0$, so $B_2^{d_0'}(z_j, r_j)$ must contain at least one point $\tilde{y}_{0,i} \in B_2^{d_0'}(5)$; hence $\|z_j\|_2 \le \|\tilde{y}_{0,i}\|_2 + r_j \le 5 + 10 = 15$ (and $0 \in B_2^{d_0'}(15)$ if $C = \emptyset$). Thus $C \subset B_2^{d_0'}(15)$.
- Picking $\bot_\ell$ implies $T \ge \max_{z \in \mathcal{E}_\ell(C) \setminus \{\bot_\ell\}} \mathrm{val}(z, r_\ell) - \theta_1$.
- **Pairwise disjointness of $B(z_j, 3 r_j)$:** If $j_1 < j_2$, radii are non-decreasing ($r_{j_1} \le r_{j_2}$) and $\|z_{j_2} - z_{j_1}\|_2 > 8 r_{j_2} \ge 4 r_{j_2} + 4 r_{j_1} > 3 r_{j_2} + 3 r_{j_1}$, so the balls $\{B_2^{d_0'}(z_j, 3 r_j)\}_{j=1}^{|C|}$ are strictly pairwise disjoint.
- **Size bound when $T \ge 2 \cdot 2^{-p} \mathrm{OPT}_{k,p}(\tilde{Y}_0)/k + 2\theta_1$:** Suppose $|C| = 2k$. Since the $2k$ balls $B(z_j, 3 r_j)$ are pairwise disjoint and $|C^*| = k$, at least $k$ balls $j \in J_{\mathrm{clean}}$ contain no optimal center $c^* \in C^*$. For every $j \in J_{\mathrm{clean}}$ and every $y \in B(z_j, r_j)$, $d(y, C^*) \ge d(z_j, C^*) - \|y - z_j\|_2 \ge 3 r_j - r_j = 2 r_j$, so $r_j^p \le 2^{-p} d(y, C^*)^p$. Summing over the disjoint clean balls:
  $$k(T - \theta_1) \le \sum_{j \in J_{\mathrm{clean}}} \mathrm{val}(z_j, r_j) \le 2^{-p} \sum_{j \in J_{\mathrm{clean}}} \sum_{y \in B(z_j, r_j)} d(y, C^*)^p \le 2^{-p}\,\mathrm{OPT}_{k,p}(\tilde{Y}_0),$$
  contradicting $T - \theta_1 \ge 2 \cdot 2^{-p} \mathrm{OPT}_{k,p}(\tilde{Y}_0)/k + \theta_1$. Thus the run must finish with $|C| \le 2k - 1$.
- **Cost bound when finished:** Let $C^* = \{c_1^*, \dots, c_k^*\} \subset B_2^{d_0'}(5)$ be optimal for $\tilde{Y}_0$ with clusters $P_1^*, \dots, P_k^*$. For each $m \in [k]$, let $d_m := d(c_m^*, C)$. Since $c_m^* \in B_2^{d_0'}(5)$ and $C \subset B_2^{d_0'}(15)$, we have $d_m \le 5 + 15 = 20 < 160 = 16 r_0$.
  - If $d_m \le 32 r_L$: for $y \in P_m^*$, $d(y, C)^p \le 2^{p-1}(\|y - c_m^*\|_2^p + (32 r_L)^p)$. Since $r_L \le \frac{1}{32 \hat{n}}$ and $\hat{n} \ge n$, the extra term summed over all $y$ is $\le 2^{p-1} n / \hat{n}^p \le 2$.
  - If $d_m > 32 r_L$: since $32 r_L < d_m \le 20 < 16 r_0$, there exists a unique $\ell_m \in \{1, \dots, L\}$ with $16 r_{\ell_m} < d_m \le 32 r_{\ell_m}$. By Lemma 2.2(1), there exists $u_m \in \Lambda_{r_{\ell_m}}$ with $\|u_m - c_m^*\|_2 \le r_{\ell_m}/2$. For every $z \in C$, $\|u_m - z\|_2 \ge d_m - r_{\ell_m}/2 > 15.5 r_{\ell_m} > 8 r_{\ell_m}$, so $u_m$ was strictly eligible ($u_m \in \mathcal{E}_{\ell_m}(C)$) when scale $\ell_m$ terminated via $\bot_{\ell_m}$, giving $\mathrm{val}(u_m, r_{\ell_m}) \le T + \theta_1$.
    Split $P_m^*$ into $P_m^{\mathrm{far}} = \{y \in P_m^* : \|y - c_m^*\|_2 > \frac{1}{4} r_{\ell_m}\}$ and $P_m^{\mathrm{near}} = P_m^* \setminus P_m^{\mathrm{far}}$.
    - For $y \in P_m^{\mathrm{far}}$: $d_m \le 32 r_{\ell_m} < 128 \|y - c_m^*\|_2 \implies d(y, C) \le 129\|y - c_m^*\|_2$.
    - For $y \in P_m^{\mathrm{near}}$: $\|y - u_m\|_2 \le \frac{1}{4} r_{\ell_m} + \frac{1}{2} r_{\ell_m} = \frac{3}{4} r_{\ell_m}$, so $y$ contributes at least $(1 - (3/4)^p) r_{\ell_m}^p \ge \frac{1}{4} r_{\ell_m}^p$ to $\mathrm{val}(u_m, r_{\ell_m})$, while $d(y, C) \le \|y - c_m^*\|_2 + d_m \le 33 r_{\ell_m}$. Thus
      $$\sum_{y \in P_m^{\mathrm{near}}} d(y, C)^p \le 33^p |P_m^{\mathrm{near}}| r_{\ell_m}^p \le 4 \cdot 33^p\,\mathrm{val}(u_m, r_{\ell_m}) \le 4 \cdot 33^p (T + \theta_1).$$
  Summing over $m = 1, \dots, k$ yields the stated bound. $\square$

#### Threshold Binary Search (Stage 1a Completion)
Set $Q := \lceil \log_2(\hat{n} + 1) \rceil$ and $B := \lceil \log_2(Q + 2) \rceil = O(\log\log \hat{n})$ (non-circular, independent of $\theta_1$). Set $\varepsilon_1 := \frac{\varepsilon}{4B}$, $\delta_1 := \frac{\delta}{4B}$, $\beta_1 := \frac{\beta}{16 B}$, and $\theta_1$ as in Lemma 3.1. Note that whenever $\varepsilon \le \ln(1/\delta)$, we have $\varepsilon_1 < \ln(1/\delta_1)$ and hence $\varepsilon_0 < \frac{\varepsilon_1}{M_p B_{\delta_1}} < \frac{1}{10^p}$, which guarantees $\theta_1 > 1/\varepsilon_0 > 10^p$. Define geometric guesses $T_q := 2^q \cdot 2\theta_1$ for $q = 0, 1, \dots, Q$; note $T_Q = 2^Q \cdot 2\theta_1 \ge 2(\hat{n} + 1)\theta_1 > 2 \cdot 10^p \hat{n} + 2\theta_1 \ge \frac{2 \cdot 2^{-p}\mathrm{OPT}_{k,p}(\tilde{Y}_0)}{k} + 2\theta_1$ whenever $\hat{n} \ge n$ (since $\mathrm{OPT}_{k,p}(\tilde{Y}_0) \le n \cdot 5^p$).

Initialize $C_0 \leftarrow \{0\}$, $lo \leftarrow 0$, $hi \leftarrow Q$. Run standard binary search: **while** $lo \le hi$, set $q \leftarrow \lfloor (lo + hi)/2 \rfloor$ and run $(C, \mathrm{finished}) \leftarrow \mathsf{SRF\text{-}MP}(\tilde{Y}_0, k, T_q, \varepsilon_1, \delta_1)$; if $\mathrm{finished}$, record $C_0 \leftarrow C$ (replacing $\emptyset$ with $\{0\}$) and set $hi \leftarrow q - 1$; else set $lo \leftarrow q + 1$.

- **Termination & Well-Definedness:** The loop performs at most $\lfloor \log_2(Q+1)\rfloor + 1 = \lceil \log_2(Q+2)\rceil = B$ calls. Because $C_0$ is initialized to $\{0\}$ and the loop runs `while lo <= hi`, if every earlier midpoint fails, `lo` reaches $Q$ and $q = Q$ is explicitly tested. Thus $C_0$ is always well-defined.
- **Privacy:** At most $B$ calls to $(\frac{\varepsilon}{4B}, \frac{\delta}{4B})$-DP $\implies$ $(\frac{\varepsilon}{4}, \frac{\delta}{4})$-DP by basic composition.
- **Utility:** On the joint $1 - \beta/16$ good event across all $\le B$ runs (and $\hat{n} \ge n$), let $q_{\mathrm{opt}} \in \{0, \dots, Q\}$ be the smallest index with $T_{q_{\mathrm{opt}}} \ge \frac{2 \cdot 2^{-p}\mathrm{OPT}_{k,p}(\tilde{Y}_0)}{k} + 2\theta_1$ (so $T_{q_{\mathrm{opt}}} \le \frac{4 \cdot 2^{-p}\mathrm{OPT}_{k,p}(\tilde{Y}_0)}{k} + 4\theta_1$). Because every run with $q \ge q_{\mathrm{opt}}$ returns $\mathrm{finished}=\mathrm{True}$, binary search terminates with a finished set $C_0 \subset B_2^{d_0'}(15)$ of size $|C_0| \le 2k - 1$ obtained at some $q^* \le q_{\mathrm{opt}}$, hence
  $$\mathrm{cost}_2^p(\tilde{Y}_0; C_0) \le \Gamma_0\,\mathrm{OPT}_{k,p}(\tilde{Y}_0) + A_0,$$
  where $\Gamma_0 := 129^p + 16 \cdot 2^{-p} \cdot 33^p$ ($\Gamma_0 = 393$ for $p=1$; $\Gamma_0 = 20{,}997$ for $p=2$) and
  $$A_0 := 20 \cdot 33^p\,k\theta_1 + 2 = O\!\left(\frac{k \log(k/\beta) \log \hat{n} \log\log \hat{n} \log((\log\log \hat{n})/\delta)}{\varepsilon}\right).$$

---

### Stage 1b: Lifting Coarse Solution $C_0$ from $\mathbb{R}^{d_0'}$ to $\mathbb{R}^{d'}$
Let $\mathcal{R} = (R_1, \dots, R_{m_0})$ ($m_0 = |C_0| \le 2k - 1$) be the Voronoi partition of $\tilde{Y}_0$ induced by $C_0$. Run Theorem 2.4 with radius $R = 5$ on $\tilde{Y} \subset B_2^{d'}(5)$ with partition $\mathcal{R}$, privacy budget $(\frac{\varepsilon}{16}, \frac{\delta}{8})$, and failure probability $\beta/8$ to obtain $C_0^{\mathrm{lift}} \subset B_2^{d'}(5)$ of size $m_0 \le 2k - 1$.

- **Utility:** By Lemma 2.1 on $\Pi_0$ (which applies with $\eta_0 = 1/4 \in (0, 1/4]$ and to any finite center set $C_0 \subset B_2^{d_0'}(15) \subset \mathbb{R}^{d_0'}$):
  - $\mathrm{OPT}_{k,p}(\tilde{Y}_0) \le \frac{5}{4}\mathrm{OPT}_{k,p}(X)$, and
  - $\mathrm{cost}_2^p(X; \mathcal{R}) \le \frac{5}{3}\mathrm{cost}_2^p(\tilde{Y}_0; C_0) + \frac{1}{24}\mathrm{OPT}_{k,p}(X) \le \left(\frac{25}{12}\Gamma_0 + \frac{1}{24}\right)\mathrm{OPT}_{k,p}(X) + \frac{5}{3} A_0$.
  On $\Pi$ (parameter $\eta \in (0, 1/4)$, preserving all $r$-partitions with $r \le 2k$): letting $u_1, \dots, u_{m_0} \in \mathbb{R}^{d'}$ be optimal centers for $\Pi R_1, \dots, \Pi R_{m_0}$ and projecting $\tilde{u}_r := \mathrm{Proj}_{B_2^{d'}(5)}(u_r)$ ($1$-Lipschitz, covering both $p=1$ and $p=2$) gives
  $$\mathrm{cost}_2^p(\tilde{Y}; \mathcal{R}) \le \mathrm{cost}_2^p(\Pi X; \mathcal{R}) \le (1 + \eta)\,\mathrm{cost}_2^p(X; \mathcal{R}).$$
  Applying Lemma 2.1(3)'s reverse OPT bound $\mathrm{OPT}_{k,p}(X) \le \frac{40}{23}\mathrm{OPT}_{k,p}(\tilde{Y})$ and $(1+\eta) \le \frac{5}{4}$:
  $$\mathrm{cost}_2^p(\tilde{Y}; \mathcal{R}) \le \frac{5}{4}\cdot\frac{40}{23}\left(\frac{25}{12}\Gamma_0 + \frac{1}{24}\right)\mathrm{OPT}_{k,p}(\tilde{Y}) + \frac{25}{12} A_0 \le (5\Gamma_0 + 1)\,\mathrm{OPT}_{k,p}(\tilde{Y}) + 3 A_0.$$
  (Checking constants: $\frac{5}{4}\cdot\frac{40}{23}\cdot\frac{25}{12} = \frac{625}{138} \approx 4.53 < 5$, $\frac{5}{4}\cdot\frac{40}{23}\cdot\frac{1}{24} \approx 0.091 < 1$, $\frac{25}{12} \approx 2.08 < 3$.) Combining with Theorem 2.4 gives, with probability $\ge 1 - \beta/8$,
  $$\mathrm{cost}_2^p(\tilde{Y}; C_0^{\mathrm{lift}}) \le \Gamma\,\mathrm{OPT}_{k,p}(\tilde{Y}) + A_0',$$
  where $\Gamma := 5\Gamma_0 + 1 = O(1)$ (valid for all $\eta \in (0, 1/4)$ without rescaling) and $A_0' := 3 A_0 + O\!\left(\frac{k\sqrt{d'\log(1/\delta)} + k\sqrt{\log(k/\beta)\log(1/\delta)}}{\varepsilon}\right)$.

---

### Stage 2: Multi-Scale Ring-Net Submodular Bicriteria Refinement in $\mathbb{R}^{d'}$
Given the private coarse set $C_0^{\mathrm{lift}} \subset B_2^{d'}(5)$ ($|C_0^{\mathrm{lift}}| \le 2k - 1$), define the **Multi-Scale Ring Net** over scales $\ell = 0, 1, \dots, L_2$:
$$\mathcal{F} := C_0^{\mathrm{lift}} \;\cup\; \bigcup_{c \in C_0^{\mathrm{lift}}} \bigcup_{\ell=0}^{L_2} N_{c, \ell}, \qquad N_{c, \ell} := \mathrm{Proj}_{B_2^{d'}(5)}\!\left(\left(c + \frac{\rho_\ell}{\sqrt{d'}}\mathbb{Z}^{d'}\right) \cap B_2^{d'}\!\left(c, r_\ell + \frac{\rho_\ell}{2}\right)\right),$$
where $\rho_\ell := \frac{\eta^2}{10\Gamma}\,r_\ell$ for $p=2$ and $\rho_\ell := \frac{\eta}{10\Gamma}\,r_\ell$ for $p=1$.
- **Size & Runtime:** By Lemma 2.2(2) with multiplier $c = \frac{r_\ell + \rho_\ell/2}{\rho_\ell} = \frac{10\Gamma}{\eta^p} + \frac{1}{2}$, we have $|N_{c,\ell}| \le \left(4.14 \cdot (\frac{10\Gamma}{\eta^p} + 1)\right)^{d'} \le \left(\frac{50\Gamma}{\eta^p}\right)^{d'}$, so
  $$|\mathcal{F}| \le 2k(L_2+1)\left(\frac{50\Gamma}{\eta^p}\right)^{d'} = O(\log(\hat{n}/\eta)) \cdot \left(\frac{k}{\eta\beta}\right)^{O(\eta^{-2}\log(1/\eta))}, \qquad \ln|\mathcal{F}| = O\!\left(\frac{\log(1/\eta)\log(k/(\eta\beta))}{\eta^2} + \log\log \hat{n}\right).$$
  *(Caveat on constants: while strictly polynomial in $(n, k, 1/\beta)$ for every fixed $\eta > 0$, the base $(50\Gamma/\eta^p)^{d'}$ makes $|\mathcal{F}|$ astronomically large in practice—for instance, at $\eta = 0.1, k = 10, C_{\mathrm{JL}} = 1$, $\log_{10}|\mathcal{F}|$ is $\approx 6{,}000$ for $p=1$ and $\approx 8{,}800$ for $p=2$.)*
- **Existence of a $(1+\eta)$-Optimal $k$-Subset $F^* \subset \mathcal{F}$:** For each optimal center $c_m^* \in C^* \subset B_2^{d'}(5)$, let $c_j \in C_0^{\mathrm{lift}}$ be closest to $c_m^*$ and $D_m := \|c_m^* - c_j\|_2 \le 10$.
  - If $D_m \le r_{L_2}$, set $f_m := c_j \in \mathcal{F}$, so $\|f_m - c_m^*\|_2 \le r_{L_2} \le \frac{\eta}{32\hat{n}}$.
  - If $D_m > r_{L_2}$, pick $\ell \in \{0, \dots, L_2\}$ with $r_\ell/2 < D_m \le r_\ell$. Coordinate-wise rounding of $c_m^* - c_j$ to $\frac{\rho_\ell}{\sqrt{d'}}\mathbb{Z}^{d'}$ yields a lattice point $u \in c_j + \frac{\rho_\ell}{\sqrt{d'}}\mathbb{Z}^{d'}$ with $\|u - c_m^*\|_2 \le \frac{\rho_\ell}{2}$. By the triangle inequality, $\|u - c_j\|_2 \le D_m + \frac{\rho_\ell}{2} \le r_\ell + \frac{\rho_\ell}{2}$, so $u$ **lies inside** $B_2^{d'}(c_j, r_\ell + \rho_\ell/2)$! Hence $f_m := \mathrm{Proj}_{B_2^{d'}(5)}(u) \in N_{c_j, \ell} \subset \mathcal{F}$, and since $\mathrm{Proj}_{B_2^{d'}(5)}$ is $1$-Lipschitz and fixes $c_m^* \in B_2^{d'}(5)$,
    $$\|f_m - c_m^*\|_2 \le \|u - c_m^*\|_2 \le \frac{\rho_\ell}{2} = \frac{\eta^p}{20\Gamma} r_\ell < \frac{\eta^p}{10\Gamma} D_m.$$
  For every $y \in P_m^*$, $D_m \le \|y - c_m^*\|_2 + d(y, C_0^{\mathrm{lift}})$. Summing over all $y \in \tilde{Y}$ (using the triangle inequality for $p=1$ and $(a+b)^2 \le (1+\eta/2)a^2 + (1+2/\eta)b^2$ for $p=2$, where the $D_m \le r_{L_2}$ residual is at most $n r_{L_2} \le \frac{\eta}{32} < 1$ for $p=1$ and $(1+2/\eta) n r_{L_2}^2 \le \frac{3\eta}{1024\hat{n}} < 1$ for $p=2$):
  $$\mathrm{cost}_2^p(\tilde{Y}; F^*) \le (1 + \eta)\,\mathrm{OPT}_{k,p}(\tilde{Y}) + \frac{\eta}{2\Gamma}\,A_0' + 1.$$

#### Private Monotone Submodular Greedy on $\mathcal{F}$
Start with $S_0 = \emptyset$ and run $k' := \lceil k \ln(\Gamma / \eta) \rceil$ rounds with privacy budget $(\frac{\varepsilon}{4}, \frac{\delta}{4})$:
- Set $M_p = 10^p$, $\varepsilon_2 := \frac{\ln(1 + (\varepsilon/4)/B_{\delta/4})}{M_p}$ (note $\varepsilon_2 = \Theta(\frac{\varepsilon}{\log(1/\delta)})$ for $\varepsilon \le \ln(1/\delta)$).
- In round $j = 1, \dots, k'$, sample $f_j \in \mathcal{F}$ with probability proportional to $\exp(\varepsilon_2 \cdot \Delta(f \mid S_{j-1}))$, where
  $$\Delta(f \mid S_{j-1}) := \sum_{i=1}^n \underbrace{\left(d(\tilde{y}_i, C_0^{\mathrm{lift}} \cup S_{j-1})^p - d(\tilde{y}_i, C_0^{\mathrm{lift}} \cup S_{j-1} \cup \{f\})^p\right)}_{g_j(\tilde{y}_i; f \mid S_{j-1}) \in [0, 10^p]}.$$
- Set $C_{\mathrm{bi}} := C_0^{\mathrm{lift}} \cup S_{k'}$ (size $m := |C_{\mathrm{bi}}| \le 2k + k' = O(k\log(1/\eta))$).

#### Lemma 3.2 (Privacy & Bicriteria Utility of Stage 2)
1. **Privacy:** For every $x \in B_2^{d'}(5)$ and every transcript $(f_1, \dots, f_{k'})$, the sum telescopes: $\sum_{j=1}^{k'} g_j(x; f_j \mid S_{j-1}) = d(x, C_0^{\mathrm{lift}})^p - d(x, C_0^{\mathrm{lift}} \cup S_{k'})^p \le 10^p = M_p$. By Theorem 2.3 (the GLMRT fractional-gain argument), Stage 2 is **$(\frac{\varepsilon}{4}, \frac{\delta}{4})$-DP** for all $\varepsilon > 0, \delta \in (0, 1)$.
2. **Utility:** Whenever $\varepsilon \in (0, \ln(1/\delta)]$, with probability at least $1 - \beta/8$,
   $$\mathrm{cost}_2^p(\tilde{Y}; C_{\mathrm{bi}}) \;\le\; (1 + 2\eta)\,\mathrm{OPT}_{k,p}(\tilde{Y}) + \frac{2\eta}{\Gamma}\,A_0' + O\!\left(\frac{k\,(\ln|\mathcal{F}| + \ln(k'/\beta))\,\log(1/\delta)}{\varepsilon}\right).$$

#### Proof
Let $F(S) := \mathrm{cost}_2^p(\tilde{Y}; C_0^{\mathrm{lift}}) - \mathrm{cost}_2^p(\tilde{Y}; C_0^{\mathrm{lift}} \cup S)$, which is monotone submodular, and let $R_j := \max(0, F(F^*) - F(S_j))$. By submodularity, there exists $f^* \in F^*$ with $\Delta(f^* \mid S_{j-1}) \ge \frac{1}{k} R_{j-1}$. By the Exponential Mechanism tail bound and a union bound over all $k'$ rounds, with probability $\ge 1 - \beta/8$, every round $j$ satisfies $\Delta(f_j \mid S_{j-1}) \ge \frac{1}{k} R_{j-1} - \xi$, where $\xi := \frac{\ln(8 |\mathcal{F}| k' / \beta)}{\varepsilon_2}$. Thus $R_j \le (1 - 1/k) R_{j-1} + \xi$. Unrolling for $k' = \lceil k \ln(\Gamma/\eta)\rceil$ rounds:
$$R_{k'} \le \left(1 - \frac{1}{k}\right)^{k'} R_0 + \xi \sum_{r=0}^{k'-1} \left(1 - \frac{1}{k}\right)^r \le \frac{\eta}{\Gamma}\,R_0 + k \xi.$$
Because $\sum_{r=0}^{k'-1}(1-1/k)^r < k$, the $\ln(\Gamma/\eta)$ factor in $k'$ does not multiply $k\xi$. Since $R_0 \le \mathrm{cost}_2^p(\tilde{Y}; C_0^{\mathrm{lift}}) \le \Gamma\,\mathrm{OPT}_{k,p}(\tilde{Y}) + A_0'$ and $\mathrm{cost}_2^p(\tilde{Y}; C_{\mathrm{bi}}) \le \mathrm{cost}_2^p(\tilde{Y}; F^*) + R_{k'}$ (and $+1$ is absorbed into $O(k\xi)$ since $\varepsilon \le \ln(1/\delta)$ implies $\log(1/\delta)/\varepsilon \ge 1$), the claim follows. $\square$

---

### Stage 3: Private Weighted Summary on $C_{\mathrm{bi}}$ & Black-Box $w^*$-Solver
Let $P_1, \dots, P_m$ ($m = |C_{\mathrm{bi}}| = O(k\log(1/\eta))$) be the Voronoi partition of $\tilde{Y}$ induced by $C_{\mathrm{bi}} = \{b_1, \dots, b_m\} \subset B_2^{d'}(5)$, with $n_r = |P_r|$ and means $\mu_r = \frac{1}{n_r}\sum_{y \in P_r} y$ ($p=2$). If the black-box $w^*$-approximation solver $\mathcal{B}$ guarantees an **expected** approximation ratio $w^*$ (as in Byrka et al. `2610.31229`), Markov's inequality implies that a single run achieves cost $\le (1 + \eta) w^*\,\mathrm{OPT}(\hat{Y})$ with probability at least $\frac{\eta}{1 + \eta} = \Omega(\eta)$; we therefore run $\lceil \frac{1+\eta}{\eta}\ln(8/\beta)\rceil = O(\frac{\log(1/\beta)}{\eta})$ independent repetitions and select the lowest-cost output on the already-private weighted instance $\hat{Y}$, boosting the success probability to at least $1 - \beta/8$ with zero additional privacy cost (and rescaling $\eta$ absorbs the $(1+\eta)$ factor). *(If $\mathcal{B}$ already succeeds with constant probability, $O(\log(1/\beta))$ repetitions suffice.)*
- **Case $p=1$ ($k$-median — matching the snapping step of Jones–Nguyen–Nguyen `2008.12388`, Lemma 4.7):** Release $\hat{n}_r := \max(0, n_r + \nu_r)$ with $\nu_r \sim \mathrm{Lap}(8/\varepsilon)$ i.i.d. (pure $\varepsilon/8$-DP). Run $\mathcal{B}$ on $\hat{Y} = \{(b_r, \hat{n}_r)\}_{r=1}^m$ and project its $k$ output centers to $B_2^{d'}(5)$ to get $\tilde{C}$.
  - By sub-exponential concentration, $\sum_{r=1}^m |\nu_r| \le O(\frac{m + \log(1/\beta)}{\varepsilon})$ with probability $\ge 1 - \beta/8$.
  - For every $k$-center set $C \subset B_2^{d'}(5)$, $|\mathrm{cost}_2^1(\hat{Y}; C) - \mathrm{cost}_2^1(\tilde{Y}; C)| \le \mathrm{cost}_2^1(\tilde{Y}; C_{\mathrm{bi}}) + 10\sum_{r=1}^m |\nu_r|$.
  - Therefore:
    $$\mathrm{cost}_2^1(\tilde{Y}; \tilde{C}) \le w^*\,\mathrm{cost}_2^1(\hat{Y}; C^*) + \mathrm{cost}_2^1(\tilde{Y}; C_{\mathrm{bi}}) + 10\sum_r |\nu_r| \le (2w^* + 1 + 4w^*\eta)\,\mathrm{OPT}_{k,1}(\tilde{Y}) + (w^*+1)\mathrm{Add}_{\mathrm{bi}} + O\!\left(\frac{w^* (k\log(1/\eta) + \log(1/\beta))}{\varepsilon}\right).$$
- **Case $p=2$ ($k$-means — sharpening Jones–Nguyen–Nguyen `2008.12388`, Lemma 5.3, to an explicit $4w^* + 1 + \eta$ constant via the Pythagorean step):** Using budget $(\frac{\varepsilon}{8}, \frac{\delta}{8})$ and failure probability $\beta/8$, release noisy counts $\hat{n}_r = \max(0, n_r + \nu_r)$ and noisy cell means $\hat{\mu}_r \in B_2^{d'}(5)$ via Theorem 2.4(1) with $R = 5$. Run $\mathcal{B}$ on $\hat{Y} = \{(\hat{\mu}_r, \hat{n}_r)\}_{r=1}^m$ and project its $k$ output centers to $B_2^{d'}(5)$ to get $\tilde{C}$.
  - Let $V_r := \sum_{y \in P_r} \|y - \mu_r\|_2^2$, so $\sum_{r=1}^m V_r \le \mathrm{cost}_2^2(\tilde{Y}; C_{\mathrm{bi}})$.
  - By the exact **Pythagorean Theorem**, for every $C$: $\mathrm{cost}_2^2(\tilde{Y}; C) \le \sum_{r=1}^m V_r + \sum_{r=1}^m n_r d(\mu_r, C)^2$.
  - For the optimal $C^*$, let $c^*(y) \in C^*$ be closest to $y \in P_r$. Using $d(\mu_r, C^*)^2 \le \frac{1}{n_r}\sum_{y \in P_r} \|\mu_r - c^*(y)\|_2^2 \le \frac{2}{n_r}\sum_{y \in P_r}(\|y - \mu_r\|_2^2 + \|y - c^*(y)\|_2^2)$:
    $$\sum_{r=1}^m n_r d(\mu_r, C^*)^2 \le 2\sum_{r=1}^m V_r + 2\,\mathrm{OPT}_{k,2}(\tilde{Y}) \le (4 + 4\eta)\,\mathrm{OPT}_{k,2}(\tilde{Y}) + 2\,\mathrm{Add}_{\mathrm{bi}}.$$
  - By Theorem 2.4(1), $E_1 := \sum_{r=1}^m n_r \|\hat{\mu}_r - \mu_r\|_2^2 = O\!\left(\frac{m\sqrt{d'\log(1/\delta)} + m\sqrt{\log(m/\beta)\log(1/\delta)}}{\varepsilon}\right)$. Using $(a+b)^2 \le (1+\eta)a^2 + (1+1/\eta)b^2$ to swap $\mu_r \leftrightarrow \hat{\mu}_r$ and bounding $|\hat{n}_r - n_r|$ by $100\sum_r |\nu_r|$:
    $$\mathrm{cost}_2^2(\tilde{Y}; \tilde{C}) \le \sum_{r=1}^m V_r + (1 + O(\eta)) w^* \sum_{r=1}^m n_r d(\mu_r, C^*)^2 + O\!\left(\frac{w^*}{\eta} E_1 + w^* m \sigma_n \sqrt{\log(m/\beta)}\right)$$
    $$\le (4w^* + 1 + O(w^*\eta))\,\mathrm{OPT}_{k,2}(\tilde{Y}) + O(w^*)\,\mathrm{Add}_{\mathrm{bi}} + O\!\left(\frac{w^* k\log(1/\eta)\sqrt{d'\log(1/\delta)}}{\eta \varepsilon}\right).$$

---

### Stage 4: Parallel Lifting to $B_2^d(1)$ (Optimal up to $\sqrt{\log(1/\delta)}$) & Proof Completion of Theorem 1
Let $\mathcal{Q} = (Q_1, \dots, Q_k)$ be the Voronoi partition of $\tilde{Y}$ induced by $\tilde{C} \subset B_2^{d'}(5)$. Run Theorem 2.4 with radius $R = 1$, budget $(\frac{\varepsilon}{4}, \frac{\delta}{4})$, failure probability $\beta/4$, and count bound $\hat{n}$ on $(X, \mathcal{Q})$ to output $\hat{C} = \{\hat{c}_1, \dots, \hat{c}_k\} \subset B_2^d(1)$.

**Combining all stages (rescaling $\eta \leftarrow \eta / (C_0 w^*)$ for fixed constant $w^*$):**
1. **Privacy:** Basic composition across Step 0 + Stages 1a, 1b, 2, 3, 4 yields total privacy
   $$\left(\frac{1}{16} + \frac{1}{4} + \frac{1}{16} + \frac{1}{4} + \frac{1}{8} + \frac{1}{4}\right)\varepsilon = \varepsilon, \qquad \left(0 + \frac{1}{4} + \frac{1}{8} + \frac{1}{4} + \frac{1}{8} + \frac{1}{4}\right)\delta = \delta$$
   under worst-case add/remove adjacency for all $\varepsilon > 0, \delta \in (0, 1)$ and all datasets (including degenerate, collocated, and empty datasets). Substitution adjacency follows immediately via $(\varepsilon', \delta') = (\varepsilon/2, \delta/(1 + e^{\varepsilon/2}))$.
2. **Failure Probability & Utility:** By a union bound over the budget table above, all high-probability events (Step 0a, $\Pi_0$, $\Pi$, Stage 1a, Stage 1b, Stage 2, Stage 3a, Stage 3b, Stage 4) hold simultaneously with probability at least $1 - \beta$. Whenever $\varepsilon \in (0, \ln(1/\delta)]$, combining Lemma 2.1(3), Stage 3, Lemma 3.2, Stage 1b, Lemma 3.1, and Theorem 2.4 gives:
   - Multiplicative ratio $\gamma_1 = 2w^* + 1 + \eta$ ($p=1$) and $\gamma_2 = 4w^* + 1 + \eta$ ($p=2$);
   - Additive error (noting that $\frac{\log(1/\delta)}{\varepsilon} \ge 1$ absorbs the fixed $+1$ and $+2$ terms into the Stage 2 term, and that the Stage 3 term $\frac{k\log(1/\eta)\sqrt{d'\log(1/\delta)}}{\eta\varepsilon}$ is strictly dominated by the Stage 2 term):
     $$\mathrm{Add}_p = O\!\left(\frac{k\sqrt{d\log(1/\delta)}}{\varepsilon} + \frac{k\log(k/(\eta\beta))\log(1/\eta)\log(1/\delta)}{\eta^2\varepsilon} + \frac{\eta \cdot k\log(k/\beta)\log n \log\log n \log((\log\log n)/\delta)}{\varepsilon}\right).$$
3. **Runtime (High-Probability & Expected):** Conditioned on $\hat{n}$ from Step 0a, every stage runs in worst-case polynomial time (under real-RAM arithmetic for $e^{\varepsilon_0 q}$):
   - Stage 1a: $O(B \cdot (n + k) \log \hat{n} \cdot (k/\beta)^{O(1)})$ (including the $(35.2)^{d_0'} = (k/\beta)^{O(1)}$ DFS + colexicographic unranking cost);
   - Stage 1b: $O((n + k) d')$ ($p=2$) or $O((n + k) d' + \rho \hat{n}^2 (n + k))$ ($p=1$);
   - Stage 2: $O(n k' |\mathcal{F}| d') = \mathrm{poly}\!\left(n, \log(\hat{n}/\eta), (k/(\eta\beta))^{O(\eta^{-2}\log(1/\eta))}\right)$;
   - Stage 3: $\mathrm{poly}(k, d', 1/\eta, \log(1/\beta))$ (including the $O(\log(1/\beta)/\eta)$ repetitions of $\mathcal{B}$);
   - Stage 4: $O((n + k)d)$ ($p=2$) or $O((n + k)d + \rho \hat{n}^2 (n + k))$ ($p=1$).
   Since $\hat{n}$ contains unbounded Laplace noise $\mathrm{Lap}(16/\varepsilon)$, the runtime is random, but on the $1 - \beta$ good event $\hat{n} \le n + \frac{32\ln(16/\beta)}{\varepsilon}$—and also in expectation over the Laplace draw, since $\mathbb{E}[\hat{n}^2] = O(n^2 + \log^2(1/\beta)/\varepsilon^2)$—for $\varepsilon \in (0, \ln(1/\delta)]$ we have $\rho \le \frac{\varepsilon^2}{4\ln(1/\delta)}$ and hence $\rho \hat{n}^2 = O(\rho n^2 + \log^2(1/\beta)/\log(1/\delta))$, avoiding any $\mathrm{poly}(1/\varepsilon)$ blowup as $\varepsilon \to 0$. Thus the total runtime is $\mathrm{poly}\!\left(n, d, \log(1/\varepsilon), (k/(\eta\beta))^{O(\eta^{-2}\log(1/\eta))}\right)$ both with probability $\ge 1 - \beta$ and in expectation. This completes the proof of **Theorem 1**. $\square$

---

## 4. Theorem 2: Self-Contained Gaussian Fingerprinting Lower Bound

**Context & Attribution.** **Peter–Tsfadia–Ullman** (COLT'24, [`arXiv:2307.07604`](https://arxiv.org/abs/2307.07604), Theorem 7.5) proved smooth fingerprinting lower bounds for $(k,z)$-clustering showing that, unless $k$ is exponentially large in $d/\lambda^{2/z}$, any private algorithm succeeding even with probability $\beta$ at multiplicative factor $\lambda$ incurs additive error $\xi \ge 2^{-O(z)}\cdot k\sqrt{d/\lambda^{2/z}} / \log^{1.5}(kd/(\beta\lambda^{2/z}))$—giving the exact $\gamma^{-1/p}$ scaling ($k\sqrt{d/\gamma}$ for $k$-means and $k\sqrt{d}/\gamma$ for $k$-median) up to $\log^{1.5}$. Theorem 2 below removes the $\log^{1.5}$ factor, makes the $1/\varepsilon$ dependence explicit, and gives a short self-contained Gaussian Stein-identity proof under stronger hypotheses—specifically requiring an **expected-cost** guarantee (whereas PTU excludes algorithms that succeed only with probability $\beta$) as well as stronger parameter requirements on $n$, $d$, $\delta$, and $\gamma$.

### Theorem 2 (Smooth Fingerprinting Lower Bound for $(\varepsilon, \delta)$-DP Euclidean $k$-Means & $k$-Median)
There exist universal constants $C_0, c_\gamma, c_\delta > 0$ such that the following holds. Let $p \in \{1, 2\}$, $k \ge 1$, $\varepsilon \in (0, 2]$, $d \ge C_0 \log(k / \varepsilon)$, $1 \le \gamma \le (c_\gamma \sqrt{d}/\varepsilon)^p$, and $\delta \in (0, 1/2)$ satisfy
$$\delta \ln(1/\delta) \;\le\; \frac{c_\delta\,\varepsilon}{\sqrt{d}}.$$
Suppose $\mathcal{M}$ is an $(\varepsilon, \delta)$-DP algorithm under **substitution adjacency** on $B_2^d(1)$ such that for every dataset $X \subset B_2^d(1)$ of size $n = \Theta\!\left(\frac{k\sqrt{d}}{\varepsilon \gamma^{1/p}}\right)$,
$$\mathbb{E}[\mathrm{cost}_2^p(X; \mathcal{M}(X))] \;\le\; \gamma \cdot \mathrm{OPT}_{k,p}(X) + A.$$
Then the additive error must satisfy:
$$A \;=\; \Omega\!\left(\frac{k \sqrt{d}}{\varepsilon \sqrt{\gamma}}\right) \quad (p=2, \; k\text{-means}), \qquad A \;=\; \Omega\!\left(\frac{k \sqrt{d}}{\varepsilon \gamma}\right) \quad (p=1, \; k\text{-median}).$$
*(Add/Remove Adjacency: Since any $(\varepsilon, \delta)$-DP algorithm under add/remove adjacency with $\varepsilon \in (0, 1]$ is $(2\varepsilon, (1 + e^\varepsilon)\delta)$-DP under substitution adjacency—with $2\varepsilon \in (0, 2]$ squarely inside the theorem's range and $1 + e^\varepsilon < 4$—the identical lower bound holds under add/remove adjacency for all $\varepsilon \in (0, 1]$ up to universal constant factors.)*

#### Proof
Let $d_1 := \lceil 16 \ln(4k) \rceil$ and $d_2 := d - d_1 \ge d/2$ (by $d \ge C_0 \log(k/\varepsilon)$). By a standard Gilbert–Varshamov random coding argument (two independent uniform vectors in $\{\pm \frac{1}{2\sqrt{d_1}}\}^{d_1}$ have squared distance $\frac{1}{2} - \frac{1}{2d_1}\sum_{t=1}^{d_1} R_t$, which is $< 1/4$ with probability $\le e^{-d_1/8} < \frac{1}{2k^2}$), there exist public, fixed anchor vectors $v_1, \dots, v_k \in B_2^{d_1}(1/2)$ with $\|v_a\|_2 = 1/2$ and pairwise distances $\|v_a - v_b\|_2 \ge 1/2$ for all $a \neq b$.

Set radius $r := \frac{1}{32\sqrt{\gamma}}$ for $p=2$ and $r := \frac{1}{2000\gamma}$ for $p=1$, and define $\tau^2 := \frac{1}{16 d_2}$, $\sigma^2 := \frac{r^2}{16 d_2}$, and cluster size
$$m := \left\lfloor \frac{r \sqrt{d_2}}{6\varepsilon} \right\rfloor, \qquad n := km.$$
Since $d_2 \ge d/2$ and $\gamma^{1/p} \le c_\gamma \sqrt{d}/\varepsilon$ (taking $c_\gamma := 1/18000$), we have $\frac{r\sqrt{d_2}}{6\varepsilon} \ge \frac{18000}{12000\sqrt{2}} > 1.06 > 1$, hence $m \ge 1$ and $m = \Theta\!\left(\frac{r\sqrt{d}}{\varepsilon}\right) = \Theta\!\left(\frac{\sqrt{d}}{\varepsilon \gamma^{1/p}}\right)$.

**Generative Distribution $\mathcal{D}$ on $(\mathbb{R}^d)^n$:** Independently for each $a = 1, \dots, k$:
1. Sample $\mu_a \sim \mathcal{N}(0, \tau^2 I_{d_2})$.
2. Sample $m$ i.i.d. points $x_{a, i}^{\mathrm{raw}} = (v_a, \mu_a + \xi_{a, i}) \in \mathbb{R}^{d_1} \times \mathbb{R}^{d_2}$ where $\xi_{a, i} \sim \mathcal{N}(0, \sigma^2 I_{d_2})$.

**Clipped Wrapper (Preserving Exact Privacy):** Define $\tilde{\mathcal{M}}(X^{\mathrm{raw}}) := \mathcal{M}(\mathrm{Proj}_{B_2^d(1)}(X^{\mathrm{raw}}))$. Because $\mathrm{Proj}_{B_2^d(1)}$ acts pointwise on each record independently, $\tilde{\mathcal{M}}$ is exactly $(\varepsilon, \delta)$-DP under substitution adjacency on $(\mathbb{R}^d)^n$ and always outputs $k$ centers $\hat{C} \subset B_2^d(1)$. For each $a \in [k]$, define the data-independent post-processing map
$$\hat{c}^{(a)} := \arg\min_{c \in \hat{C}} \|c_{1:d_1} - v_a\|_2 \in B_2^d(1), \qquad \hat{\mu}_a := \hat{c}^{(a)}_{d_1+1:d} \in B_2^{d_2}(1),$$
breaking ties deterministically. Then $X^{\mathrm{raw}} \mapsto (\hat{\mu}_1, \dots, \hat{\mu}_k)$ is $(\varepsilon, \delta)$-DP under substitution adjacency.

**Step 1 (Gaussian Fingerprinting Identity via Stein's Lemma):** For each $a \in [k]$ and $i \in [m]$, define the score correlation
$$Z_{a, i} := \left\langle \hat{\mu}_a(X^{\mathrm{raw}}) - \mu_a, \; \frac{\xi_{a, i}}{\sigma^2} \right\rangle.$$
Conditioned on all $(\mu_b)_{b \neq a}$ and $(X_b^{\mathrm{raw}})_{b \neq a}$, let $h_a(\mu_a) := \mathbb{E}_{X_a^{\mathrm{raw}} \mid \mu_a}[\hat{\mu}_a(X^{\mathrm{raw}})]$. Since $\hat{\mu}_a \in B_2^{d_2}(1)$ is bounded and the Gaussian likelihood $\prod_{i=1}^m \phi_{\sigma^2}(x_{a,i,d_1+1:d} - \mu_a)$ is smooth with integrable score, differentiating under the integral gives
$$\frac{\partial h_{a, j}(\mu_a)}{\partial \mu_{a, j}} = \mathbb{E}_{X_a^{\mathrm{raw}} \mid \mu_a}\!\left[\hat{\mu}_{a, j}(X^{\mathrm{raw}}) \sum_{i=1}^m \frac{\xi_{a, i, j}}{\sigma^2}\right] = \mathbb{E}_{X_a^{\mathrm{raw}} \mid \mu_a}\!\left[(\hat{\mu}_{a, j}(X^{\mathrm{raw}}) - \mu_{a, j}) \sum_{i=1}^m \frac{\xi_{a, i, j}}{\sigma^2}\right].$$
Taking expectation over $\mu_a \sim \mathcal{N}(0, \tau^2 I_{d_2})$ and applying Stein's lemma ($\mathbb{E}[\mu_{a,j} h_{a,j}(\mu_a)] = \tau^2 \mathbb{E}[\partial_{\mu_{a,j}} h_{a,j}(\mu_a)]$):
$$\sum_{a=1}^k \sum_{i=1}^m \mathbb{E}[Z_{a, i}] = \frac{1}{\tau^2} \sum_{a=1}^k \mathbb{E}[\langle \mu_a, \hat{\mu}_a \rangle] = \frac{1}{\tau^2} \sum_{a=1}^k \left(\mathbb{E}[\|\mu_a\|_2^2] - \mathbb{E}[\langle \mu_a, \mu_a - \hat{\mu}_a \rangle]\right).$$
Since $\mathbb{E}[\|\mu_a\|_2^2] = d_2 \tau^2 = 1/16$, Cauchy–Schwarz gives:
$$\sum_{a=1}^k \sum_{i=1}^m \mathbb{E}[Z_{a, i}] \ge k d_2 - \frac{\sqrt{d_2}}{\tau}\sum_{a=1}^k \sqrt{\mathbb{E}[\|\hat{\mu}_a - \mu_a\|_2^2]} = k d_2 \left(1 - 4\sqrt{\frac{1}{k}\sum_{a=1}^k \mathbb{E}[\|\hat{\mu}_a - \mu_a\|_2^2]}\right).$$
Denote $\bar{E} := \frac{1}{k}\sum_{a=1}^k \mathbb{E}[\|\hat{\mu}_a - \mu_a\|_2^2]$. If $\bar{E} \le \frac{1}{64}$, then $\sum_{a=1}^k \sum_{i=1}^m \mathbb{E}[Z_{a, i}] \ge \frac{k d_2}{2}$.

**Step 2 (Upper Bound from $(\varepsilon, \delta)$-DP):** Fix $(a, i)$, let $X^{\mathrm{raw}}_{-(a,i)}$ replace $x_{a,i}^{\mathrm{raw}}$ by an independent draw from the same distribution, and define $Z'_{a,i} := \langle \hat{\mu}_a(X^{\mathrm{raw}}_{-(a,i)}) - \mu_a, \xi_{a,i} / \sigma^2 \rangle$. Conditioned on $(X^{\mathrm{raw}}_{-(a,i)}, \mu_a)$, $Z'_{a,i}$ is centered Gaussian with variance $\|\hat{\mu}_a(X^{\mathrm{raw}}_{-(a,i)}) - \mu_a\|_2^2 / \sigma^2$, so $\mathbb{E}[Z'_{a,i}] = 0$ and $\int_0^\infty \Pr[Z'_{a,i} > t]\,dt = \int_0^\infty \Pr[Z'_{a,i} < -t]\,dt = \frac{1}{2}\mathbb{E}[|Z'_{a,i}|]$. Because $X^{\mathrm{raw}}$ and $X^{\mathrm{raw}}_{-(a,i)}$ are substitution neighbors, $(\varepsilon, \delta)$-DP applied to both tails yields $\Pr[Z_{a,i} > t] \le e^\varepsilon \Pr[Z'_{a,i} > t] + \delta$ and $\Pr[Z_{a,i} < -t] \ge e^{-\varepsilon}(\Pr[Z'_{a,i} < -t] - \delta)$ for all $t \ge 0$. Integrating over $t \in [0, M_0]$ and bounding the tail $t > M_0$ directly:
$$\mathbb{E}[Z_{a,i}] = \int_0^\infty \left(\Pr[Z_{a,i} > t] - \Pr[Z_{a,i} < -t]\right)dt \le \frac{e^\varepsilon - e^{-\varepsilon}}{2}\,\mathbb{E}[|Z'_{a,i}|] + 2\delta M_0 + \mathbb{E}\!\left[|Z_{a,i}|\,\mathbf{1}_{\{|Z_{a,i}| > M_0\}}\right].$$
For $\varepsilon \in (0, 2]$, $\frac{e^\varepsilon - e^{-\varepsilon}}{2} = \sinh(\varepsilon) \le \frac{\sinh(2)}{2}\varepsilon < 2\varepsilon$, and by Cauchy–Schwarz $\mathbb{E}[|Z'_{a,i}|] \le \sqrt{\mathbb{E}[(Z'_{a,i})^2]} = \frac{\sqrt{\mathbb{E}[\|\hat{\mu}_a - \mu_a\|_2^2]}}{\sigma}$. Furthermore, $|Z_{a,i}| \le (1 + \|\mu_a\|_2)\frac{\|\xi_{a,i}\|_2}{\sigma^2}$, where $\|\mu_a\|_2 \sim \frac{1}{4\sqrt{d_2}}\sqrt{\chi^2_{d_2}}$ and $\frac{\|\xi_{a,i}\|_2}{\sigma^2} \sim \frac{1}{\sigma}\sqrt{\chi^2_{d_2}}$, so $|Z_{a,i}|$ has a sub-exponential upper tail with scale $O(\sqrt{d_2}/\sigma)$. Choosing $M_0 := \frac{C_1 \sqrt{d_2} \ln(1/\delta)}{\sigma}$ for a sufficiently large universal constant $C_1 > 0$ gives $\mathbb{E}[|Z_{a,i}|\,\mathbf{1}_{\{|Z_{a,i}| > M_0\}}] \le \frac{\delta \sqrt{d_2}}{\sigma}$, and thus with $C_2 := 2C_1 + 1$:
$$\sum_{a=1}^k \sum_{i=1}^m \mathbb{E}[Z_{a,i}] \le \frac{2\varepsilon m}{\sigma} \sum_{a=1}^k \sqrt{\mathbb{E}[\|\hat{\mu}_a - \mu_a\|_2^2]} + \frac{C_2 k m \delta \sqrt{d_2} \ln(1/\delta)}{\sigma} \le \frac{2\varepsilon k m \sqrt{\bar{E}}}{\sigma} + \frac{C_2 k m \delta \sqrt{d_2} \ln(1/\delta)}{\sigma}.$$
Substituting $\sigma = \frac{r}{4\sqrt{d_2}}$, suppose for contradiction that $\bar{E} \le \frac{1}{64}$ (so $\sqrt{\bar{E}} \le \frac{1}{8}$). Setting $c_\delta := \frac{1}{16 C_2}$, the hypothesis $\delta \ln(1/\delta) \le \frac{c_\delta \varepsilon}{\sqrt{d}} \le \frac{\varepsilon}{16 C_2 \sqrt{d_2}}$ implies $4 C_2 \sqrt{d_2}\,\delta \ln(1/\delta) \le \frac{\varepsilon}{4}$. Combining with Step 1 gives
$$\frac{k d_2}{2} \le \sum_{a=1}^k \sum_{i=1}^m \mathbb{E}[Z_{a,i}] \le \left(1 + \frac{1}{4}\right) k m \cdot \frac{\varepsilon \sqrt{d_2}}{r} = \frac{5}{4} k m \cdot \frac{\varepsilon \sqrt{d_2}}{r} \implies m \ge \frac{2 r \sqrt{d_2}}{5\varepsilon},$$
contradicting $m = \left\lfloor \frac{r\sqrt{d_2}}{6\varepsilon} \right\rfloor$. Hence **every** $(\varepsilon, \delta)$-DP algorithm must satisfy $\bar{E} > \frac{1}{64}$.

**Step 3 (Relating $\bar{E}$ to Clustering Cost):** Define the good event
$$E_{\mathrm{good}} := \left\{ \forall a \in [k],\; \|\mu_a\|_2 \le \frac{1}{2} \;\text{ and }\; \forall (a,i),\; \|\xi_{a,i}\|_2 \le \frac{1}{3} \right\}.$$
On $E_{\mathrm{good}}$, every raw point satisfies $\|x_{a,i}^{\mathrm{raw}}\|_2^2 = \|v_a\|_2^2 + \|\mu_a + \xi_{a,i}\|_2^2 \le \frac{1}{4} + (\frac{1}{2} + \frac{1}{3})^2 = \frac{34}{36} < 1$, so $X := \mathrm{Proj}_{B_2^d(1)}(X^{\mathrm{raw}}) = X^{\mathrm{raw}}$ (no point is clipped). By Laurent–Massart ($\|\mu_a\|_2^2 \sim \frac{1}{16d_2}\chi^2_{d_2}$ and $\|\xi_{a,i}\|_2^2 \sim \frac{r^2}{16d_2}\chi^2_{d_2}$ with $r \le 1/32$), $\Pr[\|\mu_a\|_2 > 1/2] = \Pr[\chi^2_{d_2} > 4d_2] \le e^{-d_2/2}$ and $\Pr[\|\xi_{a,i}\|_2 > 1/3] \le e^{-d_2/2}$, so $\Pr[E_{\mathrm{good}}^c] \le 2 n e^{-d_2/2}$. Since $\|\hat{\mu}_a - \mu_a\|_2^2 \le 2 + 2\|\mu_a\|_2^2$, Cauchy–Schwarz gives
$$\frac{1}{k}\sum_{a=1}^k \mathbb{E}\!\left[\|\hat{\mu}_a - \mu_a\|_2^2 \mathbf{1}_{E_{\mathrm{good}}^c}\right] \le C' \sqrt{2 n e^{-d_2/2}} \le \frac{1}{256}$$
for $d \ge C_0 \log(k/\varepsilon)$ (since $n = km \le \frac{k\sqrt{d}}{\varepsilon}$, so $d_2 \ge d/2 \gg \log n$). Therefore,
$$\bar{E}_{\mathrm{good}} := \frac{1}{k}\sum_{a=1}^k \mathbb{E}\!\left[\|\hat{\mu}_a - \mu_a\|_2^2 \mathbf{1}_{E_{\mathrm{good}}}\right] > \frac{1}{64} - \frac{1}{256} = \frac{3}{256}.$$

- **Upper bound on $\mathbb{E}[\mathrm{OPT}_{k,p}(X)]$:** Placing centers at $\mathrm{Proj}_{B_2^d(1)}((v_a, \mu_a))$ (using $1$-Lipschitzness of projection) gives:
  $$\mathbb{E}[\mathrm{OPT}_{k,2}(X)] \le \sum_{a,i} \mathbb{E}[\|\xi_{a,i}\|_2^2] = \frac{k m r^2}{16}, \qquad \mathbb{E}[\mathrm{OPT}_{k,1}(X)] \le \sum_{a,i} \mathbb{E}[\|\xi_{a,i}\|_2] \le \frac{k m r}{4}.$$
- **Lower bound on $\mathbb{E}[\mathrm{cost}_2^p(X; \hat{C})]$:** Define the **open** balls $B_2^{d_1,\circ}(v_a, 1/4) := \{u \in \mathbb{R}^{d_1} : \|u - v_a\|_2 < 1/4\}$, and partition $[k]$ into $S_{\mathrm{zero}}$, $S_{\mathrm{one}}$, and $S_{\mathrm{multi}}$ according to whether $|\hat{C} \cap B_2^{d_1,\circ}(v_a, 1/4)|$ is $0$, $1$, or $\ge 2$. Because $\|v_a - v_b\|_2 \ge 1/2$ for all $a \neq b$, the open balls $\{B_2^{d_1,\circ}(v_a, 1/4)\}_{a=1}^k$ are strictly pairwise disjoint (even when $\|v_a - v_b\|_2 = 1/2$); since $|\hat{C}| = k$, counting centers yields $k \ge |S_{\mathrm{one}}| + 2|S_{\mathrm{multi}}| = k - |S_{\mathrm{zero}}| + |S_{\mathrm{multi}}|$, so $|S_{\mathrm{zero}}| \ge |S_{\mathrm{multi}}|$ and hence $|S_{\mathrm{zero}}| \ge \frac{1}{2}(|S_{\mathrm{zero}}| + |S_{\mathrm{multi}}|)$.
  On $E_{\mathrm{good}}$, every $a \in [k]$ satisfies $\|\hat{\mu}_a - \mu_a\|_2 \le 1 + \frac{1}{2} = \frac{3}{2}$ and $\|\hat{\mu}_a - \mu_a\|_2^2 \le \frac{9}{4}$, so
  $$|S_{\mathrm{zero}}| \;\ge\; \frac{1}{2}\sum_{a \notin S_{\mathrm{one}}} \frac{4}{9}\|\hat{\mu}_a - \mu_a\|_2^2 \;=\; \frac{2}{9}\sum_{a \notin S_{\mathrm{one}}} \|\hat{\mu}_a - \mu_a\|_2^2.$$
  Moreover, on $E_{\mathrm{good}}$, every $a \in S_{\mathrm{zero}}$ has $d(x_{a,i}^{\mathrm{raw}}, \hat{C}) \ge \frac{1}{4}$ for all $i \in [m]$ (since every center $c \in \hat{C}$ lies outside the open ball and thus has $\|c_{1:d_1} - v_a\|_2 \ge 1/4$), while every $a \in S_{\mathrm{one}}$ has a unique center $\hat{c}^{(a)} \in \hat{C} \cap B_2^{d_1,\circ}(v_a, 1/4)$ (strictly closer than $1/4$, whereas all other centers in $\hat{C}$ have $\|c_{1:d_1} - v_a\|_2 \ge 1/4$), so every point $x_{a,i}^{\mathrm{raw}}$ has $d(x_{a,i}^{\mathrm{raw}}, \hat{C}) \ge \min(\frac{1}{4}, \|\mu_a + \xi_{a,i} - \hat{\mu}_a\|_2)$.
  - **Case $p = 2$ ($k$-means):** For $a \in S_{\mathrm{one}}$, using $\min(1/16, \|u + v\|_2^2) \ge \frac{1}{2}\min(1/16, \|u\|_2^2) - \|v\|_2^2$ and $\min(1/16, \|\hat{\mu}_a - \mu_a\|_2^2) \ge \frac{1}{36}\|\hat{\mu}_a - \mu_a\|_2^2$ (since $\|\hat{\mu}_a - \mu_a\|_2^2 \le 9/4$):
    $$\mathrm{cost}_2^2(X^{\mathrm{raw}}; \hat{C})\,\mathbf{1}_{E_{\mathrm{good}}} \ge \left(\frac{m}{16}|S_{\mathrm{zero}}| + \sum_{a \in S_{\mathrm{one}}} \frac{m}{72}\|\hat{\mu}_a - \mu_a\|_2^2\right)\mathbf{1}_{E_{\mathrm{good}}} - \sum_{a,i} \|\xi_{a,i}\|_2^2 \ge \frac{m}{72}\sum_{a=1}^k \|\hat{\mu}_a - \mu_a\|_2^2\,\mathbf{1}_{E_{\mathrm{good}}} - \sum_{a,i} \|\xi_{a,i}\|_2^2,$$
    where the first term uses $\frac{m}{16}|S_{\mathrm{zero}}| \ge \frac{m}{16}\cdot\frac{2}{9}\sum_{a \notin S_{\mathrm{one}}} \|\hat{\mu}_a - \mu_a\|_2^2 = \frac{m}{72}\sum_{a \notin S_{\mathrm{one}}} \|\hat{\mu}_a - \mu_a\|_2^2$. Taking expectations with $r = \frac{1}{32\sqrt{\gamma}}$ gives
    $$\mathbb{E}[\mathrm{cost}_2^2(X; \hat{C})] \ge \frac{k m}{72}\,\bar{E}_{\mathrm{good}} - \frac{k m r^2}{16} \ge \frac{k m}{6144} - \frac{k m}{16384\,\gamma},$$
    while $\gamma\,\mathbb{E}[\mathrm{OPT}_{k,2}(X)] \le \frac{k m}{16384}$. Hence
    $$A \ge \mathbb{E}[\mathrm{cost}_2^2(X; \hat{C})] - \gamma\,\mathbb{E}[\mathrm{OPT}_{k,2}(X)] \ge \left(\frac{1}{6144} - \frac{2}{16384}\right) k m = \frac{k m}{24576} = \Omega\!\left(\frac{k\sqrt{d}}{\varepsilon \sqrt{\gamma}}\right).$$
  - **Case $p = 1$ ($k$-median):** For $a \in S_{\mathrm{one}}$, $\min(1/4, \|u + v\|_2) \ge \min(1/4, \|u\|_2) - \|v\|_2$, and on $E_{\mathrm{good}}$ ($\|u\|_2 \le 3/2$), $\min(1/4, \|u\|_2) \ge \frac{1}{6}\|u\|_2 \ge \frac{1}{9}\|u\|_2^2 > \frac{1}{18}\|u\|_2^2$; meanwhile $\frac{m}{4}|S_{\mathrm{zero}}| \ge \frac{m}{4}\cdot\frac{2}{9}\sum_{a \notin S_{\mathrm{one}}}\|\hat{\mu}_a - \mu_a\|_2^2 = \frac{m}{18}\sum_{a \notin S_{\mathrm{one}}}\|\hat{\mu}_a - \mu_a\|_2^2$. Taking expectations with $r = \frac{1}{2000\gamma}$ gives
    $$\mathbb{E}[\mathrm{cost}_2^1(X; \hat{C})] \ge \frac{k m}{18}\,\bar{E}_{\mathrm{good}} - \frac{k m r}{4} \ge \frac{k m}{1536} - \frac{k m}{8000\,\gamma},$$
    while $\gamma\,\mathbb{E}[\mathrm{OPT}_{k,1}(X)] \le \frac{k m}{8000}$. Hence
    $$A \ge \left(\frac{1}{1536} - \frac{2}{8000}\right) k m > \frac{k m}{2500} = \Omega\!\left(\frac{k\sqrt{d}}{\varepsilon \gamma}\right). \qquad \square$$

---

## 5. Information-Theoretic Baseline & Limitations of Our Analysis

### 5.1 Information-Theoretic (Exponential-Time) Upper Bound with $\gamma = 1 + \eta$
For comparison, releasing a private count upper bound $\hat{n}$ via $(\varepsilon/4, 0)$-DP as in Step 0a (so $\hat{n} \ge n$ with high probability, without leaking the private $n$ through the candidate lattice), projecting $X \subset B_2^d(1)$ to $\tilde{Y} \subset B_2^{d'}(5)$ ($d' = O(\eta^{-2}\log(k/(\eta\beta)))$ via Lemma 2.1), running the pure $(\varepsilon/4, 0)$-DP Exponential Mechanism over all $k$-tuples in $(\Lambda_{r_L})^k$ with $r_L = \eta/\hat{n}$ ($\ln |\Lambda_{r_L}^k| = O(k d' \log(\hat{n}/\eta))$), and lifting via Theorem 2.4 with $(\varepsilon/2, \delta)$-DP achieves $\gamma = 1 + \eta$ with additive error
$$\mathrm{Add}_{\mathrm{IT}} = O\!\left(\frac{k \sqrt{d \log(1/\delta)}}{\varepsilon} + \frac{k \log(k/(\eta\beta))\log(\hat{n}/\eta)}{\eta^2 \varepsilon}\right)$$
in exponential time $|\Lambda_{r_L}|^k = \hat{n}^{O(k \eta^{-2}\log(k/\eta))}$.

### 5.2 Limitations of Our Analysis & Obstacles to $\gamma = w^* + \eta$
We note three analytical obstacles that prevent our current framework (and existing polynomial-time methods in the small-$d$ regime) from pushing $\gamma$ from $(2w^*+1+\eta,\; 4w^*+1+\eta)$ all the way to $w^* + \eta$ with strictly linear-in-$k$ additive error for all $(k, d)$:
1. **Net-Coreset Size Overhead (and Related Coreset Hardness Context):** Evaluating arbitrary $k$-center sets $C \subset B_2^{d'}(5)$ up to $(1\pm\eta)$ via a data-independent net coreset (as in Ghazi–Kumar–Manurangsi NeurIPS'20, `2008.08007`, and Nguyen `2009.13317`) requires an $(\eta r_\ell)$-net of size $(C/\eta)^{d'} = (k/\eta)^{\Theta(\eta^{-2}\log(1/\eta))} \gg k$. Releasing noisy weights across all net points incurs additive error $k^{\Omega(\eta^{-2}\log(1/\eta))}/\varepsilon$ (which is already dominated by $k\sqrt{d}/\varepsilon$ when $d \ge \mathrm{poly}_\eta(k)$—see Ghazi–Kumar–Manurangsi Theorem 13—but is superlinear in $k$ when $d \ll \mathrm{poly}_\eta(k)$). As related context (though not a lower bound on constant-$\eta$ clustering), Ghazi–Guzmán–Kamath–Knop–Kumar–Manurangsi (FORC'26, [`arXiv:2602.17488`](https://arxiv.org/abs/2602.17488)) proved cryptographic hardness under one-way functions for polynomial-time private coresets in $\ell_\infty$ ($k=3$, constant $\alpha$) and in $\ell_2$ at ultra-high accuracy $\alpha = \Theta(1/d^2)$; their $\ell_2$ result does **not** rule out $(w^*+\eta)$-approximate clustering at constant $\eta$.
2. **Non-Monotone Composition in Swap-Based Methods:** Private local search (Gupta–Ligett–McSherry–Roth–Talwar SODA'10, `0903.4510`) and private Frank–Wolfe over $\Delta_k(\mathcal{F})$ perform $T = \Theta(k)$ sequential swaps in which removing a center can increase an individual point's cost. This violates the monotone-hazard condition of Theorem 2.3; standard advanced composition then introduces a $\sqrt{k}$ factor on top of the $k$-way local optimality sum, yielding $k^{1.5}$ additive error in current analyses (this is a limitation of standard analyses rather than a proven impossibility).
3. **Sharpness of Stage 3's Intermediate Snapping Inequality:** In Stage 3's $k$-means proof, the intermediate inequality
   $$\sum_{r=1}^m n_r\,d(\mu_r, C^*)^2 \;\le\; 2\sum_{r=1}^m V_r + 2\,\mathrm{OPT}_{k,2}(\tilde{Y}) \;\le\; (4 + O(\eta))\,\mathrm{OPT}_{k,2}(\tilde{Y})$$
   cannot be tightened in isolation. Consider the valid $1$-dimensional instance with $n = 2k$ points $x_{a,-} = 4a - 1$ and $x_{a,+} = 4a + 1$ for $a = 1, \dots, k$ (rescaled by $1/(4k+1)$ to lie in $B_2^1(1)$). The unique optimal $k$-means center set is $C^* = \{4a\}_{a=1}^k$ with strictly positive cost $\mathrm{OPT}_{k,2} = 2k > 0$. Consider the $(k+1)$-cell bicriteria partition consisting of two boundary singletons $P_0 = \{3\}$ ($\mu_0 = 3, V_0 = 0$) and $P_k = \{4k+1\}$ ($\mu_k = 4k+1, V_k = 0$) plus $k-1$ offset pairs $P_a = \{4a+1, 4a+3\}$ for $a = 1, \dots, k-1$ ($\mu_a = 4a+2, V_a = 2, d(\mu_a, C^*) = 2$). Then $\sum_{r=0}^k V_r = 2(k-1) < \mathrm{OPT}_{k,2}$, while
   $$\sum_{r=0}^k n_r\,d(\mu_r, C^*)^2 = 1 + 8(k-1) + 1 = 8k - 6 \implies \frac{\sum_{r=0}^k n_r\,d(\mu_r, C^*)^2}{\mathrm{OPT}_{k,2}} = 4 - \frac{3}{k} \xrightarrow{k \to \infty} 4.$$
   We emphasize that this witness shows only sharpness of the **intermediate inequality** used in Stage 3's proof—not a lower bound on the algorithm itself (on this instance, placing $k$ centers directly at cell means already achieves cost $O(\mathrm{OPT}_{k,2})$).

Resolving whether $\gamma = w^* + \eta$ can be achieved in polynomial time with $\tilde{O}_\eta(k\sqrt{d}/\varepsilon)$ additive error uniformly for all $(k, d)$ remains an open problem.

---

## 6. References

- **Anand, Charikar, Cohen-Addad, Gao, Grandoni, Lee, Sharma, van Wijland (2026).** *Spectral Dual Fitting for $k$-Means.* [`arXiv:2607.14654`](https://arxiv.org/abs/2607.14654).
- **Bassily, Smith, Thakurta (2014).** *Private Empirical Risk Minimization: Efficient Algorithms and Tight Error Bounds.* FOCS 2014, [`arXiv:1405.7085`](https://arxiv.org/abs/1405.7085).
- **Bun, Steinke (2016).** *Concentrated Differential Privacy: Simplifications, Extensions, and Lower Bounds.* TCC 2016.
- **Byrka, Guo, Hu, Li, Shin, Vajanopath, Wan, Wang (2026).** *Iterative Randomized Rounding for $k$-Median in General and Euclidean Metrics.* [`arXiv:2610.31229`](https://arxiv.org/abs/2610.31229).
- **Charikar, Cohen-Addad, Gao, Grandoni, Lee, van Wijland (2026).** *A $(4+\epsilon)$-Approximation for Euclidean $k$-Means via Non-Monotone Dual-Fitting.* STOC 2026.
- **Chaturvedi, Nguyen, Xu (2021).** *Differentially Private $k$-Means Clustering via Exponential Mechanism and Max Cover.* AAAI 2021, [`arXiv:2009.01220`](https://arxiv.org/abs/2009.01220).
- **Chaturvedi, Nguyen, Zakynthinou (2020).** *Differentially Private Decomposable Submodular Maximization.* [`arXiv:2005.14717`](https://arxiv.org/abs/2005.14717).
- **Cohen et al. (2026).** *Online Differentially Private Consistent Clustering.* NeurIPS 2026, [`arXiv:2608.27896`](https://arxiv.org/abs/2608.27896).
- **Cohen-Addad, Epasto, Lattanzi, Mirrokni, Munoz, Saulpic, Schwiegelshohn, Vassilvitskii (2022).** *Scalable Differentially Private Clustering via Hierarchically Separated Trees.* KDD 2022, [`arXiv:2206.08646`](https://arxiv.org/abs/2206.08646).
- **Cohen-Addad, Epasto, Mirrokni, Narayanan, Zhong (2022).** *Near-Optimal Private and Scalable $k$-Clustering.* NeurIPS 2022, OpenReview `9lQmaKMxIUD`.
- **Cohen-Addad, Esfandiari, Mirrokni, Narayanan (2022).** *Improved Approximations for Euclidean $k$-Means and $k$-Median, via Nested Quasi-Independent Sets.* STOC 2022, [`arXiv:2204.04828`](https://arxiv.org/abs/2204.04828).
- **Cohen-Addad, Grandoni, Lee, Schwiegelshohn, Svensson (2025).** *A $(2+\varepsilon)$-Approximation Algorithm for Metric $k$-Median.* [`arXiv:2503.10972`](https://arxiv.org/abs/2503.10972).
- **Dupré la Tour, Henzinger, Saulpic (2024).** *Making Old Things New: A Unified Algorithm for Differentially Private Clustering.* ICML 2024 (Oral), [`arXiv:2406.11649`](https://arxiv.org/abs/2406.11649).
- **Epasto, Mukherjee, Zhong (2026).** *Differentially Private Clustering in Data Streams.* AISTATS 2026 (PMLR 300), [`arXiv:2307.07449`](https://arxiv.org/abs/2307.07449).
- **Ghazi, Guzmán, Kamath, Knop, Kumar, Manurangsi (2026).** *Computational Hardness of Private Coreset.* FORC 2026, [`arXiv:2602.17488`](https://arxiv.org/abs/2602.17488).
- **Ghazi, Kumar, Manurangsi (2020).** *Differentially Private Clustering: Tight Approximation Ratios.* NeurIPS 2020, [`arXiv:2008.08007`](https://arxiv.org/abs/2008.08007).
- **Gupta, Ligett, McSherry, Roth, Talwar (2010).** *Differentially Private Combinatorial Optimization.* SODA 2010, [`arXiv:0903.4510`](https://arxiv.org/abs/0903.4510).
- **Humphries, Lin, Yekhanin (2026).** *PE-means: Improved Differentially Private $k$-Means Clustering through Private Evolution.* [`arXiv:2606.00342`](https://arxiv.org/abs/2606.00342).
- **Jones, Nguyen, Nguyen (2021).** *Differentially Private Clustering via Maximum Coverage.* AAAI 2021, [`arXiv:2008.12388`](https://arxiv.org/abs/2008.12388).
- **Kaplan, Stemmer (2018).** *Differentially Private $k$-Means with Constant Multiplicative Error.* NeurIPS 2018, [`arXiv:1804.08001`](https://arxiv.org/abs/1804.08001).
- **Makarychev, Makarychev, Razenshteyn (2019).** *Performance of Johnson–Lindenstrauss Transform for $k$-Means and $k$-Medians Clustering.* STOC 2019, [`arXiv:1811.03195`](https://arxiv.org/abs/1811.03195).
- **Nguyen (2020).** *A Note on Differentially Private Clustering with Large Additive Error.* [`arXiv:2009.13317`](https://arxiv.org/abs/2009.13317).
- **Peter, Tsfadia, Ullman (2024).** *Smooth Lower Bounds for Differentially Private Algorithms via Padding-and-Permuting Fingerprinting Codes.* COLT 2024, [`arXiv:2307.07604`](https://arxiv.org/abs/2307.07604).
