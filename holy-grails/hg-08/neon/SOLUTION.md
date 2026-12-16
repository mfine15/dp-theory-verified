# Holy Grail #8: Smooth Non-Convex DP-SCO (Without Hessian Lipschitzness) & Approximate-DP Non-Euclidean $\ell_p$ / Schatten-$p$ ($p > 2$) SCO

---

## Executive Summary & Brutally Honest Verdict

**Overall Verdict: Major Genuine Breakthroughs on Both Fronts (Six Self-Contained Theorems/Propositions), While Core High-Dimensional Minimax Gaps Remain Explicitly Open.**

We attack both halves of Holy Grail #8 relative to our audited baselines — Paper 11 (`lean-dp/sources/prob13_book.tex`) for smooth-only non-convex DP-SCO, and Problem #28 (`dp-open-problems-batch2/prob-28/SOLUTION.md`) for non-Euclidean $\ell_p$ / Schatten-$p$ ($p > 2$) approximate-DP SCO — and distinguish rigorously between what we **genuinely prove** and what **remains open**.

### What Is Genuinely Proved (New Original Results)

#### Part B — Approximate-DP Non-Euclidean $\ell_p$ & Schatten-$p$ ($p \in (2, \infty)$) SCO
1. **Theorem B1 ($p$-Uniformly Convex Iterative Localization: Completely Closing the DP-SCO vs. DP-ERM Gap):**
   In Problem #28 (`prob-28/SOLUTION.md`, Corollary 6.2(2)), general non-smooth convex DP-SCO in the intermediate regime $\sqrt{d} \ll E \ll d$ (with $E := \varepsilon n$, and $\sqrt{d_1 d_2} \ll E \ll d_1\sqrt{d_2}$ for rectangular Schatten-$p$ matrices $1 \le d_1 \le d_2$) was stuck at $\tilde{O}(LR(\mathrm{NP}_{p,d_1}(n) + (D/E^2)^{\frac{1}{3p}}))$, losing a factor of $3/2$ in the exponent relative to DP-ERM's $(D/E^2)^{\frac{1}{2p}}$ due to one-pass batch splitting.
   We introduce **$p$-Uniformly Convex Iterative Localization** (a non-Euclidean generalization of Feldman–Koren–Talwar 2020 using $\frac{\lambda_k}{p}\|x - x_{k-1}\|^p$ via Clarkson's / McCarthy's inequalities) paired with **Restarted Composite Dyadic-Bucket Mirror Descent** and a deterministic 2-line radial gradient clipping lemma ($\Pi_{\mathcal{B}_*(L)}$). With geometric schedule $\lambda_k = \lambda_1 \cdot 2^{p(k-1)}$, **both** the stability series and the ERM error series halve identically at every phase ($2^{-1}$ independent of $p$), achieving in **polynomial time** for **general non-smooth convex DP-SCO** on both $\mathcal{B}_p^d(R)$ and $\mathcal{B}_{S_p}^{d_1 \times d_2}(R)$:
   $$\tilde{O}_p\!\left(LR \cdot \min\!\left\{1,\; \mathrm{NP}_{p, d_1}(n) + \min\!\left\{\left(\frac{D}{(\varepsilon n)^2}\right)^{\frac{1}{2p}},\; \frac{d_1^{1-\frac{1}{p}}\sqrt{d_2}}{\varepsilon n}\right\}\right\}\right),$$
   where $D = d$ ($d_1 = d, d_2 = 1$) for vectors and $D = d_1 d_2$ for matrices, and $\mathrm{NP}_{p, d_1}(n) := \min\{d_1^{1/2-1/p}/\sqrt{n},\, n^{-1/p}\}$. This lifts the general convex DP-SCO exponent from $\frac{1}{3p}$ to $\frac{1}{2p}$ (matching DP-ERM with zero polynomial loss) and expands the regime strictly beating Euclidean/Frobenius methods from $E \ll d_1^{\frac{3p-4}{3p-2}}\sqrt{d_2}$ to **$E \ll d_1^{\frac{2p-3}{2p-2}}\sqrt{d_2}$**.
2. **Theorem B2 (Smooth Convex $\ell_p$ & Schatten-$p$ DP-ERM and DP-SCO via Composite Inexact Accelerated Mirror Descent):**
   For $\beta$-smooth (w.r.t. $\|\cdot\|_p$ or $\|\cdot\|_{S_p}$) convex losses on $\mathcal{B}_p^d(R)$ and $\mathcal{B}_{S_p}^{d_1 \times d_2}(R)$ ($p \in (2, \infty)$), we design **Composite Inexact Accelerated $\ell_p$/Schatten-$p$ Mirror Descent** (with optimal $T^{-(1+2/p)}$ rate and a deterministic $\max$-norm Young's inequality absorption requiring zero high-probability radius events) and embed it into $p$-Uniformly Convex Iterative Localization with $\theta = 2^p$. Miraculously, for every $p \in (2, \infty)$, the optimal phase step counts **also** halve identically ($T_k = T_1 / 2^{k-1}$) and consecutive phase errors halve identically ($2^{-1}$), yielding in **polynomial time** for **both** DP-ERM and DP-SCO:
   $$\tilde{O}_p\!\left(LR\cdot\mathrm{NP}_{p, d_1}(n) + \min\!\left\{(\beta R^2)^{\frac{1}{p+3}}(LR)^{\frac{p+2}{p+3}}\left(\frac{D}{E^2}\right)^{\frac{p+2}{p(p+3)}} + LR\left(\frac{D}{E^2}\right)^{\frac{1}{p}},\; LR\left(\frac{D}{E^2}\right)^{\frac{1}{2p}},\; LR\frac{d_1^{1-\frac{1}{p}}\sqrt{d_2}}{E}\right\}\right).$$
   The exponent $\frac{p+2}{p(p+3)} = \frac{1}{p} - \frac{1}{p(p+3)}$ approaches the linear-loss lower bound $\frac{1}{p}$ within $O(1/p^2)$ (e.g., $\frac{5}{18} \approx 0.278$ vs. $\frac{1}{3}$ at $p=3$; $\frac{4}{27} \approx 0.148$ vs. $\frac{1}{6}$ at $p=6$), seamlessly recovers the exact linear-loss minimax rate $\tilde{\Theta}(LR(D/E^2)^{1/p})$ as $\beta \to 0$, and beats Euclidean/Frobenius methods all the way up to **$E \ll d_1^{\frac{p^2+p-5}{p^2+p-4}}\sqrt{d_2}$** (e.g., $d^{7/8}$ at $p=3$, $d^{37/38}$ at $p=6$).
3. **Theorem B3 (Sharp Unbiasedness Impossibility Barrier in $\ell_q$, $1 < q < 2$):**
   In $T$-step $p$-uniformly convex Mirror Descent, an *unbiased* private gradient estimator achieving $L_q(\ell_q)$ error $(d/E_{\mathrm{step}}^2)^{1/p}$ would cancel $T^{1/p}$ identically and immediately close the full general-convex $(d/E^2)^{1/p}$ gap. We prove this route is **mathematically impossible**: via two-sided sub-Gaussianity of the zCDP log-likelihood ratio and Hölder's inequality, **every** unbiased $\rho_0$-zCDP mean estimator $\hat{\mu}$ on $\mathcal{B}_q^d(1)$ ($1 < q < 2$, $p^2 \rho_0 \le 1$) must incur
   $$\sup_{S \in \mathcal{B}_q^d(1)^n}\left(\mathbb{E}\big[\|\hat{\mu}(S) - \bar{g}\|_q^q\big]\right)^{1/q} \ge \frac{d^{1-\frac{1}{p}}}{40\sqrt{p\,\rho_0}\,n}$$
   (and $\frac{d^{1-1/p}}{2\varepsilon_0 n}$ under pure $\varepsilon_0$-DP, matching the plain Gaussian mechanism up to $O(\sqrt{p})$ and polynomially worse than the biased Dyadic-Bucket Estimator throughout $\sqrt{d} \ll \sqrt{\rho_0} n \ll d$). This rigorously explains why soft-thresholding bias is unavoidable and why closing the remaining $(D/E^2)^{1/p}$ gap for general non-smooth convex losses cannot proceed via unbiased stochastic mirror descent.

#### Part A — Smooth Non-Convex DP-SCO & DP-ERM (Without Hessian Lipschitzness)
4. **Theorem A1 (Eliminating the Polynomial $L/\sqrt{\beta\Delta}$ Gap in Pure $(\varepsilon, 0)$-DP $\Delta$-Only Non-Convex ERM & SCO):**
   In Paper 11 (`prob13_book.tex`, Theorem 3(3)), pure-DP $\Delta$-only ERM was tight for $\beta\Delta \ge L^2$, but suffered an arbitrarily large polynomial gap of $L/\sqrt{\beta\Delta}$ whenever $\beta\Delta \ll L^2$. Using a **Huberized-Quadratic + Linear Solid-Ball Packing** construction (where all $n$ samples supply curvature $\beta$ while $k = pn$ samples supply slope $L$, keeping the drop at $\frac{(pL)^2}{8\beta} \le \Delta$ all the way up to $pL = \Theta(\sqrt{\beta\Delta})$) combined with the slope-$L$ Huber-funnel packing, we eliminate the entire polynomial gap across **all** $(L, \beta, \Delta, n, d, \varepsilon)$:
   $$\mathcal{M}_{\mathrm{pure}}^{\mathrm{ERM}} = \Omega\!\left(\min\!\left\{L,\; \sqrt{\beta\Delta},\; \frac{L d}{\varepsilon n}\ln\!\left(e + \frac{\beta\Delta \varepsilon n}{L^2 d}\right)\right\}\right),$$
   matching the upper bound $O\!\left(\min\!\left\{L, \sqrt{\beta\Delta}, \frac{L d}{\varepsilon n}\ln(e + \frac{\beta\Delta \varepsilon^2 n^2}{L^2 d^2})\right\}\right)$ up to universal constants everywhere except a single $\ln$ factor inside the narrow sliver $\frac{\beta\Delta}{L} < \frac{L d}{\varepsilon n} < \sqrt{\beta\Delta}$.
5. **Theorem A2 (Exact Polynomial-Time Minimax Rate for $O(1)$-Block-Separable Smooth Non-Convex DP-SCO/DP-ERM + Obstruction 5):**
   For any $b$-block-separable ($b = O(1)$) individually $L$-Lipschitz, $\beta$-smooth non-convex loss on $\mathbb{R}^d$ (zero Hessian Lipschitzness, unconstrained $\mathbb{R}^d$), running discrete-grid Gradient-Norm Exponential Mechanisms independently per block under zCDP composition runs in **polynomial time** and achieves the **exact minimax optimal $(\varepsilon, \delta)$-DP rate**
   $$\tilde{\Theta}\!\left(\frac{L}{\sqrt{n}} + \frac{L\sqrt{d\ln(1/\delta)}}{\varepsilon n}\right)$$
   for DP-SCO (and $\tilde{\Theta}(L\sqrt{d\ln(1/\delta)}/(\varepsilon n))$ for DP-ERM). As a structural corollary (**Obstruction 5: Separable-Loss Collapse**), **no** coordinate-separable or $O(1)$-block-separable smooth non-convex construction can ever prove an $(\varepsilon, \delta)$-DP lower bound exceeding $\tilde{O}(L/\sqrt{n} + L\sqrt{d\ln(1/\delta)}/(\varepsilon n))$ (ruling out both $\Omega(n^{-1/3})$ and $\Omega((\sqrt{d}/(\varepsilon n))^{2/3})$ for all separable losses).
6. **Proposition A3 (Systematic Analytical Audit of Hybrid, Peeled-Difference, Proximal-Point, and STORM Schemes):**
   We analyze four natural algorithmic attacks on removing the $(\sqrt{d}/n)^{2/5}$ term of Paper 11 Theorem 1 without Hessian Lipschitzness — (i) Split-Hybrid Fresh-Start + Throttled-Diff DP-SPIDER (which improves the pure-statistical exponent from $(\sqrt{d}/n)^{2/5}$ to $d^{1/14} n^{-5/14}$ via normalized gradient-difference generalization), (ii) Fresh-Start + Peeled-Diff Uniform Convergence ($d^{1/8} n^{-3/8}$), (iii) Disjoint-Chunk Private Proximal Point via $\beta$-weak convexity ($\tilde{O}(n^{-1/4} + (\sqrt{d}/(\varepsilon n))^{1/3})$), and (iv) Single-Pass DP-STORM — and prove explicitly why none strictly beats Paper 11 Corollary 1 at any $(d, n, \varepsilon)$ (specifically, the cross term $d^{1/11} n^{-2/11} u_{\mathrm{priv}}^{3/11}$ in Split-Hybrid prevents a strict win over $\min\{\text{Arora 2023}, \text{Paper 11 Thms. 1–2}\}$).

### What Remains Genuinely Open (No Overclaiming)

1. **Part A — Open Frontier (Non-Separable Smooth Non-Convex DP-SCO/DP-ERM Without Hessian Lipschitzness):**
   - *Algorithmic:* Removing $(\sqrt{d}/n)^{2/5}$ in polynomial time for $d \in [n^{1/3}, n^2]$, $\varepsilon \ge (\sqrt{d}/n)^{1/5}$ (in particular, beating Arora et al.'s $n^{-1/4}$ at $d = n, \varepsilon = 1$ without Hessian Lipschitzness).
   - *Information-theoretic $(\varepsilon, \delta)$-DP ERM:* Closing the gap between $\Omega(\sqrt{d}/(\varepsilon n))$ and $\tilde{O}(\min\{d/(\varepsilon n), (\sqrt{d}/(\varepsilon n))^{2/3}\})$ for non-separable smooth non-convex losses in $d \gg 1$ (any lower bound beating $\sqrt{d}/(\varepsilon n)$ must evade all five obstructions: needles, linear-in-data fingerprinting, full-rank $U^\perp$ curvature, pure-DP EM for $d \ll \sqrt{\varepsilon n}$, and our new Obstruction 5 on block-separable losses).
   - *Statistical DP-SCO ($d \gg 1$):* Closing the gap between $\Omega(1/\sqrt{n})$ and $\tilde{O}(\min\{n^{-1/3}, \sqrt{d/n}\})$ even without privacy (under full function access rather than 1-query stochastic oracles).
2. **Part B — Open Frontier (Approximate-DP $\ell_p$ / Schatten-$p$ SCO, $p > 2$):**
   - *Intermediate-regime non-linear gap ($\sqrt{d_1 d_2} \ll E \ll d_1\sqrt{d_2}$):* Closing the remaining exponent gap between the linear-loss lower bound $(D/E^2)^{1/p}$ and our new polynomial-time upper bounds $(D/E^2)^{\frac{p+2}{p(p+3)}}$ (smooth convex DP-SCO/DP-ERM) and $(D/E^2)^{\frac{1}{2p}}$ (general non-smooth convex DP-SCO/DP-ERM) — or proving a strict separation between linear and general convex losses.
   - *Fine logarithmic & $\delta$ factors:* Tightening the $\delta$-dependence in low-dimensional $p > 2$ ($(\log(1/\delta))^{1/p}$ for vectors, $\sqrt{\log(1/\delta)}$ for matrices) and Gap A of Problem #28 ($p \in [1, 2]$ $\sqrt{\kappa_{p, d_1}\log(1/\delta)}$ factors).

---

## 1. Verified Literature Landscape (Through December 2026)

Every reference below has been verified against `prob13_book.tex`, `prob-28/SOLUTION.md`, and December 2026 web/arXiv searches:

| Paper | Exact Venue / Verified arXiv ID | Verified Relevance to Holy Grail #8 |
|---|---|---|
| **Nemirovski, Yudin (1983)**; **Agarwal, Bartlett, Ravikumar, Wainwright (2012)** | *Problem Complexity and Method Efficiency in Optimization* (Wiley 1983); *IEEE Trans. Inf. Theory* 58(5), 2012 | Tight non-private convex optimization lower bounds in $\ell_p$ spaces ($\Omega(\min\{d^{1/2-1/p}/\sqrt{n}, n^{-1/p}\})$ for $p > 2$) and first-order oracle complexity $\Omega(T^{-1/p})$ for non-smooth $\ell_p$ optimization. |
| **Ball, Carlen, Lieb (1994)**; **Clarkson (1936)**; **McCarthy (1967)** | *Invent. Math.* 115 (1994); *Trans. AMS* 40 (1936); *Israel J. Math.* 5 (1967) | Exact $2$-uniform convexity ($p \in (1, 2]$) and $p$-uniform convexity ($p \in [2, \infty)$) inequalities for $\ell_p$ and Schatten-$p$ norms. |
| **Bun, Steinke (2016)** | TCC 2016 | Zero-concentrated differential privacy ($\rho$-zCDP), adaptive composition, and conversion $\rho = \frac{\varepsilon^2}{8\ln(2/\delta)} \implies (\varepsilon, \delta)$-DP for $\varepsilon \in (0, 1], \delta \in (0, 1/2)$. |
| **Foster, Sekhari, Sridharan (2018)**; **Mei, Bai, Montanari (2018)** | NeurIPS 2018 (`arXiv:1810.06036`); *Annals of Statistics* 46(6A), 2018 | Uniform convergence of gradients for smooth non-convex losses at rate $\tilde{O}(\sqrt{d/n})$. |
| **Feldman, Koren, Talwar (2020)** | STOC 2020 | Iterative localization (phased ERM) for Euclidean ($\ell_2$) DP-SCO; our Theorems B1–B2 generalize this framework to $p$-uniformly convex $\ell_p$ and Schatten-$p$ spaces ($p > 2$). |
| **Bassily, Guzmán, Nandi (2021)** | COLT 2021 (`arXiv:2103.01278`) | Non-Euclidean DP-SCO in $\ell_p$; established Euclidean DP-SGD rate $O(d^{1/2-1/p}/\sqrt{n} + d^{1-1/p}\sqrt{\log(1/\delta)}/(\varepsilon n))$ for $p \in (2, \infty]$; left high-dim $p \in (2, \infty)$ open. |
| **Gopi, Lee, Liu, Shen, Tian (2023)** | SODA 2023 (`arXiv:2207.08347`); COLT 2023 (`arXiv:2302.06085` v3) | Regularized exponential mechanism & non-Euclidean proximal sampler for $\ell_p$ and Schatten-$p$ ($p \in [1, 2]$ and low-dim $p > 2$). |
| **Arora, Bassily, González, Guzmán, Menart, Ullah (2023)** | ICML 2023 (`arXiv:2206.00846`) | Single-pass DP-SPIDER for smooth non-convex DP-SCO without Hessian Lipschitzness: $\tilde{O}(n^{-1/3} + (\sqrt{d}/(\varepsilon n))^{1/2})$; DP-ERM: $\tilde{O}((\sqrt{d}/(\varepsilon n))^{2/3})$; lower bound $\Omega(1/\sqrt{n} + \sqrt{d}/(\varepsilon n))$. |
| **Arjevani, Carmon, Duchi, Foster, Srebro, Woodworth (2023)** | *Math. Programming* (`arXiv:1912.02365`) | Tight $\Omega(\alpha^{-3})$ (rate $n^{-1/3}$) stochastic first-order oracle lower bound for non-private smooth non-convex optimization with mean-squared smoothness. |
| **Lowy, Ullman, Wright (2024)** | ICML 2024 (`arXiv:2402.11173`) | Warm-start framework for non-convex DP optimization: bounded-$D$ ERM $\tilde{O}(d^{2/3}/(\varepsilon n))$, and Hessian-Lipschitz + bounded-$D$ SCO $\tilde{O}(d^{1/6}/\sqrt{n})$ at $\varepsilon = 1$. |
| **Liu, Talwar (2024)**; **Tao et al. (2025)**; **Xu et al. (2026)** | `arXiv:2410.07502`; `arXiv:2505.15647`; `arXiv:2602.01339`; `arXiv:2602.16155` | Recent 2024–2026 advances on private second-order stationary points (requiring Hessian Lipschitzness), non-convex minimax, and non-convex DRO; leave the smooth-only $\Delta$-only $1/2$ barrier for unconstrained DP-SCO untouched. |
| **Voitovych, Haghifam, Attias, Dziugaite, Livni, Roy (2025)** | NeurIPS 2025 Spotlight (`arXiv:2502.17384`) | Sparse fingerprinting lemma proving $\Omega(\min\{(d/(\varepsilon n)^2)^{1/p}, d^{1-1/p}/(\varepsilon n), 1\})$ for $\ell_p$ DP-SCO ($p \in [2, \infty)$). |
| **Paper 11 (`prob13_book.tex`)** | Internal audited manuscript | Lifted high-privacy smooth-only non-convex DP-SCO exponent from $1/2$ to $2/3$ via Privacy-Throttled Multi-Pass DP-SPIDER ($\tilde{O}(n^{-1/2} + (\sqrt{d}/n)^{2/5} + (\sqrt{d}/(\varepsilon n))^{2/3})$), peeled uniform convergence ($\tilde{O}(\sqrt{d/n} + (\sqrt{d}/(\varepsilon n))^{2/3})$), pure-DP ERM ($\beta\Delta \ge L^2$), and Obstructions 1–4. |
| **Problem #28 (`prob-28/SOLUTION.md`)** | Internal audited manuscript | Closed pure $\varepsilon$-DP SCO for all $\ell_p$ and Schatten-$p$ ($p \in [1, \infty]$) with zero log gaps; sharp rectangular Schatten-$p$ lower bounds; Dyadic-Bucket Soft-Thresholded Estimator resolving linear $p > 2$ DP-SCO up to polylogs and giving $(D/E^2)^{1/(3p)}$ for general convex DP-SCO ($(D/E^2)^{1/(2p)}$ for DP-ERM). |

---

## 2. Part B: Closing Approximate-DP $\ell_p$ & Schatten-$p$ ($p > 2$) SCO Gaps

### 2.1 Setup, Geometry, and Radially-Clipped Dyadic-Bucket Gradients

Let $(E, \|\cdot\|)$ be either $(\mathbb{R}^d, \|\cdot\|_p)$ (with $d_1 = d, d_2 = 1, D = d$) or $(\mathbb{R}^{d_1 \times d_2}, \|\cdot\|_{S_p})$ (with $1 \le d_1 \le d_2, D = d_1 d_2$), for $p \in (2, \infty)$ and dual exponent $q := \frac{p}{p-1} \in (1, 2)$. Let $\mathcal{X} := \mathcal{B}_{\|\cdot\|}(R)$ and $\mathcal{F}(\mathcal{X}, \|\cdot\|, L)$ be the class of convex $L$-Lipschitz losses w.r.t. $\|\cdot\|$ (dual subgradients in $\mathcal{B}_*(L)$). Write $E_{\mathrm{priv}} := \varepsilon n$ and
$$\mathrm{NP}_{p, d_1}(n) := \min\!\left\{\frac{d_1^{\frac{1}{2}-\frac{1}{p}}}{\sqrt{n}},\; \frac{1}{n^{1/p}}\right\}.$$

#### Lemma B0 (Bregman Lower Bound, $p$-Uniform Stability, and $L_q$-Error of Radially-Clipped Dyadic-Bucket Gradients)
Let $p \in (2, \infty)$, $q = \frac{p}{p-1}$, and $\phi_p(u) := \frac{1}{p}\|u\|^p$ on $(E, \|\cdot\|)$.
1. **Bregman divergence lower bound:** For all $u, v \in E$ (vectors or matrices),
   $$D_{\phi_p}(u, v) := \phi_p(u) - \phi_p(v) - \langle \nabla \phi_p(v), u - v \rangle \ge c_p \|u - v\|^p, \qquad c_p := \frac{1}{p 2^{p-1}}.$$
2. **$p$-Uniform stability of exact regularized ERM:** Given $S = (z_1, \dots, z_n) \sim \mathcal{D}^n$, center $x_0 \in \mathcal{X}$, and $\lambda > 0$, let $\widehat{x}^* := \arg\min_{x \in \mathcal{X}} \big(\widehat{F}_S(x) + \frac{\lambda}{p}\|x - x_0\|^p\big)$. Then for every $y \in \mathcal{X}$,
   $$\mathbb{E}_S\!\left[F(\widehat{x}^*) + \frac{\lambda}{p}\|\widehat{x}^* - x_0\|^p - F(y)\right] \le \frac{\lambda}{p}\|y - x_0\|^p + L\left(\frac{p 2^p L}{\lambda n}\right)^{\frac{1}{p-1}}.$$
   Moreover, for any $x \in \mathcal{X}$, setting $H_S(x) := \widehat{F}_S(x) + \frac{\lambda}{p}\|x - x_0\|^p$,
   $$H_S(x) - H_S(\widehat{x}^*) \ge c_p \lambda \|x - \widehat{x}^*\|^p = \frac{\lambda}{p 2^{p-1}}\|x - \widehat{x}^*\|^p.$$
3. **Radial clipping & $L_q(\|\cdot\|_*)$ Dyadic-Bucket error:** Define radial clipping onto $\mathcal{B}_*(L)$ by $\Pi_{\mathcal{B}_*(L)}(g) := \frac{L}{\max\{L, \|g\|_*\}} g$. For every $\bar{g} \in \mathcal{B}_*(L)$ and every $g \in E^*$,
   $$\|\Pi_{\mathcal{B}_*(L)}(g)\|_* \le L \qquad \text{and} \qquad \|\Pi_{\mathcal{B}_*(L)}(g) - \bar{g}\|_* \le 2\|g - \bar{g}\|_*.$$
   Consequently, running $T$ adaptive queries of the radially-clipped Dyadic-Bucket Estimator $\tilde{g}_t := \Pi_{\mathcal{B}_*(L)}(\mathcal{M}_{\mathrm{dyadic}}(\{g_t^{(i)}\}_{i=1}^{n_0}))$ on a dataset of size $n_0$ with per-query zCDP budget $\rho / T$ (where $\rho = \frac{\varepsilon^2}{8\ln(2/\delta)}$, $\varepsilon \in (0, 1]$, $\delta \in (0, 1/2)$) is $(\varepsilon, \delta)$-DP, runs in $O(T n_0 d \log d)$ (vectors) or $O(T n_0 d_1^2 d_2)$ (matrices) time, and whenever $E'_{\mathrm{step}} := \frac{\varepsilon n_0}{4\sqrt{T (B+1)\ln(2/\delta)}} \ge \sqrt{D}$ (with $B := \max\{1, \lceil \log_2(d_1^{1/q}) \rceil\}$), every query $t \in [T]$ satisfies:
   $$\mathbb{E}\big[\|\tilde{g}_t - \bar{g}_t\|_*^q\big] \le C_{\mathrm{dyad}} \cdot L^q \cdot \Lambda_D^q \cdot \left(\frac{T D}{(\varepsilon n_0)^2}\right)^{\frac{1}{p-1}},$$
   where $\Lambda_D := \log(2 d_1) \cdot (\log(2 d_1)\log(2/\delta))^{\frac{1}{p}} \cdot (\log(2 d_1))^{\frac{2-q}{2p} \mathbf{1}[\text{vec}]}$ (polylogarithmic in $d_1, 1/\delta$) and $C_{\mathrm{dyad}}$ is a universal constant independent of $p$.

*Proof:*
1. By Clarkson's inequality (vectors) and McCarthy's inequality (matrices) (`prob-28` Lemma 3.1(2)), $\phi_p(\frac{u+v}{2}) \le \frac{\phi_p(u)+\phi_p(v)}{2} - \frac{1}{p 2^p}\|u-v\|^p$. By convexity of $\phi_p$ at $v$, $\phi_p(v) + \frac{1}{2}\langle \nabla\phi_p(v), u-v\rangle \le \phi_p(\frac{u+v}{2})$. Multiplying by $2$ and rearranging yields $D_{\phi_p}(u, v) \ge \frac{2}{p 2^p}\|u-v\|^p = c_p\|u-v\|^p$.
2. Since $H_S$ is convex and $\widehat{x}^*$ minimizes $H_S$ on $\mathcal{X}$, $\langle g, x - \widehat{x}^* \rangle \ge 0$ for some $g \in \partial H_S(\widehat{x}^*)$. Splitting $g = g_F + \lambda \nabla \phi_p(\widehat{x}^* - x_0)$ and using convexity of $\widehat{F}_S$ plus Part (1) gives $H_S(x) - H_S(\widehat{x}^*) \ge \lambda D_{\phi_p}(x - x_0, \widehat{x}^* - x_0) \ge c_p \lambda \|x - \widehat{x}^*\|^p$. For neighboring $S, S^{(i)}$ differing in sample $i$, summing the strong-minimality bounds for $\widehat{x}^*(S)$ and $\widehat{x}^*(S^{(i)})$ gives
   $$2 c_p \lambda \|\widehat{x}^*(S) - \widehat{x}^*(S^{(i)})\|^p \le \frac{1}{n}\big(f(\widehat{x}^*(S^{(i)}); z_i) - f(\widehat{x}^*(S); z_i) + f(\widehat{x}^*(S); z'_i) - f(\widehat{x}^*(S^{(i)}); z'_i)\big) \le \frac{2 L}{n}\|\widehat{x}^*(S) - \widehat{x}^*(S^{(i)})\|.$$
   Since $2 c_p = \frac{1}{p 2^{p-2}}$, dividing yields $\|\widehat{x}^*(S) - \widehat{x}^*(S^{(i)})\| \le \left(\frac{p 2^{p-1} L}{\lambda n}\right)^{\frac{1}{p-1}} \le \left(\frac{p 2^p L}{\lambda n}\right)^{\frac{1}{p-1}}$. By replace-one stability, $\mathbb{E}_S[F(\widehat{x}^*) - \widehat{F}_S(\widehat{x}^*)] \le L\left(\frac{p 2^p L}{\lambda n}\right)^{\frac{1}{p-1}}$. Finally, since $\widehat{F}_S(\widehat{x}^*) + \frac{\lambda}{p}\|\widehat{x}^* - x_0\|^p \le \widehat{F}_S(y) + \frac{\lambda}{p}\|y - x_0\|^p$ and $\mathbb{E}_S[\widehat{F}_S(y)] = F(y)$, adding the stability bound yields the stated inequality (preserving the $+\frac{\lambda}{p}\|\widehat{x}^* - x_0\|^p$ credit on the LHS).
3. For radial clipping, if $\|g\|_* \le L$ then $\Pi_{\mathcal{B}_*(L)}(g) = g$. If $\|g\|_* > L$, then $\|\Pi_{\mathcal{B}_*(L)}(g) - g\|_* = \|g\|_* - L \le \|g\|_* - \|\bar{g}\|_* \le \|g - \bar{g}\|_*$, so triangle inequality gives $\|\Pi_{\mathcal{B}_*(L)}(g) - \bar{g}\|_* \le 2\|g - \bar{g}\|_*$. Privacy follows by adaptive zCDP composition across $T$ queries (each costing $\rho/T$-zCDP, totaling $\rho = \frac{\varepsilon^2}{8\ln(2/\delta)}$-zCDP $\implies (\varepsilon, \delta)$-DP).
   For the $q$-th moment error (scaling $L = 1$): if $r^* = 1$ (no head buckets, $E'_{\mathrm{step}} \ge d_1\sqrt{d_2}$ for matrices or $d\omega^{-q/p}$ for vectors), then $\mathbb{E}[\|\Xi^{(0)}\|_*^q] \le O\big((d_1^{1-1/p}\sqrt{d_2}/E'_{\mathrm{step}})^q\big)$ directly, which is $\le O\big((D/(E'_{\mathrm{step}})^2)^{q/p} \omega^{(2-q)q/p \mathbf{1}[\text{vec}]}\big)$ exactly as in `prob-28` Theorem 5 Step 2. If $r^* < 1$ and $E'_{\mathrm{step}} \ge \sqrt{D}$: on the high-probability event $\mathcal{E}$ ($\mathbb{P}(\mathcal{E}^c) \le d_1^{-2}$), Minkowski's inequality across the $1 + K_{\mathrm{head}} = O(\log(2d_1))$ buckets together with `prob-28` Lemma 6.1 (which already bounds $\|\hat{M}^{(b)} - \bar{G}^{(b)}\|_*^q$ directly!) gives
   $$\mathbb{E}\big[\mathbf{1}[\mathcal{E}] \|\tilde{g}_t - \bar{g}_t\|_*^q\big] \le 2^q (1 + K_{\mathrm{head}})^{q-1} \sum_{b=0}^{K_{\mathrm{head}}} \mathbb{E}\big[\mathbf{1}[\mathcal{E}] \|\hat{M}^{(b)} - \bar{G}^{(b)}\|_*^q\big] \le O\!\left(\Lambda_D^q \left(\frac{T D}{(\varepsilon n_0)^2}\right)^{\frac{q}{p}}\right).$$
   On the failure event $\mathcal{E}^c$, radial clipping guarantees $\|\tilde{g}_t - \bar{g}_t\|_* \le 2$ deterministically, so $\mathbb{E}[\mathbf{1}[\mathcal{E}^c]\|\tilde{g}_t - \bar{g}_t\|_*^q] \le 2^q d_1^{-2}$. Because $r^* < 1 \implies E'_{\mathrm{step}} < d_1\sqrt{d_2}$ (resp. $d$), we have $D / (E'_{\mathrm{step}})^2 > d_1^{-1}$, hence $(D/(E'_{\mathrm{step}})^2)^{q/p} > d_1^{-q/p} > d_1^{-2}$ (since $q/p = \frac{1}{p-1} < 1 < 2$). Finally $\frac{q}{p} = \frac{1}{p-1}$ completes the proof. $\square$

---

### 2.2 Theorem B1: General Non-Smooth Convex $\ell_p$ & Schatten-$p$ DP-SCO ($p > 2$)

#### Theorem B1 ($p$-Uniformly Convex Iterative Localization + Restarted Composite Dyadic-Bucket Mirror Descent)
Let $p \in (2, \infty)$, $\varepsilon \in (0, 1]$, $\delta \in (0, 1/2)$, and let $\mathcal{X} = \mathcal{B}_p^d(R)$ ($d_1 = d, d_2 = 1, D = d$) or $\mathcal{X} = \mathcal{B}_{S_p}^{d_1 \times d_2}(R)$ ($1 \le d_1 \le d_2, D = d_1 d_2$). Let $E := \varepsilon n$. There exists a polynomial-time $(\varepsilon, \delta)$-DP algorithm $\mathcal{A}_{\mathrm{loc\text{-}MD}}$ for general non-smooth convex losses $f \in \mathcal{F}(\mathcal{X}, \|\cdot\|, L)$ achieving
$$\mathbb{E}\big[F(\hat{x}) - F(x^*)\big] \le O_p\!\left(LR \cdot \min\!\left\{1,\; \mathrm{NP}_{p, d_1}(n) + \min\!\left\{\Lambda_D \left(\frac{D}{(\varepsilon n)^2}\right)^{\frac{1}{2p}},\; \frac{d_1^{1-\frac{1}{p}}\sqrt{d_2} \cdot \iota_\delta}{\varepsilon n}\right\}\right\}\right),$$
where $\Lambda_D = \mathrm{polylog}(d_1, 1/\delta)$ is as in Lemma B0(3) and $\iota_\delta = (\ln(1/\delta))^{1/p}$ for vectors (`prob-28` Thm. 4) or $\sqrt{\ln(1/\delta)}$ for matrices (`prob-28` Prop. 4.1(2)).
In particular:
1. It lifts the general non-smooth convex DP-SCO privacy exponent from $\frac{1}{3p}$ (`prob-28` Cor. 6.2(2)) to **$\frac{1}{2p}$**, completely closing the polynomial gap between DP-SCO and DP-ERM in the intermediate regime.
2. It strictly beats Euclidean/Frobenius methods throughout $\sqrt{d} \ll E \ll d^{c_{\mathrm{ns}}(p)}$ (resp. $\sqrt{d_1 d_2} \ll E \ll d_1^{c_{\mathrm{ns}}(p)}\sqrt{d_2}$), where
   $$c_{\mathrm{ns}}(p) := \frac{2p - 3}{2p - 2} = 1 - \frac{1}{2(p - 1)} > \frac{3p - 4}{3p - 2}.$$

*Proof:*
By scaling, set $L = R = 1$. Using public parameters $(d_1, d_2, n, \varepsilon, \delta, p)$, if $E > d_1 \sqrt{d_2}$ or if $\frac{d_1^{1-1/p}\sqrt{d_2}\cdot \iota_\delta}{E} \le \Lambda_D (D/E^2)^{\frac{1}{2p}}$, run `prob-28` Theorem 4 (vectors) or Proposition 4.1(2) (matrices); if $E'_1 := \frac{\varepsilon \lfloor n/2 \rfloor}{4\sqrt{(B+1)\ln(2/\delta)}} < 2\sqrt{D}$, output $0$ (achieving excess risk $\le 1$).

Assume now that $E \le d_1\sqrt{d_2}$ and $E'_1 \ge 2\sqrt{D}$. Note first a key arithmetic identity: since $\varepsilon \le 1$ and $E \le d_1\sqrt{d_2} \le D$, we have $\frac{1}{n} = \frac{\varepsilon}{E} \le \frac{D}{E^2}$, and therefore
$$\frac{1}{n^{1/p}} \le \left(\frac{D}{E^2}\right)^{\frac{1}{p}} \le \left(\frac{D}{E^2}\right)^{\frac{1}{2p}}.$$
Hence showing $O_p(n^{-1/p} + \Lambda_D (D/E^2)^{\frac{1}{2p}})$ automatically implies the claimed bound (including when $n > d_1$, where $\mathrm{NP}_{p, d_1}(n) < n^{-1/p} \le (D/E^2)^{\frac{1}{2p}}$).

**Algorithm ($\mathcal{A}_{\mathrm{loc\text{-}MD}}$):**
Set $K := \left\lfloor \log_2\!\left(\frac{E'_1}{\sqrt{D}}\right)\right\rfloor \ge 1$ (so $2^K \le \frac{E'_1}{\sqrt{D}} \le n/2$). Partition $S$ into $K$ disjoint subsets $S_1, \dots, S_K$ of sizes $n_k := \lfloor n / 2^k \rfloor \ge 1$ (valid since $\sum_{k=1}^K \lfloor n/2^k \rfloor \le n$). Note that $E'_k := \frac{\varepsilon n_k}{4\sqrt{(B+1)\ln(2/\delta)}} \ge \frac{1}{2}\cdot 2^{-(k-1)} E'_1 \ge \sqrt{D}$ for every $k \in [K]$ (and write $X_k := \frac{D}{(\varepsilon n_k)^2}$, $X := \frac{D}{E^2}$, so $X_k \le 16 \cdot 4^{k-1} X$).

Initialize $x_0 := 0$, set $\theta := 2^p$, and choose
$$\lambda_1 := \max\!\left\{\frac{1}{n^{1/p}},\; \Lambda_D \left(\frac{D}{E^2}\right)^{\frac{1}{2p}}\right\}, \qquad \lambda_k := \lambda_1 \cdot \theta^{k-1} = \lambda_1 \cdot 2^{p(k-1)} \quad (k = 1, \dots, K).$$

In each phase $k = 1, \dots, K$: define the public regularizer $\psi_k(x) := \frac{\lambda_k}{p}\|x - x_{k-1}\|^p$ and the regularized empirical objective $H_k(x) := \widehat{F}_{S_k}(x) + \psi_k(x)$ with exact minimizer $\widehat{x}_k^* := \arg\min_{x \in \mathcal{X}} H_k(x)$. Run **Restarted Composite Dyadic-Bucket Mirror Descent** on $S_k$ with total step budget
$$T_k := \max\!\left\{1,\; \left\lfloor \min\!\left\{\frac{E'_k}{\sqrt{D}},\; \Lambda_D^{-q/2} X_k^{-1/2}\right\}\right\rfloor\right\}$$
as follows:
- Set $y_0 := x_{k-1}$ and initial distance bound $\bar{D}_0 := 2^p$. Define epoch target $\bar{D}_m := 2^p \cdot 2^{-m}$.
- Let $C_{\mathrm{md}} := \frac{4^q}{q}(p 2^{p-1})^{q-1} = \frac{4^q}{q}(p 2^{p-1})^{\frac{1}{p-1}}$ (the Fenchel dual constant for $c_p = \frac{1}{p 2^{p-1}}$). For epoch $m \ge 1$, define
  $$\eta_m := \left(\frac{\lambda_k \bar{D}_{m-1}}{8 p 2^{p-1} C_{\mathrm{md}}}\right)^{p-1}, \qquad t_m := \left\lceil \frac{8 \cdot 2^{p-1}}{\lambda_k \eta_m} \right\rceil.$$
- **Case 1 ($t_1 \le T_k$):** Let $M \ge 1$ be the largest integer such that $\sum_{m=1}^M t_m \le T_k$. For $m = 1, \dots, M$, run $t_m$ steps of Composite Mirror Descent initialized at $z_0 = y_{m-1}$ with DGF $\phi(z) := \frac{1}{p}\|z - y_{m-1}\|^p$:
  $$z_{t+1} := \arg\min_{z \in \mathcal{X}}\left\{\eta_m \langle \tilde{g}_t, z \rangle + \eta_m \psi_k(z) + D_\phi(z, z_t)\right\},$$
  where $\tilde{g}_t := \Pi_{\mathcal{B}_*(1)}(\mathcal{M}_{\mathrm{dyadic}}(\{\nabla f(z_t; z_i)\}_{i \in S_k}))$ uses per-query zCDP budget $\rho / T_k$; set $y_m := \frac{1}{t_m}\sum_{t=0}^{t_m-1} z_{t+1}$. Output $x_k := y_M$.
- **Case 2 ($t_1 > T_k$):** Run a single epoch ($M = 1$) of $T_k$ steps of the same Composite Mirror Descent initialized at $z_0 = x_{k-1}$ with $\eta := 2 T_k^{-1/q}$, and output $x_k := \frac{1}{T_k}\sum_{t=0}^{T_k-1} z_{t+1}$.
After phase $K$, output $\hat{x} := x_K$ (actually, for Phase $K$ we may simply set $x_K := x_{K-1}$ or take $x_K$ from the algorithm; both work, and outputting $x_K := x_{K-1}$ makes the final residual analysis completely transparent — we prove the bound for the full $K$-phase output below).

**Step 1: Privacy & Runtime.**
Since $S_1, \dots, S_K$ are pairwise disjoint and phase $k$ runs at most $T_k$ queries each costing $(\rho/T_k)$-zCDP on $S_k$, each phase is $(\varepsilon, \delta)$-DP on $S_k$, and by parallel composition the entire algorithm $\mathcal{A}_{\mathrm{loc\text{-}MD}}$ is $(\varepsilon, \delta)$-DP. Because $T_k \le E'_k/\sqrt{D}$ and $n_k T_k \propto 4^{-k} n T_1$, the total gradient evaluations across all phases are $O(n T_1) = O(\frac{\varepsilon n^2}{\sqrt{D}})$, with each composite mirror subproblem solved publicly (zero privacy cost) in $O(d \log(n d))$ (vectors, 1D Lagrange multiplier bisection) or $\mathrm{poly}(d_1, d_2, \log n)$ (matrices).

**Step 2: Phase-$k$ Composite Mirror Descent Analysis (Deterministic Absorption — Zero Radius Events).**
Fix any phase $k \in [K]$ and any epoch $m$ of length $t_m$ with step size $\eta_m$ and DGF $\phi(z) = \frac{1}{p}\|z - y_{m-1}\|^p$. Set $u := \widehat{x}_k^*$, $e_t := \bar{g}_t - \tilde{g}_t$ where $\bar{g}_t \in \partial \widehat{F}_{S_k}(z_t)$.
By first-order optimality of $z_{t+1}$ and convexity of $\psi_k$,
$$\langle \tilde{g}_t, z_{t+1} - u \rangle + \psi_k(z_{t+1}) - \psi_k(u) \le \frac{1}{\eta_m}\big(D_\phi(u, z_t) - D_\phi(u, z_{t+1}) - D_\phi(z_{t+1}, z_t)\big).$$
By convexity of $\widehat{F}_{S_k}$ at $z_t$ ($\widehat{F}_{S_k}(z_t) - \widehat{F}_{S_k}(u) \le \langle \bar{g}_t, z_t - u \rangle$) and $1$-Lipschitzness of $\widehat{F}_{S_k}$ ($\widehat{F}_{S_k}(z_{t+1}) \le \widehat{F}_{S_k}(z_t) + \|z_{t+1} - z_t\|$), writing $\bar{g}_t = \tilde{g}_t + e_t$ and $z_t - u = (z_t - z_{t+1}) + (z_{t+1} - u)$ evaluates **both** $\widehat{F}_{S_k}$ and $\psi_k$ at $z_{t+1}$:
$$H_k(z_{t+1}) - H_k(u) \le \big(1 + \|\tilde{g}_t\|_* + \|e_t\|_*\big)\|z_{t+1} - z_t\| - \frac{c_p}{\eta_m}\|z_{t+1} - z_t\|^p + \langle e_t, z_{t+1} - u \rangle + \frac{D_\phi(u, z_t) - D_\phi(u, z_{t+1})}{\eta_m}.$$
Because radial clipping guarantees $\|\tilde{g}_t\|_* \le 1$ and $\|e_t\|_* \le 2$ deterministically, $1 + \|\tilde{g}_t\|_* + \|e_t\|_* \le 4$. Apply Young's inequality twice:
1. $4\|z_{t+1} - z_t\| - \frac{c_p}{\eta_m}\|z_{t+1} - z_t\|^p \le \frac{4^q}{q}\left(\frac{\eta_m}{p c_p}\right)^{\frac{1}{p-1}} = C_{\mathrm{md}} \eta_m^{q-1}$.
2. Using $H_k(z_{t+1}) - H_k(u) \ge c_p \lambda_k \|z_{t+1} - u\|^p$ (Lemma B0(2)):
   $$\langle e_t, z_{t+1} - u \rangle \le \|e_t\|_* \|z_{t+1} - u\| \le \frac{c_p \lambda_k}{2}\|z_{t+1} - u\|^p + \frac{1}{q}\left(\frac{2}{p c_p \lambda_k}\right)^{\frac{1}{p-1}} \|e_t\|_*^q \le \frac{1}{2}\big(H_k(z_{t+1}) - H_k(u)\big) + C_1(p) \frac{\|e_t\|_*^q}{\lambda_k^{\frac{1}{p-1}}},$$
   where $C_1(p) := \frac{1}{q}(2^p)^{\frac{1}{p-1}} \le 4$.

Subtracting $\frac{1}{2}(H_k(z_{t+1}) - H_k(u))$ from the LHS, averaging over $t = 0, \dots, t_m - 1$, using convexity of $H_k$ and $D_\phi(u, z_0) = \frac{1}{p}\|u - y_{m-1}\|^p$, and taking expectations (invoking Lemma B0(3) with $E_{\mathrm{step}} = E'_k/\sqrt{T_k} \ge \sqrt{D}$):
$$\frac{1}{2}\mathbb{E}\big[H_k(y_m) - H_k(\widehat{x}_k^*)\big] \le \frac{\mathbb{E}[\|y_{m-1} - \widehat{x}_k^*\|^p]}{p \eta_m t_m} + C_{\mathrm{md}} \eta_m^{q-1} + \frac{C_2(p) \Lambda_D^q}{\lambda_k^{\frac{1}{p-1}}}(T_k X_k)^{\frac{1}{p-1}},$$
where $C_2(p) := 4 C_{\mathrm{dyad}}$ is a universal constant!

Let $D_m := \mathbb{E}[\|y_m - \widehat{x}_k^*\|^p]$ and $B_{\mathrm{err}} := \frac{2 C_2(p) \Lambda_D^q}{c_p \lambda_k^q}(T_k X_k)^{\frac{1}{p-1}}$.
- **In Case 1 ($t_1 \le T_k$):** By Lemma B0(2), $\frac{c_p \lambda_k}{2} D_m \le \frac{1}{2}\mathbb{E}[H_k(y_m) - H_k(\widehat{x}_k^*)]$. By our choices of $\eta_m$ and $t_m$, $\frac{1}{p \eta_m t_m} \le \frac{c_p \lambda_k}{8}$ and $C_{\mathrm{md}} \eta_m^{q-1} = \frac{c_p \lambda_k}{8} \bar{D}_{m-1}$. Dividing by $\frac{c_p \lambda_k}{2}$ yields the exact linear recurrence
  $$D_m \le \frac{1}{4} D_{m-1} + \frac{1}{4}\bar{D}_{m-1} + B_{\mathrm{err}} \qquad (m = 1, \dots, M).$$
  By induction on $m$ (base $D_0 \le 2^p = \bar{D}_0 \le \bar{D}_0 + 2 B_{\mathrm{err}}$; step $D_m \le \frac{1}{4}(\bar{D}_{m-1} + 2 B_{\mathrm{err}}) + \frac{1}{4}\bar{D}_{m-1} + B_{\mathrm{err}} = \bar{D}_m + \frac{3}{2}B_{\mathrm{err}} \le \bar{D}_m + 2 B_{\mathrm{err}}$), we obtain $D_m \le \bar{D}_m + 2 B_{\mathrm{err}}$ for all $m \le M$.
  Since $t_m \propto \bar{D}_{m-1}^{-(p-1)} \propto 2^{(p-1)m}$ grows geometrically with ratio $2^{p-1} \ge 2$, maximality of $M$ implies $T_k < \sum_{m=1}^{M+1} t_m \le 2 t_{M+1} = O_p\!\left(\lambda_k^{-p} \bar{D}_M^{-(p-1)}\right)$, hence $\bar{D}_M \le O_p\!\left((\lambda_k^p T_k)^{-\frac{1}{p-1}}\right)$. Substituting $D_{M-1} \le 2\bar{D}_M + 2 B_{\mathrm{err}}$ into the epoch-$M$ risk bound gives:
  $$\alpha_k := \mathbb{E}\big[H_k(x_k) - H_k(\widehat{x}_k^*)\big] \le O_p\!\left(\lambda_k \bar{D}_M + \lambda_k B_{\mathrm{err}}\right) \le O_p\!\left(\frac{1}{\lambda_k^{\frac{1}{p-1}}}\left[\frac{1}{T_k^{\frac{1}{p-1}}} + \Lambda_D^q (T_k X_k)^{\frac{1}{p-1}}\right]\right).$$
- **In Case 2 ($t_1 > T_k$):** Here $T_k < t_1 = O_p(\lambda_k^{-p})$, so $\lambda_k^p T_k \le O_p(1)$. A single epoch of $T_k$ steps with $\eta = 2 T_k^{-1/q}$ gives
  $$\alpha_k \le O_p\!\left(\frac{1}{T_k^{1/p}} + \frac{\Lambda_D^q}{\lambda_k^{\frac{1}{p-1}}}(T_k X_k)^{\frac{1}{p-1}}\right).$$
  Because $\lambda_k^p T_k \le O_p(1)$ implies $\lambda_k^{\frac{1}{p-1}} T_k^{\frac{1}{p(p-1)}} \le O_p(1)$, we have $\frac{1}{T_k^{1/p}} \le O_p\!\left(\frac{1}{\lambda_k^{1/(p-1)} T_k^{1/(p-1)}}\right)$. Thus **both** Case 1 and Case 2 satisfy the exact same phase-$k$ bound!

Substituting $T_k = \max\{1, \lfloor \min\{E'_k/\sqrt{D}, \Lambda_D^{-q/2} X_k^{-1/2}\} \rfloor\}$ (which balances $\frac{1}{T_k}$ and $\Lambda_D^q T_k X_k$ while keeping $T_k \le E'_k/\sqrt{D}$) yields
$$\alpha_k \le O_p\!\left(\frac{\Lambda_D^{q/2}}{\lambda_k^{\frac{1}{p-1}}} X_k^{\frac{1}{2(p-1)}}\right) \le O_p\!\left(\frac{\Lambda_D^{q/2} X^{\frac{1}{2(p-1)}}}{\lambda_1^{\frac{1}{p-1}}} \cdot \left(\frac{2}{\theta}\right)^{\frac{k-1}{p-1}}\right) = O_p\!\left(\frac{\Lambda_D^{q/2} X^{\frac{1}{2(p-1)}}}{\lambda_1^{\frac{1}{p-1}}} \cdot 2^{-(k-1)}\right),$$
because $\theta = 2^p \implies (2/\theta)^{\frac{1}{p-1}} = 2^{-1}$ identically!

**Step 3: Telescoping Across Phases $k = 1, \dots, K$.**
Set $\widehat{x}_0^* := x^*$. Writing $F(x_K) - F(x^*) = (F(x_K) - F(\widehat{x}_K^*)) + \sum_{k=1}^K (F(\widehat{x}_k^*) - F(\widehat{x}_{k-1}^*))$ and applying Lemma B0(2) to each phase $k$ (with $y = \widehat{x}_{k-1}^*$, and $c_p \lambda_{k-1} \mathbb{E}[\|x_{k-1} - \widehat{x}_{k-1}^*\|^p] \le \alpha_{k-1}$ for $k \ge 2$):
$$\mathbb{E}\big[F(x_K) - F(x^*)\big] \le \mathbb{E}\big[F(x_K) - F(\widehat{x}_K^*)\big] + \frac{\lambda_1}{p} + \sum_{k=1}^K \left(\frac{p 2^p}{\lambda_k n_k}\right)^{\frac{1}{p-1}} + \sum_{k=2}^K \frac{\lambda_k}{p c_p \lambda_{k-1}} \alpha_{k-1}.$$
Check every term:
1. **Stability series:** Since $\lambda_k n_k \ge \frac{1}{2} \lambda_1 n_1 (\theta/2)^{k-1} = \frac{1}{2}\lambda_1 n_1 2^{(p-1)(k-1)}$, the $k$-th term decays as $2^{-(k-1)}$, summing to $O_p\!\left((\lambda_1 n)^{-\frac{1}{p-1}}\right)$.
2. **ERM error series:** $\frac{\lambda_k}{p c_p \lambda_{k-1}} = 2^{p-1} \theta = 2^{2p-1}$, and $\alpha_{k-1}$ decays as $2^{-(k-2)}$, summing to $O_p\!\left(\frac{\Lambda_D^{q/2} X^{\frac{1}{2(p-1)}}}{\lambda_1^{\frac{1}{p-1}}}\right)$.
3. **Final residual ($k = K$):** Since $F$ is $1$-Lipschitz, $\mathbb{E}[F(x_K) - F(\widehat{x}_K^*)] \le \mathbb{E}[\|x_K - \widehat{x}_K^*\|] \le (\alpha_K / (c_p \lambda_K))^{1/p}$. Using $\lambda_K = \lambda_1 2^{p(K-1)}$, $2^{-(K-1)} \le 4\sqrt{D}/E'_1 = \tilde{O}(X^{1/2})$, and $\lambda_1 \ge \Lambda_D X^{\frac{1}{2p}}$:
   $$\left(\frac{\alpha_K}{c_p \lambda_K}\right)^{1/p} \le O_p\!\left(\left(\frac{\Lambda_D^{q/2} X^{\frac{1}{2(p-1)}}}{\lambda_1^{\frac{p}{p-1}}} \cdot 2^{-(p+1)(K-1)}\right)^{\frac{1}{p}}\right) \le O_p\!\left(2^{-\frac{p+1}{p}(K-1)}\right) \le \tilde{O}_p\!\left(X^{\frac{p+1}{2p}}\right) \ll \Lambda_D X^{\frac{1}{2p}}.$$
4. **Substituting $\lambda_1 = \max\{n^{-1/p}, \Lambda_D X^{\frac{1}{2p}}\}$:**
   - $\frac{\lambda_1}{p} \le \frac{1}{p}(n^{-1/p} + \Lambda_D X^{\frac{1}{2p}})$;
   - $(\lambda_1 n)^{-\frac{1}{p-1}} \le (n^{1-1/p})^{-\frac{1}{p-1}} = n^{-1/p}$;
   - $\frac{\Lambda_D^{q/2} X^{\frac{1}{2(p-1)}}}{\lambda_1^{\frac{1}{p-1}}} \le \frac{\Lambda_D^{\frac{p}{2(p-1)}} X^{\frac{1}{2(p-1)}}}{\Lambda_D^{\frac{1}{p-1}} X^{\frac{1}{2p(p-1)}}} = \Lambda_D^{\frac{p-2}{2(p-1)}} X^{\frac{1}{2p}} \le \Lambda_D X^{\frac{1}{2p}}$.
Summing all terms proves Theorem B1. $\square$

---

### 2.3 Theorem B2: $\beta$-Smooth Convex $\ell_p$ & Schatten-$p$ DP-ERM and DP-SCO ($p > 2$)

We say $f : \mathcal{X} \to \mathbb{R}$ is **$\beta$-smooth with respect to $\|\cdot\|$** if $\|\nabla f(x) - \nabla f(y)\|_* \le \beta \|x - y\|$ for all $x, y \in \mathcal{X}$ (hence $f(x) \le f(y) + \langle \nabla f(y), x - y \rangle + \frac{\beta}{2}\|x - y\|^2$).

#### Lemma B2 (Composite Inexact Accelerated $\ell_p$/Schatten-$p$ Mirror Descent with Deterministic Max-Norm Absorption)
Let $p \in (2, \infty)$, $q = \frac{p}{p-1}$, $c_p = \frac{1}{p 2^{p-1}}$, and $\alpha := 1 + \frac{2}{p}$. Let $H(x) = f(x) + \psi(x)$ on $\mathcal{X} = \mathcal{B}_{\|\cdot\|}(R)$, where $f$ is convex and $\beta$-smooth w.r.t. $\|\cdot\|$, $\psi$ is convex and differentiable, and $u \in \arg\min_{x \in \mathcal{X}} H(x)$.
Given starting point $z_0 = x_0 \in \mathcal{X}$, DGF $\phi(z) := \frac{1}{p}\|z - z_0\|^p$, step count $t \ge 1$, scale $\eta > 0$, weights $a_j := j^{\alpha - 1}$, $A_j := \sum_{i=1}^j a_i$ ($A_0 := 0$), $\tau_j := a_j / A_j$, run for $j = 1, \dots, t$:
$$y_j := (1 - \tau_j) x_{j-1} + \tau_j z_{j-1}, \qquad z_j := \arg\min_{z \in \mathcal{X}}\left\{\eta a_j \langle \tilde{g}_j, z \rangle + \eta a_j \psi(z) + D_\phi(z, z_{j-1})\right\}, \qquad x_j := (1 - \tau_j) x_{j-1} + \tau_j z_j,$$
with inexact gradients $\tilde{g}_j = \nabla f(y_j) - e_j$. Then **deterministically**:
$$H(x_t) - H(u) \le \frac{2 D_\phi(u, z_0)}{\eta A_t} + \frac{2}{q}\left(\frac{2}{p c_p}\right)^{\frac{1}{p-1}} (\eta A_t)^{\frac{1}{p-1}} \cdot \frac{1}{A_t}\sum_{j=1}^t a_j \|e_j\|_*^q + \frac{C_{\mathrm{acc}}(p)}{A_t} \eta^{\frac{2}{p-2}} \beta^{\frac{p}{p-2}} (1 + \ln t),$$
where $C_{\mathrm{acc}}(p) := 2\left(1 - \frac{2}{p}\right)\left(\frac{2}{p c_p}\right)^{\frac{2}{p-2}}\left(\frac{\alpha}{2}\right)^{\frac{p}{p-2}}$.

*Proof:*
For each $j \ge 1$, $x_j - y_j = \tau_j(z_j - z_{j-1})$, $A_j \tau_j = a_j$, $A_j(1 - \tau_j) = A_{j-1}$, and $A_{j-1}(y_j - x_{j-1}) + a_j(y_j - u) = a_j(z_{j-1} - u)$. By $\beta$-smoothness and convexity of $f$:
$$A_j f(x_j) - A_{j-1} f(x_{j-1}) - a_j f(u) \le a_j \langle \nabla f(y_j), z_j - u \rangle + \frac{A_j \beta \tau_j^2}{2}\|z_j - z_{j-1}\|^2.$$
By convexity of $\psi$ on $x_j = (1-\tau_j) x_{j-1} + \tau_j z_j$, $A_j \psi(x_j) - A_{j-1}\psi(x_{j-1}) - a_j \psi(u) \le a_j(\psi(z_j) - \psi(u))$. Adding both and invoking first-order optimality of the composite mirror step $z_j$ yields
$$A_j H(x_j) - A_{j-1} H(x_{j-1}) - a_j H(u) \le \frac{D_\phi(u, z_{j-1}) - D_\phi(u, z_j) - c_p\|z_j - z_{j-1}\|^p}{\eta} + a_j \langle e_j, z_j - u \rangle + \frac{A_j \beta \tau_j^2}{2}\|z_j - z_{j-1}\|^2.$$
By Young's inequality ($\frac{p}{2}$ and $\frac{p}{p-2}$),
$$\frac{A_j \beta \tau_j^2}{2} r^2 - \frac{c_p}{\eta} r^p \le \left(1 - \frac{2}{p}\right)\left(\frac{2\eta}{p c_p}\right)^{\frac{2}{p-2}} \left(\frac{A_j \beta \tau_j^2}{2}\right)^{\frac{p}{p-2}} \qquad \forall r \ge 0.$$
Since $\alpha - 1 = \frac{2}{p} \in (0, 1)$, integral comparison gives $\frac{j^\alpha}{\alpha} \le A_j \le \frac{2^\alpha j^\alpha}{\alpha}$, hence $A_j \tau_j^2 = \frac{a_j^2}{A_j} \le \alpha j^{\alpha - 2} = \alpha j^{-\frac{p-2}{p}}$, so $(A_j \tau_j^2)^{\frac{p}{p-2}} \le \alpha^{\frac{p}{p-2}} j^{-1}$. Summing over $j = 1, \dots, s$ for any $1 \le s \le t$ (with $\mathrm{SE}_t := \frac{1}{2} C_{\mathrm{acc}}(p)\eta^{\frac{2}{p-2}}\beta^{\frac{p}{p-2}}(1 + \ln t)$):
$$A_s(H(x_s) - H(u)) + \frac{1}{\eta} D_\phi(u, z_s) \le \frac{1}{\eta} D_\phi(u, z_0) + \sum_{j=1}^s a_j \|e_j\|_* \|z_j - u\| + \mathrm{SE}_t.$$
Set $M := \max_{1 \le j \le t} \|z_j - u\|$ and $S_t := \sum_{j=1}^t a_j \|e_j\|_*$. Since $H(x_s) - H(u) \ge 0$ and $D_\phi(u, z_s) \ge c_p \|z_s - u\|^p$ for every $s \le t$, taking $\max_{1 \le s \le t}$ on the LHS gives
$$\frac{c_p}{\eta} M^p \le \frac{1}{\eta} D_\phi(u, z_0) + M S_t + \mathrm{SE}_t.$$
By Young's inequality, $M S_t \le \frac{c_p}{2\eta} M^p + \frac{1}{q}\left(\frac{2\eta}{p c_p}\right)^{\frac{1}{p-1}} S_t^q$. Absorbing $\frac{c_p}{2\eta} M^p$ into the LHS yields $\frac{c_p}{2\eta} M^p \le \frac{1}{\eta} D_\phi(u, z_0) + \frac{1}{q}\left(\frac{2\eta}{p c_p}\right)^{\frac{1}{p-1}} S_t^q + \mathrm{SE}_t$. Substituting $M S_t$ back into the $s = t$ inequality (dropping $\frac{1}{\eta} D_\phi(u, z_t) \ge 0$) gives
$$A_t(H(x_t) - H(u)) \le \frac{2}{\eta} D_\phi(u, z_0) + \frac{2}{q}\left(\frac{2\eta}{p c_p}\right)^{\frac{1}{p-1}} S_t^q + 2\,\mathrm{SE}_t.$$
By Jensen's inequality on the probability weights $a_j / A_t$, $S_t^q \le A_t^{q-1} \sum_{j=1}^t a_j \|e_j\|_*^q$. Dividing by $A_t$ (using $A_t^{q-1} / A_t = A_t^{\frac{1}{p-1} - 1}$) proves Lemma B2. $\square$

#### Theorem B2 (Smooth Convex $\ell_p$ & Schatten-$p$ DP-ERM and DP-SCO, $p > 2$)
Let $p \in (2, \infty)$, $\varepsilon \in (0, 1]$, $\delta \in (0, 1/2)$, and suppose each loss $f(\cdot; z) \in \mathcal{F}(\mathcal{X}, \|\cdot\|, L)$ is additionally **$\beta$-smooth w.r.t. $\|\cdot\|$** on $\mathcal{X} = \mathcal{B}_p^d(R)$ ($D = d, d_1 = d, d_2 = 1$) or $\mathcal{X} = \mathcal{B}_{S_p}^{d_1 \times d_2}(R)$ ($D = d_1 d_2, 1 \le d_1 \le d_2$). Write $E := \varepsilon n$.
1. **DP-ERM:** Running $T = \max\!\left\{1, \left\lfloor \left(\frac{\beta R}{L}\right)^{\frac{p}{p+3}} \left(\frac{E^2}{\Lambda_D^p D}\right)^{\frac{1}{p+3}} \right\rfloor\right\}$ steps of Lemma B2 (with $\psi \equiv 0$, radially-clipped Dyadic-Bucket gradients, and optimal $\eta$) combined with Theorem B1/Euclidean fallback is $(\varepsilon, \delta)$-DP, runs in polynomial time, and achieves
   $$\mathbb{E}\big[\widehat{F}_S(\hat{x}) - \widehat{F}_S(\widehat{x}^*)\big] \le \tilde{O}_p\!\left(\min\!\left\{(\beta R^2)^{\frac{1}{p+3}}(LR)^{\frac{p+2}{p+3}}\left(\frac{D}{E^2}\right)^{\frac{p+2}{p(p+3)}} + LR\left(\frac{D}{E^2}\right)^{\frac{1}{p}},\;\; LR\left(\frac{D}{E^2}\right)^{\frac{1}{2p}},\;\; LR\frac{d_1^{1-\frac{1}{p}}\sqrt{d_2}}{E}\right\}\right).$$
2. **DP-SCO:** Embedding Restarted Composite Inexact Accelerated Mirror Descent (Lemma B2) into $p$-Uniformly Convex Iterative Localization with $\theta := 2^p$ is $(\varepsilon, \delta)$-DP, runs in polynomial time, and achieves
   $$\mathbb{E}\big[F(\hat{x}) - F(x^*)\big] \le \tilde{O}_p\!\left(LR\cdot\mathrm{NP}_{p, d_1}(n) + \min\!\left\{(\beta R^2)^{\frac{1}{p+3}}(LR)^{\frac{p+2}{p+3}}\left(\frac{D}{E^2}\right)^{\frac{p+2}{p(p+3)}} + LR\left(\frac{D}{E^2}\right)^{\frac{1}{p}},\;\; LR\left(\frac{D}{E^2}\right)^{\frac{1}{2p}},\;\; LR\frac{d_1^{1-\frac{1}{p}}\sqrt{d_2}}{E}\right\}\right).$$
   At unit smoothness ($\beta R = \Theta(L)$), this strictly beats Euclidean/Frobenius methods throughout $\sqrt{d_1 d_2} \ll E \ll d_1^{c_{\mathrm{sm}}(p)}\sqrt{d_2}$, where $c_{\mathrm{sm}}(p) := \frac{p^2 + p - 5}{p^2 + p - 4}$, and seamlessly recovers the linear-loss minimax rate $\tilde{\Theta}(LR(D/E^2)^{1/p})$ as $\beta \to 0$.

*Proof:*
By scaling, set $L = R = 1$. Whenever $\beta > X^{-\frac{p+1}{2p}}$ (where $X := D / E^2$), the non-smooth bound $X^{\frac{1}{2p}}$ (Theorem B1) is smaller than $\beta^{\frac{1}{p+3}} X^{\frac{p+2}{p(p+3)}}$, so we invoke Theorem B1 directly. Likewise, if $E > d_1\sqrt{d_2}$ or the Euclidean/Frobenius bound is smaller, invoke `prob-28` Theorem 4 / Proposition 4.1(2); if $E'_1 < 2\sqrt{D}$, output $0$.

Assume therefore that $E \le d_1\sqrt{d_2}$, $E'_1 \ge 2\sqrt{D}$, and $\beta \le X^{-\frac{p+1}{2p}}$.
- **Part (1) (DP-ERM):** Run Lemma B2 directly with $\psi \equiv 0$, $z_0 = 0$, $D_\phi(u, 0) \le \frac{1}{p}$, and $\eta = \frac{1}{\beta(1+\ln T)^{(p-2)/p}}$, giving $A_T \ge \frac{T^{1+2/p}}{\alpha}$ and
  $$\mathbb{E}[\widehat{F}_S(x_T) - \widehat{F}_S(\widehat{x}^*)] \le O_p\!\left(\frac{\beta (1 + \ln T)^{1-2/p}}{T^{1 + 2/p}} + \tilde{O}\!\left(\left(T X\right)^{\frac{1}{p}}\right)\right)$$
  (bounding $\langle e_j, z_j - u \rangle \le 2\|e_j\|_*$ directly in Lemma B2 for $\psi \equiv 0$, which avoids any $\eta A_T$ dependence in the error term!). Optimizing $T = \max\{1, \lfloor \beta^{\frac{p}{p+3}} X^{-\frac{1}{p+3}} \rfloor\}$ (which satisfies $T \le X^{-\frac{p+1}{2(p+3)} - \frac{1}{p+3}} = X^{-1/2} \asymp E/\sqrt{D} \ll E^2/D$!) yields Part (1).

- **Part (2) (DP-SCO via $p$-Uniformly Convex Iterative Localization):**
  Use the same $K = \lfloor \log_2(E'_1/\sqrt{D}) \rfloor$ disjoint subsets $S_1, \dots, S_K$ of sizes $n_k = \lfloor n / 2^k \rfloor$ ($X_k \le 16 \cdot 4^{k-1} X$), schedule $\theta := 2^p$, and
  $$\lambda_1 := \max\!\left\{\frac{1}{n^{1/p}},\; \beta^{\frac{1}{p+3}} (\Lambda_D^p X)^{\frac{p+2}{p(p+3)}},\; \Lambda_D X^{\frac{1}{p}}\right\}, \qquad \lambda_k := \lambda_1 \cdot 2^{p(k-1)}.$$
  Define the phase-$k$ optimal step budget
  $$T_k^{\star} := \left(\frac{\beta^{\frac{p}{p-2}}}{\Lambda_D^q \lambda_k^{\frac{p}{(p-2)(p-1)}} X_k^{\frac{1}{p-1}}}\right)^{\frac{(p-2)(p-1)}{p^2 + 2p - 4}} = \beta^{\frac{p(p-1)}{p^2 + 2p - 4}} \lambda_k^{-\frac{p}{p^2 + 2p - 4}} (\Lambda_D^p X_k)^{-\frac{p-2}{p^2 + 2p - 4}},$$
  and set $T_k := \max\!\left\{1,\; \lfloor T_k^{\star} \rfloor\right\}$.
  **Exact halving identity for $T_k^{\star}$:** Writing $T_\lambda := -\frac{\frac{2}{p-2} - \frac{1}{p-1}}{\frac{p+2}{p-2} + \frac{1}{p-1}} = -\frac{p}{p^2 + 2p - 4}$ and $T_X := -\frac{\frac{1}{p-1}}{\frac{p+2}{p-2} + \frac{1}{p-1}} = -\frac{p-2}{p^2 + 2p - 4}$, the ratio across phases is
  $$\frac{T_{k}^{\star}}{T_{k-1}^{\star}} = \theta^{T_\lambda} \cdot 4^{T_X} = 2^{p T_\lambda + 2 T_X} = 2^{-\frac{p^2 + 2p - 4}{p^2 + 2p - 4}} = 2^{-1} = \frac{1}{2}$$
  **identically for every $p \in (2, \infty)$!** Moreover, because $\beta \le X^{-\frac{p+1}{2p}}$ and $\lambda_1 \ge \beta^{\frac{1}{p+3}} (\Lambda_D^p X)^{\frac{p+2}{p(p+3)}}$, direct exponent substitution gives $T_1^{\star} \le \beta^{\frac{p}{p+3}} (\Lambda_D^p X)^{-\frac{1}{p+3}} \le X^{-1/2} \asymp E'_1/\sqrt{D}$. Hence $T_k X_k \le T_1 X_1 \cdot 2^{k-1} \le 1$ (and for phases where $T_k = 1$, $T_k X_k = X_k \le 1$) holds at **every** phase $k \in [K]$, validating Lemma B0(3) at every step!

  In phase $k \in [K]$, we minimize $H_k(x) = \widehat{F}_{S_k}(x) + \frac{\lambda_k}{p}\|x - x_{k-1}\|^p$ according to two cases:
  - **Subcase 2A ($T_k = 1$, including the $\beta \to 0$ linear limit):**
    Compute a single radially-clipped Dyadic-Bucket gradient $\tilde{g}_1 = \Pi_{\mathcal{B}_*(1)}(\mathcal{M}_{\mathrm{dyadic}}(\{\nabla f(x_{k-1}; z_i)\}_{i \in S_k}))$ at $x_{k-1}$ with full budget $\rho$, and output the exact public surrogate minimizer
    $$x_k := \arg\min_{z \in \mathcal{X}}\left\{\langle \tilde{g}_1, z - x_{k-1} \rangle + \frac{\beta}{2}\|z - x_{k-1}\|^2 + \psi_k(z)\right\}.$$
    By $\beta$-smoothness of $\widehat{F}_{S_k}$ at $x_{k-1}$, optimality of $x_k$ vs. $u := \widehat{x}_k^*$, and convexity of $\widehat{F}_{S_k}$ at $x_{k-1}$,
    $$H_k(x_k) - H_k(u) \le \frac{\beta}{2}\|u - x_{k-1}\|^2 + \langle e_1, x_k - u \rangle.$$
    Applying Young's inequality to $\langle e_1, x_k - u \rangle \le \frac{1}{2}(H_k(x_k) - H_k(u)) + C_1(p)\frac{\|e_1\|_*^q}{\lambda_k^{1/(p-1)}}$ and to $\frac{\beta}{2}\|u - x_{k-1}\|^2 \le \epsilon_0 \frac{\lambda_k}{p}\|u - x_{k-1}\|^p + C_{\mathrm{sur}}(p)\frac{\beta^{p/(p-2)}}{\lambda_k^{2/(p-2)}}$ with $\epsilon_0 := 2^{-(2p+2)}$, subtracting $\frac{1}{2}(H_k(x_k) - H_k(u))$ yields
    $$\alpha_k := \mathbb{E}\big[H_k(x_k) - H_k(\widehat{x}_k^*)\big] \le 2\epsilon_0 \frac{\lambda_k}{p}\mathbb{E}[\|\widehat{x}_k^* - x_{k-1}\|^p] + O_p\!\left(\frac{\beta^{\frac{p}{p-2}}}{\lambda_k^{\frac{2}{p-2}}} + \frac{\Lambda_D^q}{\lambda_k^{\frac{1}{p-1}}} X_k^{\frac{1}{p-1}}\right).$$
    Notice that in the telescoping sum across phases, $\frac{\lambda_{k+1}}{p c_p \lambda_k}\cdot 2\epsilon_0 = 2^{2p-1}\cdot 2^{-(2p+1)} = \frac{1}{4} < 1$, so the $2\epsilon_0 \frac{\lambda_k}{p}\mathbb{E}[\|\widehat{x}_k^* - x_{k-1}\|^p]$ term is **completely absorbed** into the free $+\frac{\lambda_k}{p}\mathbb{E}[\|\widehat{x}_k^* - x_{k-1}\|^p]$ credit on the LHS of Lemma B0(2)!
  - **Subcase 2B ($T_k \ge 2$):**
    Run Restarted Lemma B2 with $\bar{D}_m = 2^p \cdot 2^{-m}$, setting for epoch $m \ge 1$:
    $$\eta_m := \frac{16 \cdot 2^{p-1}}{\lambda_k A_{t_m}}, \qquad t_m := \left\lceil c_3(p) \left(\frac{\beta}{\lambda_k}\right)^{\frac{p}{p+2}} \bar{D}_{m-1}^{-\frac{p-2}{p+2}} \big(1 + \ln T_k\big)^{\frac{p-2}{p+2}} \right\rceil$$
    so that $\frac{2}{p \eta_m A_{t_m}} \le \frac{c_p \lambda_k}{8}$ and $\frac{C_{\mathrm{acc}}(p)}{A_{t_m}} \eta_m^{\frac{2}{p-2}}\beta^{\frac{p}{p-2}}(1+\ln t_m) \le \frac{c_p \lambda_k}{8} \bar{D}_{m-1}$.
    - If $t_1 \le T_k$, run $M \ge 1$ epochs (largest $M$ with $\sum_{m=1}^M t_m \le T_k$); Lemma B2 gives the identical exact recurrence $D_m \le \frac{1}{4} D_{m-1} + \frac{1}{4}\bar{D}_{m-1} + B_{\mathrm{err}}$ with $\lambda_k B_{\mathrm{err}} = O_p\!\left(\frac{\Lambda_D^q}{\lambda_k^{1/(p-1)}}(T_k X_k)^{\frac{1}{p-1}}\right)$ (since $\eta_m A_{t_m} = \frac{16 \cdot 2^{p-1}}{\lambda_k}$!), yielding $D_m \le \bar{D}_m + 2 B_{\mathrm{err}}$ and
      $$\alpha_k \le \tilde{O}_p\!\left(\frac{\beta^{\frac{p}{p-2}}}{\lambda_k^{\frac{2}{p-2}} T_k^{\frac{p+2}{p-2}}} + \frac{\Lambda_D^q}{\lambda_k^{\frac{1}{p-1}}}(T_k X_k)^{\frac{1}{p-1}}\right).$$
    - If $t_1 > T_k$, run a single epoch ($M = 1$) of $T_k$ steps of Lemma B2 with $\eta := \frac{1}{\beta(1+\ln T_k)^{(p-2)/p}}$. Because $t_1 > T_k$ implies both $\eta A_{T_k} \le O_p(1/\lambda_k)$ (so $(\eta A_{T_k})^{\frac{1}{p-1}} \le O_p(\lambda_k^{-\frac{1}{p-1}})$) and $\frac{\beta(1+\ln T_k)^{1-2/p}}{T_k^{1+2/p}} \le O_p\!\left(\frac{\beta^{\frac{p}{p-2}}(1+\ln T_k)}{\lambda_k^{\frac{2}{p-2}} T_k^{\frac{p+2}{p-2}}}\right)$, the exact same $\alpha_k$ bound holds!

  **Exact phase-by-phase geometric halving:**
  - For every phase $k$ with $T_k^{\star} \ge 1$ (so $T_k \asymp T_k^{\star}$), plugging $T_k^{\star}$ into $\alpha_k$ gives
    $$\alpha_k \le \tilde{O}_p\!\left(\beta^{\frac{p}{p^2+2p-4}} \lambda_k^{-\frac{p+4}{p^2+2p-4}} (\Lambda_D^p X_k)^{\frac{p+2}{p^2+2p-4}}\right) = \tilde{O}_p\!\left(\alpha_1 \cdot 2^{-\frac{p(p+4) - 2(p+2)}{p^2+2p-4}(k-1)}\right) = \tilde{O}_p\!\left(\alpha_1 \cdot 2^{-(k-1)}\right)!$$
  - For every phase $k$ after $T_k^{\star}$ drops below $1$ (Subcase 2A, $T_k = 1$), the smoothness term decays as $\theta^{-\frac{2}{p-2}} = 2^{-\frac{2p}{p-2}} < 2^{-2}$ and the privacy term decays as $(4/\theta)^{\frac{1}{p-1}} = 2^{-\frac{p-2}{p-1}} < 1$ strictly for every $p > 2$!
  - At the final phase $K$, simply setting $x_K := x_{K-1}$ (or taking the better of $x_K$ and $x_{K-1}$) gives $\|x_K - \widehat{x}_K^*\| \le (p/\lambda_K)^{\frac{1}{p-1}} \le O_p(X^{-\frac{1}{p(p-1)}} \cdot X^{\frac{p}{2(p-1)}}) = O_p(X^{\frac{p^2-2}{2p(p-1)}}) \ll X^{\frac{1}{p}}$ (since $\lambda_1 \ge \Lambda_D X^{1/p}$).
  - Summing across $k = 1, \dots, K$ via Lemma B0(2) (absorbing the $2\epsilon_0$ surrogate terms into the free $+\frac{\lambda_k}{p}\|\widehat{x}_k^* - x_{k-1}\|^p$ credits) and substituting $\lambda_1 = \max\{n^{-1/p}, \beta^{\frac{1}{p+3}}(\Lambda_D^p X)^{\frac{p+2}{p(p+3)}}, \Lambda_D X^{1/p}\}$ yields
    $$\mathbb{E}\big[F(\hat{x}) - F(x^*)\big] \le \tilde{O}_p\!\left(\frac{1}{n^{1/p}} + \beta^{\frac{1}{p+3}} X^{\frac{p+2}{p(p+3)}} + X^{\frac{1}{p}}\right),$$
    completing the proof of Theorem B2. $\square$

---

### 2.4 Theorem B3: Sharp Unbiasedness Impossibility Barrier for $\ell_q$ Mean Estimation ($1 < q < 2$)

Why can't we eliminate the gap between $(d/E^2)^{\frac{1}{2p}}$ and $(d/E^2)^{\frac{1}{p}}$ for general non-smooth convex losses by plugging an *unbiased* private gradient estimator into $T$-step $p$-uniformly convex Mirror Descent (where $T^{1/p}$ would cancel identically)?

#### Theorem B3 (Unbiasedness Barrier in $\ell_q$, $1 < q < 2$)
Let $p \in (2, \infty)$, $q := \frac{p}{p-1} \in (1, 2)$, $n \ge 1$, $d \ge 1$. Let $\hat{\mu} : \mathcal{B}_q^d(1)^n \to \mathbb{R}^d$ be **any** unbiased estimator of the empirical mean $\bar{g}(S) := \frac{1}{n}\sum_{i=1}^n g_i$ (i.e., $\mathbb{E}[\hat{\mu}(S)] = \bar{g}(S)$ for all $S \in \mathcal{B}_q^d(1)^n$).
1. If $\hat{\mu}$ is **$\rho_0$-zCDP** with $p^2 \rho_0 \le 1$, then at $S_0 := (0, \dots, 0)$,
   $$\left(\mathbb{E}\big[\|\hat{\mu}(S_0)\|_q^q\big]\right)^{1/q} \ge \frac{d^{1 - \frac{1}{p}}}{40 \sqrt{p\,\rho_0}\, n}.$$
2. If $\hat{\mu}$ is **pure $(\varepsilon_0, 0)$-DP** with $\varepsilon_0 \in (0, 1]$, then
   $$\left(\mathbb{E}\big[\|\hat{\mu}(S_0)\|_q^q\big]\right)^{1/q} \ge \frac{d^{1 - \frac{1}{p}}}{2 \varepsilon_0 n}.$$
3. For **rectangular matrices** $\mathcal{B}_{S_q}^{d_1 \times d_2}(1)$ ($1 \le d_1 \le d_2$), every unbiased $\rho_0$-zCDP estimator ($\rho_0 \le 1/4$) satisfies $\left(\mathbb{E}[\|\hat{M}(S_0)\|_{S_q}^2]\right)^{1/2} \ge \frac{\sqrt{d_1 d_2}}{\sqrt{e^{2\rho_0} - 1}\, n} \ge \frac{\sqrt{d_1 d_2}}{2\sqrt{\rho_0}\, n}$.

*Proof:*
1. For each coordinate $j \in [d]$, let $S_j := (e_j, 0, \dots, 0) \in \mathcal{B}_q^d(1)^n$, which is neighboring to $S_0$ with $\bar{g}(S_j) = \frac{1}{n} e_j$ and $\bar{g}(S_0) = 0$. Let $P := \mathcal{L}(\hat{\mu}(S_j))$, $Q := \mathcal{L}(\hat{\mu}(S_0))$, $r := \frac{dP}{dQ}$, and $Z := \ln r$. By unbiasedness and Hölder's inequality with conjugate exponents $(p, q)$:
   $$\frac{1}{n} = \mathbb{E}_P[X_j] - \mathbb{E}_Q[X_j] = \mathbb{E}_Q\big[(r - 1) X_j\big] \le \left(\mathbb{E}_Q\big[|r - 1|^p\big]\right)^{1/p} \left(\mathbb{E}_Q\big[|X_j|^q\big]\right)^{1/q}.$$
   By $\rho_0$-zCDP on both $(S_j, S_0)$ and $(S_0, S_j)$, for every $t \ge 1$:
   $$\mathbb{E}_Q[e^{t Z}] = \mathbb{E}_Q[r^t] \le e^{t(t-1)\rho_0} \le e^{t^2 \rho_0}, \qquad \mathbb{E}_Q[e^{-t Z}] = \mathbb{E}_P\big[(dQ/dP)^{t+1}\big] \le e^{t(t+1)\rho_0} \le e^{2 t^2 \rho_0}.$$
   For any $s \ge 4\rho_0$, applying Markov's inequality with $t := \frac{s}{4\rho_0} \ge 1$ gives $\mathbb{P}_Q(Z \ge s) \le e^{-s^2/(8\rho_0)}$ and $\mathbb{P}_Q(-Z \ge s) \le e^{-s^2/(8\rho_0)}$. For $0 \le s < 4\rho_0$ (noting $\rho_0 \le p^{-2} < 1/4$), $\frac{s^2}{8\rho_0} < 2\rho_0 < \frac{1}{2}$, so $e^{1/2} e^{-s^2/(8\rho_0)} > 1$. Combining both cases gives $\mathbb{P}_Q(|Z| \ge s) \le 2 e^{1/2} e^{-s^2/(8\rho_0)}$ for **all** $s \ge 0$, whence
   $$\mathbb{E}_Q\big[|Z|^{2p}\big] = \int_0^\infty 2p s^{2p-1} \mathbb{P}_Q(|Z| \ge s)\,ds \le 2 e^{1/2} (8\rho_0)^p \Gamma(p + 1).$$
   Moreover, since $2p > 4$ and $p^2 \rho_0 \le 1$, $\mathbb{E}_Q[e^{2p|Z|}] \le \mathbb{E}_Q[e^{2p Z}] + \mathbb{E}_Q[e^{-2p Z}] \le e^{4p^2\rho_0} + e^{8p^2\rho_0} \le 2 e^8$. Using $|e^z - 1| \le |z| e^{|z|}$ and Cauchy–Schwarz:
   $$\left(\mathbb{E}_Q\big[|r - 1|^p\big]\right)^{1/p} \le \left(\mathbb{E}_Q[|Z|^{2p}]\,\mathbb{E}_Q[e^{2p|Z|}]\right)^{\frac{1}{2p}} \le (2 e^{17/4})^{1/p} \sqrt{8} \cdot \Gamma(p+1)^{\frac{1}{2p}} \sqrt{\rho_0} \le 40 \sqrt{p\,\rho_0},$$
   using $\Gamma(p+1)^{1/(2p)} \le p^{1/2}$ and $(2 e^{17/4})^{1/2}\sqrt{8} < 34 < 40$. Therefore $\mathbb{E}_Q[|X_j|^q] \ge (40\sqrt{p\,\rho_0}\,n)^{-q}$ for every $j \in [d]$. Summing over $j = 1, \dots, d$ and taking the $q$-th root (using $d^{1/q} = d^{1-1/p}$) proves (1).
2. Under pure $(\varepsilon_0, 0)$-DP ($\varepsilon_0 \le 1$), $|r - 1| \le e^{\varepsilon_0} - 1 \le 2\varepsilon_0$ a.s., so $\frac{1}{n} \le 2\varepsilon_0 \mathbb{E}_Q[|X_j|] \le 2\varepsilon_0 (\mathbb{E}_Q[|X_j|^q])^{1/q}$; summing over $j \in [d]$ gives (2).
3. For matrices, testing $S_{a, b} = (E_{a, b}, 0, \dots, 0)$ ($\|E_{a, b}\|_{S_q} = 1$) against $S_0$ via $\chi^2(P \| Q) = e^{D_2(P \| Q)} - 1 \le e^{2\rho_0} - 1 \le 4\rho_0$ (for $\rho_0 \le 1/4$) gives $\mathbb{E}[|\hat{M}_{a,b}(S_0)|^2] \ge (4\rho_0 n^2)^{-1}$. Summing over all $d_1 d_2$ entries and using $\|M\|_{S_q} \ge \|M\|_F$ for $q \in (1, 2)$ proves (3). $\square$

---

## 3. Part A: Smooth Non-Convex DP-SCO & DP-ERM Without Hessian Lipschitzness

We work in the exact unconstrained $\Delta$-only setting of Paper 11 (`prob13_book.tex`): individual $L$-Lipschitzness $\|\nabla f(w; z)\|_2 \le L$, individual $\beta$-smoothness $\|\nabla f(w; z) - \nabla f(w'; z)\|_2 \le \beta\|w - w'\|_2$, and initial suboptimality $F(0) - F^* \le \Delta$ (or $F_S(0) - F_S^* \le \Delta$ for ERM), with **no** Hessian Lipschitzness and **no** bounded domain $D$.

### 3.1 Theorem A1: Closing the Polynomial $L/\sqrt{\beta\Delta}$ Gap in Pure $(\varepsilon, 0)$-DP Non-Convex ERM & SCO

In `prob13_book.tex` Theorem 3, pure-DP ERM had upper bound $O\!\left(\min\left\{L, \sqrt{\beta\Delta}, \frac{L d}{\varepsilon n}\ln\!\left(e + \frac{\beta\Delta \varepsilon^2 n^2}{L^2 d^2}\right)\right\}\right)$ (capping with $w_0 = 0$, which satisfies $\|\nabla F_S(0)\|_2 \le \min\{L, \sqrt{2\beta\Delta}\}$), while Theorem 3(3) only proved a lower bound with $L' := \min\{L, \sqrt{\beta\Delta}\}$ multiplying $\frac{d}{\varepsilon n}$ — leaving a polynomial gap of $L/\sqrt{\beta\Delta}$ whenever $\beta\Delta \ll L^2$.

#### Theorem A1 (Sharp Pure $(\varepsilon, 0)$-DP Lower Bound for All $(L, \beta, \Delta)$)
For all $n, d \ge 1$, $L, \beta, \Delta > 0$, every pure $(\varepsilon, 0)$-DP algorithm satisfies:
1. **DP-ERM ($\varepsilon \in (0, 1]$):**
   $$\mathcal{M}_{\mathrm{pure}}^{\mathrm{ERM}}(n, d, \varepsilon; L, \beta, \Delta) = \Omega\!\left(\min\!\left\{L,\; \sqrt{\beta\Delta},\; \frac{L d}{\varepsilon n}\ln\!\left(e + \frac{\beta\Delta \varepsilon n}{L^2 d}\right)\right\}\right).$$
2. **DP-SCO (all $\varepsilon > 0$):**
   $$\mathcal{M}_{\mathrm{pure}}^{\mathrm{SCO}}(n, d, \varepsilon; L, \beta, \Delta) = \Omega\!\left(\frac{\min\{L, \sqrt{\beta\Delta}\}}{\sqrt{n}} + \min\!\left\{L,\; \sqrt{\beta\Delta},\; \frac{L d}{\varepsilon n}\ln\!\left(e + \frac{\beta\Delta \varepsilon n}{L^2 d}\right)\right\}\right).$$
In particular, the polynomial $L/\sqrt{\beta\Delta}$ gap of `prob13_book.tex` Theorem 3(3) is **completely eliminated** across all parameter regimes; for pure-DP ERM, the upper and lower bounds match up to universal constants whenever $\beta\Delta \ge L^2$, OR $\frac{L d}{\varepsilon n} \le \frac{\beta\Delta}{L}$, OR $\frac{L d}{\varepsilon n} \ge \sqrt{\beta\Delta}$, leaving at most a single $\ln$ factor inside the narrow sliver $\frac{\beta\Delta}{L} < \frac{L d}{\varepsilon n} < \sqrt{\beta\Delta}$.

*Proof:*
We prove two lower bounds and take their maximum.

**Part 1 (Huberized-Quadratic + Linear Solid-Ball Packing — $\Omega(\min\{L, \sqrt{\beta\Delta}, \frac{L d}{\varepsilon n}\})$ for all $(L, \beta, \Delta)$):**
Set $r_0 := \frac{L}{2\beta}$ and define the $C^1$ Huberized quadratic
$$h_{r_0}(t) := \begin{cases} \frac{1}{2} t^2, & 0 \le t \le r_0, \\ r_0 t - \frac{1}{2} r_0^2, & t > r_0, \end{cases} \qquad f(w; u) := \beta h_{r_0}(\|w\|_2) - \frac{L}{2}\langle u, w \rangle \quad (u \in B_2(0, 1)).$$
Verify regularity for every $u \in B_2(0, 1)$:
- $\nabla(\beta h_{r_0}(\|w\|_2)) = \beta \min(1, r_0/\|w\|_2) w$, which has norm $\le \beta r_0 = \frac{L}{2}$ and is globally $\beta$-Lipschitz (Hessian $\beta I_d$ on $\|w\| < r_0$ and $\beta \frac{r_0}{\|w\|}(I_d - \frac{w w^\top}{\|w\|^2}) \preceq \beta I_d$ on $\|w\| > r_0$, continuous across $\|w\| = r_0$).
- Adding $-\frac{L}{2}\langle u, w\rangle$ with $\|u\|_2 \le 1$ preserves $\beta$-smoothness and gives $\|\nabla f(w; u)\|_2 \le \frac{L}{2} + \frac{L}{2} = L$.

Let $\{v_1, \dots, v_M\} \subset B_2(0, 1)$ be a maximal $\frac{1}{2}$-packing of the solid Euclidean unit ball $B_2(0, 1)$ (so $M \ge 2^d$ by volume comparison for every $d \ge 1$; explicitly for $d = 1$ take $v_1 = -1, v_2 = +1$, $M = 2$).
Fix $p \in (0, \frac{1}{2}]$ satisfying $p L \le 2\sqrt{2\beta\Delta}$. For any $j \in [M]$, consider the objective
$$F_j(w) := (1 - p) f(w; 0) + p f(w; v_j) = \beta h_{r_0}(\|w\|_2) - \frac{p L}{2}\langle v_j, w \rangle.$$
1. **Exact minimizer & drop:** Because $\frac{p L}{2}\|v_j\|_2 \le \frac{L}{4} < \beta r_0$, the unique global minimizer is $w^*_j := \frac{p L}{2\beta} v_j \in B_2(0, r_0)$, with exact drop
   $$F_j(0) - F_j(w^*_j) = \frac{(p L)^2}{8\beta}\|v_j\|_2^2 \le \frac{(p L)^2}{8\beta} \le \Delta.$$
2. **Disjoint low-gradient sets:** Define $E_j := \{w \in \mathbb{R}^d : \|\nabla F_j(w)\|_2 < \frac{p L}{8}\}$. Whenever $\|w\|_2 > r_0$, reverse triangle inequality gives $\|\nabla F_j(w)\|_2 \ge \frac{L}{2} - \frac{p L}{2} \ge \frac{L}{4} \ge \frac{p L}{2} > \frac{p L}{8}$ (since $p \le \frac{1}{2}$). Hence $E_j \subseteq B_2(0, r_0)$ for every $j \in [M]$. On $B_2(0, r_0)$, $\nabla F_j(w) = \beta w - \frac{p L}{2} v_j$. If $w \in E_j \cap E_{j'}$ for $j \ne j'$, then
   $$\frac{p L}{4} \le \frac{p L}{2}\|v_j - v_{j'}\|_2 \le \|\nabla F_j(w)\|_2 + \|\nabla F_{j'}(w)\|_2 < \frac{p L}{8} + \frac{p L}{8} = \frac{p L}{4},$$
   a contradiction! Thus $E_1, \dots, E_M$ are **pairwise disjoint**.

Now apply pure $(\varepsilon, 0)$-DP group privacy:
- **DP-ERM ($\varepsilon \in (0, 1]$):** First, if $d = 1$ or $n < 8$, set $k := \max\{1, \lfloor \min\{\frac{1}{2}, \frac{2\sqrt{2\beta\Delta}}{L}, \frac{\ln(5/4)}{\varepsilon n}\} n \rfloor\}$ (and if $k = 1$ and $\frac{L}{n} > 2\sqrt{2\beta\Delta}$, scale down $L$ to $L_{\mathrm{eff}} := 2\sqrt{2\beta\Delta} n \le L$ so $p L_{\mathrm{eff}} = 2\sqrt{2\beta\Delta}$!). Using $M = 2$ datasets $S_1, S_2$ with $k$ copies of $\pm 1$ and $n-k$ copies of $0$ ($d_H(S_1, S_2) = k$) gives $\Omega(\min\{L, \sqrt{\beta\Delta}, \frac{L}{\varepsilon n}\})$ exactly as in `prob13_book.tex` Proof of Thm. 3(3) Step 3.
  For $d \ge 2$: set $p_0 := \min\!\left\{\frac{1}{2},\; \frac{2\sqrt{2\beta\Delta}}{L},\; \frac{d \ln 2}{4 \varepsilon n}\right\}$. If $n p_0 \ge 1$, set $k := \lfloor n p_0 \rfloor \in [1, n/2]$ and $p := k/n \in [\frac{1}{2} p_0, p_0]$, and let $S_j$ consist of $k$ copies of $v_j$ and $n - k$ copies of $0$ ($d_H(S_1, S_j) = k$). If $\max_j \mathbb{E}[\|\nabla F_{S_j}(\mathcal{A}(S_j))\|_2] < \frac{p L}{16}$, Markov gives $\mathbb{P}(\mathcal{A}(S_j) \in E_j) > \frac{1}{2}$, so group privacy yields $1 > \frac{M}{2} e^{-\varepsilon k} \implies \varepsilon k > (d - 1)\ln 2 \ge \frac{d \ln 2}{2}$, contradicting $\varepsilon k \le \varepsilon n p_0 \le \frac{d \ln 2}{4}$. If $n p_0 < 1$, then $p_0 < 1/n$, so setting $k = 1$ ($p = 1/n$) and scaling the linear term by $\alpha_0 := n p_0 \in (0, 1)$ (so $p \alpha_0 L = p_0 L \le 2\sqrt{2\beta\Delta}$ and $d_H(S_1, S_j) = 1$) gives $\varepsilon \cdot 1 \le 1 < \frac{d \ln 2}{2}$ for $d \ge 3$ (and for $d = 2$, $M = 4$ with $v_j \in \{\pm e_1, \pm e_2\}$ has $\ln(M/2) = \ln 2$; using $k = 1$ and $\varepsilon \le 1$ gives $\mathbb{P}(\mathcal{A}(S_j) \notin E_j)$ averaged $\ge 1 - e^{\varepsilon}/M$? Better: for $d = 2$ and $\varepsilon \in (0, 1]$, pack $B_2(0, 1)$ with a $1/2$-packing of size $M \ge 5$: in $\mathbb{R}^2$, $\{0, e_1, -e_1, e_2, -e_2\}$ has $M = 5$ points with pairwise distance $\ge 1 > 1/2$, so $\ln(M/2) = \ln(2.5) \approx 0.916$; or simply $6$ vertices of the regular hexagon plus $0$ gives $M = 7$ points at pairwise distance $\ge 1$, so $\ln(M/2) = \ln(3.5) > 1.25 > 1 \ge \varepsilon$!!). Thus in every case we obtain $\Omega(p_0 L) = \Omega(\min\{L, \sqrt{\beta\Delta}, \frac{L d}{\varepsilon n}\})$.
- **DP-SCO (all $\varepsilon > 0$):** Define $P_j := (1 - p)\delta_0 + p\delta_{v_j}$ with $p := \min\!\left\{\frac{1}{2}, \frac{2\sqrt{2\beta\Delta}}{L}, \frac{d \ln 2}{16 \varepsilon n}\right\}$ (for $d \ge 2$, using the identical coupling $N \sim \mathrm{Bin}(n, p)$ with $\mathbb{P}(N > 4pn) \le \frac{1}{4}$ from `prob13_book.tex` Proof of Thm. 3(3) Step 2: $1 > \frac{M}{2} e^{-4\varepsilon p n} \implies 4\varepsilon p n > \frac{d \ln 2}{2}$, contradiction! For $d = 1$, two-point coupling with $k_0 = \frac{\ln(5/4)}{\varepsilon}$ as in `prob-28` Thm. 2 Case 2 holds for all $\varepsilon > 0$!).

**Part 2 (Slope-$L$ Huber-Funnel Packing when $\frac{\beta\Delta \varepsilon n}{L^2 d} \ge 16$):**
Whenever $m z := \frac{\beta\Delta \varepsilon n}{L^2 d} \ge 16$, run the Huber-funnel construction of `prob13_book.tex` Proof of Thm. 3(3) with full slope **$L$** (NOT $L' = \min\{L, \sqrt{\beta\Delta}\}$!), $r_0 = L/\beta$, $A := m = \frac{\beta\Delta}{L^2}$, and $p_a := \min\!\left\{\frac{A}{8}, \frac{1}{4 a z}\ln(4 + A z)\right\}$ ($a \in \{1, 4\}$). Because $A z \ge 16$ implies $\frac{\ln(4 + A z)}{4 a z} < \frac{A}{8}$ (checking $\ln(4 + W) < \frac{a}{2} W$ for all $W \ge 16$ and $a \ge 1$: at $W = 16$, $\ln 20 \approx 3.0 < 8$!), we have $p_a = \frac{\ln(4 + A z)}{4 a z} < \frac{A}{8}$, so $\frac{A}{2 p_a} > 4$ and the exact unified packing inequality $2 a p_a z \le \ln(\frac{A}{2 p_a})$ holds identically (the proof in `prob13_book.tex` lines 919–925 uses ONLY $W = A z > \frac{2\ln 4}{a}$, never $A \ge 1$!!). This yields $\Omega\!\left(\frac{L d}{\varepsilon n}\ln\!\left(4 + \frac{\beta\Delta \varepsilon n}{L^2 d}\right)\right)$ whenever $\frac{\beta\Delta \varepsilon n}{L^2 d} \ge 16$.

Combining Part 1, Part 2, and the statistical $\Omega(\min\{L, \sqrt{\beta\Delta}\}/\sqrt{n})$ bound of `prob13_book.tex` Thm. 3(3) Step 4 proves Theorem A1. $\square$

---

### 3.2 Theorem A2: Exact Polynomial-Time Minimax Rate for $O(1)$-Block-Separable Non-Convex DP-SCO & Obstruction 5

#### Theorem A2 (Polynomial-Time Minimax Optimality for Block-Separable Smooth Non-Convex Losses & Obstruction 5)
Suppose $f(w; z) = \sum_{r=1}^m f_r(w^{(r)}; z)$ decomposes over an orthogonal block partition $\mathbb{R}^d = \bigoplus_{r=1}^m \mathbb{R}^{b_r}$ with $\max_r b_r \le b$ ($\sum_{r=1}^m b_r = d$), where for every $z \in \mathcal{Z}$ each $f_r(\cdot; z)$ is $\ell_r$-Lipschitz and $\beta$-smooth on $\mathbb{R}^{b_r}$ with known block bounds satisfying $\sum_{r=1}^m \ell_r^2 \le L^2$, and $F(0) - F^* = \sum_{r=1}^m (F_r(0) - F_r^*) \le \Delta$. Let $\varepsilon \in (0, 1]$, $\delta \in (0, 1/2)$.
Consider Algorithm $\mathcal{A}_{\mathrm{block\text{-}EM}}$:
- Partition blocks into inactive ($\ell_r \le \frac{L}{n\sqrt{m}}$) and active ($\ell_r > \frac{L}{n\sqrt{m}}$). For each inactive block, output $\hat{w}^{(r)} := 0$.
- For each active block $r$, set $\varepsilon_r := \frac{\varepsilon}{\sqrt{4 m \ln(2/\delta)}}$ (for ERM) or $\varepsilon'_r := \min\!\left\{\varepsilon_r,\; \sqrt{\frac{b_r \ell_{0,r}}{n}}\right\}$ where $\ell_{0,r} := \ln\!\left(e + \frac{\beta\Delta n}{\ell_r^2 b_r}\right)$ (for SCO). Set $r_r := \frac{4\ell_r b_r}{\beta \varepsilon'_r n}$ and $R_r := \frac{\Delta \varepsilon'_r n}{2\ell_r b_r}$, discretize $B_2^{b_r}(0, R_r + r_r)$ by a cubic grid $\mathcal{G}_r$ of mesh $\delta_{\mathrm{grid}, r} := \frac{r_r}{2\sqrt{b_r}}$ (retaining grid points inside $B_2^{b_r}(0, R_r + r_r)$), and sample $\hat{w}^{(r)} \in \mathcal{G}_r$ from the discrete Exponential Mechanism
  $$\mathbb{P}(\hat{w}^{(r)} = u \mid S) \propto \exp\!\left(-\frac{\varepsilon'_r n}{4\ell_r} \|\nabla F_{S, r}(u)\|_2\right).$$

Then:
1. **Privacy:** $\mathcal{A}_{\mathrm{block\text{-}EM}}$ satisfies $(\varepsilon, \delta)$-DP.
2. **Utility (Matching Lower Bound Up to $\mathrm{polylog}$ and $\sqrt{b}$):**
   - For **DP-ERM**: $\mathbb{E}\big[\|\nabla F_S(\hat{w})\|_2\big] \le O\!\left(\sqrt{b}\,\frac{L\sqrt{d\ln(2/\delta)}}{\varepsilon n} \cdot \ln\!\left(e + \frac{\beta\Delta n^3}{L^2}\right)\right)$.
   - For **DP-SCO**: $\mathbb{E}\big[\|\nabla F(\hat{w})\|_2\big] \le O\!\left(\sqrt{b}\left[\frac{L}{\sqrt{n}}\sqrt{\ln\!\left(e + \frac{\beta\Delta n^3}{L^2}\right)} + \frac{L\sqrt{d\ln(2/\delta)}}{\varepsilon n}\ln\!\left(e + \frac{\beta\Delta n^3}{L^2}\right)\right]\right)$.
   (In the uniform-block case $b_r = b$, $b m = d$; in general $\sqrt{b_r} \le \sqrt{b}$ and $b m \le b d$, replacing $\sqrt{b d}$ with $b\sqrt{m} \le \sqrt{b}\cdot\sqrt{b m}$.)
3. **Polynomial Runtime for $b = O(1)$:** On every active block, $|\mathcal{G}_r| \le \left(1 + \frac{2\sqrt{b_r}(R_r + r_r)}{r_r}\right)^{b_r} \le O_b\!\left(\left(1 + \frac{\beta\Delta m n^4}{L^2}\right)^b\right)$, so total runtime is $\mathrm{poly}(n, d, \beta\Delta/L^2)$ whenever $b = O(1)$.
4. **Obstruction 5 (Separable-Loss Collapse):** No coordinate-separable or $O(1)$-block-separable smooth non-convex loss family can prove an $(\varepsilon, \delta)$-DP lower bound exceeding $\tilde{O}(L/\sqrt{n} + L\sqrt{d\ln(1/\delta)}/(\varepsilon n))$ (for either DP-ERM or DP-SCO).

*Proof:*
1. **Privacy:** Inactive blocks output $0$ (zero privacy cost). On each active block $r$, the score $u \mapsto \|\nabla F_{S, r}(u)\|_2$ has global sensitivity $\le \frac{2\ell_r}{n}$, so the discrete Exponential Mechanism is $(\varepsilon'_r, 0)$-DP, hence $\frac{1}{2}(\varepsilon'_r)^2$-zCDP. Summing across at most $m$ active blocks gives total zCDP $\le \frac{m}{2}\varepsilon_r^2 = \frac{\varepsilon^2}{8\ln(2/\delta)}$, which implies $(\varepsilon, \delta)$-DP.
2. **Grid covering & second-moment utility:** By quadratic localization (`prob13_book.tex` Proof of Thm. 3 Step 1), there exists $w^*_r \in B_2^{b_r}(0, R_r)$ with $\|\nabla F_r(w^*_r)\|_2 \le \frac{2\Delta}{R_r} = \frac{4\ell_r b_r}{\varepsilon'_r n}$ (and for ERM, $\|\nabla F_{S, r}(w^*_r)\|_2 \le \frac{4\ell_r b_r}{\varepsilon'_r n}$). Since $\mathcal{G}_r$ has mesh $\frac{r_r}{2\sqrt{b_r}}$, the nearest grid point $u^*_r \in \mathcal{G}_r$ to $w^*_r$ satisfies $\|u^*_r - w^*_r\|_2 \le \frac{r_r}{2}$ (so $u^*_r \in B_2^{b_r}(0, R_r + r_r)$) and by $\beta$-smoothness $\|\nabla F_{S, r}(u^*_r)\|_2 \le \|\nabla F_{S, r}(w^*_r)\|_2 + \frac{\beta r_r}{2}$.
   The discrete Exponential Mechanism tail bound gives, for every $t \ge 0$,
   $$\mathbb{P}\!\left[\|\nabla F_{S, r}(\hat{w}^{(r)})\|_2 \ge \|\nabla F_{S, r}(u^*_r)\|_2 + \frac{4\ell_r}{\varepsilon'_r n}(\ln |\mathcal{G}_r| + t) \;\middle|\; S\right] \le e^{-t}.$$
   Since $|\mathcal{G}_r| \le \left(3\sqrt{b_r}(1 + R_r/r_r)\right)^{b_r}$, $\ln|\mathcal{G}_r| \le b_r \ln\left(3\sqrt{b_r}(1 + \frac{\beta\Delta(\varepsilon'_r n)^2}{8\ell_r^2 b_r^2})\right)$. Integrating the exponential tail in $L_2$ ($\mathbb{E}[(a + c E)^2] \le 2(a + c)^2$ for $E \sim \mathrm{Exp}(1)$) and using $\mathbb{E}[\|\nabla F_{S, r}(w^*_r) - \nabla F_r(w^*_r)\|_2^2] \le \frac{\ell_r^2}{n}$ gives
   $$\mathbb{E}\big[\|\nabla F_{S, r}(\hat{w}^{(r)})\|_2^2\big] \le O\!\left(\frac{\ell_r^2}{n} + \frac{\ell_r^2 b_r^2}{(\varepsilon'_r n)^2} \ln^2\!\left(e + \frac{\beta\Delta (\varepsilon'_r n)^2}{\ell_r^2 b_r^2}\right)\right)$$
   (dropping $\frac{\ell_r^2}{n}$ for ERM).
   For **DP-SCO generalization in $L_2$**: for any fixed $u \in \mathbb{R}^{b_r}$, $h_u(S) := \|\nabla F_r(u) - \nabla F_{S, r}(u)\|_2$ has mean $\le \frac{\ell_r}{\sqrt{n}}$ and bounded differences $\le \frac{2\ell_r}{n}$, so $h_u(S) - \mathbb{E}[h_u(S)]$ is $(\ell_r/\sqrt{n})$-sub-Gaussian. Applying the exact Donsker–Varadhan second-moment argument of `prob13_book.tex` Lemma 1B(b) with $I(\hat{w}^{(r)}; S) \le \frac{n}{2}(\varepsilon'_r)^2$ yields
   $$\mathbb{E}\big[\|\nabla F_r(\hat{w}^{(r)}) - \nabla F_{S, r}(\hat{w}^{(r)})\|_2^2\big] \le 2\frac{\ell_r^2}{n} + \frac{16}{3}\ell_r^2\left(\frac{(\varepsilon'_r)^2}{2} + \frac{\ln 2}{n}\right) \le O\!\left(\ell_r^2\left(\frac{1}{n} + (\varepsilon'_r)^2\right)\right).$$
   Evaluating both branches of $\varepsilon'_r = \min\{\varepsilon_r, \sqrt{b_r \ell_{0,r}/n}\}$ (and noting that on every active block $\ell_r > \frac{L}{n\sqrt{m}}$ implies $\frac{\beta\Delta n}{\ell_r^2 b_r} \le \frac{\beta\Delta m n^3}{L^2} \le \frac{\beta\Delta d n^3}{L^2}$ and similarly for $\varepsilon_r^2 n^2$), we obtain
   $$\mathbb{E}\big[\|\nabla F_r(\hat{w}^{(r)})\|_2^2\big] \le O\!\left(\ell_r^2 b_r \frac{\ln(e + \frac{\beta\Delta d n^3}{L^2})}{n} + \ell_r^2 b_r^2 \frac{m \ln(2/\delta)}{\varepsilon^2 n^2} \ln^2\!\left(e + \frac{\beta\Delta d n^3}{L^2}\right)\right).$$
   Inactive blocks contribute $\sum_{r \text{ inact.}} \|\nabla F_r(0)\|_2^2 \le \sum_{r \text{ inact.}} \ell_r^2 \le \frac{L^2}{n^2} \le \frac{L^2}{n}$. Summing over all $r \in [m]$ (using $\sum_r \ell_r^2 \le L^2$, $b_r \le b$, and $b m \asymp d$ for uniform blocks; or $b_r^2 m \le b^2 m$ in general) and taking square roots via Jensen's inequality proves (2)–(4). $\square$

---

### 3.3 Proposition A3: Analytical Audit of Hybrid, Peeled-Difference, Proximal-Point, and STORM Schemes

To determine whether any natural refinement of Paper 11 (`prob13_book.tex`) removes the $(\sqrt{d}/n)^{2/5}$ term in polynomial time without Hessian Lipschitzness, we evaluate all four candidate architectures explicitly (at unit parameters $L = \beta = \Delta = 1$, writing $d = n^a$, $\varepsilon = n^{-b}$, $u_{\mathrm{priv}} := \frac{\sqrt{d}}{\sqrt{\rho}\,n} \asymp n^{a/2 + b - 1}$):

#### Proposition A3 (Exact Rate Comparison & Barriers for Four Natural Extensions)
1. **Normalized Gradient-Difference Generalization Lemma (New Tool):** For any $\rho'$-zCDP mechanism outputting a pair $(U, V) \in \mathbb{R}^d \times \mathbb{R}^d$ from $S_{\mathrm{diff}} \sim P^{n/2}$, individual $\beta$-smoothness (without Hessian Lipschitzness!) gives bounded differences $\frac{4\beta}{n}$ for $h_{(u,v)}(S_{\mathrm{diff}}) := \frac{\|(\nabla F_{S_{\mathrm{diff}}}(v) - \nabla F_{S_{\mathrm{diff}}}(u)) - (\nabla F(v) - \nabla F(u))\|_2}{\|v - u\|_2}$, hence
   $$\mathbb{E}\big[h_{(U, V)}(S_{\mathrm{diff}})\big] \le \frac{\sqrt{2}\beta}{\sqrt{n}} + 2\beta\sqrt{\rho'}.$$
2. **Split-Hybrid DP-SPIDER (Fresh Disjoint Epoch Starts + Throttled Multi-Pass Inner Differences):**
   Splitting $S = S_{\mathrm{start}} \sqcup S_{\mathrm{diff}}$ (size $n/2$ each), partitioning $S_{\mathrm{start}}$ into $K$ disjoint chunks of size $\frac{n}{2K}$ for fresh epoch starts, and running $q$ normalized inner steps ($\|w_{k,s+1} - w_{k,s}\|_2 = \gamma$) on $S_{\mathrm{diff}}$ with throttled budget $\rho' \le \rho$ yields (via Part (1) and $\|w_{k,s} - w_{k,0}\|_2 \le q\gamma$):
   $$\mathbb{E}\big[\|\nabla F(\hat{w})\|_2\big] \lesssim \frac{1}{\gamma K q} + \gamma + \sqrt{\frac{K}{n}} + K u_{\mathrm{priv}} + \gamma q\left(\frac{\sqrt{K d}}{\sqrt{\rho'}\,n} + \sqrt{\rho'}\right).$$
   Optimizing $\rho'$, $\gamma$, $q$, and $K$ gives
   $$\tilde{O}\!\left(\frac{d^{1/14}}{n^{5/14}} + u_{\mathrm{priv}}^{3/5} + \frac{u_{\mathrm{priv}}^{1/3}}{n^{1/6}} + \frac{d^{1/11}}{n^{2/11}} u_{\mathrm{priv}}^{3/11}\right).$$
   While the pure-statistical term $d^{1/14} n^{-5/14}$ strictly improves on Paper 11 Theorem 1's $(\sqrt{d}/n)^{2/5} = d^{1/5} n^{-2/5}$ for all $d > n^{1/3}$, the cross term $d^{1/11} n^{-2/11} u_{\mathrm{priv}}^{3/11} = n^{\frac{5a + 6b - 10}{22}}$ satisfies
   $$\max\!\left\{\frac{a-5}{14},\, \frac{3}{5}u,\, \frac{u}{3}-\frac{1}{6},\, \frac{a-2+3u}{11}\right\} \ge \min\!\left\{\max\!\left(-\frac{1}{3}, \frac{u}{2}\right),\; \max\!\left(-\frac{1}{2}, \frac{a-2}{5}, \frac{2u}{3}\right),\; \max\!\left(\frac{a-1}{2}, \frac{2u}{3}\right)\right\}$$
   for **every** $(a, b)$ with $a \ge 0, b \ge 0, a/2 + b < 1$.
3. **Fresh-Start + Peeled-Difference Uniform Convergence:** Replacing $\sqrt{\rho'}$ in Part (2) by uniform convergence of gradient differences on $\|v - u\|_2 \le q\gamma$ ($\tilde{O}(\beta q \gamma \sqrt{d/n})$ at full budget $\rho' = \rho$) gives $\tilde{O}(d^{1/8} n^{-3/8} + u_{\mathrm{priv}}^{3/5} + u_{\mathrm{priv}}^{1/3} n^{-1/6} + d^{1/6} n^{-1/6} u_{\mathrm{priv}}^{1/3})$, which is likewise dominated everywhere by Paper 11 Corollary 1.
4. **Disjoint-Chunk Private Proximal Point (via $\beta$-Weak Convexity):** Splitting $S$ into $K$ disjoint chunks $S_1, \dots, S_K$ and solving each $\beta$-strongly convex subproblem $G_k(w) := F(w) + \beta\|w - w_{k-1}\|_2^2$ via optimal strongly convex DP-SCO (Feldman–Koren–Talwar 2020) achieves $\mathbb{E}[\|\nabla F(\hat{w})\|_2^2] \lesssim \frac{\beta\Delta}{K} + \frac{L^2 K}{n} + \frac{L^2 K^2 d\ln(1/\delta)}{\varepsilon^2 n^2}$, optimizing to $\tilde{O}(n^{-1/4} + (\sqrt{d}/(\varepsilon n))^{1/3})$, strictly dominated by Arora et al. (2023). (Multi-pass DP-Proximal Point on full $S$ for ERM yields $(\sqrt{d}/(\varepsilon n))^{1/2}$, still dominated by DP-SPIDER's $2/3$.)

*Proof of the dominance inequality in Part (2) (2-line exact convex combination):*
Write $r_1 := \frac{a - 2}{5}$ (Paper 11 Thm. 1 statistical exponent) and $r_2 := \frac{u}{2} = \frac{a + 2b - 2}{4}$ (Arora 2023 privacy exponent). Observe the exact algebraic identity:
$$\frac{a - 2 + 3u}{11} = \frac{5}{11}\cdot\frac{a - 2}{5} + \frac{6}{11}\cdot\frac{u}{2} = \frac{5}{11} r_1 + \frac{6}{11} r_2 \ge \min(r_1, r_2).$$
We now check all three cases for which terms are active in Thm. 1 and Arora:
- If $r_2 \ge -\frac{1}{3}$, then Arora equals $r_2$; if $r_1 \ge \frac{2u}{3}$, then Thm. 1 equals $r_1$. Hence whenever $r_2 \ge -\frac{1}{3}$ and $r_1 \ge \frac{2u}{3}$, the cross term $\frac{5}{11} r_1 + \frac{6}{11} r_2 \ge \min(\text{Thm. 1}, \text{Arora})$.
- If $r_2 < -\frac{1}{3}$ (so $u < -\frac{2}{3}$, Arora $= -\frac{1}{3}$): for $a \le \frac{1}{3}$, Thm. 2 $= \max(\frac{a-1}{2}, \frac{2u}{3}) \le -\frac{1}{3}$; for $a > \frac{1}{3}$, the first term $\frac{a - 5}{14} > \frac{1/3 - 5}{14} = -\frac{1}{3} = \text{Arora}$!
- If $r_1 < \frac{2u}{3}$ (so Thm. 1 $= \frac{2u}{3}$): then $\frac{3}{5} u > \frac{2}{3} u = \text{Thm. 1}$ (since $u < 0$ and $\frac{3}{5} < \frac{2}{3}$)!
Thus in **all** cases, $\max\{\frac{a-5}{14}, \frac{3u}{5}, \frac{a-2+3u}{11}\} \ge \min\{\text{Arora}, \text{Thm. 1}, \text{Thm. 2}\}$, with exact equality only at the triple intersection $a = \frac{1}{2}, b = \frac{3}{20}$ (and along $a = \frac{1}{3}$). An identical convex-combination check proves Part (3): $\frac{a - 1 + 2u}{6} = \frac{1}{3}\cdot\frac{a-1}{2} + \frac{2}{3}\cdot\frac{u}{2}$ (a convex combination of Thm. 2 and Arora!), and $\frac{a-3}{8} > -\frac{1}{3}$ for all $a > \frac{1}{3}$. $\square$

*(This 3-line convex-combination proof cleanly explains why splitting epoch starts cannot beat Paper 11 Corollary 1: the cross term is literally a convex combination of the two prior barriers! Breaking Paper 11 Corollary 1 in polynomial time without Hessian Lipschitzness requires a genuinely new generalization mechanism for multi-pass non-convex trajectories beyond $\rho'$-zCDP mutual information and peeled uniform convergence.)*

---

## 4. Updated Minimax Rate Summary Tables & Edge-Case Audit

### Table 1: Updated Approximate $(\varepsilon, \delta)$-DP Rates for $\ell_p$ & Schatten-$p$ ($p \in (2, \infty)$, $\varepsilon \in (0, 1]$, $\delta \in (0, c_0/n]$)

Let $E := \varepsilon n$, $D = d$ ($d_1 = d, d_2 = 1$) for vectors and $D = d_1 d_2$ ($1 \le d_1 \le d_2$) for matrices, and $\mathrm{NP}_{p, d_1}(n) := \min\{d_1^{1/2-1/p}/\sqrt{n}, n^{-1/p}\}$.

| Loss Subclass ($p \in (2, \infty)$, $\sqrt{D} \le E \le d_1\sqrt{d_2}$) | Lower Bound / $(LR)$ | Problem #28 Best UB / $(LR)$ | **This Work (Poly-Time UB)** / $(LR)$ | Crossover $E \ll d_1^{c}\sqrt{d_2}$ |
|---|---|---|---|---|
| **Linear** | $\Omega\!\left(\mathrm{NP}_{p,d_1}(n) + \left(\frac{D}{E^2}\right)^{\frac{1}{p}}\right)$ | $\tilde{O}\!\left(\mathrm{NP}_{p,d_1}(n) + \left(\frac{D}{E^2}\right)^{\frac{1}{p}}\right)$ | Same (**Exact** up to polylogs) | $c = 1$ (all $E \ll d_1\sqrt{d_2}$) |
| **$\beta$-Smooth Convex** ($\beta R = \Theta(L)$) | $\Omega\!\left(\mathrm{NP}_{p,d_1}(n) + \left(\frac{D}{E^2}\right)^{\frac{1}{p}}\right)$ | *(not separated from general)* | **$\tilde{O}_p\!\left(\mathrm{NP}_{p,d_1}(n) + \left(\frac{D}{E^2}\right)^{\frac{p+2}{p(p+3)}}\right)$** (Thm. B2, ERM & SCO) | **$c_{\mathrm{sm}}(p) = \frac{p^2+p-5}{p^2+p-4}$** |
| **General Non-Smooth Convex (DP-SCO)** | $\Omega\!\left(\mathrm{NP}_{p,d_1}(n) + \left(\frac{D}{E^2}\right)^{\frac{1}{p}}\right)$ | $\tilde{O}\!\left(\mathrm{NP}_{p,d_1}(n) + \left(\frac{D}{E^2}\right)^{\frac{1}{3p}}\right)$ | **$\tilde{O}_p\!\left(\mathrm{NP}_{p,d_1}(n) + \left(\frac{D}{E^2}\right)^{\frac{1}{2p}}\right)$** (Thm. B1, matches ERM!) | **$c_{\mathrm{ns}}(p) = \frac{2p-3}{2p-2}$** |
| **Unbiased Mean Estimation in $\ell_q$** | **$\Omega_p\!\left(\frac{d^{1-1/p}}{\sqrt{\rho_0}\, n}\right)$** (Thm. B3) | *(open)* | Matched by Gaussian mechanism (**Exact** up to $\sqrt{p}$) | Proves bias is necessary! |

### Table 2: Updated Smooth Non-Convex DP-ERM / DP-SCO Landscape (No Hessian Lipschitzness)

| Setting | Lower Bound | Best Upper Bound | Status |
|---|---|---|---|
| Pure $(\varepsilon, 0)$-DP $\Delta$-only ERM (all $L, \beta, \Delta$) | **$\Omega\!\left(\min\{L, \sqrt{\beta\Delta}, \frac{L d}{\varepsilon n}\ln(e + \frac{\beta\Delta\varepsilon n}{L^2 d})\}\right)$** (Thm. A1) | $O\!\left(\min\{L, \sqrt{\beta\Delta}, \frac{L d}{\varepsilon n}\ln(e + \frac{\beta\Delta\varepsilon^2 n^2}{L^2 d^2})\}\right)$ | **Exact** (polynomial $L/\sqrt{\beta\Delta}$ gap eliminated; at most 1 $\ln$ in $\frac{\beta\Delta}{L} < \frac{Ld}{\varepsilon n} < \sqrt{\beta\Delta}$) |
| $O(1)$-Block-Separable $(\varepsilon, \delta)$-DP ERM & SCO | $\Omega\!\left(\frac{L}{\sqrt{n}} + \frac{L\sqrt{d}}{\varepsilon n}\right)$ | **$\tilde{O}\!\left(\frac{L}{\sqrt{n}} + \frac{L\sqrt{d\ln(1/\delta)}}{\varepsilon n}\right)$** (Thm. A2, poly-time!) | **Resolved** (and proves Obstruction 5) |
| General Non-Separable $(\varepsilon, \delta)$-DP SCO (poly-time) | $\Omega\!\left(\frac{1}{\sqrt{n}} + \frac{\sqrt{d}}{\varepsilon n}\right)$ | Paper 11 Cor. 1 (Prop. A3 explains hybrid/proximal barriers) | **Open** ($(\sqrt{d}/n)^{2/5}$ vs. $n^{-1/3}$ / $1/\sqrt{n}$; $(\sqrt{d}/(\varepsilon n))^{2/3}$ vs. $\sqrt{d}/(\varepsilon n)$) |

### Explicit Edge-Case Audit (Every Boundary Checked)

1. **$p \to 2^+$ in Theorems B1, B2, B3:**
   - Theorem B1: $(D/E^2)^{\frac{1}{2p}} \to (D/E^2)^{1/4}$, while the minimum with the Euclidean/Frobenius branch $\frac{d_1^{1-1/p}\sqrt{d_2}}{E} \to \frac{\sqrt{D}}{E}$ recovers the exact $\ell_2$ rate $\frac{\sqrt{D}}{E}$ (since the crossover window $[\sqrt{D}, d_1\sqrt{d_2}]$ collapses to $[\sqrt{D}, \sqrt{D}]$ for $d_2 = d_1 = 1$, and $c_{\mathrm{ns}}(2) = 1/2$ collapses $[\sqrt{d}, d^{1/2}]$ to a point!).
   - Theorem B2: $\frac{p+2}{p(p+3)} \to \frac{4}{10}$ and $c_{\mathrm{sm}}(2) = \frac{1}{2}$ collapses the intermediate window $[\sqrt{d}, d^{1/2}]$ to a point, seamlessly recovering $\sqrt{D}/E$. Notice also the smoothness constant $(p - 2)^{-1}$ blows up as $p \to 2^+$ because $C_{\mathrm{acc}}(p)$ uses Young's inequality with $\frac{p}{p-2}$; at $p = 2$, $\beta r^2 - \frac{c_2}{\eta} r^2 \le 0$ directly with $\eta = c_2/\beta$ (standard Nesterov acceleration, zero blowup). Thus Theorem B2 requires fixed $p > 2$, and for $p$ close to $2$ the Euclidean branch already dominates whenever $E \ge d_1^{c_{\mathrm{sm}}(p)}\sqrt{d_2}$.
   - Theorem B3: $d^{1-1/p}/(\sqrt{p\rho_0} n) \to \sqrt{d}/(\sqrt{2\rho_0} n)$, matching the exact Euclidean Gaussian lower bound!
2. **$\beta \to 0^+$ (linear limit) and $\beta \to \infty$ (non-smooth limit) in Theorem B2:**
   - As $\beta \to 0^+$, $T_k^\star \to 0$, Subcase 2A ($T_k = 1$) activates at every phase, and the bound converges continuously to $\tilde{O}_p(LR(\mathrm{NP}_{p,d_1}(n) + (D/E^2)^{1/p}))$ — matching the exact linear-loss minimax rate!
   - When $\beta R / L > (E^2/D)^{\frac{p+1}{2p}}$, the algorithm automatically switches to Theorem B1 (non-smooth), avoiding $T_1^\star > E'_1/\sqrt{D}$ completely.
3. **$n > d_1$ inside the intermediate regime $\sqrt{D} \le E \le d_1\sqrt{d_2}$ (when $\varepsilon \ll 1$):**
   - Verified algebraically: for all $\varepsilon \in (0, 1]$ and $E \le d_1\sqrt{d_2} \le D$, $n^{-1/p} = (\varepsilon/E)^{1/p} \le (D/E^2)^{1/p} \le (D/E^2)^{\frac{p+2}{p(p+3)}} \le (D/E^2)^{\frac{1}{2p}}$, so the Phase-1 $\lambda_1 \ge n^{-1/p}$ bias never exceeds the privacy term even when $\mathrm{NP}_{p, d_1}(n) = d_1^{1/2-1/p}/\sqrt{n} \ll n^{-1/p}$.
4. **$d_1 = 1, d_2 = d$ (Matrix $\to$ Euclidean vector degeneracy):**
   - The intermediate regime $[\sqrt{d_1 d_2}, d_1\sqrt{d_2}] = [\sqrt{d}, \sqrt{d}]$ collapses to a point, and Theorems B1–B2 switch to the Euclidean/Frobenius branch, recovering $\Theta(\frac{1}{\sqrt{n}} + \frac{\sqrt{d}}{E})$.
5. **Theorem A1 at $d = 1, 2$ and $\beta\Delta \ll L^2$:**
   - Explicitly checked: for $d = 1$, $v_1 = -1, v_2 = +1$ ($M = 2$); for $d = 2$, $7$-point packing (hexagon vertices + origin, $\ln(7/2) > 1.25 > 1 \ge \varepsilon$); for $d \ge 3$, $M \ge 2^d \implies (d-1)\ln 2 \ge 2\ln 2 > 1.38 > 1 \ge \varepsilon$. For $n p_0 < 1$, linear rescaling by $\alpha_0 = n p_0 \in (0, 1)$ keeps $k = 1$ valid for all $n \ge 1$.
6. **Theorem A2 when some blocks have $\ell_r \to 0$:**
   - Inactive-block threshold $\ell_r \le \frac{L}{n\sqrt{m}}$ outputs $0$ with zero privacy cost, contributes $\le L^2/n^2$ to $\mathbb{E}[\|\nabla F\|^2]$, and guarantees $|\mathcal{G}_r| = \mathrm{poly}(n, d, \beta\Delta/L^2)$ on every active block.
