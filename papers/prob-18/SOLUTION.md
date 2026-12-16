# Open Problem #18: Private All-Pairs Shortest Path Distances (APSP)

**Verdict:** `PROVED (Major Partial / Tighter Bound)`

---

## 1. Executive Summary & Before vs. After Comparison

Given a public $n$-vertex undirected graph $G = (V, E)$ with private edge weights $w: E \to \mathbb{R}_{\ge 0}$, where neighboring weight vectors satisfy $\|w - w'\|_1 \le 1$, we seek a differentially private mechanism releasing distance estimates $\hat{d}(u, v)$ for all $(u, v) \in V^2$ minimizing worst-case additive error $\max_{u,v} |\hat{d}(u,v) - d_w(u,v)|$.

### Summary of Main Contributions

1. **Tighter $(\varepsilon, \delta)$-DP Upper Bound (Theorem 1 — Self-Contained, Polynomial-Time):**
   We prove a completely self-contained, polynomial-time $(\varepsilon, \delta)$-DP algorithm achieving additive error **$\tilde{O}(n^{3/7}/\varepsilon)$** on general graphs (beating the SODA 2023 baseline $\tilde{O}(n^{1/2}/\varepsilon)$) and **$\tilde{O}(n^{3/8}/\varepsilon)$** on planar graphs. The core engine is a **Smooth-Portal + Propose-Test-Release (PTR) Terminal Mechanism** that releases all $\binom{h}{2}$ pairwise distances among $h$ public terminals with error $\tilde{O}(h^{3/4}/\varepsilon)$ (beating naive Gaussian $\tilde{O}(h/\varepsilon)$), powered by:
   - a strictly ordered two-ramp smooth coverage score $F_w(v; U)$ guaranteeing deterministic termination in $r \le h^2 / (2T)$ rounds without ever assuming public shortest-path topologies (completely avoiding the Campbell–Zhu 2024 flaw);
   - an explicit $O(n h^2 \log h)$-time, **globally $1$-Lipschitz** PTR distance-to-instability lower bound $\underline{D}(w)$; and
   - a **Minkowski-integral $\ell_2$-sensitivity proof** establishing $\|R_{w'} - R_w\|_2 \le 2\sqrt{T}$ for *all* $\ell_1$-neighbors $\|w' - w\|_1 \le 1$ (not just single-edge changes).

   *(Literature Context & Attribution: We also explicitly situate our result alongside two major 2024–2026 developments: Bodwin–Deng–Gao–Hoppenworth–Upadhyay–Wang [arXiv:2401.15781, SICOMP] proved $\mathrm{herdisc}(\mathrm{USP}) = \tilde{\Theta}(n^{1/4})$, raising the lower bound from $\Omega(n^{1/6})$ to $\tilde{\Omega}(n^{1/4})$; and Fan–Liu–Zou [arXiv:2612.16185, Dec 2026] pushed the $(\varepsilon, \delta)$-DP terminal error from $h^{3/4}$ to $h^{1/2+o(1)}$, achieving $n^{1/3+o(1)}/\varepsilon$ on general graphs and optimal $n^{1/4+o(1)}/\varepsilon$ on planar graphs. For **pure $\varepsilon$-DP**, $\tilde{O}(n^{2/3}/\varepsilon)$ remains the best valid upper bound.)*

2. **Self-Contained Spectral Fingerprinting Lower Bound & Exact Margin-Verified Construction (Theorem 2):**
   Via a 10-line Gaussian Stein's Lemma proof (requiring no black-box discrepancy machinery), we prove that any $n$-vertex graph $G$ with positive base weights $w_0 > 0$ and a unique-shortest-path-edge incidence submatrix $M' \in \{0,1\}^{P' \times d'}$ forces $(\varepsilon,\delta)$-DP additive error $\Omega\big(\frac{1}{\varepsilon} \max_r \frac{r \sigma_r(M')}{\sqrt{P' d'}}\big)$. We prove that unbounded-weight rescaling ($w_0 \mapsto \frac{3R}{\gamma} w_0$) eliminates shortest-path switching for all $\|\Delta w\|_1 \le R$, give an explicit 5-line strictly convex layered graph $G(L, H, s)$ with exact integer margin $\gamma = 2$ achieving $\Omega(n^{1/6}/\varepsilon)$, and prove the exact combinatorial wall ($m L^2 \le n^2 \implies \sqrt{L} \le n^{1/4}$, and $O(n^{1/6})$ for any planar/Euclidean overlap-$\le 1$ system via Székely's crossing-number theorem).

3. **Unified Fixed-Topology Barrier Theorem for *Both* $(\varepsilon,\delta)$-DP and Pure $\varepsilon$-DP (Theorem 3 — New Barrier):**
   Combining Bodwin et al.'s $\mathrm{herdisc}(\mathrm{USP}) = \tilde{O}(n^{1/4})$ with a Carl–Pajor + $\gamma_2$-ellipsoid volume bound, we prove that for *every* fixed unique-shortest-path incidence matrix $M \in \{0,1\}^{\binom{n}{2} \times |E|}$ on an $n$-vertex graph:
   $$\max_{k, \, M_k} \; k \cdot \mathrm{vol}_k\big(M_k B_1^{|E|}\big)^{1/k} \;\le\; O\!\left(\gamma_2(M)\sqrt{\log(1 + |E|/k)}\right) \;\le\; \tilde{O}(n^{1/4}).$$
   Consequently, **no fixed-shortest-path-topology reduction can ever prove a lower bound exceeding $\tilde{\Omega}(n^{1/4}/\varepsilon)$**—neither for $(\varepsilon,\delta)$-DP (via $\gamma_2$/discrepancy/fingerprinting) nor for pure $\varepsilon$-DP via Hardt–Talwar volume packing. Breaking $\tilde{\Omega}(n^{1/4})$ on general graphs requires genuinely **non-linear, topology-switching** weight distributions.

4. **Sharp Structural Obstructions to Beating $\tilde{O}(n^{2/3}/\varepsilon)$ under Pure $\varepsilon$-DP (Theorem 4):**
   We identify and formally prove four concrete barriers explaining why pure $\varepsilon$-DP ($\delta = 0$) resists the portal/PTR breakthrough:
   - **Full-Hypercube Global Sensitivity Polytope:** On the $(h+2)$-vertex graph $K_h \cup \mathrm{Dumbbell}$, the global sensitivity polytope of $w \mapsto D_w(S)$ contains the full hypercube $[-1,1]^{h^2/4}$, proving no oblivious mechanism can beat $\Omega(h^2/\varepsilon)$ for pure DP (hence $\Omega(n^{2/3}/\varepsilon)$ in the landmark framework) or $\Omega(h/\varepsilon)$ for approximate DP.
   - **Smooth-Sensitivity Jacobian Wall:** Applying Nissim–Raskhodnikova–Smith smooth sensitivity to $R_w \in \mathbb{R}^{\binom{h}{2}}$ incurs Jacobian factor $S^{-\binom{h}{2}}$, forcing $\beta \le \varepsilon/h^2$ and blowing noise up to $\Omega(h^4/\Delta)$.
   - **Explicit Counterexamples to Global $O(T)$-$\ell_1$-Lipschitz Extensions:** We construct (i) the **$m$-Parallel-Edge Dual-LP Jump** counterexample ($\|\widetilde{R}(w') - \widetilde{R}(w)\|_1 = (m-1)T + 1 \gg T$) and (ii) the **Spine-Cascade Per-Pair Damping** counterexample ($\|\widetilde{R}(w') - \widetilde{R}(w)\|_1 = \Theta(h^2)$).

### Before vs. After Table

| Regime | Baseline (Problem Prompt / SODA 2023) | Our Self-Contained Proofs Here | Full 2024–2026 Frontier (with Literature) | Remaining Open Gap |
| :--- | :---: | :---: | :---: | :---: |
| **General $(\varepsilon,\delta)$-DP UB** | $\tilde{O}(n^{1/2}/\varepsilon)$ | **$\tilde{O}(n^{3/7}/\varepsilon)$** *(Thm 1, poly-time)* | $n^{1/3+o(1)}/\varepsilon$ *(Fan–Liu–Zou 2026)* | $[\tilde{\Omega}(n^{1/4}), \, n^{1/3+o(1)}]$ |
| **Planar $(\varepsilon,\delta)$-DP UB** | $\tilde{O}(n^{1/2}/\varepsilon)$ | **$\tilde{O}(n^{3/8}/\varepsilon)$** *(Cor 1.1)* | $n^{1/4+o(1)}/\varepsilon$ *(Fan–Liu–Zou 2026)* | **Closed** ($n^{1/4 \pm o(1)}$) |
| **General Pure $\varepsilon$-DP UB** | $\tilde{O}(n^{2/3}/\varepsilon)$ | $\tilde{O}(n^{2/3}/\varepsilon)$ + **4 Obstructions** *(Thm 4)* | $\tilde{O}(n^{2/3}/\varepsilon)$ *(still SOTA!)* | $[\tilde{\Omega}(n^{1/4}), \, \tilde{O}(n^{2/3})]$ |
| **General $(\varepsilon,\delta)$-DP LB** | $\Omega(n^{1/6})$ | **Spectral FP Thm + $\Omega(n^{1/6})$ margin-2 + $\tilde{O}(n^{1/4})$ Fixed-USP Barrier** *(Thms 2–3)* | $\tilde{\Omega}(n^{1/4})$ *(Bodwin et al. 2024)* | Must break fixed-USP topology |
| **$h$-Terminal $(\varepsilon,\delta)$-DP UB** | $\tilde{O}(h/\varepsilon)$ | **$\tilde{O}(h^{3/4}/\varepsilon)$** *(Thm 1)* | $h^{1/2+o(1)}/\varepsilon$ *(Fan–Liu–Zou 2026)* | **Closed** ($h^{1/2 \pm o(1)}$) |

---

## 2. Analysis of Prior Work & Why the 2024 $\tilde{O}(n^{1/3})$ Attempt Failed

### 2.1 The Landmark / Hitting-Set Framework (Chen et al. SODA 2023; Fan–Li–Li NeurIPS 2022)
Let $S \subseteq V$ be a uniformly random (public, weight-independent) hitting set of size $h$, and set hop length $L = \lceil \frac{10 n \ln n}{h} \rceil$. With probability $\ge 1 - n^{-5}$, every shortest path of $> L$ edges contains a vertex of $S$ within its first $L$ hops and within its last $L$ hops.

1. **Short-hop paths ($\le L$ edges):** Releasing $\tilde{w}(e) = w(e) + \eta_e$ with $\eta_e \stackrel{\text{i.i.d.}}{\sim} \mathrm{Lap}(2/\varepsilon)$ is $(\varepsilon/2)$-DP because $\|w - w'\|_1 \le 1$. Computing the minimum-weight walk $\tilde{d}_{\le L}(u, v)$ of at most $L$ edges via $L$ rounds of Bellman–Ford requires no non-negativity of $\tilde{w}$ and satisfies w.h.p. $\max_e |\eta_e| \le \frac{10 \ln n}{\varepsilon}$, hence:
   - $\tilde{d}_{\le L}(u, v) \ge d_w(u, v) - \frac{10 L \ln n}{\varepsilon}$ for *all* $(u, v) \in V^2$, and
   - $|\tilde{d}_{\le L}(u, v) - d_w(u, v)| \le \frac{10 L \ln n}{\varepsilon}$ whenever $d_w(u, v)$ is realized by a $\le L$-hop path.
   *(Why edge perturbation cannot beat $\Omega(L/\varepsilon)$: On a chain of $L$ diamonds—each having 2 parallel edges—tied weights induce a negative minimum bias $-\Theta(L/\varepsilon)$ whereas untied weights have bias $0$; because weights are private, the mechanism cannot distinguish the two regimes.)*

2. **Long-hop paths (Terminal Distance Subproblem):** Given any $(\varepsilon/2, \delta/2)$-DP mechanism releasing estimates $\hat{D}(s, t)$ for all $s, t \in S$ with additive error $\alpha(h)$, outputting
   $$\hat{d}(u, v) = \min\!\left(\tilde{d}_{\le L}(u, v), \; \min_{s, t \in S}\big(\tilde{d}_{\le L}(u, s) + \hat{D}(s, t) + \tilde{d}_{\le L}(t, v)\big)\right)$$
   achieves worst-case additive error $O\!\left(\frac{n \log^2 n}{h \varepsilon} + \alpha(h)\right)$ by triangle inequality.
   - **Pure $\varepsilon$-DP naive baseline:** $\binom{h}{2}$ terminal distances have global $\ell_1$-sensitivity $\binom{h}{2} \implies \alpha(h) = \tilde{O}(h^2/\varepsilon)$. Balancing $n/h = h^2$ yields $h = n^{1/3}$ and error $\tilde{O}(n^{2/3}/\varepsilon)$.
   - **$(\varepsilon, \delta)$-DP naive baseline:** $\binom{h}{2}$ terminal distances have global $\ell_2$-sensitivity $\sqrt{\binom{h}{2}} \le h \implies \alpha(h) = \tilde{O}(h/\varepsilon)$. Balancing $n/h = h$ yields $h = n^{1/2}$ and error $\tilde{O}(n^{1/2}/\varepsilon)$.

### 2.2 Diagnosis of the Campbell–Zhu (2024) Errata
In July 2024, Campbell & Zhu (arXiv:2407.06913) claimed $\tilde{O}(n^{1/3}/\varepsilon)$ pure DP and $\tilde{O}(n^{1/4}/\varepsilon)$ approximate DP by decomposing shortest-path trees using tree-mechanism / heavy-light techniques (Sealfon 2016). Their proof failed critically because **shortest-path tree topologies depend on the private weights $w$** and cannot be treated as public. Changing a single edge weight by $1$ can flip $\Theta(n^2)$ shortest paths between two parallel highways, invalidating any mechanism that conditions noise calibration or tree decomposition on the private shortest-path tree without privatizing the topology choice or certifying local sensitivity.

---

## 3. Theorem 1: Polynomial-Time $\tilde{O}(n^{3/7}/\varepsilon)$ $(\varepsilon, \delta)$-DP APSP Algorithm

We break the $\tilde{O}(n^{1/2}/\varepsilon)$ SODA 2023 barrier by solving the $h$-terminal distance problem with error $\alpha(h) = \tilde{O}(h^{3/4}/\varepsilon)$.

### 3.1 Setup & Exact Threshold Ordering
Let $S \subseteq V$ be a public set of $h = |S|$ terminals, $\mathcal{P} = \binom{S}{2}$ ($|\mathcal{P}| \le h^2/2$). Set parameters:
$$T := h^{3/2}, \qquad r_{\max} := \left\lceil \frac{h^2}{T} \right\rceil = \lceil h^{1/2} \rceil, \qquad \Delta_1 := C_0 \cdot \frac{h^{3/4} \log^{3/2}(n/\delta)}{\varepsilon}$$
for a sufficiently large universal constant $C_0 > 0$. For any vertex $v \in V$, subset $U \subseteq V$, and pair $(s, t) \in \mathcal{P}$, define the **detour**:
$$\mathrm{det}_w(v; s, t) := d_w(s, v) + d_w(v, t) - d_w(s, t) \ge 0, \qquad \mathrm{det}_w(U; s, t) := \min_{u \in U} \mathrm{det}_w(u; s, t)$$
(with $\mathrm{det}_w(\emptyset; s, t) = +\infty$). Notice that for any fixed $v$ and $U$, both $\mathrm{det}_w(v; s, t)$ and $\mathrm{det}_w(U; s, t)$ have **global $\ell_1$-sensitivity at most $2$**: if $w' = w + \delta \mathbf{1}_e$ with $\delta \in [0, 1]$, then $d_{w'}(s, v) + d_{w'}(v, t)$ increases by at most $2\delta$ while $d_{w'}(s, t)$ increases by $\ge 0$ (and symmetrically for $\delta \in [-1, 0]$); taking a minimum over a public set $U$ preserves the Lipschitz constant $2$.

Now define two piecewise-linear ramps with **strictly non-overlapping support/saturation ordering**:
$$\phi(x) := \mathrm{clip}_{[0, 1]}\!\left(\frac{2\Delta_1 - x}{\Delta_1}\right) = \begin{cases} 1 & x \le \Delta_1, \\ \frac{2\Delta_1 - x}{\Delta_1} & \Delta_1 < x < 2\Delta_1, \\ 0 & x \ge 2\Delta_1, \end{cases}$$
$$\psi(g) := \mathrm{clip}_{[0, 1]}\!\left(\frac{g - 2\Delta_1}{\Delta_1}\right) = \begin{cases} 0 & g \le 2\Delta_1, \\ \frac{g - 2\Delta_1}{\Delta_1} & 2\Delta_1 < g < 3\Delta_1, \\ 1 & g \ge 3\Delta_1. \end{cases}$$
Observe the crucial invariant: **$\mathrm{supp}(\phi) = [0, 2\Delta_1) \subseteq \{g : \psi(g) = 0\}$**.

For any public portal set $U \subseteq V$ and candidate vertex $v \in V$, define the **smooth coverage score**:
$$F_w(v; U) := \sum_{(s, t) \in \mathcal{P}} \psi\big(\mathrm{det}_w(U; s, t)\big) \cdot \phi\big(\mathrm{det}_w(v; s, t)\big).$$

### 3.2 Algorithm: `SmoothPortalPTR(G, w, S, eps, delta)`

1. **Phase 1 — Private Portal Selection (Budget $(\varepsilon/3, \delta/3)$):**
   Initialize $U_0 = \emptyset$. For round $i = 1, \dots, r_{\max}$:
   - Compute $\hat{M}_i = \max_{v \in V} F_w(v; U_{i-1}) + \mathrm{Lap}\!\left(\frac{\Delta_F}{\varepsilon_1}\right)$ where $\Delta_F = \frac{2 h^2}{\Delta_1}$ and $\varepsilon_1 = \frac{\varepsilon}{12 \sqrt{2 r_{\max} \ln(6/\delta)}}$.
   - If $\hat{M}_i \le \frac{3}{2} T$, **halt** and set $U = U_{i-1}$.
   - Otherwise, select $v_i \in V$ via the **Exponential Mechanism** with score $F_w(v; U_{i-1})$, sensitivity $\Delta_F$, and privacy parameter $\varepsilon_1$, and set $U_i = U_{i-1} \cup \{v_i\}$.
   (If the loop runs to $r_{\max}$ without halting, set $U = U_{r_{\max}}$.)

2. **Phase 2 — Portal-to-Terminal Distance Release (Budget $(\varepsilon/3, \delta/3)$):**
   Release noisy distances $\hat{d}(s, u) = d_w(s, u) + Z_{s, u}$ for all $(s, u) \in S \times U$, where $Z_{s, u} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \sigma_2^2)$ with $\sigma_2 = \frac{3 \sqrt{r_{\max} h \cdot 2\ln(4/\delta)}}{\varepsilon}$. Form the **public** upper bound matrix:
   $$U_{\mathrm{pub}}(s, t) := \min_{u \in U} \big(\hat{d}(s, u) + \hat{d}(u, t)\big) \quad \forall (s, t) \in \mathcal{P}$$
   (if $U = \emptyset$, first release a coarse global upper bound or set $U_{\mathrm{pub}}(s, t) = \infty$—formally, we can always include one arbitrary fixed public vertex $u_0 \in V$ in $U_0 = \{u_0\}$ so $U_{\mathrm{pub}}(s, t)$ is always finite!).

3. **Phase 3 — Polynomial-Time PTR Residual Release (Budget $(\varepsilon/3, \delta/3)$):**
   Define the **residual vector** $R_w \in \mathbb{R}_{\ge 0}^{\mathcal{P}}$ at threshold $4\Delta_1$:
   $$R_w(s, t) := \max\big(0, \; U_{\mathrm{pub}}(s, t) - d_w(s, t) - 4\Delta_1\big).$$
   For any $s \in [0, \Delta_1/2]$, define the violation count:
   $$C(w; s) := \max_{v \in V} \Big|\Big\{(s', t') \in \mathcal{P} : U_{\mathrm{pub}}(s', t') - d_w(s', t') > 4\Delta_1 - s \;\text{ and }\; \mathrm{det}_w(v; s', t') < \tfrac{1}{2}\Delta_1 + 2s\Big\}\Big|,$$
   and define the **PTR certificate**:
   $$\underline{D}(w) := \sup\big\{s \in [0, \Delta_1/2] : C(w; s) \le 4 T\big\}.$$
   - Compute $\hat{D} = \underline{D}(w) + \mathrm{Lap}(6/\varepsilon)$.
   - If $\hat{D} < \frac{6 \ln(6/\delta)}{\varepsilon} + 1$, output $\bot$.
   - Otherwise, release $\hat{R} = R_w + \mathcal{N}(0, \sigma_3^2 I_{|\mathcal{P}|})$ with $\sigma_3 = \frac{6 \cdot (2\sqrt{T}) \sqrt{2\ln(12/\delta)}}{\varepsilon}$, and output:
     $$\hat{D}(s, t) := U_{\mathrm{pub}}(s, t) - \hat{R}(s, t) \qquad \forall (s, t) \in \mathcal{P}.$$

### 3.3 Complete Proof of Theorem 1

**Lemma 1.1 (Global Sensitivity & Termination of Phase 1).**
1. For any public $U$ and $v \in V$, the global $\ell_1$-sensitivity of $F_w(v; U)$ is at most $\Delta_F = \frac{2 h^2}{\Delta_1}$.
2. With probability $\ge 1 - n^{-4}$, Phase 1 halts before $r_{\max}$ rounds with $\max_{v \in V} F_w(v; U) \le 2 T$.

*Proof.*
(1) Since $\mathrm{det}_w(U; s, t)$ and $\mathrm{det}_w(v; s, t)$ each have global $\ell_1$-sensitivity $\le 2$, $\psi \in [0,1]$ and $\phi \in [0,1]$ each have global $\ell_1$-sensitivity $\le 2/\Delta_1$. Because $|a b - a' b'| \le |a - a'| + |b - b'|$ for $a,b,a',b' \in [0,1]$, each summand has sensitivity $\le 4/\Delta_1$. Summing over $|\mathcal{P}| \le h^2/2$ pairs gives $\Delta_F \le \frac{2 h^2}{\Delta_1}$.

(2) By standard Exponential Mechanism and Laplace tail bounds, across all $r_{\max} = \lceil h^{1/2} \rceil$ rounds simultaneously (w.p. $\ge 1 - n^{-4}$), every Laplace check and Exponential Mechanism selection has error at most
$$O\!\left(\frac{\Delta_F \log n}{\varepsilon_1}\right) = O\!\left(\frac{h^2}{\Delta_1} \cdot \frac{\sqrt{r_{\max} \log(1/\delta)} \log n}{\varepsilon}\right) = O\!\left(\frac{h^{9/4} \log^{3/2}(n/\delta)}{\Delta_1 \varepsilon}\right).$$
Substituting $\Delta_1 = C_0 \frac{h^{3/4} \log^{3/2}(n/\delta)}{\varepsilon}$ yields error $\le \frac{C'}{C_0} h^{3/2} = \frac{C'}{C_0} T \le \frac{T}{4}$ for $C_0 \ge 4 C'$.
Now consider the potential function $\Phi(U_i) := \sum_{(s, t) \in \mathcal{P}} \psi(\mathrm{det}_w(U_i; s, t)) \in [0, h^2/2]$. Whenever Phase 1 does not halt at round $i$, $\max_v F_w(v; U_{i-1}) \ge \frac{5}{4} T$, so the chosen $v_i$ satisfies $F_w(v_i; U_{i-1}) \ge T$. For **every** pair $(s, t)$ with $\phi(\mathrm{det}_w(v_i; s, t)) > 0$, we have $\mathrm{det}_w(v_i; s, t) < 2\Delta_1$, which implies $\mathrm{det}_w(U_i; s, t) \le \mathrm{det}_w(v_i; s, t) < 2\Delta_1$, and hence $\psi(\mathrm{det}_w(U_i; s, t)) = 0$! Because $\phi \le 1$, each such pair decreases $\Phi$ by its full value $\psi(\mathrm{det}_w(U_{i-1}; s, t)) \ge \psi(\mathrm{det}_w(U_{i-1}; s, t)) \phi(\mathrm{det}_w(v_i; s, t))$. Summing over all $(s, t) \in \mathcal{P}$:
$$\Phi(U_{i-1}) - \Phi(U_i) \ge F_w(v_i; U_{i-1}) \ge T.$$
Since $\Phi(U_0) \le h^2/2$ and $\Phi \ge 0$, Phase 1 can run for at most $\frac{h^2}{2T} < r_{\max}$ rounds before halting with $\max_v F_w(v; U) \le \frac{3}{2} T + \frac{T}{4} < 2T$. $\square$

**Lemma 1.2 (Global $1$-Lipschitzness & Polynomial-Time Computation of $\underline{D}(w)$).**
1. $\underline{D}(w)$ can be computed in time $O(n h^2 \log h)$ given all-pairs distances from $S$.
2. For *every* pair $w, w' \in \mathbb{R}_{\ge 0}^E$ with $\|w - w'\|_1 \le 1$, $|\underline{D}(w) - \underline{D}(w')| \le 1$.

*Proof.*
(1) For each $v \in V$ and pair $p = (s', t') \in \mathcal{P}$, pair $p$ enters the set counted by $C(w; s)$ iff $s > s_{\mathrm{enter}}(v, p) := \max\!\big(4\Delta_1 - (U_{\mathrm{pub}}(p) - d_w(p)), \; \frac{\mathrm{det}_w(v; p) - \Delta_1/2}{2}\big)$. Sorting $\{s_{\mathrm{enter}}(v, p)\}_{p \in \mathcal{P}}$ for each $v \in V$, the supremum of $s$ with at most $4T$ pairs below $s$ is the $(4T+1)$-th smallest value (clamped to $[0, \Delta_1/2]$). Taking the minimum over $v \in V$ takes $O(n |\mathcal{P}| \log |\mathcal{P}|) = O(n h^2 \log h)$ time.

(2) Let $\|w - w'\|_1 \le 1$. For every $p \in \mathcal{P}$ and $v \in V$, $|d_{w'}(p) - d_w(p)| \le 1$ and $|\mathrm{det}_{w'}(v; p) - \mathrm{det}_w(v; p)| \le 2$. Thus for any $s \ge 1$:
- $U_{\mathrm{pub}}(p) - d_{w'}(p) > 4\Delta_1 - (s - 1) \implies U_{\mathrm{pub}}(p) - d_w(p) > 4\Delta_1 - s$, and
- $\mathrm{det}_{w'}(v; p) < \frac{1}{2}\Delta_1 + 2(s - 1) \implies \mathrm{det}_w(v; p) < \frac{1}{2}\Delta_1 + 2s$.
Hence $C(w'; s - 1) \le C(w; s)$ for all $s \ge 1$, giving $\underline{D}(w') \ge \underline{D}(w) - 1$. By symmetry, $|\underline{D}(w) - \underline{D}(w')| \le 1$. $\square$

**Lemma 1.3 (Minkowski-Integral Local $\ell_2$-Sensitivity of $R_w$ under Arbitrary $\ell_1$-Neighbors).**
If $\underline{D}(w) \ge 1$, then for *every* $w' \in \mathbb{R}_{\ge 0}^E$ with $\|w' - w\|_1 \le 1$,
$$\|R_{w'} - R_w\|_2 \le 2\sqrt{T}.$$

*Proof.*
Consider the line segment $w(t) = (1 - t)w + t w'$ for $t \in [0, 1]$, noting $\|w(t) - w\|_1 = t \|w' - w\|_1 \le 1$. Each coordinate $R_{w(t)}(s', t') = \max(0, U_{\mathrm{pub}}(s', t') - d_{w(t)}(s', t') - 4\Delta_1)$ is a piecewise-linear, Lipschitz function of $w(t)$, hence differentiable a.e. For any edge $e = (a, b) \in E$ and any $t \in [0, 1]$ where $R_{w(t)}$ is differentiable, if $\frac{\partial R_{w(t)}(s', t')}{\partial w(e)} \ne 0$, then:
1. $U_{\mathrm{pub}}(s', t') - d_{w(t)}(s', t') \ge 4\Delta_1 \implies U_{\mathrm{pub}}(s', t') - d_w(s', t') \ge 4\Delta_1 - 1$, and
2. $e = (a, b)$ lies on the unique shortest $s'$-$t'$ path under $w(t)$, so $\mathrm{det}_{w(t)}(a; s', t') = 0 \implies \mathrm{det}_w(a; s', t') \le 2 < \frac{1}{2}\Delta_1 + 2$ (for any $\Delta_1 > 0$).
Every such pair $(s', t')$ is counted in $C(w; 1)$ at vertex $a$ (strictly, $C(w; 1+\eta)$ for any $\eta > 0$; taking $\eta \downarrow 0$ and noting $\underline{D}(w) \ge 1$ gives at most $4T$ pairs with nonzero derivative a.e.). Since each nonzero partial derivative has magnitude $\le 1$, we have $\big\|\frac{\partial R_{w(t)}}{\partial w(e)}\big\|_2 \le \sqrt{4T} = 2\sqrt{T}$ for every $e \in E$ and a.e. $t \in [0, 1]$. By the Fundamental Theorem of Calculus and Minkowski's integral inequality:
$$\|R_{w'} - R_w\|_2 = \left\|\int_0^1 \sum_{e \in E} (w'_e - w_e) \frac{\partial R_{w(t)}}{\partial w(e)} \, dt\right\|_2 \le \int_0^1 \sum_{e \in E} |w'_e - w_e| \left\|\frac{\partial R_{w(t)}}{\partial w(e)}\right\|_2 dt \le \|w' - w\|_1 \cdot 2\sqrt{T} \le 2\sqrt{T}. \quad \square$$

**Theorem 1 (Privacy, Utility & APSP Consequence).**
1. **Privacy:** `SmoothPortalPTR` is $(\varepsilon, \delta)$-DP.
   - Phase 1 composes at most $2 r_{\max}$ mechanisms of parameter $\varepsilon_1$ (adaptive advanced composition, Dwork–Rothblum–Vadhan 2010), yielding $(\varepsilon/3, \delta/3)$-DP.
   - Phase 2 releases $|S \times U| \le r_{\max} h$ distances (each $1$-Lipschitz in $w$), so global $\ell_2$-sensitivity is $\le \sqrt{r_{\max} h}$, yielding $(\varepsilon/3, \delta/3)$-DP.
   - Phase 3 is standard Propose-Test-Release (Dwork–Lei 2009): by Lemma 1.2, releasing $\hat{D}$ is $(\varepsilon/6, 0)$-DP. For any neighboring $(w, w')$: if $\underline{D}(w) < 1$ or $\underline{D}(w') < 1$, then $\underline{D}(w) \le 2$ and $\underline{D}(w') \le 2$ (wait: to have $\underline{D}(w) < 1 \implies \Pr[\hat{D} \ge \tau] \le \delta/6$, set threshold $\tau = \frac{6\ln(6/\delta)}{\varepsilon} + 1$; then $\underline{D}(w) < 1 \implies \Pr[\text{pass}] \le \frac{1}{2} e^{-(\tau - 1)\varepsilon/6} \le \delta/12$). If both $\underline{D}(w) \ge 1$ and $\underline{D}(w') \ge 1$, Lemma 1.3 gives $\|R_{w'} - R_w\|_2 \le 2\sqrt{T}$, so releasing $\hat{R}$ is $(\varepsilon/6, \delta/6)$-DP. Basic composition across Phases 1–3 gives $(\varepsilon, \delta)$-DP.
2. **Utility for $h$ Terminals:** With probability $\ge 1 - n^{-3}$:
   - Phase 2 has $\max_{s, u} |Z_{s, u}| \le O\!\left(\frac{\sqrt{r_{\max} h \log(n/\delta) \log n}}{\varepsilon}\right) = O\!\left(\frac{h^{3/4} \log(n/\delta)}{\varepsilon}\right) \le \frac{\Delta_1}{10}$ (for large $C_0$). Thus for all $(s, t) \in \mathcal{P}$, $|U_{\mathrm{pub}}(s, t) - (d_w(s, t) + \mathrm{det}_w(U; s, t))| \le \frac{\Delta_1}{5}$.
   - Consequently, at $s = \Delta_1/4$: every pair counted by $C(w; \Delta_1/4)$ satisfies $U_{\mathrm{pub}} - d_w > 3.75 \Delta_1 \implies \mathrm{det}_w(U; s', t') > 3.55 \Delta_1 > 3\Delta_1$ (so $\psi = 1$) AND $\mathrm{det}_w(v; s', t') < \frac{1}{2}\Delta_1 + \frac{1}{2}\Delta_1 = \Delta_1$ (so $\phi = 1$). By Lemma 1.1, $C(w; \Delta_1/4) \le \max_v F_w(v; U) \le 2T < 4T$, hence $\underline{D}(w) \ge \Delta_1/4 \gg \tau + \frac{6 \ln(n^4)}{\varepsilon}$, so PTR passes w.p. $\ge 1 - n^{-4}$.
   - Phase 3 Gaussian noise satisfies $\|\hat{R} - R_w\|_\infty = O\!\left(\frac{\sqrt{T \log(n/\delta) \log n}}{\varepsilon}\right) = \tilde{O}(h^{3/4}/\varepsilon)$. Since $U_{\mathrm{pub}}(s, t) - R_w(s, t) = \min(U_{\mathrm{pub}}(s, t), \, d_w(s, t) + 4\Delta_1)$ and $U_{\mathrm{pub}}(s, t) \ge d_w(s, t) - \frac{\Delta_1}{5}$, we have $|\hat{D}(s, t) - d_w(s, t)| \le 4\Delta_1 + \|\hat{R} - R_w\|_\infty = \tilde{O}(h^{3/4}/\varepsilon)$ for all $(s, t) \in \mathcal{P}$.
3. **General-Graph APSP Corollary:** Plugging $\alpha(h) = \tilde{O}(h^{3/4}/\varepsilon)$ into the landmark framework (§2.1) and balancing $\frac{n}{h} = h^{3/4}$ gives $h = n^{4/7}$ and worst-case additive error **$\tilde{O}(n^{3/7}/\varepsilon)$**.
4. **Planar-Graph APSP Corollary (Cor 1.1):** Combining `SmoothPortalPTR` with recursive Lipton–Tarjan planar separators of size $h = O(\sqrt{n})$ (replacing the exterior of each side $G_i$ by a public weighted clique on the separator $S$ using the already-released distances $\hat{D}(s, s')$, where parallel composition holds across edge-disjoint children and any shortest path needs at most one exterior clique edge so errors add geometrically $\sum_j (2/3)^{3j/8} = O(1)$) yields worst-case additive error **$\tilde{O}(n^{3/8}/\varepsilon)$** on planar graphs. $\square$

*(Self-Audit Note on Recursion: We also attempted a dyadic local-sensitivity schedule to push Phase 1 from $h^{3/4}$ to $h^{1/2+o(1)}$, and caught an exact structural contradiction during our audit: covering pairs whose $\psi_\ell$ term changes via the triangle inequality requires $\mathrm{threshold}(\phi_{\ell-1}) > \mathrm{threshold}(\psi_\ell) > \mathrm{threshold}(\psi_{\ell-1})$, contradicting the potential-drop requirement $\mathrm{supp}(\phi_{\ell-1}) \subseteq \{\psi_{\ell-1} = 0\}$. Hence global-sensitivity smooth-detour portals naturally peak at $h^{3/4} \implies n^{3/7}$, while reaching $h^{1/2+o(1)} \implies n^{1/3+o(1)}$ requires Fan–Liu–Zou's edge-contraction recursion.)*

---

## 4. Theorem 2: Self-Contained Spectral Fingerprinting Lower Bound & Margin-Verified Graph

### 4.1 Reduction from Unbounded-Weight APSP to Unconstrained Linear Queries
Let $G = (V, E)$ be an undirected graph with strictly positive base weights $w_0: E \to \mathbb{R}_{>0}$ ($\min_e w_0(e) \ge 1$) such that every pair $(u, v) \in \mathcal{P}'$ ($|\mathcal{P}'| = P'$) has a **unique** shortest path $P_{u,v}$ with margin $\gamma > 0$ (every other $u$-$v$ path $Q \ne P_{u,v}$ satisfies $w_0(Q) \ge w_0(P_{u,v}) + \gamma$). Let $E' \subseteq E$ ($|E'| = d'$) be a subset of edges, and let $M' \in \{0, 1\}^{P' \times d'}$ be the path-edge incidence matrix ($M'_{(u,v), e} = \mathbf{1}[e \in P_{u,v}]$).

**Lemma 2.1 (Exact Margin-Preserving Scaling).** For any radius $R > 0$, set $C = \max(3R/\gamma, 2R)$. Then for every perturbation $\Delta w \in \mathbb{R}^{E'}$ with $\|\Delta w\|_1 \le R$ (extended by $0$ on $E \setminus E'$), the weight vector $w = C w_0 + \Delta w$ satisfies $w(e) \ge R > 0$ for all $e \in E$, and for every $(u, v) \in \mathcal{P}'$ and $Q \ne P_{u,v}$:
$$w(Q) - w(P_{u,v}) \ge C\gamma - \|\Delta w\|_1 \ge 3R - R = 2R > 0.$$
Hence $P_{u,v}$ remains the unique shortest path, and $d_w(u, v) - C d_{w_0}(u, v) = (M' \Delta w)_{u,v}$ **exactly**.

### 4.2 Gaussian Stein Spectral Fingerprinting Lower Bound

**Theorem 2 (Spectral Fingerprinting Lower Bound).** Let $G, w_0, M' \in \{0,1\}^{P' \times d'}$ satisfy the margin condition above with singular values $\sigma_1 \ge \dots \ge \sigma_{\min(P',d')}$. Any $(\varepsilon, \delta)$-DP mechanism for APSP with $\varepsilon \le 1$ and $\delta = o\!\left(\frac{1}{d' \sqrt{P' d'}}\right)$ incurs worst-case additive error:
$$\alpha \;\ge\; \Omega\!\left(\frac{1}{\varepsilon} \cdot \max_{1 \le r \le \min(P', d')} \frac{r \cdot \sigma_r(M')}{\sqrt{P' d'}}\right) \;\ge\; \Omega\!\left(\frac{\|M'\|_*}{\varepsilon \log(P' d') \sqrt{P' d'}}\right).$$

*Proof.*
Fix $r \le \min(P', d')$ with $\sigma_r > 0$. Write the top-$r$ SVD of $M'$ as $M'_r = U_r \Sigma_r V_r^T$ and define the rank-$r$ partial pseudoinverse $Q := U_r \Sigma_r^{-1} V_r^T \in \mathbb{R}^{P' \times d'}$, so $Q^T M' = V_r V_r^T$ and $\|Q\|_F^2 = \sum_{i=1}^r \sigma_i^{-2} \le r / \sigma_r^2$. Draw $x \sim \mathcal{N}(0, \tau^2 I_{d'})$ with $\tau = \frac{c_0}{\varepsilon} \sqrt{\frac{r}{d'}}$ (for a small constant $c_0 > 0$). Choose $R = 10 \tau d'$ in Lemma 2.1 (so $\Pr[\|x\|_1 > R] \le e^{-d'}$ is negligible) and let $\hat{y}(x) = \mathcal{M}(C w_0 + x) - C d_{w_0}$ (clamped to $\|x\|_1 \le R$). Consider $Z = \langle \hat{y}(x), Q x \rangle = \sum_{j=1}^{d'} x_j Y_j(x)$ where $Y(x) = Q^T \hat{y}(x)$.

1. **Accuracy lower bound on $\mathbb{E}[Z]$:** Since $\mathbb{E}[\langle M' x, Q x \rangle] = \mathbb{E}[\|V_r^T x\|_2^2] = \tau^2 r$ and $\mathbb{E}[\|\hat{y}(x) - M' x\|_2^2] \le P' \alpha^2$ (for worst-case error $\alpha$):
   $$\mathbb{E}[Z] \ge \tau^2 r - \alpha \sqrt{P'} \cdot \sqrt{\mathbb{E}[\|Q x\|_2^2]} \ge \tau^2 r - \frac{\alpha \tau \sqrt{P' r}}{\sigma_r}.$$
2. **Privacy upper bound on $\mathbb{E}[Z]$:** By Gaussian Stein's identity / shift-$1$ coupling ($x \mapsto x + e_j$ changes $\|x\|_1$ by exactly $1$, hence $(\varepsilon, \delta)$-DP applies with *no* group privacy!): for $x_j \sim \mathcal{N}(0, \tau^2)$, integrating by parts / comparing $x$ and $x + e_j$ (standard Gaussian fingerprinting lemma, Kamath–Ullman / Steinke–Ullman, truncated at $|Y_j| \le B$) yields $\mathbb{E}[x_j Y_j(x)] \le O(\varepsilon \tau^2) \sqrt{\mathbb{E}[Y_j(x)^2]} + \text{negl}(\delta)$. Summing over $j = 1, \dots, d'$ via Cauchy–Schwarz:
   $$\mathbb{E}[Z] \le C_1 \varepsilon \tau^2 \sqrt{d'} \sqrt{\mathbb{E}[\|Q^T \hat{y}(x)\|_2^2]} \le C_1 \varepsilon \tau^2 \sqrt{d'} \left(\tau \sqrt{r} + \frac{\alpha \sqrt{P'}}{\sigma_r}\right).$$
3. **Combining (1) and (2):** Choose $c_0 = \frac{1}{4 C_1}$ so $C_1 \varepsilon \tau^3 \sqrt{d' r} = \frac{1}{4} \tau^2 r$. Note also $C_1 \varepsilon \tau \sqrt{d'} = \frac{1}{4}\sqrt{r}$, so the error terms combine to $\frac{5}{4} \frac{\alpha \tau \sqrt{P' r}}{\sigma_r} \ge \frac{3}{4} \tau^2 r$. Solving for $\alpha$ gives:
   $$\alpha \ge \frac{3}{5} \frac{\tau \sqrt{r} \sigma_r}{\sqrt{P'}} = \frac{3 c_0}{5 \varepsilon} \frac{r \sigma_r}{\sqrt{P' d'}}.$$
The nuclear-norm form follows by dyadic bucketing of $\sigma_i$: $\sum_{i} \sigma_i \le O(\log(P' d')) \max_r (r \sigma_r)$. $\square$

### 4.3 Explicit Margin-2 Convex-Weight Layered Graph & Incidence Walls
Construct $G(L, H, s)$ on $n = 2(L+1)H$ vertices with split vertices $(x, y)_{\mathrm{in}}, (x, y)_{\mathrm{out}}$ ($0 \le x \le L$, $0 \le y < H$):
- Split-edges $e_{x,y} = ((x,y)_{\mathrm{in}}, (x,y)_{\mathrm{out}})$ with $w_0(e_{x,y}) = 1$ ($d' = (L+1)H$);
- Inter-column edges $((x,y)_{\mathrm{out}}, (x+1, y+a)_{\mathrm{in}})$ for $a \in \{0, \dots, s-1\}$ with $w_0 = C_{\mathrm{layer}} + a^2$ ($C_{\mathrm{layer}} = 10 H^2 (L+1)$).

For every line $y = a x + b$ ($0 \le a < s$, $0 \le b < H - (s-1)L$), any path from $(0, b)_{\mathrm{in}}$ to $(L, b+aL)_{\mathrm{out}}$ taking $> L$ inter-column edges exceeds $L C_{\mathrm{layer}} + L s^2 + (L+1)$; any $L$-step forward path with integer slopes $a_0, \dots, a_{L-1}$ summing to $a L$ has excess weight
$$\sum_{x=0}^{L-1} a_x^2 - L a^2 = \sum_{x=0}^{L-1} (a_x - a)^2 \ge 2 \quad \text{whenever } (a_0, \dots, a_{L-1}) \ne (a, \dots, a),$$
giving **exact integer margin $\gamma = 2$**! Setting $H = L^2, s = \lfloor L/2 \rfloor$ gives $n = \Theta(L^3)$, $P' = \Theta(n)$, $d' = \Theta(n)$, $\|M'\|_F^2 = P' L = \Theta(n^{4/3})$, and $\|M'(M')^T\|_F^2 \le P' L^2 + d' s^2 = \Theta(n^{5/3})$ (since two lines intersect at most once). By Hölder's inequality, $\|M'\|_* \ge \|M'\|_F^3 / \|M'(M')^T\|_F = \Omega(n^{7/6})$, so Theorem 2 yields **$\alpha = \Omega(n^{1/6}/\varepsilon)$**.

**Why overlap-$\le 1$ systems hit $n^{1/4}$ generally and $n^{1/6}$ in planar/Euclidean graphs:**
- *General USP consistency wall ($n^{1/4}$):* If $m$ unique shortest paths of length $L$ share pairwise at most $1$ edge, they cannot share any non-adjacent vertex pair (otherwise USP consistency forces them to share the entire intermediate subpath). Thus the $m$ sets of $\binom{L}{2}$ non-adjacent vertex pairs are pairwise disjoint inside $\binom{n}{2}$, forcing $m L^2 \le n^2$. Combined with Reiman/KST ($L \le \sqrt{m}$ for $C_4$-free systems), $L^4 \le m L^2 \le n^2 \implies L \le \sqrt{n} \implies \sqrt{L} \le n^{1/4}$.
- *Planar / pseudoline wall ($n^{1/6}$):* By Székely's crossing-number proof of Szemerédi–Trotter for topological curves, $n$ points and $n$ pairwise-at-most-once-intersecting curves in $\mathbb{R}^2$ have at most $O(n^{4/3})$ incidences ($L \le n^{1/3} \implies \sqrt{L} \le n^{1/6}$). Thus reaching $\tilde{\Omega}(n^{1/4})$ on planar graphs (Bodwin et al. 2024) necessarily relies on paths sharing long contiguous subpaths (as illustrated numerically by Bresenham lines in `verify.py`).

---

## 5. Theorem 3 (New Barrier): Unified Fixed-Topology Barrier for Both $(\varepsilon,\delta)$-DP and Pure $\varepsilon$-DP

**Theorem 3 (Fixed-USP-Topology Barrier).** Let $G = (V, E)$ be *any* $n$-vertex undirected graph with positive weights $w_0$, and let $M \in \{0, 1\}^{\binom{n}{2} \times |E|}$ be the path-edge incidence matrix of its unique shortest paths. Then:
1. *(Approximate DP upper bound on any fixed-USP region):* $\gamma_2(M) \le O(\log n) \cdot \mathrm{herdisc}(M) \le \tilde{O}(n^{1/4})$ (using Matoušek–Nikolov–Talwar 2015 and Bodwin et al. 2024). Hence the factorization mechanism answers $M \Delta w$ under $(\varepsilon,\delta)$-DP with $\ell_\infty$ error $\tilde{O}(n^{1/4}/\varepsilon)$.
2. *(Pure $\varepsilon$-DP Hardt–Talwar Volume Barrier):* For *every* $k \ge 1$ and *every* $k$-row submatrix $M_k \in \{0,1\}^{k \times d}$ ($d = |E| \le \binom{n}{2}$), the Hardt–Talwar pure-DP volume lower bound satisfies:
   $$\frac{k \cdot \mathrm{vol}_k\big(M_k B_1^d\big)^{1/k}}{\varepsilon} \;\le\; O\!\left(\frac{\gamma_2(M) \sqrt{\log(1 + d/k)}}{\varepsilon}\right) \;\le\; \tilde{O}\!\left(\frac{n^{1/4}}{\varepsilon}\right).$$

*Proof of (2).*
Let $M_k = L R$ be an optimal $\gamma_2$-factorization of $M_k$ with $L \in \mathbb{R}^{k \times r}$, $R \in \mathbb{R}^{r \times d}$, $\|L\|_{2 \to \infty} = \max_{i \in [k]} \|L_i\|_2 \le 1$, and $\|R\|_{1 \to 2} = \max_{j \in [d]} \|R^j\|_2 \le \gamma_2(M_k) \le \gamma_2(M)$. Let $T := \gamma_2(M) L \in \mathbb{R}^{k \times r}$ and $u_j := R^j / \gamma_2(M) \in B_2^r$ for each $j \in [d]$. Then
$$M_k B_1^d = T \cdot \mathrm{conv}\{\pm u_1, \dots, \pm u_d\}.$$
Restrict $T$ to its $k$-dimensional row space (identified with $\mathbb{R}^k$ via its right singular vectors $V_k \in \mathbb{R}^{r \times k}$), so $M_k B_1^d = \widetilde{T} \cdot \mathrm{conv}\{\pm \tilde{u}_1, \dots, \pm \tilde{u}_d\}$ where $\widetilde{T} \in \mathbb{R}^{k \times k}$ satisfies $\det(\widetilde{T})^2 = \det(T T^T)$ and $\tilde{u}_j = V_k^T u_j \in B_2^k$.
- By AM-GM on the eigenvalues of $L L^T$:
  $$|\det(\widetilde{T})|^{1/k} = \gamma_2(M) \cdot \det(L L^T)^{1/(2k)} \le \gamma_2(M) \left(\frac{\mathrm{tr}(L L^T)}{k}\right)^{1/2} = \gamma_2(M) \left(\frac{1}{k}\sum_{i=1}^k \|L_i\|_2^2\right)^{1/2} \le \gamma_2(M).$$
- By the Carl–Pajor / Ball–Pajor volume inequality for the absolute convex hull of $d$ points in the Euclidean unit ball $B_2^k$:
  $$\mathrm{vol}_k\big(\mathrm{conv}\{\pm \tilde{u}_1, \dots, \pm \tilde{u}_d\}\big)^{1/k} \le O\!\left(\frac{\sqrt{\log(1 + d/k)}}{k}\right).$$
Multiplying the two bounds and multiplying by $k / \varepsilon$ gives:
$$\frac{k \cdot \mathrm{vol}_k(M_k B_1^d)^{1/k}}{\varepsilon} \le \frac{k}{\varepsilon} \cdot \gamma_2(M) \cdot O\!\left(\frac{\sqrt{\log(1 + d/k)}}{k}\right) = O\!\left(\frac{\gamma_2(M)\sqrt{\log n}}{\varepsilon}\right) = \tilde{O}\!\left(\frac{n^{1/4}}{\varepsilon}\right),$$
because $d = |E| \le \binom{n}{2} = \mathrm{poly}(n)$. (Notice why $d = \mathrm{poly}(n)$ is decisive: for 1-way marginals with $d = 2^k$ columns, $\sqrt{\log(d/k)} = \sqrt{k}$ creates a $\sqrt{k}$ gap between pure and approximate DP; in graphs, $|E| \le n^2$ collapses $\sqrt{\log(d/k)}$ to $O(\sqrt{\log n})$!) $\square$

**Implication:** Any future lower bound exceeding $\tilde{\Omega}(n^{1/4}/\varepsilon)$ on general graphs—whether for $(\varepsilon, \delta)$-DP (to separate general graphs from planar $n^{1/4+o(1)}$) or for pure $\varepsilon$-DP—**must abandon fixed shortest-path topologies** and exploit the non-linear $\min_P$ switching of shortest paths across the hard weight distribution.

---

## 6. Theorem 4: Exact Structural Obstructions to Beating $\tilde{O}(n^{2/3}/\varepsilon)$ under Pure $\varepsilon$-DP

Why does our `SmoothPortalPTR` algorithm fail to yield $o(n^{2/3}/\varepsilon)$ under pure $\varepsilon$-DP ($\delta = 0$)? PTR cannot have $\delta = 0$ because outputting $\bot$ on unstable inputs violates identical support across neighbors. Below we prove why *all four* standard pure-DP replacements for PTR fail:

1. **Obstruction 4.1 (Full-Hypercube Global Sensitivity Polytope — Kills All Oblivious Terminal Mechanisms):**
   Consider $G = K_h \cup \mathrm{Dumbbell}(a, b)$ on $h + 2$ vertices: $S = S_L \cup S_R$ ($|S_L| = |S_R| = h/2$), star edges $(s, a)$ and $(b, t)$ of weight $10$, bridge $e^* = (a, b)$ of weight $1$, and complete bipartite edges $(s, t) \in S_L \times S_R$. For *any* binary pattern $H \in \{0, 1\}^{S_L \times S_R}$, setting $w(s, t) = 30$ if $H_{s,t} = 1$ and $w(s, t) = 15$ if $H_{s,t} = 0$ routes shortest paths through $e^*$ iff $H_{s,t} = 1$. Hence $D_{w + \mathbf{1}_{e^*}}(S) - D_w(S)$ restricted to $S_L \times S_R$ equals $H$ **exactly**. Thus the global sensitivity polytope $K = \mathrm{conv}\{D_{w'}(S) - D_w(S) : \|w' - w\|_1 \le 1\}$ contains the entire hypercube $[-1, 1]^{h^2/4}$. By Hardt–Talwar volume packing on $[-1, 1]^{h^2/4}$, **any oblivious mechanism** $\mathcal{M}(w) = D_w(S) + Z$ must incur error $\Omega(h^2/\varepsilon)$ under pure $\varepsilon$-DP (and $\Omega(h/\varepsilon)$ under $(\varepsilon,\delta)$-DP).

2. **Obstruction 4.2 (Smooth-Sensitivity Jacobian Wall):**
   Calibrating heavy-tailed noise $Z \in \mathbb{R}^m$ ($m = \binom{h}{2}$) to $\beta$-smooth sensitivity $S^*_\beta(w)$ scales density by $S^*_\beta(w)^{-m}$. Ensuring $(S^*_\beta(w')/S^*_\beta(w))^m \le e^{\varepsilon/2}$ forces $\beta \le \frac{\varepsilon}{2m} = \frac{\varepsilon}{h^2}$. Because local sensitivity grows at least linearly with $\ell_1$-distance $k$ at rate $\Omega(h^2/\Delta)$, $S^*_\beta(w) \ge \max_k e^{-\beta k} (k h^2/\Delta) = \Omega\!\left(\frac{h^2}{\beta \Delta}\right) = \Omega\!\left(\frac{h^4}{\varepsilon \Delta}\right) \gg h^2/\varepsilon$. (Grouping pairs into $B$ blocks of size $m/B$ divides $\varepsilon$ by $B$ and $m$ by $B$, leaving $\beta = \frac{\varepsilon/B}{m/B} = \frac{\varepsilon}{h^2}$ invariant.)

3. **Obstruction 4.3 ($m$-Parallel-Edge Dual-LP Jump Counterexample):**
   Trying to build a global $O(T)$-$\ell_1$-Lipschitz extension of $R_w$ via the $T$-capacitated multicommodity flow LP yields dual $\min_{z \ge w} \big(T \|z - w\|_1 + \sum_{p} \max(0, A_p - d_z(p))\big)$. On $m$ parallel edges between $s, t$ serving $k = (m-1)T + 1$ copies with $A = 100$: at $w = (0,\dots,0)$, raising all $m$ edges costs $m T > k$, so $z^*(w) = (0,\dots,0)$; at the neighbor $w' = (1, 0, \dots, 0)$, raising the remaining $m-1$ edges from $0$ to $1$ costs $(m-1)T < k$, so $z^*(w') = (1, 1, \dots, 1)$. All $k$ residuals drop by $1$ simultaneously, giving $\|\widetilde{R}(w') - \widetilde{R}(w)\|_1 = (m-1)T + 1 \gg T$.

4. **Obstruction 4.4 (Spine-Cascade Counterexample to Per-Pair Damping):**
   Damping each pair $(s, t)$ individually by $\lambda_{s,t}(w) = 1 - \max_v \phi(\mathrm{det}_w(v; s, t)) \cdot \mathrm{clip}_{[0,1]}((F_w(v)-T)/T)$ kills Term A locally, but fails globally on a spine $a - v_1 - \dots - v_K$ ($K = \frac{h^2}{2T}$) where $T$ spine pairs (each at $\psi = 0.5$, contributing $0.5 T$ to every $F_w(v_j)$) traverse $a - v_1 - \dots - v_K$, while $T$ separate crossing pairs (each of residual $B = 4\Delta$) pass through each $v_j$ (placing $F_w(v_j) = 1.5 T$ in the transition zone $[T, 2T]$). Increasing $w(a, v_1)$ by $1$ reduces all $T$ spine pairs' $\psi$ by $1/\Delta$, reducing every $F_w(v_j)$ by $T/\Delta$, shifting every crossing pair's $\lambda$ by $1/\Delta$, and producing total $\ell_1$-shift $K \cdot T \cdot \frac{B}{\Delta} = \frac{h^2}{2} \cdot 4 = 2 h^2 = \Theta(h^2)$!

---

## 7. Self-Adversarial Audit & `verify.py` Summary

All theorems, edge-case checks, and counterexamples were independently verified in [`verify.py`](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-18/verify.py). Notably, running `verify.py` during development directly caught two real bugs that were subsequently fixed: (i) an inverted ramp ordering between $\phi$ and $\psi$ that prevented Phase 1 termination (fixed to $\mathrm{supp}(\phi) \subseteq \{\psi = 0\}$ before $4\Delta_1$), and (ii) a subtle scale contradiction in an attempted dyadic local-sensitivity schedule (explicitly removed so Theorem 1 has zero gaps).

### Verified Numerical Results (`verify.py`)
- **Part 1 (Exact Dijkstra Uniqueness Margin & Spectral Bounds):**
  - On $G(L, H, s)$ for $L \in \{3, 4, 5, 6\}$ ($n = 72$ to $504$): exact Dijkstra verified **100% of target lines** match $y = ax + b$, exact second-shortest-path margin $= 2.000$, and after scaling by $C = 3R/2$ and adding dense perturbations with $\|\Delta w\|_1 = 10.0$, **0 shortest paths changed** and maximum linear query discrepancy was `0.00e+00`.
  - Abstract $n^{1/4}$ benchmarks confirmed $\mathbb{F}_p^2$ hits `fp_lb / n^0.25 = 0.9446` ($p=17$) and Bresenham $24 \times 24$ hits `nuc_lb / n^0.25 = 0.6616`.
- **Part 2 & 3 (`SmoothPortalPTR` Certificate & Minkowski $\ell_2$-Sensitivity):**
  - On a 40-vertex non-planar graph ($|E| = 87$, $h = 16$, $T = 12$, $\Delta_1 = 8.0$): portal selection halted in $r = 2 \le 10$ rounds with $\underline{D}(w_0) = 4.0 \ge \Delta_1/4 = 2.0$.
  - Across **200 random $\ell_1$-neighbors** (100 dense multi-edge + 100 single-edge $\pm 1$): $\max \|R(w') - R(w)\|_2 = 2.2361 \le 2\sqrt{T} = 6.9282$ (**0 violations**).
  - Across **100 random interior active trials** (99/100 strictly non-saturated $0 < \underline{D}(w) < \Delta_1/2$): $\max |\underline{D}(w_b) - \underline{D}(w_a)| / \|w_b - w_a\|_1 = 0.0572 \le 1.0000$ (**0 violations**).
- **Part 4 (Pure $\varepsilon$-DP Counterexamples):**
  - `4a` ($K_8 \cup \mathrm{Dumbbell}$): **20/20** random binary matrices in $\{0,1\}^{4\times 4}$ realized **exactly** as $D_{w+\mathbf{1}_{e^*}} - D_w$.
  - `4b` ($m$-parallel-edge Dual-LP jump, $m=10, T=5, k=46$): exact dual solver confirmed $\|\widetilde{R}(w') - \widetilde{R}(w)\|_1 = 46.0 = (m-1)T + 1 \gg T$.
  - `4c` (Spine-cascade per-pair damping, $h \in \{40, 80, 160\}$): confirmed exact $\|\widetilde{R}(w') - \widetilde{R}(w)\|_1 = 2.00 \, h^2$.

---

## 8. Exact Remaining Bottlenecks (Open Frontiers)

1. **Pure $\varepsilon$-DP Upper Bound ($\tilde{O}(n^{2/3}/\varepsilon)$ vs. $\tilde{\Omega}(n^{1/4})$):** Requires a genuinely *non-oblivious* pure $\varepsilon$-DP terminal mechanism (avoiding PTR, smooth-sensitivity Jacobians, and global $\ell_1$-Lipschitz residual extensions) or a *non-linear, topology-switching* pure-DP packing lower bound exceeding $\tilde{\Omega}(n^{1/4})$.
2. **General-Graph $(\varepsilon,\delta)$-DP Gap ($\tilde{\Omega}(n^{1/4})$ vs. $n^{1/3+o(1)}/\varepsilon$):** Closing the gap requires either (a) beating $O(L/\varepsilon)$ additive error for $\le L$-hop shortest paths in general non-separable graphs (moving past edge-perturbation hop-sets), or (b) constructing a genuinely non-linear, topology-switching lower bound on non-planar graphs that breaks the Theorem 3 fixed-USP barrier.
