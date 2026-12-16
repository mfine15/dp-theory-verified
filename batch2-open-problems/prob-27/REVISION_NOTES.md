# Revision Notes: Batch-2 Open Problem #27 (Round 2 Response to `REFEREE_FABLE.md`)

All **P0**, **P1**, and **P2** findings from `REFEREE_FABLE.md` have been addressed in `SOLUTION.md` and `verify.py`. `REFEREE_FABLE.md` itself was left completely untouched.

---

## P0 Fixes (Priority, Attribution & Verification Suite)

### P0-1. Reframing Novelty (Removing False Priority Claim)
- **Referee finding:** Prior work already closed the $k^{1+\Omega(1)}$ and $d^{1/2+\Omega(1)}$ gaps with $O(1)$ ratio in polynomial time: Chaturvedi–Nguyen–Xu (`arXiv:2009.01220`) for $k$-means and Dupré la Tour–Henzinger–Saulpic (`arXiv:2406.11649`, Lemma F.1) for general $(k,z)$-clustering ($O(k\sqrt{d}\cdot\mathrm{polylog}(n/\delta)/\varepsilon)$ in $k^{O(1)}\cdot n\log^2 n$ time).
- **Fix applied (`SOLUTION.md`, Title, Executive Summary, §1):** Removed all claims of "closing the polynomial gaps." Reframed the entire document around the surviving, narrower contribution: achieving **explicit small multiplicative constants** ($2w^*+1+\eta \approx 4.44$ for Euclidean $k$-median and $4w^*+1+\eta \approx 15.67$ for Euclidean $k$-means) in **continuous high-dimensional Euclidean space** $B_2^d(1)$ with linear-in-$k$ and $O(k\sqrt{d\log(1/\delta)}/\varepsilon)$ dimension-dependent additive error in polynomial time—via constant-radius JL clipping, exact volume-cancellation lattice sampling, ring-net submodular refinement, and a parallel DP-PGD $k$-median lift that avoids the $2^z$ loss of Dupré la Tour et al. Resolved $\theta$ explicitly in the literature table for `2406.11649` (Lemma F.1).

### P0-2. Crediting Gupta–Ligett–McSherry–Roth–Talwar (SODA'10) in Theorem 2.3
- **Referee finding:** Theorem 2.3 ("Cumulative-Hazard Supermartingale Privacy Theorem") is the GLMRT (SODA'10, `0903.4510`, Thms 6.3 & 8.3) argument, already transferred to clustering by Jones–Nguyen–Nguyen (Lemma 4.1), Chaturvedi–Nguyen–Xu (Lemma 6.2), and Dupré la Tour et al. (Lemma F.2).
- **Fix applied (`SOLUTION.md`, Executive Summary, §1, Theorem 2.3, §6):** Renamed and reframed Theorem 2.3 as a self-contained restatement and slight sharpening ($1/(1-e^{-1}) \approx 1.58$ vs. $e-1 \approx 1.72$) of GLMRT (SODA'10, Theorems 6.3 & 8.3), extended to history-dependent base measures $\pi_j$. Explicitly credited GLMRT (`0903.4510`), Chaturvedi–Nguyen–Zakynthinou (`2005.14717`), Jones–Nguyen–Nguyen (`2008.12388`, Lemma 4.1), Chaturvedi–Nguyen–Xu (`2009.01220`, Lemma 6.2), and Dupré la Tour et al. (`2406.11649`, Lemma F.2).

### P0-3. Crediting Jones–Nguyen–Nguyen (`2008.12388`, Lemma 4.7) for $2w^*+1$ & Pipeline
- **Referee finding:** JNN Lemma 4.7 already obtains $(2M + 1 + (M+1)O(\varepsilon))\mathrm{OPT}$ (quoting $6.35$ in the introduction) with the same small-to-large coverage and bicriteria-snapping pipeline in finite metrics. Also `"~10^4"` was unsourced.
- **Fix applied (`SOLUTION.md`, Executive Summary, §1, Stage 3):** Explicitly stated JNN's $2M+1 + O(\alpha)$ bound (and $6.35$ quote) in the summary, table, and Stage 3, clearly explaining our exact delta (lifting JNN's finite-metric pipeline to continuous high-dimensional Euclidean space $B_2^d(1)$ with $O(k\sqrt{d\log(1/\delta)}/\varepsilon)$ additive error and adding the companion $4w^*+1+\eta$ Euclidean $k$-means bound). Removed the unsourced `"~10^4"` remark.

### P0-4. Crediting Peter–Tsfadia–Ullman (COLT'24, Thm 7.5) in Theorem 2
- **Referee finding:** PTU (`2307.07604`, Theorem 7.5) already establishes $\xi \ge 2^{-O(z)}\cdot k\sqrt{d/\lambda^{2/z}}/\log^{1.5}(kd/(\beta\lambda^{2/z}))$ (giving the exact $\gamma^{-1/p}$ scaling up to $\log^{1.5}$).
- **Fix applied (`SOLUTION.md`, Executive Summary, §1, §4):** Explicitly stated PTU Theorem 7.5 in the summary, literature table, and Section 4 introduction, explaining plainly that Theorem 2 removes the $\log^{1.5}$ factor, makes $1/\varepsilon$ explicit, and provides a short self-contained Gaussian Stein-identity proof under stronger parameter requirements on $n, d, \delta, \gamma$.

### P0-5. Rebuilding `verify.py` (Tests 2, 3, 4, 5, 6)
- **P0-5(a) Test 4 ($k$-means lift returning all zeros):** *(Note: Round-1 revision was insufficient — see **Round-2 Polish Summary, R2-P1-1** below for the rebuilt Test 4 with genuine $\sup_{n_j}$ $\sqrt{d}$ scaling for $k$-means, $n_j = \lceil 4\sqrt{d/\rho}\rceil$ beats-zero scaling for $k$-median, fitted log-log slopes near $0.5$, and data-free negative controls.)*
- **P0-5(b) & (c) Test 5 (seed dependence, junk ablations, honest labeling):**
  - Renamed and clearly documented Test 5 as a **Scaled-Down 4-Stage Pipeline Prototype & Negative-Control Ablations** (explicitly stating prototype parameters: $d=24, d_0=2, d'=10$, 6 scales $[2..0.0625]$ so $8 r_{\min} = 0.5$ separates clusters, paper's $T_q = 2^q\cdot 2\theta_1$ grid, $\varepsilon = 5.0 \le \ln(1/\delta) = 9.21$, exact multiplicity-grouped multiset evaluation so Stages 1a and 2 operate in the genuine signal $\gg$ noise regime, and prototype DP-PGD step cap $T_{\mathrm{cap}}=300$ preserving exact $(\varepsilon,\delta)$-DP).
  - Ran **40 paired seeds (`2026..2065`)** across all 4 ablation variants (`full`, `junk1`, `junk2`, `both_junk`) plus standalone Stage 1a and Stage 2 controls, and 10-seed imbalanced ($4:3:2:1$) and collocated ($\mathrm{OPT}=0$) benchmarks (all counts and support sizes printed explicitly — see P2-12 & P2-13 below):
    - **$k$-Means (40 seeds, $n = 24{,}000{,}000$ on $12$ distinct points):** Full pipeline **40/40**, Stage-1a-junk **39/40**, Stage-2-junk **28/40**, Both-junk **9/40**; Stage 1a standalone **39/40 vs. 0/40**; Stage 2 standalone **40/40 vs. 0/40**.
    - **$k$-Median (40 seeds, $n = 2{,}160{,}000$ on $12$ distinct points):** Full pipeline **40/40**, Stage-1a-junk **39/40**, Stage-2-junk **25/40**, Both-junk **7/40**; Stage 1a standalone **39/40 vs. 0/40**; Stage 2 standalone **39/40 vs. 0/40**.
    - *(Honest disclosure: on this low-dimensional $d'=10$ prototype, Stage 2 alone recovers from random Stage 1a centers so full-pipeline `junk1` passes 39/40; the standalone Stage 1a control 39/40 vs. 0/40 is the stage-specific evidence for Stage 1a.)*
    - **Imbalanced $4:3:2:1$ ($k=4$, 10 seeds):** $k$-Means ($n=36{,}000{,}000$ on $12$ distinct pts) **10/10 vs. 2/10**; $k$-Median ($n=4{,}500{,}000$ on $12$ distinct pts) **10/10 vs. 3/10**.
    - **Collocated $\mathrm{OPT}=0$ ($k=4$, 10 seeds):** $k$-Means ($n=14{,}400{,}000$ on $4$ distinct pts) **9/10 vs. 1/10**; $k$-Median ($n=1{,}800{,}000$ on $4$ distinct pts) **10/10 vs. 4/10**.
- **P0-5(d) Test 3 power control:** Added an exact $O(K)$ hit-once hockey-stick test across three $(\varepsilon, \delta)$ pairs verifying valid $0 < D_{e^\varepsilon}(P\|Q) \le \delta$ and **asserting** negative-control detection of violations under modest $\varepsilon_0$ inflation (**2.8×–4.0×**).
- **P0-5(e) Test 2 active clipping & Test 6 valid witness:** Added an active-clipping test in Test 2 (`R=1.5, d'=4`, **158 clipped points**, strictly positive clipping distortion `2.44e-2` for $p=1$ and `1.20e-2` for $p=2$, verifying Lemma 2.1(2)'s repaired 1-Lipschitz bound under active clipping). Replaced Test 6's invalid `y = ±1` example with the valid $4a \pm 1$ witness ($\mathrm{OPT}_2 = 2k > 0$, ratio $\to 4$).

---

## P1 Fixes (Mathematical Repairs & Literature Accuracy)

### P1-1. Explicit $\varepsilon$ Range in Theorem 1 & Theorem 2.4
- **Fix applied (`SOLUTION.md`, Executive Summary, Theorems 2.3 & 2.4, §3):** Clarified that privacy holds for all $\varepsilon > 0, \delta \in (0, 1)$, while the stated utility bounds hold for **$\varepsilon \in (0, \ln(1/\delta)]$** (with $\delta \in (0, 1/2)$). Proved explicitly in Theorem 2.3 and Theorem 2.4 that $\varepsilon \le \ln(1/\delta)$ guarantees $\varepsilon/B_\delta < 1$ (so $\varepsilon_0 = \Theta(\varepsilon/(M\log(1/\delta)))$), $1/\sqrt{\rho} = \Theta(\sqrt{\ln(1/\delta)}/\varepsilon)$, and $\log(1/\delta)/\varepsilon \ge 1$ (absorbing the fixed $+1$ and $+2$ terms cleanly).

### P1-2. Ring-Net Existence Repair (Stage 2)
- **Fix applied (`SOLUTION.md`, Stage 2; verified in `verify.py` Test 1e):** Changed the ring-net intersection ball from $B_2^{d'}(c, r_\ell)$ to **$B_2^{d'}(c, r_\ell + \rho_\ell/2)$**, so the nearest lattice point $u$ to $c_m^*$ with $\|u - c_m^*\|_2 \le \rho_\ell/2$ always satisfies $\|u - c_j\|_2 \le r_\ell + \rho_\ell/2$ and lies inside the ball. Updated the Lemma 2.2 packing bound with $c = 10\Gamma/\eta^p + 1/2$ (absorbed by $(50\Gamma/\eta^p)^{d'}$), and extended Stage 2's scales to $L_2 = \lceil \log_2(320\max(\hat{n},k)/\eta)\rceil$ so the $D_m \le r_{L_2}$ residual is $< 1$ unconditionally for all $\eta \in (0, 1/4)$.

### P1-3. Gaussian Tail Bound Repair in Theorem 2.4(1)
- **Fix applied (`SOLUTION.md`, Theorem 2.4(1); `verify.py` Test 4 & Test 5):** Corrected $\tau := 4\sigma_n\sqrt{2\ln(8m/\beta)}$ so $\tau/4 = \sigma_n\sqrt{2\ln(8m/\beta)}$ matches the Gaussian tail $\Pr[|\nu_j| > \tau/4] \le \beta/(4m)$ and union bound $\Pr[E_1^c] \le \beta/4 < \beta/2$. Unified exact zCDP parameterization $\rho = (\sqrt{\ln(1/\delta)+\varepsilon}-\sqrt{\ln(1/\delta)})^2$ across both items of Theorem 2.4.

### P1-4. Lemma 2.1(2) $k$-Median Gap Repair
- **Fix applied (`SOLUTION.md`, Lemma 2.1; verified in `verify.py` Test 2):** Replaced the $p=2$-only $\Pi C^*$ step with the 1-Lipschitz projection of optimal projected cluster centers $u_1, \dots, u_k$ of $\Pi P_1^*, \dots, \Pi P_k^*$: $\mathrm{OPT}_{k,p}(\tilde{Y}) \le \sum_j \sum_{i \in P_j^*} \|\mathrm{Proj}_{B(5)}(\Pi x_i) - \mathrm{Proj}_{B(5)}(u_j)\|_2^p \le \mathrm{cost}_2^p(\Pi X; \mathcal{P}^*) \le (1+\eta)\mathrm{OPT}_{k,p}(X)$, which holds uniformly for both $p=1$ and $p=2$ without needing event $E$.

### P1-5. Theorem 2 Hypotheses, $\gamma$ Range, Adjacency & Constant Slip
- **Fix applied (`SOLUTION.md`, Executive Summary & §4):**
  - Replaced the false implication from $\delta \le 1/(200n^2)$ with the explicit sufficient hypothesis **$\delta \ln(1/\delta) \le \frac{c_\delta \varepsilon}{\sqrt{d}}$**.
  - Added the explicit range **$1 \le \gamma \le (c_\gamma \sqrt{d}/\varepsilon)^p$** ensuring $m = \lfloor r\sqrt{d_2}/(4\varepsilon)\rfloor \ge 1$.
  - Harmonized all hypotheses between Executive Summary and Section 4 ($d \ge C_0 \log(k/\varepsilon)$, $\varepsilon \in (0, 1]$, $\gamma$, $\delta$).
  - Stated Theorem 2 cleanly for **substitution adjacency** and noted add/remove adjacency follows up to universal constants via $(2\varepsilon, (1+e^\varepsilon)\delta)$.
  - Fixed the Step 3 constant slip to the exact $\frac{2}{9}$ (from $\|\hat{\mu}_a - \mu_a\|_2^2 \le 9/4$ on $E_{\mathrm{good}}$), yielding $\frac{m}{16}|S_{\mathrm{zero}}| \ge \frac{m}{72}\sum_{a \notin S_{\mathrm{one}}}\|\hat{\mu}_a - \mu_a\|_2^2$ and cleanly bounding the $E_{\mathrm{good}}^c$ tail via Cauchy–Schwarz so no $-1$ remainder term is needed.

### P1-6. §5.2 Retitled & Valid Witness Replaced
- **Fix applied (`SOLUTION.md`, §5.2; `verify.py` Test 6):** Retitled §5.2 to *"Limitations of Our Analysis & Obstacles to $\gamma = w^* + \eta$"*. Replaced the invalid $y = \pm 1, C^* = \{\pm 2\}$ example with the valid $1$-D witness $4a \pm 1$ ($a=1,\dots,k$, $\mathrm{OPT}_2 = 2k > 0$, bicriteria cells $\{3\}, \{4a+1, 4a+3\}, \{4k+1\}$ giving $\sum V_r < \mathrm{OPT}_2$ and $\sum n_r d(\mu_r, C^*)^2 / \mathrm{OPT}_2 = 4 - 3/k \to 4$), explicitly noting it demonstrates sharpness of Stage 3's intermediate inequality rather than a lower bound on the pipeline. Properly qualified the FORC'26 (`2602.17488`) $\ell_2$ coreset hardness at $\alpha = \Theta(1/d^2)$ as context rather than a barrier to constant-$\eta$ clustering.

### P1-7. Regime-Qualified Comparison to $k\log^2 n$
- **Fix applied (`SOLUTION.md`, Executive Summary):** *(Corrected further in Round-2 Polish **R2-P1-3** below: the base-$2$ bounds $25$ and $69$ constrain $k/\beta$, not $k$, so at $\beta=0.05$ they are $k \le 1$ and $k \le 3$; and at matched failure probability $\beta = n^{-c}$, our Stage 1a term is larger than CNX's $k\log^2 n$ by $\log\log n$ for every $k$.)*

### P1-8. Updated 2026 Non-Private Baselines & Citations
- **Fix applied (`SOLUTION.md`, Executive Summary, §1, §6):** Updated $k$-median baselines to Byrka et al. (`2610.31229`, $w^* = 1.71955 \implies \gamma_1 \approx \mathbf{4.44}$) and Cohen-Addad et al. (`2503.10972`, $w^* = 2+\epsilon \implies \gamma_1 = 5+\eta$) alongside STOC'22 ($2.406 \implies 5.82$); updated $k$-means baselines to Byrka et al. (`2610.31229`, $w^* = 11/3+\epsilon \implies \gamma_2 \approx \mathbf{15.67}$), Anand et al. (`2607.14654`, $w^* = 3+\ln 2+\epsilon \approx 3.694 \implies \gamma_2 \approx 15.78$), and Charikar et al. (STOC'26, $w^* = 4+\epsilon \implies \gamma_2 = 17+\eta$) alongside STOC'22 ($5.912 \implies 24.65$). Replaced the uncited `"(4+ε) dual-fitting solvers"` phrase with exact citations.

### P1-9. Literature Table Corrections & Full Verified References
- **Fix applied (`SOLUTION.md`, §1 & §6):**
  - Fixed Cohen-Addad et al. KDD'22 (`2206.08646`) to $O(d^{3/2}\log n)\cdot\mathrm{OPT} + O(kd^2\log^2 n/\varepsilon^2)$.
  - Fixed Jones–Nguyen–Nguyen (`2008.12388`) to finite-metric $k$-median $2M+1+O(\alpha)$ ($6.35$ quoted) and Euclidean $k$-means $\tilde{O}((k\log n + d^{0.51}k^{1.01})/\varepsilon)$.
  - Fixed Ghazi–Kumar–Manurangsi (`2008.08007`) to report Theorem 13: $w^*(1+\alpha)$ with $\tilde{O}(k\sqrt{d}/\varepsilon) + k^{O_\alpha(1)}/\varepsilon$ (near-optimal whenever $d \ge \mathrm{poly}_\alpha(k)$).
  - Fixed Kaplan–Stemmer (`1804.08001`) to $\tilde{O}((k^{1.01}d^{0.51} + k^{1.5})/\varepsilon)$.
  - Fixed Dupré la Tour et al. (`2406.11649`) to list BOTH Lemma F.1 ($O(1)$, $O(k\sqrt{d}\cdot\mathrm{polylog}(n/\delta)/\varepsilon)$) and Theorem 1 ($w^*(1+\alpha)$ for $k$-means, $w^*(2^z+\alpha)$ in general).
  - Updated Epasto–Mukherjee–Zhong (`2307.07449`) to **AISTATS'26 (PMLR 300)** and Cohen et al. (`2608.27896`) to **NeurIPS'26** with $\tilde{O}(k^{2.5}\sqrt{d})$ at constant $\varepsilon$.
  - Dropped the unconfirmed `"Oral"` label from Cohen-Addad et al. NeurIPS'22 (`9lQmaKMxIUD`).
  - Added missing entries: GLMRT (SODA'10, `0903.4510`), Chaturvedi–Nguyen–Zakynthinou (`2005.14717`), Nguyen (`2009.13317`), and all 2025–2026 non-private baselines. Added a full Section 6 References list with verified titles.

---

## P2 Fixes (All 11 Smaller Corrections)

1. **P2-1 (Worst-case sampler & real-RAM note):** Replaced zero-bucket rejection sampling with exact deterministic lexicographic unranking (Lemma 2.2(4), verified in `verify.py` Test 1d) so Stage 1a runs in **worst-case** polynomial time; added an explicit real-RAM arithmetic model note for $e^{\varepsilon_0 q}$.
2. **P2-2 (Boundary mismatch $d(z, C) = 8r_\ell$):** Changed $\mathcal{E}_\ell(C)$ consistently to strict inequality $d(z, C) > 8r_\ell$, matching the closed-ball exclusion $\Lambda_{r_\ell} \setminus \bigcup_{c \in C} B_2^{d_0'}(c, 8r_\ell)$ identically in both `SOLUTION.md` and `verify.py` Test 3.
3. **P2-3 ($C_0 \subset B_2^{d_0'}(5)$):** Replaced with the true bound on the good event: since $T \ge 2\theta_1$, every chosen $z_j$ has $\mathrm{val}(z_j, r_j) \ge \theta_1 > 0$, hence $\|z_j\|_2 \le 5 + r_j \le 15$ ($C_0 \subset B_2^{d_0'}(15)$) and $d_m \le 20 < 160 = 16 r_0$.
4. **P2-4 (Binary search termination):** Eliminated circularity between $Q$ and $\theta_1$ by setting $Q := \lceil \log_2(\hat{n}+1)\rceil$, $B := \lceil \log_2(Q+2)\rceil$, initializing $C_0 \leftarrow \{0\}$, and looping `while lo <= hi` (`hi <- q - 1` on finished, `lo <- q + 1` otherwise), guaranteeing $q = Q$ is tested if all prior midpoints fail and $C_0$ is always defined.
5. **P2-5 ($\Gamma$ constant & reverse OPT bound):** Proved $\mathrm{OPT}_{k,p}(X) \le \frac{1+\eta}{1-\eta-2\eta^3}\mathrm{OPT}_{k,p}(\tilde{Y}) \le \frac{40}{23}\mathrm{OPT}_{k,p}(\tilde{Y})$ directly in Lemma 2.1(3), applied the 1-Lipschitz projection trick in Stage 1b, and set $\Gamma := 5\Gamma_0 + 1$ (valid for all $\eta \in (0, 1/4)$ without rescaling).
6. **P2-6 (Substitution adjacency parameters):** Explicitly stated the halved parameters $(\varepsilon', \delta') = (\varepsilon/2, \delta/(1+e^{\varepsilon/2}))$ in Preliminaries, Theorem 1, and Section 3.
7. **P2-7 (History-dependent $\pi_j$ in Theorem 2.3):** Generalized Theorem 2.3 to allow data-independent, history-dependent base measures $\pi_j(\cdot \mid h_{j-1})$, directly supporting Stage 1a's scale-dependent $\pi_\ell$.
8. **P2-8 ($\log(1/\delta_1)$):** Kept $\log((\log\log n)/\delta)$ explicit in the Stage 1a term of Theorem 1, Executive Summary, and the literature table (rather than writing $O(\log(1/\delta))$ for constant $\delta$).
9. **P2-9 ($1/\beta$ runtime & $|\mathcal{F}|$ practicality caveat):** Included $1/\beta$ explicitly in Stage 1a and overall runtime bounds, and added an explicit caveat in both Theorem 1 and Stage 2 noting that $\log_{10}|\mathcal{F}| \approx 6{,}000$ ($p=1$) / $8{,}800$ ($p=2$) at $\eta = 0.1, k = 10, C_{\mathrm{JL}} = 1$.
10. **P2-10 (Failure probability accounting):** Added a complete failure-probability budget table in Section 3 summing strictly to $\le \beta$, including an explicit $\beta/8$ allocation (and $O(\log(1/\beta))$ repetition boosting) for randomized black-box solvers $\mathcal{B}$.
11. **P2-11 (Draft prose in Theorem 2 proof):** Rewrote Section 4 cleanly, removing all informal draft phrases (`"Wait: could two centers..."`, `"Crucial pigeonhole check!"`, `"!!"`, and the mid-parenthesis replacement in Step 2).


---

# Round-2 Polish Summary (Response to `REFEREE_FABLE_R2.md`)

All **3 P1** items and all **14 P2** items from `REFEREE_FABLE_R2.md` have been resolved in `SOLUTION.md` and `verify.py`. Neither `REFEREE_FABLE.md` nor `REFEREE_FABLE_R2.md` was modified.

## P1 Fixes (3 / 3)

1. **R2-P1-1 (Test 4 genuine $\sqrt{d}$ scaling, beats-zero $k$-median at $d=640$, & data-free negative controls)** — `verify.py` lines 893–1061 (`test_theorem_2_4_lifting`), `REVISION_NOTES.md`:
   - **$k$-Means ($p=2$, worst-case $\sup_{n_j}$, lines 905–966):** Sweeps cluster size $n_j$ on a grid around $\sqrt{d/\rho}$ across $d \in \{160, 640, 2560, 10240\}$ ($\varepsilon = 2.0, \delta = 10^{-4}, \beta = 0.05, k = 2, \tau = 43.4$), measuring $\sup_{n_j} \mathrm{excess}(d, n_j)$:
     - $d = 160$ ($n_j = 61$): `sup_ex = 50.08`, `sup_ex/sqrt(d) = 3.959`, `ratio = 1.305`
     - $d = 640$ ($n_j = 81$): `sup_ex = 105.39`, `sup_ex/sqrt(d) = 4.166`, `ratio = 1.373`
     - $d = 2560$ ($n_j = 161$): `sup_ex = 215.48`, `sup_ex/sqrt(d) = 4.259`, `ratio = 1.403`
     - $d = 10240$ ($n_j = 484$): `sup_ex = 428.92`, `sup_ex/sqrt(d) = 4.239`, `ratio = 1.397`
     - Fitted log-log slope = **`0.516`** (asserted in `[0.42, 0.58]`), flat normalized band `[1.305, 1.403]` (max/min = $1.075 < 1.35$). Also verifies distinct-point active non-zero centers (`vec_norm > 0.4`), `lift < 0.25 * zero`, and data-free control (`nodata >= 0.95 * zero`) for $d \in \{40, 160, 640\}$.
   - **$k$-Median ($p=1$, exact DP-PGD with `T_cap=None`, lines 968–1043):** Uses $n_j = \max(30, \lceil 4\sqrt{d/\rho}\rceil)$ across $d \in \{10, 40, 160, 640\}$ (so $T \in \{133, 129, 129, 129\}$ is exact and signal $\gg$ noise at every $d$):
     - $d = 10$ ($n_j = 41$): `lift = 3.21` (`ratio = 0.334`), `zero = 57.09`, `nodata = 61.34`, `lift/zero = 0.056`, `cos = 0.998`
     - $d = 40$ ($n_j = 81$): `lift = 5.57` (`ratio = 0.290`), `zero = 110.84`, `nodata = 123.81`, `lift/zero = 0.050`, `cos = 0.998`
     - $d = 160$ ($n_j = 162$): `lift = 11.39` (`ratio = 0.297`), `zero = 222.14`, `nodata = 255.32`, `lift/zero = 0.051`, `cos = 0.998`
     - $d = 640$ ($n_j = 323$): `lift = 23.57` (`ratio = 0.307`), `zero = 441.96`, `nodata = 506.04`, `lift/zero = 0.053`, `cos = 0.998`
     - Fitted log-log slope = **`0.483`** (asserted in `[0.42, 0.58]`), flat normalized band `[0.290, 0.334]`, beats outputting zeros by **~18–20×** at every $d$ including $d=640$, and asserts `nodata > 0.95 * zero`.
   - **Negative-control mutation checks (verified synchronously):**
     - Mutating Test 4's $k$-median lift to receive empty/no data immediately **FAILS** (`AssertionError: k-Median lift failed to strictly beat zero at d=10: lift=60.77, zero=57.09`).
     - Inflating $\sigma_s$ by $(d/160)^{0.25}$ in Test 4's $k$-means lift immediately **FAILS** (`AssertionError: k-Means sup_n log-log slope off 0.5: 0.764`).

2. **R2-P1-2 (Crediting GKM'20, Nguyen'20, & BST'14 for lossless $k$-median lift)** — `SOLUTION.md` lines 17, 47, 68, 71, 213–215, 546:
   - Explicitly credited **Ghazi–Kumar–Manurangsi** (`2008.08007`, Appendix D.1, Algorithm 10 & Corollary 55), **Nguyen** (`2009.13317`, Theorem 4, step 5), and **Bassily–Smith–Thakurta** (FOCS'14, `arXiv:1405.7085`, added to §6 References at line 546) for lifting $k$-median without a $2^z$ loss via private convex ERM. Scoped Theorem 2.4(2)'s contribution specifically to the sharper explicit logarithmic factors ($O(R(m\sqrt{d\log(1/\delta)} + m\sqrt{\log(m/\beta)\log(1/\delta)})/\varepsilon)$ in place of $\sqrt{d}\cdot\mathrm{polylog}(n/(\delta\beta))/\varepsilon$) and the self-contained parallel analysis covering empty and collocated clusters.

3. **R2-P1-3 (Chaturvedi–Nguyen–Xu $k\log^2 n$ comparison & failure-probability disclosure)** — `SOLUTION.md` line 18:
   - Corrected the base-$2$ bounds to $k/\beta < 25$ ($n=10^6$) and $k/\beta < 69$ ($n=10^9$), noting this gives $k \le 12$ and $k \le 34$ for $\beta < 1/2$, and only $k \le 1$ and $k \le 3$ at $\beta = 0.05$.
   - Explicitly disclosed that CNX Theorem 1.1 holds with failure probability polynomially small in $n$, and at matched failure probability $\beta = n^{-c}$ we have $\log(k/\beta) = \Theta(\log n)$, making our Stage 1a term larger than CNX's $k\log^2 n$ by $\log\log n$ (plus $\log((\log\log n)/\delta)$ vs. $\log(1/\delta)$) for **every** $k$, with only the $\eta$ prefactor trading against Stage 2's $\eta^{-2}$ term.

## P2 Fixes (14 / 14)

1. **P2-1 (Lemma 2.1(3) regression & $\eta \le 1/4$):** `SOLUTION.md` lines 103, 112, 141, 365 — changed Lemma 2.1 to $\eta \in (0, 1/4]$ and Item (3) to **every finite center set $\tilde{C} \subset \mathbb{R}^{d'}$** (matching Stage 1b's application to $C_0 \subset B_2^{d_0'}(15)$ at $\eta_0 = 1/4$).
2. **P2-2 (Theorem 2.4(2) high-probability proof):** `SOLUTION.md` lines 252–259 — fixed the $\chi^2_{Td}$ Laurent–Massart bound to $2d\sigma^2 + \frac{3\sigma^2\ln(4m/\beta)}{T}$ (via $2\sqrt{Tdu} \le Td + u$, failure prob $\le \frac{\beta}{4m}$), and added the explicit case split on $u = \ln(4m/\beta) \le T^2 d$ (absorbing the leftover term into $3R\sqrt{u/(2\rho)}$) vs. $u > T^2 d$ (using the deterministic bound $2R\hat{n} \le 2R\sqrt{dT/(2\rho)} \le R\sqrt{d/\rho} + R\sqrt{u/\rho}$ via $dT < \sqrt{du} \le (d+u)/2$).
3. **P2-3 (High-probability & expected runtime + keeping $\rho\hat{n}^2(n+m)$):** `SOLUTION.md` lines 41, 229, 440–446 — replaced `"Worst-Case Runtime"` for the overall algorithm with `"Runtime (High-Probability & Expected)"` (noting $\hat{n}$ contains unbounded Laplace noise while subroutines conditioned on $\hat{n}$ run in worst-case polynomial time), replaced the looser $O(nd + \varepsilon^2\hat{n}^3)$ with $O((n+m)d + \rho\hat{n}^2(n+m))$, and showed $\rho\hat{n}^2 = O(\rho n^2 + \log^2(1/\beta)/\log(1/\delta))$ has no $\mathrm{poly}(1/\varepsilon)$ blowup as $\varepsilon \to 0$.
4. **P2-4 (Boosting expected-ratio black-box solver $\mathcal{B}$):** `SOLUTION.md` lines 412, 444 — updated repetition count to $\lceil \frac{1+\eta}{\eta}\ln(8/\beta)\rceil = O(\log(1/\beta)/\eta)$ via Markov's inequality for expected-ratio solvers (such as Byrka et al. `2610.31229`).
5. **P2-5 (Theorem 2 expected-cost vs. PTU probability-$\beta$):** `SOLUTION.md` lines 50, 452 — explicitly disclosed that Theorem 2 requires an expected-cost guarantee whereas PTU Theorem 7.5 excludes algorithms succeeding even with probability $\beta$.
6. **P2-6 (Theorem 2 open balls & $\varepsilon \in (0, 2]$ for add/remove):** `SOLUTION.md` lines 51, 455, 461, 466–468, 490–494, 505–508 — replaced closed $1/4$-balls with strictly disjoint **open** balls $B_2^{d_1,\circ}(v_a, 1/4)$, and proved Theorem 2 directly for $\varepsilon \in (0, 2]$ using $\sinh(\varepsilon) < 2\varepsilon$ and $m = \lfloor r\sqrt{d_2}/(6\varepsilon)\rfloor$ ($c_\gamma = 1/18000$), so add/remove $\varepsilon \in (0, 1]$ maps to $2\varepsilon \in (0, 2]$ squarely inside the theorem's range.
7. **P2-7 (Three small items):**
   - Colexicographic unranking: `SOLUTION.md` lines 16, 45, 153, 167, 312, 441 and `verify.py` lines 9, 261, 336.
   - Private count $\hat{n}$ in §5.1 ($r_L = \eta/\hat{n}$ with $(\varepsilon/4,0)$-DP count release): `SOLUTION.md` lines 524–527.
   - `"Optimal up to \sqrt{\log(1/\delta)}"` in Theorem 2.4 / Stage 4: `SOLUTION.md` lines 47, 213–214, 278, 429 and `verify.py` lines 20, 763.
8. **P2-8 (Dupré la Tour et al. table row):** `SOLUTION.md` line 76 — corrected `"Thm 1"` to `"Informal Thm 1.1 (Thm 4.3 / Cor 4.4)"` and added its Table 1 additive error $\tilde{O}((k^{O_\alpha(1)} + k\sqrt{d})/\varepsilon)$.
9. **P2-9 (Nguyen table row):** `SOLUTION.md` line 71 — corrected additive error to $\mathrm{poly}(k/\alpha)^{O(\log(1/\alpha)/\alpha^2)} \cdot \tilde{O}(d/\varepsilon)$.
10. **P2-10 (Ghazi–Kumar–Manurangsi in "Honest Positioning"):** `SOLUTION.md` line 12 — explicitly stated GKM Theorem 13's stronger $w^*(1+\alpha)$ ratio at $\tilde{O}(k\sqrt{d}/\varepsilon)$ additive error whenever $d \ge \mathrm{poly}_\alpha(k)$, clarifying that our result holds uniformly for all $(k, d)$.
11. **P2-11 (Jones–Nguyen–Nguyen Lemma 5.3 for $k$-means):** `SOLUTION.md` lines 12, 16, 69, 418 — cited JNN Lemma 5.3 ($O(2^{p-1}M(1+\alpha)^p)$) beside our $4w^*+1+\eta$ claim, attributing our contribution to the explicit constant via Stage 3's Pythagorean step.
12. **P2-12 (Complete ablation reporting in Test 5):** `REVISION_NOTES.md` lines 30–32 & `verify.py` lines 1361–1367 — reported all four pipeline ablations (`full=40/40, junk1=39/40, junk2=28/40 & 25/40, both_junk=9/40 & 7/40`) and explicitly noted that Stage 2 alone recovers from random Stage 1a in the low-dimensional $d'=10$ prototype, so the standalone SRF-MP vs. random control (`39/40` vs. `0/40`) provides the stage-specific evidence for Stage 1a.
13. **P2-13 (Disclosed scale in Test 5):** `verify.py` lines 1361, 1419 & `REVISION_NOTES.md` lines 30–34 — explicitly printed and documented total multiplicity $n$ and distinct support point counts for every Test 5 benchmark (`n=24,000,000` / `2,160,000` on `12` distinct points; imbalanced `36,000,000` / `4,500,000` on `12` distinct points; collocated `14,400,000` / `1,800,000` on `4` distinct points).
14. **P2-14 (Test 2 actually tests Lemma 2.1's tail & moment bounds):** `verify.py` lines 395–534 — added exact composite-Simpson quadrature verifying $\Pr[\chi^2_{d'} > 2.25 d'] \le e^{-0.15 d'}$, $\Pr[\chi^2_{d'} > 3.0625 d'] \le e^{-0.35 d'}$, and $\mathbb{E}[(Z/d')^{p/2}\mathbf{1}_{\{Z > 3.0625 d'\}}] \le \sqrt{3}e^{-0.175 d'}$ for $d' \in \{2, 4, 8, 16, 32\}$ and $p \in \{1, 2\}$, plus a $10{,}000$-draw Monte Carlo cross-check at $d'=4$ (`145` tail hits: `p1=0.0275, p2=0.0523` matching exact `0.0296, 0.0566 <= 0.8601`), while cleanly scoping the active-clipping `R=1.5, d'=4` check (`n_clipped=20`) to the 1-Lipschitz inequality without the arbitrary `< 0.25` threshold.

## Verification Status
- `python3 verify.py`: **EXIT CODE 0** (`21.8s`, all 6 verification suites pass).
- Test 4 negative-control mutations (no-data $k$-median lift; $(d/160)^{0.25}$-inflated $\sigma_s$ $k$-means lift): **both caught immediately with `AssertionError`**.
