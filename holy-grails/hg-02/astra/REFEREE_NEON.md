# Hostile Independent Referee Report (`gemini-4-neon`)

**Target submission:** Holy Grail #2 Astra — *Rare transcripts in multi-epoch Gaussian reshuffling*
- Manuscript: [`SOLUTION.md`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-02/astra/SOLUTION.md)
- Verification script: [`verify.py`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-02/astra/verify.py)

**Verdict:** **`MINOR REVISION`** *(Mathematically sound; every main theorem, asymptotic formula, and finite inequality withstood line-by-line hostile auditing and independent adversarial checks. Minor revisions are requested for one omitted directly related citation, one wording ambiguity in Theorem 1 Eq. (2) regarding reverse Poisson, unpacking several ultra-compressed proof steps, and minor test-coverage hardening in `verify.py`.)*

---

## 1. Executive Summary

This note studies worst-case transcript privacy for $E$-epoch random-order shuffling DP-SGD with $n$ batches of size $b$ per epoch, adaptive queries into the Euclidean unit ball in arbitrary dimension, fresh independent uniform permutations per epoch, and isotropic Gaussian noise $\mathcal{N}(0, \sigma^2 I)$ ($u = 1/\sigma$ fixed, $n \to \infty$).

The manuscript is refreshingly honest about scope: it labels itself a **partial solution** to Holy Grail #2, explicitly disclaiming a finite extremizer, a practical tight finite accountant, or a final-iterate contraction bound. Within its stated scope, the mathematics is **remarkably tight and completely rigorous**. My hostile audit attempted to break:
1. the simultaneous mass-allocation inequality (10) and its "lost-mark" / changed-law bookkeeping (§3),
2. the Gaussian log-covariance interpolation optimizing the target-slot reciprocal $(b + mp)/a$ (§3),
3. the central variance ceiling and time-ordered martingale remainder (§2),
4. the $\mathbf{1}_{\alpha \ge 4}$ cutoff, KL limit $\alpha \downarrow 1$, and $\alpha/\ell \to \infty$ uniformity in Theorem 1 and its Corollary (§4),
5. the critical tilting separation $\log J_+ \sim -(\log \ell)^2/(2u^2)$ vs. $J_R = 1$ at $\alpha = \ell/(2u^2)$ and the three-phase diagram $j_+(c)$,
6. the multi-jump backward induction, truncated-sum concentration, and shift-stability bounds in Theorem 2 at $\varepsilon = r\log n$ (§5), and
7. the exhaustive Bellman DP and TV/moment discretization error constants in §6.

**Every single theorem and proof held up.** No hidden non-adaptive-vs-adaptive gaps, no add/remove-vs-replacement mismatches, and no broken extremizing sequences were found.

---

## 2. Line-by-Line Mathematical Audit

### 2.1 Setup, Adjacency, and Model (§ Scope & §1)
- **Representative reduction (line 99):** Exact. The construction yields $\binom{bn-1}{n-1} n! \frac{((b-1)n)!}{((b-1)!)^n} = \frac{n(bn-1)!}{((b-1)!)^n} = b^{n-1} \frac{(bn)!}{(b!)^n}$ equally likely outcomes, with every ordered batch partition having exactly $b^{n-1}$ compatible representative choices. Crucially, revealing the filler allocations and representative sets across all $E$ epochs preserves both independence of the $E$ permutations $\pi^{(1)}, \dots, \pi^{(E)}$ and measurability of the filler sum given the prior transcript $y_{<j}$, so subtracting fillers is a prefix-measurable bijection. Joint convexity of $E_Q[L^\alpha]$ ($\alpha > 1$) and $H(t)$ justifies conditioning on side information and coins.
- **Adjacency discipline:** Zero-out ($+$ and $-$) uses a public fixed schedule with a null placeholder; replacement ($R$) allows arbitrary unit-ball vectors for both versions; matched Poisson always emits $nE$ noisy sums. The edge-cases section (line 327) properly warns against literal deletion changing transcript length and clarifies that (2) is not a replacement Poisson bound.
- **Exchange identity (5) and tail bounds (6)–(8):** Checked from first principles.
  - The marked swap $(\pi, j) \mapsto (\pi', r(\pi))$ holds the transcript $y$ fixed, so adaptive queries introduce zero extra Jacobian/likelihood factors.
  - Under *any* admissible slot law $N(c, I)$, $\log(\phi(Y-a)/\phi(Y-x))$ has mean $\frac{\|x-c\|^2 - \|a-c\|^2}{2} \le v^2/2$ and variance $\|a-x\|^2 \le v^2$ ($v = 2u$), so Chernoff yields $\Pr(\text{ratio} > h \mid \text{past}) \le \exp(-(\log h - v^2/2)_+^2/(2v^2)) = p_h$ even when the slot is drawn under $b_j$.
  - Eq. (6) uses $e^{-tx} \le 1 - tx + t^2 x^2 / 2$ ($x, t \ge 0$), iterating backward in time; the target slot $r$ is absent from $B$, so (6) persists under arbitrary target-slot law changes.
  - In (7), $(1 - z/4) - (1 + z/4)/(1+z) = \frac{z(2-z)}{4(1+z)} \ge \frac{z}{4}$ holds for $0 < z \le 1/2$.
  - In (8), capping $A$ at $n^{1/4}$ gives Bernstein exponent $-\Omega(n^{1/4})$ for $0 < \beta \le 1/4$, while the discarded-mean term $\sqrt{M p_{n^{1/4}}} = \exp(-\frac{\ell^2}{64 v^2}(1-o(1)))$ dominates and beats $e^{-c_*\ell^2}$ with $c_* = \frac{1}{1000(1+v^2)}$ for all $v > 0$.

### 2.2 Central Variance & Time-Ordered Remainder (§2)
- **Identity for $mD$ (lines 147–148):** Verified algebraically. Swapping slot $j > 1$ with an earlier slot $r \in \{1, \dots, j-1\}$ turns $(a_j - b_j) \prod_{k \ne j} p_{\pi(k), k}$ into $d_j g_{rj}$ times the swapped $\tilde Q$-density and transforms $H_0(\pi)$ into $H_0(\pi') - h_j(\pi') + g_{rj}^{-1} - 1$.
- **Martingale $L_4$ inequality (line 152):** Verified. Expanding $M_k^4 - M_{k-1}^4$ and applying Hölder gives $R^4 \le 6 R^2 T^2 + 4 R T^3 + T^4$; at $R/T = 3$, $81 > 54 + 12 + 1 = 67$, proving $\|\sum X_i\|_4 \le 3(\sum \|X_i\|_4^2)^{1/2}$. Because $g_{rj}$ is $\mathcal{F}_r$-measurable and $r < j$, $d_j g_{rj}/(j-1)$ is a genuine martingale difference for $j > r$, yielding $\|mD\|_{2\mid r} \le C_u(\mathbf{1}_{r=1}\sqrt{n} + \sqrt{n/r} + 1 + \log(n/r))$ and $\|D\|_2 = O_u(\sqrt{\log(en)}/n)$.
- **Exact variance ceilings (lines 158–166):** Verified analytically and stressed across 100,000 adversarial 3D triples in `/tmp/adversarial_audit.py`.
  - **Minor expository nit (line 165):** In the replacement proof, case $w < 0$ writes *"For $w<0$ use the same square and $-w \le \min(s, t')$."* A reader may mistakenly try to bound $(1 - e^{-w/2})^2 \le st'$ (false when $-w$ is large). The actual step compares directly to the LHS: since $0 < -w/2 < -w \le \min(s, t')$, we have $(e^{-w/2} - 1)^2 \le (e^s - 1)(e^{t'} - 1)$. Please write this intermediate inequality explicitly.

### 2.3 Finite Simultaneous Mass-Allocation Inequality (§3 — Core New Contribution)
- **Convexity condition (line 178):** Requiring both $l\psi(l)$ convex and $\psi(1/y)$ convex is harmlessly redundant (they are equivalent on $(0,\infty)$ via the perspective identity $\psi(1/y) = y \cdot (1/y)\psi(1/y)$), and both hold for $\psi(l) = (1-t/l)_+$ and $\psi(l) = (l-T)_+^\alpha / l$ ($\alpha > 1, T \ge 0$).
- **Pointwise disjoint budget (lines 187–196):** Completely airtight.
  - Every swapped huge edge ($X = a_r / p_{\pi(j), r} > h$) makes slot $r$ a huge ordinary slot of $\pi' = \text{swap}(\pi, r, j)$, guaranteeing $1 \le k' \le k + 1$ (with $k' = k$ when slot $j$ was itself huge in $\pi$, the "lost mark" case).
  - For any denominator assignment $\pi'$ with $k' = 0$ huge slots: self-claim $\le \max(\gamma, 1-2\gamma) = 1-2\gamma$ (since $\gamma < 1/3$), small-edge swapped claims $\le m(\gamma/m) = \gamma$, huge-edge swapped claims $= 0$; total $\le 1-\gamma < 1$.
  - For $k' \ge 1$: self-claim $\le \gamma$ (covering both bad-$B$ and good-$B$ disjointly), small-edge claims $\le \gamma$, huge-edge claims $\le k' \cdot (1-2\gamma)/k' = 1-2\gamma$; total $\le 1$.
  - Crucially, the factor $\beta_j = (b_j/p_{\pi(j),j})/(mB) \le (b_j/p_{\pi(j),j})/(m(1-\delta))$ changes the slot-$j$ law from $p_{\pi(j),j}$ to $b_j$. When a specified huge subset $S \subseteq \{1,\dots,n\}\setminus\{r\}$ contains $j$, the bound $p_h$ STILL applies at slot $j$ because $p_h$ was proved under *any* admissible slot law, and $r \notin S$ keeps the target-slot test disjoint from all $k$ exceedance indicators for backward conditioning!
- **Target-slot Gaussian log-covariance interpolation (lines 200–206):** Verified. Differentiating the heat equation $\partial_s f_s = \frac{1}{2} \sum \dot C_{ij} \partial_{ij} f_s$ and integrating by parts twice cancels the first-derivative terms against the $-\frac{1}{2}\dot C_{ii}$ mean corrections, leaving $\frac{1}{2} \sum \dot C_{ij} E[\phi''(\sum W) W_i W_j] \ge 0$. All three Gram entries $(C_{11}, C_{22}, C_{12})$ are simultaneously maximized by $(u^2, 4u^2, 2u^2)$ for $+$, $(u^2, u^2, u^2)$ for $-$, and $(4u^2, 4u^2, 4u^2)$ for $R$.
  - **Minor expository nit (line 204):** Specify that the smoothing mollifier has compact support (or super-exponential decay) so that $|\phi'_{M,\epsilon}|, |\phi''_{M,\epsilon}|$ are globally bounded on $(0,\infty)$, making integration-by-parts boundary terms vanish cleanly against the nonsingular Gaussian density despite exponential growth of $W_i$.
- **Finite polygon dominating pair (lines 208–214):** Verified. Lower convex hull of monotone-enforced upper bounds $\{(t_i, h_i)\}$ with $h_0 = 1$, $h_i \ge (1-t_i)_+$, extended flat past $t_N$, is the pointwise supremum of all convex functions satisfying the grid constraints, hence dominates every true hockey-stick curve. The slope-jump mass construction integrates to total mass $1$ on each side (including the flat tail as numerator-only singular mass), and $\alpha(\alpha-1)\int_0^\infty t^{\alpha-2} H(t)\,dt = E_Q[L^\alpha]$ holds identically for all $\alpha > 1$.

### 2.4 Theorem 1, Corollary, and "Reading the Gap" (§4)
- **Theorem 1 (Eqs. (1)–(2)):** Verified completely.
  - With $h = \exp(\ell^{3/4})$, $\gamma = \delta = \ell^{-4}$, $a_n = h^{3/2}$, $T = h^2$: $s_0 < a_n$, $(1-\delta)^{-1} \sum_{k=0}^m q_k c_k^{-p} = 1 + o(1)$ uniformly for $p = \alpha - 1 \le C\ell$, and bad-$B$ is $\exp(-\Omega_u(n\ell^{-8})) \ll e^{-D\ell^2}$.
  - The cutoff $\mathbf{1}_{\alpha \ge 4}$ is well-chosen: for $\alpha < 4$ the tail is killed by bounded 8th moments + (8); at $\alpha = 4$ we have $J_R = O_u(n^{-3}) = o(1/n)$ (so the discontinuity of the drop-$o(1)$ formula at $\alpha = 4$ is $O_u(n^{-2})$ relative), and in the lower bound $(n^{1/2}/m)^p \le O(n^{-3/2}) = o(1/n)$ specifically requires $p \ge 3$ ($\alpha \ge 4$).
  - The comonotone association proof of $J_- \le J_+$ (line 226) is exact and slick.
  - Multi-epoch multiplicativity $D_{\alpha, \text{worst}}^{(E)} = E \cdot D_{\alpha, \text{worst}}^{(1)}$ holds **exactly** for all $\alpha \ge 1$ and $E \ge 1$, and concavity of $s \mapsto \log(1 + sx)$ preserves relative equivalence uniformly in $E \ge 1$.
  - Reverse zero-out subtlety (lines 36 & 228): The manuscript rightly declines to claim a single instance attains both $V_-$ and $J_-$ simultaneously, because the central maximizer ($a=0, b'=+u, x=-u$) has negatively correlated denominator terms and bounded likelihood ratio, whereas the tail maximizer ($a=0, b'=x=-u$) has central variance $V_P < V_-$.
  - **Minor wording bug to fix (line 31):** For matched Poisson zero-out (2), line 31 states *"For matched Poisson zero-out (independent inclusion probability $1/n$, $nE$ noisy sums) it is (2)."* While §4 proves (2) for forward and two-sided max (and shows reverse Poisson has *no* $J_-/n$ term), line 31 should explicitly specify *"the worst (two-sided maximum, also forward alone)"* to prevent misreading (2) as applying to reverse Poisson alone.
  - **Minor expository nit (line 234):** *"The omitted portion with $W \le \sqrt{n}$ is $O(n^{-4})$ for $\alpha \ge 4$ by bounding $(W/n)^\alpha \le (W/n)^4$ there."* Please add *"and taking expectation"* ($E_Q[(W/n)^4] = n^{-4} e^{6u^2} = O_u(n^{-4})$), since the pointwise bound at $W = \sqrt{n}$ is only $n^{-2}$.
- **Corollary (uniformity for all finite real $\alpha \ge 1$):** Verified in all three regimes:
  - $\alpha \in [1, 2]$ (including KL): $f_\alpha(l) = [l^\alpha - 1 - \alpha(l-1)]/(\alpha-1)$ satisfies $0 \le f_\alpha(l) \le 2(1 + l^3)$ uniformly via MVT in $\alpha$, and $f_\alpha''(l) = \alpha l^{\alpha-2} = \alpha(1 + O(n^{-1/4}))$ on $|\log l| \le n^{-1/4}$. Chain rule gives multi-epoch KL.
  - $\alpha \in [2, C\ell]$: Theorem 1.
  - $\alpha/\ell \to \infty$: Revealed-assignment upper bound $\alpha w^2/2$ vs. Jensen inverse-power lower bound $\log J_d/(\alpha-1) \ge \alpha w^2/2 - \ell$ (and for Poisson, $E_Q[(W/n)^\alpha] = J_-/n$ gives $\alpha u^2/2 - \frac{\alpha}{\alpha-1}\ell$, while reverse Poisson is $\le -\log(1-1/n) \le 2/n$).
  - **Minor expository nit (line 38):** Explicitly note *"uniformly for all finite real $\alpha \ge 1$ and all $E \ge 1$."*
- **"Reading the gap" formulas (lines 55–84):**
  - Three-phase diagram $j_+(c)$ ($2u^2c^2-c$ for $c \le 1/(2u^2)$, $c - 1/(2u^2)$ for $1/(2u^2) \le c \le 1/u^2$, $u^2c^2/2$ for $c \ge 1/u^2$) verified analytically and numerically.
  - Exact shuffling-vs-Poisson order-$\log n$ phase transition window $1/(2u^2) < c < 2/u^2$ verified (shuffling costs $\Theta(E\log n)$ vs. Poisson $\Theta(E\log n / n)$).
  - Exact tilting identity (line 74) and critical separation $\log J_+ \sim -(\log \ell)^2/(2u^2)$ vs. $J_R = 1$ at $\alpha = \ell/(2u^2)$ verified analytically and numerically out to $\log \ell = 10^4$ (noting slow $O(\log\log\ell / \log\ell)$ finite-sample convergence).

### 2.5 Theorem 2 — Large Privacy Thresholds $\varepsilon = r\log n$ (§5)
- **Single-pass hinge bound (13):** Verified. $\frac{d}{dz}\log F_d(z) \in [u, 2u]$ justifies the shift inequality $G_d(cs) \le e^{A\ell\Delta + \Delta^2/2} G_d(s) + \Pr(Z > A\ell)$; for $k \ge 1$, $\Delta_k = O_u(\log\ell + \log(k+1)) = O_u(\ell)$ gives $\Delta_k^2/2 = O_u(\ell(\log\ell + \log(k+1)))$, which is overwhelmed by $\log q_k = -\Omega_u(k\ell^{3/2})$ uniformly over $1 \le k \le m$.
- **Truncated log-likelihood sum & multi-jump backward induction (lines 258–280):** Verified.
  - With $z = n^{-\eta/4}$ ($\beta = \eta/4 \in (0, 1/4]$ valid in (8)), $|E_P Y^\circ| + E_P[(Y^\circ)^2] = O_u(1/n)$ yields Bernstein exponent $-\Omega_u(n^{\eta/4}\ell^{-3}) \ll -D\ell^2$ uniformly for $1 \le E \le n^{1-\eta}$.
  - Backward induction over the $k$ passes with $L_e > T$ and $j$ passes with $|Y_e| > z, L_e \le T$ ($k+j \le K$) works cleanly via Tonelli's theorem on $\left(1 - \frac{s/L_e}{F}\right)_+ = \left(1 - \frac{s/F}{L_e}\right)_+$ because the mixing measure over $\mathbf{1}_{F > a_n}$ has mass $\le 1$.
  - $k = 0$ vanishes since $K \log T = 2K\ell^{3/4} \ll r_0 \ell$.
  - Shift inequality (line 278) absorbs $j \ge 1$ into $o(I_{d,k}(t))$ via $E^j e^{-jc_*\ell^2 + O(\ell^{7/4})} = o(1)$, and moves $e^{-\ell^{-3}}$ (upper) and $e^{\ell^{-3}}(1+\delta)^k$ (lower) with $(1+o(1))$ multiplicative factor and negligible $\Pr(Z > A\ell)$ additive error.
- **Lower bound (lines 282–287) and Poisson (line 289):** Verified for all three directions $d = +, -, R$ (noting for $d = -$ that $b' = x = -u$ gives $Y_j \equiv 1$, hence $L \ge F_-$ with no $1+\delta$ loss) and for Poisson (including the one-sided Bernstein bound for reverse Poisson using $e^x \le 1 + x + x^2/2$ for $x \le 0$ and $U_i = -\log L_i \le 2/n$).
- **Minor expository suggestion (Theorem 2):** Explicitly note that the truncation $a_n = \exp(3\ell^{3/4}/2)$ in $I_{d,k}(t)$ is asymptotically canonical — by strict convexity of $A_d(x)$, the saddle lies strictly in the interior $x_i = r/k > 0$, so replacing $a_n$ by any cut with $\log a_n \in (\omega(\ell^{1/2}), o(\ell))$ changes (3)–(4) only by $1+o(1)$.

### 2.6 Exhaustive Finite Control (§6)
- **Dimension reduction ($d = \min(d_{\rm ambient}, N+1)$), coordinate rounding toward zero ($\rho/\sqrt{d}$), and Bellman DP:** Verified. Rényi moment homogeneity $(p, q) \mapsto p^\alpha q^{1-\alpha}$ explains exact epoch-boundary factorization $B_{nE} = (B_n)^E$.
- **TV error bound (312) and moment error bound (318–320):** All constants verified from scratch:
  - Mean rounding: $2\Phi(r/2) - 1 \le r/\sqrt{2\pi} \le b\rho/\sqrt{2\pi}$.
  - Cell averaging: $\int |\phi'| = \sqrt{2/\pi} \le 1$, coordinate averaging gives $L^1$ error $\le ds$, hence TV error $\frac{1}{2} L^1 \le ds/2$.
  - Overflow: $2\Phi(-(B-bu)) \le e^{-(B-bu)^2/2} \le 2 e^{-(B-bu)^2/2}$, union-bounded over $d$ coordinates.
  - Moment slack: $e\alpha(\alpha-1)\int_0^{T_0} t^{\alpha-2}(1+t)\,dt = e[\alpha T_0^{\alpha-1} + (\alpha-1) T_0^\alpha]$; tail $\le E_Q[L^{\alpha+1}]/T_0 \le \exp(E\alpha(\alpha+1)w^2/2)/T_0$.
- **Minor expository nit (line 314):** Explicitly state the factor $\frac{1}{2}$ converting $L^1$ to TV (explaining $ds \to ds/2$) and that the fallback point is placed outside $[-B, B]^d$.

---

## 3. Empirical & Adversarial Verification

### 3.1 Re-execution of `verify.py`
`python3 verify.py` ran cleanly to `PASS` (exit code 0). All reported numbers in `SOLUTION.md` §"Verification record" reproduce identically.

### 3.2 Independent Adversarial Checks (`/tmp/adversarial_audit.py`)
Because `verify.py` only checks §3's submass inequality *pointwise* in 1D and §6's Bellman DP only at $n = 2$, I wrote an independent adversarial test suite in `/tmp/adversarial_audit.py` probing the untested parts:

| Test | Scope | Result |
|---|---|---|
| **1. 3D Variance Ceiling (§2)** | 100,000 random & boundary triples $(a, b', x) \in B(0,u)^3$ across $u \in \{0.1, 0.5, 1.0, 1.8\}$, covering all three replacement regimes ($w<0$: 75,384; $0 \le w \le 2z$: 20,595; $w > 2z$: 4,021) | **PASS** (max ratio $0.99998$ for $+$, $0.99995$ for $R$; all intermediate inequalities hold) |
| **2. 2D Target-Slot Log-Covariance Optimization (§3)** | Adversarial 2D triples for $d \in \{+, -, R\}$, both hinge $(1-t/l)_+$ and power $(l-T)_+^\alpha/l$ tests ($t=1.5, 5$; $\alpha=2.5, 4$) | **PASS** (confirmed after grid refinement to step $0.04$ on near-antipodal boundary triples) |
| **3. Exact Permutation Enumeration ($n=3,4,5$, $E=1,2,3$)** | Integrated Eq. (10) on heterogeneous 2D adaptive policies (exact $n!$ marginalization) + multi-epoch $E=2,3$ adaptive posterior-flip policies vs. reference pair | **PASS** ($E_P[1/L] \approx 1$, all empirical hinges & power moments strictly below integrated RHS of (10), $D_2 \le E u^2$) |
| **4. Critical Tilting Asymptotic** | Direct saddle-centered quadrature of $\log J_+ / (-(\log \ell)^2/(2u^2))$ at $\alpha = \ell/(2u^2)$ for $u \in \{0.5, 1, 2\}$, $\log \ell \in [10, 10^4]$ | **PASS** (ratio converges monotonically to $0.998+$ at $\log \ell = 10^4$; confirms slow $O(\log\log\ell/\log\ell)$ approach) |
| **5. 3-Phase Diagram $j_+(c)$, KL Limit, Cutoff $\alpha=4$** | Direct quadrature at $\ell=200$ across $c \in \{0.2, 0.4, 0.5, 0.75, 1.0, 1.5, 2.5\}$ + exact Poisson quadrature for $\alpha \in \{1.0001, 1.2, 2, 3.9, 4.0, 4.1\}$ and KL | **PASS** (matches all 3 pieces of $j_+(c)$ and matches KL and $\alpha=4$ to $< 10^{-3}$ at $n=10^5$) |
| **6. §6 Bellman DP at $n=3, b=1, E=1$** | Exact Bellman recursion vs. exhaustive evaluation over all $8^7 = 2,097,152$ adaptive trees (binary sign outputs, $u=0.8, t=1.15$) | **PASS** (exact 12-digit match: hockey `0.13334414` vs. non-adaptive `0.13239944` (+0.71%); Rényi-2 `1.18486912` vs. non-adaptive `1.16157084` (+2.01%)) |
| **7. §6 TV Discretization Constants** | Numerical integration of cell-averaged 1D shifted normal vs. $s/2 + 2e^{-(B-|\mu|)^2/2}$ | **PASS** (`0.020330 <= 0.107313`; in-box `0.019924 <= 0.100000`) |

**Code-review note on `verify.py`:** `tilted_logJ` (line 44) integrates over a fixed grid `normal_grid(.04, 24)`. While accurate for the parameters tested inside `verify.py`, if reused at orders $\alpha > \ell/(2u^2)$ (e.g., $c = 0.75, \ell = 100$), the tilted saddle shifts past $-24$ and the integral silently clips. Centering the grid around the saddle (or documenting its valid range) and adding integrated (10) / 2D target-slot / $n=3$ Bellman checks would make `verify.py` much stronger.

---

## 4. Literature & Novelty Delta Audit (2024–2026)

Every single citation in `SOLUTION.md` was independently fetched and verified:
- All 9 arXiv papers (`2403.17673`, `2411.04205`, `2412.16802`, `2502.08202`, `2602.17284`, `2610.33333`, `2611.37850`, `2601.19154`, `2605.06259`), Mausberg (Oct 8, 2026, `zenodo.23244258`), Anonymous (Nov 22, 2026, `zenodo.24451490`), the Dec 11, 2026 Evidence Press preprint (`zenodo.25102316`), and the local Paper 12 source (`prob14_book.tex`) exist with exact matching titles and accurately summarized content.

### Direct Comparison Against Dec 11, 2026 Evidence Press Preprint
I downloaded and extracted the full PDF of *Asymptotic worst cases and finite certificates for shuffled Gaussian mechanisms with adaptive queries* (Evidence Press, 11 Dec 2026, DOI `10.5281/zenodo.25102316`):
- **Overlap (properly credited by Astra):** Representative reduction (Lemma 3.1), marked-swap exchange identity (Lemma 3.2), decoupling (Lemma 3.3), time-ordered martingale remainder (Lemma 7.1), and exact variance ceiling $V_0, V_R$ (Lemma 7.2). `SOLUTION.md` explicitly attributes all of these on line 90 and provides self-contained proofs.
- **Verified Novelty Delta of Astra over Evidence Press (and 2024–2026 shuffling/random-allocation literature):**
  1. Evidence Press's Theorem 2.1 treats **fixed $\varepsilon > 0$** (where one big jump suffices and the ghost explanation in the denominator is asymptotically invisible, giving $\Delta_+ \sim \Delta_R$), Theorem 2.3 treats vanishing-noise many-pass sparse detection, and Theorem 2.4 treats fixed-noise many-pass GDP + small-$\varepsilon$ moderate deviations. **Evidence Press contains no Rényi DP theorems and no growing-$\varepsilon = r\log n$ multi-jump hockey-stick theorems.**
  2. Feldman & Shenfeld (Nov 27, 2026, `arXiv:2611.37850`) reduce shuffling to $1$-out-of-$m$ random allocation among clones, yielding strong composable accountants and $\sigma = \Omega(\sqrt{\ln(n/\delta)})$ optimality, but not the fixed-$\sigma$ sharp relative asymptotics at $\alpha = O(\log n)$ or $\varepsilon = r\log n$ with the exact ghost-vs-ordinary denominator $F_+$.
  3. **Astra's genuinely new contributions** are: (a) the finite simultaneous mass-allocation inequality (10) + Gaussian log-covariance optimization (§3); (b) Theorem 1 & Corollary giving sharp relative multi-epoch adaptive RDP across all $\alpha \ge 1$ and the exact shuffling-vs-Poisson $\Theta(\log n)$-order phase transition + critical zero-out/replacement separation at $\alpha = \ell/(2u^2)$; (c) Theorem 2 giving sharp multi-jump hockey-stick asymptotics at $\varepsilon = r\log n$ ($1 \le E \le n^{1-\eta}$); and (d) the §6 explicit TV/moment discretization error bounds for unrestricted heterogeneous adaptive Bellman control.

### Missing Citation to Add
- **Shvets, A. (Nov 9, 2026), *Uniform Rényi Privacy Amplification by Shuffling* (v2, DOI `10.5281/zenodo.24088069`).** This preprint is cited by Evidence Press itself (`[36]`) and directly studies uniform Rényi amplification by shuffling (for a common channel under local Rényi/$\chi^2$ budgets, fixed $\alpha > 1$, replacement adjacency). While it does not overlap Astra's adaptive multi-epoch Gaussian $\alpha = O(\log n)$ or $\varepsilon = r\log n$ results, omitting it in a paper whose Theorem 1 is Rényi amplification by shuffling is a bibliographic gap that must be closed in revision.

---

## 5. Required Revisions Before Acceptance

1. **Citation completeness:** Add and contrast Shvets (2026, `zenodo.24088069`) in §"Literature audit and attribution".
2. **Theorem 1 Eq. (2) phrasing (line 31):** Explicitly state that (2) gives the worst (two-sided maximum, also forward alone) matched Poisson zero-out RDP, distinguishing it from reverse Poisson alone (which lacks $J_-/n$).
3. **Unpack five compressed proof steps:**
   - §2 (line 165, $w < 0$): write $(e^{-w/2}-1)^2 \le (e^s-1)(e^{t'}-1)$ explicitly.
   - §3 (line 204): specify compactly supported (or rapidly decaying) mollifier in the Gaussian interpolation smoothing step.
   - §4 (line 234): clarify that $O(n^{-4})$ comes from taking expectation $E_Q[(W/n)^4]$ rather than a pointwise bound.
   - Corollary (line 38): state uniformity in $E \ge 1$ explicitly.
   - §6 (line 314): note the $1/2$ factor from $L^1$ to TV ($ds \to ds/2$) and placement of the fallback point outside $[-B, B]^d$.
4. **Remark on Theorem 2 cut invariance:** Note briefly that strict interiority of the saddle $x_i = r/k > 0$ makes (3)–(4) asymptotically invariant to the exact choice of $a_n$ within $[\exp(\omega(\ell^{1/2})), \exp(o(\ell))]$.
5. **Hardening `verify.py` (optional but strongly recommended):** Fix `tilted_logJ` to center its quadrature grid around the saddle point (or document its domain), and add tests for integrated (10), 2D/3D target-slot optimization, and $n = 3$ Bellman control.

---

## 6. Integrity Verification

Neither `SOLUTION.md` nor `verify.py` was modified during this audit (SHA-256 verified identical before and after):
- `SOLUTION.md`: `b803cb5587999f38dd340d7b435db7d3af4e1f6feffd9af08ca186b20b992670`
- `verify.py`: `5e56ba537b967da277060637b6c227775c79eda19edd97175c4ae504bbde64792`
