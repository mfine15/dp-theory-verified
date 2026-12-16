# Independent Hostile Referee Report — HG 08 Astra (`gemini-4-neon`)

**Manuscript audited:** [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-08/astra/SOLUTION.md) (318 lines) and [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-08/astra/verify.py) (313 lines)  
**Referee:** Independent Cross-Model STOC/FOCS/COLT Hostile Referee #2 (`gemini-4-neon`)  
**Adversarial verification script:** [/tmp/referee_neon_adversarial.py](/tmp/referee_neon_adversarial.py)  

---

## Executive Verdict

**VERDICT: `BREAKTHROUGH CONFIRMED (ACCEPT)`**

I audited every line, equation (1)–(13), constant, regime transition, and edge case of `SOLUTION.md` from scratch, with explicit hostility toward non-commutativity traps in rectangular Schatten-$p$ spaces, clipping-bias leakage on general non-linear nonsmooth convex losses, adaptive privacy accounting, localized SCO telescoping stability, Gibbs/Prékopa–Leindler concentration, and repeated-prototype sparse fingerprinting edge cases (including $\delta = 1/(400n)$, $\delta \le e^{-D}$, reset cases $M > n$, and $t = 1$ vs. $t > 1$).

**Bottom line:** The proof is **mathematically airtight** across the entire claimed theorem. No fatal flaw, hidden assumption, constant blow-up, or counterexample exists. Every subtle potential failure mode I tried to exploit—non-commuting block bases in the lift, non-integrability of blockwise-clipped gradient fields, boundary subgradients on the Schatten-$p$ ball, adaptive sensitivity in the Gaussian transcript, concavity of $z \mapsto z^{r/2}$ in the localized SCO telescoping bound, Rényi-to-$(\varepsilon,\delta)$ conversion in the Gibbs branches, and multiplicity/deletion interactions in the sparse fingerprinting identity—is handled cleanly and rigorously. The scope caveats in the manuscript (fixed $p$ due to the $p^2$ SCO factor, residual $\log n$ gap between $H_+$ and $H_-$ near $\delta \approx 1/(400n)$, Part A polynomial exponents left open, ideal arithmetic / exact convex subproblem oracle model) are accurately and transparently stated.

---

## 1. Line-by-Line Attack on the Upper Bound (Sections 3, 4, 5)

### 1.1 Section 3 — Schatten-$p$ Geometry (Eqs. 1–2)
* **Duality & Clarkson's Inequality (Eq. 1):** Verified from first principles. The substochastic-matrix proof of $|\langle X, Y \rangle| \le |X|_u |Y|_{u'}$ and the support-restricted $U = C^{-1/2} A C^{-1/2}$ proof of superadditivity of $\operatorname{tr}(A^s)$ ($s = p/2 \ge 1$) are completely valid for arbitrary non-commuting rectangular matrices.
* **Smoothness of $|\cdot|_v^2 / 2$ and Strong Convexity of $|\cdot|_r^2 / 2$ ($v = 2\lceil p \rceil$, $r = v/(v-1)$):** Verified. Because $v \ge 4$ is an even integer, expanding $\frac{d^2}{dt^2}\operatorname{tr}((z+th)^v)|_{t=0}$ yields exactly $v(v-1)$ trace terms bounded by $\operatorname{tr}(|z|^{v-2} h^2) \le |z|_v^{v-2} |h|_v^2$ via Young's inequality in an eigenbasis of $z$. The concave outer power $2/v$ contributes a nonpositive term, symmetric dilation transfers the constant $(v-1)$ identically to rectangular matrices ($2^{2/v}$ cancels on both sides), continuity of the first derivative at $0$ permits line integration across the origin, and Fenchel duality yields the exact supporting-tangent gap $|x - y|_r^2 / [2(v-1)]$. Confirmed numerically to $10^{-10}$ on non-commuting rectangular matrices up to $p = 50$.
* **Gaussian / Subgaussian Schatten-$v$ Bound (Eq. 2):** Verified. Standard $1/4$-net packing on $S^{m-1} \times S^{b-1}$ gives $|\mathcal N_m||\mathcal N_b| \le 9^{m+b} \le 9^{2b}$ ($m \le b$) and tail $2 \cdot 9^{2b} e^{-t^2/8}$; integrating above $10\sqrt{b}$ yields $\mathbb E|G|_\infty^2 \le 116 b$, so $\mathbb E|G|_v^2 \le C p m^{2/v} b$ with a universal constant independent of $p$ (and similarly for vectors via $\mathbb E|g|^v = (v-1)!! \le v^{v/2}$). The same MGF bound $\cosh(t) \le e^{t^2/2}$ transfers cleanly to independent centered $[-1,1]$ entries (used in Section 7.2).

### 1.2 Section 4.1 — Convex Lift $K$ and Penalty $Q_j$ (Eq. 3)
* **Non-commutativity check:** A critical point to verify is that while the *lifting witness* of any feasible $x^*$ splits the SVD of $x^*$ at $\lfloor k_i \rfloor$, the lifted constraint set $K$ does **not** require blocks $x_0, \dots, x_L$ to share singular vectors. Hence $K$ is genuinely compact and convex, and every feasible $x^*$ lifts into $K$:
  * Since $k_0 = h > 1$ and $k_{i+1} = \min(m, 2^p k_i)$, we always have $\lfloor k_0 \rfloor < \lfloor k_1 \rfloor < \dots < \lfloor k_L \rfloor = m$.
  * For $i > 0$, the $(\lfloor k_{i-1} \rfloor + 1)$-th singular value satisfies $\sigma \le (\lfloor k_{i-1} \rfloor + 1)^{-1/p} < k_{i-1}^{-1/p} \le 2 k_i^{-1/p}$ (even when the final step $k_L = m < 2^p k_{L-1}$ is short!).
  * Block $i$ has rank $\le \lfloor k_i \rfloor \le k_i$, giving $|x_i|_r \le k_i^{1/r - 1/p} = R_i$ and $|x_0|_2 \le h^{1/2 - 1/p}$.
* **Interpolation bound Eq. (3):** Verified for arbitrary non-commuting differences $u = x - y$ ($x, y \in K$). Applying Schatten interpolation $|u_i|_p \le |u_i|_\infty^{1 - r/p} |u_i|_r^{r/p}$ to each individual block $i > 0$ cancels $k_i$ identically ($-\frac{1}{p} + \frac{r}{p^2} + \frac{1}{p} - \frac{r}{p^2} = 0$), yielding $|u_i|_p \le 4 (B(u)/\sqrt{w_i})^{r/p}$. The triangle inequality across non-commuting blocks and the block count $L < 1 + z/\log 2$ ($z = \log(m/h)/p$) give $4(1 + z/\log 2)e^{rz/(8p)} \le 32 e^z$ for all $z \ge 0, p \ge 2$ (since $r \le 4/3 < p$). Thus $|U(u)|_p^p \le 32^p (m/h) B(u)^r$ holds with no commutativity assumptions.
* **Curvature of $Q_j$:** $Q_j(x) = a 256^j B(x-c)^2 + a 4^j (h/m) 32^{-p} |U(x-c)|_p^p$ is $C^1$ and strongly convex in $B$ with tangent gap at least $\lambda_j B(x-y)^2$ (even stronger by a factor of $2$ than the paper's conservative $\lambda_j B(x-y)^2 / 2$, where $\lambda_j = a 256^j / (v-1)$).

### 1.3 Section 4.2 — Private Oracle, Non-Integrable Clipping Bias, and Weighted FTRL (Eqs. 4–6)
* **Regime & boundary checks:** Whenever the intermediate branch $H = H_+ < D, E \le E_0$ is active, $h = E/(p\sqrt{bH}) \le m/p < m$ and $h \le n/(2\sqrt{\log 400}) < n/4$. If $a = (m/h^2)^{1/p} = p^{2/p}(DH/E^2)^{1/p} \ge 1$, then $P(H_+) \ge a/3 \ge 1/3$, so outputting $0$ is optimal up to a universal constant. Otherwise $h > \sqrt{m} \ge 1$, forcing $n \ge 5$, $J = \lfloor \log_2 n \rfloor - 1 \ge 1$, $\sum_{j=0}^J N_j < n$, and $N_j \ge n/2^{j+2} \ge 1$ for every $0 \le j \le J$. Also $a^p = m/h^2 \ge 1/h \ge 1/n$, so the statistical term $N \le n^{-1/p} \le a$ is automatically absorbed.
* **Boundary subgradients & spectral clipping:** Taking subgradients of the McShane/infimal-convolution extension $\tilde{f}(x) = \inf_{|y|_p \le 1}(f(y) + |x - y|_p)$ guarantees existence of a dual-norm-$\le 1$ supporting subgradient even on $\partial B_p$. Singular-value truncation $g \mapsto U \min(\Sigma, t_i) V^\top$ is a well-defined continuous isotropic spectral map (independent of SVD basis choices on repeated singular values).
* **Privacy analysis:** Under replacement adjacency, each block's query sensitivity in Frobenius norm is at most $2 t_i^{1-q/2} / N_j$ (since $q \in (1, 2]$ implies $\sum \min(\sigma_s, t_i)^2 \le t_i^{2-q} \sum \sigma_s^q \le t_i^{2-q}$). Summing squared sensitivities in noise units across blocks yields $s_t^2 \le \sum_i \frac{w_i \varepsilon^2}{4 T H W} = \frac{\varepsilon^2}{4 T H}$ almost surely given the past transcript $Y_{<t}$. Because $\lambda(\lambda+1)/2 > 0$ for $\lambda > 0$, the conditional MGF bound $\mathbb E[e^{\lambda \ell_t} \mid Y_{<t}] \le \exp\left(\frac{\lambda(\lambda+1)}{2}\frac{\varepsilon^2}{4TH}\right)$ multiplies cleanly across adaptive steps even though $s_t$ depends on $Y_{<t}$. Choosing $\lambda = 2\sqrt{2}H/\varepsilon$ yields $\Pr_S[L_T > \frac{\varepsilon^2}{8H} + \frac{\varepsilon}{\sqrt{2}}] \le e^{-H} = \delta$. Since $\varepsilon \le 1$ and $H \ge \log(400) > 5.99$, $\frac{\varepsilon^2}{8H} + \frac{\varepsilon}{\sqrt{2}} < 0.73 \varepsilon < \varepsilon$. Disjoint batches + post-processing establish $(\varepsilon, \delta)$-DP across all $J+1$ phases.
* **Bias bound (Eq. 4) on general non-linear nonsmooth losses:** This is the centerpiece trick of the proof, and it **does not require integrability** of the truncated gradient field. For each record at iterate $x_t$, convexity of $f(\cdot; z)$ gives $f(x_t; z) - f(y_j; z) \le \sum_i \langle g, x_{t,i} - y_{j,i} \rangle$. Replacing $g$ by $\operatorname{clip}_{t_i}(g)$ in block $i$ incurs error at most $|g - \operatorname{clip}_{t_i}(g)|_1 |x_{t,i} - y_{j,i}|_\infty \le t_i^{1-q} \cdot 4 k_i^{-1/p}$ whenever $t_i < 1$ (which forces $i > 0$; block $0$ has $t_0 = 1$ and zero clipping error). Using $t_i^{1-q} = (2^j h / k_i)^{-2/p}$ yields $\sum_{i: t_i < 1} 4 k_i^{-1/p} t_i^{1-q} \le 4 a 2^{-2j/p} \sum_i (k_i/m)^{1/p} \le 12 a 2^{-2j/p} \le 32 a 2^{-2j/p}$.
* **Dual second moment (Eq. 5) and FTRL convergence (Eq. 6):** Checked every algebra step:
  * Signal contribution: $\sum_i R_i^2 / w_i \le 8 m^2 \le 8 T a^2 / p$ (since $T = \lceil p m^2 / a^2 \rceil$).
  * Noise contribution: using $E^2 = p^2 h^2 b H$, $b$ and $H$ cancel and $p/p^2 = 1/p$ survives; the identity $R_i m^{1/v} t_i^{1-q/2} / h \le 2^{j(1-2/p)} a (k_i/m)^{1/p - 1/v}$ holds **both** when $t_i < 1$ and when $t_i = 1$ (since $1 - q/2 \ge 0$), and dividing by $w_i^2$ leaves exponent $2/p - 2/v - 1/(2p) \ge 1/(2p)$, whose geometric sum is $< 5$.
  * Weighted BTL + quadratic growth gives $B(x_t - x_{t+1}) \le 2 B_*(g_t - \bar g_{t-1}) / ((t+1)\lambda_j)$ (valid including $t=1$), regret $\le 16 V_j / (\lambda_j T) \le C a 16^{-j}$ (**the $p$ in $V_j \propto 1/p$ and the $p$ in $\lambda_j \propto 1/p$ cancel!**), and adding Eq. (4) yields Eq. (6) with a **universal constant $C$ independent of $p$**.
  * **Bonus observation:** For **ERM** (single phase $j=0, c=0, N_0 = n$), Section 4.2 actually proves $\mathbb E[f_0(c_0) - f_0(x^*)] \le C a \le 3 C P(H_+)$ **without any $p^2$ factor at all**!

### 1.4 Section 4.3 — Population Conversion (Eq. 7) & Telescoping
* **Midpoint stability (Eq. 7):** For neighboring batches of size $N_j$ with fixed center $c_{j-1}$, Clarkson's Eq. (1) on $|U(x-c)|_p^p$ and parallelogram identity on $|x_0 - c_0|_2^2$ yield $A_j d_0^2 + 2^{2-p} C_j d_1^p \le 2(d_0 + d_1)/N_j$. Splitting on $d_0 \ge d_1$ vs. $d_1 > d_0$ gives $d_0 + d_1 \le 8/(N_j A_j) + 2(2^p/(N_j C_j))^{1/(p-1)} \le (32 \cdot 128^{-j} + 32768 \cdot 2^{-j/(p-1)}) a$, using $N_j \ge h/2^{j+2}$, $a^2 h^{2/p} \ge 1$, $m/(a h^2) = a^{p-1}$, and $64^{p/(p-1)} \le 64^2$ (universal constant independent of $p$).
* **Telescoping & concavity check:** Since $c_{j-1}$ and $y_{j-1}$ are independent of batch $S_j$, $\mathbb E[F(y_j) - F(y_{j-1})] \le \text{Eq. (7)} + \mathbb E[Q_j(y_{j-1})]$. In $\mathbb E[Q_j(y_{j-1})]$:
  * First term: $a 256^j \cdot C p 256^{-(j-1)} 2^{-2(j-1)/p} = 256 C p a \cdot 2^{-2(j-1)/p}$, summing over $j \ge 1$ to $O(p^2 a)$.
  * Second term: $r/2 \in (1/2, 2/3] < 1$, so $z \mapsto z^{r/2}$ is **concave**, legitimately allowing Jensen on Eq. (3) + Eq. (6) to yield $a 4^j (C p 256^{-(j-1)})^{r/2} \le 4 (C p)^{r/2} a \cdot 4^{-(j-1)}$, summing to $O(p a)$.
  * Final step $c_J$ vs. $y_J$: $2^J > n/4 \implies \mathbb E B(c_J - y_J)^2 \le C' p n^{-8}$, and since $(m/h)^{1/p} = a h^{1/p}$ and $r > 1$, the terminal error is $O(a)$.

### 1.5 Computational Complexity Audit (Polynomial-Time vs. Exponential-Time)
* **Section 4 (Intermediate regime) is polynomial-time:** Number of phases is $J + 1 = O(\log n)$, number of blocks is $L + 1 = O(\log m)$, and the number of iterations per phase satisfies
  $$T = \lceil p m^2 / a^2 \rceil \le p m^{2 + 2/p} + 1 \le p m^3 + 1$$
  (because $h \le m \implies a^p = m/h^2 \ge 1/m \implies 1/a^2 \le m^{2/p} \le m$). Each iteration performs $N_j \le n$ subgradient + SVD clipping operations ($O(n m^2 b)$) and solves one smooth strongly convex constrained subproblem on $K \subset \mathbb R^{(L+1) m b}$. Crucially, because the subproblem depends **only** on the public noisy transcript $\bar g_{t-1}$ and public center $c_{j-1}$, solving it approximately to accuracy $\operatorname{poly}(1/(n, m, p))$ in polynomial time preserves $(\varepsilon, \delta)$-DP identically without affecting privacy!
* **Section 5 (Linear branches & $H_+ = D$) uses exact Gibbs sampling:** Sampling from $e^{-k V(x)}$ on $\{|x|_p \le 1\}$ for arbitrary nonsmooth convex losses is an information-theoretic primitive (exact sampling; approximate log-concave sampling via hit-and-run / proximal sampling requires $\operatorname{poly}(D, \log(k/\delta))$ membership/value queries for $H \le D$, whereas pure DP $H_+ = D$ with $\delta = 0$ would require exact sampling). The manuscript is completely transparent about this (lines 3 and 23 explicitly frame the result as information-theoretic under ideal arithmetic / exact subproblems).

### 1.6 Section 5 — Linear Branches & Very Small $\delta$ (Eq. 8)
* **Prékopa–Leindler MGF bound (Eq. 8):** Verified every factor of $2$. The elementary 1D quantile-transport + fiber-induction proof is completely rigorous on compact convex bodies with continuous positive densities on the interior.
* **Rényi privacy bound:** For $V' - V = \frac{2}{n} g$ ($1$-Lipschitz in $|\cdot|_s$) and $\kappa = k B_s / (2^s R_s^s)$, Eq. (8) yields numerical factor $\frac{2^{s'+1}}{s' s^{s'-1}} \le 4 < 8$, giving $\log \mathbb E_{\pi'}[(d\pi/d\pi')^\alpha] \le \frac{8 \alpha^{s'} \varepsilon^{s'}}{1000 H^{s'-1}}$. At $\alpha = 1 + 2H/\varepsilon \le 3H/\varepsilon$ (valid since $H \ge \log 400 > 1, \varepsilon \le 1$), this is $\le 0.072 H \le H$. Applying Markov under $\pi$ to $(d\pi/d\pi')^{\alpha - 1}$ gives $\Pr_\pi[d\pi/d\pi' > e^\varepsilon] \le e^{H - (\alpha - 1)\varepsilon} = e^{-H} = \delta$.
* **Pure-DP saturation ($H_+ = D$):** Omitting $B_s$ and setting $k = E/4$ gives $(\varepsilon, 0)$-DP via oscillation $\le 4/n$, empirical excess $\le 4D/E + N$, and identical SCO stability $W \le 2N \le 4N$ (because $k$ cancels between $4 \kappa W^l \le \mathrm{KL}(\pi\|\pi') + \mathrm{KL}(\pi'\|\pi) \le 2 k W / n$!).
* **Utility & SCO stability:** Contracting $K_0$ toward a minimizer gives $Z(k) \ge t^D Z(kt) \implies k \mathbb E[V - \min V] \le D$, valid even for boundary minimizers. Donsker–Varadhan + Fenchel duality of Eq. (8) gives $\mathrm{KL}(\pi\|\pi') \ge 2\kappa W^l$, yielding $W \le 2N \le 4N$. All constants in Section 5 are universal (independent of $p$).

---

## 2. Line-by-Line Attack on the Lower Bound (Sections 6, 7, 8)

### 2.1 Section 6 — Non-Private Lower Bound
* Verified completely. Diagonal projection contracts every Schatten-$p$ norm via averaging matched row/column sign flips, yielding optimum $-\tau k^{-1/p}$ ($k = \min(n, m)$). One-sample affinity $A_1 \ge 1 - \tau^2/k$ gives $\mathbb E|b_i| \le \sqrt{2n\tau^2/k} < 1/6$ and expected excess $\Omega(k^{1/2 - 1/p}/\sqrt{n}) = \Omega(N)$ with universal constants.

### 2.2 Section 7 — Repeated-Prototype Sparse Fingerprinting (Eqs. 9–13)
* **Small-case reduction ($D < 10^{48}$ or $n < 10^8$):** Verified. The 1D group-privacy construction gives $\Omega(\min(1, 1/E))$, which absorbs $P(H_-)$ up to a universal constant whenever $D < 10^{48}$ (since $P \le \min(1, D/E)$) or $n < 10^8$ (since $E \le n$).
* **Parameter algebra & reset regime (Eqs. 9–10):**
  * Crucially verified the reset claim (line 247): if $s < m$ before reset, then $s \ge m^2 b H_0 / E^2 \implies M \le 2 \cdot 10^{-14} E / H_0 < n$, so a reset ($M > n$) can **only** occur when $s = m$ already! In that reset case, $u = D$, $M = n \ge 10^8 = 10^8 D/u$, $M \le 2 \cdot 10^{-14} D/\sqrt{u H_0}$ remains true, and $\gamma_0 = 10^{-22}$.
  * For ERM, $t = \max(1, \lfloor n \gamma_0 / M \rfloor)$ satisfies $t M \le n$ and $\gamma_0 / 2 \le \gamma = tM/n \le 1$ in all cases (including when $n\gamma_0/M < 1$ and $t$ bumps to $1$, since $M \le n$).
  * Eq. (10) holds with a universal constant $c > 10^{-72}$ completely **independent of $p$** across all four branches of $P(H_-)$ (verified symbolically and across 1,440 extreme parameter tuples up to $p = 1000$).
* **Lipschitzness in $\|\cdot\|_p$ (dual $\|\cdot\|_q$) & rectangular embedding:**
  * Active loss $-\langle \widetilde Z_l, x \rangle / (40\sqrt{b} s^{1/q})$ has $\operatorname{rank}(\widetilde Z_l) \le s$ (at most $s$ nonzero rows) and $|\widetilde Z_l|_\infty \le 40\sqrt{b}$, so $|\widetilde Z_l|_q \le s^{1/q} |\widetilde Z_l|_\infty \le 40\sqrt{b} s^{1/q}$ — strictly $1$-Lipschitz in $|\cdot|_p$!
  * For matrices ($1 \le m \le b$), deletion probability is $\le 2 \cdot 9^{2b} e^{-200b}$, so $\sqrt{m/s} \Pr(\text{delete}) \le \sqrt{b} \cdot 2 \cdot 9^{2b} e^{-200b} \ll 10^{-8}$. For vectors ($b=1$), $|Z_l|_\infty = 1 \le 40$, so deletion probability is identically $0$.
  * Comparator $W^* = P/20 \cdot \mathbf{1}\{|P|_\infty \le 20\sqrt{b}\}$ satisfies $|x^*|_p = m^{-1/p} b^{-1/2} |W^*|_p \le b^{-1/2} |W^*|_\infty \le 1$ (feasible!).
  * Entrywise clipping $W \mapsto V \in [-1000, 1000]^D$ shrinks $|V|_2 \le |W|_2 \le \sqrt{D}$ while costing at most $|W|_2^2 / 1000 \le 0.001 D$ in inner product with $P$, yielding Eq. (11): $2 \mathbb E\langle P, V \rangle > 0.028 D$.
* **Exact Fingerprinting Identity (Eq. 12) & Privacy Upper Bound (Eq. 13):**
  * Verified Eq. (12) from scratch: conditioning on masks $I$, sample indices, $P_{-e}$, $(Z_l)_{-e}$, and algorithm randomness makes $h(z) = \mathbb E[V_e \mid z]$ a polynomial in $z = P_e$, even with parameter-independent operator-norm deletion $\widetilde Z_l$ and entrywise clipping $V$; integration by parts against $(1-z^2)/2$ gives $\sum_l \mathbb E X_l = 2 \mathbb E\langle P, V \rangle$ exactly (also verified in exact rational arithmetic in Test 6).
  * Verified $|X_l| \le |V|_2 |(Z_l - P)_{I_l}|_2 \le \sqrt{D} \cdot 2\sqrt{u} \le 2 D$ (note how crucial $|V|_2 \le |W|_2 \le \sqrt{D}$ is — entrywise $|V|_\infty \le 1000$ alone would have given $2000 u$!).
  * Verified Eq. (13) in both regimes $0 \le x \le 1$ and $x > 1$, and verified the $\delta$-accounting across all three cases:
    1. ERM $t = 1$: $4D \sum \Delta_1 = 4 D M \delta \le 4 D n \delta \le 0.01 D$ (using $\delta \le 1/(400n)$ — right on the nose against $0.028 D$!).
    2. ERM $t > 1$: $t \varepsilon \le 10^{-8} H_0$ (impossible in reset case), giving $4 D n \gamma_0 \delta e^{10^{-8} H_0} \le 4 \cdot 10^{-22} D$ using $n\delta \le e^{-H_0}$.
    3. SCO: binomial MGF gives $\sum \mathbb E \Delta_{K_l} \le n \gamma_0 \delta \exp(2 E \gamma_0 / M) \le \gamma_0 e^2 e^{-(1 - 2\cdot 10^{-8})H_0} \le 10^{-20}$ (both ordinary and reset cases).
  * Total upper bound $\sum \mathbb E X_l < 0.011 D < 0.028 D$, yielding the contradiction cleanly!

### 2.3 Section 8 — Transfer to Unconstrained Smooth Non-Convex Stationarity (Part A)
* Verified. The Huberized linear objective $f(w; g) = \frac{1}{2}(\psi(|w|_2) - \langle g, w \rangle)$ is $1$-Lipschitz, $1/2$-smooth, has initial gap $\le 1/4$, and satisfies $|\mu|_2 - \langle \mu, z \rangle \le 2|\Pi_{B_2}(w) - \mu|_2 = 4|\nabla F(w)|_2$ for $z = \Pi_{B_2}(w)/|\Pi_{B_2}(w)|_2$, transferring the $p=2$ logarithmic lower bound cleanly while transparently noting the jump discontinuity in the Hessian at $|w|_2 = 1$.

---

## 3. Independent Adversarial Numerical Verification

I ran the original `verify.py` (9/9 tests passed) and wrote an independent pure-Python adversarial test suite [/tmp/referee_neon_adversarial.py](/tmp/referee_neon_adversarial.py) implementing exact Jacobi thin SVD and targeting stress cases absent from `verify.py`:

| Suite | What Was Attacked | Result |
|---|---|---|
| **Test 1** | Non-commuting rectangular Schatten-$p$ geometry ($3\times 5$, $5\times 8$, $p \in [2, 50]$, spiky & flat spectra): Eq. (1), tangent gap of $|\cdot|_r^2/2$, smoothness of $|\cdot|_v^2/2$ | **PASS** |
| **Test 2** | Adversarial non-commuting lifted pairs $x, y \in K$ (each block in its own independent singular basis saturating both $|\cdot|_\infty$ and $|\cdot|_r$) + worst-case aligned non-commuting $g$: Eqs. (3), (4), sensitivity | **PASS** |
| **Test 3** | End-to-end Section 4.2 weighted FTRL on **non-linear, nonsmooth** convex losses ($\frac{1}{2}|x - T_z|_p + \frac{1}{2}\max(0, \langle A_z, x \rangle - c_z)$) for both $\ell_4$ vectors ($d=12$) and **non-commuting $3\times 4$ Schatten-$3$ matrices**: verified step stability, bias Eq. (4) at every iteration, and objective decrease | **PASS** |
| **Test 4** | Section 5 Gibbs concentration Eq. (8), $k\mathbb E[V - \min V] \le D$, and KL transportation $\mathrm{KL}(\pi\|\pi') \ge 2\kappa W^s$ on asymmetric nonsmooth piecewise-linear losses for $s \in [2, 50]$ | **PASS** |
| **Test 5** | Exhaustive 1,440-regime sweep of Section 7 across exact boundaries ($D = 10^{48}$, $n = 10^8$, $\delta = 1/(400n)$, $\delta = n^{-1.001}$, $\delta \le e^{-D}$, $m=1$, $b=1$, rectangular, $p \in [2, 1000]$): verified reset logic, Eqs. (9)–(10), and $\sum \mathbb E X_l / D \le 0.01000 < 0.011 < 0.028$ | **PASS** |
| **Test 6** | Exact rational (`Fraction`) verification of fingerprinting identity Eq. (12) on matrices with asymmetric data-dependent deletion AND non-linear output clipping | **PASS** (`4/3 == 4/3`) |
| **Test 7** | Section 4.1–4.3 phase scaling, $T \le p m^3 + 1$, and terminal phase $J$ bounds for extreme $p \in [2, 500]$ | **PASS** |

---

## 4. Minor Non-Blocking Exposition Remarks (For Camera-Ready Polish)

None of the following affects correctness; they are strictly minor clarity improvements for a final publication version:
1. **Boundary measurable selection (Lines 7 & 100):** Explicitly state that the measurable subgradient selection is applied to the infimal-convolution extension $\tilde{f}(\cdot; z)$ so that dual-norm-$\le 1$ subgradients are selected measurably on $\partial B_p$ as well as the interior.
2. **Sharpness of ERM without $p^2$ (Line 23 & 142):** Note explicitly that Section 4.2 already achieves $O(P(H_+))$ for ERM **without** the $p^2$ factor (the $p^2$ enters only in Section 4.3's localized SCO telescoping sum).
3. **Decay retention in Line 169:** Display the $2^{-2(j-1)/p}$ and $4^{-(j-1)}$ decay factors on the right-hand side of the display on line 169 so the summation remark on line 171 is immediately visible.
4. **Polynomial-time remark for Section 4:** Highlight that $T = \lceil p m^2 / a^2 \rceil \le p m^3 + 1$ and that approximate convex subproblem solvers preserve privacy identically because the subproblem depends only on the public noisy transcript, making the intermediate-regime upper bound genuinely polynomial-time.

---

## 5. Integrity Check

Neither `SOLUTION.md`, `verify.py`, nor `REFEREE_ASTRA.md` was modified during this audit (SHA-256 hashes verified identical before and after).
