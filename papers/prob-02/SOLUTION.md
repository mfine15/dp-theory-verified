# Open Problem #2: Tight Characterization of Linear Query Release via Discrepancy and $\gamma_2$

**Verdict:** `PROVED (Major Partial / Tighter Bound)`

---

## Executive Summary

We analyze both subproblems of Open Problem #2 for an arbitrary linear query matrix $A \in [-1, 1]^{m \times N}$ ($N = |\mathcal{X}|$, rank $r = \mathrm{rank}(A)$) in the standard unbounded histogram model ($x \in \mathbb{Z}_{\ge 0}^N$, neighboring $\|x - x'\|_1 \le 1$):

1. **Subproblem 1a ($\gamma_2(A)$ vs. $\mathrm{herdisc}(A)$): Negative / Tightness Resolution.**
   Both Matoušek–Nikolov–Talwar (MNT, IMRN 2020) bounds—$\gamma_2(A) = O(\log m)\,\mathrm{herdisc}(A)$ and $\mathrm{herdisc}(A) = O(\sqrt{\log m})\,\gamma_2(A)$—are **asymptotically unimprovable** up to universal constants, **even for full-rank square $\{0,1\}$ matrices**. We exhibit elementary, explicit witness families on both sides: the lower-triangular prefix-sum matrix $T_m \in \{0,1\}^{m \times m}$ ($\gamma_2/\mathrm{herdisc} = \frac{1}{\pi}\ln m + \Theta(1)$) and the full-rank unimodular binary hypercube-embedding matrix $E_{2^d} \in \{0,1\}^{2^d \times 2^d}$ with $|\det(E_{2^d})| = 1$ ($\mathrm{herdisc}/\gamma_2 \ge (1-o(1))\sqrt{\log_2 m}$). Thus the polylogarithmic gap between $\gamma_2$ and $\mathrm{herdisc}$ cannot be closed in general.

2. **Subproblem 1b (Tightening the Characterization of $\mathrm{opt}_{\varepsilon,\delta}(A)$): Major Tighter Bound (Theorem 1).**
   We prove an elementary, 15-line **Log-Free Dual-Nuclear-Norm Lower Bound** (via finite-box averaging + a sharp 1D Shift-Indistinguishability Lemma) that completely eliminates the $\log \mathrm{rank}(A)$ / $\log m$ factor from the central-DP lower bound of Nikolov–Talwar–Zhang (STOC 2013), Matoušek–Nikolov–Talwar (2015/2020), and Edmonds–Nikolov–Ullman (STOC 2020), with **zero** fingerprinting codes, **zero** unbiasedness assumptions, and **no** $\delta = o(1/N)$ requirement (valid for all $\delta \in [0, 1/2)$):
   - **Pure DP ($\delta = 0$):** $\mathrm{opt}_{\varepsilon,0}(A) \ge \frac{\gamma_2(A)}{\sinh(\varepsilon)}$ (exact equality on $A = [1]$ via the Discrete Geometric Mechanism!).
   - **Approximate DP ($\delta \in [0, 1/2)$):** $\mathrm{opt}_{\varepsilon,\delta}(A) \ge \frac{4(1 - d_\delta)^2}{\bigl(2\sqrt{d_\delta} + \sqrt{4d_\delta + 4\sinh(\varepsilon)(1-d_\delta)}\bigr)^2}\,\gamma_2(A) = \Omega\!\left(\frac{\gamma_2(A)}{\varepsilon + \delta}\right)$ for $\delta \le 1/4$, where $d_\delta := (1 + e^{-\varepsilon})\delta$.
   - **$\rho$-zCDP (all possibly biased, nonlinear mechanisms):**
     $$\frac{1}{\sqrt{e^{2\rho}-1}}\,\gamma_2(A) \;\le\; \mathrm{opt}_{\rho\text{-zCDP}}^{\text{worst-coord RMSE}}(A) \;\le\; \frac{1}{\sqrt{2\rho}}\,\gamma_2(A), \qquad \frac{1}{\sqrt{e^{2\rho}-1}}\,\gamma_F(A) \;\le\; \mathrm{opt}_{\rho\text{-zCDP}}^{\ell_2}(A) \;\le\; \frac{1}{\sqrt{2\rho}}\,\gamma_F(A),$$
     closing the gap to **$1 + O(\rho)$** as $\rho \to 0$ (removing both the unbiasedness restriction of Nikolov–Tang ITCS 2024 and the $\log\mathrm{rank}(A)$ loss of NTZ/ENU).
   - **Tightness for $\ell_\infty$ $(\varepsilon,\delta)$-DP:** This tightens the $\gamma_2$-based characterization of $\mathrm{opt}_{\varepsilon,\delta}(A)$ in $\ell_\infty$ from $O\bigl((\log m)^{3/2}\sqrt{\log(1/\delta)}\bigr)$ (via $\mathrm{herdisc}$/MNT) to $O\bigl(\sqrt{\log m \cdot \log(1/\delta)}\bigr)$. At fixed $(\varepsilon,\delta)$, the remaining $\Theta(\sqrt{\log m})$ gap between $\mathrm{opt}_{\varepsilon,\delta}(A)$ and $\gamma_2(A)$ is **unimprovably tight** (witnessed by $\mathbf{1}_m\mathbf{1}_N^T$ and $I_m$ vs. $H_d$ and $T_m$).

3. **Subproblem 2 (Poly-Time Approximation to $\mathrm{opt}_{\varepsilon,0}(A)$ in $\ell_\infty$): Unconditional $O(\log^2 m)$ Reduction + Exact Barriers (Theorem 2 & Section 5).**
   - While an $O(1)$ or $O(\log\log m)$ polynomial-time approximation to $\mathrm{opt}_{\varepsilon,0}(A)$ in $\ell_\infty$ remains **open**, we prove **Theorem 2**: a black-box polynomial-time reduction (via Sion minimax duality on the truncated simplex $\Delta_m^{(1/2)}$, Multiplicative Weights Update in $O(m\log m)$ rounds calling the Bhaskara–Dadush–Krishnaswamy–Talwar (STOC 2012) $\ell_2$ oracle, and Coordinatewise Median Boosting over $2\lceil\log_2 m\rceil+1$ copies) giving an **unconditional polynomial-time $O(\log m)$-approximation to pure-DP worst-coordinate RMSE** $W^*_{\varepsilon,0}(A)$ and an **unconditional polynomial-time $O(\log^2 m)$-approximation to $\mathrm{opt}_{\varepsilon,0}(A)$ in $\ell_\infty$**.
   - We isolate three sharp mathematical bottlenecks preventing $O(1)$ or $O(\log\log m)$ approximation—most strikingly, on $T_m$, **every** single-scale geometric lower bound fails by at least $\Theta(\log m)$ compared to $\mathrm{opt}_{1,0}(T_m) = \Theta(\log^2 m)$ (Bairaktari–Dahl–Larsen 2026).

---

## Before vs. After Comparison

| Quantity / Question | Before (Prior Literature) | After (This Work) | Status |
| :--- | :--- | :--- | :--- |
| $\gamma_2(A)$ vs. $\mathrm{herdisc}(A)$ | $\frac{\mathrm{herdisc}(A)}{\sqrt{\log m}} \lesssim \gamma_2(A) \lesssim (\log m)\,\mathrm{herdisc}(A)$ (MNT 2015/2020) | Both sides explicitly witnessed as tight even on **full-rank square $\{0,1\}$ unimodular** matrices ($T_m$ and $E_{2^d}$) | **Tight (impossible to close)** |
| Central $(\varepsilon,\delta)$-DP $\ell_\infty$ vs. $\gamma_2(A)$ | $\Omega\!\left(\frac{\gamma_2(A)}{\varepsilon\log r}\right) \le \mathrm{opt}_{\varepsilon,\delta} \le O\!\left(\frac{\sqrt{\log m\log(1/\delta)}}{\varepsilon}\right)\gamma_2(A)$ (NTZ 2013 + MNT 2015 + ENU 2020), gap $O\bigl((\log m)^{3/2}\sqrt{\log(1/\delta)}\bigr)$ | $\Omega\!\left(\frac{\gamma_2(A)}{\varepsilon+\delta}\right) \le \mathrm{opt}_{\varepsilon,\delta} \le O\!\left(\frac{\sqrt{\log m\log(1/\delta)}}{\varepsilon}\right)\gamma_2(A)$ for **all** $\delta \in [0, 1/4]$ (Theorem 1), gap $O\bigl(\sqrt{\log m\log(1/\delta)}\bigr)$; $\Theta(\sqrt{\log m})$ at fixed $\varepsilon,\delta$ is **tight** | **Tighter by $\log r$; tight in $m$** |
| Central $(\varepsilon,\delta)$-DP $\ell_2$ vs. $\gamma_F(A)$ | Gap $O(\log r \cdot \sqrt{\log(1/\delta)})$ (NTZ 2013 / ENU 2020) | $\Omega\!\left(\frac{\gamma_F(A)}{\varepsilon+\delta}\right) \le \mathrm{opt}_{\varepsilon,\delta}^{\ell_2} \le O\!\left(\frac{\sqrt{\log(1/\delta)}}{\varepsilon}\right)\gamma_F(A)$ — **zero $\log m, \log r$ gap** | **Log-free tight** |
| $\rho$-zCDP worst-coord RMSE & $\ell_2$ | Tight $\frac{1}{\sqrt{2\rho}}\gamma_2(A)$ only for **unbiased** mechanisms (Nikolov–Tang ITCS 2024) | $\frac{1}{\sqrt{e^{2\rho}-1}}\gamma_2(A) \le \mathrm{opt}_{\rho\text{-zCDP}}^{\text{worst-coord}} \le \frac{1}{\sqrt{2\rho}}\gamma_2(A)$ for **all** (possibly biased, nonlinear) mechanisms (ratio $1+O(\rho)$); identically for $\ell_2$ with $\gamma_F(A)$ | **Exact to $1+O(\rho)$** |
| Pure DP $\mathrm{opt}_{\varepsilon,0}(A)$ lower bound | Volume / packing lower bounds ($\mathrm{VolLB}$, $\Phi_\infty$); $\gamma_2/\log r$ via MNT | Exact sharp lower bound $\mathrm{opt}_{\varepsilon,0}(A) \ge \frac{\gamma_2(A)}{\sinh(\varepsilon)}$ (equality at $A=[1]$) | **Tighter & exact** |
| Poly-time approx to $\mathrm{opt}_{\varepsilon,0}(A)$ in $\ell_\infty$ | BDKT (STOC 2012) gave $O(\log m)$ in $\ell_2$ ($O(\log^2 m)$ in $\ell_2^2$); no direct unconditional poly-time $\ell_\infty$ reduction | Unconditional poly-time $O(\log m)$-approx to worst-coord RMSE and $O(\log^2 m)$-approx to $\mathrm{opt}_{\varepsilon,0}(A)$ in $\ell_\infty$ (Theorem 2); $O(1)$ / $O(\log\log m)$ remains **open** with 3 exact barriers | **New $O(\log^2 m)$ alg; $O(1)$ open** |

---

## 1. Exact Definitions and Conventions

Let $A \in \mathbb{R}^{m \times N}$ ($N = |\mathcal{X}|$, columns $a_1, \dots, a_N \in \mathbb{R}^m$, rank $r = \mathrm{rank}(A)$). A database is a histogram $x \in \mathbb{Z}_{\ge 0}^N$; neighboring databases $x, x'$ satisfy $\|x - x'\|_1 \le 1$ (add/remove one record). Let $K := A B_1^N = \mathrm{conv}\{\pm a_1, \dots, \pm a_N\} \subseteq \mathbb{R}^m$ be the sensitivity polytope.

- **Minimax Errors:** For $(\varepsilon,\delta)$-DP mechanisms $M : \mathbb{Z}_{\ge 0}^N \to \mathbb{R}^m$:
  $$\mathrm{opt}_{\varepsilon,\delta}(A) := \inf_{M \text{ is }(\varepsilon,\delta)\text{-DP}} \sup_{x \in \mathbb{Z}_{\ge 0}^N} \mathbb{E}\bigl[\|M(x) - Ax\|_\infty\bigr],$$
  $$\mathrm{opt}_{\varepsilon,\delta}^{\text{worst-coord RMSE}}(A) := \inf_{M \text{ is }(\varepsilon,\delta)\text{-DP}} \sup_{x \in \mathbb{Z}_{\ge 0}^N} \max_{i \in [m]} \sqrt{\mathbb{E}\bigl[(M(x)_i - (Ax)_i)^2\bigr]},$$
  $$\mathrm{opt}_{\varepsilon,\delta}^{\ell_2}(A) := \inf_{M \text{ is }(\varepsilon,\delta)\text{-DP}} \sup_{x \in \mathbb{Z}_{\ge 0}^N} \sqrt{\mathbb{E}\bigl[\|M(x) - Ax\|_2^2\bigr]}.$$
  Similarly, for $\rho$-zCDP (Bun–Steinke 2016), $D_\alpha(M(x) \| M(x')) \le \rho\alpha$ for all $\alpha > 1$ and neighboring $x,x'$; in particular $D_2(M(x) \| M(x')) \le 2\rho$, i.e., $\chi^2(M(x) \| M(x')) = e^{D_2(M(x)\|M(x'))} - 1 \le e^{2\rho} - 1$.

- **Combinatorial & Hereditary Discrepancy:** Using $\{-1,+1\}$-colorings:
  $$\mathrm{disc}(A) := \min_{\chi \in \{-1,+1\}^N} \|A\chi\|_\infty, \qquad \mathrm{herdisc}(A) := \max_{\emptyset \ne S \subseteq [N]} \mathrm{disc}(A|_S).$$
  The determinant lower bound $\mathrm{detlb}(A) := \max_{k \ge 1} \max_{|R|=|C|=k} |\det(A_{R,C})|^{1/k}$ satisfies $\mathrm{herdisc}(A) \ge \frac{1}{2}\mathrm{detlb}(A)$ (Lovász–Spencer–Vesztergombi 1986).

- **Factorization Norms ($\gamma_2$, $\gamma_F$, $\gamma_G$):**
  $$\gamma_2(A) := \inf_{BC = A} \|B\|_{2\to\infty}\|C\|_{1\to 2} = \max_{u \in \Delta_m,\, v \in \Delta_N} \bigl\|\mathrm{diag}(u)^{1/2} A\,\mathrm{diag}(v)^{1/2}\bigr\|_*,$$
  $$\gamma_F(A) := \inf_{BC = A} \|B\|_F\|C\|_{1\to 2} = \max_{v \in \Delta_N} \bigl\|A\,\mathrm{diag}(v)^{1/2}\bigr\|_*,$$
  $$\gamma_G(A) := \inf_{BC = A} \mathbb{E}_{g \sim \mathcal{N}(0,I)}\bigl[\|Bg\|_\infty\bigr] \cdot \|C\|_{1\to 2},$$
  where $\|M\|_* = \sum_a \sigma_a(M)$ is the nuclear (trace) norm and $\Delta_k = \{w \in \mathbb{R}_{\ge 0}^k : \sum_{i=1}^k w_i = 1\}$.

---

## 2. Subproblem 1a: Exact Tightness of Both MNT Bounds Between $\gamma_2$ and $\mathrm{herdisc}$

**Proposition 1 (Sharp Two-Sided Separation on Full-Rank Square $\{0,1\}$ Matrices).**
For every $m = 2^d$ ($d \ge 2$):
1. **Prefix-sum matrix $T_m \in \{0,1\}^{m \times m}$** ($(T_m)_{ij} = \mathbf{1}[i \ge j]$) has $\det(T_m) = 1$, $\mathrm{herdisc}(T_m) = 1$, and
   $$\frac{1}{\pi}\ln m + \Theta(1) \;=\; \gamma_2(T_m) \;=\; \Theta(\log m)\cdot \mathrm{herdisc}(T_m).$$
2. **Signed hypercube-rows matrix $H_d \in \{-1/\sqrt{d}, +1/\sqrt{d}\}^{2^d \times d}$** (rows = all vectors in $\{\pm 1/\sqrt{d}\}^d$) has $\gamma_2(H_d) = 1$ exactly and $\mathrm{disc}(H_d) = \mathrm{herdisc}(H_d) = \sqrt{d} = \sqrt{\log_2 m}$.
3. **Unimodular full-rank binary square matrix $E_{2^d} \in \{0,1\}^{m \times m}$** has $|\det(E_{2^d})| = 1$, $\gamma_2(E_{2^d}) \le \frac{1}{2}\sqrt{d} + 2$, and $\mathrm{herdisc}(E_{2^d}) \ge \lceil d/2 \rceil$, hence
   $$\frac{\mathrm{herdisc}(E_{2^d})}{\gamma_2(E_{2^d})} \;\ge\; (1 - o(1))\sqrt{\log_2 m}.$$

*Proof.*
1. For any nonempty column subset $S = \{j_1 < j_2 < \dots < j_k\} \subseteq [m]$, setting $\chi_{j_t} = (-1)^{t-1}$ ensures every prefix sum of $\chi$ lies in $\{0, 1\}$, so $\mathrm{herdisc}(T_m) \le 1$ (and equality holds for $|S| = 1$). On the other hand, the dual nuclear-norm formula with $u = v = \frac{1}{m}\mathbf{1}_m$ and the exact singular values $\sigma_j(T_m) = \frac{1}{2\sin(\frac{(2j-1)\pi}{2(2m+1)})}$ ($j = 1, \dots, m$) gives
   $$\gamma_2(T_m) \ge \frac{1}{m}\sum_{j=1}^m \frac{1}{2\sin\!\left(\frac{(2j-1)\pi}{2(2m+1)}\right)} \ge \frac{1}{m}\sum_{j=1}^m \frac{2m+1}{\pi(2j-1)} = \frac{1}{\pi}\ln m + \Theta(1),$$
   while the square-root Toeplitz factorization $T_m = L^2$ with $L_{i,j} = \binom{i-j-1/2}{i-j}\mathbf{1}[i \ge j]$ achieves $\|L\|_{2\to\infty}\|L\|_{1\to 2} = \sum_{k=0}^{m-1}\binom{k-1/2}{k}^2 = \frac{1}{\pi}\ln m + O(1)$.

2. For $H_d \in \{\pm 1/\sqrt{d}\}^{2^d \times d}$, factoring $H_d = H_d \cdot I_d$ gives $\gamma_2(H_d) \le \|H_d\|_{2\to\infty}\|I_d\|_{1\to 2} = 1 \cdot 1 = 1$. Conversely, $H_d^T H_d = \frac{2^d}{d} I_d$, so all $d$ singular values of $H_d$ equal $\sqrt{2^d/d}$; taking $u = 2^{-d}\mathbf{1}_{2^d}, v = d^{-1}\mathbf{1}_d$ gives $\gamma_2(H_d) \ge (2^d d)^{-1/2} \cdot d\sqrt{2^d/d} = 1$. For every $\chi \in \{-1,+1\}^d$, the row $i^*$ equal to $\chi/\sqrt{d}$ satisfies $(H_d\chi)_{i^*} = \sqrt{d}$, so $\mathrm{herdisc}(H_d) \ge \mathrm{disc}(H_d) = \sqrt{d} = \sqrt{\log_2 m}$; conversely, for any $S \subseteq [d]$, $\|H_d|_S \chi\|_\infty \le |S|/\sqrt{d} \le \sqrt{d}$.

3. Construct $E_{2^d} \in \{0,1\}^{m \times m}$ ($m = 2^d$) as follows. Order $\{0,1\}^d$ so the first $d$ rows are the standard basis vectors $e_1^T, \dots, e_d^T$ and the remaining $m - d$ rows are all other vectors in $\{0,1\}^d$. Let $H'_d \in \{0,1\}^{m \times d}$ be this matrix, and set $E_{2^d} := [H'_d \mid \binom{0_{d \times (m-d)}}{I_{m-d}}]$. Then $E_{2^d}$ is lower block-triangular with diagonal blocks $I_d$ and $I_{m-d}$, so $\det(E_{2^d}) = 1$. Since $H'_d = \frac{1}{2}(J_{m \times d} + \sqrt{d}\,H_d)$ (up to row permutation), subadditivity of $\gamma_2$ gives $\gamma_2(H'_d) \le \frac{1}{2}\gamma_2(J) + \frac{\sqrt{d}}{2}\gamma_2(H_d) = \frac{1 + \sqrt{d}}{2}$. For column concatenation $[U \mid V]$ with factorizations $U = B_1 C_1, V = B_2 C_2$ (normalized so $\|B_k\|_{2\to\infty} = \gamma_2$, $\|C_k\|_{1\to 2} = 1$), the block factorization $[B_1 \mid B_2]\mathrm{diag}(C_1, C_2)$ shows $\gamma_2([U \mid V]) \le \sqrt{\gamma_2(U)^2 + \gamma_2(V)^2}$, whence
   $$\gamma_2(E_{2^d}) \le \sqrt{\left(\frac{1+\sqrt{d}}{2}\right)^2 + 1} \le \frac{\sqrt{d}}{2} + 2.$$
   Restricting to the first $d$ columns $S = \{1, \dots, d\}$: for any $\chi \in \{-1,+1\}^d$, let $s = \sum_{j=1}^d \chi_j$. If $s \ge 0$, the row $r \in \{0,1\}^d$ with $r_j = \mathbf{1}[\chi_j = +1]$ gives $\langle r, \chi \rangle = \frac{d + s}{2} \ge \lceil d/2 \rceil$; if $s < 0$, the row $r_j = \mathbf{1}[\chi_j = -1]$ gives $\langle r, \chi \rangle = -\frac{d - s}{2} \le -\lceil d/2 \rceil$. Hence $\mathrm{herdisc}(E_{2^d}) \ge \mathrm{disc}(H'_d) \ge \lceil d/2 \rceil$, giving $\mathrm{herdisc}(E_{2^d})/\gamma_2(E_{2^d}) \ge (1 - o(1))\sqrt{\log_2 m}$. $\square$

*Remark on Bansal–Jiang (2025):* The recent breakthrough $\widetilde{O}(\log^{1/4} m)$ Komlós bound of Bansal–Jiang (`arXiv:2508.03961`) requires $\|A\|_{1 \to 2} \le 1$ (corresponding to $B = I_m$, i.e., orthonormal rows of $B$), which is strictly stronger than $\gamma_2(A) \le 1$. For general factorizations $A = BC$ where $B$ has $m = 2^d$ non-orthogonal unit rows in $\mathbb{R}^d$, Banaszczyk's $O(\sqrt{\log m})$ factor is unimprovable.

---

## 3. Subproblem 1b: Log-Free $\gamma_2$ and $\gamma_F$ Lower Bounds (Theorem 1)

We now prove our main positive theorem, completely eliminating the $\log \mathrm{rank}(A)$ loss in central DP lower bounds.

### Lemma 1 (Sharp 1D Shift-Indistinguishability Lower Bound)
Let $Y$ be a real-valued random variable with $\mathbb{E}[|Y|] < \infty$, let $c > 0$, $\varepsilon \ge 0$, and $\delta \ge 0$ satisfy $d_\delta := (1 + e^{-\varepsilon})\delta < 1$. Suppose that for every measurable $E \subseteq \mathbb{R}$,
$$\mathbb{P}(Y \pm c \in E) \le e^\varepsilon \mathbb{P}(Y \in E) + \delta \qquad \text{and} \qquad \mathbb{P}(Y \in E) \le e^\varepsilon \mathbb{P}(Y \pm c \in E) + \delta.$$
Then
$$(1 - d_\delta)\,c \;\le\; \sinh(\varepsilon)\,\mathbb{E}[|Y|] + 2\sqrt{d_\delta\, c\, \mathbb{E}[|Y|]}. \tag{1}$$
Equivalently, solving the quadratic in $\sqrt{\mathbb{E}[|Y|]/c}$:
- For **pure DP ($\delta = 0$, $\varepsilon > 0$):** $\mathbb{E}[|Y|] \ge \dfrac{c}{\sinh(\varepsilon)}$ (achieved with **exact equality** by the Discrete Geometric Mechanism $\mathbb{P}(Y = k c) = \frac{1-e^{-\varepsilon}}{1+e^{-\varepsilon}} e^{-\varepsilon |k|}$!).
- For **approximate DP ($\delta > 0$, $d_\delta < 1$):**
  $$\mathbb{E}[|Y|] \;\ge\; \frac{4(1 - d_\delta)^2}{\left(2\sqrt{d_\delta} + \sqrt{4d_\delta + 4\sinh(\varepsilon)(1 - d_\delta)}\right)^2}\,c \;\ge\; \frac{(1 - d_\delta)^2}{2\sinh(\varepsilon)(1 - d_\delta) + 4 d_\delta}\,c.$$

*Proof.*
Let $F(t) := \mathbb{P}(Y > t)$ and $G(t) := \mathbb{P}(Y \le t) = 1 - F(t)$. Fix any $T > c$ and consider the exact telescoping integral
$$I := \int_{-T}^T \bigl(F(t - c) - F(t)\bigr)\,dt = \int_{-T-c}^{-T} F(t)\,dt - \int_{T-c}^T F(t)\,dt.$$
**Lower bound on $I$:** Because $F$ is non-increasing, $F(t) \ge F(-T) = 1 - \mathbb{P}(Y \le -T)$ on $[-T-c, -T]$ and $F(t) \le F(T - c) = \mathbb{P}(Y > T - c)$ on $[T - c, T]$. Since $T > c$, the events $\{Y \le -T\}$ and $\{Y > T - c\}$ are disjoint subsets of $\{|Y| > T - c\}$, so Markov's inequality gives
$$I \;\ge\; c\Bigl(1 - \mathbb{P}(Y \le -T) - \mathbb{P}(Y > T - c)\Bigr) \;\ge\; c\bigl(1 - \mathbb{P}(|Y| > T - c)\bigr) \;\ge\; c\left(1 - \frac{\mathbb{E}[|Y|]}{T - c}\right).$$
**Upper bound on $I$:** Split $I$ at $t = 0$.
- For $t \in [0, T]$, applying $\mathbb{P}(Y + c \in (t,\infty)) \le e^\varepsilon \mathbb{P}(Y \in (t,\infty)) + \delta$ yields $F(t - c) - F(t) \le (e^\varepsilon - 1) F(t) + \delta$. Integrating over $[0, T]$ gives $\le (e^\varepsilon - 1)\mathbb{E}[Y_+] + \delta T$.
- For $t \in [-T, 0]$, applying $\mathbb{P}(Y \in (-\infty, t]) \le e^\varepsilon \mathbb{P}(Y + c \in (-\infty, t]) + \delta$ yields $G(t) \le e^\varepsilon G(t - c) + \delta$, i.e., $G(t - c) \ge e^{-\varepsilon}(G(t) - \delta)$, so
  $$F(t - c) - F(t) = G(t) - G(t - c) \le (1 - e^{-\varepsilon}) G(t) + e^{-\varepsilon}\delta.$$
  Integrating over $[-T, 0]$ gives $\le (1 - e^{-\varepsilon})\mathbb{E}[Y_-] + e^{-\varepsilon}\delta T$.

Combining both halves yields
$$c\left(1 - \frac{\mathbb{E}[|Y|]}{T - c}\right) \;\le\; (e^\varepsilon - 1)\mathbb{E}[Y_+] + (1 - e^{-\varepsilon})\mathbb{E}[Y_-] + (1 + e^{-\varepsilon})\delta T.$$
Because $Y \approx_{\varepsilon,\delta} Y - c$ is equivalent to $(-Y) \approx_{\varepsilon,\delta} (-Y) + c$, applying the exact same bound to $-Y$ swaps $\mathbb{E}[Y_+]$ and $\mathbb{E}[Y_-]$ while leaving $\mathbb{E}[|Y|]$ unchanged. Averaging the two inequalities and using $\frac{(e^\varepsilon - 1) + (1 - e^{-\varepsilon})}{2} = \sinh(\varepsilon)$ gives
$$c\left(1 - \frac{\mathbb{E}[|Y|]}{T - c}\right) \;\le\; \sinh(\varepsilon)\,\mathbb{E}[|Y|] + d_\delta T.$$
Writing $T = c + s$ ($s > 0$) rearranges to
$$(1 - d_\delta)\,c \;\le\; \sinh(\varepsilon)\,\mathbb{E}[|Y|] + \frac{c\,\mathbb{E}[|Y|]}{s} + d_\delta s.$$
Taking $s \to \infty$ when $\delta = 0$ yields $c \le \sinh(\varepsilon)\mathbb{E}[|Y|]$. For $\delta > 0$, minimizing over $s > 0$ at $s = \sqrt{c\,\mathbb{E}[|Y|]/d_\delta}$ (or taking $s \to \infty$ if $\mathbb{E}[|Y|] = 0$, which forces $c = 0$, contradiction) yields (1). Finally, writing $x = \sqrt{\mathbb{E}[|Y|]/c}$, the quadratic $\sinh(\varepsilon) x^2 + 2\sqrt{d_\delta} x \ge 1 - d_\delta$ implies $x \ge \frac{2(1 - d_\delta)}{2\sqrt{d_\delta} + \sqrt{4d_\delta + 4\sinh(\varepsilon)(1 - d_\delta)}}$, and squaring (using $(p + q)^2 \le 2(p^2 + q^2)$ for the simplified bound) finishes the proof. $\square$

---

### Theorem 1 (Log-Free Dual-Nuclear-Norm Lower Bounds for Approximate DP, Pure DP, and zCDP)
Let $A \in \mathbb{R}^{m \times N}$ be any real matrix.

1. **Approximate & Pure DP in $\ell_\infty$:** For every $\varepsilon > 0$ and $\delta \ge 0$ with $d_\delta = (1 + e^{-\varepsilon})\delta < 1$ (in particular, every $\delta \in [0, 1/2)$),
   $$\mathrm{opt}_{\varepsilon,\delta}(A) \;\ge\; \Phi(\varepsilon,\delta)\,\gamma_2(A), \qquad \Phi(\varepsilon,\delta) := \frac{4(1 - d_\delta)^2}{\left(2\sqrt{d_\delta} + \sqrt{4d_\delta + 4\sinh(\varepsilon)(1 - d_\delta)}\right)^2}.$$
   In particular, $\mathrm{opt}_{\varepsilon,0}(A) \ge \dfrac{\gamma_2(A)}{\sinh(\varepsilon)}$ for all $\varepsilon > 0$, and $\mathrm{opt}_{\varepsilon,\delta}(A) = \Omega\!\left(\dfrac{\gamma_2(A)}{\varepsilon + \delta}\right)$ for all $\varepsilon \in (0, 1]$ and $\delta \in [0, 1/4]$.

2. **Approximate & Pure DP in $\ell_2$ (first moment $\sup_x \mathbb{E}[\|M(x)-Ax\|_2]$ and RMS $\mathrm{opt}_{\varepsilon,\delta}^{\ell_2}(A)$):** Under the same hypotheses,
   $$\mathrm{opt}_{\varepsilon,\delta}^{\ell_2}(A) \;\ge\; \inf_{M \text{ is }(\varepsilon,\delta)\text{-DP}} \sup_{x \in \mathbb{Z}_{\ge 0}^N} \mathbb{E}\bigl[\|M(x) - Ax\|_2\bigr] \;\ge\; \Phi(\varepsilon,\delta)\,\gamma_F(A).$$

3. **$\rho$-zCDP (Exact to $1 + O(\rho)$ for ALL Mechanisms, Biased or Unbiased):** For every $\rho > 0$,
   $$\frac{1}{\sqrt{e^{2\rho} - 1}}\,\gamma_2(A) \;\le\; \mathrm{opt}_{\rho\text{-zCDP}}^{\text{worst-coord RMSE}}(A) \;\le\; \frac{1}{\sqrt{2\rho}}\,\gamma_2(A),$$
   $$\frac{1}{\sqrt{e^{2\rho} - 1}}\,\gamma_F(A) \;\le\; \mathrm{opt}_{\rho\text{-zCDP}}^{\ell_2}(A) \;\le\; \frac{1}{\sqrt{2\rho}}\,\gamma_F(A).$$

*Proof.*
Let $u \in \Delta_m$ and $v \in \Delta_N$ achieve the dual maximum $\gamma_2(A) = \|\tilde{A}\|_*$, where $\tilde{A} := \mathrm{diag}(u)^{1/2} A\,\mathrm{diag}(v)^{1/2}$. (For Part 2 and the $\gamma_F$ statement of Part 3, replace $u \in \Delta_m$ by $u = \mathbf{1}_m$, so $\mathrm{diag}(u)^{1/2} = I_m$ and $\|\tilde{A}\|_* = \gamma_F(A)$.) Let $\tilde{A} = U \Sigma V^T$ be the compact SVD and $W := U V^T \in \mathbb{R}^{m \times N}$, so $\|W\|_{\mathrm{op}} = 1$ and $\mathrm{tr}(W^T \tilde{A}) = \|\tilde{A}\|_*$. Let $J_+ := \{j \in [N] : v_j > 0\}$, and for each $j \in J_+$ define the linear functional
$$h_j(z) := \frac{1}{\sqrt{v_j}}\bigl\langle \mathrm{diag}(u)^{1/2} z,\; W e_j \bigr\rangle, \qquad c_j := h_j(a_j) = \frac{1}{\sqrt{v_j}}\bigl\langle \mathrm{diag}(u)^{1/2} a_j,\; W e_j \bigr\rangle.$$
Notice the exact trace identity:
$$\sum_{j \in J_+} v_j c_j = \sum_{j \in J_+} \sqrt{v_j}\bigl\langle \mathrm{diag}(u)^{1/2} a_j,\; W e_j \bigr\rangle = \mathrm{tr}\bigl(W^T \mathrm{diag}(u)^{1/2} A\,\mathrm{diag}(v)^{1/2}\bigr) = \|\tilde{A}\|_* = \gamma_2(A). \tag{2}$$

**Proof of Parts 1 & 2 ($(\varepsilon,\delta)$-DP):** Let $M : \mathbb{Z}_{\ge 0}^N \to \mathbb{R}^m$ be any $(\varepsilon,\delta)$-DP mechanism with $\alpha := \sup_{x \in \mathbb{Z}_{\ge 0}^N} \mathbb{E}[\|M(x) - Ax\|_\infty] < \infty$ (or $\sup_x \mathbb{E}[\|M(x) - Ax\|_2]$ for Part 2). For any integer $R \ge 2$, sample $s \sim \mathrm{Unif}(\{0, \dots, R-1\}^N)$ and define $Z_R := M(s) - A s$.

For any $j \in [N]$ and any measurable $E \subseteq \mathbb{R}^m$, splitting the average over $s_j \ge 1$ (where $s' = s - e_j \in \{0, \dots, R-1\}^N$ is neighboring to $s$) and the boundary $s_j = 0$ (which has probability $1/R$) gives
$$\mathbb{P}(Z_R + a_j \in E) = \frac{1}{R^N}\sum_{s : s_j \ge 1} \mathbb{P}\bigl(M(s) \in E + A(s - e_j)\bigr) + \frac{1}{R^N}\sum_{s : s_j = 0} \mathbb{P}(\dots) \le e^\varepsilon \mathbb{P}(Z_R \in E) + \delta + \frac{1}{R}.$$
By the symmetric argument using $s' = s + e_j$ for $s_j \le R - 2$, we obtain $Z_R \approx_{\varepsilon,\delta_R} Z_R \pm a_j$ with $\delta_R := \delta + 1/R$. Choose $R$ large enough that $d_R := (1 + e^{-\varepsilon})\delta_R < 1$.

For every $j \in J_+$, post-processing $Z_R \approx_{\varepsilon,\delta_R} Z_R \pm a_j$ by the linear map $h_j$ yields $h_j(Z_R) \approx_{\varepsilon,\delta_R} h_j(Z_R) \pm |c_j|$. Applying Lemma 1 to each $j \in J_+$ (the case $c_j = 0$ is trivial):
$$(1 - d_R)|c_j| \;\le\; \sinh(\varepsilon)\,\mathbb{E}\bigl[|h_j(Z_R)|\bigr] + 2\sqrt{d_R\,|c_j|\,\mathbb{E}\bigl[|h_j(Z_R)|\bigr]}.$$
Multiplying by $v_j$, summing over $j \in J_+$, and applying Cauchy–Schwarz to the second term gives
$$(1 - d_R)\,C \;\le\; \sinh(\varepsilon)\,E + 2\sqrt{d_R\,C\,E}, \qquad C := \sum_{j \in J_+} v_j |c_j| \ge \gamma_2(A), \quad E := \sum_{j \in J_+} v_j \mathbb{E}\bigl[|h_j(Z_R)|\bigr].$$
To upper-bound $E$, apply Cauchy–Schwarz *inside* the expectation for each fixed realization $z \in \mathbb{R}^m$:
$$\sum_{j \in J_+} v_j |h_j(z)| \le \sqrt{\sum_{j \in J_+} v_j h_j(z)^2} = \sqrt{\sum_{j \in J_+} \bigl\langle \mathrm{diag}(u)^{1/2} z,\, W e_j \bigr\rangle^2} = \bigl\|W^T \mathrm{diag}(u)^{1/2} z\bigr\|_2 \le \|W\|_{\mathrm{op}}\,\bigl\|\mathrm{diag}(u)^{1/2} z\bigr\|_2.$$
Since $\|W\|_{\mathrm{op}} = 1$ and $\sum_i u_i = 1$, we have $\|\mathrm{diag}(u)^{1/2} z\|_2 \le \|z\|_\infty$ (and for $u = \mathbf{1}_m$, $\|\mathrm{diag}(u)^{1/2} z\|_2 = \|z\|_2$). Taking expectations over $z = Z_R$ gives $E \le \mathbb{E}[\|Z_R\|_\infty] \le \alpha$ (resp. $E \le \mathbb{E}[\|Z_R\|_2] \le \alpha$). Solving the quadratic $(1 - d_R) C \le \sinh(\varepsilon) E + 2\sqrt{d_R C E}$ for $E/C$ and using $C \ge \gamma_2(A)$, $\alpha \ge E$ yields $\alpha \ge \Phi(\varepsilon, \delta_R)\,\gamma_2(A)$. Letting $R \to \infty$ (so $\delta_R \to \delta$ and $\Phi(\varepsilon, \delta_R) \to \Phi(\varepsilon, \delta)$ by continuity) proves Parts 1 and 2.

**Proof of Part 3 ($\rho$-zCDP):** Let $M$ be any $\rho$-zCDP mechanism with $\alpha := \sup_{x \in \mathbb{Z}_{\ge 0}^N} \max_{i \in [m]} \sqrt{\mathbb{E}[(M(x)_i - (Ax)_i)^2]}$ (so $\mathbb{E}[\|\mathrm{diag}(u)^{1/2}(M(x) - Ax)\|_2^2] \le \alpha^2$ for every $x$; for $\gamma_F$ take $u = \mathbf{1}_m$ and $\alpha = \sup_x \sqrt{\mathbb{E}[\|M(x) - Ax\|_2^2]}$). To avoid any boundary blow-up in $\chi^2$-divergence, fix $R \ge 1$, sample $s \sim \mathrm{Unif}(\{0, \dots, R-1\}^N)$, and for each $j \in J_+$ compare the **coupled shifted boxes**:
$$P_R := M(s) - A s, \qquad Q_R^{(j)} := M(s + e_j) - A s = \bigl(M(s + e_j) - A(s + e_j)\bigr) + a_j.$$
1. *Exact $\chi^2$ bound (zero boundary loss):* Since $M(s + e_j)$ and $M(s)$ are neighboring for **every** $s \in \{0, \dots, R-1\}^N$ and $\chi^2$-divergence is jointly convex and translation-invariant,
   $$\chi^2\bigl(Q_R^{(j)} \,\|\, P_R\bigr) \;\le\; \frac{1}{R^N}\sum_{s \in \{0,\dots,R-1\}^N} \chi^2\bigl(M(s + e_j) - As \,\|\, M(s) - As\bigr) \;\le\; e^{2\rho} - 1.$$
2. *Telescoping mean difference:* By cancelling interior indices $s$ with $1 \le s_j \le R-1$,
   $$\mathbb{E}\bigl[h_j(Q_R^{(j)})\bigr] - \mathbb{E}\bigl[h_j(P_R)\bigr] = c_j + \frac{1}{R^N}\sum_{s : s_j = R-1} \mathbb{E}\bigl[h_j(M(s + e_j) - A(s + e_j))\bigr] - \frac{1}{R^N}\sum_{s : s_j = 0} \mathbb{E}\bigl[h_j(M(s) - As)\bigr].$$
   Since $|h_j(z)| \le \frac{\|W e_j\|_2}{\sqrt{v_j}}\|\mathrm{diag}(u)^{1/2} z\|_2 \le \frac{1}{\sqrt{v_j}}\|\mathrm{diag}(u)^{1/2} z\|_2$, each boundary term has absolute value at most $\frac{\alpha}{R\sqrt{v_j}}$, so
   $$\Bigl|\mathbb{E}\bigl[h_j(Q_R^{(j)})\bigr] - \mathbb{E}\bigl[h_j(P_R)\bigr] - c_j\Bigr| \;\le\; \frac{2\alpha}{R\sqrt{v_j}}.$$
3. *Cauchy–Schwarz on $\chi^2$-divergence:* By the variational/Cauchy–Schwarz bound for $\chi^2$-divergence (applying to $\pm h_j$),
   $$\Bigl|\mathbb{E}\bigl[h_j(Q_R^{(j)})\bigr] - \mathbb{E}\bigl[h_j(P_R)\bigr]\Bigr| \;\le\; \sqrt{\chi^2\bigl(Q_R^{(j)} \,\|\, P_R\bigr)} \cdot \sqrt{\mathrm{Var}(h_j(P_R))} \;\le\; \sqrt{e^{2\rho} - 1} \cdot \sqrt{\mathbb{E}\bigl[h_j(P_R)^2\bigr]}.$$
   Hence $c_j - \frac{2\alpha}{R\sqrt{v_j}} \le \sqrt{e^{2\rho} - 1}\sqrt{\mathbb{E}[h_j(P_R)^2]}$. Multiplying by $v_j$, summing over $j \in J_+$, and applying Jensen's inequality gives
   $$\gamma_2(A) - \frac{2\alpha}{R}\sum_{j \in J_+}\sqrt{v_j} \;\le\; \sqrt{e^{2\rho} - 1}\sqrt{\sum_{j \in J_+} v_j\,\mathbb{E}\bigl[h_j(P_R)^2\bigr]} = \sqrt{e^{2\rho} - 1}\sqrt{\mathbb{E}\bigl[\|W^T \mathrm{diag}(u)^{1/2} P_R\|_2^2\bigr]} \;\le\; \sqrt{e^{2\rho} - 1}\,\alpha.$$
   Letting $R \to \infty$ (since $\sum_{j \in J_+} \sqrt{v_j} \le \sqrt{N} < \infty$) proves $\alpha \ge \frac{1}{\sqrt{e^{2\rho} - 1}}\gamma_2(A)$ (and $\frac{1}{\sqrt{e^{2\rho}-1}}\gamma_F(A)$ for $u = \mathbf{1}_m$).

The matching upper bounds $\frac{1}{\sqrt{2\rho}}\gamma_2(A)$ and $\frac{1}{\sqrt{2\rho}}\gamma_F(A)$ follow immediately from the Gaussian factorization mechanism $M(x) = Ax + B z$ with $A = BC$, $\|C\|_{1\to 2} = 1$, and $z \sim \mathcal{N}(0, \frac{1}{2\rho} I)$. $\square$

### Corollary 1 (Tightness of the Remaining $\Theta(\sqrt{\log m})$ Gap in $\ell_\infty$)
For fixed $\varepsilon \in (0, 1]$ and $\delta \in (0, 1/4]$:
$$\Omega\!\left(\frac{1}{\varepsilon + \delta}\right)\gamma_2(A) \;\le\; \mathrm{opt}_{\varepsilon,\delta}(A) \;\le\; O\!\left(\frac{\sqrt{\log(1/\delta)\log m}}{\varepsilon}\right)\gamma_2(A).$$
At fixed $(\varepsilon, \delta)$, the $\Theta(\sqrt{\log m})$ ratio between upper and lower bounds is **unimprovably tight**:
- *Lower bound achieved:* $A = \mathbf{1}_m \mathbf{1}_N^T$ has $\gamma_2(A) = 1$ and $\mathrm{opt}_{\varepsilon,\delta}(A) = \Theta(1/\varepsilon)$; $A = I_m$ has $\gamma_2(I_m) = 1$ and $\mathrm{opt}_{\varepsilon,\delta}(I_m) = O(\frac{\log(1/\delta)}{\varepsilon})$ via independent truncated Laplace noise $Z_i \sim \mathrm{Lap}(1/\varepsilon)$ truncated to $[-\frac{1}{\varepsilon}\ln(e^\varepsilon/\delta),\, \frac{1}{\varepsilon}\ln(e^\varepsilon/\delta)]$ (since neighboring databases differ in only one coordinate, independent truncation on each coordinate is $(\varepsilon,\delta)$-DP with deterministic $\ell_\infty$ error $\le \frac{1}{\varepsilon}\ln(e^\varepsilon/\delta)$ independent of $m$).
- *Upper bound achieved:* For $H_d \in \{\pm 1/\sqrt{d}\}^{2^d \times d}$ ($m = 2^d$), $\gamma_2(H_d) = 1$, while $\|H_d y\|_\infty = \|y\|_1/\sqrt{d}$ reduces releasing $H_d x$ in $\ell_\infty$ to releasing $x \in \mathbb{Z}_{\ge 0}^d$ in $\ell_1$, which forces $\mathrm{opt}_{\varepsilon,\delta}(H_d) = \Omega(\sqrt{d}/\varepsilon) = \Omega(\sqrt{\log m}/\varepsilon)$ even at constant $\delta < 1/4$ (e.g., via $x_j \sim \mathrm{Unif}\{0, \lfloor 1/(4\varepsilon)\rfloor\}$ independently). Similarly, for $T_m$, $\gamma_2(T_m) = \Theta(\log m)$ while $\mathrm{opt}_{\varepsilon,\delta}(T_m) = \Theta((\log m)^{3/2})$ (Bairaktari–Dahl–Larsen 2026).

---

## 4. Subproblem 2: Unconditional Poly-Time $O(\log^2 m)$-Approximation for Pure DP in $\ell_\infty$ (Theorem 2)

For pure DP ($\delta = 0$) in the standard convex-body model ($K = A B_1^N$, i.e., $x \in \mathbb{R}^N$ with $\|x - x'\|_1 \le 1$, where $\mathrm{opt}_{\varepsilon/k, 0}(A) = k\,\mathrm{opt}_{\varepsilon,0}(A)$ exactly), let $W^*_{\varepsilon,0}(A) := \mathrm{opt}_{\varepsilon,0}^{\text{worst-coord RMSE}}(A)$ and $\mathrm{opt}_{\varepsilon,0}^{\mathrm{RMS}-\infty}(A) := \inf_M \sup_x \sqrt{\mathbb{E}[\|M(x)-Ax\|_\infty^2]}$.

### Lemma 2 (Median-of-5 Moment Equivalence)
For any matrix $A$ and any $\varepsilon > 0$ (in the continuous $K = A B_1^N$ model):
$$W^*_{\varepsilon,0}(A) \;\le\; \mathrm{opt}_{\varepsilon,0}^{\mathrm{RMS}-\infty}(A) \;\le\; 5\sqrt{14}\,\mathrm{opt}_{\varepsilon,0}(A) \;<\; 19\,\mathrm{opt}_{\varepsilon,0}(A).$$
*(In the discrete $x \in \mathbb{Z}_{\ge 0}^N$ model, the same argument yields $W^*_{5\varepsilon, 0}(A) \le \sqrt{14}\,\mathrm{opt}_{\varepsilon, 0}(A)$ and $W^*_{\varepsilon,0}(A) \le \mathrm{opt}_{\varepsilon,0}^{\mathrm{RMS}-\infty}(A)$.)*

*Proof.* Take an $(\varepsilon/5, 0)$-DP mechanism $M_0$ achieving expected $\ell_\infty$ error $\beta = 5\,\mathrm{opt}_{\varepsilon,0}(A)$, run $5$ independent copies $Y_1, \dots, Y_5$, and output the coordinatewise median $\bar{Y} = \mathrm{med}(Y_1, \dots, Y_5)$. By basic composition, $\bar{Y}$ is $(\varepsilon, 0)$-DP. If $\|\bar{Y} - Ax\|_\infty > t$, then for some coordinate at least $3$ of the $5$ runs deviate by $> t$, so at least $3$ of $\|Y_s - Ax\|_\infty$ exceed $t$. By Markov's inequality,
$$\mathbb{P}\bigl(\|\bar{Y} - Ax\|_\infty > t\bigr) \le \binom{5}{3}\min\!\left(1, \frac{\beta}{t}\right)^3 = 10\min\!\left(1, \frac{\beta^3}{t^3}\right).$$
Integrating $2t\,\mathbb{P}(> t)$ from $0$ to $\infty$ gives
$$\mathbb{E}\bigl[\|\bar{Y} - Ax\|_\infty^2\bigr] \le \int_0^{10^{1/3}\beta} 2t\,dt + \int_{10^{1/3}\beta}^\infty \frac{20\beta^3}{t^2}\,dt = 3\cdot 10^{2/3}\beta^2 < 14\beta^2. \qquad \square$$

### Theorem 2 (Unconditional Polynomial-Time Reduction from Pure-DP $\ell_\infty$ to $\ell_2$)
Suppose we have a polynomial-time $\beta$-approximation oracle $\mathcal{O}$ for pure-DP $\ell_2$-error (namely, Bhaskara–Dadush–Krishnaswamy–Talwar (STOC 2012), which runs in $\mathrm{poly}(m, N)$ time and outputs a samplable log-concave pure $\varepsilon$-DP additive-noise mechanism with $\beta = O(\log m)$ in $\ell_2$, i.e., $O(\log^2 m)$ in $\ell_2^2$). Then there is a polynomial-time pure $\varepsilon$-DP mechanism achieving:
1. **Worst-coordinate RMSE:** $O(\beta)\,W^*_{\varepsilon,0}(A) = O(\log m)\,W^*_{\varepsilon,0}(A)$.
2. **Expected $\ell_\infty$-error:** $O(\beta \log m)\,W^*_{\varepsilon,0}(A) = O(\log^2 m)\,\mathrm{opt}_{\varepsilon,0}(A)$ (in the continuous $K = A B_1^N$ model; and $O(\log^2 m)\,\mathrm{opt}_{\varepsilon,0}^{\mathrm{RMS}-\infty}(A)$ in the discrete $x \in \mathbb{Z}_{\ge 0}^N$ model).

*Proof.*
**Step 1 (Truncated-Simplex Minimax Formulation).**
Define the truncated simplex $\Delta_m^{(1/2)} := \{u \in \Delta_m : u_i \ge \frac{1}{2m}\;\forall i \in [m]\}$. For every $u \in \Delta_m^{(1/2)}$, $\mathrm{diag}(u)^{1/2}$ is invertible with $\max_i u_i^{-1} \le 2m$. Given $u \in \Delta_m^{(1/2)}$, invoke $\mathcal{O}$ on $A_u := \mathrm{diag}(u)^{1/2} A$ to obtain a log-concave pure $\varepsilon$-DP additive-noise vector $\tilde{Z}^{(u)}$, and set $Z^{(u)} := \mathrm{diag}(u)^{-1/2} \tilde{Z}^{(u)}$. Because $\mathrm{diag}(u)^{-1/2}$ is a linear bijection, $M_u(x) = Ax + Z^{(u)}$ is pure $\varepsilon$-DP and satisfies
$$\sum_{i=1}^m u_i\,\mathbb{E}\bigl[(Z^{(u)}_i)^2\bigr] = \mathbb{E}\bigl[\|\tilde{Z}^{(u)}\|_2^2\bigr] \;\le\; \beta^2 \bigl(\mathrm{opt}_{\varepsilon,0}^{\ell_2}(A_u)\bigr)^2 \;\le\; \beta^2 \bigl(W^*_{\varepsilon,0}(A)\bigr)^2 =: V^*,$$
where the second inequality holds because any pure $\varepsilon$-DP mechanism with worst-coordinate variance $\le W^2$ has $u$-weighted $\ell_2^2$ error $\sum_i u_i \mathbb{E}[Z_i^2] \le W^2$. Crucially, since $u_i \ge \frac{1}{2m}$ for all $i \in [m]$, the per-coordinate variance vector $\ell^{(u)}_i := \mathbb{E}[(Z^{(u)}_i)^2]$ automatically satisfies the **width bound**
$$0 \le \ell^{(u)}_i \le \frac{V^*}{u_i} \le 2m\,V^* \qquad \forall i \in [m].$$

**Step 2 (Guess-and-Double MWU in $O(m \log^2 m)$ Oracle Calls).**
Since every $Z^{(u)}$ is a linear image of a log-concave distribution (BDKT uses products of $L_k$-norm mechanisms on orthogonal subspaces), Borell's lemma gives $\mathbb{E}[(Z^{(u)}_i)^4] \le C_4 (\ell^{(u)}_i)^2$ for a universal constant $C_4$. Hence median-of-means over $O(\log(m T/\gamma))$ independent samples estimates every $\ell^{(u)}_i$ to multiplicative accuracy $1 \pm 0.05$ with probability $\ge 1 - \gamma$.

Notice that for the uniform distribution $u^{(0)} = \frac{1}{m}\mathbf{1}_m$, every $u \in \Delta_m$ satisfies $u_i \le m u^{(0)}_i$, so $\phi(u^{(0)}) \le (W^*_{\varepsilon,0}(A))^2 \le m\,\phi(u^{(0)})$, where $\phi(u) := (\mathrm{opt}_{\varepsilon,0}^{\ell_2}(A_u))^2$. Thus $\hat{V}_0 := \langle u^{(0)}, \hat{\ell}^{(u^{(0)})}\rangle$ brackets $V^*$ within a factor of $O(m \beta^2)$. Maintain a guess $V$ (initialized at $\hat{V}_0 / (2\beta^2)$) and run $T = \lceil 8 m \ln m \rceil$ rounds of Multiplicative Weights Update over $p^{(t)} \in \Delta_m$:
- Set $u^{(t)} := \frac{1}{2} p^{(t)} + \frac{1}{2m}\mathbf{1}_m \in \Delta_m^{(1/2)}$ and call $\mathcal{O}$ on $A_{u^{(t)}}$ to obtain $Z^{(t)}$ and estimated variances $\hat{\ell}^{(t)}$.
- If $\hat{V}_t := \langle u^{(t)}, \hat{\ell}^{(t)} \rangle > 1.05\,V$, double $V \leftarrow 2V$ and restart (at most $O(\log(m\beta))$ restarts, and at termination $V \le 2.1\,V^*$).
- Otherwise, $\hat{\ell}^{(t)}_i \in [0, 2.1 m V]$ and $\langle p^{(t)}, \hat{\ell}^{(t)} \rangle \le 2\langle u^{(t)}, \hat{\ell}^{(t)} \rangle \le 2.1\,V$. Update
  $$p^{(t+1)}_i \propto p^{(t)}_i \exp\!\left(\eta\,\frac{\hat{\ell}^{(t)}_i}{2.1 m V}\right), \qquad \eta = \frac{1}{2}.$$

By the standard MWU regret guarantee (Arora–Hazan–Kale), upon completing $T = \lceil 8 m \ln m \rceil$ rounds without restart, for every coordinate $j \in [m]$:
$$\frac{1}{T}\sum_{t=1}^T \hat{\ell}^{(t)}_j \;\le\; \frac{1}{1-\eta}\cdot\frac{1}{T}\sum_{t=1}^T \langle p^{(t)}, \hat{\ell}^{(t)} \rangle + \frac{2.1 m V \ln m}{\eta T} \;\le\; 4.2\,V + 0.525\,V = 4.725\,V.$$
Thus the uniform mixture $Z_{\mathrm{mix}}$ (pick $t \sim \mathrm{Unif}([T])$ and add $Z^{(t)}$) is **pure $\varepsilon$-DP** (mixtures preserve pure DP) and satisfies
$$\max_{j \in [m]} \sqrt{\mathbb{E}\bigl[(Z_{\mathrm{mix}})_j^2\bigr]} \;\le\; \sqrt{5 V} \;\le\; 4\,\beta\,W^*_{\varepsilon,0}(A) = O(\log m)\,W^*_{\varepsilon,0}(A).$$

**Step 3 (Coordinatewise Median Boosting to $\ell_\infty$).**
Let $k := 2\lceil \log_2 m \rceil + 1 = O(\log m)$. Run $k$ independent copies $Z^{(1)}, \dots, Z^{(k)}$ of $Z_{\mathrm{mix}}$ at privacy budget $\varepsilon/k$ each (pure $\varepsilon$-DP by basic composition) and output $Ax + Z_{\mathrm{med}}$ where $Z_{\mathrm{med}, i} := \mathrm{median}(Z^{(1)}_i, \dots, Z^{(k)}_i)$. Each copy has per-coordinate variance $\le k^2 \sigma^2$, where $\sigma := 4\beta W^*_{\varepsilon,0}(A)$. For any $t \ge 4 k \sigma$, Chebyshev's inequality gives $\mathbb{P}(|Z^{(s)}_i| > t) \le (k\sigma/t)^2$, so
$$\mathbb{P}\bigl(|Z_{\mathrm{med}, i}| > t\bigr) \le \binom{k}{\frac{k+1}{2}}\left(\frac{k\sigma}{t}\right)^{k+1} \le 2^k \left(\frac{k\sigma}{t}\right)^{k+1}.$$
By union bound over $i \in [m]$ and integrating from $t_0 = 4 k \sigma$ to $\infty$:
$$\mathbb{E}\bigl[\|Z_{\mathrm{med}}\|_\infty\bigr] \le t_0 + m \cdot 2^k (k\sigma)^{k+1} \cdot \frac{t_0^{-k}}{k} = 4 k \sigma + m \cdot 2^{-k} \sigma \le (4k + 1)\sigma = O(\beta \log m)\,W^*_{\varepsilon,0}(A).$$
Combining with Lemma 2 yields $O(\log^2 m)\,\mathrm{opt}_{\varepsilon,0}(A)$. $\square$

---

## 5. Exact Bottlenecks Preventing $O(1)$ or $O(\log\log m)$ Pure-DP $\ell_\infty$ Approximation

Why does closing the $O(\log^2 m)$ gap down to $O(1)$ or $O(\log\log m)$ remain open? We identify **three precise mathematical barriers**:

1. **Barrier 1: Universal Failure of All Single-Scale Geometric Lower Bounds on $T_m$.**
   Consider the $m \times m$ prefix-sum matrix $T_m$ ($K = T_m B_1^m = \{y : |y_1| + \sum_{i=2}^m |y_i - y_{i-1}| \le 1\}$, the unit ball of total variation $\mathrm{BV}_1([m])$):
   - *Coordinate-projection volume bound:* Every $k$-coordinate projection of $T_m B_1^m$ is $T_k B_1^k$ of volume $2^k/k!$, so $\max_R |R|\cdot \mathrm{vol}(P_R K)^{1/|R|}/\mathrm{vol}(B_\infty^{|R|})^{1/|R|} = \Theta(1)$.
   - *Single-scale $\ell_\infty$-packing / entropy-radius bound $\Phi_\infty(K) := \sup_{r>0} r \ln \mathcal{N}(K, r B_\infty)$:* Greedy $r$-quantization shows every $y \in \mathrm{BV}_1([m])$ can be $r$-approximated in $\ell_\infty$ by a step function with at most $\lfloor 1/r \rfloor$ jumps of $\pm r$, so $\ln \mathcal{N}(K, r B_\infty) \le \frac{1}{r}\ln(2m+2)$ for all $r > 0$, giving $\Phi_\infty(T_m B_1^m) = \Theta(\log m)$.
   - *Dual nuclear norm / $\gamma_2$ bound (Theorem 1):* $\gamma_2(T_m) = \Theta(\log m)$.
   - *True minimax pure-DP $\ell_\infty$ error:* $\mathrm{opt}_{1,0}(T_m) = \Theta(\log^2 m)$ (Bairaktari–Dahl–Larsen, `arXiv:2607.00876`, matching the Binary Tree Laplace Mechanism even offline!).
   - **Consequence:** Every known single-scale lower bound ($\mathrm{VolLB}_\infty$, $\Phi_\infty$, $\gamma_2$, $\mathrm{herdisc}$) underestimates $\mathrm{opt}_{1,0}(T_m)$ by at least $\Omega(\log m)$. Achieving an $o(\log m)$-approximation requires a **multi-scale chaining / tree-structured lower bound** analogous to Talagrand's $\gamma_1$ functional for sub-exponential processes (not just Dudley's supremum $\Phi_\infty$), plus a matching mechanism!

2. **Barrier 2: Separation Between Worst-Coordinate RMSE $W^*_{\varepsilon,0}(A)$ and $\mathrm{opt}_{\varepsilon,0}(A)$.**
   On $A = I_m$, $W^*_{1,0}(I_m) = \Theta(1)$ while $\mathrm{opt}_{1,0}(I_m) = \Theta(\log m)$; on $A = \mathbf{1}_m \mathbf{1}_N^T$, $W^*_{1,0}(A) = \Theta(1)$ AND $\mathrm{opt}_{1,0}(A) = \Theta(1)$. Thus any algorithm that factors through $W^*_{\varepsilon,0}(A)$ alone (via marginal variances, discarding joint correlation structure across coordinates) inherently loses $\Theta(\log m)$ on one of these two matrices.

3. **Barrier 3: Privacy-Budget Splitting in Orthogonal Decompositions & Loss of Log-Concavity under Mixtures.**
   Even after Klartag and Lehec's affirmative resolution of Bourgain's Slicing Conjecture (GAFA 2025, $L_K = O(1)$), the BDKT (2012) $\ell_2$ algorithm still incurs an $O(\log m)$ factor in $\ell_2$ from splitting $\varepsilon$ across $O(\log m)$ orthogonal subspace levels. Moreover, MWU mixtures of log-concave mechanisms are not log-concave, which is why Step 3 of Theorem 2 requires median boosting rather than Borell's sub-exponential tail inequality directly. (Replacing the MWU mixture by a single **convex/log-concave** $L$-norm body $L \supseteq K$ that achieves $W^*_{\varepsilon,0}(A)$ up to $O(1)$ would immediately drop one $\log m$ factor on matrices where $\mathrm{opt} \asymp (\log m) W^*$, though Barrier 1 & Barrier 2 still obstruct $o(\log m)$ overall.)

---

## 6. Brutal Self-Adversarial Audit

Every lemma and proof step was audited for subtle failure modes; the following potential traps were caught and resolved:

1. **Trap 1 (Caught & Fixed — Sampling Error in Fingerprinting Attacks):** An initial attempt to prove Theorem 1 via i.i.d. user sampling + Stein/Beta(3,3) score attacks failed because $M(x)$ estimates the *empirical* $Ax$ rather than the *population* $\mathbb{E}[Ax|\theta]$, creating an $O(\|\tilde{A}\|_F/\sqrt{n})$ sampling variance that diverged when multiplied by $n$. **Resolution:** Moving directly to finite-box averaging $Z_R = M(s) - As$ and applying exact 1D Shift-Indistinguishability (Lemma 1) to the linear functionals $h_j(z) = v_j^{-1/2}\langle \mathrm{diag}(u)^{1/2} z, W e_j\rangle$ bypassed population sampling completely and yielded a 15-line proof with strictly better constants and no $\delta \ll 1/\sqrt{r}$ restriction.
2. **Trap 2 (Caught & Fixed — Boundary Blow-Up of $\chi^2$-Divergence in $\rho$-zCDP):** In finite-box averaging $Z_R$, a $1/R$ boundary event adds $+1/R$ to $\delta$ in $(\varepsilon,\delta)$-DP, but can make $\chi^2(Z_R + a_j \| Z_R) = \infty$! **Resolution:** In Theorem 1(3), we instead compared the coupled shifted boxes $P_R = M(s) - As$ and $Q_R^{(j)} = M(s + e_j) - As$, which are neighboring for **every** $s \in \{0, \dots, R-1\}^N$ (giving exact $\chi^2 \le e^{2\rho} - 1$ by joint convexity with **zero** boundary error), while pushing the $1/R$ boundary term cleanly into the bounded linear expectation $\mathbb{E}[h_j(Q_R^{(j)})] - \mathbb{E}[h_j(P_R)] = c_j + O(\alpha/(R\sqrt{v_j})) \to c_j$.
3. **Trap 3 (Caught & Fixed — Unbounded Width on $\Delta_m$ in MWU):** Running MWU directly on $\Delta_m$ allows $u_i \to 0$, making $\mathbb{E}[(Z^{(u)}_i)^2]$ unbounded. **Resolution:** Restricting to the truncated simplex $\Delta_m^{(1/2)}$ guarantees $u_i \ge \frac{1}{2m}$, automatically bounding the width by $2m V^*$ while losing at most a factor of $2$ in $\max_j \mathbb{E}[Z_j^2]$.
4. **Trap 4 (Caught & Noted — Continuous vs. Discrete Scaling in Lemma 2 / Theorem 2):** Exact homogeneity $\mathrm{opt}_{\varepsilon/k, 0}(A) = k\,\mathrm{opt}_{\varepsilon,0}(A)$ holds in the continuous $K = A B_1^N$ model; in the discrete $x \in \mathbb{Z}_{\ge 0}^N$ model, Theorem 2's $O(\log^2 m)$ approximation is stated cleanly against $\mathrm{opt}_{\varepsilon,0}^{\mathrm{RMS}-\infty}(A)$ without invoking unproved discrete scaling.
5. **Trap 5 (Caught & Verified — Sign & Atomicity in Lemma 1):** In Lemma 1, $\{Y \le -T\} \cup \{Y > T - c\} \subseteq \{|Y| > T - c\}$ holds strictly (even for atomic/discrete distributions like the Discrete Geometric Mechanism) because $T > c \implies T > T - c > 0$. Exact equality $\mathbb{E}[|Y|] = 1/\sinh(\varepsilon)$ on the Discrete Geometric Mechanism was verified numerically to $10^{-12}$.

---

## 7. Numerical Verification Summary (`verify.py`)

We implemented and ran [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-02/verify.py) (using `numpy`, `scipy`, and `cvxpy`/Clarabel), verifying all primal/dual SDPs (duality gap $< 4 \times 10^{-8}$ on every matrix), exact `herdisc` (brute force for $N \le 10$), exact closed forms, and Theorem 1's lower bounds across all required matrix families. All assertions passed with exit code 0:

### A. 1D Shift-Indistinguishability Lemma (Theorem 1 / Lemma 1)
- **Pure DP ($\delta = 0$, $c = 1$):** Discrete Geometric noise achieves $\mathbb{E}[|Y|] / (1/\sinh(\varepsilon)) = 1.000000$ across $\varepsilon \in \{0.01, 0.1, 0.5, 1.0, 2.0\}$; Laplace noise sits at ratio $1.0000$ ($\varepsilon = 0.01$) to $1.1752$ ($\varepsilon = 1.0$).
- **Total-Variation DP ($\varepsilon = 0$, $Y \sim \mathrm{Unif}[-L, L]$, $\delta = 1/(2L)$):** Ratio $\mathbb{E}[|Y|]/\mathrm{LB} = 2.008$ at $\delta = 0.001$ (tight to factor $2$).
- **Gaussian Mechanism (exact Balle–Wang $(\varepsilon, \delta)$):** Ratio $\mathbb{E}[|Y|]/\mathrm{LB} \in [1.78, 2.58]$ across all tested $(\varepsilon, \sigma)$.
- **$\rho$-zCDP:** Gaussian RMS / $\frac{1}{\sqrt{e^{2\rho}-1}} = 1.000500$ at $\rho = 0.001$ and $1.005021$ at $\rho = 0.01$.

### B. Explicit Matrix Families ($\gamma_2$, Dual Nuclear Norm, $\mathrm{herdisc}$, $\gamma_G$, $\gamma_F$)

| Matrix | Shape | $\gamma_2(A)$ | Dual Err | $\mathrm{herdisc}(A)$ | $\gamma_2/\mathrm{herdisc}$ | $\mathrm{herdisc}/\gamma_2$ | $\gamma_G$ | $\gamma_F(A)$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Identity $I_{16}$ | $16 \times 16$ | $1.0000$ | $3.1\text{e-}9$ | $1.0000$ | $1.000$ | $1.000$ | $2.0790$ | $4.0000$ |
| Prefix-sum $T_4$ | $4 \times 4$ | $1.3261$ | $2.3\text{e-}9$ | $1.0000$ | $1.326$ | $0.754$ | $1.8386$ | $2.6219$ |
| Prefix-sum $T_{16}$ | $16 \times 16$ | $1.7045$ | $4.6\text{e-}9$ | $1.0000$ | $1.704$ | $0.587$ | $3.2710$ | $6.7576$ |
| Prefix-sum $T_{32}$ | $32 \times 32$ | $1.9054$ | $1.1\text{e-}8$ | $1.0000$ | $1.905$ | $0.525$ | $4.1023$ | $10.7033$ |
| Hypercube $H_4$ | $16 \times 4$ | $1.0000$ | $5.8\text{e-}9$ | $2.0000$ | $0.500$ | $2.000$ | $1.5903$ | $4.0000$ |
| Hypercube $H_5$ | $32 \times 5$ | $1.0000$ | $7.0\text{e-}10$ | $2.2361$ | $0.447$ | $2.236$ | $1.7907$ | $5.6569$ |
| FullRankBin $E_{32}$ ($|\det|=1$) | $32 \times 32$ | $1.7640$ | $7.6\text{e-}9$ | $\ge 3.0000$ | $\le 0.588$ | $\ge 1.701$ | $3.8223$ | $9.3493$ |
| Hadamard $W_8$ | $8 \times 8$ | $2.8284$ | $6.9\text{e-}11$ | $5.0000$ | $0.566$ | $1.768$ | $5.0467$ | $8.0000$ |
| Hadamard $W_{32}$ | $32 \times 32$ | $5.6569$ | $6.2\text{e-}10$ | — | — | — | $13.2429$ | $32.0000$ |
| ProjPlane $\mathrm{PG}(2,2)$ | $7 \times 7$ | $1.6408$ | $6.1\text{e-}10$ | $3.0000$ | $0.547$ | $1.828$ | $2.8017$ | $4.3410$ |
| ProjPlane $\mathrm{PG}(2,5)$ | $31 \times 31$ | $2.3575$ | $7.6\text{e-}11$ | — | — | — | $5.4933$ | $13.1259$ |
| CompleteGraph $K_{10}$ | $45 \times 10$ | $1.4000$ | $1.4\text{e-}8$ | $2.0000$ | $0.700$ | $1.429$ | $3.1149$ | $9.3915$ |
| RandSign $32 \times 8$ | $32 \times 8$ | $2.8069$ | $2.1\text{e-}8$ | $5.0000$ | $0.561$ | $1.781$ | $5.7255$ | $15.5471$ |

### C. Prefix-Sum Scaling ($m = 4 \dots 256$) & Pure-DP Bounds ($\varepsilon = 1$)
- For $T_m$, the explicit Toeplitz square-root factorization $T_m = L^2$ matches $\frac{1}{\pi}\ln m + 1.066$ up to $m = 256$, and $\gamma_G(L)/(\ln m)^{3/2}$ stabilizes around $0.57$, confirming $\gamma_G(T_m) = \Theta((\ln m)^{3/2})$.
- On all benchmark matrices at $\varepsilon = 1$, Theorem 1's pure-DP lower bound $\gamma_2(A)/\sinh(1)$ lies strictly below every tested pure-DP mechanism (e.g., $I_{16}$: LB $0.851$ vs. Laplace $3.351$; $H_4$: LB $0.851$ vs. post-processed Laplace $2.007$; $W_{16}$: LB $3.404$ vs. $11.047$; $T_{32}$: LB $1.621$ vs. $9.048$).
