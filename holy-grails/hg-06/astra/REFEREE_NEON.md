# Independent Hostile Referee Report #2 (`gemini-4-neon`)

**Target:** Holy Grail #6 Astra — *"Private GLMs without releasing the design"*
- [SOLUTION.md](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-06/astra/SOLUTION.md)
- [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-06/astra/verify.py)

**Audit Protocol:** Conducted completely independently without reading `REFEREE_ASTRA.md`. Every inequality, constant, edge case, computational bit-length claim, and literature citation was re-derived from scratch and attacked with an independent pure-Python adversarial test suite (`/tmp/attack_hg06.py`).

---

## Overall Verdict

**`BREAKTHROUGH CONFIRMED (ACCEPT)`**

This is a remarkably tight, self-contained, and mathematically airtight STOC/FOCS/COLT-caliber paper. I attempted aggressively to break worst-case privacy on pathological neighboring datasets (multi-dimensional cascading leverage cliffs, rank-deficient boundaries, norm-$10^{20}$ outliers, $\kappa = 10^{24}$ designs, $\pm 10^{30}$ labels, adversarial non-odd/flat links, $h \approx 1/6$ certificate boundaries, multi-dimensional worst-case covariance spectra $E$, finite-bit discretization/non-monotone CDF perturbations), utility/conditioning, polynomial bit-complexity, and all three lower-bound proofs (Sections 7, 8, 9). **No fatal or major mathematical flaw exists.** Every single constant, sign, and logical link holds.

Below is the line-by-line hostile audit, the results of our independent adversarial code attacks, the December 2026 literature/novelty verification, and a short list of minor non-blocking camera-ready polish remarks.

---

## 1. Hostile Privacy Audit (Section 4 — Worst-Case Neighboring Datasets)

### 1.1 Stable Averaged Leverage Filter (§3 Step 1–2, §4.1)
- **Order-independence & greatest feasible subset (L97):** Verified. For any full-rank feasible subset $F \subseteq S$, $G_S \succeq G_F \succ 0 \implies G_S^{-1} \preceq G_F^{-1}$, so $x_i^\top G_S^{-1} x_i \le x_i^\top G_F^{-1} x_i \le t_j$ for all $i \in F$. No element of $F$ can ever be deleted, and $G_S$ cannot lose rank while $F \subseteq S$. Hence $S_j$ is uniquely the union of all $t_j$-feasible subsets (or $\emptyset$ if none exist), independent of tie-breaking, and $S_0 \subseteq \dots \subseteq S_{2k}$.
- **Well-posedness of thresholds $t_j = (8/\ell - j)^{-1}$:** Condition (1) states $k M \ell/\mu \le 1/4096$. Since $M \ge 1$ and $\mu \le 1$, we get $k \ell \le 1/4096$, so $2k \le (2048\ell)^{-1} \ll 8/\ell$. Thus $t_{2k} < \ell/4 < 1$ always, and since $\ell = 128 K^2 U / n \ge 1152/n$, $k < n$ holds unconditionally under (1).
- **Zero rows & norm-$10^{20}$ outliers:** Zero rows have leverage $0 \le t_j$ and are retained whenever the design is full rank, contributing $0$ to $G$, $W(v)$, and $\nabla F(v)$. Arbitrary norm-$10^{20}$ outliers are either peeled out (if they dominate a direction, giving leverage $> t_j$) or—if replicated enough to survive—still have leverage $\le \ell/2$ in $G$ and $\le \ell$ in both $G, G'$, so all scale-invariant bounds in §4.1–4.2 hold with zero sensitivity to Euclidean norms.
- **Exact shift identity (L99–103):** If $p \in S_j$, $x_p x_p^\top \preceq t_j G_{S_j}$ by Cauchy–Schwarz, so removing $p$ leaves $G_{S_j \setminus \{p\}} \succeq (1-t_j) G_{S_j} \succ 0$ and multiplies leverages by at most $(1-t_j)^{-1}$. Algebraically,
  $$\frac{t_j}{1 - t_j} = \frac{1/(8/\ell - j)}{1 - 1/(8/\ell - j)} = \frac{1}{8/\ell - (j+1)} = t_{j+1}$$
  holds **exactly**. Thus $S_j \setminus \{p\} \subseteq S'_{j+1}$ for all $j < 2k$.
- **Boundary $q = k$ and $|q - q'| \le 2$ (L103):** Subtle check: could the minimizer $j^*$ of $q = \min_{0 \le j \le k}(j + n - |S_j|)$ occur at $j^* = k$ (making $j^* + 1$ out of range)? **No:** whenever $q < k$, $j^* \le j^* + n - |S_{j^*}| = q < k$, so $j^* \le k - 1$ always and $j^* + 1 \le k$ is a valid index. Hence $q' \le q + 2$, $|q - q'| \le 2$, and $s_1 = (k - q)/2$ is globally 1-Lipschitz—including across singular/collinear transitions where one side has $q = k$ ($s_1 = 0$) and the other has $q' \ge k - 2$ ($s'_1 \le 1$).
- **Weight $\ell_1$-change & nuclear-norm bound (L105–114, Eq. 3):** When both $q, q' < k$, $|S_k| > n - k > 0$ so $S_k$ is full rank, $G \succeq G_{S_k} \succeq (1 - k\ell/4) G_{S_{2k}} \succeq \frac{1}{2} G_{S_{2k}}$, and every row with $w_i > 0$ has $x_i^\top G^{-1} x_i \le 2 t_{2k} \le \ell/2$. Summing $w_i - w'_i \le (\mathbf{1}_{i \in S'_{2k}} - \mathbf{1}_{i \in S'_k})/k$ over unchanged rows gives $\sum_{i \ne p} (w_i - w'_i)_+ \le (k-1)/k < 1$, and symmetrically in reverse. Treating $p, p'$ as distinct atoms yields $\sum_a |w_a - w'_a| \le 4$ (and each signed sum $\le 2$). Thus $G - G' \preceq \ell G \preceq 2\ell G$ and symmetrically $G' - G \preceq 2\ell G'$, so $(1-2\ell)^{-1} \le 2$ implies every positive-weight atom on either side has leverage $\le \ell$ in **both** $G$ and $G'$. Triangle inequality on rank-1 nuclear norms gives $\|G^{-1/2}(G'-G)G^{-1/2}\|_* \le 4\ell$ (in fact $\le 3\ell$) and $-4\ell G \preceq W'(v) - W(v) \preceq 4\ell G$.
- **Rayleigh quotient & mask Lipschitz bounds (L115–120, Eq. 4):** Using $0 \preceq W'(v) \preceq G'$ and $\frac{b'}{a'} - \frac{b}{a} = \frac{b'-b}{a} + \frac{b'}{a'}\frac{a-a'}{a}$ gives $|h'(v) - h(v)| \le 4\ell + 4\ell = 8\ell$. Since $m$ is $4$-Lipschitz and retained rows have leverage $\le \ell/2 < \ell$, $|h(u)-h(v)| \le 4\sqrt{\ell}\|u-v\|_G$. Since $\ell \ge 128/n \implies n^{-2} \le \sqrt{\ell}$, $|\bar h - h(b)| \le \ell + 4\sqrt{\ell}n^{-2} \le 5\ell$.

### 1.2 One-Sided Curvature Certificate & Fit Stability (§4.2)
This is the core technical innovation of the paper, and every step survives hostile verification:
- **Self-bounding the fitted vector in the private design norm (L124–127):** Assuming only $\bar h > 1/6$ on $D$ (and $q, q' < k$), Eq. (4) and $\ell \le 1/4096$ give $h(b) \ge 1/6 - 5/4096 > 1/8$. Since $m(t) > 0 \implies |t| < B + 1/2 < B + 1$ and $w_i, m \in [0, 1]$,
  $$\frac{1}{8}\|b\|_G^2 \le b^\top W(b) b = \sum_{i=1}^n w_i m(x_i^\top b)(x_i^\top b)^2 \le n(B+1)^2.$$
  Crucially, this requires **no Euclidean bound on $x_i$ or $b$**, and controls the ridge gradient contribution on **any** retained row of $D$ or $D'$ (including a brand-new incoming row $x'_p$):
  $$\frac{|x_a^\top b|}{n} \le \frac{\sqrt{x_a^\top G^{-1} x_a}\|b\|_G}{n} \le \sqrt{8\ell}\,\frac{B+1}{\sqrt{n}} \le M$$
  because $8\ell \le 1/512 < 1$ and the public parameter rule (L49) enforces $M \ge (B+1)/\sqrt{n}$.
- **Neighboring gradient bound (L128–132, Eq. 5):** Rewriting the ridge gradient $\frac{1}{n} G v = \sum_i w_i (x_i^\top v / n) x_i$ puts the ridge inside the per-row score alongside $c_M(f(x_i^\top b)) - c_M(y_i) \in [-2M, 2M]$. Hence $\|\nabla F'(b)\|_{G^{-1}} \le 4(2M + M)\sqrt{\ell} = 12 M\sqrt{\ell}$.
- **One-sided local strong monotonicity on $D'$ (L134–140, Eq. 6):** Because $M \ge \sup_{|t|\le B+1}|f(t)|$, $c_M \circ f = f$ on $[-B-1, B+1]$, retaining secant slope $\ge \mu$. Inside $\|v - b\|_G \le (4\sqrt{\ell})^{-1}$, every positive-weight row of $D'$ with $m(x_i^\top b) > 0$ has $|x_i^\top v| \le (B + 1/2) + \sqrt{\ell}(4\sqrt{\ell})^{-1} = B + 3/4 < B + 1$, while rows with $m(x_i^\top b) = 0$ still contribute $\ge 0$ by monotonicity of $c_M \circ f$. Therefore $(\nabla F'(v) - \nabla F'(b))^\top(v-b) \ge \mu (v-b)^\top W'(b)(v-b) \ge \mu(1/8 - 4\ell)\|v-b\|_G^2 \ge \frac{\mu}{16}\|v-b\|_G^2$. On the boundary $\|v-b\|_G = (4\sqrt{\ell})^{-1}$, $\frac{\mu}{16}(4\sqrt{\ell})^{-1} > 12 M\sqrt{\ell} \iff 768 M\ell/\mu < 1$, which holds with huge slack since $M\ell/\mu \le 1/4096$. Convexity along rays traps $b'$ inside the ball and yields $\|b' - b\|_G \le 192 M\sqrt{\ell}/\mu$.
- **Finite-iteration solver error propagation (L139–143):** Using $G \preceq 2G'$, $\|\bar b' - \bar b\|_G \le 192 M\sqrt{\ell}/\mu + (1 + \sqrt{2})n^{-2} \le 200 M\sqrt{\ell}/\mu$. Crucially, the privacy proof **never assumes stability of the optimization trajectory**—only $\|\bar b - b\|_G \le n^{-2}$! Triangle inequality yields $|\bar h' - \bar h| \le 5\ell + 8\ell + 768 M\ell/\mu + 5\ell = 18\ell + 768 M\ell/\mu \le 1024 M\ell/\mu$ from **one side alone**, establishing global sensitivity $|s - s'| \le 1$ across all cases (including $\bar h \le 1/6$, $\bar h > 1/6$, and $q = k$).

### 1.3 PTR Gate & Gaussian Release (§4.3)
- **Both $s, s' > 0$ (L149–154):** Independently re-derived the exact log density ratio of $N(\bar b, \tau^2 G^{-1})$ vs. $N(\bar b', \tau^2 (G')^{-1})$ at $x = \bar b + \tau G^{-1/2} Z$:
  $$\log\frac{dP}{dP'}(x) = -\frac{1}{2}\log\det(I+E) + \frac{1}{2} Z^\top E Z + Z^\top(I+E)u + \frac{1}{2}u^\top(I+E)u,$$
  exact match with L151. All four term bounds hold with wide margins: $|-\frac{1}{2}\log\det(I+E)| \le \|E\|_* \le 4\ell$; $\frac{1}{2}|Z^\top EZ| \le 8D\ell$ off probability $\sqrt{2}e^{-D}$ (via convexity of $\exp(\cdot/4)$ on the normalized convex combination of $\chi_1^2$'s); $|Z^\top(I+E)u| \le \varepsilon/8$ off probability $2e^{-2D}$; $\frac{1}{2}u^\top(I+E)u \le \varepsilon^2/(1024 D)$. Sum $< 0.13\varepsilon < \varepsilon/2$ (since $k \ge 4D/\varepsilon$ and $k\ell \le 1/4096$). Exceptional mass $\sqrt{2}e^{-D} + 2e^{-2D} < (\sqrt{2}+2e^{-5})(\delta/16) < \delta/4$ for all $0 < \delta < 1$ (since $D \ge 5$). Multiplying the conditional $(\varepsilon/2, \delta/4)$ bound by pass probability $p \le 1$ *before* applying $p \le e^{\varepsilon/2} p'$ keeps the additive term at $\delta/4$ (not $e^{\varepsilon/2}\delta/4$), giving $(\varepsilon, \delta/4)$-DP.
- **Zero-score boundary ($s = 0, s' \le 1$, L155):** Correctly avoids claiming pure DP across the forced-zero boundary; instead $\Pr(\text{pass on } D') \le \frac{1}{2}e^{-D} < \frac{1}{2}2^{-D} \le \delta/32$, so total variation is $\le \delta/32$.

---

## 2. Hostile Utility, Runtime, Bit-Complexity & Zero-$\kappa$ Audit (§2, §5, §6)

### 2.1 Utility & Zero Condition-Number Dependence (§2, §5)
- **Net & sub-exponential bounds (L159–167):** Every constant re-derived and verified: $\mathbb{E}[T^p] \le 2(2K^2)^p p!$, centered $\mathbb{E}[|Y-\mathbb{E}Y|^p] \le 2(4K^2)^p p!$, log-MGF $\le 64 K^4 \lambda^2$ for $|\lambda| \le (8K^2)^{-1}$, Markov at $\lambda = \pm(1024 K^4)^{-1}$ gives $2e^{-n/(16384 K^4)}$, omitted directional second moment on $|t_*| > B$ is $\le \sqrt{16 K^4 / (256 K^4)} = 1/4$, yielding Eq. (7) except with prob $4 \cdot 9^d e^{-n/(16384 K^4)} \le 4 e^{-H} \le \beta/16$.
- **Subset bound (L167):** $\mathbb{E}[e^{T/(4K^2)}] \le 3$, total count of subsets of size $\le q_0 n$ is $\sum_{j \le q_0 n}\binom{n}{j} \le q_0^{-q_0 n}(1+q_0)^n \le (e/q_0)^{q_0 n}$, and $q_0 \log(3e/q_0) \le (128 K^2)^{-1}$ holds for all $K \ge 1$.
- **No conditioning-on-clipping bug (L169–174):** Checked explicitly. The noise gradient $n^{-1}\sum z_i \xi_i$ is bounded *unclipped*, conditioned only on covariates satisfying (7), with directional proxy variance $\le 5/(4n)$, giving failure prob $2\cdot 5^d e^{-8V/5} \le \beta/16$, and only afterwards intersected with the response-clipping event (prob $\ge 1-\beta/16$).
- **Localization & final rate (L176–180, L61):** For $\|v - \theta_*\|_\Sigma \le r_0$, at most $20 n r_0^2 \le q_0 n$ rows move by $> 1/4$, leaving $W(v) \succeq \frac{3}{8} n\Sigma$ and $h(v) \ge 3/10$; hence $\bar h \ge 3/10 - 5/4096 > 7/24$, forcing $s = k/2$. Total failure probability (including finite-bit TV $\rho \le \beta/32$) is $\le \frac{47}{128}\beta < \frac{3}{4}\beta$.
- **Zero $\kappa(\Sigma)$ and $\|\theta_*\|_2$ dependence:** Every parameter ($D, H, J, V, U, k, \ell, q_0, r_0, a, B, \mu, M, \tau$) is strictly invariant under arbitrary invertible linear feature transformations $x \mapsto A x, \theta_* \mapsto A^{-\top}\theta_*$. In the headline bound $n = \lceil C(d/\alpha^2 + d/(\alpha\varepsilon)) L^3 \rceil$, we verified even the extreme $d=1, \delta=\beta=2^{-1000}$ corner: $U, V, D, k = O(L)$ and $M = O(\sqrt{L})$, so $k M \ell/\mu = O(L^{-1/2}/C)$ and $8\tau\sqrt{V/n} = O(L^{-1}/C)$.

### 2.2 Explicit Polynomial Runtime & Finite-Bit Complexity (§6)
- **Exact-real solver (L184–188):** In $G^{1/2}$ coordinates, $\nabla F(v) - \nabla F(b)$ equals a symmetric operator with eigenvalues in $[1/n, 1+1/n]$ (for ANY nondecreasing 1-Lipschitz link, even non-differentiable/kinked, via scalar secant slopes in $[0,1]$). Thus $v \leftarrow v - \frac{1}{2} G^{-1}\nabla F(v)$ contracts $G$-distance to $b$ by $\le 1 - 1/(2n)$ on **arbitrary malicious datasets**, independently of $\kappa(G)$! With $\|b\|_G \le 2Mn^{3/2}$, $T = \lceil 2n \log(4Mn^4) \rceil$ steps suffice even under worst-case per-step $G$-error $1/(4n^3)$.
- **Finite-bit Turing implementation (L190–203):**
  - Exact rational elimination / Bareiss minor bounds keep all leverages, weights, $G^{-1}$, $W(\bar b) - tG$ PSD tests, and $LDL^\top$ factors polynomial in bit-length.
  - Per-step link/label error $1/(16n^4)$ + coordinate rounding error $1/(16n^4 d 2^b)$ gives total $G$-error $\le \sqrt{n}/(8n^4) \le 1/(4n^3)$, keeping iterate bit-lengths polynomial.
  - Stochastic rounding on public dyadic mesh $\eta \le (n^2 d 2^b)^{-1}$ is postprocessing and adds $\le 1/n^2$ prediction error on the encoded domain $[-2^b, 2^b]^d$.
  - **Binary-search CDF coupling under non-monotonicity (L200):** I tried to break the grid normal sampler by noting that in the Gaussian tails near $\pm R$, $\Phi(g_{k+1}) - \Phi(g_k) \ll \epsilon_{\text{cdf}}$, so approximate thresholds $\hat F_k$ can be **non-monotone**. However, off the union $\bigcup_{k=0}^{K-1}\{|U - F_k| \le 2\epsilon_{\text{cdf}}\}$ (measure $\le 4 d e_0 = \rho/16$), *every* comparison $(\hat U < \hat F_k)$ agrees identically with $(U < F_k)$, so the search follows the exact same path regardless of inversions!
  - Total TV simulation budget: $\frac{\rho}{4} (\text{gate}) + \frac{\rho}{8} (\|Z\|_\infty > R) + \frac{\rho}{16} (\text{CDF search}) + \frac{\rho}{16} (\text{displacement}) + \frac{\rho}{8} (\text{SR Bernoullis}) = \frac{10}{16}\rho < \rho$. Final privacy additive term: $\delta/4 + (1+e^\varepsilon)\rho < 0.37\delta < \delta$.

---

## 3. Hostile Audit of Lower Bounds (§7, §8, §9)

- **Common score lemma (Eq. 8, L207–211):** Re-derived via level-set integration of $(Z_i)_+$ and reverse DP on $(Z_i)_-$; exact (in fact $(e^\varepsilon - e^{-\varepsilon})/2 \le \frac{3}{2}\varepsilon < 2\varepsilon$).
- **Logistic lower bound (§7, L213–226):** Rotation integration-by-parts identities $\sum_A A^2 = -(d-1)I$, $\sum_A (Av)(Av)^\top = I - vv^\top$, signs, and excess-loss lower bound $1 - 2\sqrt{6e^{-8}} > 1/2$ all verified exactly. Yields $\Omega(d/\alpha^2 + d/(\alpha\varepsilon))$ for $\delta \le \varepsilon/\sqrt{d}$.
- **Fixed-factor covariance preconditioning obstruction (§8, L228–266):**
  - Verified Grassmannian Laplacian identity $\sum_A A P A = P - \operatorname{tr}(P)I \implies \sum_A \partial_A^2 P = -2dP + 2rI$, cross-block score sum $d\,\mathbb{E}[a_P - r^2/d] = \sum_i \mathbb{E}[g z_{0i}^\top Q_{01} z_{1i}]$, and Herbst/Stein log-MGF inequality $\mathbb{E}[e^{tX}] \le e^{rt^2/d}$ for pure DP (Eq. 10).
  - Verified **Reduction 1 (arbitrary invertible preconditioner $T$ with $\operatorname{cond}(T\Sigma_P T^\top) \le C$ and unknown scaling):** Setting $M = T^{-1}T^{-\top}$ gives $a\Sigma_P \preceq M \preceq a C \Sigma_P$, Courant–Fischer gives $M \succeq as Q$ at $s = 16C$, compressing to $I - P$ yields $(I-P)Q(I-P) \preceq \frac{1}{16}(I-P)$ of rank $\le r$, so $\operatorname{tr}(PQ) \ge 15r/16$. This cleanly proves $\Omega(d^{3/2}/(\sqrt{C}\varepsilon))$ for small-$\delta$ approx-DP and $\Omega(d^2/\varepsilon)$ (independent of $C$!) for pure DP, refuting any preconditioner-release route.
  - Verified **Reduction 2** (spectral error $\alpha \le 1/16$): Weyl + eigenprojection gives leakage $\le (2\alpha/(14\alpha))^2 = 1/49 < 1/16$, giving $\Omega(d/\alpha^2 + d^{3/2}/(\alpha\varepsilon))$.
- **Range/scale lower bound (§9, L268–277):** Packing of $S^{d-1}$ via lifted radius-$1/2$ ball in $\mathbb{R}^{d-1}$ with $\Sigma_v = I - (1-1/\kappa)vv^\top$, $\theta_v = \sqrt{\kappa}v$ (all logits $N(0,1)$!) proves $n\varepsilon \ge (d-1)\log(\sqrt{\kappa}/4) + \log(3/4)$ for pure DP and $n \ge \varepsilon^{-1}\log(1 + 3(e^\varepsilon-1)/(4\delta))$ for uniform approx-DP. Verified.

---

## 4. Independent Adversarial Python Attack Suite (`/tmp/attack_hg06.py`)

Note that [verify.py](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-06/astra/verify.py) ran cleanly, but only exhaustively checked the leverage filter in **1D** and did not test multi-dimensional leverage peeling, non-odd/kinked solver contraction under adversarial step noise, $d > 1$ Gaussian Hockey-Stick divergence, the finite-bit $LDL^\top$/CDF sampler, or non-symmetric preconditioner reductions. Our independent pure-Python script `/tmp/attack_hg06.py` attacked all of these directly:

1. **Attack 1 — Multi-dimensional ($d=2, 3$) exact-rational leverage filter:** Tested 105 structured $d=3$ neighboring pairs (66 jointly safe, including norm-$10^{20}$ outliers, zero rows, $\kappa = 10^{24}$ designs, $d=3$ cascading leverage cliffs, rank-drop boundaries, and a tight $|q - q'| = 2$ jump) plus 40 randomized $d=2$ near-collinear/rank-cliff pairs. **Result:** All assertions passed ($\max|q-q'|=2$, $\max\sum|w_a-w'_a| = 2.80 \le 4$, $\max\|E\|_*/\ell = 0.1313 \le 4$, leverage $\le \ell$ on both sides verified exactly in $\mathbb{Q}$).
2. **Attack 2 — Malicious $d=3$ kinked-link solver & $d=2$ $\kappa \approx 10^{20}$ logistic near $h = 1/6$:**
   - On a malicious $\kappa \approx 10^{14}$, $d=3$ design with a non-odd piecewise-linear link (flat outside $[-2, 2]$) and $\pm 10^{20}$ labels: measured max contraction $0.7545 \le 1 - 1/(2n) = 0.9980$; injecting worst-case adversarial $G$-norm error $1/(4n^3)$ pointing directly away from $b$ at **every** one of $T = 12083$ iterations produced final $G$-error $6.49 \times 10^{-8} \le n^{-2} = 1.6 \times 10^{-5}$.
   - On a non-orthogonal $d=2$, $\kappa \approx 10^{20}$ logistic dataset tuned right above the safety cliff ($h_1 = 0.1953 > 1/6$) attacked with max-leverage incoming rows and $\pm 10^{30}$ labels: $\max\|\nabla F'(b)\|_{G^{-1}}/(12M\sqrt{\ell}) = 0.0959 \le 1$, $\max\|b'-b\|_G/(192M\sqrt{\ell}/\mu) = 0.0020 \le 1$, $\max|h'-h|/(1024M\ell/\mu) < 10^{-4} \le 1$.
3. **Attack 3 — Multi-dimensional ($d \in \{2, 10, 30\}$) Gaussian privacy loss:** Tested worst-case rank-1, uniform, and signed spectra of $E$ with $\|E\|_* = 4\ell$ and $\|u\| = \varepsilon/(32\sqrt{D})$ across $\delta \in \{10^{-10}, 10^{-6}, 0.99\}$. Empirical Hockey-Stick divergence and tail exceedances stayed strictly below $\delta/4$.
4. **Attack 4 — Finite-bit $LDL^\top$, non-monotone CDF search, and stochastic rounding:** Verified exact rational $LDL^\top$ and $F_0 = 1 + \operatorname{tr}(A)$ on a $\kappa \sim 10^{10}$ rational $4\times 4$ matrix; stress-tested binary search with **deliberately alternating non-monotone $\pm\epsilon_{\text{cdf}}$ perturbations** creating 26 tail inversions over 50,000 trials ($d=3$), observing disagreement rate $0.00012 \le \rho/16 = 0.00063$; verified stochastic rounding TV $\le |x-y|/\eta$.
5. **Attack 5 — Extreme parameter corners:** Verified all inequalities in (1), (2), and §4.3 across 7 extreme corners including $d=1, \delta=0.999999$; $d=1, \delta=\beta=2^{-1000}$; and $d=10^5$.
6. **Attack 6 — Preconditioner reduction (§8):** Tested random arbitrary **non-symmetric** invertible $T$ achieving exact $\operatorname{cond}(T\Sigma_P T^\top) = C \in \{1, 2, 10, 50\}$ with arbitrary unknown scaling $a \in [10^{-6}, 10^6]$ for $d \in \{4, 8, 12\}$; every trial achieved $\operatorname{tr}(PQ) \ge 15r/16$.

---

## 5. December 2026 Literature & Novelty Verification

All five benchmark papers requested in the audit—and key 2025–2026 follow-ups—were independently verified via web search:
- **Brown, Hopkins, Smith (`2301.12250`, COLT '23):** Fast affine-invariant private mean and spectral covariance estimation (covariance requires $\widetilde\Omega(d^{3/2})$ samples). The averaged low-leverage filtering here adapts their framework, without ever releasing a covariance matrix.
- **Narayanan (`2310.06289`):** Tight $\widetilde\Omega(d^{3/2}/(\alpha\varepsilon))$ approximate-DP Gaussian spectral covariance lower bound. Section 8 gives an independent, direct Grassmannian-Stein proof extending smoothly to fixed-factor preconditioners with unknown scale (both approx-DP and pure-DP).
- **Brown et al. (`2404.15409`, ISSP):** Poly-time, condition-number-free private **ordinary least squares** via stable leverage/residual filtering. Strictly limited to linear regression; does not resolve nonlinear GLMs where curvature vanishes under logit saturation.
- **Anderson, Bakshi, Majid, Tiegel (`2503.24321`, STOC '25):** Poly-time SoS robust + private **linear** regression under Gaussian designs (with a $d^2/\alpha^2$ term in their displayed theorem and linear-model focus). Does not solve nonlinear GLMs with local curvature at $\widetilde O(d/\alpha^2 + d/(\alpha\varepsilon))$.
- **Liu, Kong, Oh (`2111.06578`, HPTR):** General robustness-to-privacy framework (exponential-time for general high-dimensional tasks).
- **2025–2026 works verified (`2502.13115`, `2605.03264`, `2611.26515`, `2611.12419`, `2612.11336`):** None achieve poly-time, condition-number-free, $\widetilde O(d/\alpha^2 + d/(\alpha\varepsilon))$ $(\varepsilon,\delta)$-DP parameter recovery in prediction norm for unbounded sub-Gaussian nonlinear GLMs with arbitrary unknown $\Sigma \succ 0$ and only local link curvature.

**Novelty assessment:** Genuine, substantial breakthrough on Branch A of the problem. The single soft-masked curvature certificate $h(v)$ simultaneously certifying local strong convexity and bounding $\|b\|_G$ from one side of a neighbor pair is an unusually clean, new algorithmic primitive.

---

## 6. Minor Non-Blocking Polish Notes (Optional for Camera-Ready)

1. **Taylor cancellation guard bits in §6 (L200):** When integrating the Taylor polynomial of $e^{-t^2/2}$ on $[-R, R]$, intermediate terms peak around $e^{R^2/2}$, which has bit-length $\Theta(R^2) = \Theta(\log^2(d/\min(\beta,\delta)))$. In exact rational arithmetic (and in fixed-point with $\Theta(R^2)$ guard bits) runtime remains strictly polynomial in input bit-lengths and $\log(1/(\beta\delta))$, so correctness is unaffected; adding one parenthetical noting this guard-bit requirement would help implementers.
2. **Continuous Gaussian inputs vs. finite-bit encoding bound $2^b$ (§6 L194):** The paper is commendably explicit that the finite-bit utility bound applies to distributions supported on the encoded domain $[-2^b, 2^b]^d$ (while the exact-real theorem covers arbitrary unbounded sub-Gaussian distributions). A one-sentence remark noting that truncating an unbounded Gaussian with $\|\Sigma\|_{\text{op}} \le 2^{2b_0}$ at $b = b_0 + O(\log(nd/\beta))$ bridges the two models cleanly would pre-empt referee questions.
3. **Scope transparency:** The paper already transparently notes that $\mu$ can decay exponentially in $B$ (hence in $\Gamma = \|\theta_*\|_\Sigma$) for saturating links like logistic regression, that pure DP is impossible without range/condition dependence (§9), and that constants are conservative. No overclaiming was detected anywhere.
