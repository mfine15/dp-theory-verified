# Open Problem #6: Computationally Efficient DP PAC Learning (Halfspaces & ERM-to-DP Reductions)

**Verdict:** `PROVED (Polylogarithmic Improvement via a Simpler Private Algorithm)`

---

## Executive Summary

Open Problem #6 asks two coupled questions:
- **Part (A) — General ERM-to-DP Reduction:** Does every concept class over $\{0,1\}^d$ that is efficiently PAC-learnable non-privately *and* has $\mathrm{poly}(d)$ information-theoretic $(\varepsilon,\delta)$-DP sample complexity admit a $\mathrm{poly}(d, 1/\alpha, 1/\varepsilon)$-time $(\varepsilon,\delta)$-DP PAC learner?
- **Part (B) — Concrete Benchmark (Margin-Free Halfspaces over $\{0,1\}^d$):** Construct a $\mathrm{poly}(d, 1/\alpha, 1/\varepsilon, \log(1/\delta))$-time $(\varepsilon,\delta)$-DP PAC learner for halfspaces over $\{0,1\}^d$ with **no margin assumption** and $\mathrm{poly}(d, 1/\alpha, 1/\varepsilon, \log(1/\delta))$ sample complexity (or prove cryptographic hardness).

### Resolution Summary
1. **Part (A) is ALREADY NEGATIVELY RESOLVED (conditionally; literature summary, no new result here):**
   - **Bun & Zhandry (TCC 2016)** constructed a concept class of Order-Revealing-Encrypted (ORE) 1D thresholds (under $\mathrm{iO} + \mathrm{OWF}$) that is **efficiently non-privately PAC learnable** (proper ERM via public ciphertext comparison) and has $\mathrm{poly}(d)$ information-theoretic $(\varepsilon,\delta)$-DP (indeed pure $\varepsilon$-DP) sample complexity because $\log|\mathcal{C}| = \mathrm{poly}(d)$, yet admits **no polynomial-time $(\varepsilon,\delta)$-DP PAC learner**.
   - **Bun, Cohen, & Desai (ALT 2024, Thm. 7.5)** strengthened this to a concept class that is even **efficiently online learnable** with a $\mathrm{poly}(d)$ mistake bound (hence $\mathrm{poly}(d)$ Littlestone dimension, $\mathrm{poly}(d)$ DP sample complexity, and efficient non-private PAC learnability), yet admits **no polynomial-time $(\varepsilon,\delta)$-DP PAC learner**, assuming **functional encryption**, a **nondeterministic-circuit lower bound**, and **perfectly sound NIZKs** (which the authors informally describe as roughly $\mathrm{iO}$-strength assumptions).
   - *Remaining open sub-question for Part (A):* Achieving this separation from standard falsifiable cryptographic assumptions (OWF, PKE, or LWE) without $\mathrm{iO}$-strength primitives.

2. **Part (B) — Simpler Private Algorithm & Polylogarithmic Improvement for Margin-Free Realizable Halfspaces over $\{0,1\}^d$:**
   - Qualitatively, weakly polynomial-time $(\varepsilon,\delta)$-DP learning of margin-free halfspaces was already folklore via simulating the **Dunagan–Vempala (STOC 2004 / Math. Prog. 2008)** rescaled perceptron algorithm in the Statistical Query (SQ) model using **Blum–Dwork–McSherry–Nissim (PODS 2005)** (as noted in Kaplan et al., STOC 2025, App. B, and Ene et al., APPROX 2025). **Kaplan, Mansour, Moran, Stemmer, & Tur (STOC 2025, arXiv:2411.03087)** and **Ene, Nguyen, Nguyen, & Vladu (APPROX/RANDOM 2025, arXiv:2507.10946)** formalized and sharply quantified weakly polynomial-time sample-complexity bounds (while Kaplan et al. proved no *strongly* polynomial DP LP solver exists via the 1D interior-point $\Omega(\log^* U)$ lower bound).
   - We design and prove **Private Spectral-Duality Rescaled Hinge-OGD** (Algorithm 1), a **proper**, **polynomial-time**, **unconditionally $\rho$-zCDP** (hence $(\varepsilon,\delta)$-DP on *all* neighboring datasets in the real-arithmetic Gaussian model, and in the bit model via Discrete Gaussians) PAC learner for realizable halfspaces over $\{0,1\}^d$ without any margin assumption.
   - Our algorithm matches the $d^2 \sqrt{\log(1/\rho_0)}$ ($d^{2.5}\sqrt{\log d}$ on $\{0,1\}^d$) dimension/margin rate of Ene–Nguyen–Nguyen–Vladu (APPROX 2025) and achieves a genuine **polylogarithmic** improvement (from $\log^2(d/(\delta\beta))$ down to $\sqrt{\log(1/\delta)}$ for $\beta \ge e^{-d}$) via a simpler one-shot second-moment release that avoids propose-test-release (PTR) entirely.
   - **Key algorithmic ingredients:**
     1. *Primal–Dual Hinge-OGD Certificate with Local Sensitivity:* Projected Noisy OGD on the hinge loss $L_\gamma(u;\tilde{S})$ releases the full iterate sequence $u^{(1)},\dots,u^{(K)}$ as public transcript while keeping the dual weights $\bar{q}_i = \frac{1}{K}\sum_{s=1}^K \mathbf{1}[\langle u^{(s)}, \tilde{a}_i\rangle < \gamma] \in [0,1]$ strictly private/local. Conditioned on the public transcript, $\bar{q}_i$ depends **only** on the single example $\tilde{a}_i$, yielding Frobenius sensitivity $2/n$ for the empirical second-moment matrix $S_M = \frac{1}{n}\sum_i \bar{q}_i \tilde{a}_i\tilde{a}_i^\top$.
     2. *Privatized Multi-Rank Spectral Rescaling (privatizing Dadush–Végh–Zambelli 2020):* Non-privately, **Dadush, Végh, & Zambelli (Math. of OR 2020, arXiv:1611.06427, Algorithm 3 & Lemma 3.7)** introduced multi-rank rescaling by a weighted second-moment matrix $\sum_i \lambda_i \hat{a}_i \hat{a}_i^\top$, proving cone volume growth via $\det(I+X) \ge 1 + \mathrm{tr}(X)$ using only an $O(1/D)$ certificate (versus the $O(1/(D\sqrt{n}))$ or $O(1/D^{1.5})$ certificates of rank-1 rescaling methods such as Dunagan–Vempala 2008 / Peña–Soheili 2016). We privatize this multi-rank rescaling cleanly via one-shot Frobenius-sensitivity Gaussian perturbation and eigenvalue clipping $\tilde{M}_+ = \mathrm{clip}_{[0,2]}(\tilde{M} + \tau I_D)$, updating $B_{r+1} = B_r (I_D + 8\tilde{M}_+)^{-1/2}$ with $\gamma = \frac{1}{32D}$. This guarantees $\mathrm{vol}(K_{r+1}\cap B_2(0,1)) \ge 2.336\,\mathrm{vol}(K_r \cap B_2(0,1))$ per round on realizable inputs and strict unconditional well-conditioning $\frac{1}{\sqrt{17}} I_D \preceq L_r^{-1} \preceq I_D$ on *all* (even non-realizable) datasets, avoiding PTR.
     3. *Capped Normalized Hinge Loss Halting:* Using $C(\bar{u}) = \frac{1}{\gamma} L_\gamma^{\mathrm{cap}}(\bar{u}) \in [0,1]$ satisfies the sandwich invariant $\widehat{\mathrm{err}}(\bar{u}) \le C(\bar{u}) \le L_\gamma(\bar{u})/\gamma$ with sensitivity $1/n$ (improving halting-test SNR by $64D$ over uncapped hinge loss).
     4. *Hybrid Bit-Complexity Architecture (Lemma 4):* Only $B_r$ and $B_r^\top a_i$ require $P = O(d^2 \log d)$ bits of fixed-point precision; the entire inner OGD, dual statistics, and spectral eigendecomposition operate in $p_{\mathrm{in}} = O(\log(d/\alpha) + \log\log n)$-bit floating point (proved rigorously in **Lemma 4**), while exact bit-model privacy is achieved by fixed-point grid accumulation and Discrete Gaussians (Canonne–Kamath–Steinke 2020; Remark 1).
   - **Sample Complexity & Runtime Bounds:**
     - For general $\rho_0$-margin homogeneous LPs ($A w > 0$, $a_i \in \mathbb{R}^D \setminus \{0\}$), our algorithm violates at most
       $$m_{\mathrm{viol}} = O\!\left(\frac{d^{1.5}\sqrt{\log(1/\rho_0)}\left(\sqrt{d} + \sqrt{\log\!\left(\frac{d\log(1/\rho_0)}{\beta}\right)}\right)\sqrt{\log(1/\delta)}}{\varepsilon}\right)$$
       constraints. This improves over Kaplan et al. (STOC 2025) by $\tilde{O}(d^3 \log(1/\rho_0))$, and improves over Ene–Nguyen–Nguyen–Vladu (APPROX 2025) — which achieves the same $d^2\sqrt{\log(1/\rho_0)}$ rate with a $\log^2(d/(\delta\beta))$ factor — by the polylogarithmic factor
       $$\frac{\log^2(d/(\delta\beta))}{\sqrt{\log(1/\delta)}} \;\ge\; \log^{1.5}(1/\delta) \qquad (\text{for } \beta \ge e^{-d}).$$
     - On $\{0,1\}^d$ (no margin assumption, via Muroga–Hadamard $\rho_0 \ge 2^{-O(d\log d)}$), our proper $(\varepsilon,\delta)$-DP PAC learner uses
       $$n = O\!\left(\frac{d^2\sqrt{\log d}\left(\sqrt{d} + \sqrt{\log(d/\beta)}\right)\sqrt{\log(1/\delta)}}{\alpha\varepsilon} + \frac{d\log(1/\alpha) + \log(1/\beta)}{\alpha}\right)$$
       samples. For $\beta \ge e^{-d}$, this becomes
       $$n = O\!\left(\frac{d^{2.5}\sqrt{\log d}\sqrt{\log(1/\delta)}}{\alpha\varepsilon} + \frac{d\log(1/\alpha)}{\alpha}\right),$$
       which further simplifies to $O\!\left(\frac{d^{2.5}\sqrt{\log d}\sqrt{\log(1/\delta)}}{\alpha\varepsilon}\right)$ whenever $\log(1/\alpha) = O\!\left(\frac{d^{1.5}\sqrt{\log d\,\log(1/\delta)}}{\varepsilon}\right)$.
     - The runtime is $O(R K n d) = O\!\left(\frac{d^5 \log d}{\alpha^2}\cdot n\right)$ arithmetic operations, which in the standard regime ($\beta \ge e^{-d}$ and $\log(1/\alpha) = O(d^{1.5}\sqrt{\log d\,\log(1/\delta)}/\varepsilon)$) evaluates to
       $$O\!\left(\frac{d^{7.5}\log^{1.5} d\sqrt{\log(1/\delta)}}{\alpha^3 \varepsilon}\right) = \tilde{O}\!\left(\frac{d^{7.5}\sqrt{\log(1/\delta)}}{\alpha^3 \varepsilon}\right)$$
       arithmetic operations, and $\tilde{O}\!\left(\frac{d^{7.5}\sqrt{\log(1/\delta)}}{\alpha^3 \varepsilon} + \frac{d^{8.5}\sqrt{\log(1/\delta)}}{\alpha \varepsilon}\right)$ bit operations (strictly $\mathrm{poly}(d, 1/\alpha, 1/\varepsilon, \log(1/\delta))$).
   - *Note on Agnostic Halfspaces:* Distribution-free agnostic learning of halfspaces over $\{0,1\}^d$ is already computationally hard **non-privately** (Daniely 2016; Tiegel 2023 under LWE/cryptographic assumptions), so polynomial-time margin-free DP learning is restricted to the realizable (or distribution-specific agnostic) setting.

---

## Before vs. After Comparison

### Part (A): General ERM-to-DP Reduction
| Result | Non-Private Efficiency | Info-Theoretic DP Sample Complexity | Efficient $(\varepsilon,\delta)$-DP Learner? | Assumption |
|---|---|---|---|---|
| **Bun & Zhandry (TCC 2016)** | Poly-time proper ERM (ORE thresholds) | $\mathrm{poly}(d)$ (via $\log|\mathcal{C}| = \mathrm{poly}(d)$) | **NO** | ORE ($\mathrm{iO} + \mathrm{OWF}$) |
| **Bun, Cohen, & Desai (ALT 2024, Thm. 7.5)** | Poly-time online learner ($\mathrm{poly}(d)$ mistakes) | $\mathrm{poly}(d)$ (via $\mathrm{Ldim} = \mathrm{poly}(d)$) | **NO** | Functional encryption + nondet.-circuit LB + perfectly sound NIZKs (roughly $\mathrm{iO}$-strength) |
| *Remaining Open Problem* | Poly-time PAC + $\mathrm{poly}(d)$ DP samples | $\mathrm{poly}(d)$ | Unknown without $\mathrm{iO}$-strength | Standard (OWF / PKE / LWE) |

### Part (B): Realizable Halfspaces over $\{0,1\}^d$ (No Margin Assumption) & Homogeneous LP ($A w > 0$, Margin $\rho_0$)
| Algorithm / Reference | Time Complexity | Violated Constraints (Margin $\rho_0$) | Sample Complexity on $\{0,1\}^d$ (for $\beta \ge e^{-d}$, $+\,\frac{d\log(1/\alpha)}{\alpha}$ omitted when dominated) | Proper? |
|---|---|---|---|---|
| **Exponential Mechanism on $\{0,1\}^d$** (McSherry–Talwar 2007; Kasiviswanathan et al. 2008) | Exponential | N/A ($|\mathcal{H}_d| \le 2^{d^2}$) | $O\!\left(\frac{d^2}{\alpha\varepsilon}\right)$ (**pure $\varepsilon$-DP**) | Yes |
| **DP-SGD / Nguyen–Ullman–Zakynthinou (ALT 2020)** | $\mathrm{poly}(d, 1/\gamma)$ | $\tilde{O}\!\left(\frac{\sqrt{d}}{\varepsilon \rho_0}\right)$ or $\tilde{O}\!\left(\frac{1}{\varepsilon \rho_0^2}\right)$ | $2^{\Omega(d \log d)}$ (**exponential**) | Yes / No |
| **Beimel–Moran–Nissim–Stemmer (COLT 2019)** | Exponential | N/A (grid $G^d$) | $\tilde{O}(d^{4.5} \cdot 2^{\log^* |G|})$ | Yes |
| **Kaplan–Mansour–Stemmer–Tsfadia (NeurIPS 2020)** | Exponential | N/A (grid $G^d$) | $\tilde{O}(d^{2.5} \cdot 2^{\log^* |G|})$ | Yes |
| **Nissim et al. (arXiv:2504.19001)** | Exponential | N/A (grid $X^d$) | $\tilde{O}(d^{5.5} \cdot \log^* |X|)$ | Yes |
| **Karni–Tsfadia (arXiv:2610.05102)** | Super-polynomial (primarily info-theoretic) | N/A (grid $L^d$) | $\tilde{O}(d^{2.5} \cdot \log^* L)$ | Yes |
| **Dunagan–Vempala (2004/2008) + SQ DP (Blum et al. 2005)** [Folklore] | $\mathrm{poly}(d, \log(1/\rho_0))$ | Large $\mathrm{poly}(d, \log(1/\rho_0))/\varepsilon$ | Large $\mathrm{poly}(d)/(\alpha\varepsilon)$ | Yes |
| **Kaplan–Mansour–Moran–Stemmer–Tur (STOC 2025)** | $\mathrm{poly}(d, \log(1/\rho_0))$ | $O\!\left(\frac{d^5}{\varepsilon}\log^{1.5}(1/\rho_0)\,\mathrm{polylog}(d,1/\delta,1/\beta)\right)$ | $\tilde{O}\!\left(\frac{d^{6.5}}{\alpha\varepsilon}\right)$ | Yes |
| **Ene–Nguyen–Nguyen–Vladu (APPROX 2025)** *(add/remove DP)* | $\mathrm{poly}(d, \log(1/\rho_0))$ | $O\!\left(\frac{d^2}{\varepsilon}\sqrt{\log(1/\rho_0)}\,\log^2\!\left(\frac{d}{\delta\beta}\right)\right)$ | $O\!\left(\frac{d^{2.5}\sqrt{\log d}\,\log^2(d/(\delta\beta))}{\alpha\varepsilon}\right)$ | Yes |
| **This Work (Alg. 1: Spectral-Duality Rescaled Hinge-OGD)** *(replacement DP)* | $\tilde{O}\!\left(\frac{d^{7.5}\sqrt{\log(1/\delta)}}{\alpha^3\varepsilon}\right)$ arith. | $O\!\left(\frac{d^{1.5}\sqrt{\log(1/\rho_0)}\left(\sqrt{d}+\sqrt{\log\frac{d\log(1/\rho_0)}{\beta}}\right)\sqrt{\log(1/\delta)}}{\varepsilon}\right)$ | **$O\!\left(\frac{d^{2.5}\sqrt{\log d}\sqrt{\log(1/\delta)}}{\alpha\varepsilon} + \frac{d\log(1/\alpha)}{\alpha}\right)$** | **Yes** |

*Comparison highlights & caveats:*
1. **Versus Ene–Nguyen–Nguyen–Vladu (APPROX 2025):** Both algorithms achieve the same $d^2\sqrt{\log(1/\rho_0)}$ ($d^{2.5}\sqrt{\log d}$ on $\{0,1\}^d$) polynomial rate. Our improvement is **polylogarithmic**: since $\log^2(d/(\delta\beta)) = (\log d + \log(1/\delta) + \log(1/\beta))^2$ is the square of a sum, the true improvement ratio for $\beta \ge e^{-d}$ (in the private-dominated regime) is
   $$\frac{\log^2(d/(\delta\beta))}{\sqrt{\log(1/\delta)}} \;\ge\; \log^{1.5}(1/\delta)$$
   (and in general $\frac{\sqrt{d}\,\log^2(d/(\delta\beta))}{(\sqrt{d} + \sqrt{\log(d\log(1/\rho_0)/\beta)})\sqrt{\log(1/\delta)}}$). Note that Ene et al. use add/remove neighboring datasets whereas we use replacement neighbors, which affects privacy parameters only by a factor of at most $2$. Moreover, a significant portion of the $\log(1/\delta)$ improvement likely reflects tight zCDP accounting over $O(d\log(1/\rho_0))$ rounds; whether re-accounting Ene et al.'s algorithm under zCDP could recover a similar $\sqrt{\log(1/\delta)}$ factor is subtle because of their propose-test-release (PTR) step, whereas Algorithm 1 eliminates PTR altogether via unconditional global-sensitivity releases and eigenvalue clipping.
2. **Versus inefficient information-theoretic baselines on $\{0,1\}^d$:** On the Boolean cube $\{0,1\}^d$, there are at most $2^{d^2}$ distinct halfspaces, so the inefficient exponential mechanism already gives a **pure $\varepsilon$-DP** proper learner with $O\!\left(\frac{d^2 + \log(1/\beta)}{\alpha\varepsilon} + \frac{d\log(1/\alpha)}{\alpha}\right)$ samples. Thus our polynomial-time bound sits roughly $\sqrt{d\log d}\sqrt{\log(1/\delta)}$ **above** the simple inefficient exponential-mechanism baseline on $\{0,1\}^d$ (while matching the $d^{2.5}$ dimension exponent of general-grid inefficient learners such as KMST 2020 and Karni–Tsfadia 2026, with $\sqrt{\log(dU)}$ in place of $2^{\log^*|G|}$ or $\log^* L$).

---

## Why Prior Standard Methods Fail (and Limitations of Prior Poly-Time Routes)

Before presenting our algorithm, we summarize the failure modes and limitations of prior approaches on $\{0,1\}^d$:

1. **Margin-based DP-SGD / DP-Perceptron / JL + Hinge Loss (Blum et al. 2005; Bassily–Smith–Thakurta 2014; Nguyen–Ullman–Zakynthinou 2020):** All depend polynomially on $1/\gamma_0$ in sample complexity or iteration count. On $\{0,1\}^d$, Muroga/Alon–Vu halfspaces have minimum geometric margin $\gamma_0 = d^{-\Theta(d)} = 2^{-\Theta(d\log d)}$, forcing $2^{\Omega(d\log d)}$ samples. (Even our Fibonacci-cascade halfspace in `verify.py` has $\gamma_0 = \Theta(\phi^{-d})$, causing standard DP-SGD to get $45\%$–$48\%$ test error at $d=22$ and $d=84$.)
2. **Naive Private Ellipsoid / Cutting-Plane:** In the Ellipsoid Method, each separation cut must be a nonzero point $g_t \in \mathrm{conv}(V_t)$ where $V_t = \{a_i : \langle c_t, a_i\rangle \le 0\}$ are the violated constraints. Adding isotropic Gaussian noise to the empirical mean $\mu_t = \frac{1}{|V_t|}\sum_{i\in V_t} a_i$ destroys feasibility whenever $\mathrm{conv}(V_t)$ has width $2^{-\Theta(d\log d)}$ along $w^*$, since noise norm $\Theta(\sqrt{d}/(\varepsilon |V_t|))$ swamps $\langle \mu_t, w^*\rangle = 2^{-\Theta(d\log d)}$. Replacing isotropic noise with empirical covariance $\Sigma(V_t)^{1/2}\xi$ breaks differential privacy catastrophically on worst-case neighboring datasets (a single off-slab outlier changes an eigenvalue of $\Sigma$ from $2^{-2d\log d}$ to $1/m$, causing unbounded privacy loss).
3. **Inefficient Grid Learners (Beimel et al. COLT 2019; Kaplan–Mansour–Stemmer–Tsfadia NeurIPS 2020; Nissim et al. 2025; Karni–Tsfadia 2026) and Exponential Mechanism:** Achieve $\mathrm{poly}(d)\cdot \mathrm{poly}(\log^*|G|)$ (or $O(d^2/(\alpha\varepsilon))$ on $\{0,1\}^d$) sample complexity, but require evaluating Tukey centerpoints, recursive grid structures, or an exponential-size partition function, taking super-polynomial / exponential time $2^{\Omega(d)}$.
4. **Private Boosting of Weak Learners:** Boosting converts a weak learner ($\alpha = 1/4$) to a strong learner, but still requires a polynomial-time weak learner that succeeds without a margin assumption (on distributions like the Fibonacci cascade, every large-margin weak learner has error $\to 1/2$).
5. **Strongly Polynomial DP Linear Programming:** Impossible even in $d=1$ (Kaplan et al. STOC 2025): 1D linear feasibility reduces to the 1D interior-point problem on $\{1,\dots,U\}$, which requires $\Omega(\log^* U)$ samples (Bun–Nissim–Stemmer–Vadhan FOCS 2015), ruling out algorithms whose sample complexity is independent of bit-length $\log U$. Over $\{0,1\}^d$, however, every coordinate has $1$-bit precision ($U = 1$), so *weakly* polynomial time $\mathrm{poly}(d, \log U) = \mathrm{poly}(d)$ is completely achievable.
6. **Folklore SQ Simulation of Dunagan–Vempala (Dunagan–Vempala STOC 2004 / Math. Prog. 2008 + Blum–Dwork–McSherry–Nissim PODS 2005):** As recorded in Kaplan et al. (STOC 2025, App. B) and Ene et al. (APPROX 2025), Dunagan–Vempala's rescaled perceptron can be implemented in the Statistical Query (SQ) model and therefore privatized via Blum et al. (2005) to yield *qualitative* weakly polynomial-time DP halfspace learning. However, naive SQ simulation pays a steep polynomial dimension exponent across $O(d\log(1/\rho_0))$ phases, motivating the sharper direct analyses of Kaplan et al. (STOC 2025), Ene et al. (APPROX 2025), and Algorithm 1 below.

---

## Exact Theorems & Full Proofs

### Preliminaries, Notation, and Computational Model

Let $D = d + 1$. Given a labeled dataset $S = ((x_1, y_1), \dots, (x_n, y_n)) \in (\{-U,\dots,U\}^d \times \{-1, +1\})^n$ (with $U = 1$ for $\{0,1\}^d$), map each example locally to its signed homogeneous vector
$$a_i := y_i (x_i, 1) \in \{-U, \dots, U\}^D.$$
Notice $\|a_i\|_2 \in [1, U\sqrt{D}]$ (never zero, since the last coordinate is $y_i \in \{-1,+1\}$). A halfspace $w \in \mathbb{R}^D \setminus \{0\}$ classifies $(x_i, y_i)$ correctly iff $\langle w, a_i \rangle > 0$. Dataset $S$ is *realizable* if the open feasible cone
$$K_0(S) := \left\{ w \in \mathbb{R}^D : \langle w, a_i \rangle > 0 \ \forall i \in [n] \right\}$$
is nonempty.

We work under **replacement differential privacy** (neighboring datasets $S \sim S'$ differ in at most one index $i^* \in [n]$; this differs from add/remove DP as used by Ene et al. 2025 by at most a factor of $2$ in privacy parameters) and use zero-concentrated differential privacy ($\rho$-zCDP; Bun & Steinke 2016):
- **Gaussian Mechanism (zCDP):** In the exact real-arithmetic RAM model, for $f : \mathcal{X}^n \to \mathbb{R}^m$ with $\ell_2$-sensitivity $\Delta_2 = \sup_{S \sim S'} \|f(S) - f(S')\|_2$, releasing $f(S) + \mathcal{N}(0, \sigma^2 I_m)$ satisfies $\frac{\Delta_2^2}{2\sigma^2}$-zCDP.
- **Adaptive Composition:** Adaptively composing mechanisms satisfying $\rho_1, \dots, \rho_k$-zCDP satisfies $(\sum_{j=1}^k \rho_j)$-zCDP.
- **Conversion to $(\varepsilon,\delta)$-DP (Bun–Steinke 2016, Prop. 1.3):** $\rho$-zCDP implies $(\varepsilon, \delta)$-DP for every $\delta \in (0,1)$ with $\varepsilon = \rho + 2\sqrt{\rho \ln(1/\delta)}$; equivalently, setting
  $$\rho := \left(\sqrt{\ln(1/\delta) + \varepsilon} - \sqrt{\ln(1/\delta)}\right)^2 \ge \frac{\varepsilon^2}{4(\ln(1/\delta) + \varepsilon)}$$
  guarantees $(\varepsilon, \delta)$-DP (for $\varepsilon \in (0, 1]$ and $\delta \in (0, 1/2)$, $\rho \ge \frac{\varepsilon^2}{8\ln(1/\delta)}$).

**Arithmetic & Bit-Complexity Model:** We prove Theorem 1 (privacy) in the standard real-arithmetic model with continuous Gaussian noise, and give an exact bit-model realization using fixed-point grid accumulation and Discrete Gaussians (Canonne–Kamath–Steinke 2020) in **Remark 1**. For utility and bit complexity, Lemma 3 analyzes exact inner arithmetic with $P$-bit fixed-point $B_r$, and **Lemma 4** rigorously proves that the entire inner loop succeeds in $p_{\mathrm{in}} = O(\log(D/\alpha) + \log\log n)$-bit floating-point arithmetic (with pairwise summation).

---

### Lemma 1 (Muroga–Hadamard Initial Cone Roundness on $\{-U, \dots, U\}^d$)

**Lemma 1.** *Let $S \subset (\{-U, \dots, U\}^d \times \{-1, +1\})^n$ (with $U = 1$ for $\{0,1\}^d$) be realizable by a halfspace. Let $D = d+1$. Then there exists an integer vector $w^* \in \mathbb{Z}^D$ with $\|w^*\|_\infty \le (U\sqrt{D})^D$ such that $\langle w^*, a_i \rangle \ge 1$ for all $i \in [n]$. Consequently, the feasible cone $K_0(S)$ contains an $\ell_2$-ball $B_2(\hat{w}, \rho_0) \subseteq K_0(S) \cap B_2(0, 1)$ of radius*
$$\rho_0 := \frac{1}{4 U D^{(D+3)/2} \cdot U^D} = \frac{1}{4 (U\sqrt{D})^{D+1} \cdot D} \ge 2^{-O(d \log(d U))},$$
*and its initial volume fraction satisfies*
$$\frac{\mathrm{vol}(K_0(S) \cap B_2(0, 1))}{\mathrm{vol}(B_2(0, 1))} \ge \rho_0^D = 2^{-O(d^2 \log(d U))}.$$
*(For $\{0,1\}^d$, $U = 1$ gives $\ln(1/\rho_0) = \frac{D+3}{2}\ln D + \ln 4 = O(d\log d)$.)*

**Proof.** Consider the closed convex polyhedron
$$Q := \left\{ w \in \mathbb{R}^D : y_x \langle w, (x, 1) \rangle \ge 1 \ \forall x \in \{-U, \dots, U\}^d \right\},$$
where $y_x \in \{-1, +1\}$ are the labels induced by a realizing halfspace (perturbing the bias infinitesimally if any grid point lies on the boundary so all dot products are strictly nonzero, then scaling so all dot products have magnitude $\ge 1$). Thus $Q$ is nonempty. Moreover, $Q$ is *pointed* (contains no line): if $w + t v \in Q$ for all $t \in \mathbb{R}$, then $\langle v, (x, 1) \rangle = 0$ for all $x \in \{-U, \dots, U\}^d$; since $\{(x,1) : x \in \{-U,\dots,U\}^d\}$ contains $D$ affinely independent points spanning $\mathbb{R}^D$, $v = 0$.

Hence $Q$ has at least one vertex (basic feasible solution) $\bar{w}$, which is the unique solution to a nonsingular $D \times D$ system $A_B \bar{w} = \mathbf{1}$ whose rows are $y_x (x, 1)$ with entries in $\{-U, \dots, U\}$. By Cramer's rule, $\bar{w}_j = \det(A_B^{(j)}) / \det(A_B)$, where $\det(A_B) \in \mathbb{Z} \setminus \{0\}$ and $\det(A_B^{(j)}) \in \mathbb{Z}$. Set $w^* := |\det(A_B)| \bar{w} \in \mathbb{Z}^D$. Since $|\det(A_B)| \ge 1$:
1. For all $i \in [n]$, $\langle w^*, a_i \rangle = |\det(A_B)| \langle \bar{w}, a_i \rangle \ge |\det(A_B)| \ge 1$.
2. Every row of $A_B^{(j)}$ has $\ell_2$-norm at most $\sqrt{d U^2 + 1} \le U\sqrt{D}$ (since the column replaced by $\mathbf{1}$ has entries of magnitude $1 \le U$). By Hadamard's inequality, $|w^*_j| = |\det(A_B^{(j)})| \le (U\sqrt{D})^D$, so $\|w^*\|_2 \le \sqrt{D}(U\sqrt{D})^D$.

Now set $\hat{w} := \frac{w^*}{2\|w^*\|_2}$ (so $\|\hat{w}\|_2 = \frac{1}{2}$) and $\rho_0 := \frac{1}{4 U\sqrt{D} \|w^*\|_2} \ge \frac{1}{4 U D (U\sqrt{D})^D}$. For any $w \in B_2(\hat{w}, \rho_0)$:
- $\|w\|_2 \le \frac{1}{2} + \rho_0 \le 1$, so $w \in B_2(0, 1)$;
- $\langle w, a_i \rangle = \langle \hat{w}, a_i \rangle + \langle w - \hat{w}, a_i \rangle \ge \frac{1}{2\|w^*\|_2} - \rho_0 \cdot U\sqrt{D} = \frac{1}{4\|w^*\|_2} > 0$ for all $i \in [n]$.

Thus $B_2(\hat{w}, \rho_0) \subseteq K_0(S) \cap B_2(0, 1)$, yielding $\mathrm{vol}(K_0(S)\cap B_2(0,1)) / \mathrm{vol}(B_2(0,1)) \ge \rho_0^D$. $\blacksquare$

---

### Algorithm 1: Private Spectral-Duality Rescaled Hinge-OGD

**Inputs:** Dataset $S = ((x_1, y_1), \dots, (x_n, y_n)) \in (\{-U,\dots,U\}^d \times \{-1,+1\})^n$; accuracy $\alpha \in (0, 1/2)$; failure prob $\beta \in (0, 1/2)$; privacy $(\varepsilon, \delta)$ with $\varepsilon \in (0,1]$, $\delta \in (0, 1/2)$; initial roundness lower bound $\rho_0 > 0$ (default $\rho_0 = \frac{1}{4(U\sqrt{D})^{D+1}D}$).

**Public Parameters:**
- $D := d + 1$, $\alpha_{\mathrm{emp}} := \alpha / 4$, $\gamma := \frac{1}{32 D}$, $\tau := \frac{1}{64 D}$, $\xi := \frac{\alpha_{\mathrm{emp}} \gamma}{16} = \frac{\alpha}{2048 D}$.
- Number of rounds $R := \left\lceil \frac{D \ln(1/\rho_0)}{\ln(2.3)} \right\rceil$ (for $\{0,1\}^d$: $R = O(d^2 \log d)$).
- Inner OGD steps $K := \left\lceil \frac{16}{\xi^2} \right\rceil = O\!\left(\frac{D^2}{\alpha^2}\right)$, step size $\eta := \frac{\xi}{8}$.
- Outer basis precision $P := 10 R + 100 D = O(d \log(1/\rho_0))$ fixed-point bits for $B_r$ ($O(d^2 \log(dU))$ on $\{-U,\dots,U\}^d$); inner floating-point precision $p_{\mathrm{in}} = O(\log(D/\alpha) + \log\log n)$ bits with pairwise (binary-tree) summation (Lemma 4).
- Privacy budget: $\rho := \left(\sqrt{\ln(1/\delta)+\varepsilon} - \sqrt{\ln(1/\delta)}\right)^2$, $\rho_{\mathrm{round}} := \rho / R$, $\rho_q := \rho_{\mathrm{round}} / 4$.
- Gaussian noise scales:
  $$\sigma_g := \frac{\sqrt{2 K}}{n \sqrt{\rho_q}}, \qquad \sigma_L := \frac{1}{n\sqrt{2\rho_q}}, \qquad \sigma_Z := \frac{1}{n\sqrt{2\rho_q}}, \qquad \sigma_M := \frac{\sqrt{2}}{n\sqrt{\rho_q}}.$$

**Procedure:**
1. Convert locally $a_i \leftarrow y_i(x_i, 1) \in \{-U,\dots,U\}^D$ for $i \in [n]$. Initialize $B_0 \leftarrow I_D$ (stored as a $P$-bit fixed-point matrix in $2^{-P}\mathbb{Z}^{D\times D}$).
2. **For** $r = 0, 1, \dots, R - 1$:
   1. **Local Preconditioning ($P$-bit exact matvec $\to p_{\mathrm{in}}$-bit unit vector):** For each $i \in [n]$, compute $v_i = B_r^\top a_i$ exactly in $P$-bit fixed-point arithmetic and normalize in $p_{\mathrm{in}}$-bit floating point to $\tilde{a}_i$ (enforcing $\|\tilde{a}_i\|_2 \le 1$; if $v_i = 0$, set $\tilde{a}_i \leftarrow 0$).
   2. **Access 1 — Noisy Projected OGD ($\rho_q$-zCDP):** Initialize $u^{(1)} \leftarrow 0 \in \mathbb{R}^D$. For $s = 1, \dots, K$:
      - Locally compute $q^{(s)}_i \leftarrow \mathbf{1}[\langle u^{(s)}, \tilde{a}_i \rangle < \gamma] \in \{0,1\}$.
      - Compute $g^{(s)} \leftarrow -\frac{1}{n}\sum_{i=1}^n q^{(s)}_i \tilde{a}_i$, sample $\xi^{(s)} \sim \mathcal{N}(0, \sigma_g^2 I_D)$, release $\tilde{g}^{(s)} \leftarrow g^{(s)} + \xi^{(s)}$.
      - Update publicly $u^{(s+1)} \leftarrow \Pi_{B_2(0,1)}(u^{(s)} - \eta \tilde{g}^{(s)})$ (enforcing $\|u^{(s+1)}\|_2 \le 1$).
      Set publicly $\bar{u} \leftarrow \frac{1}{K}\sum_{s=1}^K u^{(s)}$ and keep locally (never released) $\bar{q}_i \leftarrow \frac{1}{K}\sum_{s=1}^K q^{(s)}_i \in [0,1]$.
   3. **Access 2 — Capped Normalized Hinge Loss Halt Check ($\rho_q$-zCDP):**
      Compute $C(\bar{u}) \leftarrow \frac{1}{n}\sum_{i=1}^n \frac{1}{\gamma}\min\!\left(\gamma, \max(0, \gamma - \langle \bar{u}, \tilde{a}_i \rangle)\right) \in [0,1]$.
      Release $\tilde{C} \leftarrow C(\bar{u}) + \nu_L$, $\nu_L \sim \mathcal{N}(0, \sigma_L^2)$.
      **If** $\tilde{C} \le \frac{\alpha_{\mathrm{emp}}}{2}$: **halt and output** $w_{\mathrm{out}} := B_r \bar{u}$ (computed exactly in $(P+p_{\mathrm{in}})$-bit fixed point).
   4. **Access 3 — Dual Mass Estimate ($\rho_q$-zCDP):**
      Compute $Z \leftarrow \frac{1}{n}\sum_{i=1}^n \bar{q}_i \in [0,1]$. Release $\tilde{Z} \leftarrow Z + \nu_Z$, $\nu_Z \sim \mathcal{N}(0, \sigma_Z^2)$.
      **If** $\tilde{Z} \le \frac{\alpha_{\mathrm{emp}}}{8}$: **halt and output** $\bot$.
   5. **Access 4 — Private Second-Moment Spectral Rescaling ($\rho_q$-zCDP):**
      Compute $S_M \leftarrow \frac{1}{n}\sum_{i=1}^n \bar{q}_i \tilde{a}_i \tilde{a}_i^\top \in \mathbb{R}^{D\times D}$.
      Sample $E_0 \in \mathbb{R}^{D\times D}$ with i.i.d. $\mathcal{N}(0, \sigma_M^2)$ entries, release $S_M + E_0$, symmetrize $E \leftarrow \frac{E_0 + E_0^\top}{2}$, and form $\tilde{M} \leftarrow \frac{1}{\tilde{Z}}(S_M + E)$.
      Eigendecompose $\tilde{M} + \tau I_D = Q \Lambda Q^\top$, clip eigenvalues $\Lambda_+ \leftarrow \mathrm{clip}_{[0,2]}(\Lambda)$, and set
      $$L_r := Q (I_D + 8 \Lambda_+)^{1/2} Q^\top, \qquad L_r^{-1} := Q (I_D + 8 \Lambda_+)^{-1/2} Q^\top.$$
      Update $B_{r+1} \leftarrow \mathrm{round}_P(B_r L_r^{-1})$ (rescaling $B_{r+1}$ by an exact power of $2$ so $\max_{i,j}|(B_{r+1})_{ij}| \in [1/2, 1]$, which leaves all normalized $\tilde{a}_i$ and the cone $K_{r+1}$ strictly invariant).
3. If the loop finishes without halting, output $\bot$.

---

### Theorem 1 (Unconditional Differential Privacy)

**Theorem 1.** *In the real-arithmetic RAM model with exact continuous Gaussian noise, for **every** pair of neighboring datasets $S \sim S' \in (\mathbb{R}^D)^n$ (whether realizable, non-realizable, contradictory, or rank-deficient), Algorithm 1 satisfies $\rho$-zCDP and hence $(\varepsilon, \delta)$-differential privacy.*

**Proof.** We analyze privacy by treating the **entire released transcript** — specifically all noisy gradients $\tilde{g}^{(1)},\dots,\tilde{g}^{(K)}$ (and hence the full iterate sequence $u^{(1)},\dots,u^{(K)}$ and $\bar{u}$), the noisy scalars $\tilde{C}, \tilde{Z}$, and the noisy matrices $S_M + E_0$ (and hence $B_r$) — as public output, while the per-example indicators $q_i^{(s)}$ and $\bar{q}_i$ are **never released**. Adaptive zCDP composition bounds the privacy loss of each adaptive release conditioned on every fixed prefix of prior released outputs.

Fix a round $r$ and condition on the public transcript up to round $r$; hence $B_r$ is fixed and public. Since $a_i \mapsto \tilde{a}_i$ is a deterministic function of $a_i$ and $B_r$ alone, neighboring datasets $S \sim S'$ differing in at most one index $i^*$ map to neighboring normalized datasets $\tilde{S} \sim \tilde{S}'$ differing only at index $i^*$, with $\|\tilde{a}_i\|_2 \le 1$ for all $i$.

Now check the exact global sensitivity of all four accesses in round $r$:
1. **Access 1 (Step $s$ of OGD):** Conditioned on the fixed public prefix $\tilde{g}^{(1)}, \dots, \tilde{g}^{(s-1)}$ (which deterministically fixes $u^{(1)}, \dots, u^{(s)}$), the indicator $q^{(s)}_j = \mathbf{1}[\langle u^{(s)}, \tilde{a}_j\rangle < \gamma] \in \{0,1\}$ is a function of $a_j$ alone; for every $j \neq i^*$, $q^{(s)}_j$ is identically unchanged between $S$ and $S'$. (Changing example $i^*$ shifts the *distribution* of $u^{(s+1)}$, and the $\rho_q/K$ zCDP charged to releasing $\tilde{g}^{(s)}$ accounts for that shift under adaptive composition.) Replacing index $i^*$ changes $g^{(s)} = -\frac{1}{n}\sum_i q^{(s)}_i \tilde{a}_i$ by at most $\frac{1}{n}(\|q^{(s)}_{i^*}\tilde{a}_{i^*}\|_2 + \|q'^{(s)}_{i^*}\tilde{a}'_{i^*}\|_2) \le \frac{2}{n}$. Adding $\mathcal{N}(0, \sigma_g^2 I_D)$ with $\sigma_g^2 = \frac{2 K}{n^2 \rho_q}$ satisfies $\frac{(2/n)^2}{2\sigma_g^2} = \frac{\rho_q}{K}$-zCDP per step; by adaptive composition over $K$ steps, Access 1 satisfies $\rho_q$-zCDP.
2. **Access 2 (Capped Normalized Hinge Loss):** Conditioned on public $\bar{u}$, each summand $\frac{1}{\gamma}\min(\gamma, \max(0, \gamma - \langle \bar{u}, \tilde{a}_i\rangle))$ lies in $[0, 1]$ and depends solely on $a_i$, so $\Delta_2(C(\bar{u})) \le \frac{1}{n}$. With $\sigma_L^2 = \frac{1}{2 n^2 \rho_q}$, Access 2 satisfies $\frac{(1/n)^2}{2\sigma_L^2} = \rho_q$-zCDP.
3. **Access 3 (Dual Weight $Z$):** Conditioned on the fixed public iterate sequence $u^{(1)},\dots,u^{(K)}$ released in Access 1, each $\bar{q}_j = \frac{1}{K}\sum_{s=1}^K \mathbf{1}[\langle u^{(s)}, \tilde{a}_j\rangle < \gamma] \in [0,1]$ depends solely on $a_j$ (so $\bar{q}_j = \bar{q}'_j$ identically for all $j \neq i^*$), giving $\Delta_2(Z) \le \frac{1}{n}$. With $\sigma_Z^2 = \frac{1}{2 n^2 \rho_q}$, Access 3 satisfies $\rho_q$-zCDP.
4. **Access 4 (Second Moment $S_M$):** Conditioned on public $u^{(1)},\dots,u^{(K)}$, each matrix term $\bar{q}_j \tilde{a}_j \tilde{a}_j^\top$ depends solely on $a_j$ and has Frobenius norm $\bar{q}_j \|\tilde{a}_j\|_2^2 \le 1$, so $\Delta_F(S_M) \le \frac{2}{n}$. Releasing $S_M + E_0$ with $E_0 \sim \mathcal{N}(0, \sigma_M^2)^{D\times D}$ and $\sigma_M^2 = \frac{2}{n^2 \rho_q}$ satisfies $\frac{(2/n)^2}{2\sigma_M^2} = \rho_q$-zCDP. Symmetrizing $\frac{1}{2}((S_M+E_0)+(S_M+E_0)^\top)$, dividing by public $\tilde{Z} > \alpha_{\mathrm{emp}}/8 > 0$, eigendecomposing, clipping, and updating $B_{r+1}$ are pure post-processing.

Each round consumes at most $4 \rho_q = \rho_{\mathrm{round}}$ zCDP. Early halting depends strictly on the privatized scalars $\tilde{C}, \tilde{Z}$. Since at most $R$ rounds execute, adaptive composition yields total privacy $\le R \rho_{\mathrm{round}} = \rho$-zCDP, implying $(\varepsilon, \delta)$-DP by Bun–Steinke (2016, Prop. 1.3). $\blacksquare$

**Remark 1 (Exact Finite-Precision / Bit-Model Privacy via Discrete Gaussians).** *In finite-precision floating-point implementations, naive continuous Gaussian noise can leak privacy via floating-point snapping and non-associative summation (Mironov 2012). To obtain **exact** $\rho$-zCDP in the bit model without changing any asymptotic utility or runtime bound:*
1. *Round each per-example summand (every vector $q_i^{(s)}\hat{a}_i$, capped hinge value, $\bar{q}_i$, and matrix $\bar{q}_i \hat{a}_i \hat{a}_i^\top$) deterministically per example onto a fixed-point grid $\Delta_{\mathrm{grid}}\mathbb{Z}$ with $\Delta_{\mathrm{grid}} = 2^{-p_{\mathrm{in}}}$ (scaling by $1 - 2D\Delta_{\mathrm{grid}}$ if needed so norms remain strictly $\le 1$), and accumulate the sums over $i \in [n]$ **exactly** in integer arithmetic (requiring $p_{\mathrm{in}} + \lceil\log_2 n\rceil$ bits). Because exact integer addition is associative and each summand depends solely on $a_i$ and the public transcript, the exact sensitivities on the grid $\frac{\Delta_{\mathrm{grid}}}{n}\mathbb{Z}$ remain $\Delta_2(g^{(s)}) \le 2/n$, $\Delta_2(C) \le 1/n$, $\Delta_2(Z) \le 1/n$, and $\Delta_F(S_M) \le 2/n$ with zero rounding-induced sensitivity inflation.*
2. *Add **Discrete Gaussian** noise directly to the integer sum before rescaling by $\Delta_{\mathrm{grid}}/n$: equivalently, replace each continuous Gaussian $\mathcal{N}(0, \sigma^2)$ on the average (which lives on the grid $\frac{\Delta_{\mathrm{grid}}}{n}\mathbb{Z}$) with $\frac{\Delta_{\mathrm{grid}}}{n} \cdot \mathcal{N}_{\mathbb{Z}}\!\left(0, (n\sigma/\Delta_{\mathrm{grid}})^2\right)$ (Canonne, Kamath, & Steinke, NeurIPS 2020). By Canonne–Kamath–Steinke (Thm. 4 / Prop. 14), adding independent $\mathcal{N}_{\mathbb{Z}}(0, \sigma_{\mathbb{Z}}^2)$ noise with $\sigma_{\mathbb{Z}} = n\sigma/\Delta_{\mathrm{grid}}$ to an integer-valued sum of $\ell_2$-sensitivity $\Delta_{\mathbb{Z}} = n\Delta_2/\Delta_{\mathrm{grid}}$ satisfies exact $\frac{\Delta_{\mathbb{Z}}^2}{2\sigma_{\mathbb{Z}}^2} = \frac{\Delta_2^2}{2\sigma^2}$-zCDP — identical to the continuous Gaussian bound — and can be sampled exactly in expected $\mathrm{poly}(p_{\mathrm{in}}, \log(n/\varepsilon))$ time using unbiased coin flips. Moreover, by Canonne–Kamath–Steinke (Prop. 25), the Discrete Gaussian satisfies the exact same subgaussian tail bound as the continuous Gaussian (and $\mathrm{Var}(\mathcal{N}_{\mathbb{Z}}(0, \sigma_{\mathbb{Z}}^2)) \le \sigma_{\mathbb{Z}}^2$), so every concentration event $\mathcal{E}_1$–$\mathcal{E}_5$ in Theorem 2 continues to hold unchanged (up to negligible $\Delta_{\mathrm{grid}} = 2^{-p_{\mathrm{in}}}$ quantization absorbed by Lemma 4).*

---

### Lemma 2 (Exact Primal–Dual OGD Certificate)

**Lemma 2.** *In any round $r$ (under exact inner arithmetic), let $L_\gamma(u; \tilde{S}) := \frac{1}{n}\sum_{i=1}^n \max(0, \gamma - \langle u, \tilde{a}_i \rangle)$, $Z := \frac{1}{n}\sum_{i=1}^n \bar{q}_i$, and $p := \frac{1}{n}\sum_{i=1}^n \bar{q}_i \tilde{a}_i$. Then deterministically:*
$$\gamma Z - \|p\|_2 \;\ge\; L_\gamma(\bar{u}; \tilde{S}) - \underbrace{\left[\frac{1}{2\eta K} + \frac{\eta}{2 K}\sum_{s=1}^K \|\tilde{g}^{(s)}\|_2^2 + \left\|\frac{1}{K}\sum_{s=1}^K \xi^{(s)}\right\|_2 + \left|\frac{1}{K}\sum_{s=1}^K \langle \xi^{(s)}, u^{(s)} \rangle\right|\right]}_{=: \,\mathcal{R}_{\mathrm{OGD}}}.$$

**Proof.** For each $s \in [K]$ and $i \in [n]$, since $q^{(s)}_i = \mathbf{1}[\langle u^{(s)}, \tilde{a}_i \rangle < \gamma]$, we have the exact identity
$$q^{(s)}_i (\gamma - \langle u^{(s)}, \tilde{a}_i \rangle) = \max(0, \gamma - \langle u^{(s)}, \tilde{a}_i \rangle).$$
Hence, for every $u \in B_2(0, 1)$,
$$\langle g^{(s)}, u^{(s)} - u \rangle = \frac{1}{n}\sum_{i=1}^n q^{(s)}_i \langle u - u^{(s)}, \tilde{a}_i \rangle = L_\gamma(u^{(s)}; \tilde{S}) - \frac{1}{n}\sum_{i=1}^n q^{(s)}_i (\gamma - \langle u, \tilde{a}_i \rangle).$$
Averaging over $s = 1, \dots, K$ and applying Jensen's inequality to the convex function $L_\gamma(\cdot; \tilde{S})$ yields
$$\frac{1}{K}\sum_{s=1}^K \langle g^{(s)}, u^{(s)} - u \rangle \;\ge\; L_\gamma(\bar{u}; \tilde{S}) - \gamma Z + \langle u, p \rangle.$$
On the other hand, by the projected OGD telescoping bound on $u^{(s+1)} = \Pi_{B_2(0,1)}(u^{(s)} - \eta \tilde{g}^{(s)})$ — noting that since $u^{(1)} = 0$ and $u \in B_2(0,1)$, we have $\|u^{(1)} - u\|_2^2 = \|u\|_2^2 \le 1$ —
$$\frac{1}{K}\sum_{s=1}^K \langle \tilde{g}^{(s)}, u^{(s)} - u \rangle \;\le\; \frac{\|u^{(1)} - u\|_2^2}{2\eta K} + \frac{\eta}{2 K}\sum_{s=1}^K \|\tilde{g}^{(s)}\|_2^2 \;\le\; \frac{1}{2\eta K} + \frac{\eta}{2 K}\sum_{s=1}^K \|\tilde{g}^{(s)}\|_2^2.$$
Writing $g^{(s)} = \tilde{g}^{(s)} - \xi^{(s)}$ and taking the supremum over $u \in B_2(0,1)$ (attained by $u = p/\|p\|_2$ when $p \neq 0$, or $u = 0$ when $p = 0$) gives
$$L_\gamma(\bar{u}; \tilde{S}) - \gamma Z + \|p\|_2 \;\le\; \frac{1}{2\eta K} + \frac{\eta}{2 K}\sum_{s=1}^K \|\tilde{g}^{(s)}\|_2^2 + \max_{\|u\|_2 \le 1} \left\langle \frac{1}{K}\sum_{s=1}^K \xi^{(s)}, u \right\rangle + \left|\frac{1}{K}\sum_{s=1}^K \langle \xi^{(s)}, u^{(s)} \rangle\right| = \mathcal{R}_{\mathrm{OGD}}. \quad \blacksquare$$

---

### Lemma 3 (Spectral Rescaling Cone Volume Growth — Exact Inner Arithmetic)

**Lemma 3.** *Suppose $S$ is realizable, and in round $r$ the current cone is $K_r := \{u \in \mathbb{R}^D : B_r u \in K_0(S)\}$. Under exact inner-loop arithmetic, suppose the algorithm does not halt in round $r$, and the round's noise events satisfy:*
*(i) $\mathcal{R}_{\mathrm{OGD}} \le \xi = \frac{\alpha_{\mathrm{emp}}\gamma}{16}$, (ii) $|\nu_L| \le \frac{\alpha_{\mathrm{emp}}}{8}$, (iii) $|\nu_Z| \le \frac{\alpha_{\mathrm{emp}}}{1024 D}$, and (iv) $\|E\|_{\mathrm{op}} \le \frac{3\alpha_{\mathrm{emp}}}{2048 D}$.*
*Then $\tilde{Z} > \frac{3}{16}\alpha_{\mathrm{emp}}$ (so the algorithm does not abort), and for $L_r = (I_D + 8\tilde{M}_+)^{1/2}$ and exact update $B_{r+1}^{\mathrm{ex}} = B_r L_r^{-1}$, the next cone $K_{r+1}^{\mathrm{ex}} = L_r(K_r)$ satisfies*
$$\frac{\mathrm{vol}(K_{r+1}^{\mathrm{ex}} \cap B_2(0, 1))}{\mathrm{vol}(K_r \cap B_2(0, 1))} \;\ge\; \frac{3}{e^{1/4}} \;>\; 2.336.$$
*Moreover, with $P = 10 R + 100 D$ bits of fixed-point precision in $B_{r+1} = \mathrm{round}_P(B_r L_r^{-1})$, the volume growth of the stored cone $K_{r+1}$ remains $> 2.3$ in every round $r < R$.*

**Proof.** Since the algorithm did not halt, $\tilde{C} = C(\bar{u}) + \nu_L > \frac{\alpha_{\mathrm{emp}}}{2}$, so by (ii), $C(\bar{u}) > \frac{3}{8}\alpha_{\mathrm{emp}}$. By the pointwise sandwich inequality $\frac{1}{\gamma}\min(\gamma, \max(0, \gamma - t)) \le \frac{1}{\gamma}\max(0, \gamma - t)$, we have $L_\gamma(\bar{u}; \tilde{S}) \ge \gamma C(\bar{u}) > \frac{3}{8}\alpha_{\mathrm{emp}}\gamma$.

Applying Lemma 2 and (i):
$$\gamma Z - \|p\|_2 \ge L_\gamma(\bar{u}; \tilde{S}) - \xi > \frac{3}{8}\alpha_{\mathrm{emp}}\gamma - \frac{1}{16}\alpha_{\mathrm{emp}}\gamma = \frac{5}{16}\alpha_{\mathrm{emp}}\gamma.$$
Since $\|p\|_2 \ge 0$, this yields $Z > \frac{5}{16}\alpha_{\mathrm{emp}}$, so by (iii), $\tilde{Z} = Z + \nu_Z > \frac{3}{16}\alpha_{\mathrm{emp}} > \frac{\alpha_{\mathrm{emp}}}{8}$ (no abort). Dividing $\gamma Z - \|p\|_2 > 0$ by $Z > 0$ yields $\|p/Z\|_2 < \gamma = \frac{1}{32 D}$.

Let $\lambda_i := \frac{\bar{q}_i}{n Z}$ (so $\lambda \in \Delta_n$) and $M := \frac{1}{Z} S_M = \sum_{i=1}^n \lambda_i \tilde{a}_i \tilde{a}_i^\top \succeq 0$. Since every $\|\tilde{a}_i\|_2 = 1$, $\mathrm{tr}(M) = 1$ and $\|M\|_{\mathrm{op}} \le 1$. For **every** feasible unit vector $u^* \in K_r \cap \mathbb{S}^{D-1}$, we have $0 < \langle u^*, \tilde{a}_i \rangle \le 1$ for all $i \in [n]$, whence
$$u^{*\top} M u^* = \sum_{i=1}^n \lambda_i \langle u^*, \tilde{a}_i \rangle^2 \le \sum_{i=1}^n \lambda_i \langle u^*, \tilde{a}_i \rangle = \left\langle u^*, \frac{p}{Z} \right\rangle \le \left\|\frac{p}{Z}\right\|_2 < \gamma = \frac{1}{32 D}.$$

Next, bound the spectral error of $\tilde{M} = \frac{1}{\tilde{Z}}(S_M + E)$:
$$\|\tilde{M} - M\|_{\mathrm{op}} = \left\|\frac{E}{\tilde{Z}} + \frac{Z - \tilde{Z}}{\tilde{Z}} M\right\|_{\mathrm{op}} \le \frac{\|E\|_{\mathrm{op}}}{\tilde{Z}} + \frac{|\nu_Z|}{\tilde{Z}}\|M\|_{\mathrm{op}} \le \frac{3\alpha_{\mathrm{emp}}/(2048 D)}{3\alpha_{\mathrm{emp}}/16} + \frac{\alpha_{\mathrm{emp}}/(1024 D)}{3\alpha_{\mathrm{emp}}/16} = \frac{1}{128 D} + \frac{1}{192 D} = \frac{5}{384 D} < \frac{1}{64 D} = \tau.$$
Therefore $0 \preceq M \preceq \tilde{M} + \tau I_D \preceq M + 2\tau I_D \preceq (1 + \frac{1}{32D}) I_D \preceq 2 I_D$. Thus eigenvalue clipping to $[0,2]$ is a no-op, so $\tilde{M}_+ = \tilde{M} + \tau I_D$ satisfies:
1. **Determinant lower bound (following Dadush–Végh–Zambelli 2020, Lemma 3.7):** Since $\tilde{M}_+ \succeq M \succeq 0$, Weyl's monotonicity theorem gives $\lambda_j(\tilde{M}_+) \ge \lambda_j(M) \ge 0$ for all $j$, so
   $$\det(L_r) = \prod_{j=1}^D (1 + 8\lambda_j(\tilde{M}_+))^{1/2} \ge \prod_{j=1}^D (1 + 8\lambda_j(M))^{1/2} \ge \sqrt{1 + 8\sum_{j=1}^D \lambda_j(M)} = \sqrt{1 + 8\cdot \mathrm{tr}(M)} = 3.$$
2. **Cone expansion upper bound:** For every $u^* \in K_r \cap \mathbb{S}^{D-1}$,
   $$u^{*\top}\tilde{M}_+ u^* \le u^{*\top} M u^* + 2\tau < \frac{1}{32 D} + \frac{2}{64 D} = \frac{1}{16 D}.$$
   Hence $\|L_r u^*\|_2^2 = 1 + 8 u^{*\top} \tilde{M}_+ u^* < 1 + \frac{1}{2D}$, so for every $u \in K_r \cap B_2(0, 1)$, $\|L_r u\|_2 \le c_D := \sqrt{1 + \frac{1}{2D}}$.

Consequently $L_r(K_r \cap B_2(0, 1)) \subseteq K_{r+1}^{\mathrm{ex}} \cap B_2(0, c_D) = c_D (K_{r+1}^{\mathrm{ex}} \cap B_2(0, 1))$ (since $K_{r+1}^{\mathrm{ex}}$ is a cone). Taking $D$-dimensional Lebesgue volumes gives
$$\frac{\mathrm{vol}(K_{r+1}^{\mathrm{ex}} \cap B_2(0, 1))}{\mathrm{vol}(K_r \cap B_2(0, 1))} \ge \frac{\det(L_r)}{c_D^D} = \frac{3}{(1 + \frac{1}{2D})^{D/2}} \ge \frac{3}{e^{1/4}} > 2.336.$$

Finally, for finite precision $P = 10 R + 100 D$ in $B_{r+1} = \mathrm{round}_P(B_r L_r^{-1})$: because $K_{r+1}$ is defined directly from the *stored* matrix $B_{r+1}$, rounding errors do not compound multiplicatively over rounds — each round pays only its own per-round factor. Since $I_D \preceq L_r \preceq \sqrt{17} I_D$ holds unconditionally in every round, tracking the power-of-2 rescaling gives $\sigma_{\min}(B_r) \ge 17^{-r/2} / 2 > 2^{-3R}$ (and $\|B_r^\top a_i\|_2 \ge \sigma_{\min}(B_r) > 2^{-3R}$ since $\|a_i\|_2 \ge 1$). Rounding $B_r L_r^{-1}$ to $P$ bits introduces additive matrix error $\le D 2^{-P}$, i.e., relative multiplicative error $B_{r+1} = B_r L_r^{-1}(I_D + \Delta_r)$ with $\|\Delta_r\|_{\mathrm{op}} \le 2^{3R+1} D 2^{-P} \le 2^{-6R}$. This perturbs $\det(I_D+\Delta_r)^{-1} / \|(I_D+\Delta_r)^{-1}\|_{\mathrm{op}}^D$ by at most $1 \pm 2^{-5R}$, keeping volume growth strictly above $2.3$. $\blacksquare$

---

### Lemma 4 (Hybrid Finite-Precision Inner-Loop Analysis)

**Lemma 4.** *Suppose $B_r \in 2^{-P}\mathbb{Z}^{D\times D}$ is stored in $P = 10R + 100D$ fixed-point bits (with exact power-of-2 rescaling), and the entire inner loop of round $r$ — normalizing $v_i = B_r^\top a_i$ to $\hat{a}_i$, running $K$ steps of OGD with pairwise (binary-tree) summation, evaluating $\hat{C}, \hat{Z}, \hat{S}_M$, and computing $\hat{L}_r^{-1}$ via a backward-stable symmetric eigensolver — is executed in IEEE-style floating-point arithmetic with unit roundoff $\mathbf{u} = 2^{-p_{\mathrm{in}}}$, where*
$$p_{\mathrm{in}} \;\ge\; C_{\mathrm{fp}} \left(\log_2\!\left(\frac{D}{\alpha}\right) + \log_2(\log_2 n + 2)\right)$$
*for a universal constant $C_{\mathrm{fp}} > 0$ (specifically $p_{\mathrm{in}} = O(\log(D/\alpha) + \log\log n)$). Suppose the noise events in round $r$ satisfy the tightened bounds (i') $\mathcal{R}_{\mathrm{OGD}} \le \frac{5}{6}\xi$, (ii') $|\nu_L| \le \frac{\alpha_{\mathrm{emp}}}{16}$, (iii) $|\nu_Z| \le \frac{\alpha_{\mathrm{emp}}}{1024 D}$, and (iv) $\|E\|_{\mathrm{op}} \le \frac{3\alpha_{\mathrm{emp}}}{2048 D}$. Then:*
1. *(Halting correctness): If Algorithm 1 halts in round $r$ ($\tilde{C} \le \frac{\alpha_{\mathrm{emp}}}{2}$), then $w_{\mathrm{out}} = B_r \hat{\bar{u}} \neq 0$ (computed exactly in $(P+p_{\mathrm{in}})$-bit fixed point) satisfies $\widehat{\mathrm{err}}_S(w_{\mathrm{out}}) < \frac{\alpha}{4}$.*
2. *(Non-halting volume growth): If Algorithm 1 does not halt in round $r$, it does not abort ($\tilde{Z} > \frac{3}{16}\alpha_{\mathrm{emp}}$), the computed $\hat{L}_r^{-1}$ satisfies $\sigma_{\min}(\hat{L}_r^{-1}) \ge \frac{1}{5}$ and $\sigma_{\max}(\hat{L}_r^{-1}) \le 2$ unconditionally, and the stored next cone $K_{r+1} = \{u : B_{r+1} u \in K_0(S)\}$ with $B_{r+1} = \mathrm{round}_P(B_r \hat{L}_r^{-1})$ satisfies*
   $$\frac{\mathrm{vol}(K_{r+1} \cap B_2(0, 1))}{\mathrm{vol}(K_r \cap B_2(0, 1))} \;>\; 2.31 \;>\; 2.3.$$

**Proof.** We bound the three finite-precision error sources explicitly and verify that each fits inside the proof's headroom.

**(a) Normalization error ($\tilde{a}_i^{\mathrm{ex}} \to \hat{a}_i$).** Since $B_r \in 2^{-P}\mathbb{Z}^{D\times D}$ and $a_i \in \{-U,\dots,U\}^D$, the vector $v_i = B_r^\top a_i$ is computed *exactly* in fixed-point integer arithmetic (and $\|v_i\|_2 \ge \sigma_{\min}(B_r) > 2^{-3R} > 0$). Shifting $v_i$ right relative to $\max_j |(v_i)_j|$ to retain its top $p_{\mathrm{in}} + \lceil\log_2 D\rceil + 4$ bits and normalizing in $p_{\mathrm{in}}$-bit floating point (dividing by $(1 + 4D\mathbf{u})\widehat{\|v_i\|}_2$ to enforce exact $\|\hat{a}_i\|_2 \le 1$) produces $\hat{a}_i$ with
$$\epsilon_a \;:=\; \max_{i\in [n]} \|\hat{a}_i - \tilde{a}_i^{\mathrm{ex}}\|_2 \;\le\; 8 D \mathbf{u} \;\le\; \frac{1}{2048 D}$$
(for $D\mathbf{u} \le \frac{1}{16384 D}$). Three immediate consequences follow:
1. *Perturbed cone quadratic inequality:* For every unit $u^* \in K_r \cap \mathbb{S}^{D-1}$ and every $i \in [n]$, $\langle u^*, \tilde{a}_i^{\mathrm{ex}}\rangle > 0$, so $t_i := \langle u^*, \hat{a}_i \rangle \in (-\epsilon_a, 1]$. For $t \in [0,1]$, $t^2 - t \le 0$; for $t \in (-\epsilon_a, 0)$, $t^2 - t = |t|(1+|t|) < \epsilon_a(1+\epsilon_a) \le 2\epsilon_a$. Hence $t_i^2 \le t_i + 2\epsilon_a$ for **every** $i$, so for $\hat{M} := \sum_{i=1}^n \lambda_i \hat{a}_i \hat{a}_i^\top$ ($\lambda_i = \frac{\bar{q}_i}{nZ}$) and $\hat{p} := \frac{1}{n}\sum_{i=1}^n \bar{q}_i \hat{a}_i$:
   $$u^{*\top} \hat{M} u^* \;=\; \sum_{i=1}^n \lambda_i \langle u^*, \hat{a}_i \rangle^2 \;\le\; \left\langle u^*, \frac{\hat{p}}{Z} \right\rangle + 2\epsilon_a \;\le\; \left\|\frac{\hat{p}}{Z}\right\|_2 + 2\epsilon_a.$$
2. *Trace lower bound:* Since $\|\hat{a}_i\|_2 \ge 1 - \epsilon_a$, $\mathrm{tr}(\hat{M}) = \sum_i \lambda_i \|\hat{a}_i\|_2^2 \ge (1 - \epsilon_a)^2 \ge 1 - 2\epsilon_a$ (and $\|\hat{M}\|_{\mathrm{op}} \le 1$).
3. *Perturbed halting sandwich:* For any $i \in [n]$ misclassified by $w_{\mathrm{out}} = B_r \hat{\bar{u}}$, we have $\langle \hat{\bar{u}}, \tilde{a}_i^{\mathrm{ex}} \rangle \le 0$, hence $\langle \hat{\bar{u}}, \hat{a}_i \rangle \le \|\hat{\bar{u}}\|_2 \epsilon_a \le \epsilon_a$, so its capped normalized hinge loss is at least $\frac{\gamma - \epsilon_a}{\gamma} = 1 - \frac{\epsilon_a}{\gamma}$. Therefore
   $$\widehat{\mathrm{err}}_S(B_r \hat{\bar{u}}) \;\le\; \frac{\hat{C}(\hat{\bar{u}})}{1 - \epsilon_a / \gamma} \;\le\; \frac{8}{7}\,\hat{C}(\hat{\bar{u}})$$
   (since $\epsilon_a \le \frac{1}{2048 D} = \frac{\gamma}{64} < \frac{\gamma}{8}$).

**(b) Inexact OGD, pairwise summation, and dual statistics.** Let $u^{(1)},\dots,u^{(K)} \in B_2(0,1)$ be the actual floating-point OGD iterates (projecting onto $B_2(0, 1 - 2D\mathbf{u})$ whenever $\widehat{\|u\|}_2 > 1 - 2D\mathbf{u}$ guarantees exact $\|u^{(s)}\|_2 \le 1$).
- *Discontinuous indicator rounding:* The computed dot product $\hat{d}_i^{(s)} := \mathrm{fl}(\langle u^{(s)}, \hat{a}_i\rangle)$ satisfies $|\hat{d}_i^{(s)} - \langle u^{(s)}, \hat{a}_i\rangle| \le \epsilon_{\mathrm{dot}} := 2 D \mathbf{u}$ (Higham, Ch. 3). Whenever $|\langle u^{(s)}, \hat{a}_i\rangle - \gamma| > \epsilon_{\mathrm{dot}}$, $q_i^{(s)} = \mathbf{1}[\hat{d}_i^{(s)} < \gamma]$ equals $\mathbf{1}[\langle u^{(s)}, \hat{a}_i\rangle < \gamma]$ exactly; whenever $|\langle u^{(s)}, \hat{a}_i\rangle - \gamma| \le \epsilon_{\mathrm{dot}}$, both $q_i^{(s)}(\gamma - \langle u^{(s)}, \hat{a}_i\rangle)$ and $\max(0, \gamma - \langle u^{(s)}, \hat{a}_i\rangle)$ lie in $[-\epsilon_{\mathrm{dot}}, \epsilon_{\mathrm{dot}}]$. Thus deterministically for all $s, i$:
  $$q_i^{(s)}(\gamma - \langle u^{(s)}, \hat{a}_i\rangle) \;\ge\; \max(0, \gamma - \langle u^{(s)}, \hat{a}_i\rangle) - \epsilon_{\mathrm{dot}}.$$
- *Gradient summation & update/projection error:* Let $g^{(s)} := -\frac{1}{n}\sum_i q_i^{(s)} \hat{a}_i$ be the exact average for the chosen $q_i^{(s)}$, $\delta_g^{(s)} := \mathrm{fl}(g^{(s)}) - g^{(s)}$ the pairwise-summation error, $v^{(s+1)} := \Pi_{B_2(0,1)}(u^{(s)} - \eta(\tilde{g}^{(s)} + \delta_g^{(s)}))$, and $\delta_{\mathrm{upd}}^{(s)} := u^{(s+1)} - v^{(s+1)}$. Using $\|u^{(s+1)} - u\|_2^2 - \|v^{(s+1)} - u\|_2^2 = \langle \delta_{\mathrm{upd}}^{(s)}, u^{(s+1)} + v^{(s+1)} - 2u\rangle \le 4\|\delta_{\mathrm{upd}}^{(s)}\|_2$ in the Lemma 2 telescoping step, together with the $1$-Lipschitzness of $L_\gamma(\cdot; \hat{S})$ applied to $\hat{\bar{u}} = \mathrm{fl}(\frac{1}{K}\sum_s u^{(s)})$ (error $\epsilon_{\bar{u}} := \|\hat{\bar{u}} - \bar{u}\|_2 \le 4\sqrt{D}(\log_2 K + 2)\mathbf{u}$), gives:
  $$\gamma Z - \|\hat{p}\|_2 \;\ge\; L_\gamma(\hat{\bar{u}}; \hat{S}) - \mathcal{R}_{\mathrm{OGD}} - \mathcal{R}_{\mathrm{fp}},$$
  where
  $$\mathcal{R}_{\mathrm{fp}} \;:=\; \epsilon_{\mathrm{dot}} + \epsilon_{\bar{u}} + \frac{2}{K}\sum_{s=1}^K \|\delta_g^{(s)}\|_2 + \frac{\eta}{K}\sum_{s=1}^K \|\delta_g^{(s)}\|_2\!\left(\|\tilde{g}^{(s)}\|_2 + \frac{1}{2}\|\delta_g^{(s)}\|_2\right) + \frac{2}{\eta K}\sum_{s=1}^K \|\delta_{\mathrm{upd}}^{(s)}\|_2.$$
  By Higham's pairwise-summation bound, $\|\delta_g^{(s)}\|_2 \le 4\sqrt{D}(\log_2 n + 2)\mathbf{u}$. On $\mathcal{E}_1$, $\frac{1}{K}\sum_s \|\tilde{g}^{(s)}\|_2^2 \le 4$, so $\max_s \|\eta \tilde{g}^{(s)}\|_2 \le \eta\sqrt{4K} = O(1)$, whence $\|\delta_{\mathrm{upd}}^{(s)}\|_2 \le c_0 D \mathbf{u}$ and $\frac{2}{\eta}\|\delta_{\mathrm{upd}}^{(s)}\|_2 \le \frac{16 c_0 D \mathbf{u}}{\xi}$. Thus choosing $\mathbf{u} \le c_1 \frac{\alpha^2}{D^3(\log_2 n + \log_2(D/\alpha) + 2)}$ (i.e., $p_{\mathrm{in}} = O(\log(D/\alpha) + \log\log n)$) forces $\mathcal{R}_{\mathrm{fp}} \le \frac{\xi}{6}$, so $\mathcal{R}_{\mathrm{OGD}} + \mathcal{R}_{\mathrm{fp}} \le \frac{5}{6}\xi + \frac{1}{6}\xi = \xi$.
- *Halting & dual-statistic evaluation error:* Pairwise evaluation of $\hat{C}(\hat{\bar{u}})$ has error $|\hat{C}_{\mathrm{fl}} - \hat{C}(\hat{\bar{u}})| \le O((D^2 + \log n)\mathbf{u}) \le \frac{\alpha_{\mathrm{emp}}}{16}$; combined with (ii'), $|\tilde{C} - \hat{C}(\hat{\bar{u}})| \le \frac{\alpha_{\mathrm{emp}}}{8}$.
  - If Algorithm 1 halts ($\tilde{C} \le \frac{\alpha_{\mathrm{emp}}}{2}$), then $\hat{C}(\hat{\bar{u}}) \le \frac{5}{8}\alpha_{\mathrm{emp}}$, so $\widehat{\mathrm{err}}_S(B_r\hat{\bar{u}}) \le \frac{8}{7}\cdot\frac{5}{8}\alpha_{\mathrm{emp}} = \frac{5}{7}\alpha_{\mathrm{emp}} < \frac{\alpha}{4}$ (and $\hat{\bar{u}} \neq 0$ since $\hat{C}(0) = 1 > \frac{5}{8}\alpha_{\mathrm{emp}}$), proving Part 1.
  - If Algorithm 1 does not halt ($\tilde{C} > \frac{\alpha_{\mathrm{emp}}}{2}$), then $\hat{C}(\hat{\bar{u}}) > \frac{3}{8}\alpha_{\mathrm{emp}}$, so $\gamma Z - \|\hat{p}\|_2 > \frac{5}{16}\alpha_{\mathrm{emp}}\gamma$, $Z > \frac{5}{16}\alpha_{\mathrm{emp}}$, and $\|\hat{p}/Z\|_2 < \gamma = \frac{1}{32D}$.
  Similarly, pairwise evaluation of $\hat{Z}_{\mathrm{fl}}$ and $\hat{S}_{M,\mathrm{fl}}$ satisfies $|\hat{Z}_{\mathrm{fl}} - Z| \le O((\log n + \log K)\mathbf{u}) \le \frac{\alpha_{\mathrm{emp}}}{4096 D}$ and $\|\hat{S}_{M,\mathrm{fl}} - \hat{S}_M\|_{\mathrm{op}} \le O(D(\log n + \log K)\mathbf{u}) \le \frac{\alpha_{\mathrm{emp}}}{8192 D}$. Dividing by $\tilde{Z} > \frac{3}{16}\alpha_{\mathrm{emp}}$ adds at most $\frac{16}{3}(\frac{1}{4096 D} + \frac{1}{8192 D}) = \frac{1}{512 D}$ (plus negligible $O(\mathbf{u})$ division/addition rounding) to the spectral error of $\hat{M}_{\mathrm{fl}} := \mathrm{fl}(\frac{1}{\tilde{Z}}(\hat{S}_{M,\mathrm{fl}} + E))$:
  $$\|\hat{M}_{\mathrm{fl}} - \hat{M}\|_{\mathrm{op}} \;\le\; \frac{1}{128 D} + \frac{1}{192 D} + \frac{1}{512 D} + O(\mathbf{u}) \;<\; \frac{24}{1536 D} \;=\; \frac{1}{64 D} \;=\; \tau.$$
  Hence $\hat{H} := \hat{M}_{\mathrm{fl}} + \tau I_D$ satisfies $0 \preceq \hat{M} \preceq \hat{H} \preceq \hat{M} + 2\tau I_D \preceq 2 I_D$ (clipping inactive).

**(c) Inexact eigendecomposition ($\hat{L}_r^{-1}$).** Let $f(\lambda) := (1 + 8\,\mathrm{clip}_{[0,2]}(\lambda))^{-1/2}$, which is $4$-Lipschitz on $\mathbb{R}$ and takes values in $[\frac{1}{\sqrt{17}}, 1]$. For any two symmetric matrices $A = U\,\mathrm{diag}(\alpha_i)\,U^\top$ and $B = V\,\mathrm{diag}(\beta_j)\,V^\top$ with $W = U^\top V$ orthogonal,
$$\|f(A) - f(B)\|_F^2 = \sum_{i,j} |W_{ij}|^2 (f(\alpha_i) - f(\beta_j))^2 \le 16 \sum_{i,j} |W_{ij}|^2 (\alpha_i - \beta_j)^2 = 16 \|A - B\|_F^2,$$
so $\|f(A) - f(B)\|_{\mathrm{op}} \le 4\|A - B\|_F \le 4\sqrt{D}\|A - B\|_{\mathrm{op}}$. By backward stability of symmetric eigensolvers (Golub–Van Loan / Demmel), computing the eigendecomposition of $\hat{H}$ at unit roundoff $\mathbf{u}$ returns $\hat{Q}, \hat{\Lambda}$ for which there exists an *exact* orthogonal matrix $Q_0$ with $\|Q_0 - \hat{Q}\|_{\mathrm{op}} \le c_2 D^{3/2}\mathbf{u}$ and $\|Q_0 \hat{\Lambda} Q_0^\top - \hat{H}\|_{\mathrm{op}} \le c_2 D^{3/2}\|\hat{H}\|_{\mathrm{op}}\mathbf{u}$.
- *Unconditional conditioning (even on non-realizable inputs):* Since $f(\hat{\Lambda}) \in [\frac{1}{\sqrt{17}}, 1]$ always and $\|Q_0 - \hat{Q}\|_{\mathrm{op}} \le c_2 D^{3/2}\mathbf{u}$, the formed matrix $\hat{L}_r^{-1} = \mathrm{fl}(\hat{Q} f(\hat{\Lambda}) \hat{Q}^\top)$ satisfies $\|\hat{L}_r^{-1} - Q_0 f(\hat{\Lambda}) Q_0^\top\|_{\mathrm{op}} \le O(D^{3/2}\mathbf{u}) \le \frac{1}{100}$, so $\sigma_{\min}(\hat{L}_r^{-1}) \ge \frac{1}{\sqrt{17}} - \frac{1}{100} > \frac{1}{5}$ and $\sigma_{\max}(\hat{L}_r^{-1}) \le 1 + \frac{1}{100} < 2$ unconditionally (preserving $\sigma_{\min}(B_r) \ge 5^{-r}/2 > 2^{-3R}$ unconditionally).
- *Accuracy on the good event ($\|\hat{H}\|_{\mathrm{op}} \le 2$):* Writing $L_r^{-1} := f(\hat{H})$:
  $$\|\hat{L}_r^{-1} - L_r^{-1}\|_{\mathrm{op}} \le \|f(Q_0\hat{\Lambda}Q_0^\top) - f(\hat{H})\|_{\mathrm{op}} + \|\hat{L}_r^{-1} - Q_0 f(\hat{\Lambda}) Q_0^\top\|_{\mathrm{op}} \le 8 c_2 D^2 \mathbf{u} + O(D^{3/2}\mathbf{u}) \le c_3 D^2 \mathbf{u}.$$
  Hence $\hat{L}_r^{-1} = L_r^{-1}(I_D + \Delta_{\mathrm{eig}})$ with $\|\Delta_{\mathrm{eig}}\|_{\mathrm{op}} \le \|L_r\|_{\mathrm{op}}\|\hat{L}_r^{-1} - L_r^{-1}\|_{\mathrm{op}} \le \sqrt{17}\,c_3 D^2 \mathbf{u} \le \frac{1}{1000 D}$ (for $\mathbf{u} \le \frac{1}{5000 c_3 D^3}$).

**Combining (a)–(c):** For exact $L_r = (I_D + 8\hat{H})^{1/2}$:
- $\det(L_r) \ge \sqrt{1 + 8\,\mathrm{tr}(\hat{M})} \ge \sqrt{9 - 16\epsilon_a} \ge \sqrt{9 - \frac{1}{128 D}} > 2.998$.
- For every $u^* \in K_r \cap \mathbb{S}^{D-1}$, $u^{*\top}\hat{H} u^* \le u^{*\top}\hat{M} u^* + 2\tau < \frac{1}{32D} + 2\epsilon_a + \frac{1}{32D} \le \frac{65}{1024 D}$, so $\|L_r u^*\|_2^2 \le 1 + \frac{65}{128 D}$ and $c_D^D \le e^{65/256} < 1.2891$.
- The exact ratio is $> \frac{2.998}{1.2891} > 2.325$.
- Applying $T = (I_D + \Delta_{\mathrm{eig}})^{-1}$ (with $\delta_{\mathrm{eig}} := \|\Delta_{\mathrm{eig}}\|_{\mathrm{op}} \le \frac{1}{1000 D}$) multiplies the cone volume ratio by at least $\frac{\det(T)}{\|T\|_{\mathrm{op}}^D} \ge \left(\frac{1 - \delta_{\mathrm{eig}}}{1 + \delta_{\mathrm{eig}}}\right)^D \ge e^{-3D\delta_{\mathrm{eig}}} \ge e^{-0.003} > 0.997$.
- Applying $P$-bit rounding $B_{r+1} = \mathrm{round}_P(B_r \hat{L}_r^{-1})$ multiplies by at least $1 - 2^{-5R}$.
Therefore $\frac{\mathrm{vol}(K_{r+1}\cap B_2(0,1))}{\mathrm{vol}(K_r \cap B_2(0,1))} > 2.325 \times 0.997 \times (1 - 2^{-5R}) > 2.31 > 2.3$. $\blacksquare$

---

### Theorem 2 (Main Result: Polynomial-Time Margin-Free DP Halfspace Learning & Polylog Improvement)

**Theorem 2.** *Let $\alpha, \beta, \delta \in (0, 1/2)$ and $\varepsilon \in (0, 1]$.*
1. *(General Homogeneous LP / $\rho_0$-Margin Halfspaces): Given $n$ realizable constraints $A w > 0$ ($a_i \in \mathbb{R}^D \setminus \{0\}$) whose feasible cone contains a ball of radius $\rho_0 > 0$ inside $B_2(0, 1)$, Algorithm 1 is $(\varepsilon,\delta)$-DP on all neighboring datasets (Theorem 1 / Remark 1), runs in $\mathrm{poly}(d, \log(1/\rho_0), 1/\alpha, 1/\varepsilon, \log(1/\delta))$ time, and with probability at least $1 - \beta/2$ outputs a proper vector $w_{\mathrm{out}} \in \mathbb{R}^D \setminus \{0\}$ violating at most $\alpha_{\mathrm{emp}} n = \frac{\alpha}{4} n$ constraints whenever*
   $$n \;\ge\; C_0 \cdot \frac{d^{1.5}\sqrt{\ln(1/\rho_0)}\left(\sqrt{d} + \sqrt{\ln\!\left(\frac{d\ln(1/\rho_0)}{\beta}\right)}\right)\sqrt{\ln(1/\delta)}}{\alpha\varepsilon}$$
   *for a universal constant $C_0 > 0$. Equivalently, Algorithm 1 violates at most $O\!\left(\frac{d^{1.5}\sqrt{\log(1/\rho_0)}(\sqrt{d}+\sqrt{\log(d\log(1/\rho_0)/\beta)})\sqrt{\log(1/\delta)}}{\varepsilon}\right)$ constraints.*
2. *(Margin-Free Proper PAC Learning over $\{0,1\}^d$): For any realizable distribution $\mathcal{D}$ over $\{0,1\}^d \times \{-1,+1\}$ (with no margin assumption), Algorithm 1 is a proper $(\varepsilon,\delta)$-DP PAC learner with population 0-1 error at most $\alpha$ with probability at least $1 - \beta$, using sample complexity*
   $$n \;=\; O\!\left(\frac{d^2 \sqrt{\log d}\left(\sqrt{d} + \sqrt{\log(d/\beta)}\right)\sqrt{\log(1/\delta)}}{\alpha\varepsilon} + \frac{d\log(1/\alpha) + \log(1/\beta)}{\alpha}\right).$$
   *For $\beta \ge e^{-d}$, this becomes*
   $$n \;=\; O\!\left(\frac{d^{2.5}\sqrt{\log d}\sqrt{\log(1/\delta)}}{\alpha\varepsilon} + \frac{d\log(1/\alpha)}{\alpha}\right),$$
   *which simplifies to $n = O\!\left(\frac{d^{2.5}\sqrt{\log d}\sqrt{\log(1/\delta)}}{\alpha\varepsilon}\right)$ whenever $\log(1/\alpha) = O\!\left(\frac{d^{1.5}\sqrt{\log d\,\log(1/\delta)}}{\varepsilon}\right)$.*
   *Algorithm 1 runs in $O(R K n d) = O\!\left(\frac{d^5 \log d}{\alpha^2}\cdot n\right)$ arithmetic operations — which in the above standard regime ($\beta \ge e^{-d}$ and $\log(1/\alpha) = O(d^{1.5}\sqrt{\log d\,\log(1/\delta)}/\varepsilon)$) is*
   $$O\!\left(\frac{d^{7.5}\log^{1.5} d\sqrt{\log(1/\delta)}}{\alpha^3 \varepsilon}\right) = \tilde{O}\!\left(\frac{d^{7.5}\sqrt{\log(1/\delta)}}{\alpha^3 \varepsilon}\right)$$
   *arithmetic operations, and $\tilde{O}\!\left(\frac{d^{7.5}\sqrt{\log(1/\delta)}}{\alpha^3 \varepsilon} + \frac{d^{8.5}\sqrt{\log(1/\delta)}}{\alpha \varepsilon}\right)$ bit operations with $P = O(d^2 \log d)$-bit basis storage and $p_{\mathrm{in}} = O(\log(d/\alpha) + \log\log n)$-bit inner arithmetic.*
   *(Over $\{-U,\dots,U\}^d$, the same holds with $\log d$ replaced by $\log(d U)$.)*

**Proof.** Privacy is Theorem 1 (and Remark 1 in the bit model). For accuracy, let $\beta_0 := \frac{\beta}{10 R}$ so a union bound over 5 concentration events across all $R$ rounds fails with probability $\le \beta/2$. We verify that a single explicit sample threshold
$$n \;\ge\; \frac{6\sqrt{8 R}}{\xi\sqrt{\rho}}\left(\sqrt{D} + \sqrt{2\ln(1/\beta_0)}\right) = O\!\left(\frac{D^{1.5}\sqrt{\ln(1/\rho_0)}(\sqrt{D} + \sqrt{\ln(R/\beta)})\sqrt{\ln(1/\delta)}}{\alpha\varepsilon}\right)$$
simultaneously implies all five high-probability events in each round $r$ (including the tightened bounds needed by Lemma 4):
- **Event $\mathcal{E}_1$ ($\chi^2_{KD}$ tail on $\sum_{s=1}^K \|\xi^{(s)}\|_2^2$):** By Laurent–Massart (2000, Lemma 1) for $X \sim \chi^2_{KD}$, $\Pr[X \ge KD + 2\sqrt{KD \ln(1/\beta_0)} + 2\ln(1/\beta_0)] \le \beta_0$. Using $2\sqrt{ab} \le a + b$, with probability $\ge 1 - \beta_0$ (for *every* $\beta \in (0, 1/2)$, with no side condition on $KD$ vs. $\ln(1/\beta_0)$):
  $$\frac{1}{K}\sum_{s=1}^K \|\xi^{(s)}\|_2^2 \;\le\; \sigma_g^2\left(2D + \frac{3\ln(1/\beta_0)}{K}\right) = \frac{8 R}{n^2 \rho}\left(2 K D + 3\ln(1/\beta_0)\right).$$
  Since $K = \lceil 16/\xi^2 \rceil \le 17/\xi^2$, our threshold on $n$ gives $n^2 \ge \frac{8R}{\rho}\left(\frac{36 D}{\xi^2} + \frac{72\ln(1/\beta_0)}{\xi^2}\right) > \frac{8R}{\rho}(2KD + 3\ln(1/\beta_0))$, so $\frac{1}{K}\sum_s \|\xi^{(s)}\|_2^2 \le 1$. Since $\|g^{(s)}\|_2 \le 1$, $\|\tilde{g}^{(s)}\|_2^2 \le 2 + 2\|\xi^{(s)}\|_2^2$, whence (with $\eta = \xi/8$ and $K \ge 16/\xi^2$):
  $$\frac{1}{2\eta K} + \frac{\eta}{2 K}\sum_{s=1}^K \|\tilde{g}^{(s)}\|_2^2 \;\le\; \frac{\xi}{4} + \eta\left(1 + \frac{1}{K}\sum_{s=1}^K \|\xi^{(s)}\|_2^2\right) \;\le\; \frac{\xi}{4} + 2\eta = \frac{\xi}{2}.$$
- **Event $\mathcal{E}_2$ (Average gradient noise $\bar{\xi} = \frac{1}{K}\sum_s \xi^{(s)} \sim \mathcal{N}(0, \frac{\sigma_g^2}{K} I_D)$):** With probability $\ge 1 - \beta_0$,
  $$\|\bar{\xi}\|_2 \;\le\; \frac{\sigma_g}{\sqrt{K}}\left(\sqrt{D} + \sqrt{2\ln(1/\beta_0)}\right) = \frac{\sqrt{8 R}}{n\sqrt{\rho}}\left(\sqrt{D} + \sqrt{2\ln(1/\beta_0)}\right) \;\le\; \frac{\xi}{6}.$$
- **Event $\mathcal{E}_3$ (Subgaussian martingale $\frac{1}{K}\sum_{s=1}^K \langle \xi^{(s)}, u^{(s)}\rangle$):** Since $u^{(s)}$ is $\mathcal{F}_{s-1}$-measurable with $\|u^{(s)}\|_2 \le 1$, Azuma–Hoeffding gives with probability $\ge 1 - \beta_0$:
  $$\left|\frac{1}{K}\sum_{s=1}^K \langle \xi^{(s)}, u^{(s)}\rangle\right| \;\le\; \frac{\sigma_g}{\sqrt{K}}\sqrt{2\ln(2/\beta_0)} \;\le\; \frac{\sqrt{8R}}{n\sqrt{\rho}}\left(\sqrt{D} + \sqrt{2\ln(1/\beta_0)}\right) \;\le\; \frac{\xi}{6}$$
  (using $\sqrt{2\ln(2/\beta_0)} \le \sqrt{2\ln 2} + \sqrt{2\ln(1/\beta_0)} < \sqrt{D} + \sqrt{2\ln(1/\beta_0)}$ for $D \ge 2$). Combining $\mathcal{E}_1 \cap \mathcal{E}_2 \cap \mathcal{E}_3$ yields $\mathcal{R}_{\mathrm{OGD}} \le \frac{\xi}{2} + \frac{\xi}{6} + \frac{\xi}{6} = \frac{5}{6}\xi$ (meeting both Lemma 3 and Lemma 4).
- **Event $\mathcal{E}_4$ (Scalar noise $\nu_L, \nu_Z$):** With probability $\ge 1 - \beta_0$,
  $$|\nu_L|,\; |\nu_Z| \;\le\; \frac{\sqrt{2 R}}{n\sqrt{\rho}}\sqrt{2\ln(4/\beta_0)} \;\le\; \frac{\xi}{6} = \frac{\alpha_{\mathrm{emp}}}{3072 D} \;<\; \min\!\left(\frac{\alpha_{\mathrm{emp}}}{16},\; \frac{\alpha_{\mathrm{emp}}}{1024 D}\right)$$
  (since $\sqrt{2\ln(4/\beta_0)} < 2(\sqrt{D} + \sqrt{2\ln(1/\beta_0)})$).
- **Event $\mathcal{E}_5$ (Gaussian matrix operator norm $\|E\|_{\mathrm{op}}$):** Since $\|E\|_{\mathrm{op}} \le \|E_0\|_{\mathrm{op}}$, Gordon's theorem / Davidson–Szarek (2001) gives with probability $\ge 1 - \beta_0$:
  $$\|E\|_{\mathrm{op}} \;\le\; \sigma_M \left(2\sqrt{D} + \sqrt{2\ln(1/\beta_0)}\right) = \frac{\sqrt{8 R}}{n\sqrt{\rho}}\left(2\sqrt{D} + \sqrt{2\ln(1/\beta_0)}\right) \;\le\; \frac{\xi}{3} = \frac{\alpha_{\mathrm{emp}}}{1536 D} \;<\; \frac{3\alpha_{\mathrm{emp}}}{2048 D}.$$

Conditioned on $\bigcap_{r=0}^{R-1}(\mathcal{E}_1 \cap \cdots \cap \mathcal{E}_5)$ (probability $\ge 1 - \beta/2$):
- **Halting correctness:** By Lemma 4(1) (or Lemma 3 in exact arithmetic), if Algorithm 1 halts in round $r$, then $w_{\mathrm{out}} = B_r \hat{\bar{u}} \neq 0$ misclassifies $< \alpha_{\mathrm{emp}} n = \frac{\alpha}{4} n$ examples.
- **Termination within $R$ rounds:** If Algorithm 1 does not halt in any round $r \in \{0, \dots, R-1\}$, then Lemma 4(2) (or Lemma 3) applies in every round, yielding
  $$\frac{\mathrm{vol}(K_R \cap B_2(0,1))}{\mathrm{vol}(B_2(0,1))} \;>\; 2.3^R \cdot \frac{\mathrm{vol}(K_0 \cap B_2(0,1))}{\mathrm{vol}(B_2(0,1))} \;\ge\; 2.3^R \cdot \rho_0^D \;\ge\; 1,$$
  contradicting $K_R \cap B_2(0,1) \subseteq B_2(0,1)$. Hence Algorithm 1 **must** halt at some round $r < R$ with $\widehat{\mathrm{err}}_S(w_{\mathrm{out}}) < \frac{\alpha}{4}$.

**PAC Generalization (Part 2):** Halfspaces in $\mathbb{R}^d$ have VC dimension $d + 1$. By relative-deviation VC uniform convergence (Vapnik–Chervonenkis / Anthony–Bartlett Thm. 4.2 / Shalev-Shwartz–Ben-David Thm. 28.3), with $n = O\!\left(\frac{d\log(1/\alpha) + \log(1/\beta)}{\alpha}\right)$ i.i.d. samples, with probability $\ge 1 - \beta/2$ every halfspace $w$ with empirical error $\widehat{\mathrm{err}}_S(w) \le \frac{\alpha}{4}$ has true population error $\mathrm{err}_{\mathcal{D}}(w) \le \alpha$. Combining with Lemma 1 ($\ln(1/\rho_0) = O(d\log d)$ on $\{0,1\}^d$) and a union bound yields Part 2.

**Runtime & Bit Complexity:** Each of the $R = O(d^2 \log d)$ rounds performs:
- (a) $n$ exact matrix-vector products $B_r^\top a_i$ in $P = O(d^2 \log d)$-bit fixed-point arithmetic: $O(n d^2)$ arithmetic ops and $O(n d^2 P)$ bit ops (since $a_i \in \{-1,0,1\}^D$, each entry of $B_r^\top a_i$ is a signed sum of $D$ $P$-bit integers);
- (b) $K = O(d^2/\alpha^2)$ OGD steps in $p_{\mathrm{in}} = O(\log(d/\alpha) + \log\log n)$-bit arithmetic: $O(K n d)$ arithmetic ops and $\tilde{O}(K n d)$ bit ops;
- (c) Access 2 & 3 ($O(n d)$ ops), Access 4 forming $S_M$ ($O(n d^2)$ $p_{\mathrm{in}}$-bit ops) and symmetric eigendecomposition ($O(d^3)$ $p_{\mathrm{in}}$-bit ops);
- (d) basis update $B_r \hat{L}_r^{-1}$ ($O(d^3)$ multiplications of $P$-bit by $p_{\mathrm{in}}$-bit numbers: $\tilde{O}(d^3 P)$ bit ops).

Since $K = \Omega(d^2/\alpha^2) \ge d$ and $n \ge d$, the total **arithmetic** operation count is dominated by (b):
$$O(R K n d) \;=\; O\!\left(d^2 \log d \cdot \frac{d^2}{\alpha^2} \cdot n \cdot d\right) \;=\; O\!\left(\frac{d^5 \log d}{\alpha^2}\cdot n\right).$$
Substituting $n = O\!\left(\frac{d^{2.5}\sqrt{\log d}\sqrt{\log(1/\delta)}}{\alpha\varepsilon}\right)$ (when $\beta \ge e^{-d}$ and $\log(1/\alpha) = O(d^{1.5}\sqrt{\log d\,\log(1/\delta)}/\varepsilon)$) gives
$$O\!\left(\frac{d^5 \log d}{\alpha^2} \cdot \frac{d^{2.5}\sqrt{\log d}\sqrt{\log(1/\delta)}}{\alpha\varepsilon}\right) \;=\; O\!\left(\frac{d^{7.5}\log^{1.5} d\sqrt{\log(1/\delta)}}{\alpha^3 \varepsilon}\right) \;=\; \tilde{O}\!\left(\frac{d^{7.5}\sqrt{\log(1/\delta)}}{\alpha^3 \varepsilon}\right)$$
arithmetic operations. In **bit** operations, preconditioning contributes $O(R n d^2 P) = O(n d^6 \log^2 d) = \tilde{O}\!\left(\frac{d^{8.5}\sqrt{\log(1/\delta)}}{\alpha\varepsilon}\right)$ while OGD contributes $\tilde{O}\!\left(\frac{d^{7.5}\sqrt{\log(1/\delta)}}{\alpha^3\varepsilon}\right)$, for a total of $\tilde{O}\!\left(\frac{d^{7.5}\sqrt{\log(1/\delta)}}{\alpha^3\varepsilon} + \frac{d^{8.5}\sqrt{\log(1/\delta)}}{\alpha\varepsilon}\right)$ bit operations — strictly polynomial in $(d, 1/\alpha, 1/\varepsilon, \log(1/\delta))$. $\blacksquare$

---

## Brutal Self-Adversarial Audit & Open Directions

1. **Bug Caught and Fixed via `verify.py` (Uncapped Hinge Loss Halting):**
   - *Initial flaw:* In our first prototype, Access 2 queried the uncapped hinge loss $L_\gamma(\bar{u}; \tilde{S}) \in [0, 1+\gamma]$ (sensitivity $2/n$) against halting threshold $\frac{\alpha_{\mathrm{emp}}\gamma}{2} = O(\alpha/D)$. Because $\sigma_L$ lacked the factor of $\gamma$, $\sigma_L$ was $55\times$ larger than the halting threshold at $d=10, n=40{,}000$, causing a premature false halt at Round 4 with $14.3\%$ error.
   - *Fix:* Replaced Access 2 with the **capped normalized hinge loss** $C(\bar{u}) = \frac{1}{\gamma} L_\gamma^{\mathrm{cap}}(\bar{u}) \in [0,1]$, which has sensitivity $1/n$, threshold $\frac{\alpha_{\mathrm{emp}}}{2}$, and preserves the exact two-sided sandwich invariant $\widehat{\mathrm{err}}(\bar{u}) \le C(\bar{u}) \le L_\gamma(\bar{u})/\gamma$ (and its finite-precision analogue $\widehat{\mathrm{err}}(B_r\hat{\bar{u}}) \le \frac{8}{7}\hat{C}(\hat{\bar{u}})$ in Lemma 4).
2. **Constant Audits ($\nu_Z$ vs $\tau$, Lemma 2 telescoping, Laurent–Massart):**
   - Tightened $|\nu_Z| \le \frac{\alpha_{\mathrm{emp}}}{1024 D}$ so that even with finite-precision evaluation error $\le \frac{1}{512D}$, total spectral error is $\frac{1}{128D} + \frac{1}{192D} + \frac{1}{512D} = \frac{23}{1536D} < \frac{1}{64D} = \tau$.
   - Tightened Lemma 2 from $\|u^{(1)} - u\|_2^2 \le 4$ to $\|u^{(1)} - u\|_2^2 = \|u\|_2^2 \le 1$, reducing $K$ by $4\times$ to $\lceil 16/\xi^2 \rceil$.
   - Eliminated the hidden $KD \ge 4\ln(1/\beta_0)$ condition in $\mathcal{E}_1$ by keeping the exact $\frac{3\ln(1/\beta_0)}{K}$ Laurent–Massart term (where $K$ cancels against $\sigma_g^2 \propto K$).
3. **Privacy on Non-Realizable Datasets & Bit-Model Privacy:**
   - Every access uses a *data-independent* global sensitivity bound after local normalization $\|\tilde{a}_i\|_2 \le 1$ under the public matrix $B_r$, with the full iterate sequence $u^{(1)},\dots,u^{(K)}$ treated as public transcript and $\bar{q}_i$ never released.
   - Eigenvalue clipping $\Lambda_+ = \mathrm{clip}_{[0,2]}(\Lambda)$ guarantees unconditional well-conditioning even on non-realizable datasets.
   - Remark 1 addresses floating-point privacy leakage (Mironov 2012) via per-example fixed-point grid rounding, exact integer accumulation, and Discrete Gaussian noise (Canonne–Kamath–Steinke 2020).
4. **Hybrid Bit-Complexity & Sub-`float64` Precision Collapse:**
   - When $\gamma_0 < 2^{-52} = 2.22 \times 10^{-16}$, standard `float64` fails even to evaluate the true $w^*$ accurately. Lemma 4 proves rigorously that storing *only* $B_r$ in $P = O(d^2\log d)$-bit fixed point while running the entire inner OGD and eigendecomposition in $p_{\mathrm{in}} = O(\log(d/\alpha) + \log\log n)$-bit floating point preserves cone volume growth $> 2.31 > 2.3$ and halting accuracy $< \alpha/4$.
5. **Remaining Gaps & Open Directions:**
   - *Gap to inefficient baselines and lower bounds:* Our polynomial-time sample complexity $O(d^{2.5}\sqrt{\log d}\sqrt{\log(1/\delta)}/(\alpha\varepsilon))$ arises from $\sqrt{d}$ (Gaussian matrix/vector noise) $\times d$ ($1/\gamma$ for multi-rank spectral rescaling) $\times \sqrt{R} = \sqrt{d\log(1/\rho_0)}$ (zCDP composition over $R$ rounds) $= d^2\sqrt{\log(1/\rho_0)}$. This sits roughly $\sqrt{d\log d}\sqrt{\log(1/\delta)}$ above the inefficient pure-DP exponential mechanism on $\{0,1\}^d$ ($O(d^2/(\alpha\varepsilon))$), and well above the $\Omega(d\log^* N)$ lower bound on $[N]^d$ (including improper learners; **Dharangutte & Sanyal, arXiv:2610.41980**) and the inefficient grid bound $\tilde{O}(d^{2.5}\log^* L)$ (**Karni & Tsfadia, arXiv:2610.05102**). Breaking $d^2\sqrt{\log(1/\rho_0)}$ in polynomial time likely requires either breaking the $\Omega(d\log(1/\rho_0))$ round barrier privately (e.g., privatizing an $O(\sqrt{d}\log(1/\rho_0))$-iteration interior-point method without paying extra $d$ in leverage-score sensitivity) or a private dimension-reduction mechanism for ill-conditioned convex hulls.
   - *Part (A) without $\mathrm{iO}$-strength primitives:* Separating efficient non-private PAC learning + $\mathrm{poly}(d)$ DP sample complexity from efficient $(\varepsilon,\delta)$-DP PAC learning under standard falsifiable assumptions (OWF, PKE, or LWE) remains open.

---

## Verification Summary (`verify.py`)

All seven test suites in [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-06/verify.py) executed cleanly and passed (`Command exited with code 0`, Python 3.12 / NumPy 2.5.3). We explicitly separate **proof-regime verification** (Test 0, Test 6A) from **empirical illustrations using smaller practical parameters** (Tests 1–4, Test 6B) and **sensitivity/budget consistency audits** (Test 5):

| Test Suite & Category | Instance & Regime | Baseline DP-SGD Err | Ours (Alg. 1, $(\varepsilon,\delta)$-DP) | Key Proof / Audit Metrics |
|---|---|---|---|---|
| **Test 0** *(Proof-regime, $D=3$)* | Thin 3D cone ($\mathrm{vol}(K_0\cap B_2) = 1.33\times 10^{-8}$), $K=250\text{k}$, $n_{\mathrm{sim}}=5\times 10^7$ | N/A | **$0.00\%$** (6 non-halting rounds + halt; `float64` & `float32`) | **ALL NON-VACUOUS:** $\min(L_\gamma - \mathcal{R}_{\mathrm{OGD}}) = +0.00526 > 0$, $\min(\gamma Z - \|p\|_2) = +0.00526 > 0$, cone-wide $\sup u^{*\top}Mu^* = 5\times 10^{-5} < \gamma$, $\|\tilde{M}-M\|_{\mathrm{op}} \le 6.9\times 10^{-6} < \tau$, $\det(L_r) = 5.146 \ge 3$, **exact 3D cone volume ratio** $\ge 4.8384 \ge 2.336$ (`float64` & `float32` Lemma 4 check) |
| **Test 1A** *(Empirical illustration, $d=10$)* | Fibonacci cascade $\{0,1\}^{10}$, $\gamma_0 = 1.80\times 10^{-3}$; practical $(n=40\text{k}, R=60, K=600)$ vs. Thm. 2 $(1.6\times 10^9, 240, 2.0\times 10^{11})$ | $37.60\%$ | **$0.00\%$** (9 rounds, 1.51s) | `Lemma2_ineq=True` (`nonvacuous: 0/8` at heuristic $K$), $\min\det(L)=10.25$, $\min$ $w^*$-dir proxy $= 6.55$ |
| **Test 1B** *(Empirical illustration, $d=16$)* | Fibonacci cascade $\{0,1\}^{16}$, $\gamma_0 = 8.20\times 10^{-5}$; practical $(n=100\text{k}, R=100, K=900)$ vs. Thm. 2 $(4.4\times 10^9, 607, 4.8\times 10^{11})$ | $41.92\%$ | **$0.00\%$** (19 rounds, 15.80s) | `Lemma2_ineq=True` (`nonvacuous: 0/18`), $\min\det(L)=10.69$, $\min$ $w^*$-dir proxy $= 7.84$ |
| **Test 1C** *(Empirical illustration, $d=22$)* | Fibonacci cascade $\{0,1\}^{22}$, $\gamma_0 = 3.96\times 10^{-6}$; practical $(n=180\text{k}, R=150, K=1200)$ vs. Thm. 2 $(9.1\times 10^9, 1164, 8.9\times 10^{11})$ | $45.30\%$ | **$0.00\%$** (39 rounds, 73.68s) | `Lemma2_ineq=True` (`nonvacuous: 0/38`), $\min\det(L)=12.00$, $\min$ $w^*$-dir proxy $= 6.29$ |
| **Test 3** *(Empirical illustration, $d=12$)* | Near-Hadamard $\{0,1\}^{12}$ vertex normal ($|\det|=700$, $\|w^*\|_\infty=850$); practical $(60\text{k}, 80, 800)$ vs. Thm. 2 $(2.4\times 10^9, 342, 2.8\times 10^{11})$ | $17.22\%$ | **$2.08\%$** (1 round) | `Lemma2_ineq=True` |
| **Test 4** *(Support-level hybrid simulation, $d=84$)* | Fibonacci cascade $\{0,1\}^{84}$ ($m=169$ support pts, $\gamma_0 = 2.31\times 10^{-19} < 2^{-61.9}$; `float64` eval of true $w^*$ has $2.37\%$ err); simulated $n_{\mathrm{sim}}=5\times 10^6$, $P=512$ bits, $R=900$ vs. Thm. 2 $(2.31\times 10^{11}, P=209{,}410, R=20{,}091)$ | $48.52\%$ | **$0.59\%$** (485 rounds, 47.92s) | Exact arbitrary-precision error dropped monotonically $47.93\% \to 0.59\%$ ($1/169$ misclassified) |
| **Test 5** *(Sensitivity & budget audit)* | 5 non-realizable neighboring pairs ($\mathrm{cond}(B)=10^6$): contradictory, all-identical + outlier, rank-deficient, random labels, 1 flipped label | N/A | **ALL PASS** | Coupled-transcript $\max_{j\neq i^*}|\bar{q}_j - \bar{q}'_j| = 0.0$ identically; $\Delta_g \le 2/n$, $\Delta_C \le 1/n$, $\Delta_Z \le 1/n$, $\Delta_{S_M} \le 2/n$, $\rho_{\text{spent}} \le \rho_{\text{budget}}$ *(consistency check of Thm. 1 premises)* |
| **Test 6** *(Scaling check)* | Part A: exact Thm. 2 formulas for $d\in\{10,40,160,640,2560\}$. Part B: empirical sweep $d\in\{4,6,8,10,12\}$ | N/A | **ALL PASS** | Part A: $n_{\mathrm{thm}}/(d^{2.5}\sqrt{\ln d}) \to 1.06\times 10^6$, $\mathrm{ops}/(d^{7.5}\ln^{1.5} d) \to 1.07\times 10^{15}$ (while $\mathrm{ops}/(d^{6.5}\ln^{1.5} d)$ diverges linearly). Part B: empirical practical slope $\sim d^{1.92}$ |
