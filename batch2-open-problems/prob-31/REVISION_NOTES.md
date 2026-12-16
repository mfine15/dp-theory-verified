# Revision Notes — Problem #31 (Round 2)

This document provides a point-by-point response to every **P0**, **P1**, **P2**, and `verify.py` audit finding in `REFEREE_FABLE.md`. `REFEREE_FABLE.md` was left untouched; all revisions are confined to `SOLUTION.md`, `verify.py`, and this file.

---

## P0 Findings (Must Fix)

### P0-1. Corollary 1 on $\{0, 1\}^T$ (uniform $\frac{1}{\pi\mu}\ln(\mu T)$ law & $\ln(1/\mu) = o(\ln T)$ boundary)
- **What changed in `SOLUTION.md`:**
  - Added **Lemma 4** (smooth sine-squared prior on $\{0, \dots, N\}^m$ with complete, elementary non-asymptotic proof of $I_N < 16\sin^2(\frac{\pi}{2N}) \le \frac{4\pi^2}{N^2}$ for all $N \ge 2$ and exact $50$–$50$ pair-covariance averaging) and **Theorem 2B** (both the MaxRMSE block lower bound and the average-RMSE padded-block lower bound with $N$ active bits and $p = N\lceil \ln(\sqrt{C}T)\rceil$ idle zeros per block, rigorously bounding $\frac{mp}{T} > (1 - \frac{b}{T})\frac{p}{N+p} \to 1$).
  - Replaced **Corollary 1** with a three-part statement separating $\mathbb{Z}^T$ and $\{0, 1\}^T$:
    1. On $\mathbb{Z}^T$, $\inf \mathrm{RMSE} = \inf \mathrm{MaxRMSE} = \frac{1+o(1)}{\pi\mu}\ln T$ holds for **all** $\mu = o(1)$ as $T \to \infty$ (resp. $\mu = \sqrt{2\rho}$ under $\rho$-zCDP).
    2. On $\{0, 1\}^T$, the **uniform high-privacy law** for $\mu \to 0$ with $\mu T \to \infty$ is $\inf \mathrm{RMSE} = \inf \mathrm{MaxRMSE} = \frac{1+o(1)}{\pi\mu}\ln(\mu T)$ (proved in full: upper bound via $M_{\mathrm{block}}$ with $b = \lfloor \sqrt{\ln(\mu T)}/\mu\rfloor$, lower bound via Theorem 2B(2)).
    3. Explicitly states that on $\{0, 1\}^T$, the $\frac{1}{\pi\mu}\ln T$ law holds **if and only if** $\ln(1/\mu) = o(\ln T)$ (resp. $\ln(1/\rho) = o(\ln T)$), while $\mu = T^{-a}$ ($0 < a < 1$) yields exact leading constant $\frac{1-a}{\pi\mu}\ln T$ and $\mu \le 1/T$ admits $O(T)$ error via the data-independent output $t/2$.
  - Updated the Executive Summary table and Verdict item 1 accordingly.
- **Verification in `verify.py`:** Test 4c sweeps $\mu = T^{-a}$ for $(T, a) \in \{(10^{12}, 0.25), (10^{12}, 0.50), (10^{12}, 0.75), (10^{96}, 0.50)\}$ and confirms $\mathrm{avgLB} \le \mathrm{maxLB} \le \mathrm{blockUB} < \frac{1}{\pi}\ln T$, converging to $\frac{1-a}{\pi}\ln T$.

### P0-2. Theorem 2 explicit display for large $C$ and small-$C$ side condition
- **What changed in `SOLUTION.md`:**
  - Kept the universal parametric lower bound $\frac{\bar{\sigma}_K^2}{C + 4K/T}$ for all $K \in \{1, \dots, T\}$.
  - Split the explicit display cleanly into all three regimes for $T \ge 3$:
    1. **Intermediate regime $\frac{4\ln T}{T} \le C \le 4\ln T$:** $K = \lfloor \frac{CT}{4\ln T}\rfloor \in \{1, \dots, T\}$ yields an explicit non-asymptotic inequality with zero hidden $O(\cdot)$ terms (using a 2-line proof that $\sum_{k=1}^K \frac{1}{2k-1} > \frac{1}{2}\ln K + \ln 2 + \frac{\gamma}{2}$ for all $K \ge 1$ and $\ln x - \ln\lfloor x \rfloor < 2/x$).
    2. **Large-$C$ regime $C > 4\ln T$:** stated separately via $K = T$, yielding $\frac{\bar{\sigma}_T}{\sqrt{C + 4}} = \frac{\frac{1}{T}\|P_T\|_*}{\sqrt{C + 4}}$.
    3. **Very-small-$C$ regime $C < \frac{4\ln T}{T}$:** stated separately via $K = 1$, yielding $\frac{\bar{\sigma}_1}{\sqrt{C + 4/T}} > \frac{2/\pi}{\sqrt{C + 4/T}}$.
- **Verification in `verify.py`:** Test 4a tests plain coordinatewise randomized response (without debiasing) at $(T, \rho) \in \{(3, 40), (10, 40), (100, 40), (1000, 120)\}$ against the $K = T$ lower bound; Test 4b verifies the small-$C$ case $(T = 100, C = 0.05)$ and checks the exact intermediate display against the parametric bound across the full range $[\frac{4\ln T}{T}, 4\ln T]$.

---

## P1 Findings (Serious)

### P1-1. Exact second-order separation on $\{0, 1\}^T$
- **What changed in `SOLUTION.md`:**
  - Proved the **exact** second-order MaxRMSE separation in **Lemma 4**, **Theorem 2B(1)**, and **Proposition 2**: whenever $\mu \to 0$ with $\mu^4\ln T = O(1)$ (GDP) or $\rho\ln T = O(1)$ (zCDP) and $\mu T / \sqrt{\ln T} \to \infty$, worst-case MaxRMSE satisfies $\inf_M \mathrm{MaxRMSE}(M) = \frac{1}{\mu}(\frac{1}{\pi}\ln T - \frac{1}{2\pi}\ln\ln T - \frac{1}{\pi}\ln\frac{1}{\mu} + O(1))$, matching $M_{\mathrm{block}}$ up to $O(1/\mu)$ and proving exact worst-case MaxRMSE savings $\frac{1}{\mu}(\frac{1}{2\pi}\ln\ln T + \frac{1}{\pi}\ln\frac{1}{\mu} + O(1))$ over unbiased mechanisms.
  - Explicitly added both scope caveats in the Summary Table and Proposition 2 Remark: (i) for fixed $\mu > 0$ as $T \to \infty$, $\sqrt{C_{\mathrm{GDP}}^*(\mu)}/\mu - 1 \approx \mu^4/48$ eventually exceeds $\frac{\ln\ln T}{2\ln T}$, so separation from unbiased mechanisms is not proved in the fixed-$\mu$, $T \to \infty$ limit; (ii) for **average RMSE**, a factor-of-2 gap remains in the second-order term (listed as Open Question 2 in Section 9).
  - Attributed the blocking construction to Harrison–Leeman (`arXiv:2609.17650` v3) and earlier blocking work cited therein.
- **Verification in `verify.py`:** Test 4d verifies that the gap between the smooth-prior MaxRMSE lower bound and the blocked normalized square-root upper bound remains $1.20$–$1.30$ (in units of $1/\mu$) across $T = 10^6, 10^{100}, 10^{10000}$ at $\mu = 0.1$.

### P1-2. Theorem 4 sharpness restricted honestly to $\{0, 1\}^T$
- **What changed in `SOLUTION.md`:**
  - Deleted "Theorems 1 and 3 are universally sharp" and "over all matrices $A$".
  - Restricted the exact-equality sharpness claim in the Executive Summary table, Verdict item 3, and Theorem 4 to **some matrices $A$ (specifically $H_T$) on $\{0, 1\}^T$**.
  - Explicitly documented that on $\mathbb{Z}^T$ under $\rho$-zCDP, the discrete Gaussian mechanism beats continuous Gaussian exponentially while approaching within a factor of $2$ of Theorem 3 ($\mathrm{Var}(\mathcal{N}_{\mathbb{Z}}(0, \frac{1}{2\rho}))\cdot C_{\mathrm{zCDP}}^*(\rho) \to 2$ as $\rho \to \infty$), and noted that no matching $\mathbb{Z}^T$ construction is given for $\mu$-GDP.
- **Verification in `verify.py`:** Test 5b explicitly prints and checks $\mathrm{Var}(\mathcal{N}_{\mathbb{Z}}(0, \frac{1}{2\rho}))\cdot C_{\mathrm{zCDP}}^*(\rho) \in [1.444, 2.129] \to 2.000$ for $\rho \in \{1, 2, 4, 8, 12\}$.

### P1-3. Proposition 3 quantifier gap & scope narrowing
- **What changed in `SOLUTION.md`:**
  - Replaced the $C^1$/Fisher-information proof with a completely distribution-free proof via 1D Lemmas 1–2.1 and strict monotonicity of $y \mapsto C_{\mathrm{zCDP}}^*(y)/y = \frac{\sinh(2x^*)}{x^*}$ (proved in Lemma 2.1 via its positive Taylor series). The theorem now holds uniformly over **all** i.i.d. noise distributions (continuous, discrete, or singular, even $T$-dependent).
  - Narrowed the verdict and scope note to clarify that Proposition 3 applies specifically to the factorization $P_T = P_T^{1/2}\cdot P_T^{1/2}$ (not all factorizations).
- **Verification in `verify.py`:** Test 2b verifies the identity $C_{\mathrm{zCDP}}^*(y)/y = \sinh(2x^*)/x^*$ and strict monotonicity; Test 6 verifies Proposition 3's finite-$T$ bound (with strictly positive lower bound) and step-by-step inequalities on non-smooth Laplace noise.

### P1-4. Proposition 5.2 false intermediate inequality & Hölder step
- **What changed in `SOLUTION.md`:**
  - Replaced the buggy intermediate display and per-piece Hölder step with the rigorous 2-line Jensen proof: on every affine interval $(a_i, b_i)$, Jensen on $y \mapsto 1/y$ gives $\int_{a_i}^{b_i} \frac{1}{\widehat{V}'}\,ds = \frac{(b_i - a_i)^2}{\int_{a_i}^{b_i} \tilde{v}\,ds} \le \int_{a_i}^{b_i} \frac{1}{\tilde{v}}\,ds$; summing with the contact set gives $\int_0^1 \frac{1}{\widehat{V}'}\,ds \le 1$; finally Jensen on $y \mapsto y^{-1/2}$ gives $\int_0^1 \sqrt{\widehat{V}'}\,ds \ge (\int_0^1 \frac{1}{\widehat{V}'}\,ds)^{-1/2} \ge 1$, with equality iff $\tilde{v} \equiv 1$ a.e.
- **Verification in `verify.py`:** Test 8b explicitly checks the per-segment Jensen inequality $\int_{a_i}^{b_i} \frac{1}{\widehat{V}'} \le \int_{a_i}^{b_i} \frac{1}{\tilde{v}}$ on every hull segment, $\int_0^1 \frac{1}{\widehat{V}'} \le 1$, and $(\int_0^1 \frac{1}{\widehat{V}'})^{-1/2} \le \int_0^1 \sqrt{\widehat{V}'}$.

### P1-5. Uniqueness claim for $P_T^{1/2}$ in Proposition 5.2
- **What changed in `SOLUTION.md`:**
  - Dropped the unsupported claim that $P_T^{1/2}$ is the unique optimum among "multi-scale Gaussian factorizations" in the Executive Summary, Verdict, and Section 8.1.
  - Restated Proposition 5.2 cleanly as uniqueness of $\tilde{v} \equiv 1$ in the GREM variational functional, explicitly labeled the passage from matrix factorizations to continuous-scale GREM profiles as a **heuristic**, and noted that any factorization with $\|L\|_{2\to\infty}\|R\|_{1\to 2} = \frac{1}{\pi}\ln T + O(1)$ (including `2509.14334` and `2412.02840`) attains the same leading-order $\frac{\sqrt{2}}{\pi\mu}(\ln T)^{3/2}(1+o(1))$ upper bound.

### P1-6. Prior-work attribution for Lemma 1 and Lemma 2.1
- **What changed in `SOLUTION.md`:**
  - Cited **Nishiyama (`arXiv:2210.09571`)** (Eq. (30) attributed to Falasco–Esposito–Delvenne for the 1D Lemma 1 bound, and Theorem 1 for Lemma 2.1) and **Timpanaro, Guarnieri, Goold, and Landi (PRL 2019, `arXiv:1904.07574`)** (for the equivalent thermodynamic uncertainty relation $C_{\mathrm{zCDP}}^*(\rho) = 4\sinh^2 x^*$ with $x^*\tanh x^* = \rho/2$ and its matrix-valued version) in both Section 1 and the introduction to Section 3.
  - Reframed Section 3 to state transparently that the new contributions (to our knowledge) are Lemma 2.2 ($C_{\mathrm{GDP}}^*$) and the joint-convexity reduction to $\gamma_F, \gamma_2$ for arbitrary DP mechanisms in Lemma 3 and Theorems 1–3.

### P1-7. Proposition 1 constants & `arXiv:2509.14334`
- **What changed in `SOLUTION.md`:**
  - Cited **Henzinger, Kalinin, and Upadhyay (FORC 2026, `arXiv:2509.14334`)**, *"Normalized Square Root: Sharper Matrix Factorization Bounds for Differentially Private Continual Counting"*, crediting the $0.7019$ nuclear-norm lower bound and $0.9071$ / $1.0663$ $P_T^{1/2}$ constants and adding Proposition 1(4) with the sharper normalized square-root upper bounds $\gamma_F(P_T) \le \frac{1}{\pi}\ln T + 0.748$ and $\gamma_2(P_T) \le \frac{1}{\pi}\ln T + 0.846$ (shrinking the unbiased sandwich gap from $0.205$ to $0.047$).
  - Replaced `0.9071` and `1.0663` with `0.748` and `0.846` in the Executive Summary table and Proposition 2.

### P1-8. Proposition 4 — `arXiv:2408.07021` & $1.83\ln T$ crossover
- **What changed in `SOLUTION.md`:**
  - Cited **Andersson, Pagh, Steiner, and Torkamani (FORC 2025, `arXiv:2408.07021`)**, *"Count on Your Elders: Laplace vs Gaussian Noise"* (noting Theorem 2's $\delta = O(T^{-0.92})$ crossover against the looser Henzinger et al. bound).
  - Updated Proposition 4 and the Summary Table to present their $k = 19$ signed-digit pure-DP Laplace tree (MSE constant $c_{19} = \frac{19^2-1}{38(\ln 19)^3} \approx 0.3711$), which under exact Balle–Wang calibration crosses even the $0.7019$ nuclear-norm Gaussian lower bound at $\ln(1/\delta) \approx \mathbf{1.831\,\ln T}$ ($8\times$ sharper than the binary tree's $14.819\,\ln T$).
  - Noted that Harrison–Leeman (`arXiv:2609.17650` v3, Table 1) settles the full asymptotic rate picture across $0 \le \delta \le 1/4$.
- **Verification in `verify.py`:** Test 7 checks both the $k = 19$ tree (at $\delta = T^{-1.90}$) and the binary tree (at $\delta = T^{-14.82}$) directly against the **0.7019 nuclear-norm Gaussian LOWER bound**.

### P1-9. Incomplete / inaccurate 2026 literature entries
- **What changed in `SOLUTION.md` (Section 1):**
  - **Harrison–Leeman (`arXiv:2609.17650` v3):** Updated to reflect tight asymptotic bounds for $\ell_\infty$, mean squared error, and maximum per-coordinate squared error across **all** $0 \le \delta \le 1/4$ (including $\Theta(\log^2(T\varepsilon)\log(\varepsilon/\delta)/\varepsilon^2)$ in Table 1), plus blocked tree mechanisms; removed the v1-specific "bounded exponential score" description.
  - **Bairaktari–Dahl–Larsen (`arXiv:2607.00876`):** Corrected the version chronology (July 2026 v1 by Bairaktari and Larsen proved approximate-DP $\Omega(\log^{3/2} T)$; the pure-DP $\Omega(\log^2 T)$ bound and third coauthor Dahl appeared in a subsequent 2026 revision concurrent with Harrison–Leeman).
  - **Cai–Li (`arXiv:2609.16895`):** Expanded into a substantive comparison explaining that Cai–Li prove an asymptotically exact $2\rho(1+o(1))$ information-contraction bound for **arbitrary** zCDP mechanisms combined with a van Trees inequality—the closest methodological relative for $\rho \to 0$—while explaining why it targets fixed-dimensional regular parametric models rather than growing-dimension linear-query factorization norms and $\ln(\mu T) / \frac{1}{2\pi}\ln\ln T$ behavior.

### P1-10. Misleading "1.25% at practical $\mu = 1$ ($\rho = 0.5$)" and `1.6%` figure
- **What changed in `SOLUTION.md`:**
  - Removed `($\rho = 0.5$)` and `"non-asymptotic"` from the $1.25\%$ claim in Corollary 1(4) and the Executive Summary.
  - Clarified that the comparison is for the **asymptotic leading constant as $T \to \infty$**: $\sqrt{C_{\mathrm{GDP}}^*(1)} = 1.01265$ ($\le 1.25\%$ reduction under GDP at $\mu = 1$), whereas under zCDP at $\rho = 0.5$, $\sqrt{C_{\mathrm{zCDP}}^*(0.5)} = 1.09164$ (allowing up to $8.4\%$ reduction), and at $\rho = 0.1$, $\sqrt{C_{\mathrm{zCDP}}^*(0.1)/0.2} = 1.01698$ (a **$1.70\%$** ratio gap, or at most $1.67\%$ reduction—replacing the erroneous `1.6%`).

---

## P2 Findings (Minor)

- **P2-1 (Prop 1.3 remainder):** Corrected nuclear-norm remainder in Proposition 1(3) and its proof to $+\frac{\ln T}{2\pi T} + O(1/T)$; verified across $T = 10^3, 10^4, 10^5$ in Test 1.
- **P2-2 (Binary RR $\rho$-zCDP proof):** Added the explicit 4-line concavity proof in Lemma 2(1) using $g(u) = \ln\cosh(x^*\sqrt{u})$ at $u = (2\alpha - 1)^2$ ($u - 1 = 4\alpha(\alpha - 1)$); verified in Test 2b.
- **P2-3 (Infinite variance & norm property of $\gamma_F, \gamma_2$):** Explicitly stated at Section 2.1 and Section 4 that infinite-second-moment mechanisms are trivial; added the complete proof in Lemma 3 that $\gamma_F$ and $\gamma_2$ are norms via the variational identity $\gamma_F(B) = \inf_{\Sigma \succeq 0} \frac{1}{2}(\frac{\mathrm{tr}(\Sigma)}{m} + \max_j \Phi(Be_j, \Sigma))$.
- **P2-4 (Unproved lattice remark):** Deleted the unproved correlated lattice discrete Gaussian remark after Proposition 3.
- **P2-5 (Prop 5.1 second-order terms):** Corrected unit-variance second-order constants from $-\frac{1}{4}$ and $-\frac{3}{4}$ to $-\frac{1}{2}\frac{\ln\ln T}{\sqrt{2\ln T}}$ (i.i.d.) and $-\frac{3}{2}\frac{\ln\ln T}{\sqrt{2\ln T}}$ (log-correlated).
- **P2-6 (Definition of "adaptive"):** Added an explicit definition of adaptive streams in Section 2.1, noting that static-stream lower bounds cover adaptive adversaries automatically.
- **P2-7 (Section 8.3 parameter range):** Added the explicit range $T^{-1+\Omega(1)} < \varepsilon < 1$ and small $\delta$ (and matching intermediate range of $\mu$) for the cited 2026 $\ell_\infty$ lower bounds.
- **P2-8 (Additional citations):** Added Dong–Su–Zhang (`arXiv:2103.08721`), Dvijotham et al. (`arXiv:2404.16706`), Liu–Upadhyay–Zou (`arXiv:2406.02140`), Bhowmik–Hasan (`arXiv:2607.28703`), and Lin–Mirrokni–Woodruff (`arXiv:2608.08238`) to Section 1.
- **P2-9 (Tone):** Removed "Book-clean", "It is real!", "zero hidden factor-of-2 losses", "COMPLETELY SOLVED", and exclamation marks in formal statements; qualified novelty claims with "to our knowledge".

---

## `verify.py` Overhaul (Referee Section 5 Audit)

Every gap identified in Section 5 of `REFEREE_FABLE.md` was fixed in `verify.py` (pure Python standard library, runs in ~2 s, exits with code `0`):
- **Previously untested items now genuinely tested:**
  - **Lemma 1** (Test 2a): 400 random multivariate discrete pairs on $\mathbb{R}^m$ ($m \in \{2, 3, 4\}$), including 150 singular/rank-deficient covariances via pure-Python Jacobi eigendecomposition (max ratio $= 1.0000000 \le 1$).
  - **Lemma 3** (Test 2c): 30 random averaged $(b_{j,\omega}, \Sigma_{j,\omega})$ ensembles, verifying explicit $L, R$ reconstruction, $\|R\|_{1\to 2} \le 1$, and certified dual $\gamma_F, \gamma_2$ lower bounds.
  - **Theorems 1, 2, 3, Parseval, & Lemma 4** (Test 3): brute-force finite-output mechanisms (with both Bayes-optimal and random decoders) on $\{0,1\}^2, \{0,1\}^3, \{0,1,2\}^2, \{0,\dots,4\}^2$ computing exact symmetric KL, Parseval bias$^2$, exact $\gamma_F / \gamma_2$ dual lower bounds, Binomial-embedding bounds, and smooth sine-squared prior bounds (stress-tested up to LB/actual $= 0.9991 \le 1$).
  - **Proposition 3** (Test 6): tested on non-smooth Laplace noise with strictly positive finite-$T$ lower bounds and coordinatewise 1D bounds.
  - **Corollary 1** (Test 4c): $\mu = T^{-a}$ sweep across $a \in \{0.25, 0.50, 0.75\}$ and $T \in \{10^{12}, 10^{96}\}$.
- **Tautological Test 4a replaced** (Test 5): independently computes $\gamma_F(H_T)$ from nuclear norm and evaluates $M_{\mathrm{GDP}}(x) = H_T g^*(x + Z)$ and $M_{\mathrm{zCDP}}(x) = H_T \mathrm{RR}_\rho(x)$ via both exact coordinatewise quadrature and 25,000-trial Monte Carlo simulations, plus checks $\mathrm{Var}(\mathcal{N}_{\mathbb{Z}}(0, \frac{1}{2\rho}))\cdot C_{\mathrm{zCDP}}^*(\rho) \to 2$.
- **Proposition 4 fixed** (Test 7): compares both $k = 19$ and binary Laplace trees against the **0.7019 nuclear-norm Gaussian LOWER bound** at their actual thresholds ($\delta = T^{-1.90}$ and $\delta = T^{-14.82}$).
- **Both P0 edge cases tested** (Tests 4a–4c): $(T=3, \rho=40)$ plain RR without debiasing, $(T=100, C=0.05)$ small-$C$, and $\mu = T^{-a}$ sweep.
- **Propositions 5.2 & 6 strengthened** (Test 8): verifies the repaired GREM Jensen inequality on every individual hull segment, and tests Proposition 6 on non-Gaussian (Laplace and Logistic) noise in addition to Gaussian.


---

## Round-2 Polish Summary (Response to `REFEREE_FABLE_R2.md`)

All 5 required fixes (**R2-P0-1**, **R2-P1-1** through **R2-P1-4**), all 5 recommended P2 fixes (**R2-P2-1** through **R2-P2-5**), and all `verify.py` audit items from `REFEREE_FABLE_R2.md` have been applied. Neither `REFEREE_FABLE.md` nor `REFEREE_FABLE_R2.md` was modified.

### Required Fixes (P0 / P1)

- **R2-P0-1 (Proposition 2(3) — $\ln\ln(\mu T)$ uniform second-order term):**
  - Replaced $\ln\ln T$ with $\ln\ln(\mu T)$ in Proposition 2(3) and its proof (`SOLUTION.md` lines 357–361, 376), the Executive Summary table (`SOLUTION.md` line 16), Verdict item 2 (`SOLUTION.md` line 26), and Section 1 (`SOLUTION.md` lines 58, 61), for both $\mu$-GDP ($\mu \to 0, \mu T \to \infty, \mu^4\ln T = O(1)$) and $\rho$-zCDP ($\rho \to 0, \sqrt{2\rho}\,T \to \infty, \rho\ln T = O(1)$). Noted explicitly that $\ln\ln(\mu T) = \ln\ln T + O(1)$ when $\ln(\mu T) = \Theta(\ln T)$, while the $\ln\ln(\mu T)$ form holds uniformly when $\ln(\mu T) = o(\ln T)$ (e.g., $\mu T = (\ln T)^2$).
- **R2-P1-1 (Proposition 2(1) — $\mu \le \sqrt{\ln(\mu T)}$ hypothesis):**
  - Added the required side condition $\mu \le \sqrt{\ln(\mu T)}$ (noting $\mu \le 1$ suffices whenever $\mu T \ge e$) in Proposition 2(1) (`SOLUTION.md` line 351), its proof (`SOLUTION.md` lines 366–370), Corollary 1's proof (`SOLUTION.md` line 329), and the Proposition 2 Remark (`SOLUTION.md` line 363), ensuring $b = \lfloor \sqrt{\ln(\mu T)}/\mu \rfloor \in \{1, \dots, T\}$ without clipping and giving a uniform absolute $O(1)$ constant.
- **R2-P1-2 (Closed average-RMSE second-order separation via Lemma 4):**
  - Generalized **Lemma 4(2)–(3)** to arbitrary targets $g: \{0, \dots, N\}^m \to \mathbb{R}^d$ with $w$-averaged discrete derivative matrix $A_g$ (`SOLUTION.md` lines 262–288).
  - Replaced the padded-block Theorem 2B(2) with the sharper **unpadded average-RMSE block lower bound** $\sup_{x \in \{0,1\}^T}\mathrm{RMSE}(M; x) \ge \sqrt{\frac{mb}{T}}\frac{\bar{\sigma}_m - \frac{b-1}{2b}}{\sqrt{C + I_b}} > \sqrt{1 - \frac{b}{T}}\frac{\frac{1}{m}\|P_m\|_* - \frac{1}{2}}{\sqrt{C + 4\pi^2/b^2}}$ using $A^{(q)} = P_m - (1 - c_q)I_m$, $\bar{\sigma}_m \ge 1$, symmetry $w(b-1-s) = w(s)$, and Jensen on $u \mapsto u^2$ (`SOLUTION.md` lines 289–309).
  - Simplified Corollary 1(2)'s lower-bound proof using the new Theorem 2B(2) (`SOLUTION.md` lines 331–335).
  - Upgraded **Proposition 2(2)–(3)**, the Executive Summary table (`SOLUTION.md` line 16), Verdict item 2 (`SOLUTION.md` line 26), and Section 5 (`SOLUTION.md` lines 340–376) to state the **exact** $\frac{1}{\mu}(\frac{1}{2\pi}\ln\ln(\mu T) + \frac{1}{\pi}\ln\frac{1}{\mu} + O(1))$ second-order separation for **both average RMSE and MaxRMSE**; deleted the now-closed average-RMSE open problem from the Proposition 2 Remark and Section 9 (`SOLUTION.md` lines 363, 492–496).
- **R2-P1-3 (`arXiv:2509.14334` — restore `+ o(1)` on `0.748` and `0.846`):**
  - Restored `+ o(1)` to `0.748` and `0.846` in every occurrence: Executive Summary table (`SOLUTION.md` lines 14–15), Section 1 item 20 (`SOLUTION.md` line 53), Proposition 1(4) (`SOLUTION.md` line 98), the $M_{\mathrm{NSR}}$ display (`SOLUTION.md` line 113), Corollary 1 proof (`SOLUTION.md` line 330), and Proposition 2(1) proof (`SOLUTION.md` line 368, using the uniform finite-$m$ constant $C_0 \le 1.07$ via $P_m^{1/2}$).
- **R2-P1-4 (Section 8.3 — $\ell_\infty$ lower bound & attribution):**
  - Corrected Section 8.3 (`SOLUTION.md` lines 483–489): credited Bairaktari–Dahl–Larsen (`2607.00876`, Theorem 1) accurately with $\Omega((\ln T)^{3/2}/\max\{\varepsilon, \delta\})$ (no $\sqrt{\ln(1/\delta)}$ factor), credited Harrison–Leeman (`2609.17650` v3, Theorem 1) specifically with $\Omega(\frac{1}{\varepsilon}\sqrt{1 + \min\{\ln(\varepsilon/\delta), \ln(T\varepsilon)\}}\,(\ln(T\varepsilon))^{3/2})$ for $0 < \delta \le \varepsilon/2$ (saturating at pure-DP $\Omega(\frac{1}{\varepsilon}(\ln T)^2)$ once $\delta \lesssim 1/T$), and noted the $\Omega(\frac{1}{\mu}(\ln T)^{3/2})$ $\mu$-GDP / $\rho$-zCDP consequence.

### Recommended P2 Fixes

- **R2-P2-1 (Theorem 4 / Theorem 3 sharpness wording + $\mu$-GDP rounded Gaussian on $\mathbb{Z}^T$):** Corrected the Summary table (`SOLUTION.md` line 17), Verdict item 3 (`SOLUTION.md` line 27), and Theorem 4 Significance (`SOLUTION.md` lines 396–398) to state that Theorem 4 parts 1–2 establish sharpness of **Theorem 1** (not Theorem 3) on $\{0,1\}^T$ for $A = H_T$, and added the $\mu$-GDP rounded Gaussian construction $H_T\,\mathrm{round}(x + \mathcal{N}(0, \mu^{-2}I_T))$ on $\mathbb{Z}^T$ with $\mathrm{Var}\cdot C_{\mathrm{GDP}}^*(\mu) \to 8/\pi \approx 2.546$.
- **R2-P2-2 (Sharper `1.052 ln T` crossover & `14.818` binary tree constant):** Incorporated Arkhipov–Kalinin (`arXiv:2607.08963`, Theorem 1.1: $0.0710(\log_2 T)^3/\varepsilon^2 \approx 0.2132(\ln T)^3/\varepsilon^2$) into the Summary table (`SOLUTION.md` line 18), Verdict item 4 (`SOLUTION.md` line 28), Section 1 item 22 (`SOLUTION.md` line 55), and Proposition 4 (`SOLUTION.md` lines 423–440), moving the pure-DP vs. Gaussian lower-bound crossover to $\ln(1/\delta) > 1.052\ln T$, and fixed `14.819` $\to$ `14.818`.
- **R2-P2-3 (Cai–Li GDP coverage):** Added that Section 6.1 of Cai–Li (`arXiv:2609.16895`) transfers its efficiency theory to $\mu$-GDP (`SOLUTION.md` line 58).
- **R2-P2-4 (Theorem 3 box threshold):** Tightened Theorem 3's box threshold for $P_T$ from $N \ge \frac{4\ln T}{C(\text{priv})}$ to $N \ge 2\pi\sqrt{\frac{\ln T}{C(\text{priv})}}$ via Lemma 4(3) (`SOLUTION.md` lines 252, 274).
- **R2-P2-5 & stray exclamation mark:** Added the `- O(1/b)` ceiling term in Proposition 2(2)'s proof (`SOLUTION.md` line 373), changed `MSE(M) =` to `MSE(M) \ge` in Proposition 3's proof (`SOLUTION.md` line 417), and removed the stray `!` in Lemma 4's proof (`SOLUTION.md` line 284).

### `verify.py` Audit Fixes (Exit Code `0`)

- **NSR finite-$T$ `+ o(1)` check** (`verify.py` lines 314–341): computes exact normalized square-root norms at $T \in \{2, 16, 64\}$ verifying they exceed `0.748` / `0.846` (confirming `+ o(1)` is essential), and replaces finite-$T$ `0.748` / `0.846` upper bounds in Tests 4c, 4d, and 7 with the valid finite-$T$ $P_T^{1/2}$ upper bound.
- **Closed average-RMSE Theorem 2B(2) tests** (`verify.py` lines 736–804, 864–914): adds brute-force finite-output verification of the unpadded Theorem 2B(2) bound on $\{0, 1\}^4$ ($b=2, m=2$; max LB/actual $= 0.6179 \le 1.0$) and verifies bounded $O(1)$ average-RMSE gaps across $T = 10^6, 10^{100}, 10^{10000}$ at $\mu = 0.1$ and across $\mu = T^{-a}$.
- **Missing Proposition 2 regimes** (`verify.py` lines 916–972): Test 4e probes $\mu T = (\ln T)^2$ for $\ln T \in \{10^2, 10^8, 10^{64}, 10^{256}\}$ (confirming the old $\ln\ln T$ claim fails by $> 90$ while corrected $\ln\ln(\mu T)$ has $O(1)$ gap for both RMSE and MaxRMSE); Test 4f probes large-$\mu$ clipping failures at $(10, 20), (10, 100), (1000, 1000)$ vs. uniform $O(1)$ excess ($\le 1.412$) throughout $\mu T \ge e, \mu \le \sqrt{\ln(\mu T)}$.
- **Rounded Gaussian on $\mathbb{Z}^T$** (`verify.py` lines 1084–1106): verifies $\mathrm{Var}(\mathrm{round}(\mathcal{N}(0, \mu^{-2})))\cdot C_{\mathrm{GDP}}^*(\mu) \to 8/\pi \approx 2.5465$ at $\mu \in \{4, 6, 8, 24\}$.
- **Genuine discrete noise in Test 6** (`verify.py` lines 1197–1232): adds discrete dyadic Laplace noise on $2^{-12}\mathbb{Z}$ ($T = 7$) alongside continuous Laplace ($T = 4000$) so the docstring matches coverage exactly.
- **Fixed Test 7** (`verify.py` lines 1222–1328): computes exact balanced base-19 height-5 RMSE at $T = 2^{20}$ (`67.75`) via fast digit DP (cross-checked against brute force), honestly asserts `67.75 > 63.74` at $\delta = T^{-1.90}$ and `67.75 < 69.85` at $\delta = T^{-2.20}$, verifies exact integer-height $T = 19^{40}$ (with root, sensitivity $41$) at $\delta = T^{-2.00}$, and tests the `1.052 ln T` Arkhipov–Kalinin asymptotic crossover at $T = 2^{60}, \delta = T^{-1.15}$ (explicitly labeled asymptotic), plus fixes `14.819` $\to$ `14.818` in the docstring (`verify.py` lines 8–33).
