# Revision Notes & Point-by-Point Response to Referee Report

We thank the referee for the exceptionally thorough audit in [`REFEREE_FABLE.md`](./REFEREE_FABLE.md). All four mandatory corrections (**M1–M4**), all seven minor corrections (**m1–m7**), the Theorem 1 $s = 1$ SDP conditioning note, and every numerical verification point on [`verify.py`](./verify.py) have been resolved in [`SOLUTION.md`](./SOLUTION.md) and [`verify.py`](./verify.py).

---

## Mandatory Corrections (M1–M4)

### M1. Theorem 3(a): $(\varepsilon, \delta)$-DP Score-Attack Truncation, Range of $\alpha$, Missing Tail, $\theta > 1$, and Risk Conversion
- **Truncation level $T$:** Removed the erroneous $\alpha$ factor and set $T := 2\sqrt{2}\frac{\theta}{\sqrt{1+\theta}}\log(1/\delta)$ in the proof of Theorem 3(a) (`SOLUTION.md`, Section 5). Using the deterministic bound $\|w\|_2 \le \sqrt{2}$ and AM-GM ($|Y_1 Y_2| \le \frac{1}{2}(Y_1^2 + Y_2^2) \sim \frac{1}{2}\chi_2^2$), we obtain $\Pr[|A'_i| > T \mid u, X] \le \delta^2$ unconditionally. Under the stated hypothesis $\delta \le c_0 \frac{\varepsilon^2\alpha^2}{s\log^2(s/(\varepsilon\alpha))}$, both $2\delta T$ and the Cauchy–Schwarz tail $\sqrt{10}\frac{\theta}{\sqrt{1+\theta}}\sqrt{s\delta}$ are $O(\varepsilon\frac{\theta\alpha}{\sqrt{1+\theta}})$, leaving the stated lower bound unchanged.
- **Missing tail term:** Explicitly included $\mathbb{E}[|A'_i|\mathbf{1}_{|A'_i|>T}]$ in the DP truncation inequality $\mathbb{E}[A_i] \le (e^\varepsilon - 1)\mathbb{E}[|A'_i|] + 2\delta T + \mathbb{E}[|A'_i|\mathbf{1}_{|A'_i|>T}] + \mathbb{E}[|A_i|\mathbf{1}_{|A_i|>T}]$ and bounded it by $2\sqrt{2}\frac{\theta\alpha}{\sqrt{1+\theta}}\delta$.
- **Valid $\mathbb{E}[A_i^2]$ bound for all $\theta > 0$ (including $\theta > 1$):** Projected $X_{i, S \cup \{1\}}$ onto $V_\perp := \mathrm{span}\{e_1, \dots, e_s\} \cap v(u)^\perp$ (valid since $w \in V_\perp$). Because $\langle X_i, v\rangle \sim N(0, 1+\theta)$ and $\|P_{V_\perp} X_i\|_2^2 \sim \chi_{s-1}^2$ are independent given $u$, this gives the exact bound $\mathbb{E}[A_i^2] \le \frac{2\theta^2(s-1)}{1+\theta} < \frac{2\theta^2 s}{1+\theta}$ for all $\theta > 0$.
- **Range of $\alpha$:** Restricted Theorem 3(a) to $\alpha \in (0, \alpha_0]$ with $\alpha_0 := \frac{1}{16\pi}$, matching $8\pi\alpha \le 1/2$.
- **Risk-notion conversion:** Added an explicit note after Theorem 3(a) converting Theorem 2's high-probability guarantee ($\Pr[\sin\angle > \alpha/\sqrt{2}] \le \beta = \alpha^2/2$) to $\mathbb{E}[\sin^2\angle] \le \alpha^2$ (since $\sin^2\angle \in [0, 1]$) at the cost of only a $\log(1/\alpha)$ factor.
- **Verification:** Added Test **3b** ($\theta = 10.0$) and Test **3e** in `verify.py` reproducing the referee's adversarial counterexample: old $T$ fails with tail ratio `9.24–16.19`, whereas the repaired $T$ achieves total tail ratio `<= 0.0075`.

### M2. Corollary 2.2: Corrected Citation and Self-Contained Polynomial-in-$1/\theta$ Replacement Proof
- **Citation fix:** Corrected the author list to **Liu, Kong, Jain, and Oh (NeurIPS 2022, `arXiv:2205.13709`)** `[LKJO22]` and explicitly noted why [LKJO22, Theorem 5.1] (which carries an additive $e^{\Theta(1/\theta^2)}$ term, or $d/(\theta^2\varepsilon)$ in its exponential-free remark) does not yield $\tilde{O}(d/\theta^2 + d/(\theta\varepsilon))$ uniformly over $\theta \in (0, 1]$.
- **Self-contained replacement proof:** Replaced the warm start with our own **Dense Identity-Subtracted Private Power Iteration** (`DenseWarmStart`) in Section 4 (Corollary 2.2): random initialization $w_0 \sim \mathrm{Unif}(\mathbb{S}^{d-1})$ ($\gamma_0 = \Omega(\beta_0/\sqrt{d})$), $R = O(\log(d/\beta_0))$ rounds on disjoint batches with radial row clipping $R_{\text{row}}$ and scalar clipping $B_{\text{sc}}$, Gaussian perturbation at $\rho = \frac{\varepsilon^2}{8\log(1/\delta)}$-zCDP ($\implies (\varepsilon,\delta)$-DP by adaptive parallel composition), followed by 2-way pure-DP Report-Noisy-Max selection between the sparse and dense warm starts and GSPPM's Final Refinement round. This establishes Corollary 2.2 uniformly over all $\theta \in (0, 1]$ at constant failure probability $\beta_0 \in (0, 1/3)$ (with a remark noting that smaller $\beta$ requires a separate boosting step).
- **Verification:** Added Test **2e** in `verify.py` across $d \in \{250, 1000, 4000\}$ and $\theta \in \{1.0, 0.1\}$: $n^*\theta\varepsilon/d$ stays in `[6499, 7645]` uniformly down to $\theta = 0.1$.

### M3. Open Window for $\sqrt{d} < s \le d$ (Table 1 and Frontier A)
- Corrected the open window from the erroneous $\frac{d}{s^2} \ll \frac{\varepsilon}{\theta} \ll \frac{s}{d}$ to the exact regime **$\frac{1}{s} \ll \frac{\varepsilon}{\theta} \ll 1$** for every $\sqrt{d} \ll s \ll d$, in both Table 1 and Section 6 (Frontier A).
- Included the exact two-branch gap formula ($\min(s^2/d, s\varepsilon/\theta)$ for $1/s \ll \varepsilon/\theta \le d/s^2$; $\min(\theta/\varepsilon, d/s)$ for $d/s^2 \le \varepsilon/\theta \ll 1$) and both concrete instances: $(s=d^{0.6}, \theta=1, \varepsilon=d^{-0.4})$ (gap $\Theta(d^{0.2})$) and $(s=d^{2/3}, \theta=1, \varepsilon=d^{-1/3})$ (gap $\Theta(d^{1/3})$).
- **Verification:** Added Test **4a–c** in `verify.py` verifying the exact open window across $s = d^a, a \in [0.55, 0.90]$.

### M4. Prior-Work Attribution
- **Kumar, Pandey, Sarkar, and Tian (COLT 2026, `arXiv:2606.21951`) `[KPST26]`:**
  - Added `[KPST26, Thm. 3]`'s specialized polynomial-time upper bound $\tilde{O}(s^4/(\theta^2\alpha^2\varepsilon^3))$ to the "Poly-Time Before" column of Table 1 and discussed it in the Executive Summary and Section 1 ("Prior Work and Attribution").
  - Compared `[KPST26, Thm. 7]`'s exponential-time bound $\tilde{O}(s^2/(\theta\alpha^2\varepsilon))$ with our Theorem 3(b).
  - Credited `[KPST26, Thm. 6]` for $\Omega(s/\varepsilon)$ at constant $(\theta, \alpha)$ via restriction to a known support, clarifying that Theorem 3(a) contributes the sharp $(\theta, \alpha, \varepsilon)$ dependence.
  - Corrected the last row of Table 1 ($k$-RCS PCA) to state **Pure $\varepsilon$-DP** (and approximate $(\varepsilon,\delta)$-DP only under a $\sqrt{d}$-sub-Gaussian parametrization).
- **Additional citations added** (in Section 1, relevant proofs, and a dedicated References section):
  - Cai–Wang–Zhang (`arXiv:2303.07152`) `[CWZ23]` (Score Attack technique in Theorem 3(a));
  - Cai–Xia–Zha (`arXiv:2401.03820`) `[CXZ24]` (optimal spiked DP PCA);
  - Ge–Wang–Wang–Liu (AISTATS 2018) `[GWWL18]` (earlier private sparse PCA);
  - Yuan–Zhang (JMLR 2013) `[YZ13]` and Kumar et al. (`arXiv:2603.02607`) `[Kum+26]` (truncated power iteration from diagonal/coordinate initializations).
- Explicitly labeled the naive $(\varepsilon,\delta)$-DP and pure-DP diagonal-thresholding / detection baselines as the **authors' own baselines**.

---

## Minor Corrections (m1–m7) & Theorem 1 Audit

- **m1 (Theorem 1 $\log(1/\theta) \to \log(e/\theta)$):** Replaced $\log(1/\theta)$ by $\log(e/\theta)$ throughout Theorem 1, the Executive Summary, Table 1, and Remark 1 (robustness $\eta = \Theta(\theta/\log(e/\theta))$), noting explicitly that $B = 4\log 32 > 0$ and $\log(e/\theta) = 1$ at $\theta = 1$ (checked in `verify.py` Test **1a**).
- **m2 (Table 1 detection row & pure-DP scope):** Added $\log(1/\beta)/\theta^2$ to the statistical column of Table 1 and restricted the "tight for any $\beta \in (0, 1/3)$" claim to **pure $\varepsilon$-DP**, adding Remark 2 noting that bounded/truncated noise on $T_{\text{SDP-trunc}}$ achieves $\log(\min(1/\beta, 1/\delta))/(\theta\varepsilon)$ under $(\varepsilon,\delta)$-DP.
- **m3 (Theorem 2 failure-probability bookkeeping):** Fixed the induction invariant to $1 - \frac{3\beta}{20} - \frac{2t\beta}{5(T+2)}$, matching Step 0 ($\le 3\beta/20$) and the four concentration events per round ($\le 4\beta/(10(T+2)) = 2\beta/(5(T+2))$), totaling $< 0.55\beta < \beta$. Also harmonized Algorithm 2's batch-size formula $m_t = \lfloor \frac{n}{2}(\frac{3}{8}\cdot 4^{-t} + \frac{1}{2T})\rfloor$ identically between `SOLUTION.md` and `verify.py`.
- **m4 (Constants):** Fixed Corollary 2.1's pure-DP peeling error from $4 B_t k_t \log(\cdot)/(m_t\varepsilon)$ to $\frac{8 B_t k_t \log(40(T+2)d/\beta)}{m_t\varepsilon}$, and fixed Theorem 3(a)'s pure-DP TV bound from $\frac{\theta}{\sqrt{2(1+\theta)}}\sin\angle$ to the exact Pinsker bound $\frac{\theta}{2\sqrt{1+\theta}}\sin\angle$ (verified to `1e-12` in Test **3e**).
- **m5 (Theorem 3(b) estimation proof):** Wrote out the complete, self-contained proof for $\theta \in (0, 1]$ using the normalized pairwise statistic $Z_{u,w}(X) = \frac{\langle u, X \rangle^2 - \langle w, X \rangle^2}{2\sin\angle(u, w)} = \langle a_{u,w}, X \rangle \langle b_{u,w}, X \rangle$ and minimum score $S(u; X) = \min_{w \in \mathcal{N} : \sin\angle(u,w) \ge \alpha/2} \widehat{\psi}_{u,w}(X)$ (verified end-to-end in Test **3f**).
- **m6 (Theorem 1 $H_0$ error terms & $s = 1$ SDP case):** Counted all four error terms explicitly (expectation, McDiarmid, Laplace, solver), each bounded by $\theta/10$ so their sum is $\le 0.4\theta < 0.5\theta$. Treated $s = 1$ explicitly as the exact $O(nd)$ diagonal maximum (since $\mathcal{K}_1$ has no full-dimensional interior in $\mathbb{S}^{d\times d}$), and verified $s = 1$ sensitivity in Test **1b**.
- **m7 (Wording):** Qualified thresholds as "tight up to polylogarithmic factors" and computational lower bounds as conditional on Planted Clique or against low-degree polynomial tests; stated the $\alpha$-dependence of the naive diagonal-peeling baselines in Table 1 and Corollary 2.1.

---

## Improvements to `verify.py`

All six verification critiques in `REFEREE_FABLE.md` were addressed in [`verify.py`](./verify.py) (run with `uv run --with numpy --with scipy python3 verify.py`, exit code `0`, zero warnings):
1. **Test 1b:** Replaced the unconverged first-order solver with Nesterov-smoothed FISTA + $\tau$-continuation (overflow-free via `scipy.special.expit` / `np.logaddexp`), tightening the sensitivity assertion tolerance to `1e-3` (< 0.8% of $B/n$) and explicitly testing the $s = 1$ exact LP case.
2. **Test 1c:** Now runs **exact Algorithm 1 as written** — including radial pre-clipping $R_0$, Laplace scale $1.2B/(n\varepsilon)$, and fixed theoretical threshold $1 + \theta/2$ (achieving `0/20` errors under $H_0$ and `0/20` under $H_1$ at $d=15, s=3, n=2500, \theta=0.8, \varepsilon=0.5$).
3. **Test 2c–d:** Now simulates **exact Algorithm 2's disjoint batch schedule** on multiple non-flat shapes (flat, $j^{-0.5}$, $j^{-1}$, geometric, two-level), verifies 0/10 invariant violations across all 5 shapes inside $s \le \sqrt{d}$ ($d=10^4, s=64$), and tests scaling strictly inside $s \le \sqrt{d}$ ($d=10^5, \sqrt{d}=316.2, s \in \{16, 64, 128, 256\}$) for both flat and power-law vectors while honestly documenting the finite-sample crossover in Section 6 (Audit 4).
4. **Test 3c:** Reports the degree-12 likelihood ratio norm accurately (crossing 1 near $n \approx 10^4$ for $s^2/\theta^2 = 3600$) without overclaiming a sharp jump at $n = 3600$.
5. **New Tests Added:** Test **2e** (`DenseWarmStart` for Corollary 2.2 down to $\theta = 0.1$), Test **3b** ($\theta = 10.0$ projected $\mathbb{E}[A_i^2]$ bound), Test **3e** (Theorem 3(a) M1 counterexample & repaired $T$ + exact TV constant), Test **3f** (Theorem 3(b) normalized pairwise tournament), and Test **4a–c** (M3 open window $1/s \ll \varepsilon/\theta \ll 1$).
