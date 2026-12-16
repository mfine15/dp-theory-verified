# Revision Notes & Point-by-Point Response to Referee Report

We thank the referee for a remarkably thorough, sharp, and constructive report ([REFEREE_FABLE.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-06/REFEREE_FABLE.md)). Every flaw, gap, missing citation, and verification issue raised in the report has been addressed in the revised [SOLUTION.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-06/SOLUTION.md) and [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-06/verify.py). Below is a point-by-point summary.

---

## Headline & Scope Framing (Path to Acceptance #6; §5)

- **Change:** Replaced the verdict `PROVED (Major Partial / Tighter Bound)` with `PROVED (Polylogarithmic Improvement via a Simpler Private Algorithm)`.
- **Framing & zCDP discussion:** The Executive Summary and Comparison Highlights now state explicitly that Algorithm 1 matches the $d^2\sqrt{\log(1/\rho_0)}$ ($d^{2.5}\sqrt{\log d}$ on $\{0,1\}^d$) dimension/margin rate of Ene–Nguyen–Nguyen–Vladu (APPROX 2025), and that the sample-complexity improvement over them is **polylogarithmic only**, achieved via a simpler one-shot private second-moment release that avoids propose-test-release (PTR). We also explicitly note the referee's observation that a large share of the $\log(1/\delta)$ improvement likely arises from zCDP accounting, and that whether Ene et al.'s algorithm admits a similar zCDP re-accounting is nontrivial due to its PTR step (which our algorithm eliminates via unconditional global-sensitivity releases and eigenvalue clipping).

---

## Major Corrections (M1–M7)

### M1 — Runtime Exponent ($d^{7.5}$, not $d^{6.5}$) and Exact Factor Audit
- **Fixed in:** Executive Summary, Part (B) Comparison Table, Theorem 2.2, and the Runtime & Bit Complexity proof paragraph.
- **Exact derivation now given:** $R = O(d^2 \log d)$, $K = O(d^2 / \alpha^2)$, giving $O(R K n d) = O\!\left(\frac{d^5 \log d}{\alpha^2}\cdot n\right)$ arithmetic operations. Substituting $n = O\!\left(\frac{d^{2.5}\sqrt{\log d}\sqrt{\log(1/\delta)}}{\alpha\varepsilon}\right)$ (in the private-dominated regime) yields
  $$O\!\left(\frac{d^{7.5}\log^{1.5} d\sqrt{\log(1/\delta)}}{\alpha^3 \varepsilon}\right) = \tilde{O}\!\left(\frac{d^{7.5}\sqrt{\log(1/\delta)}}{\alpha^3 \varepsilon}\right)$$
  arithmetic operations (corrected from the erroneous $d^{6.5}$).
- **Bit operations also verified explicitly:** Preconditioning $B_r^\top a_i$ takes $O(R n d^2 P) = \tilde{O}\!\left(\frac{d^{8.5}\sqrt{\log(1/\delta)}}{\alpha\varepsilon}\right)$ bit operations while inner OGD takes $\tilde{O}\!\left(\frac{d^{7.5}\sqrt{\log(1/\delta)}}{\alpha^3\varepsilon}\right)$ bit operations, for a total of $\tilde{O}\!\left(\frac{d^{7.5}\sqrt{\log(1/\delta)}}{\alpha^3\varepsilon} + \frac{d^{8.5}\sqrt{\log(1/\delta)}}{\alpha\varepsilon}\right)$ bit operations.
- **Verified in `verify.py` (Test 6, Part A):** Numerically confirms `ops / (d^7.5 (ln d)^1.5)` stabilizes to a constant while `ops / (d^6.5 (ln d)^1.5)` diverges linearly with $d$.

### M2 — Missing $d\log(1/\alpha)/\alpha$ Term in Simplified Sample Complexity
- **Fixed in:** Executive Summary, Part (B) Comparison Table, and Theorem 2.2.
- The $\beta \ge e^{-d}$ simplification now explicitly retains the additive VC term:
  $$n = O\!\left(\frac{d^{2.5}\sqrt{\log d}\sqrt{\log(1/\delta)}}{\alpha\varepsilon} + \frac{d\log(1/\alpha)}{\alpha}\right),$$
  and explicitly states the hypothesis $\log(1/\alpha) = O\!\left(\frac{d^{1.5}\sqrt{\log d\,\log(1/\delta)}}{\varepsilon}\right)$ under which the second term is absorbed into the first.

### M3 — Rigorous Proof of Low-Precision Inner Loop (New Lemma 4)
- **Added:** **Lemma 4 (Hybrid Finite-Precision Inner-Loop Analysis)** in `SOLUTION.md`, proving rigorously that maintaining $B_r$ in $P = 10R + 100D$ fixed-point bits while running the entire inner loop in $p_{\mathrm{in}} = O(\log(D/\alpha) + \log\log n)$-bit IEEE-style floating-point arithmetic (with pairwise summation) preserves halting accuracy $\widehat{\mathrm{err}}_S(w_{\mathrm{out}}) < \alpha/4$ and per-round cone volume growth $> 2.31 > 2.3$.
- All three sources of inner-loop rounding error identified by the referee are bounded explicitly:
  - **(a) Rounding $\tilde{a}_i^{\mathrm{ex}} \to \hat{a}_i$:** Proves $\langle u^*, \hat{a}_i\rangle^2 \le \langle u^*, \hat{a}_i\rangle + 2\epsilon_a$ for every $u^* \in K_r \cap \mathbb{S}^{D-1}$ (handling negative inner products in $(-\epsilon_a, 0)$ cleanly), $\mathrm{tr}(\hat{M}) \ge 1 - 2\epsilon_a$, and the perturbed halting sandwich $\widehat{\mathrm{err}}_S(B_r\hat{\bar{u}}) \le \hat{C}(\hat{\bar{u}})/(1 - \epsilon_a/\gamma) \le \frac{8}{7}\hat{C}(\hat{\bar{u}})$.
  - **(b) Inexact OGD & dual statistics:** Bounds discontinuous indicator rounding ($\epsilon_{\mathrm{dot}} = 2D\mathbf{u}$), pairwise gradient summation error, update/projection error ($\frac{2}{\eta}\|\delta_{\mathrm{upd}}^{(s)}\|_2$), and evaluation errors in $\hat{C}, \hat{Z}, \hat{S}_M$; the spectral error budget uses the $\frac{1}{384D}$ slack of $\tau = \frac{1}{64D}$ ($\frac{1}{128} + \frac{1}{192} + \frac{1}{512} = \frac{23}{1536} < \frac{1}{64}$), while Theorem 2 tightens $\mathcal{E}_2, \mathcal{E}_3$ from $\xi/4$ to $\xi/6$ (and $|\nu_L| \le \alpha_{\mathrm{emp}}/16$) to supply explicit finite-precision headroom.
  - **(c) Inexact eigendecomposition ($\hat{L}_r^{-1}$):** Uses backward stability of symmetric eigensolvers plus an elementary 2-line Frobenius-norm Lipschitz bound $\|f(A)-f(B)\|_F \le 4\|A-B\|_F$ for $f(\lambda) = (1 + 8\,\mathrm{clip}_{[0,2]}(\lambda))^{-1/2}$ to prove $\hat{L}_r^{-1} = L_r^{-1}(I_D + \Delta_{\mathrm{eig}})$ with $\|\Delta_{\mathrm{eig}}\|_{\mathrm{op}} \le \frac{1}{1000D}$ and unconditional conditioning $\sigma_{\min}(\hat{L}_r^{-1}) \ge 1/5$, $\sigma_{\max}(\hat{L}_r^{-1}) \le 2$.
- **Tested in `verify.py` (Test 0):** Directly tests a `float32` (24-bit mantissa) inner loop alongside exact 3D cone volume ratios, confirming exact volume ratio $\ge 4.838 > 2.3$ in every round and $0.00\%$ error on halt.

### M4 — Privacy in the Bit Model
- **Fixed in:** Preliminaries, **Theorem 1**, and new **Remark 1 (Exact Finite-Precision / Bit-Model Privacy via Discrete Gaussians)**.
- Theorem 1 now explicitly states the real-arithmetic RAM assumption with exact continuous Gaussian noise.
- Remark 1 specifies the exact bit-model implementation avoiding floating-point privacy leakage (Mironov 2012): per-example rounding onto a $\Delta_{\mathrm{grid}} = 2^{-p_{\mathrm{in}}}$ fixed-point grid, exact integer accumulation over $i \in [n]$ (preserving exact sensitivities on $\mathbb{Z}$ with zero associativity drift), and **Discrete Gaussian** noise $\frac{\Delta_{\mathrm{grid}}}{n}\cdot\mathcal{N}_{\mathbb{Z}}(0, (n\sigma/\Delta_{\mathrm{grid}})^2)$ on the exact average grid $\frac{\Delta_{\mathrm{grid}}}{n}\mathbb{Z}$ (Canonne–Kamath–Steinke, NeurIPS 2020), which achieves the exact same $\rho$-zCDP and subgaussian tail bounds.

### M5 — True Polylog Improvement Factor Over Ene–Nguyen–Nguyen–Vladu (APPROX 2025)
- **Fixed in:** Executive Summary and Comparison Highlights below the Part (B) table.
- Replaced the erroneous product `log^{1.5}(1/δ)·log²(d/β)` with the true ratio (for $\beta \ge e^{-d}$):
  $$\frac{\log^2(d/(\delta\beta))}{\sqrt{\log(1/\delta)}} \;\ge\; \log^{1.5}(1/\delta)$$
  (and also stated the general-$\beta$ ratio).

### M6 — Inefficient Information-Theoretic Baseline on $\{0,1\}^d$
- **Fixed in:** Part (B) Comparison Table, Comparison Highlights, and Audit §5.
- Added the **Exponential Mechanism on $\{0,1\}^d$** ($|\mathcal{H}_d| \le 2^{d^2}$), which achieves $O((d^2 + \log(1/\beta))/(\alpha\varepsilon))$ **pure $\varepsilon$-DP** samples (plus the VC term). Removed the misleading claim that our bound matches the inefficient baseline on $\{0,1\}^d$; we now state honestly that our polynomial-time bound sits roughly $\sqrt{d\log d}\sqrt{\log(1/\delta)}$ **above** this simple inefficient baseline on $\{0,1\}^d$ (while matching the $d^{2.5}$ dimension exponent of general-grid inefficient learners such as KMST 2020 and Karni–Tsfadia 2026).

### M7 — Missing Prior Art
- **Multi-rank rescaling credited:** Explicitly credited **Dadush, Végh, & Zambelli (Math. of OR 2020, arXiv:1611.06427, Algorithm 3 & Lemma 3.7)** in the Executive Summary and Lemma 3 for multi-rank second-moment rescaling, the $\det(I+X) \ge 1 + \mathrm{tr}(X)$ determinant bound, and the $O(1/D)$ certificate (with explicit rank-1 comparators Dunagan–Vempala 2008 / Peña–Soheili 2016). Innovation 2 is now framed accurately as a PTR-free **privatization** of their multi-rank rescaling.
- **SQ folklore credited:** Reworded the Executive Summary, added a row to the Part (B) table, and added Item 6 to "Why Prior Standard Methods Fail (and Limitations of Prior Poly-Time Routes)" crediting the **Dunagan–Vempala (STOC 2004 / Math. Prog. 2008) + SQ DP (Blum–Dwork–McSherry–Nissim, PODS 2005)** folklore route (as recorded in Kaplan et al., STOC 2025, App. B, and Ene et al., APPROX 2025) for qualitative weakly polynomial-time learnability.

---

## Minor Points & Proof Polish (m1–m3, Soundness Table, §5 Literature)

- **m1 (Part A):** Corrected **Bun, Cohen, & Desai (ALT 2024, Thm. 7.5)** to state its actual assumptions (functional encryption, a nondeterministic-circuit lower bound, and perfectly sound NIZKs — informally roughly $\mathrm{iO}$-strength) rather than literally "$\mathrm{iO} + \mathrm{OWF}$". Replaced the unproved $\tilde{O}(\log^* d)$ isomorphism claim for **Bun & Zhandry (TCC 2016)** with the direct $\log|\mathcal{C}| = \mathrm{poly}(d) \implies \mathrm{poly}(d)$ DP sample complexity argument.
- **m2 & 2026 literature:** Added **Nissim et al. (arXiv:2504.19001, $\tilde{O}(d^{5.5}\log^*|X|)$)** and **Karni & Tsfadia (arXiv:2610.05102, $\tilde{O}(d^{2.5}\log^* L)$)** to the Part (B) table, and cited **Dharangutte & Sanyal (arXiv:2610.41980, $\Omega(d\log^* N)$ on $[N]^d$)** when discussing the remaining gap.
- **m3 (Neighboring dataset convention):** Explicitly noted that Algorithm 1 uses replacement DP while Ene et al. (2025) use add/remove DP (a constant factor $\le 2$ difference).
- **Theorem 1 presentation (§2.1):** Explicitly stated that the full iterate sequence $u^{(1)},\dots,u^{(K)}$ is treated as part of the public released transcript while $\bar{q}_i$ is never released.
- **Lemma 2 constant (Soundness Table):** Tightened $\|u^{(1)} - u\|_2^2 = \|u\|_2^2 \le 1$ (instead of $4$), improving the telescoping term from $\frac{2}{\eta K}$ to $\frac{1}{2\eta K}$ and reducing $K$ from $\lceil 64/\xi^2 \rceil$ to $\lceil 16/\xi^2 \rceil$. Also removed the hidden $KD \ge 4\ln(1/\beta_0)$ condition in Theorem 2's $\mathcal{E}_1$ Laurent–Massart step.

---

## Audit of `verify.py` (§4, Points 1–6)

Every issue raised in §4 of `REFEREE_FABLE.md` has been addressed in [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-06/verify.py):
1. **Theorem 2 parameters reported beside empirical parameters:** Added `theorem2_required_params()` computing exact worst-case $(n_{\mathrm{thm}}, R_{\mathrm{thm}}, K_{\mathrm{thm}}, P_{\mathrm{thm}})$ and printing them next to every empirical run; relabeled Tests 1–4 honestly as **empirical illustrations with practical/smaller parameters** (and documented the adaptive practical step size vs. Theorem 2's $\eta = \xi/8$).
2. **Non-vacuous proof-regime verification (new Test 0):** Added Test 0 in $D=3$ ($d=2$) where **every** non-halting round satisfies $L_\gamma(\bar{u}) - \mathcal{R}_{\mathrm{OGD}} > 0$, $\gamma Z - \|p\|_2 > 0$, cone-wide $\sup_{u^*\in K_r \cap \mathbb{S}^2} u^{*\top} M u^* < \frac{1}{32D}$, $\|\tilde{M} - M\|_{\mathrm{op}} < \tau$, $\det(L_r) \ge 3.0$, and the **exact 3D Lebesgue cone volume ratio** (computed via Girard's spherical polygon area formula) exceeds $2.336$ (specifically $\ge 4.838$ across all 6 non-halting rounds, followed by a clean $0.00\%$-error halt), tested in both `float64` and `float32` (24-bit) inner loops.
3. **Honest labeling in Tests 1–3:** Explicitly distinguish `Lemma2_ineq=True` from `nonvacuous: 0/k` when heuristic budgets are outside the asymptotic proof regime, and renamed `vol_ratio_lb` to `single_dir_ratio_wstar` (`w*-dir proxy`), explicitly noting it is NOT a cone-wide volume lower bound.
4. **Test 4 docstring & labeling fixed:** Rewrote the docstring and printouts to accurately describe Test 4 as a **support-level simulation** ($169$ support points, noise calibrated to $n_{\mathrm{sim}} = 5\times 10^6$, $P = 512$ bits vs. $P_{\mathrm{thm}} = 209{,}410$ bits, $R_{\max} = 900$ vs. $R_{\mathrm{thm}} = 20{,}091$, exact error $0.59\%$), removing all contradictory claims ("256-bit", "zero error", "$n = 10^6$").
5. **Test 5 relabeled & strengthened:** Relabeled honestly as a **Global Sensitivity, Coupled-Transcript, & Budget Accounting Audit** (a consistency check of Theorem 1's premises, not an empirical proof of DP) and added a coupled-transcript run verifying $\max_{j \neq i^*} |\bar{q}_j - \bar{q}'_j| = 0.0$ identically across all 5 non-realizable neighboring dataset families.
6. **Scaling check added (new Test 6):** Verifies exact Theorem 2 asymptotic exponents (`n_thm ~ d^2.5 sqrt(ln d)` and `R*K*n_thm*D ~ d^7.5 (ln d)^1.5`, refuting `d^6.5`) across $d \in \{10, 40, 160, 640, 2560\}$, plus an empirical practical scaling sweep across $d \in \{4, 6, 8, 10, 12\}$ on Fibonacci-cascade $\{0,1\}^d$ halfspaces.
