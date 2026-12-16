# Revision Notes: Batch-2 DP Open Problem #24 (Response to `REFEREE_FABLE.md`)

All **P0**, **P1**, and **P2** findings from `REFEREE_FABLE.md` have been resolved in `SOLUTION.md` and `verify.py` following the exact repair order recommended in Section 8 of the referee report. `REFEREE_FABLE.md` and all files outside `prob-24/` were left untouched.

---

## P0 Findings

### P0-1. Clipping radius `B` rescaled by 16 in both algorithms
- **Change (`SOLUTION.md` Sections 4 & 6; `verify.py` `alg1_params`, `alg2_params`):**
  - Algorithm 1: $B := 16\sqrt{2}\, C \sqrt{d}\,(4\sqrt{2}\, C / \alpha)^{\frac{1}{k-1}}$, ensuring $B > 16\sqrt{2}\,C\sqrt{d} > 22.6\sqrt{d}$ for all $k > 2, C \ge 1, \alpha \in (0, 1], d \ge 1$.
  - Algorithm 2: $B := 16\sqrt{d}\,(4/\alpha)^{\frac{1}{k-1}}$, ensuring $B > 16\sqrt{d}$ for all $k \ge 2, \alpha \in (0, 1], d \ge 1$.
- **Propagated constants:**
  - $U_N := 32\, C^{\frac{k}{k-1}} \alpha^{\frac{k-2}{k-1}}$ (gives $B^2 / U_N = 16(4\sqrt{2})^{\frac{2}{k-1}} C^{\frac{k}{k-1}} d / \alpha^{\frac{k}{k-1}} \ge 16$ and $U_N / B \le \sqrt{2}\,\alpha/\sqrt{d}$).
  - Huber bias drops to $\le \alpha/60$ (Theorem 1) and $\le \alpha/64$ (Theorem 2).
  - $\Pr[\|v_i\|_2 > 3B/16] < 1/8$ holds uniformly for all $k > 2$ (Theorem 1) and all $k \ge 2$ including $k = 2$ (Theorem 2).
- **Regression verified (`verify.py` Suite 3):** Rademacher $X = \mu \pm 1$ passes all 6 previously failing Algorithm 2 configs (`p_in = 1.0`, zero aborts, strict `err <= alpha`) and literal zero-override Algorithm 1 (`err = 0.0131 <= 0.1`).

### P0-2. Fixed $F_B$ matrix bounds, $n_{\mathrm{sm}} \le U_N$ for all $k > 2$, and shifted evaluation at $u_i = v_i - \hat{y}$
- **Change (`SOLUTION.md` Section 4, Part II.2; `verify.py` Suite 1):**
  - Corrected the matrix inequalities to the sharp bounds $F_B(u) \preceq 4\mathbf{1}_{\{\|u\|_2 > B/4\}} u u^\top$ and $F_B(u)^2 \preceq 4 B^2 \mathbf{1}_{\{\|u\|_2 > B/4\}} u u^\top$.
  - Replaced the unshifted $v_i$-only bounds with deterministic Loewner upper bounds at the actual shifted points $u_i = v_i - \hat{y}$ (for $\|\hat{y}\|_2 \le \alpha/4 \le B/64$):
    - $G_0(v_i - \hat{y}) \preceq \frac{5}{4}\widetilde{G}_0(v_i) + 5\hat{y}\hat{y}^\top$, yielding $\hat{q}_0 \le \frac{5}{4}(2.4) + \frac{5}{16} < 3.5 < 5$.
    - $F_B(v_i - \hat{y}) \preceq \frac{3}{2}\widetilde{F}_B(v_i) + 24\,\mathbf{1}_{\{\|v_i\|_2 > 3B/16\}}\,\hat{y}\hat{y}^\top$, where $\widetilde{F}_B(v) := \mathbf{1}_{\{\|v\|_2 > 3B/16\}} \min(4, B^2/\|v\|_2^2) v v^\top$.
  - With the rescaled $B$, the uncancelled $8^{k-2}$ factor disappears: $\|\mathbb{E}[\widetilde{F}_B(v_i)]\|_{\mathrm{op}} \le 8.04\,C^2 (\sqrt{1.005}/3)^{k-2} (\alpha/(4\sqrt{2}\,C))^{(k-2)/(k-1)} \le 0.26\,U_N$ for **all** $k > 2$ (verified numerically for $k \in [2.05, 20]$ in Suite 1), yielding $\hat{n}_{\mathrm{sm}} \le 0.575\,U_N < U_N$.

### P0-3. Restored all missing sample-complexity terms in Theorems 1 and 2
- **Theorem 2 (`SOLUTION.md` Section 2 & Section 6):**
  - Restored $\frac{\log(1/(\delta\beta))}{\varepsilon}$ (from PTR) and the cross-term $\frac{\sqrt{d\log(1/\beta)\log(1/\delta)}}{\alpha^{k/(k-1)}\varepsilon}$ (from Gaussian noise), and removed the inaccurate "dimension-free $\log(1/\beta)$" claim.
  - Noted explicitly that the large-$\varepsilon$ $\frac{1}{\sqrt{\varepsilon}}$ term is already dominated by the first two terms for $\delta \le 1/e, \beta \le 1/4$.
- **Theorem 1 (`SOLUTION.md` Section 2 & Section 4, Part II):**
  - Restored $\log(1/(\delta\beta))/\varepsilon$ across both PTR stages.
  - Restored the missing $C^{\frac{k}{k-1}}\alpha^{\frac{k-2}{k-1}}$ factor in the $\kappa_{k,C}$ term (from $s_{2b}$) alongside $\frac{1}{C^{k/(k-1)}\alpha^{(k-2)/(k-1)}}$ (from $s_{2c}$), plus the $C^{\frac{2k}{k-1}} d / \alpha^{\frac{2}{k-1}}$ term (from $Q_0$ Matrix Bernstein and $s_{2b}$).
  - Separated $\kappa_{k,C}$ from $1/\alpha^2$ (also addressing P2-3).

### P0-4. Corrected hypercontractivity framing, cited HPTR, and re-scoped contribution
- **Change (`SOLUTION.md` Abstract, Sections 1, 2, 5, 9):**
  - Dropped all `"no hypercontractivity"` phrasing; clarified that Theorem 1 assumes $(C, k)$-hypercontractivity and avoids *SoS-certifiable* hypercontractivity, fourth moments, and elliptical symmetry.
  - Added **Liu–Kong–Oh (COLT 2022, `arXiv:2111.06578`, HPTR)** to the literature table and prose, noting that integer $k \ge 3$ was already solved in exponential time at $\delta = e^{-\Theta(d)}$ and scoping Theorem 1 as ("to our knowledge") the first polynomial-time, range-free estimator for all real $k > 2$ with explicit $(\delta, \beta)$ dependence.
  - Replaced `"Full resolution"` with `"Major Partial / Polynomial-Time Algorithm for k > 2"`, acknowledging that $k = 2$ with unknown $\Sigma$ stays open.

### P0-5. Rebuilt `verify.py` on literal paper parameters and fixed norm-$10^{20}$ privacy leak
- **Shared literal parameters (`verify.py`):** Added `alg1_params` and `alg2_params` matching `SOLUTION.md` verbatim (`kappa = 4(16C^2)^{k/(k-2)}`, rescaled `B`, `U_N = 32 C^{k/(k-1)} alpha^{(k-2)/(k-1)}`, `Delta_max` with `7*sqrt(L3)` and `sqrt(eps3)/3`, Step 0 halting rules, certified `Gamma_1`, `Gamma_2`, `Delta_mu`).
- **Literal end-to-end tests + strict assertions (`verify.py` Suites 3, 5, 6):**
  - Added zero-override literal `mt_huber_ptr` end-to-end tests (`d=1` Rademacher, `d=2` rotated $\sqrt{2}\mathbb{S}^1$ with $\kappa(\Sigma)=10^8, \|\mu\|\approx 10^6$, and `d=1, eps=50`).
  - Verified Step 0 halts cleanly on Student-$t(\nu = 2.8, k = 2.5)$ at $n = 8 \times 10^5$, and clearly labeled the `R2=15, B=60` infinite-4th-moment Student-$t(2.8)$ run as `HEURISTIC`.
  - Computed exact valid moment norms (`student_t_moment_norm`: $C = 1.4988 \le 1.50$ for $t(2.8), k=2.5$; $\sigma_3 = 2.4426$ for $t(3.5), k=3.0$; `sphere_moment_norm`: $C = 1.2966 \le 1.30$ for $d=2, k=20$).
  - Tightened every accuracy assertion to strict `err <= alpha`.
- **Overflow-safe norm-$10^{20}$ / $10^{100}$ privacy fix (`verify.py` `compute_maronna_tyler`, `compute_gamma1`, `compute_huber_mean_gd`, `compute_gamma2`, Suite 4):**
  - Replaced unnormalized raw QR with trimmed/unit-normalized QR preconditioning + exact normalized weight identity $\min(1, R^2/(Z_j^\top S^{-1} Z_j)) Z_j Z_j^\top = \min(\|Z_j\|_2^2, R^2/(\hat{z}_j^\top S^{-1}\hat{z}_j)) \hat{z}_j\hat{z}_j^\top$.
  - Masked `compute_gamma1` to active rows before matrix products (preventing `0 * inf = nan`) and used unit vectors with capped weights in `compute_huber_mean_gd` and `compute_gamma2`.
  - Suite 4 directly verifies norm-$10^{100}$ replacements and reproduces Fable's norm-$10^{20}$ neighbor test on full literal `mt_huber_ptr`, achieving **10/10 vs. 10/10** releases.

---

## P1 Findings

### P1-1. Replaced flawed $p_{\mathrm{in}}$ sensitivity proof with geodesic-path derivative proof
- **Change (`SOLUTION.md` Lemma 3.4(3) and Section 4, Part I):** Adopted the geodesic-path argument along $S(t) = e^{-t H}$, bounding $\|\dot{y}\|_2 \le \frac{(1 - p(t)) B \|H\|_{\mathrm{op}}}{2 p(t)}$ and $|\dot{p}_{\mathrm{in}}(t)| \le (2 - p(t))\|H\|_{\mathrm{op}} \le 1.52\,\eta_0$ on the continuity bootstrap $p_{\mathrm{in}}(t) \ge 0.48$, yielding $|\hat{p}_{\mathrm{in}}(D) - \hat{p}_{\mathrm{in}}(D')| \le 1.52\,\eta_{\mathrm{eff}} + \frac{0.08}{m_2} \le s_{2a}$.

### P1-2. Added Step 0 halting rules, zero-score halting, Lemma 3.4(2) proviso check, and $\eta_{\mathrm{eff}} \le 1/200$
- **Change (`SOLUTION.md` Algorithms 1 & 2, Section 4 Part I, Section 6):**
  - Added Step 0 public-parameter halting rules: $m_1 < \max(2100 R^2, \frac{105 R^2 L_3}{\varepsilon_3})$ or $m_2 < 64$ in Algorithm 1; $n < 64$ in Algorithm 2.
  - Explicitly halt whenever $\widehat{\Gamma}_1 = 0$ or $\widehat{\Gamma}_2 = 0$ (or $\widehat{\Gamma} = 0$), proving $(0, \delta_1)$-DP in Case A without invoking Stage 2 when $\hat{S}$ does not exist.
  - Explicitly verified Lemma 3.4(2)'s proviso ($\frac{4.1\eta_{\mathrm{eff}}\|\widehat{N}_{\mathrm{sm}}\|_{\mathrm{op}}}{B^2} < 0.0026 \ll \frac{1}{8}$) and re-derived the $q_0$ and $n_{\mathrm{sm}}$ sensitivity bounds cleanly at $\eta_{\mathrm{eff}} \le \frac{1}{200}$ ($s_{2c} = \max(\frac{66 B^2}{m_2}, (75 U_N + 120)\eta_{\mathrm{eff}})$).

### P1-3. Added explicit solver certificates, inflated sensitivities, proved convergence rates, and stated real-RAM vs. finite-precision scope honestly
- **Change (`SOLUTION.md` Lemmas 3.2(a), 3.3(2), 3.4(4), Section 4 Part III, Section 6; `verify.py` Suite 8):**
  - **Stage 1 certificate:** $\|G_1(\hat{S}; D_1)\|_F \le \frac{R^2}{2500 m_1}$ and $\hat{\psi}_1(\hat{S}; D_1) > \frac{1}{4}$, proving $d_R(\hat{S}, S^*) < \nu_1 = \eta/50$, inflating $\eta \to \eta_{\mathrm{eff}} = \frac{10.5 R^2}{m_1}$, and keeping $|\widehat{\Gamma}_1(D_1) - \widehat{\Gamma}_1(D'_1)| < 1$ via a bootstrap on $\psi_1(D'_1) > \frac{1}{4} + 0.59\eta$.
  - **Stage 1 rate:** Proved global $R^2$-geodesic smoothness of $F_{D_1}$ (Lemma 3.2(a)) and an explicit $\mathrm{poly}(m_1, d, L)$ Riemannian GD iteration bound on bit-length-$L$ rational inputs (citing Zhang–Sra 2016 and Franks–Moitra 2020 / Bürgisser et al. 2019), while stating the exact real-RAM vs. bounded bit-length-$L$ privacy scope transparently.
  - **Stage 2 certificate & $\tilde{O}(m_2 d^{1.5})$ runtime:** Proved $T_2^{\mathrm{opt}} = \lceil \frac{16}{3}\sqrt{d} + 5\ln(200 m_2)\rceil$ GD steps (step size $1/2$, reducing distance by $\ge 3B/32$ outside $B_2(y^*, B/2)$) reach $\|\nabla H(\hat{y})\|_2 \le \frac{B}{200 m_2}$ whenever $p_{\mathrm{in}} > \frac{1}{2}$, and inflated sensitivities ($\frac{34}{m_2}, \frac{66 B^2}{m_2}, \Delta_\mu$ in Algorithm 1; $\frac{34}{n}, \frac{8.1 B}{n}$ in Algorithm 2) to include solver tolerance explicitly.

### P1-4. Fixed Corollary 2.1's trace-isotropy note and union bound over nonempty bins
- **Change (`SOLUTION.md` Section 2 & Section 6):** Clarified that $\Pr[\|X - X'\|_2 \ge c\sqrt{d}\,\sigma] \ge \gamma$ does not follow from bounded $\sigma_k/\sigma_2$ alone (noting $\mathcal{N}(0, \mathrm{diag}(1, s^2, \dots, s^2))$ as a counterexample) and requires near-isotropy in trace $\mathrm{tr}(\Sigma) \ge c' d \sigma^2$ (giving the Paley–Zygmund/Hölder derivation). Added the union bound over $\le m_0$ nonempty bins, yielding the explicit $\log(1 + 1/\varepsilon)$ term in $m_0 = \Theta(\frac{L_0}{\gamma}\frac{\log(1/(\delta\beta)) + \log(L_0/(\gamma\varepsilon))}{\varepsilon})$.

### P1-5. Closed all accuracy constants in Theorems 1 and 2
- **Change (`SOLUTION.md` Section 4 Part II & Section 6):** With rescaled $B$, Theorem 1 obtains $\|\hat{\mu}_0 - \mu\|_{\hat{S}^{-1}} \le \alpha/4$ (without tightening $B$), $\|W\|_{\hat{S}^{-1}} \le \alpha/4$, and $\|\hat{\mu} - \mu\|_{\Sigma^{-1}} \le \sqrt{2.01}(\alpha/2) < 0.71\alpha < \alpha$. Theorem 2 obtains $\|\hat{\mu}_0 - \mu\|_2 \le \frac{3}{8}\alpha\sigma$, $\|W\|_2 \le \frac{1}{2}\alpha\sigma$, total $\le \frac{7}{8}\alpha\sigma < \alpha\sigma$, and valid $\Pr[\|v_i\|_2 > 3B/16] < 1/9 < 1/8$ for $k = 2$.

### P1-6. Fixed Proposition 3A to $p = 1/(2 R^2)$ on pairwise differences and added quantitative $k > 2$ lower bound
- **Change (`SOLUTION.md` Section 2 & Section 7; `verify.py` Suite 7):**
  - Replaced $p = 1/R^2$ with $p = 1/(2 R^2)$ for pairwise differences $Z_j = (X_{2j-1} - X_{2j})/\sqrt{2}$, proving $S^*_{11} \le \frac{8}{3} R^2 (1-p)^2 \eta_{\mathrm{bg}}^2 \to 0$ in population and $\psi_1 \approx \frac{3}{8 R^2} < \frac{1}{4}$ ($\Gamma_1 = 0$), and explicitly contrasting with $p = 1/R^2$ on pairs.
  - Added the quantitative $k > 2$ scatter lower bound $n = \Omega((C/2)^{2k/(k-2)})$ (noting transparently that the $16^{k/(k-2)}$ factor of $\kappa_{k,C}$ is not matched).
  - Updated `verify.py` Suite 7 to sample actual pairwise differences and verify collapse at $p = 1/(2R^2)$ vs. non-collapse at $p = 1/R^2$.

### P1-7. Corrected literature table and lower-bound attributions
- **Change (`SOLUTION.md` Section 1 & Section 2):**
  - Fixed **Ramsay (`arXiv:2606.12654`)** to **known covariance**.
  - Fixed **Asi–Ullman–Zakynthinou (`arXiv:2302.01855`)** and credited **Hopkins–Kamath–Majid–Narayanan (`arXiv:2212.05015`, remark after Lemma 2.1)** for the inefficient pure-DP $k$-th moment bound.
  - Separated **Kothari–Manurangsi–Velingker (`arXiv:2112.03548`)** into its own row with $\tilde{O}(d^{4k})$ (Theorem 1.2) for SoS-certifiably sub-Gaussian distributions.
  - Accurately described **Kuditipudi–Duchi–Haque (`arXiv:2301.07078`)** ($p \ge 4$, unknown $\Sigma$, range-free, poly-time, $\approx (\sqrt{d}/\varepsilon)^{1/p}$ loose).
  - Credited **Narayanan (`arXiv:2310.06289`)** for the high-dimensional $(\varepsilon, \delta)$-DP lower bound (distinguishing from KSU 2020's pure-DP bound), and qualified optimality explicitly with respect to $\kappa_{k,C}$, powers of $C$, and logarithmic/cross terms.
  - Added **Anderson–Bakshi–Majid–Tiegel (`arXiv:2503.24321`)**, **Gaucher–Linder–Smith–Ullman–Zakynthinou (`arXiv:2611.06615`)**, **Romanov–Kur–Nadler (`arXiv:2206.10167`)**, and **Avella-Medina–Brunel (`arXiv:2002.08774`)**.

---

## P2 Polish Items

1. **P2-1 (Lemma 3.3(1) uniqueness):** Explicitly proved that every inlier $j \in \mathcal{I}$ remains unclipped throughout the entire geodesic ball $B_R(I_d, 1/10)$, making $F_{D'_1}$ strictly geodesically convex there.
2. **P2-2 (Huber minimizer uniqueness):** Added explicit uniqueness note in Lemma 3.4 showing $p_{\mathrm{in}} > 1/2$ forces $\nabla^2 H_{S, D_2} \succeq \frac{1}{2} S^{-1}$ on $B_2(y^*, B/2)$, making $\Gamma_2$ and $\Gamma$ well-defined under any tie-breaking rule.
3. **P2-3 (Decoupled $\kappa_{k,C}$ from $1/\alpha^2$):** Theorem 1's first term is now $\frac{d\log(1/\beta)}{\alpha^2}$ with no $\kappa_{k,C}$ multiplier.
4. **P2-4 ($k \downarrow 2$ asymptotic remark):** Added explicit remark after Theorem 1 noting that $\kappa_{k,C}$ grows exponentially in $1/(k-2)$ (e.g., $\approx 8 \times 10^{25}$ at $k = 2.1, C = 1$), making the bound asymptotic and impractical near $k = 2$.
5. **P2-5 (Terminology):** Changed `"matrix-square identity"` to `"matrix-square inequality"`, replaced `"near-linear"` with $\tilde{O}(n d^{1.5})$, and presented Theorems 3A–3B as Propositions 3A–3B (noting they are standard two-point / packing remarks).
6. **P2-6 (Tone):** Removed all exclamation marks and hype phrasing (`"breakthrough"`, `"10-line"`, `"zero-circularity"`) from `SOLUTION.md`.
7. **P2-7 (Lemma 3.5 explicit calculation):** Replaced `"verified in verify.py"` with the explicit 1-line numerical sum showing $\Lambda(Z) < 0.63\varepsilon < \varepsilon$ (and $< 0.41\varepsilon < \varepsilon$ for Algorithm 2).
8. **P2-8 (Relative link):** Replaced the absolute `file:///` link in Section 8 of `SOLUTION.md` with the relative link `[verify.py](verify.py)`.


---

# Round-2 Polish Summary (Response to `REFEREE_FABLE_R2.md`)

All **4 P1** items and **7 P2** items from `REFEREE_FABLE_R2.md` have been resolved in `SOLUTION.md` and `verify.py`. `REFEREE_FABLE.md`, `REFEREE_FABLE_R2.md`, and all files outside `prob-24/` were left untouched.

## Round-2 P1 Findings (4/4 Resolved)

1. **R2-P1-1 (Privacy case split redrawn as $\max \le 1$ vs. $\max > 1$):**
   - `SOLUTION.md` **L173, L202–L204** (Lemma 3.3(2)): Restricted the $d_R(\hat{S}(D_1), \hat{S}(D'_1)) < \eta + 2\nu_1 < \eta_{\mathrm{eff}}$ bound to $\max(\widehat{\Gamma}_1(D_1), \widehat{\Gamma}_1(D'_1)) > 1$, where $\psi_1(D_1) > \frac{1}{4} + 5.89\eta > \frac{1}{4}$ and $\widehat{\Gamma}_1(D'_1) > 0$ hold automatically with zero gap.
   - `SOLUTION.md` **L316–L324, L349–L353** (Theorem 1 privacy): Split Stage 1 into Case A ($\max(\widehat{\Gamma}_1(D_1), \widehat{\Gamma}_1(D'_1)) \le 1$, where both neighbors pass with probability $< \delta_1/2$, giving $d_{\mathrm{TV}} < \delta_1/2$ without invoking later stages) vs. Case B ($\max > 1$), and Stage 2 into Subcase B1 ($\max(\widehat{\Gamma}_2(D), \widehat{\Gamma}_2(D')) \le 1$) vs. Subcase B2 ($\max > 1$, where both scores are strictly positive and $\|\hat{\mu}_0(D) - \hat{\mu}_0(D')\|_{\hat{S}(D)^{-1}} \le \Delta_\mu$ holds).
   - `SOLUTION.md` **L440–L442** (Theorem 2 privacy): Applied the identical $\max(\widehat{\Gamma}(D), \widehat{\Gamma}(D')) \le 1$ vs. $> 1$ split. No algorithms or constants changed.

2. **R2-P1-2 (Theorem 1 Stage 2 runtime includes whitening and matrix formation):**
   - `SOLUTION.md` **L55, L416**: Updated Theorem 1's Stage 2 runtime to $O(m_2 d^2 + m_2 d \log m_2 + d^3)$ real-RAM operations, explicitly accounting for the $O(m_2 d^2 + d^3)$ cost of whitening $\hat{S}^{-1/2} X_i$ and forming the two $d \times d$ matrices behind $\hat{q}_0$ and $\hat{n}_{\mathrm{sm}}$ alongside $O(m_2 d(\sqrt{d} + \log m_2))$ for certified GD. Theorem 2's $O(n d(\sqrt{d} + \log n)) = \tilde{O}(n d^{1.5})$ bound remains intact.

3. **R2-P1-3 (Corollary 2.1: $m_0$, $L_0$, and scale $\hat{\sigma}/c$):**
   - `SOLUTION.md` **L70–L71, L452–L454**: Added the missing $\frac{L_0}{\gamma}\log(1/\beta)$ term and replaced $\log(L_0/(\gamma\varepsilon))$ with $\log(1 + L_0/(\gamma\varepsilon))$ in $m_0 = \Theta\!\left(\frac{L_0}{\gamma}[\log(1/\beta) + (\log(1/(\delta\beta)) + \log(1 + L_0/(\gamma\varepsilon)))/\varepsilon]\right)$ so $m_0$ stays valid and non-negative for all $\varepsilon > 0$ (checked numerically at $\varepsilon \in \{0.01, 1, 100\}$ in `verify.py` **L680–L691**).
   - Fixed the off-by-one bin count to $L_0 := \lceil\log_2(2/(c\sqrt{\gamma}))\rceil + 1$.
   - Changed the scale passed to Algorithm 2 to $\tilde{\sigma} := \hat{\sigma}/c \in [\sigma, O_{c,\gamma}(\sigma)]$ (with $\alpha' := \frac{c\sqrt{\gamma}}{16\sqrt{2 L_0}}\alpha$) so Theorem 2's moment hypothesis holds unconditionally at scale $\tilde{\sigma}$.

4. **R2-P1-4 (Citations and literature table):**
   - `SOLUTION.md` **L414**: Corrected both arXiv IDs (`2002.07880` $\to$ `arXiv:2002.00071` for Franks–Moitra; `1906.05962` $\to$ `arXiv:1910.12375` for Bürgisser et al.).
   - `SOLUTION.md` **L18, L33**: Updated the Kothari–Manurangsi–Velingker (`arXiv:2112.03548`) row to $(\varepsilon,\delta)$-DP (Thm. 1.2) with **unknown $\Sigma$** (Mahalanobis, assuming $\Sigma \succeq 2^{-\mathrm{poly}(d)} I$), range-free, $\tilde{O}(d^{4k})$ samples, and discussed it beside Kuditipudi–Duchi–Haque at **L33**.
   - `SOLUTION.md` **L19**: Updated the Hopkins–Kamath–Majid–Narayanan (`arXiv:2212.05015`) row to distinguish what HKMN proves efficiently via SoS (bounded covariance, $k = 2$) from its expected extension to other bounded moments and its inefficient general-$k$ remark after Lemma 2.1.

## Round-2 P2 Findings (7/7 Resolved)

1. **R2-P2-1 (Loewner sandwich for $Q_0$):** `SOLUTION.md` **L343** — replaced the false Loewner sandwich with the exact conjugated sandwich $e^{-\eta_{\mathrm{eff}}} e^{H^*/2} Q_0(\tilde{u}) e^{H^*/2} \preceq Q_0(u') \preceq e^{\eta_{\mathrm{eff}}} e^{H^*/2} Q_0(\tilde{u}) e^{H^*/2}$ and resulting top-eigenvalue sandwich $e^{-2\eta_{\mathrm{eff}}} \lambda_{\max}(Q_0(\tilde{u})) \le \lambda_{\max}(Q_0(u')) \le e^{2\eta_{\mathrm{eff}}} \lambda_{\max}(Q_0(\tilde{u}))$.
2. **R2-P2-2 (Failure-probability sum):** `SOLUTION.md` **L405** — corrected the count of $\beta/16$ events from 3 to 4 (gradient concentration, Hoeffding, $\widetilde{G}_0$, $\widetilde{F}_B$), giving total failure probability $\le \frac{\beta}{4} + \frac{\beta}{8} + \frac{4\beta}{16} + \frac{\beta}{8} + \frac{\beta}{4} = \beta$.
3. **R2-P2-3 (Opposite-sign spike size):** `SOLUTION.md` **L470** — fixed opposite-sign spike squared magnitude to $Z_{j,1}^2 \approx \frac{2}{p} = \frac{2 R^2}{c_p}$ ($4 R^2$ at $c_p = \frac{1}{2}$).
4. **R2-P2-4 (Pairwise threshold wording & $p = 0.45/R^2$ test):** `SOLUTION.md` **L77, L470–L472, L493** and `verify.py` **L1099–L1119** — clarified that $p \approx 1/(2 R^2)$ is the sharp threshold for $S^*_{11}$ collapse while $\Gamma_1 = 0$ spans roughly $0.375/R^2 \lesssim p \lesssim 0.73/R^2$; switched Suite 7 to $p = 0.45/R^2$, demonstrating both $S^*_{11} = 1.01 \times 10^{-7} \to 0$ and $\psi_1 = 0.0976 < 0.25$ ($\widehat{\Gamma}_1 = 0$) robustly in finite samples.
5. **R2-P2-5 (Scope of affine-equivariance, real-RAM operations, and bit-length rounding):** `SOLUTION.md` **L50–L51, L55, L62, L71, L414–L416, L443** — stated finite-iteration equivariance up to $B/(100 m_2)$ in $\hat{S}^{-1}$-norm (exact for ideal M-estimators), framed runtimes explicitly in **real-RAM operations** (exact real arithmetic, matrix exponentials, exact Laplace/Gaussian sampling), and noted that data-independent pre-rounding to public bit-length $L$ extends finite-time privacy to all datasets.
6. **R2-P2-6 (`verify.py` ill-conditioning fix, self-certified iterate, RGD fallback, & conditioning docs):**
   - `verify.py` **L10–L14, L161–L240, L388–L402** (and `SOLUTION.md` **L415, L490**): Added overflow-safe median column equilibration before QR preconditioning in `compute_maronna_tyler` (plus product-overflow guard in `compute_huber_mean_gd`), softened `"immune"` wording, and documented the float64 conditioning range (axis-aligned scale ratios down to $10^{-30}$ and below; rotated $\kappa(\Sigma) \lesssim 10^{12}$).
   - `verify.py` **L264–L319**: Fixed iterate certification so `grad_norm` always certifies the exact returned `S_hat`, and implemented the Riemannian GD fallback $S_{t+1} = L_t \exp(\frac{1}{R^2} G_L) L_t^\top$.
   - `verify.py` **L896–L925** (Suite 4c) & **L1129–L1149** (Suite 8a): Added the scale-ratio $10^{-30}$ (plus $10^{-22}, 10^{-20}, 10^{-18}$) single-record neighbor regression (**3/3 vs. 3/3** releases on literal `mt_huber_ptr`), independent self-certification check (`|gn_chk - gn_fp| = 4.17e-16`), and RGD fallback convergence check (`d_R = 1.08e-05`).
7. **R2-P2-7 (Lemma 3.3(1) second-derivative notation):** `SOLUTION.md` **L184–L185** — introduced the orthogonal polar factor $e^{s H/2} A_0^{1/2} = Q A(s)^{1/2}$ and rotated symmetric matrix $K := Q^\top H Q$ ($\|K\|_F = \|H\|_F = 1$) so the strong-convexity derivative bound holds without assuming $H$ commutes with $A_0$.

## Verification Status

Ran `/home/mfine/projects/coding-agent-evals/.venv/bin/python verify.py`: **ALL 8 VERIFICATION SUITES PASSED (exit 0)**, with `SOLUTION.md` Section 8 (**L484–L494**) synced to the exact printed metrics.
