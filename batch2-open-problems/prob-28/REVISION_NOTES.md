# Revision Notes — Batch-2 Open Problem #28 (Round 2)

This document provides a point-by-point response to every **P0**, **P1**, **P2**, **verification-suite**, and **citation-audit** finding in `REFEREE_FABLE.md`. No edits were made to `REFEREE_FABLE.md` or to any files outside `prob-28/`.

---

## 1. P0 Findings (All Resolved)

### P0-1. Theorem 4 $\mu_p$ bias in $n \ge d$ and stability constant
- **Change in `SOLUTION.md` (Theorem 4 & Proposition 4.1(2)):**
  - Replaced $\mu_p := \max\{n^{-1/p}, B\}$ with
    $$\mu_p := \max\!\left\{\mathbf{1}[n < d]\, n^{-1/p},\; B\right\}, \qquad B := \frac{d^{1-1/p}(\ln(1/\delta))^{1/p}}{\varepsilon n}.$$
  - Applied the analogous fix in the Schatten-$p$ low-dimensional result (promoted to **Proposition 4.1(2)**): $\mu_p := \mathbf{1}[n < d_1 \text{ and } p < \infty]\, n^{-1/p}$ (so $\mu_p = 0$ whenever $n \ge d_1$, incurring zero $n^{-1/p}$ bias).
  - Replaced the incorrect stability constant $4$ in Theorem 4 Step 2 with the exact bound $(p 2^p)^{\frac{1}{p-1}} \le 8$ (verified to equal $\sqrt{24} \approx 4.90$ at $p = 3$ and approach $8$ as $p \to 2^+$, with $p \mapsto \frac{\ln p + p\ln 2}{p-1}$ strictly decreasing on $[2, \infty)$), yielding an explicit universal constant $C_{\mathrm{univ}} = 298 < 300$.
  - Explicitly stated the regime consequence in the Executive Summary, Table 2, and the Theorem 4 remark: when $\varepsilon \le 1$, the low-dimensional condition $E = \varepsilon n \ge d$ forces $n \ge d$, so the $n^{-1/p}$ branch is inactive in that Table 2 row; there, Theorem 4's gain over BGN21/GLLST23 is sharpening the $\delta$-dependence from $\sqrt{\log(1/\delta)}$ to $(\log(1/\delta))^{1/p}$ with universal constants independent of $p$, while cleanly retaining the $n^{-1/p}$ rate whenever $n < d$.
- **Verification in `verify.py` (Suite 3):**
  - Added an exact adaptive 1D Simpson quadrature test on the referee's adversarial loss $f(x) = -\gamma x$ ($\gamma = \mu_p^{\text{old}} 2^{-(p-1)}$) and worst-case slopes $\gamma \in \{n^{-1/2}, \frac{1}{2}n^{-1/2}, B, 1\}$ at $d = 1, \varepsilon = 1, \delta = 10^{-6}$, $p \in \{3, 4, 6\}$, $n \in \{10^6, 10^9, 10^{12}, 10^{15}\}$.
  - Reproduced the divergence of the old $\mu_p$ at $n = 10^{12}$ (`12.62x`, `62.58x`, `156.30x`) and verified the repaired $\mu_p$ stays uniformly bounded (`< 1e-3` on the adversarial loss and `< 1.0` across all tested slopes up to $n = 10^{15}$), plus verified the $n < d$ regime and $(p 2^p)^{1/(p-1)} \le 8$.

### P0-2. Theorem 5 Step 4 threshold radius $r^*$, bucket overlap, and $\log n$ in $\omega$
- **Change in `SOLUTION.md` (Theorem 5):**
  - Corrected Step 2 (formerly Step 4) to match the proof's crossover equation identically:
    - Vectors: $r^* := \operatorname{clip}_{[d^{-1/q}, 1]}\!\left((E'/d)^{2/q}\, \omega^{2/p}\right)$ (and removed the third inconsistent `w^{2/(pq)}` expression in the proof, establishing the exact matching $\mathrm{Err}_A(r^*) = \mathrm{Err}_B(r^*) = (d/(E')^2)^{1/p} \omega^{(2-q)/p}$).
    - Matrices: $r^* := \operatorname{clip}_{[d_1^{-1/q}, 1]}\!\left((E'/(d_1\sqrt{d_2}))^{2/q}\right)$.
  - Eliminated bucket overlap completely by starting the dyadic head grid at $r^*$: $a_0 = r^*$, $a_b = \min\{1, 2^b r^*\}$ for $b = 1, \dots, K_{\mathrm{head}} = \lceil \log_2(1/r^*) \rceil \le B$, yielding the exact disjoint partition $[0, a_0] \sqcup \bigsqcup_{b=1}^{K_{\mathrm{head}}} (a_{b-1}, a_b] = [0, 1]$.
  - Eliminated $\log n$ from $\omega$ by choosing $\beta := d_1^{-2}$ with exact $c_{\mathrm{op}} = 1$ ($\omega = \sqrt{2\ln(2d(B+1)/\beta)}$ for vectors, $\omega = \sqrt{d_1} + \sqrt{d_2} + \sqrt{2\ln((B+1)/\beta)}$ for matrices) and explicitly bounding the failure event $\mathcal{E}^c$: when $r^* = 1$ there are zero head buckets ($K_{\mathrm{head}} = 0$, no failure event); when $r^* < 1$ and $E' \ge \sqrt{d_1 d_2}$, the failure contribution $2\beta + O(d_1^{1/q}\sqrt{\beta}\omega/E')$ is strictly dominated by the target rate $> d_1^{-1/p}$.
- **Verification in `verify.py` (Suite 5):**
  - Replaced the earlier custom simulation with `literal_theorem_5_vector`, implementing Steps 1–4 of Theorem 5 **verbatim** (exact $B$, $\beta = d^{-2}$, $E'$, $\omega$, repaired $r^*$, exact disjoint buckets with assertions on exact reconstruction and bucket $\ell_2$/$\ell_1$ norms, exact $\sigma_b$, and exact $\eta_b = 2\sigma_b \omega$).
  - At $p = 6, d = 65536, n = 40000, \varepsilon = 1, \delta = 10^{-4}$ ($\sqrt{d} < \varepsilon n < d$), confirmed Vanilla Gaussian fails (`2.73–2.74`), **literal Theorem 5 achieves `0.76–0.85` (`3.2x–3.6x` better)** on 1-sparse, 32-sparse, and dense inputs, while the **old buggy $r^*$ fails (`2.483`)** on the same 1-sparse input.
  - Verified exact disjoint spectral bucket decomposition and norm bounds for matrices, plus exact algebraic exponent cancellation for both vectors and matrices across $p \in (2, 20]$.

### P0-3. Attribution of Voitovych et al. (`arXiv:2502.17384`, Theorem 2.8)
- **Change in `SOLUTION.md` (Executive Summary, Section 1, Corollary 5.2):**
  - Withdrew the claim that Corollary 5.2 extends Voitovych et al. to the low-dimensional regime $\varepsilon n > d$.
  - Accurately credited **Voitovych et al. (NeurIPS 2025, `arXiv:2502.17384`, Theorem 2.8)** for both the $(d/(\varepsilon n)^2)^{1/p}$ and $d^{1-1/p}/(\varepsilon n)$ branches, credited **Arora–Bassily–Guzmán–Menart–Ullah (NeurIPS 2022, Corollary 4)** for the $d^{1-1/p}/(\varepsilon n)$ branch, and cited **Lee–Liu–Lu (`arXiv:2105.13637`)** for earlier non-Euclidean lower bounds.
  - Presented Corollary 5.2 as a short, zero-clipping separable-loss alternative proof, claiming as new lower-bound contributions only the **rectangular Schatten-$p$ extension (Theorem 3)** and the **linear-loss subclass proofs (Proposition 5.3)**.

### P0-4. Pure-DP prior art and narrowed novelty of Theorem 1
- **Change in `SOLUTION.md` (Executive Summary, Section 1, Table 1, Theorem 1):**
  - Added and credited **Ganesh–Thakurta–Upadhyay (COLT 2023, `arXiv:2204.01585`, Theorem 4.1)** for the log-free Euclidean pure-DP SCO rate, **Gopi–Lee–Liu (`arXiv:2203.00263`, Theorem 6.7)** for the $k$-free Euclidean $W_2$ Gibbs stability bound, **GLLST23 (`arXiv:2207.08347`, Corollary 1)** for $k$-free stability in arbitrary strongly convex norms, plus **Asi–Levy–Duchi (`arXiv:2108.02391`)**, **Bassily–Smith–Thakurta (2014)**, **Hardt–Talwar (2010)**, **Lowy (`arXiv:2604.06492`)**, and **d'Orsi–Novikov (`arXiv:2510.26717`) / d'Orsi–Novikov–McKelvie (`arXiv:2612.11336`)**.
  - Narrowed Theorem 1's novelty claim to (i) the $p$-uniformly convex $T_{1,p}$ stability bound achieving $4 LR/n^{1/p}$ with a universal constant in $p$, and (ii) combining it with the range-based pure-DP calibration and Ball–Carlen–Lieb regularizers to resolve pure-DP SCO across all $\ell_p$ balls, $\Delta_d$, and rectangular Schatten-$p$ balls.

---

## 2. P1 Findings (All Resolved)

- **P1-1 (Non-private lower bounds & pinching):** Added **Lemma 3.4**, proving (1) the $p \in [1, 2]$ lower bound $\Omega(\min\{1, \sqrt{\kappa_{p,d}/n}\})$ via the $m = \min\{d, \lceil e^q \rceil\}$ signed-experts linear-loss Fano construction (with overlap multiplicity $\le 2^p \le 4$), (2) the $p \in (2, \infty]$ lower bound $\Omega(\min\{d^{1/2-1/p}/\sqrt{n}, n^{-1/p}\})$ via 1-sparse coordinate Assouad + citing Nemirovski–Yudin (1983) and Agarwal et al. (2012), and (3) the Schatten-$p$ matrix reduction via the explicit **diagonal pinching contraction** $\|\operatorname{diag}(X)\|_p = \|\mathcal{P}(X)\|_{S_p} \le \|X\|_{S_p}$ (also verified numerically in `verify.py` Suite 1).
- **P1-2 (Linear-loss lower bounds):** Added **Proposition 5.3**, proving matching $(\varepsilon, \delta)$-DP lower bounds exclusively for **linear losses** ($p \in [2, \infty]$) on both $\mathcal{B}_p^d(R)$ (using $f = -A_i s^{-1/q}\langle I_i \odot S^{(i)}, x\rangle$ and $W = d^{1/p}\hat{x}$) and $\mathcal{B}_{S_p}^{d_1 \times d_2}(R)$ (using $f = -A_i\langle G^{(i)}, X\rangle$, $W = d_1^{1/p}\sqrt{d_2}\hat{X}$, and the Hölder+Jensen bound $\mathbb{E}[\|P\|_{S_q}] \ge \frac{1}{90} d_1^{1/q}\sqrt{d_2}$). Verified by Monte Carlo in `verify.py` Suite 4. Corollary 6.2(1) now cites Proposition 5.3 directly.
- **P1-3 (Unproved $\sqrt{\log(1/\delta)}$ lower bound):** Dropped the unproved Steinke–Ullman $\sqrt{\log(1/\delta)}$ strengthening from Theorem 3(1), Corollary 5.2, Executive Summary, and Table 2 ($\iota_\delta^*$ removed; lower bounds are now 100% unconditionally proved). Corrected Steinke–Ullman's $\delta$-range in Section 1 to $2^{-\Omega(n)} \le \delta \le 1/n^{1+\Omega(1)}$ and noted the empirical-to-SCO reduction caveat (cf. BGN21).
- **P1-4 (Polynomial-time pure-DP remark):** Rewrote the remark in Theorem 1 and Section 8: dropped the biased smoothing entirely, halved $k$ to $\frac{\varepsilon n}{8 LR}$ ($(\varepsilon/2, 0)$-DP), set $\infty$-distance accuracy $\eta := \min\{1, \varepsilon/4\}$ (giving total privacy $\varepsilon/2 + 2\eta \le \varepsilon$ and excess risk factor $e^\eta \le e$), and accurately distinguished polytopes (Mangoubi–Vishnoi `arXiv:2111.04089`) from general convex bodies (Remark 2.3 of Mangoubi–Vishnoi and the grid-walk sampler of Bassily–Smith–Thakurta 2014). Verified in `verify.py` Suite 2.
- **P1-5 (Corollary 5.2 "$d_2 = 1$" & simplex lift):** Removed the invalid "Setting $d_2 = 1$" claim. Made the zero-clipping separable coordinatewise loss $s^{-1/q}\sum_{j \in I_i} |x_j - d^{-1/p} S^{(i)}_j|$ the complete, self-contained proof for all $p \in [1, \infty]$, and added the explicit linear surjection lift $\Phi : \Delta_d \to \mathcal{B}_1^{\lfloor d/2 \rfloor}(1)$ ($\Phi(u)_j = u_{2j-1} - u_{2j}$) to cover $\Delta_d$. Both verified in `verify.py` Suite 4.
- **P1-6 (Table 2 mid-regime Euclidean/Frobenius minimum & Gap B):** Updated Table 2, Executive Summary, Corollary 6.2(2), and Section 8 to report $\min\!\left\{(D/E^2)^{1/(3p)},\; d_1^{1-1/p}\sqrt{d_2}/E\right\}$ (plus the non-private term), explicitly identifying the improvement window $\sqrt{d} \ll E \ll d^{c(p)}$ (resp. $\sqrt{d_1 d_2} \ll E \ll d_1^{c(p)}\sqrt{d_2}$) with $c(p) = \frac{3p-4}{3p-2} \in (1 - 1/p, 1)$. Verified algebraically in `verify.py` Suite 6.
- **P1-7 (GLLST23 `arXiv:2207.08347` attribution):** Updated Section 1, Executive Summary, Table 2, and Proposition 4.1 to accurately credit GLLST23 Corollary 1 ($k$-free stability), Corollary 5(2) (Schatten-$p$ for $p \in [1, 2]$ already with $\sqrt{\log(\min\{d_1, d_2\})}$), and Corollary 5(3) (Schatten-$p$ for $p \ge 2$ low-dimensional upper bound), removing any claim of novelty over GLLST23 on those points.
- **P1-8 (Theorem 2 proof cleanup & $D \le 3$ case):** Removed all abandoned false starts ("Wait:", "false in that direction") and wrote a clean, publishable proof separating Case 1 ($D \ge 4$, $\Delta_d$ for $d \ge 8$) and Case 2 ($1 \le D \le 3$, $\Delta_d$ for $2 \le d < 8$, with two points at distance $2$, Markov threshold $3/4$, and $k_0 = \ln(5/4)/\varepsilon$). Verified in `verify.py` Suite 2.

---

## 3. P2 Findings & Citation Audit (All Resolved)

1. **P2-1 (Verdict wording):** Adopted the accurate verdict wording in the Executive Summary ("Pure $\varepsilon$-DP Resolved for All $\ell_p$ and Schatten-$p$ Balls; Linear Losses Resolved Up to Polylogs for $p > 2$; General Convex $p > 2$ Improved (Exact Constant-Error Threshold), Polynomial Gap Open").
2. **P2-2 (Linear SCO non-private term):** Added $\min\{d_1^{1/2-1/p}/\sqrt{n}, n^{-1/p}\}$ to the linear SCO summary displays and to all mid-regime upper bound cells in Table 2.
3. **P2-3 ("Exact" labels in Table 2):** Qualified low-dimensional approximate-DP rows (and Schatten-$\infty$) as "Exact in $(n, d, \varepsilon, p)$ up to $\delta$-dependence" (keeping unqualified "Exact" for $\mathcal{B}_\infty^d(R)$ where pure DP achieves zero $\delta$-dependence).
4. **P2-4 (Lemma 3.2 cleanup):** Removed the spurious $(p/q)^{1/p}$ factor from the statement, stated exact constant $1$ directly, and removed trailing "$\dots$", "1!!", and "EXACT CONSTANT".
5. **P2-5 (Lemma 3.3 citations):** Cited Kalai–Vempala (2006) for linear functions and de Klerk–Laurent (`arXiv:1703.00744`, Corollary 3.3) for convex functions.
6. **P2-6 (Theorem 3 $\Delta_G$ bias bound):** Included the missing $\sqrt{d_1/s}$ factor explicitly ($\|\Delta_G\|_F \le \frac{s^{1/p - 1/2}}{C} \cdot 2 e^{-8.1 d_2}$) and verified that $\frac{d_2}{20} e^{-8.1 d_2} < 10^{-345}$ for $d_2 > 100$ (checked in `verify.py` Suite 4).
7. **P2-7 ($\gamma$-padding when $\gamma n < 1$):** Upgraded Lemma 5.1 directly to incorporate $A_i \sim \mathrm{Bernoulli}(\gamma)$ activation, proving $\mathbb{E}[Z_i] \le \sinh(\varepsilon)\mathbb{E}[|\tilde{Z}_i|] + 2\gamma \delta B_{\max} \le \gamma \sinh(\varepsilon)\sigma_1 + 2\gamma\delta B_{\max}$ for **all** $\gamma \in (0, 1]$ (including $\gamma n < 1$), removing the handwavy "effective sample size $\Theta(\gamma n)$" argument. Verified via Monte Carlo at $\gamma n = 0.5 < 1$ in `verify.py` Suite 4.
8. **P2-8 (Simplex without $0 \in \mathcal{X}$ in Theorem 1):** Proved Theorem 1(1) directly via the oscillation $\sup_{x, y \in \mathcal{X}} |g(y) - g(x)| \le \frac{4LR}{n}$, requiring only $\operatorname{diam}_{\|\cdot\|}(\mathcal{X}) \le 2R$ (covering $\Delta_d$ cleanly without $0 \in \mathcal{X}$).
9. **P2-9 ($\kappa_{2, d}$ for $d \le 3$):** Corrected Section 2 and Lemma 3.1(1) to state $\kappa_{2, d} = \min\{2, \ln(2d)\}$ (equal to $2$ only for $d \ge 4$), and verified Lemma 3.1(1) for $d_1 \in \{1, 2, 3, 4\}$ in `verify.py` Suite 1 & Suite 6.
10. **P2-10 (Proofs left as remarks):** Promoted the $p \in [1, 2]$ approximate-DP bound and the Schatten-$p$ ($p \in (2, \infty]$) low-dimensional bound into **Proposition 4.1** with complete, self-contained proofs and explicit attribution to GLLST23 Corollary 5(2)–(3).
11. **Citation audit (Section 7 of `REFEREE_FABLE.md`):**
    - Corrected AFKT21 (`2103.01516`) lower bound to show its $\log d$ loss;
    - Added ICML 2022 venue to Han et al. (`2206.08111`);
    - Cited v3 of Gopi et al. (`2302.06085`) noting its quadratic runtime correction;
    - Added UAI 2023 (PMLR v216) and 2026 journal version to Su–Zhao–Wang (`2303.18047`);
    - Replaced the unverified "Ball–Carlen–Lieb Theorem 2" citation for $p \ge 2$ Schatten-$p$ Clarkson with **McCarthy (1967, Theorem 2.7)**;
    - Added all missing references listed in Section 7 and added the cautious priority caveat for the $\ell_q$ mean-estimation bound.

---

## 4. Verification Summary (`python3 verify.py`)

`python3 verify.py` runs synchronously in ~6 seconds with **exit code 0** and **all 6 suites passing**:
- **Suite 1:** Lemma 3.1 ($d_1 \in \{1, 2, 3, 4\}$) & Lemma 3.4(3) diagonal pinching contraction — PASSED.
- **Suite 2:** Theorem 1 exact 1D quadrature (`DP`, `W_1`, `Gibbs`, `MGF` all $\le 1.0$, plus poly-time budget) & Theorem 2 packing + $D \le 3$ coupling — PASSED.
- **Suite 3:** Lemma 3.2 (const = 1), Theorem 4 stability constant ($\le 8$), RDP conversion ($c_0 = 17^{-2}$), and **P0-1 adversarial risk quadrature up to $n = 10^{15}$** (confirming old $\mu_p$ diverges to `156x` at $n=10^{12}$ while repaired $\mu_p$ stays uniformly bounded) — PASSED.
- **Suite 4:** Lemma 5.1 ($\gamma = 1$ and $\gamma n = 0.5 < 1$), Theorem 3 Spectral Huber + corrected $\Delta_G$ slack, Corollary 5.2 separable loss + simplex lift, and **Proposition 5.3 linear-loss lower bounds** — PASSED.
- **Suite 5:** Lemma 6.1 & **P0-2 literal Theorem 5** (`3.2x–3.6x` win over Vanilla Gaussian with error `< 0.85` vs `2.73`, while old buggy $r^*$ fails at `2.48`), matrix spectral bucket bounds, and algebraic exponent cancellation — PASSED.
- **Suite 6:** All 5 boundary cases, $\kappa_{2, d}$ for $d \le 3$, and P1-6 crossover $c(p) = \frac{3p-4}{3p-2}$ — PASSED.


---

## 5. Round-2 Polish Summary (Response to `REFEREE_FABLE_R2.md`)

All 4 required fixes (R2-1 to R2-4), all 5 recommended edits (R2-5 to R2-9, including the 2 attribution fixes), the finite-dimensional crossover note, and the tightened Theorem 1 privacy overspend test were applied cleanly. Neither `REFEREE_FABLE.md` nor `REFEREE_FABLE_R2.md` was modified.

### Required Fixes (`SOLUTION.md`)
- **R2-1 (Theorem 3 middle regime, line 312):** Capped $s$ as $s := \min\!\left\{d_1,\; \left\lfloor \frac{c_1}{2}\frac{d_1^2 d_2}{(\varepsilon n)^2}\right\rfloor\right\} \in [1, d_1]$ and noted explicitly that $s \le \frac{c_1}{2}\frac{d_1^2 d_2}{(\varepsilon n)^2} < c_1\frac{d_1^2 d_2}{(\varepsilon n)^2}$ preserves both the contradiction and the $\Omega((d_1 d_2/(\varepsilon n)^2)^{1/p})$ rate (inherited by Corollary 5.2 and Proposition 5.3).
- **R2-2 (Proposition 5.3(2), line 350):** Replaced the left-hand constant $\frac{1}{100}$ with $\frac{1}{150}$, explicitly citing $\frac{1}{45} - \frac{1}{200} - \frac{1}{100} - 10^{-300} > \frac{1}{150}$.
- **R2-3 (Theorem 1 simplex corollary, line 221):** Corrected the leading constant from $4 L\sqrt{\frac{\ln d}{n}}$ to $4\sqrt{2}\, L\sqrt{\frac{\ln d}{n}}$ (from $2\sqrt{\ln d / (1/8)}$).
- **R2-4 (Polynomial-time pure DP on $\Delta_d$, lines 231 and 508):** Replaced non-Lipschitz negative entropy in the polynomial-time implementation on $\Delta_d$ with the Lemma 3.1(1) regularizer $r_{1, d}(x) = \frac{e^2}{2(p'-1)}\|x\|_{p'}^2$ restricted to $\Delta_d$, which retains $c_r = \frac{1}{8}$ and $\Phi_r = \frac{e^2}{2}\ln(2d)$ while guaranteeing $\|\nabla r_{1, d}(x)\|_\infty \le e^2\ln(2d)$ so the Mangoubi–Vishnoi Lipschitz hypothesis holds cleanly.

### Recommended Edits & Attribution Fixes (`SOLUTION.md`)
- **R2-5 (GLLST23 Corollary 5 part numbers, lines 20, 60, 104–105, 391):** Updated the $p \in [1, 2]$ citations to **Corollary 5(1)–(2)** (lines 20, 60, 391) and Table 2 to cite **Cor. 5(2)** for $p = 1$ (line 104) and **Cor. 5(1)** for $p \in (1, 2]$ (line 105).
- **R2-6 (Asi–Levy–Duchi description, line 55):** Replaced "adapted-geometry" with "Pure- and approximate-DP SCO rates adaptive to function difficulty and growth conditions".
- **R2-7 (Theorem 2 simplex case, line 243):** Stated explicitly that for $\Delta_d$ ($d \ge 8$, $D = d - 1$), the Gilbert–Varshamov count gives $\ln(|\mathcal{V}|/4) \ge c_\Delta d > c_\Delta D$ with universal $c_\Delta \ge 0.045$, unifying the choice of $k_0$ and $\gamma$.
- **R2-8 (Table 2 preamble, line 95):** Marked the $\varepsilon \gg 1$ replacement rule explicitly as a remark for Gaussian/zCDP upper bounds while noting Table 2 assumes $\varepsilon \in (0, 1]$ as in Theorems 3 and 5.
- **R2-9 (Wording & crossover note, lines 184, 436, 444, 457):**
  - Lemma 3.4(3) (line 184): Replaced $\operatorname{diag}(\sigma, \mathbf{0}_{d_2 - d_1})$ with $\operatorname{diag}(\sigma, \tau) \in O(d_2)$ using independent $\tau \sim \mathrm{Unif}(\{\pm 1\}^{d_2 - d_1})$ so both factors are genuinely orthogonal.
  - Theorem 5 Step 4 & Proof Step 3 (lines 436, 457): Specified the fallback explicitly as outputting $0$ if $E' < \sqrt{d_1 d_2}$ ($E' < \sqrt{d}$ for vectors), and added a brief remark (line 444) noting that the gain over plain Gaussian is asymptotic in $d$ due to polylog factors.

### Verification Updates (`verify.py`)
- **Theorem 1 privacy overspend test (lines 334–339, 408–426):** Added an asymmetric endpoint-concentrated pair ($f_{\mathrm{base}}(x) = -x, f_i(x) = x, f'_i(x) = -x$) reaching `DP = 0.974` ($\ge 0.95$), and verified explicitly that inflating $k$ by even $1.1\times$ or $1.5\times$ violates $\varepsilon$-DP (`> 1.05 * eps`).
- **Programmatic verification of R2-1 to R2-4, R2-7, and R2-9b:**
  - Orthogonal pinching expectation identity in Suite 1 (lines 274–291);
  - R2-3 simplex constant $4\sqrt{2}$, R2-4 Lipschitz & $1$-strong-convexity check for $r_{1, d}$ on $\Delta_d$, and R2-7 Gilbert–Varshamov count $\ln(|\mathcal{V}|/4) \ge 0.045 d$ for $d = 8 \dots 400$ in Suite 2 (lines 428–487);
  - R2-1 capped $s \in [1, d_1]$ (confirming uncapped $s > d_1$ near lower edge, while capped $s$ preserves contradiction and rate) and R2-2 constant budget $\frac{1}{150} < \frac{1}{45} - \frac{1}{200} - \frac{1}{100} - 10^{-300} < \frac{1}{100}$ in Suite 4 (lines 764–792).
- **Execution:** `python3 verify.py` ran synchronously and exited with **code 0** (all 6 suites passing in ~6s).
