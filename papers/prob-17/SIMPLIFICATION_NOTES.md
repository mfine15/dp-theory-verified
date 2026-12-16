# Simplification and Tightening Notes (`paper.tex` / `paper.pdf`)

This note documents all mathematical tightenings, proof simplifications, notation fixes, and typesetting choices made in producing the publication-ready LaTeX manuscript [paper.tex](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-17/paper.tex) and compiled [paper.pdf](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-17/paper.pdf) from `SOLUTION.md` and `REVISION_NOTES.md`.

---

## 1. Summary of Quantitative & Structural Improvements

| Component | `SOLUTION.md` | Tightened `paper.tex` | Impact |
|---|---|---|---|
| **Theorem 1 oracle calls** | $O(\gamma^{-2}\log n)$ ($O(n\log n)$ in Thm.~2) | **Exact $3s$ ($6n$ at $s = 2n$)** | Removes $\log n$ factor and all $\gamma$-dependence |
| **Theorem 1 $\gamma$-knowledge** | Required $\gamma$ as input (cutoff $u < \gamma$) | **Completely $\gamma$-oblivious** | Works simultaneously for all $\gamma \ge 0$ |
| **Theorem 1 discretization** | Grid $M = 4n^2$, $\pm \frac{1}{4n^2}$ grid error | **Exact $1/s$-grid $U = (J + \frac{1}{2})/s$** | **Zero** discretization error |
| **Theorem 1 concentration** | Hoeffding + union bound ($s = \lceil 32\ln(24n^2)/u^2 \rceil$) | **Variance + Cauchy--Schwarz + Jensen only** | Eliminates Hoeffding, union bounds, and $\log n$; proof cut in half |
| **Theorem 1 false-guess UB** | $\frac{4}{\sqrt{n}} + \frac{1}{2n^2}$ | **$\frac{1}{\sqrt{n}} + \frac{1}{\sqrt{2s}}$ ($\frac{3}{2\sqrt{n}}$ at $s = 2n$)** | **$2.67\times$ tighter** error constant |
| **Theorem 1 hit LB** | $\gamma - \frac{4}{\sqrt{n}} - \frac{1}{2n^2}$ | **$2\gamma - \frac{2}{\sqrt{n}} - \frac{1}{\sqrt{2s}}$ ($2\gamma - \frac{5}{2\sqrt{n}}$ at $s = 2n$)** | **$2\times$ larger signal coefficient** ($2\gamma$ vs.\ $\gamma$) |
| **Theorem 2 max erasure flips $k$** | $k \le \frac{1}{20000} e^{-\eps} \sqrt{n}$ (needed $n \ge 10^6$) | **$k \le \frac{1}{5000} e^{-\eps} \sqrt{n}$** (auto $\sqrt{n} \ge 5000$) | **$4\times$ larger $k$**, **$2\times$ larger $\ell$ constant** |
| **Theorem 2 explicit $(c_1', c_2')$** | Implicit $c_1', c_2'$ | **Explicit $c_1' = \frac{\lambda_1 + 1}{2}$, $c_2' = \frac{1}{\sqrt{5000\lambda_2}}$** | Fully transparent dependence on [HMSTY25, §6.2] |
| **Theorem 3A proof & range** | Asymptotic Local CLT (fixed $\eps$, sufficiently large $n$) | **Non-asymptotic Fej\'er kernel (all $\eps > 0$, all $n \ge 1$)** | 100% elementary, zero black-box LCLT; bound $> \min(\frac{1}{10}, \frac{\eps}{20\sqrt{n}})$ |
| **Theorem 3B constants** | $K = \sqrt{128/\eta}$, $C_\eta = \frac{2^{15/4}}{999}\eta^{-3/4}$ | **$K = 8/\sqrt{\eta}$, $C_\eta = \frac{8\sqrt{2}}{999}\eta^{-3/4}$** | $2^{1/4}\times$ tighter via symmetric one-sided Chebyshev |
| **Theorem 3B notation & conditioning** | Overloaded $\eta$ (error tolerance & Laplace noise) | Renamed Laplace noise to $\xi$; explicit $\sigma$-algebra $\mathcal{F}$ | Eliminates notation clash; airtight conditioning |

---

## 2. Detailed Breakdown of Tightening & Simplifications

### 2.1 Theorem 1 (Section 3, Theorem 3.1): Exact Variance-Only Randomized-Threshold Predictor

In `SOLUTION.md`, $\mathsf{G}_{\gamma, n}^F$ sampled $u \leftarrow \{0, \frac{1}{M}, \dots, \frac{M-1}{M}\}$ ($M = 4n^2$), aborted when $u < \gamma$, drew $s = \lceil 32\ln(24n^2)/u^2 \rceil$ samples per estimate so Hoeffding held to error $< u/8$, and compared $|\tilde{\mu}^b - \tilde{\mu}^*|$ against $u/2$. This lost a factor of $2$ on $\gamma$ (from the $u < \gamma$ cutoff), a factor of $4$ on $\Delta(t)$ (from thresholding at $u/2$ with slack $u/4$), an $O(\log n)$ query factor, and discretization/Hoeffding error terms $\frac{1}{2n^2}$.

In `paper.tex`, we observe two structural simplifications that eliminate all of these losses simultaneously:

1. **Exact $1/s$-grid randomized threshold (zero discretization error):**
   Because $F$ is $\{0, 1\}$-valued, the $s$-sample empirical means $\tilde{\mu}^1, \tilde{\mu}^{-1}, \tilde{\mu}^*$ and their gaps $\tilde{\Delta}^b := |\tilde{\mu}^b - \tilde{\mu}^*|$ lie in $\{0, \frac{1}{s}, \dots, 1\}$. Sampling $J \leftarrow \{0, \dots, s-1\}$ uniformly and setting $U := (J + \frac{1}{2})/s$ yields
   $$\Pr_U\bigl[\tilde{\Delta}^b < U < \tilde{\Delta}^{-b} \mid \tilde{\mu}^1, \tilde{\mu}^{-1}, \tilde{\mu}^*\bigr] = \max\bigl(0,\, \tilde{\Delta}^{-b} - \tilde{\Delta}^b\bigr)$$
   **identically**, with zero discretization error.

2. **Variance + Cauchy--Schwarz + Jensen instead of Hoeffding:**
   Conditioned on $t = (i, z, w)$, $\tilde{\mu}^{z_i}$ and $\tilde{\mu}^*$ are independent averages of $s$ i.i.d.\ $\{0, 1\}$-valued variables, so $\mathrm{Var}(\tilde{\mu}^{z_i} - \tilde{\mu}^* \mid t) \le \frac{1/4 + 1/4}{s} = \frac{1}{2s}$.
   - **Upper bound on $\mathbb{E}[\tilde{\Delta}^{z_i} \mid t]$:** By the triangle inequality and Cauchy--Schwarz, $\mathbb{E}[\tilde{\Delta}^{z_i} \mid t] \le \Delta(t) + \frac{1}{\sqrt{2s}}$.
   - **Lower bound on $\mathbb{E}[\tilde{\Delta}^{-z_i} \mid t]$:** By Jensen's inequality on the convex function $|\cdot|$ and the triangle inequality, $\mathbb{E}[\tilde{\Delta}^{-z_i} \mid t] \ge |\mu_t^{-z_i} - \mu_t^*| \ge D(t) - \Delta(t)$.

   Combining these with $\max(0, x) \le x_+$ and $\max(0, x) \ge x$, Parseval's bound $\mathbb{E}[\Delta] \le \frac{1}{\sqrt{n}}$ (proved in one line via $g^2 \le g$ without invoking Popoviciu), and $\mathbb{E}[D] \ge 2\gamma$ gives the general-$s$ bounds:
   $$\Pr\bigl[\mathsf{G}_s^F(I, Z_{-I}, W) = -Z_I\bigr] \le \frac{1}{\sqrt{n}} + \frac{1}{\sqrt{2s}}, \qquad \Pr\bigl[\mathsf{G}_s^F(I, Z_{-I}, W) = Z_I\bigr] \ge 2\gamma - \frac{2}{\sqrt{n}} - \frac{1}{\sqrt{2s}}.$$
   Setting $s := 2n$ yields a uniform, $\gamma$-oblivious $\mathsf{PPT}$ predictor making exactly **$6n$ oracle calls** with false-guess probability $\le \frac{3}{2\sqrt{n}}$ and hit probability $\ge 2\gamma - \frac{5}{2\sqrt{n}}$.

### 2.2 Theorem 2 (Section 4, Theorem 4.1): Drop-In Integration & Explicit $(c_1', c_2')$

- Replacing Lemma 6.3 of [HMSTY25] with $\mathsf{G}_{2n}^F$ (Algorithm 2) cuts the required $\gamma$ threshold by $4\times$, raising the allowable erasure parameter from $k \le \frac{1}{20000} e^{-\varepsilon}\sqrt{n}$ to $k \le \frac{1}{5000} e^{-\varepsilon}\sqrt{n}$ while keeping a comfortable DP-violation margin $\frac{e^\varepsilon - 0.0003}{\sqrt{n}} > 0$ (and $\sqrt{n} \ge 5000$ holds automatically whenever $k \ge 1$, removing the separate $n \ge 10^6$ check).
- The constants $c_1' := \frac{\lambda_1 + 1}{2}$ and $c_2' := \frac{1}{\sqrt{5000\lambda_2}}$ are stated explicitly in terms of [HMSTY25, Section 6.2]'s universal constants $(\lambda_1, \lambda_2)$.
- Explicitly noted that for sufficiently large $n$ and $\varepsilon \le \log^{0.9} n$, $e^{-c_1'\varepsilon} c_2' n^{1/4} \ge 1$, so replacing $\ell$ by $\max(\ell, 1)$ is without loss of generality.
- Preserved the unconditional collision union bound (tightening [HMSTY25, Eq. (14)]) and noted explicitly that the $z_{-I}$ passed to $\mathsf{G}_{2n}^F$ matches the exact marginal distribution of $(I, Z_{-I}, W)$ even on collision events.

### 2.3 Theorem 3A (Section 5.1, Theorem 5.1): Non-Asymptotic Fej\'er-Kernel Proof

- Replaced the asymptotic Local Central Limit Theorem appeal (which required fixed $\varepsilon$ and sufficiently large $n(\varepsilon)$) with a completely self-contained, 6-line **Fej\'er-kernel** proof:
  $$\Pr[|S_m| \le 1] \ge \mathbb{E}[(1 - |S_m|)_+] = \frac{1}{2\pi}\int_{-\infty}^\infty \left(\frac{\sin(t/2)}{t/2}\right)^2 \frac{dt}{(1 + b^2 t^2)^m}.$$
- Because the integrand is strictly nonnegative everywhere, restricting to $|t| \le T := \min(1, \frac{1}{b\sqrt{m}})$ and using elementary rational bounds ($\sin(1/2) \ge 23/48$ and $\int_0^1 e^{-u^2}\,du \ge 26/35$) proves
  $$\left|\mathbb{E}\bigl[F(R, Y_R, W) - F(R, Y_R^{(I)}, W)\bigr]\right| > \min\!\left(\frac{1}{10},\; \frac{\varepsilon}{20\sqrt{n}}\right)$$
  for **every $\varepsilon > 0$ and every $n \ge 1$**. (The exact asymptotic LCLT constant $\frac{\varepsilon}{2\sqrt{2\pi n}}$ is kept as Remark 5.2.)

### 2.4 Theorem 3B (Section 5.2, Theorem 5.4): Tighter Constants, Clean Conditioning & Notation

- **Notation clash resolved:** `SOLUTION.md` used $\eta$ simultaneously for the tolerance $\eta \in (0, 1/2)$ in $p + q \ge 1 - \eta$ and for the Laplace noise vector $\mathrm{Lap}(4/\varepsilon)^{\otimes n}$. Renamed the Laplace noise vector to $\xi$ throughout Section 5.
- **One-sided symmetric Chebyshev:** Exploited the symmetry of $N_A = \sum_{i \in -R} \xi_i \widehat{Y}_i$ around $0$ to halve Chebyshev's tail bound ($\Pr[N_A > a] = \Pr[N_A < -a] \le \frac{\mathrm{Var}(N_A)}{2a^2}$, valid for both continuous and discrete Laplace). This tightens $K$ from $\sqrt{128/\eta}$ to $K = 8/\sqrt{\eta}$ and $C_\eta$ from $\frac{2^{15/4}}{999}\eta^{-3/4}$ to $C_\eta = \frac{8\sqrt{2}}{999}\eta^{-3/4}$.
- **Explicit conditioning $\sigma$-algebra:** Defined $\mathcal{F} := (Y, R, X_R, W, e, \text{Bob's coins})$ and events $E_1, E_2, E_3$ explicitly, avoiding any conditioning ambiguity when averaging Chebyshev's bound over random $d_H \le \tau(m)$.
- **Discrete-Laplace rounding precision:** Clarified the integer rounding condition $\lfloor \ell \rfloor \ge 4\ln(\max(1000, 4/\eta))/\varepsilon$ for the discrete-Laplace tail bound $\Pr[|e| > \ell] < e^{-\lfloor \ell \rfloor/\ell'}$.

### 2.5 Presentation & Bibliographic Polish

- Stripped all internal scratchpad, open-problem numbering, verdict, audit-table, and `verify.py` meta-commentary; structured `paper.tex` as a standalone CRYPTO/TCC-style manuscript with framed algorithm boxes (Algorithms 1 & 2) and a full `tabularx` summary table.
- Verified and corrected bibliographic entries (including full author name **C. Yan** and exact CRYPTO 2025 title *"Computationally Differentially Private Inner Product Protocols Imply Oblivious Transfer"* for `[HMSTY25]`, as well as exact conference details for `[HMST22]`, `[Wul09]`, `[MPR09]`, `[WW06]`, `[MMPRTV10]`, `[MPRV09]`, `[DMNS06]`, `[GMW87]`, `[IL89]`, and `[Kil88]`).

---

## 3. Compilation Report

- **Compiler:** `/opt/homebrew/bin/tectonic paper.tex`
- **Exit code:** `0`
- **Warnings / Errors:** `0` errors, `0` warnings, `0` undefined references/citations, `0` overfull `\hbox`es, `0` `hyperref` PDF-string warnings.
- **Compiled page count:** **15 pages** (`paper.pdf`, 215.7 KiB, 11pt `article`, 1-inch margins).
