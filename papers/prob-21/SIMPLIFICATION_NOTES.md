# Simplification, Tightening, and Typesetting Notes (`paper.tex` / `paper.pdf`)

This document records every mathematical tightening, proof simplification, and typesetting refinement applied when producing the publication-ready COLT/STOC manuscript [`paper.tex`](./paper.tex) and compiled PDF [`paper.pdf`](./paper.pdf) from [`SOLUTION.md`](./SOLUTION.md) and [`REVISION_NOTES.md`](./REVISION_NOTES.md).

---

## 1. Mathematical Tightenings & Proof Simplifications

### 1.1 Theorem 1 (Pure-DP Truncated Sparse PCA SDP Detection)
1. **Elimination of $\log^2(e/\theta)$ from the statistical tail (genuine theorem tightening):**
   - *Before (`SOLUTION.md`):* Applied McDiarmid's inequality under $H_0$ and Hoeffding's inequality under $H_1$, both scaling with the range $B = \Theta(\log(e/\theta))$ and yielding
     $$n \ge C\left(\frac{\min(s^2\log d,\, d)}{\theta^2} + \frac{\log^2(e/\theta)\log(1/\beta)}{\theta^2} + \frac{\log(e/\theta)\log(1/\beta)}{\theta\varepsilon}\right).$$
   - *After (`paper.tex`, Theorem 1):*
     - Under $H_0$, replaced McDiarmid's inequality with **Bousquet's variance-sensitive empirical-process inequality** (`\cite{Bousquet02,BLM13}`). Using the one-line weak-variance bound $\mathrm{Var}_{H_0}(f_M(X)) \le \mathbb{E}_{H_0}[(X^\top M X)^2] = 1 + 2\|M\|_F^2 \le 3$ and a convexity/Jensen uniform lower bound $1 - \mathbb{E}_{H_0}[f_M(X)] \le \frac{3\theta}{40}$ for every $M \in \mathcal{M}_s$, the $\sqrt{n}$ deviation scales with $\sqrt{v_0} = \sqrt{3}$ rather than $B$, while the linear Bousquet term $\frac{7 B \log(3/\beta)}{3n}$ is absorbed into $\frac{\log(1/\beta)}{\theta^2}$ via the identity $\theta\log(e/\theta) \le 1$ on $(0, 1]$ (valid for all $\varepsilon > 0$, even $\varepsilon > 1$).
     - Under $H_1$, replaced Hoeffding's inequality with **Bernstein's inequality** using $\mathrm{Var}_{H_1}(\min(Z_i^2, B)) \le \mathbb{E}[Z_i^4] = 3(1+\theta)^2 \le 12$, likewise absorbing the linear Bernstein term into $\frac{\log(1/\beta)}{\theta^2}$.
     - Replaced $\log d$ by $\log(ed)$ so the bound holds cleanly even at the edge case $d = 1$.
     - *Tightened bound:*
       $$n \ge C\left(\frac{\min(s^2\log(ed),\, d) + \log(1/\beta)}{\theta^2} + \frac{\log(e/\theta)\log(1/\beta)}{\theta\varepsilon}\right),$$
       matching the exact non-private statistical tail $\log(1/\beta)/\theta^2$ with zero $\log(e/\theta)$ overhead.
2. **Tighter, 1-step Gaussian truncation bias lemma (Lemma 3.1):**
   - Replaced the double-integral estimate for $\mathbb{E}[(Z^2 - B)_+]$ with an exact one-step integration by parts $\int_a^\infty (u^2 - a^2)\phi(u)\,du = a\phi(a) - (a^2 - 1)\bar{\Phi}(a)$ combined with the elementary lower Mills' ratio $\bar{\Phi}(a) \ge \frac{a}{a^2+1}\phi(a)$. This sharpens the constant by $2.5\times$ from $2\sigma^2 e^{-B/(2\sigma^2)}$ to $\sqrt{2/\pi}\,\sigma^2 e^{-B/(2\sigma^2)}$ (improving the $H_1$ mean lower bound from $1 + \frac{7}{8}\theta$ to $1 + \frac{19}{20}\theta$).

### 1.2 Theorem 2 (`GSPPM` Estimation)
1. **Cleaner logarithmic factor ($\log(sd/\beta) \to \log(d/\beta)$):**
   - Since $s \le d$ and $T = \max(1, \lceil \frac{1}{2}\log_2(s/2)\rceil) \le \log_2(2d)$, we have $\log((T+2)d/\beta) = O(\log(d/\beta))$, simplifying the privacy sample complexity from $\frac{s(\log s + \alpha^{-1})\log(nd/\beta)\log(sd/\beta)\sqrt{\log(1/\delta)}}{\theta\varepsilon}$ to
     $$\frac{s(\log(es) + \alpha^{-1})\log(nd/\beta)\log(d/\beta)\sqrt{\log(1/\delta)}}{\theta\varepsilon}$$
     (using $\log(es)$ to avoid vanishing at $s = 1$).
2. **Exact final-round sine-angle identity (factor-of-2 sharpening):**
   - Replaced $\sin\angle(\hat{v}, v) \le \frac{\|y-v\|_2}{1-\|y-v\|_2} \le 2\|y-v\|_2$ (requiring $\|y-v\|_2 \le \alpha/2$) with the exact 1-line identity
     $$\|y - v\|_2^2 = (\|y\|_2 - c)^2 + (1 - c^2) = (\|y\|_2 - c)^2 + \sin^2\angle(\hat{v}, v) \ge \sin^2\angle(\hat{v}, v)$$
     (where $c = \langle y, v\rangle/\|y\|_2$), which immediately gives $\sin\angle(\hat{v}, v) \le \|y - v\|_2 \le \alpha$ for all $\alpha \in (0, 1)$.
3. **Cleaner Gaussian norm bound & modular Minkowski Swapping Lemma (Lemma 4.1):**
   - Extracted the non-flat support swapping inequality (both $k \le s$ correlation lower bound and $k = s$ missed-support injection bound via $\pi' : S \setminus \hat{S} \hookrightarrow \hat{S} \setminus S$) as a clean standalone Lemma 4.1.
   - Kept the additive Laurent--Massart Gaussian norm bound $\sigma_t(\sqrt{k_t} + \sqrt{2\log(10(T+2)/\beta)})$ rather than multiplying $\sqrt{k_t}$ and $\sqrt{\log(\cdot)}$, making dominance by the peeling error immediate.
   - Explicitly highlighted that `GSPPM` is oblivious to $(\theta, \alpha)$.

### 1.3 Corollary 2.1 (Pure $\varepsilon$-DP `GSPPM`)
1. **Elimination of the $\log s$ factor via dual-geometric batching (genuine tightening):**
   - *Before (`SOLUTION.md`):* Used the same batch schedule $m_t \propto \frac{3}{8}\cdot 4^{-t} + \frac{1}{2T}$ as Theorem 2 and stated a $\tilde{O}$ bound (hiding a $\log s$ factor from $1/T$).
   - *After (`paper.tex`, Corollary 2.1):* Because the round-$t$ pure-DP peeling condition requires $m_t \gtrsim s\sqrt{k_t} B_t\log(d/\beta)/(\theta\varepsilon)$ with $\sqrt{k_t}$ growing geometrically as $2^t$ (while the statistical term decreases as $4^{-t}$), replacing $\frac{1}{2T}$ with the reverse-geometric weight $\frac{1}{4}\cdot 2^{-(T-1-t)}$ gives a valid disjoint partition ($\sum_t (\frac{3}{8}\cdot 4^{-t} + \frac{1}{4}\cdot 2^{-(T-1-t)}) < 1$) with $m_t = \Omega(\frac{\sqrt{k_t}}{\sqrt{s}} n)$ in every round. This cancels $\sqrt{k_t}$ identically and eliminates the $\log s$ factor completely, yielding the explicit (non-$\tilde{O}$) bound
     $$n \ge C\left(\frac{s^2\log(d/\beta)}{\theta^2} + \frac{s\log(d/\beta)}{\theta^2\alpha^2} + \frac{s^{3/2}\log(nd/\beta)\log(d/\beta)}{\theta\alpha\varepsilon}\right).$$
2. **Tighter Gamma tail for $\ell_2$-ball Laplace noise:**
   - Used the exact sub-exponential Gamma tail $k_t + 2\sqrt{k_t\tau} + 2\tau$ rather than $O(k_t \tau)$, keeping the $\ell_2$-Laplace term strictly dominated by the peeling term.

### 1.4 Corollary 2.2 (`Hybrid-GSPPM` / `DenseWarmStart` for $\sqrt{d} < s \le d$)
1. **Self-contained Algorithm 3 block & conditional-Gaussian error analysis:**
   - Typeset the 4-stage hybrid procedure as a standalone ruled algorithm (`Algorithm 3: Hybrid-GSPPM`).
   - Made the orthogonal regression decomposition $X_i = z_i a_r + Y_i$ ($Y_i \perp z_i$, $\mathrm{Cov}(Y_i) \preceq 2 I_d$) completely self-contained by noting that $W_r = \frac{1}{m}\sum_{i \in E_r} z_i Y_i$ is *exact Gaussian* conditioned on $z = (z_i)_{i \in E_r}$, yielding a direct Laurent--Massart proof of both $\|e_{\mathrm{stat}}^{(r)}\|_2$ and $|\langle e_{\mathrm{stat}}^{(r)}, v \rangle|$.
   - Explicitly accounted for the complete union-bound failure budget across all stages ($\frac{\beta_0}{3} + \frac{\beta_0}{6} + \frac{\beta_0}{4} = \frac{3}{4}\beta_0 < \beta_0$).

### 1.5 Theorem 3(a)–(b) (Lower Bounds and Exponential-Time Upper Bounds)
1. **Log-free $\delta$ regime in Theorem 3(a) (genuine tightening):**
   - *Before (`SOLUTION.md`):* Required $\delta \le c_0 \frac{\varepsilon^2\alpha^2}{s\log^2(s/(\varepsilon\alpha))}$.
   - *After (`paper.tex`, Theorem 3(a)):* Relaxed to the **log-free** condition $\delta \le c_0 \frac{\varepsilon^2\alpha^2}{s}$ (e.g., $c_0 = 10^{-2}$), proved in two lines via the elementary bound $r\log(1/r) \le e^{-1}$ applied to $r = \varepsilon\alpha/s$ and $r = \varepsilon\alpha$.
2. **Explicit sign-orientation verification and sharper constant in Theorem 3(a):**
   - Proved explicitly that orienting $\hat{v}_1 \ge 0$ and projecting onto $\|z\|_2 \le 1/2$ yields $\|\hat{u} - u\|_2 \le \sqrt{2}\sin\angle(\hat{v}, v)$ deterministically across *both* cases $\langle \hat{v}, v(u)\rangle \ge 0$ and $\langle \hat{v}, v(u)\rangle < 0$ (improving the previous $2\sin\angle(\hat{v}, v)$ bound and closing the potential $\langle \hat{v}, v(u)\rangle < 0$ edge case).
3. **Tighter Theorem 3(b) detection and full $\alpha \in (0, 1)$ estimation coverage:**
   - Removed the $\log^2(e/\theta)$ factor from the exponential-time detection bound via Bousquet's inequality and Bernstein's inequality (mirroring Theorem 1).
   - Extended the normalized pairwise tournament statement cleanly to all $\alpha \in (0, 1)$ (via $\alpha' = 1/5$ when $\alpha \ge 1/4$) and noted explicitly that the linear Bernstein term is absorbed into $O(\frac{\log(|\mathcal{N}|/\beta)}{\theta^2\alpha^2})$.

---

## 2. Preserved Attributions, Scope, and Open Frontiers

- Preserved all accurate prior-work attributions (`\cite{KPST26}` COLT'26 Thms. 3/6/7 and $k$-RCS, `\cite{LKJO22}` NeurIPS'22 with exact $e^{\Theta(1/\theta^2)}$ / $d/(\theta^2\varepsilon)$ caveat, `\cite{CWZ23}` Score Attack, `\cite{CXZ24}`, `\cite{GWWL18}`, `\cite{YZ13}`, `\cite{Kum26}`, `\cite{BB19}`, `\cite{DKWB19}`, `\cite{GH22}`, `\cite{CWZ21}`, `\cite{ASZ21}`, `\cite{BS16}`, `\cite{DR19}`, `\cite{MT07}`, `\cite{SU17}`, `\cite{ZWJ14}`, `\cite{KKMR22}`, plus `\cite{Bousquet02,BLM13,LM00,Ver18,DMNS06,JL09}`).
- Preserved the exact remaining open window $\frac{1}{s} \ll \frac{\varepsilon}{\theta} \ll 1$ for $\sqrt{d} \ll s \ll d$, its two-branch gap ratio, and both concrete instances $(s = d^{0.6}, \varepsilon = d^{-0.4})$ and $(s = d^{2/3}, \varepsilon = d^{-1/3})$.
- Stripped all internal scratchpad, verdict, audit, and `verify.py` meta-commentary so `paper.tex` reads as a clean, standalone COLT/STOC manuscript.

---

## 3. Build & Verification Report

- **Compiler:** `/opt/homebrew/bin/tectonic paper.tex`
- **Exit code:** `0`
- **Compiled PDF:** [`paper.pdf`](./paper.pdf) (`288.5 KiB`)
- **Compiled page count:** **24 pages** (Title + Abstract on p. 1; Section 1 & Table 1 on pp. 2–5; Section 2 on p. 6; Section 3 / Algorithm 1 / Theorem 1 on pp. 7–10; Section 4 / Algorithms 2–3 / Theorem 2 & Corollaries 2.1–2.2 on pp. 11–17; Section 5 / Theorem 3 on pp. 17–21; Section 6 on p. 22; 24 References balanced across pp. 23–24).
- **Diagnostics:** Zero undefined references, zero undefined citations, zero `xdvipdfmx` warnings, zero overfull `\hbox`es above `1pt` (only a single `0.93pt` sub-pixel line).
- **Files modified/created:** Strictly `paper.tex`, `paper.pdf`, and `SIMPLIFICATION_NOTES.md` inside `prob-21/`; no other files were touched.
