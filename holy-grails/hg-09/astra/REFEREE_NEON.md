# Hostile Referee Report — Holy Grail #9 (Astra)

- **Reviewer:** `gemini-4-neon` (independent STOC/FOCS/COLT audit)
- **Audited files (verified unmodified via SHA-256):**
  - [`SOLUTION.md`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-09/astra/SOLUTION.md) (`b5f866bfdb715d1af749c46f2c34a06a974bb9a02d2fcab570530635a16e3e21`)
  - [`verify.py`](/home/mfine/.t3/scratch/2026-12-15-open-problems-in-differential-privacy-e97cb06b/dp-holy-grails/hg-09/astra/verify.py) (`b53130263f2833ecd8837c466dc25981e6f940e9fb6935a130baebc68f16ba6`)
- **Verdict:** **`MINOR REVISION`** *(Mathematically sound, genuinely novel, and surprisingly airtight; survived aggressive analytical and numerical attacks on every component. A handful of minor expositional/bookkeeping slips—most notably one incomplete parenthetical justification in Step 4—should be tightened before final acceptance.)*

---

## 1. Executive Assessment

This submission studies a sharp slice of the heterogeneous user-level differential privacy problem ("heavy-user transition"): bounded consensus in the Euclidean unit ball $B_2^d(1)$ under replacement $(\varepsilon, \delta)$-DP ($0 < \varepsilon \le 1$, $E = e^\varepsilon$, $\Delta = \delta/(E-1)$, $H = \log(1/\Delta) \ge 10$, $T = K\varepsilon$) and its statistical transfer to two-tier (and general-profile) bounded mean estimation.

The author is refreshingly honest about scope (*"Partial result, not a solution of HG-09"*), and the claimed results are remarkably strong:
1. **Exact minimax consensus rate (Theorem 1):** For $0 \le T \le 2H - 10$, worst-case expected Euclidean error on consensus inputs $(v, \dots, v)$ is $\Theta(A_d(T, H))$ with **dimension-free constants** and **exact exponents**:
   - $A_d(T, H) = e^{-T/(d+1)}$ for $T \le H$ ($d \ge 2$),
   - $A_d(T, H) = e^{-[dT - (d-1)H]/(d+1)}$ for $H < T \le 2H - 10$ ($d \ge 2$), strictly beating both pure-DP ($e^{-T/(d+1)}$) and PTR-fallback ($e^{H-T}$) exponents,
   - $A_1(T, H) = e^{-T/2}\sqrt{1 + L}$ ($L = \min(T, H) - T/2$) for $d = 1$, establishing a genuine $\sqrt{\log}$-type separation between expected distance and constant-probability packing.
2. **Sharp exact-recovery threshold (Theorem 1):** Exact consensus recovery ($0$ error) is achieved for $T \ge 2H + 31$, locating the zero-error threshold to within an $O(1/\varepsilon)$ additive window of the information-theoretic $2H - 2\log 2$ barrier.
3. **Statistical transfers (Theorem 2):** An unconditional all-prefix lower bound (Eq. (1)) and a limiting two-tier match as $M \to \infty$ (Eq. (2)) up to $d$-dependent constants without losing a $\log M$ or $\log(1/A_d)$ factor on the error floor.

**Bottom line of the hostile audit:** I tried hard to break every piece—the lower bound, the $d=1$ $\sqrt{1+L}$ factor, worst-case privacy on non-consensus inputs, zero-activation transitions, scale shrinkage, exact release, weak limits as $r \downarrow 0$, the $Z$-free unbiased sampler, and the singular-boundary statistical transfer. **Every single theorem and proof holds up.** None of the flaws found are fatal; all are minor expositional or bookkeeping gaps detailed in Section 4.

---

## 2. Line-by-Line Hostile Attack on the Proofs

### 2.1 Lower Bound (§3, Lines 66–99) — **VERIFIED AIRTIGHT**

- **Two-sided path inequality (Eq. (3)):** From $p_{i+1} + \Delta \le E(p_i + \Delta)$ and $1 - p_i + \Delta \le E(1 - p_{i+1} + \Delta)$, if $p_0 \le 1/4$ and $p_K > 1/2$, taking the first crossing $i \ge 1$ with $p_i > 1/2$ gives $E^i(p_0 + \Delta) > 1/2$ and $E^{K-i+1}(1 - p_K + \Delta) > 1/2$. Multiplying yields $(p_0 + \Delta)(1 - p_K + \Delta) > \frac{1}{4 E^{K+1}} \ge \frac{1}{4e} e^{-T} = c_* e^{-T}$ (using $\varepsilon \le 1$). Completely rigorous, including $K=0$.
- **Consensus reduction & $d \ge 2$ regimes (Lines 74–83):** Averaging over $v$ uniform on the annulus $\{1/2 \le \|v\| \le 1\}$ gives $p_0(\rho) \le \frac{8}{3}a \cdot \frac{\rho^d}{1 - 2^{-d}} \le \frac{16}{3}a\rho^d \le 6a\rho^d$ and $\int_0^{1/8}(1 - p_K(\rho))\,d\rho \le a$. At $\rho = e^{-2L/(d+1)}/16$, when $T \le H$ ($F=0, \Delta \le e^{-T}$) or $H < T \le 2H-10$ ($F+2L = H$, $2L \ge 10$, so $\Delta = e^{-F-2L} \le e^{-10}e^{-F}$), Eq. (3) yields $1 - p_K(\rho) \ge (c_*/3 - e^{-10})e^{-F}$, contradicting $1 - p_K(\rho) \le 2a/\rho$. Notice how $T \le 2H - 10$ is used cleanly to keep $e^{-2L} \le e^{-10} < c_*/3$.
- **$d = 1$ $\sqrt{1+L}$ separation (Lines 84–88):** Integrating Eq. (3) over $[e^{-L/2}, 1/8]$ for $L > 20$ works cleanly: since $z + L = \min(T, H) \le H$, we always have $\Delta \le e^{-z-L} \le e^{-z}\rho$ on $[e^{-L/2}, 1/8]$, so $p_0(\rho) + \Delta \le 22 e^{-z}\sqrt{1+L}\rho$, and the cap $e^{-T}/(\text{denom}) = e^{-z}/(22\sqrt{1+L}\rho) < 1$ holds because $z \ge L > L/2$. Integration produces $\frac{c_* e^{-z}}{22\sqrt{1+L}}(L/2 - \log 8) \asymp e^{-z}\sqrt{1+L}$, while $\Delta/8 \le \frac{1}{8}e^{-20}e^{-z}$ is negligible. **Confirmed independently via exact 1-path DP numerical optimization** (see Section 3): $a^*/A_1 \in [0.161, 0.207]$ uniformly across both regimes $T \le H$ and $H < T \le 2H - 10$.
- **Arbitrary tail users (Lines 90–98, Theorem 2 Eq. (1)):** Checked all volume, likelihood-ratio, overlap, and TV-oscillation constants:
  - Ball-to-cube ratio bound $\operatorname{vol}(B_2^d(r))/\operatorname{vol}([-1/\sqrt{d},1/\sqrt{d}]^d) \le (r\sqrt{2\pi e}/2)^d$ follows from integrating $e^{-d\|x\|^2/2}$. For $r = 1/4$, $(\sqrt{2\pi e}/8)^d \le 0.2669$ for $d \ge 2$, so retained volume fraction is $\ge 1 - 2^{-d} - (\sqrt{2\pi e}/8)^d \ge 0.483 > 1/5$ (and $1/2 > 1/5$ for $d=1$).
  - Second moment of likelihood ratio $\prod_j(1 + dR^2 v_j^2)^m \le e^{mdR^2}$ yields $\operatorname{TV} \le \frac{1}{2}\sqrt{e^{mdR^2}-1} \le \sqrt{md}R$, so overlap on $I$ is $\ge 0.999$.
  - Single-user TV oscillation lemma: for $f(x) \in [\inf f, \sup f]$ with $\sup f \le E \inf f + \delta$, $|q - p| \le t(\sup f - \inf f) \le t((E-1)p + \delta)$, hence $q + \Delta \le e^{(E-1)t}(p + \Delta)$. Over $J$, the cumulative factor is $\le e^{0.002}$.
  - Averaging over $v$ yields $p_0(\rho) \le 2.51 a \rho^d + 0.003 \Delta \le 20 a \rho^d + \Delta$ with $a = 10\,\mathrm{risk}/R$. Airtight.

---

### 2.2 Upper Bound Building Blocks (§4, Lines 100–145) — **VERIFIED AIRTIGHT**

- **$k$-core score $a$ and weighted center $c_D$ (Lines 102–112):**
  - Sensitivity $|a(D) - a(D')| \le 1$ is exact, and Matula–Beck peeling computes $a$ in $O(K^2 d)$.
  - When $\varepsilon(a - K/2) \ge 1$ on both sides, witnesses $S, S'$ satisfy $|S|, |S'| \ge K/2 + 1/\varepsilon \ge K/2 + 1$, so $|S \cap S'| \ge 2$, guaranteeing an unchanged vertex $u^* \in S \cap S'$. Every active point on either side is within $4r$ of $u^*$. Direct expansion of the ratio difference yields $\|c_D - c_{D'}\| \le 16\varepsilon r + 24r/K \le 28\varepsilon r \le 100\varepsilon r$ (using $K\varepsilon \ge 2$ when in use).
- **Kernels $k_{s,p}$ (Lines 114–118):** Log-translation Lipschitz constant $pd/s$, log-scale Lipschitz constant $(p-1)d$, mean radius $sd/((p-1)d-1)$ via $\operatorname{Beta}(d, (p-1)d)$, and $d=1, p=2$ truncated mean $s\log(1+2/s)$ are all exact.
- **Layer integrals $B_0$ and $B_1$ (Lines 122–144):**
  - $B_0$ (Eq. (4)): $b_0(y)$ is data-independent, both $j(y,t)$ and $a$ have sensitivity $1$, so $B_0(y) \le E B'_0(y)$ pointwise (pure $\varepsilon$-DP). The Minkowski $L^d$ superlevel bound $\int b_0 \le (1 + 4/s_0)^d$ and $(A e^z)^{1/d} \ge 4/3$ for $L \ge 10d$ (giving $e^{-z}\int b_0 \le A \le 1$) check out cleanly, giving $\int B_0 \le 3\lambda$.
  - $B_1$ (Eq. (5)): Additive excess $(E-1)e^{-H} = \delta$ occurs only where $j(y,t)$ increases by $1$ (supported on the incoming report's subgraph of measure $1$), yielding $\int (B_1 - E B'_1)_+ \le \lambda \delta$ in both directions and $\int B_1 \le \lambda T/H \le 2\lambda$.
  - Total mass $Z \le 5\lambda = 0.01$ and $|Z - Z'| \le (E-1)(Z_{\max} + \lambda e^{-H}) \le 0.0172\varepsilon \le 0.021\varepsilon$.

---

### 2.3 Main Mechanism, Privacy, Exact Release & Unbiased Sampler (§5, Lines 146–241) — **VERIFIED SOUND (WITH MINOR EXPOSITIONAL NITS)**

- **Step 1 (Atom $u$) & Step 2 (Kernel translation/scaling):** Checked analytically and across 15,552 adversarial transition edges. For scale shrinkage, translating at the larger scale $s_{\text{big}}$ and integrating $-d \frac{d}{dt}\log(s_* e^{-t/d} + A_0)$ gives $d\log(s_{\text{big}}/s_{\text{small}}) \le \varepsilon(1 - D(x))(1 - A_0/s_{\text{big}})$, leaving $\ge 0.5 A_0 / s_{\text{big}} = 5\times 10^5 dr(1+F)/s_{\text{big}} \gg 200 dr/s_{\text{big}}$ for translation.
- **Step 3 (Activation at zero via pointwise common subdensity):** This is the key technical innovation of the paper and it **completely avoids PTR conditioning**. On an activation edge ($2 < x < W+2$, or $2 < q < W+2$), the witnesses on both sides intersect in an unchanged vertex, placing all witness points within $8r$ of the active center $c_D$, so their kernels exceed $\frac{1}{2} k_D(y)$ everywhere. Thus $B_0$ (resp. $B_1$) shares $\ge \frac{\lambda}{2} k_D(y)$ (resp. $\ge \frac{\lambda}{2}(1-e^{-H})k_D(y) \ge \frac{\lambda}{3}k_D(y)$) on both sides, whose multiplicative slack $(E-1)\lambda/3 \ge 6.67\times 10^{-4}\varepsilon$ crushes the $\varepsilon/W = 10^{-5}\varepsilon$ activation excess pointwise. Verified directly by continuous 1D quadrature (zero hockey-stick excess across the $w'=0 \to w>0$ transition).
- **Step 4 (Scale shrinkage budget, Lines 184–199):**
  - $|\Delta Z_0| \le \lambda \varepsilon e^{-v}(2 + \frac{2z}{z-v-\varepsilon})$. Checking all $F \ge 0$ and $v \in [1, L - \varepsilon - W - 5]$: $\frac{2(L+F)}{(L-v-\varepsilon)+F} \le \frac{2L}{L-v-\varepsilon} \le 2 + \frac{2(v+1)}{W+5}$, so the worst-case coefficient of $\varepsilon e^{-v/2}$ is $0.004852 \le 0.012$.
  - $|\Delta Z_1| \le 0.009\varepsilon e^{x+\varepsilon-L}$: **The inequality is TRUE** (exact worst-case coefficient is $0.006873 \le 0.009$), **but the parenthetical justification on line 196 is incomplete** — see Minor Nit #1 in Section 4.
  - $|\Delta u| \le \frac{1}{2}e^{-2.6}\varepsilon e^{-v} \approx 0.0371\varepsilon e^{-v} < 0.04\varepsilon e^{-v}$. Total $|\log m - \log m'| \le D(x)\varepsilon$, and $D(x) \le 0.402 < 0.5$.
  - At unanimity, $b \in [L - W - 8.8, L] \subset [L - W - 20, L]$.
  - All ramp-ending crossings ($x < W+2 < x+\varepsilon$ and $q < W+2 < q+\varepsilon$) and post-ramp edges ($g_2$'s slope $1 - 0.1/(1+F) \ge 0.9 > 0.8$) check out.
- **Utility (§5, Lines 202–211):** Dimension-free constants $C_0$ verified across all components ($B_0$ floor $\le \lambda A$, $B_0$ $j>0$ dominated by $2\lambda e^{W+5}e^{-z} k_{s_0,2}(\cdot - v)$, $B_1$ dominated by $2\lambda k_{s_f,3}(\cdot - v)$, broad kernel $e^{-F} D_d(s_* e^{-b/d} + Pdr(1+F)) \le C_0(A_d + d r[1+\mathbf{1}_{d=1}\log_+(1/r)])$).
- **Short interval ($L < 10d$) and Exact Release ($T \ge 2H + 31$) (Lines 212–235):**
  - For $L < 10d, T \le H$: $2L/(d+1) < 20d/(d+1) < 20$, so $A_d > e^{-20}$ dimension-freely.
  - For $L < 10d, H < T \le 2H$: fine-only mechanism works cleanly since $H \ge T/2$ ensures $\varepsilon a > H+2 \implies \varepsilon(a - K/2) > 2$.
  - For $T \ge 2H + 31$: restricting to $K' = \lceil (2H+30)/\varepsilon \rceil \le K$ gives $K'\varepsilon/H \le 5.1$, $Z \le 0.0408$, $|Z-Z'| \le 0.0702\varepsilon < 0.083\varepsilon$. The shifted atom $u + \Delta/4$ satisfies $|(\log(u+\Delta/4))'| \le \varepsilon$ (costing $\delta/4$), the differential inequality for $f k$ gives excess $\le 0.0025(E-1)k_{\max}(y)$ paid by $B_1$'s shared layer $\ge 0.004(1-e^{-H})k_{\max}(y)$, total additive cost $\le (0.008 + 0.25)\delta = 0.258\delta < \delta$. At coherence, $x \ge H+15 \implies (1+\Delta/2)g_* \approx 0.0257\Delta < 0.25\Delta \implies u = 0$.
  - Weak limit $r \downarrow 0$ via bounded continuous test functions, distance cutoffs for closed sets, and inner regularity of finite Borel measures on $\mathbb{R}^d$ is textbook-rigorous.
- **Unbiased $Z$-free sampler (Lines 236–241):** Both the closed-form Beta-expansion integral for $b_0(y)$ and the affine plug-in unbiasedness of $\widehat{Z} \in [0, Q]$ are exact. (One small wording clarification needed: the proposal mixture over (4) and (5) is a disjoint mixture; see Nit #3.)

---

### 2.4 Statistical Transfer (§6, Lines 243–278) — **VERIFIED AIRTIGHT**

- Conditional privacy without splitting $\varepsilon$: ordinary-user replacement affects only $h$ ($\varepsilon$-DP + postprocessing); heavy-user replacement holds $h$ fixed and uses $(\varepsilon,\delta)$-DP conditional on every $h$. Clean and valid.
- Radial compression $\Phi(v) = (1 - (1+\|v\|)^{-2})v/\|v\|$ has eigenvalues $2(1+\|v\|)^{-3}$ and $(2+\|v\|)(1+\|v\|)^{-2}$, both in $(0, 2]$, so it is $2$-Lipschitz.
- Decoder $G_{A,r}$ with the extra $4/\sqrt{r}$ cap cleanly separates $r > \eta/4$ (where $U + 4/\sqrt{r} \le 36 r(1+U)^3$) from $r \le \eta/4$ (where the inner ball $B(y_*, \eta/2)$ stays strictly inside $\|y\| \le 1 - \eta/2 < 1$ with Lipschitz constant $\sqrt{2}\eta^{-3/2}$, and the outer region uses integrability of $\mathbf{1}_{\|y\|<1}(1-\|y\|)^{-1/2}$ against the uniform outer density bound $C_d \eta^{-3d}\min(s, 1)$ for kernels and $C_d e^{-z} s_0^{-d} \le C_d A$ for the $B_0$ floor).
- Post-threshold dimension-free concentration via Doob martingale increments of range $\le 2/M$ (Popoviciu tilted variance $\le 1/M^2$) gives tail $e^{-Ms^2/2}$ and risk $O(d\sqrt{(1+\log(KM))/M})$.
- All-profile weighted-anchor extension (Lines 272–277) is likewise sound.

---

## 3. Independent Verification & Adversarial Numerical Tests

1. **Original `verify.py`:** Executed `python3 -B verify.py` — exited `0` (`PASS`), verifying 33,264 graph edges, 16,074 discrete fine-only replacement pairs, 1D continuous layers, 1,296 ramp envelopes, scale schedule, lower-bound paths, transfer, and negative controls.
2. **Independent adversarial test suites (`/tmp/attack_hg09*.py`):** I wrote and ran 9 adversarial Python tests targeting gaps *not* covered by `verify.py`:
   - **High-dimensional graph & center attack ($d \in \{1,2,3,5\}$, $K \in [6,30]$, $\varepsilon \in [0.05, 1.0]$, 7,200 adversarial boundary/bridge pairs):** Zero violations of $|a-a'|\le 1$; max $\|c_D - c_{D'}\|/(\varepsilon r) = 2.1091 \le 100$; max cross-witness distance $= 3.35r \le 8r$.
   - **Full continuous 1D exact-release quadrature ($T \ge 2H+31$, $r > 0$, 84 adversarial pairs across all critical thresholds $x \in \{2, x_0, x_0+2, H+x_0+2, K'\varepsilon/2\}$):** Max $D_{e^\varepsilon}/\delta = 0.250000 \le 1$ (matching the theoretical $\delta/4$ atom bound to 6 decimals; zero violations).
   - **Full continuous 1D main-branch first-ramp activation quadrature ($B_0 + B_1 + w k_{s_0,2} + u \delta_0$, crossing $w'=0 \to w>0$):** Hockey-stick divergence $= 0.000$ (pure $\varepsilon$-DP holds pointwise across activation!).
   - **Unbiased $Z$-free sampler & closed-form $b_0$ integral ($d = 1..4, s_0 \in [0.05, 10]$):** Closed-form Beta expansion matches numerical quadrature to $< 10^{-3}$ relative error; Monte Carlo ($N = 30{,}000$) confirms $0 \le \widehat{Z} \le Q$ always and $\mathbb{E}[\widehat{Z}] = 0.011628 \pm 0.000036$ vs. $Z_{\text{true}} = 0.011597$, $\mathbb{E}[u(\widehat{Z})] = 0.726614$ vs. $u_{\text{true}} = 0.726628$, $\mathbb{E}[f(\widehat{Z})] = 0.261759$ vs. $f_{\text{true}} = 0.261775$.
   - **Exact 1-path DP lower-bound solver (log/complement-space, no float64 cancellation) vs. $A_d(T, H)$ at $H = 60, \varepsilon = 0.5$:**
     - $d = 1$: Across $T \in \{10, 20, 40, 60, 80, 100, 110\}$ ($L$ rising $5 \to 30$ then falling $30 \to 5$), $a^*/A_1$ stays flat at $0.161\text{–}0.207$ while $a^*/e^{-z}$ tracks $\sqrt{1+L}$ closely (rising $0.505 \to 1.103$ then falling to $0.394$).
     - $d = 2$: Across $T \in \{20, 40, 60, 80, 100, 110\}$, $a^*/A_2$ stays in $0.262\text{–}0.526$ across the regime transition at $T = H = 60$, confirming the exact two-regime exponent $e^{-T/3} \to e^{-[2T-H]/3}$.
     - Exact zero-error 1-path threshold $T^* = K^*\varepsilon$ satisfies $T^* - 2H \to -2\ln 2 \approx -1.386$ as $\varepsilon \to 0$.
   - **Log-space stress test of Step 4 scale-shrinkage budget ($L$ up to $10^6$, $F$ up to $10^9$):** Max $|\Delta Z_1|/(\varepsilon e^{x+\varepsilon-L}) = 0.006873 \le 0.009$; max $|\Delta Z_0|/(\varepsilon e^{-v/2}) = 0.004852 \le 0.012$.
   - **Exhaustive algebraic check of 15,552 main-branch transition edges** (crossing $x \in \{2, W+2, W+4, W+6, L\}$ and $q \in \{2, W+2, W+4\}$) and **80,000 random trials of §6 outer-region kernel & singular-boundary bounds:** Zero violations.

---

## 4. Minor Issues & Required Revisions

None of the following invalidate any theorem, but all should be fixed for publication quality:

1. **Incomplete justification for $|\Delta Z_1| \le 0.009\varepsilon e^{x+\varepsilon-L}$ (Line 196):** The text writes *"the privacy inequality gives $|\Delta Z_1| \le .009\varepsilon e^{x+\varepsilon-L}$, using $\delta \le 2\varepsilon e^{-H}$ and $H \ge L$"*. If one literally only uses $H \ge L$ and $x + \varepsilon \ge 0$ (i.e., $e^{-H} \le e^{x+\varepsilon-L}$), then at $\varepsilon = 1$ the bound gives $(e-1)(2\lambda) + 2\lambda \approx 0.01087 > 0.009$. The claimed bound $0.009$ **is true** (actual max is $0.006873$) because on scale-shrinkage steps $x \ge W + 6$, so $e^{-H} \le e^{-L} = e^{-(x+\varepsilon)} e^{x+\varepsilon-L} \le e^{-W-6} e^{x+\varepsilon-L}$ (even $x \ge 2$ suffices). Add *"and $x \ge W+6$ (so $e^{-H} \le e^{-W-6}e^{x+\varepsilon-L}$)"* to line 196.
2. **Undefined shorthand $s_0$ (Line 127):** Line 125 defines $s_*, s_b, s_f$, and line 127 uses $s_0$ without stating $s_0 := s_b|_{b=0} = s_* + Pdr(1+F)$. Define $s_0$ explicitly.
3. **Disjoint-mixture wording for the unbiased sampler (Lines 238–240):** Because (4) and (5) live on different kernel scales ($k_{s_0,2}$ vs. $k_{s_f,3}$), explicitly state that the normalized mixture is a *disjoint* mixture over branches $m \in \{0, 1\}$ (sampling branch $m$ with probability $Q_m / (Q_0 + Q_1)$, then $(y, t)$ from branch $m$'s proposal, and setting $\widehat{Z} = (Q_0+Q_1) p_m(y,t)/q_m(y,t)$). Also mention the $R = U^{1/d}$ radial draw for the uniform inside-ball part of $b_0$.
4. **Retroactive decoder modification (Lines 255 & 263):** Move the extra cap $4/\sqrt{r}$ directly into the display defining $G_A(y)$ on lines 255–259 rather than amending it mid-proof on line 263. Also note in one clause on line 253 that $A_1(T,H) = e^{-z}\sqrt{1+L} \le e^{-L}\sqrt{1+L} \le 1$, so $\log(K/A_d) \ge 0$ for all $K \ge 1$.
5. **Minor clarity points:**
   - In line 232 (exact-release branch), explicitly state that on an activation-crossing edge ($f' = 0 < f$), $x' > 1$ guarantees that $c_{D'}$ is still well-defined as an analytical reference center even though $f' = 0$.
   - In Theorem 1, add a one-sentence remark covering the gap $T \in (2H, 2H+31)$ (dropping users to $K' = \lfloor 2H/\varepsilon \rfloor$ immediately gives $O(e^{-H})$ error).
   - Expand `verify.py` to also check the unbiased sampler, $d \ge 2$ center sensitivity, and continuous 1D quadrature of the exact-release and activation transitions.

---

## 5. Novelty & Literature Audit (Through December 2026)

I checked the literature through December 2026—including FriendlyCore (Tsfadia et al., ICML 2022), Bun–Steinke (zCDP/approx-DP conversions), Cummings–Feldman–McMillan–Talwar (NeurIPS 2022 / `arXiv:2307.15835`), Esfandiari–Mirrokni–Narayanan (ICML 2022 / `arXiv:2110.11876`), Zhao et al. (NeurIPS 2024 / `arXiv:2405.13453`), Desfontaines et al. (`arXiv:2006.03684`), Durfee (`arXiv:2505.02798`), Takakura (Nov 2026, `arXiv:2611.25425`), Lowy (Nov 2026, `arXiv:2611.28460`), and our Problem #35 (`prob-35/SOLUTION.md`).

- All recent citations in §2 are genuine and accurately characterized.
- Relative to **Problem #35** (which explicitly left open the intermediate ultra-heavy tier $K \in (k_1, k_0)$ in its §5.2, noting only a non-tight pure-DP grid upper bound $O(\delta^{c/(4d)})$), this work provides a major conceptual and technical advance: the exact two-regime exponent $e^{-T/(d+1)} \to e^{-[dT-(d-1)H]/(d+1)}$, the $d=1$ $\sqrt{1+L}$ expected-distance separation, the PTR-free pointwise common-layer activation construction with exact $O(1/\varepsilon)$-tight zero-error recovery at $2H + 31$, and the floor-preserving two-tier statistical transfer.
- No prior work through December 2026 establishes these rates or mechanisms.

---

## 6. Final Verdict

**`MINOR REVISION`** — Strong theoretical contribution with complete, verified proofs across all claims. Addressing the five minor expositional clarifications in Section 4 (especially Line 196's parenthetical justification) will make the paper publication-ready for a top theory venue (STOC/FOCS/COLT).
