# Simplification & Tightening Notes (`paper.tex` / `paper.pdf`)

This note documents all mathematical tightenings, proof simplifications, edge-case fixes, and publication-typesetting improvements made when producing [paper.tex](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-09/paper.tex) and [paper.pdf](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-09/paper.pdf) from [SOLUTION.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-09/SOLUTION.md) and [REVISION_NOTES.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-09/REVISION_NOTES.md).

---

## Compiled Build Summary

- **Compiler:** `/opt/homebrew/bin/tectonic paper.tex` (Tectonic 0.16.9)
- **Exit code:** `0`
- **Compiled page count:** **19 pages** (cleanly balanced; zero orphan trailing reference pages)
- **Warnings / errors (final pass):** **0** errors, **0** undefined references, **0** undefined citations, **0** overfull `\hbox` warnings, **0** `hyperref` PDF-string warnings.

---

## Theorem-by-Theorem Tightenings & Simplifications

### 1. Lemma 1.3 (Unified Two-Sided Group Privacy)
- **Unified both directions in 2 lines:** Combined the upper group-privacy bound (used in Theorem 4 Step 1 and Proposition 4.2) and the lower tail bound (used in Theorem 1) into a single elementary lemma:
  $$p_0 \le e^{k\varepsilon} p_k + \frac{e^{k\varepsilon}-1}{e^\varepsilon-1}\delta \le e^{k\varepsilon}(p_k + k\delta), \qquad p_k \ge e^{-k\varepsilon} p_0 - k\delta.$$
- **Removed convexity appeal:** Instead of bounding $\frac{1 - e^{-k\varepsilon}}{e^\varepsilon - 1}$ via convexity of $e^x$, directly bounded the geometric sum $\sum_{j=1}^k e^{-j\varepsilon} \le k$ (each term $< 1$) and $\sum_{j=0}^{k-1} e^{j\varepsilon} \le k e^{k\varepsilon}$.

### 2. Theorem 1 (Multi-Pass User-Level Streaming DP Lower Bound)
- **Sharper repetition constant ($9 \to 4$):** Reduced parallel amplification from $9$ repetitions (threshold $\ge 4$) to **$4$ repetitions (threshold $\ge 2$)**, yielding exact NO-error $\Pr[\mathrm{Bin}(4, 0.10) \ge 2] = 0.0523 < 1/4$ and YES-error $\Pr[\mathrm{Bin}(4, 0.619) \le 1] < 0.158 < 1/4$, more than halving the leading constant in the communication reduction ($4 R L' S + L'\lceil\log_2(T+1)\rceil$).
- **Fixed large-$\varepsilon$ regime ($\varepsilon > \frac{\ln 2}{2}$):** Replaced the loose $\delta \le 1/10$ condition (which failed when $e^{-\varepsilon} \le 1/10$, i.e., $\varepsilon \gtrsim 2.3$) with $\beta, \delta \le \frac{1}{4(1+e^\varepsilon)}$, rigorously guaranteeing a positive distinguishing gap $p_{\mathrm{YES}} - p_{\mathrm{NO}} > e^{-\varepsilon}/2$ for every constant $\varepsilon > \frac{\ln 2}{2}$ with $O(e^{2\varepsilon}) = O_\varepsilon(1)$ repetitions.
- **Streamlined parameter bounds:** Observed that $\varepsilon \le \frac{\ln 2}{2}$ and $\Delta \ge \frac{1}{2\varepsilon}$ automatically imply $(\ln 2)\Delta \ge 1$ and $g \le (\ln 2)\Delta$, giving $L' = \lceil (2\Delta+1)/g \rceil \ge 3$ (Binary Sum) and $L' = \lceil (4\Delta+2)/g \rceil \ge 6$ (Binary Median) without needing $\max(2, \cdot)$ wrappers, and tightening $L' < 3.4\Delta/g$ (Sum) and $L' < 6.1\Delta/g$ (Median).
- **Clarified multi-pass offset reuse:** Explicitly stated that for $F_0$ and $F_p$ ($0 < p < 1$), each player $P_j$ learns its global starting offset $t_j = g\sum_{a<j}|A_a|$ on pass $1$ and remembers it for passes $2,\dots,R$ with zero additional communication.

### 3. Theorem 2 (1-Pass Pure $(\varepsilon,0)$-DP Bucket-Capping Upper Bound)
- **Removed unnecessary/mismatched $B \ge T$ fallback:** Under the theorem's own hypothesis $\Delta \ge \frac{32\ln(2/\beta)\ln(16T/\beta)}{\varepsilon}$, we always have $L = \ln(16T/\beta) > 3.465$ and hence $C \ge \lfloor 32 L \rfloor \ge 110 \ge 3$, which guarantees $B = \lceil 3T/C \rceil \le T$ automatically for all $T \ge 1$. Removed the unused "$B \ge T$ store all user IDs in $O(T\log N)$ space" parenthetical.
- **Closed the large-$\varepsilon\Delta$ ($C_0 > T$) edge case:** Explicitly handled $C_0 = \lfloor \frac{\varepsilon\Delta}{\ln(2/\beta)} \rfloor > T$ via a single capped counter ($c_1 \in \{0,\dots,T\}$, $\lceil\log_2(T+1)\rceil$ bits, adding $\mathrm{Lap}(T/\varepsilon)$), ensuring that whenever hashing is used we have $C \le T$ and hence $3 \le B \le \frac{4T}{C}$, making $B\lceil\log_2(C+1)\rceil = O(\frac{T\log(1/\beta)}{\varepsilon\Delta}\log(\varepsilon\Delta))$ unconditionally true for all $\Delta$.
- **Preserved complete two-array Binary Median proof** with exact $(\varepsilon,0)$-DP via basic composition on arbitrary streams and $\Delta$-rank-error utility on $1$-per-user streams.

### 4. Theorem 3 (Heavy-User Reduction Template Barrier)
- **Explicit Carter–Wegman universe reduction:** Specified $h_0(u) = ((au+b)\bmod P_0)\bmod M_0$ ($a \in \mathbb{F}_{P_0}^*$, $b \in \mathbb{F}_{P_0}$), citing Carter–Wegman (1979) for the exact collision bound $\Pr[h_0(u)=h_0(v)] \le \frac{\lceil P_0/M_0\rceil - 1}{P_0 - 1} \le \frac{1}{M_0}$ without any $+1/P_0$ error term.
- **Exact finite-field pairwise-independent subsampling:** Replaced abstract retention probability $p = 500/g$ with an explicit finite-field threshold $m_{\mathrm{sub}} = \lceil 600 Q/g \rceil$ over prime $\mathbb{F}_Q$ ($Q > M_0$), giving exact retention probability $p' = m_{\mathrm{sub}}/Q \in [\frac{600}{g}, \frac{601}{g}]$ and strict Chebyshev bounds $< 1/500$ on both $\Pr[S_{\mathrm{heavy}}=0]$ and $\Pr[S_{\mathrm{heavy}}>1200]$.
- **Sharper CountSketch row count & explicit pairwise-independence justification:** Halved the Hoeffding row constant from $36\ln(500 M_0)$ to $R_{\mathrm{CS}} = \lceil 18\ln(500 M_0) \rceil$ (since $\exp(-2 R_{\mathrm{CS}}(1/2-1/3)^2) = \exp(-R_{\mathrm{CS}}/18)$), explicitly noted why pairwise-independent sign hashes suffice ($s_r(u)^2 = 1$ cancels in cross-terms), and noted $O(\log T)$ post-processing scan over $u \in [M_0]$.
- **Clarified $g \le O(1/\varepsilon)$ monotonicity:** Noted explicitly that $g(L')^2 = (gL')^2/g = \Omega(\varepsilon\Delta^2)$ for all $g \le O(1/\varepsilon)$ with $gL' = \Theta(\Delta)$, so smaller $g$ only decreases non-private space.

### 5. Theorem 4 & Proposition 4.2 (1-Intrusion Pan-Privacy Lower Bounds)
- **Eliminated the $\varepsilon \ge 1/d$ restriction for $0 < p \le 1/2$ (genuine tightening):** Previously, Part 2 fixed $m = 1, b = \min(\lfloor d/4\rfloor, \lfloor \frac{\ln 2}{2\varepsilon}\rfloor)$, requiring $\varepsilon \ge 1/d$ when $p \le 1/2$. By instead setting $b = \lfloor d/4\rfloor$ and $m = \lfloor K_0/b\rfloor \ge 1$ whenever $K_0 = \lfloor \frac{\ln 2}{2\varepsilon}\rfloor > \lfloor d/4\rfloor$ (using $b\lfloor K_0/b\rfloor \ge \max(b, K_0 - b) \ge K_0/2$), we obtain the unified unconditional bound
  $$\Delta_{\mathrm{pan}}(F_p) = \Omega\!\left((2-2^p)\sqrt{d}\cdot \min\!\left\{\frac{1}{\sqrt{\varepsilon}},\; \frac{d^{\frac{1}{2}-p}}{\varepsilon^p}\right\}\right) \qquad \text{for all } 0 \le p \le \tfrac{1}{2},$$
  which recovers $\Omega(\min\{d, \sqrt{d/\varepsilon}\})$ at $p = 0$, gives $\Omega(\sqrt{d/\varepsilon})$ at $p = 1/2$ with **no** $\varepsilon \ge 1/d$ restriction, and strictly improves the $\varepsilon < 1/d$ regime for $0 < p < 1/2$ from $\Omega((2-2^p)d)$ to $\Omega((2-2^p)d^{1-p}/\varepsilon^p)$.
- **Eliminated non-linear $+\Delta_{\ell_p}$ term in Part 4 ($\|f\|_p$, $1 < p < 2$):** Post-processed the norm estimate $\hat{N}$ by clamping $\tilde{N} := \mathrm{clip}(\hat{N}, [0, M_p])$ where $M_p = 2m d^{1/p} \ge \|f\|_p$. Since clamping never increases error and both $\tilde{N}, \|f\|_p \in [0, M_p]$, the Mean Value Theorem on $t \mapsto t^p$ directly gives $|\tilde{N}^p - F_p| \le p M_p^{p-1}\Delta_{\ell_p}$ with zero casework on whether $\Delta_{\ell_p} \le M_p$.
- **Sharper Hoeffding boosting constant:** Tightened $K = \lceil 36\ln(400 m_q)\rceil$ to $K = \lceil 18\ln(200 m_q)\rceil$ (still guaranteeing $\le 0.01$ failure over all $2m_q$ boosted queries).
- **Explicit pan-privacy amplification justification:** Added footnote explaining that $c = 85$ independent parallel copies with median output preserve $1$-intrusion $(c\varepsilon, c\delta)$-pan-privacy via basic composition on the joint tuple $((M_t^{(1)}, Y^{(1)}), \dots, (M_t^{(c)}, Y^{(c)}))$.
- **Tightened Proposition 4.2 (baseline output-DP bound for $\|f\|_p$, $p \ge 2$):** Set $m = \lfloor \frac{2\Delta}{2-2^{1/p}} \rfloor + 1$ under explicit $\varepsilon \in (0, 1/2]$, $\beta \in (0, 1/8]$, $\delta \in [0, \varepsilon/8]$ (with $\log(\varepsilon/\delta) := +\infty$ at $\delta = 0$), proving $m \ge 3$ unconditionally and eliminating the $+1$ rounding edge case at small $\Delta$.

### 6. Theorems 5A & 5B and Section 5.3 (Quantiles, Boyer–Moore, Majority Open Problem)
- **Theorem 5A (cleaner non-adaptive binary search proof):** Formulated the proof explicitly via the two root-to-leaf paths $P_L$ and $P_R$ of the deterministic binary search tree, showing they coincide outside $I = [r^* - \Delta, r^* + \Delta]$ and that upon first entering $I$ a left (resp. right) branch locks the search onto $P_L$ (resp. $P_R$) until an opposite branch traps $[lo, hi] \subseteq I$ permanently.
- **Theorem 5B ($2\times$ sharper pure-DP Exponential Mechanism & complete approx-DP casework):**
  - Tightened the pure $(\varepsilon, 0)$-DP Exponential Mechanism exponent by a factor of $2$, from $\varepsilon v / 4$ to **$\varepsilon v / 2$**, via a direct 3-line proof exploiting $d_{\mathrm{star}}(\mathrm{BM}(\sigma), \mathrm{BM}(\sigma')) \le 2$ (showing $\max_i (q(\sigma,i) - q(\sigma',i)) + \max_j (q(\sigma',j) - q(\sigma,j)) \le 2$ in all cases).
  - Made the approximate $(\varepsilon, \delta)$-DP proof completely explicit across all cases (including $\mathrm{BM}(\sigma) = \mathbf{0}$ outputting $\perp$) and included the 2-line proof of Boyer–Moore's $v \ge 2 f_{i^*} - T$ guarantee.
- **Section 5.3 (self-contained analytical attacks):** Replaced empirical regression numbers from `verify.py` with clean analytical proofs of path-dependence and Attacks A ($\Pr_{\sigma'}[E] = 0$ vs. $\Pr_\sigma[E] = \Omega(1/s)$) and B ($\Pr_{\sigma'}[E] = 0$ vs. $\Pr_\sigma[E] = \Omega(1/(ws))$), both exceeding $\delta$ whenever $w, s = \mathrm{polylog}(1/\delta)/\varepsilon$.

### 7. Publication Formatting & Cleanup
- Stripped all internal scratchpad/verdict/fable/verification-script meta-talk (`Verdict: PROVED`, `verify.py`, `REFEREE_FABLE`, `Audit Summary`).
- Preserved complete, accurate attribution to Balcer–Cheu–Joseph–Mao (SODA 2021), Mir–Muthukrishnan–Nikolov–Wright (PODS 2011), Dwork et al. (ICS 2010), McGregor et al. (FOCS 2010), Epasto–Lyu–Manurangsi (ICML 2026), Dinur–Stemmer–Woodruff–Zhou (EUROCRYPT 2023), Gronemeier (STACS 2009), Jayram (APPROX-RANDOM 2009), Chakrabarti–Regev (STOC 2011 / SICOMP 2012), Bellare–Rompel (FOCS 1994), Carter–Wegman (JCSS 1979), Charikar–Chen–Farach-Colton (ICALP 2002 / TCS 2004), Chan et al. (PETS 2012), Lebeda–Tětek (PODS 2023), Bun et al. (FOCS 2015), Alon et al. (STOC 2019), Amin–Joseph–Mao (COLT 2020), Cheu–Ullman (STOC 2021), and Woodruff–Zhou (ICALP 2021).
- Typeset Table 1 (`tabularx` + `booktabs`), fixed `hyperref` PDF-string math bookmarks via `\texorpdfstring`, aligned `Theorem 5A`/`5B` bold plain-style headers and `Proposition 4.2` numbering, and compacted the bibliography to eliminate orphan pages.
