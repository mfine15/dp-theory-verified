# Revision Notes — Response to Referee Report (`REFEREE_FABLE.md`)

We thank the referee for an unusually thorough, sharp, and constructive review. Every blocking issue, technical slip, citation gap, and verification weakness identified in `REFEREE_FABLE.md` has been addressed in the revised [SOLUTION.md](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-09/SOLUTION.md) and [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-09/verify.py). Below is a point-by-point summary of all changes.

---

## 1. Blocking Issues Resolved

1. **Withdrew False Theorem 5C (Pan-Private Majority) [Fable §1]:**
   - Deleted Theorem 5C and withdrew the claim of refuting the $\Omega(1/\delta)$ / $\mathrm{poly}(d)$ space conjecture.
   - Replaced it with **Section 5.3 (Open Problem: Sublinear-Space 1-Intrusion Pan-Private Majority)**, explicitly documenting the three failures of naive Monotone Count-Min + candidate-set tracking: (i) failure of path-independence ($0.48T$ heavy + $0.52T$ light items), (ii) Attack A state+output leakage without fresh output noise ($\Pr_\sigma[E] \approx 1.23 \times 10^{-2}$ vs. $0$ at $\delta = 10^{-4}$), and (iii) Attack B state-only leakage ($\approx 10\times$ above $\delta$). All three are now encoded as regression tests in `verify.py` (Test 5a–5c).

2. **Withdrew False Separation Claim in Theorem 4, Part 5 [Fable §3.2]:**
   - Removed Part 5 from Theorem 4 and withdrew the claims of "separations for every $p \neq 1$" (for $\|f\|_p$ with $p \ge 2$) and the "$p = 2$ pan-privacy phase transition".
   - Moved the repaired inequality to **Proposition 4.2**, comparing equal-length streams $i^{2m}$ and $j^m i^m$ (fixing the prefix-length mismatch), and explicitly stating that it is an **output-DP** lower bound holding already for standard $(\varepsilon, \delta)$-DP (matched at equal $\beta$ by the Laplace mechanism, hence no separation).
   - Removed the incorrect pure pan-private Count-Min claim (which lacked fresh output noise) and explicitly noted that fresh output noise (Dwork et al., ICS 2010) is required under Definition 1.2. Stated the pan-private status of $\|f\|_p$ ($p \ge 2$) as open.

3. **Added Twin-Block Padding Fix to Theorem 4, Parts 1–4 [Fable §3.1]:**
   - Partitioned $2 b d' \le d$ items into $d' = \lfloor d / (2b) \rfloor$ active blocks $B_j$ and disjoint twin blocks $B'_j$. The prefix $\sigma_1(\tilde{x})$ emits $B_j^m$ when $\tilde{x}_j = 1$ and $(B'_j)^m$ when $\tilde{x}_j = 0$, giving **fixed deterministic length $t_0 = b m d'$** and exact $(bm)$-substitution adjacency at fixed positions for fixed intrusion step $t_0$ under Definition 1.2.
   - Derived the Twin-Block Exact Bilinear $F_p$ Identity $F_p(\sigma_1(\tilde{x})\circ\sigma_2(\tilde{y})) = b m^p d' + b m^p \|\tilde{y}\|_1 + (2^p - 2) b m^p \langle \tilde{x}, \tilde{y} \rangle$, which leaves symmetrized differencing, max frequency $\le 2m$, and all Parts 1–4 bounds intact.

4. **Prior Work Attribution & Novelty Positioning [Fable §6]:**
   - Explicitly credited **Balcer–Cheu–Joseph–Mao (SODA 2021, arXiv:2004.09481, Lemmas 3.8–3.9)** for first proving $\Omega(\sqrt{d/\varepsilon})$ for $(\varepsilon, \delta)$ event-level 1-intrusion pan-private $F_0$ via $1/\varepsilon$-copy splitting (noting Theorem 4 Part 1 recovers this under a milder $\delta \le \varepsilon/20$ condition within our unified framework).
   - Properly credited **Mir–Muthukrishnan–Nikolov–Wright (PODS 2011, Thms 9–10, Cors 1–2)** for the 1-intrusion suffix-simulation + $\pm 1$-matrix differencing method, and added citations to **McGregor et al. (FOCS 2010)**, **Dwork et al. (ICS 2010)**, **Amin–Joseph–Mao (COLT 2020)**, **Cheu–Ullman (STOC 2021)**, **Chakrabarti–Regev (STOC 2011 / SICOMP 2012)**, **Woodruff–Zhou (ICALP 2021)**, **Chan–Li–Shi–Xu (2012)**, and **Lebeda–Tětek (2023)**.
   - Added an explicit comparison explaining that **Theorem 1** (one-shot, multi-pass, purely additive error, explicit $\varepsilon$) and **Epasto–Lyu–Manurangsi (ICML 2026)** (single-pass, continual-release, turnstile, tolerating $(1\pm 0.1)$ multiplicative slack at fixed $\varepsilon = 0.5, \delta = 1/T^2$) are **incomparable**.

5. **Removed Unsupported Tightness / Completeness / Sharpness Claims [Fable §3.3]:**
   - Replaced "complete characterization", "sharp phase transition at $p = 1/2$", and "tight" with accurate lower-bound statements: noted that $p = 1/2$ is a parameter-optimization crossover within our $(b, m)$ lower-bound family (matching upper bounds open), and removed the unsupported "tight vs. PMW" claim for $F_0$ (citing Dwork et al.'s $O(\sqrt{d}/\varepsilon)$ pan-private streaming upper bound and its $\sqrt{1/\varepsilon}$ gap).

---

## 2. Theorem-by-Theorem Technical Fixes

- **Theorem 1 [Fable §2]:**
  - Fixed 9-fold repetition error from `< 0.07` to `≤ 0.081 < 1/4` (exact YES-error $0.0806$, NO-error $0.0083$ at threshold $3.5$).
  - Tightened Binary Median reduction: restricted $\Delta \in [\frac{1}{2\varepsilon}, \frac{T}{20}]$ across Theorem 1, used integer padding $k_1 = \lfloor 2\Delta \rfloor + 1$ dummy ones and $n_0 = gW$ dummy zeros (eliminating both non-integer $2\Delta$ issues and the $W = 0$ edge case), and proved $M > T/(8g)$ and stream length $\le T$ explicitly.
  - Separated the unbounded-space $\Omega(1/\varepsilon)$ bound from Theorem 1's conclusion (since $\Delta \ge \frac{1}{2\varepsilon}$ is a hypothesis).
  - Corrected venues to **Gronemeier (STACS 2009)** and **Jayram (APPROX-RANDOM 2009)**.
  - Disclosed clearly in the Executive Summary, Theorem 1 Remark, and §6 table that Theorem 1 is **privacy-driven only for Binary Sum, 1-item Heavy Hitters, $\|f\|_p$ ($p \ge 1, |\mathcal{X}|=1$), and Binary Median** (for $F_0$ and $0 < p < 1$, non-private multi-pass Gap-Hamming bounds by Chakrabarti–Regev already dominate), and holds for **purely additive** error only.

- **Theorem 2 [Fable §4]:**
  - Added the complete proof for **Binary Median** via two independent $(\varepsilon/2, 0)$-DP Bucket-Capping arrays (for $0$s and $1$s), proving exact pure $(\varepsilon, 0)$-DP by basic composition on arbitrary streams and $\Delta$-rank-error utility on 1-per-user streams.
  - Made near-uniformity of $(f(u) \bmod P) \bmod B$ rigorous by taking prime $P > \max(N, 6 T^2)$ and $B = \lceil 3T/C \rceil$ (so $\mu < C/3 + 1/(6T) \le C/2$ strictly; also noted exact uniformity via $\mathbb{F}_{2^m}$ for power-of-two $B$).
  - Qualified "strictly dominating user-subsampling" to the regime $\Delta \ll \varepsilon T$ (up to logarithmic factors).

- **Theorem 3 [Fable §4]:**
  - Fixed pairwise-independent subsampling to rate $p = \min(1, 500/g)$ with explicit Chebyshev tail bounds ($\le 1/500$ each) instead of $e^{-10}$.
  - Added universe reduction $h_0 : [N] \to [250 T^2]$ ($O(\log N)$ bits), a constant floor $B \ge 80000$ to absorb multi-heavy-user variance, and the explicit $+\log^2 T + \log N$ space floor.
  - Scoped the Consequence explicitly to the **1-per-user vs. $g$-heavy-user reduction template** (and its dyadic-multiplicity extension).

- **Theorem 5A & 5B [Fable §4]:**
  - **Theorem 5A:** Fixed the per-query failure probability to $2\beta\lceil\log_2(n+1)\rceil = O(\beta\log n)$ (and simultaneous all-thresholds condition to $\beta \le \frac{\alpha}{2 U \lceil \log_2(n+1) \rceil}$), via an explicit non-adaptive proof that all reachable outside-zone queries lie on the two root-to-leaf paths toward $r^* - \Delta$ and $r^* + \Delta$ ($|Q(r^*)| \le 2\lceil\log_2(n+1)\rceil$). Handled $q = U$ explicitly and noted that inherited $\log U$ / $\log^* U$ bounds give no pan-privacy separation.
  - **Theorem 5B:** Fixed the Executive Summary misstatement for pure-DP Majority ($O(\log d/\varepsilon)$ vs. approx-DP $O(\log(1/\delta)/\varepsilon)$) and cited Chan et al. (2012) and Lebeda–Tětek (2023), noting Boyer–Moore is the $k=1$ case of Misra–Gries.

- **§6 Table [Fable §4]:**
  - Removed the false $R$-pass $\Omega(d^{1-2/p}/\alpha^2)$ entry for $F_p$ ($p > 2$), citing **Woodruff–Zhou (ICALP 2021)**'s two-pass $\widetilde{O}(d^{1-2/p}/\alpha^{4/p})$ algorithm, and updated every row to match all revisions above.

---

## 3. Upgrades to `verify.py` [Fable §5]

- Updated the file header docstring (removing the outdated CountSketch description).
- **Test 2:** Now tests the **exact Theorem 2 parameter formulas** ($C, B, k$ with $8k \le C$ and $P = 2^{61}-1 \gg 6 T^2$) for **both Binary Sum and Binary Median** ($0/25$ overflows, $25/25$ valid outputs), while clearly labeling the separate empirical scaling table.
- **Test 3:** Added exact 9-fold binomial tail assertions ($0.0806 < 0.081$), a 72-config parameter grid check for both Sum and Median, and genuine value-stream computations of $F_0$, $F_p$ ($0 < p < 1$), $\|f\|_p$ ($p \ge 1$), Heavy Hitters, and Binary Median (including $W = 0$ and non-integer $\Delta = 50.5$).
- **Test 4:** Verifies twin-block fixed prefix length $t_0 = b m d'$ and substitution distance $b m$; verifies the Twin-Block Bilinear $F_p$ Identity and Symmetrized Differencing to $< 10^{-9}$; exhaustively checks Lemma 4.1 at exact $m_q = 400 d'$ ($d' = 6$, all $728$ nonzero $u$); runs the exact robust decoder at $d' = 8$ with exact $m_q = 400 d' = 3200$; removed the circular $p = 1/2$ check.
- **Test 5:** Replaced the old utility-only Test 5 with regression tests reproducing Fable §1.1 (path-independence failure in $10/10$ runs), §1.2 (Attack A exact violations $122.8\times$ to $7.13 \times 10^6 \times$ above $\delta$), and §1.3 (Attack B state-only leakage $> 10\delta$), plus an exhaustive DFS check of Theorem 5A's $|Q(r^*)| \le 2\lceil\log_2(n+1)\rceil$ bound.
