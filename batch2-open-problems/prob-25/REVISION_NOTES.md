# Revision Notes — Open Problem #25 (Round 2)

We thank the referee for the thorough, constructive audit in `REFEREE_FABLE.md`. Every P0, P1, and P2 finding has been addressed in full in `SOLUTION.md` and `verify.py`. The submission has been reframed honestly to lead with the three genuinely new contributions — **(1) unequal-sample central-DP closeness testing (Theorem 2)**, **(2) central-DP independence testing on $[k_1]\times[k_2]$ (Theorem 3)**, and **(3) the approximate $(\varepsilon,\delta)$-pan-private $k^{2/3}$ lower bound (with $\delta \le c/n$), matching pure $\varepsilon$-pan-private closeness upper bound, and $\gamma$-robust ($\gamma < 1/2$) shuffle-DP lower bound (Theorems 4–5)** — while presenting **Theorem 1** explicitly as a streamlined warm-up recovering Zhang (2021, Theorem 7).

---

## Point-by-Point Response to P0 Findings

### P0-1: Theorem 1 is already published (Zhang 2021, Theorem 7)
- **Changes in `SOLUTION.md`:**
  - Retitled and reframed the executive summary (§1), results table, literature survey (§2, items 1, 3, 11, 12), and Section 4 so that **Theorem 1** is explicitly credited to **Zhang (2021 Ph.D. thesis, `arXiv:2108.05000`, Theorem 7, §3.4)** (also noting that Canonne–Sun ITCS 2024 Table 2 and Aliakbarpour et al. COLT 2025 Lemma 19 credit Zhang with closing equal-sample central-DP closeness testing).
  - Removed all false claims that DGKPP21's statistic had not been exploited for central DP or that equal-sample closeness was newly closed here.
  - Clearly delimited what Section 4 adds as a self-contained warm-up: an explicit fixed-$n$ McDiarmid analysis (no Poissonization), exact replacement global sensitivity $\Delta S_1 = 4$ (correcting Zhang Lemma 15, which states sensitivity $\le 2$ under replacement adjacency; this affects only constant factors), an explicit $\beta$-dependent high-probability upper bound, and a self-contained $(\varepsilon,\delta)$-DP lower bound via Lemma E.

### P0-2: Algorithm 4 was not pan-private (missing end-of-stream noise)
- **Changes in `SOLUTION.md` (§8, Algorithm 4 & Proof of Theorem 5):**
  - Added **fresh, independent $\mathrm{Lap}(2/\varepsilon)$ noise** to every bucket of every histogram at the end of the stream ($t = n$) before computing $W_{\mathrm{pan}}$ and the final binary output $Y$, alongside the initial $\mathrm{Lap}(2/\varepsilon)$ noise at $t = 0$ and data-independent sub-stream assignment and truncated Poissonization.
  - Replaced the flawed post-processing argument with an exact **joint density factorization proof** for $(S_\tau, Y)$ at every intrusion time $\tau \in \{0, \dots, n\}$: any single change at $t^* \le \tau$ is covered by the initial noise $Z^{\mathrm{init}}$ (the end-of-stream factor cancels identically), and any single change at $t^* > \tau$ is covered by the independent end-of-stream noise $Z^{\mathrm{end}}$ (the initial-state factor cancels identically), establishing exact pure $\varepsilon$-DP of $(S_\tau, Y)$.
  - Re-derived all denominator moment bounds for the doubled noise variance $\sigma^2 = 32/\varepsilon^2$ with **$C_0 = 256$**, proving $\mathbb{E}[(v_b/D_b)^2 \mid h] \le 5.1$ and $\mathbb{E}[\frac{2\Delta_b^2 v_b}{D_b^2}\mathbf{1}_{G_b^c} \mid h] < 0.002$.
- **Verification in `verify.py` (Suite 9a):**
  - Reproduced the referee's exact $\tau = n - 1$ intrusion attack, confirming one-sided noise leaks $\Pr \approx 0.102$ vs. $0$, and verified that repaired two-sided Algorithm 4 satisfies both the empirical conditional output ratio bound ($\le e^\varepsilon$) and the exact joint density ratio bound ($= e^\varepsilon$).

### P0-3: Test A in Algorithms 2 and 3 had Type-I error $\to 1/2$
- **Changes in `SOLUTION.md` (§5 Algorithm 2 & §6 Algorithm 3):**
  - Replaced Test A's threshold in both algorithms by
    $$\tau_A := \frac{1}{45}\min\!\left(n\alpha,\; \frac{n^{3/2}\alpha^2}{\sqrt{k}}\right) \qquad (\text{with } k_1 k_2 \text{ in place of } k \text{ in Algorithm 3}).$$
  - Proved explicitly under $H_0$ in both Theorems 2 and 3 that McDiarmid + Laplace tail bounds require only $n \ge C'(\frac{\sqrt{k}}{\alpha^2} + \frac{k^{1/3}}{\alpha^{4/3}\varepsilon^{2/3}} + \frac{1}{\alpha\varepsilon})$ (resp. with $k_1 k_2$), never $k^{2/3}/\alpha^{4/3}$, keeping Test A's Type-I error $\le 0.10$.
  - Verified exact constants under $H_1$ in both cases assigned to Test A: the "big" bin case (where rate ratio $r \ge 1$ preserves $I_{\mathrm{big}}^{\mathrm{B}} \subseteq I_{\mathrm{big}}^{\mathrm{A}}$ and gives $\mathbb{E}[S_1] \ge \frac{9}{80} n\alpha \ge 2\tau_A$) and the dense case ($m_2 \ge k$ / $n \ge k_1 k_2$, where $\frac{9}{80}\frac{1}{1+\sqrt{2}} > \frac{2}{45}$, ensuring $\mathbb{E}[S_1] \ge 2\tau_A$).
- **Verification in `verify.py` (Suites 7a & 8a):**
  - Directly ran the referee's exact heavy-bin null tests at $k = 10^{12}, 10^{18}$ (Theorem 2) and $k_1 = k_2 = 10^7, 10^9$ (Theorem 3), confirming Type-I error drops from $0.406\text{–}0.484$ under the old threshold to $0.000\text{–}0.010$ under repaired $\tau_A$.

### P0-4: Majority voting in Algorithm 4 could not amplify (including $k = 2$)
- **Changes in `SOLUTION.md` (§8, Algorithm 4 & Proof of Theorem 5):**
  - **Skip hashing when $B = k$** (including $k = 2$): set $h = \mathrm{id}$, $r = 1$, $\tau_{\mathrm{pan}} = 8\sqrt{B}$, eliminating hash collisions when no compression is needed.
  - **Calibrated threshold vote when $2 \le B < k$:** parameterized explicitly by the $\ell_1$-hashing / domain-compression lemma's universal constant $c_h \in (0, 1/2]$ (citing Canonne–Sun ITCS 2024 Lemma 2.11 / ACHST20 for general $P, Q$, and noting AJM20 Lemma 4 / restated as Lemma 10 gives $c_h \ge 1/954$ for distance from uniform): set $c_{\mathrm{pan}} = \sqrt{80/c_h}$, $\tau_{\mathrm{pan}} = c_{\mathrm{pan}}\sqrt{B}$, $r = \lceil 24/c_h \rceil$, and output `REJECT` iff $K_{\mathrm{rej}} \ge \frac{c_h}{4} r$.
  - Proved $p_0 \le c_h/8$ under $H_0$ and (by conditioning on $h \in \mathcal{G}_{\mathrm{hash}}$ and applying Markov bounds $\mathcal{G}_1(h), \mathcal{G}_2(h)$ with failure probability $1/16$ each) $p_1 \ge c_h/2$ under $H_1$, so Chebyshev amplifies both errors to $\le 1/3$.
- **Verification in `verify.py` (Suites 9b–9e):**
  - Verified literal Algorithm 4 on $k = 2$ ($B = k = 2$, $h = \mathrm{id}$, Type-I $= 0.000$, Power $= 1.000$), on the referee's 2-sparse $k = 1000, \varepsilon = 0.001, B = 2$ counterexample (calibrated vote amplifies Power to $1.000$, Type-I $= 0.000$), on $k = 64, \alpha = 0.2, \varepsilon = 0.5$ with literal $B = 54$ (Type-I $= 0.000$, Power $= 1.000$), and analytically at AJM20's worst-case $c_h = 1/954$ ($r = 22896$, Type-I $= 0.0839$, Type-II $= 0.0203$).

### P0-5: Robust-shuffle lower bound citation, $\gamma$ range, and $\alpha$-dilution
- **Changes in `SOLUTION.md` (§1, §2 item 8–9, §3.1, §7 Theorem 4(2) & Proof, §8 Theorem 5(2)):**
  - Corrected the citation from BCJM Theorem 3.2 (modular sum) to **Balcer–Cheu–Joseph–Mao (SODA 2021, Lemma 4.9)** and **Cheu–Ullman (STOC 2021, Theorem 2.6)**.
  - Restricted the robust-shuffle lower bound honestly to fixed **$\gamma \in (0, 1/2)$** (in particular $\gamma \le 1/3$), explicitly noting why the reduction cannot apply to $\gamma > 1/2$ and leaves non-robust shuffle DP ($\gamma = 1$) open.
  - Provided a self-contained proof tracking the distance dilution ($\alpha \le \frac{1-2\gamma}{40}$, $\theta = \frac{1-2\gamma}{2}$, $\alpha' = \frac{2\alpha}{1-2\gamma} \le \frac{1}{20} < \frac{1}{4}$, advantage $\ge 1/4 > 1/6$, automatic $n \ge \frac{1}{40\alpha^2} \ge \frac{16}{(1-2\gamma)^2}\ln(12)$ for Hoeffding concentration) and explicitly ensured Theorem 4(1)'s pan-private lower bound holds for distinguishing advantage $\ge 1/6$.

---

## Point-by-Point Response to P1 Findings

- **P1-1 (Credit Cheu–Ullman STOC 2021, Theorem 3.1):** Explicitly credited **Cheu–Ullman (`arXiv:2009.08000`, Theorem 3.1)** in §1, §2 (item 9), and §7 (Theorem 4) for proving $n = \Omega(\sqrt{k}/(\alpha\varepsilon))$ for pure $\varepsilon$-pan-privacy (closing AJM20's pure-DP gap) and for $\delta \lesssim \varepsilon^2\alpha^2/k^2$ (up to logs). Claimed only the widened **$\delta \le c/n$** regime for this term, while highlighting the approximate $(\varepsilon,\delta)$-pan-private $k^{2/3}$ term as the genuinely new lower bound.
- **P1-2 (Theorem 2 $H_1$ variance step & single $c_0$):** Fixed the reversed inequality for $a > r_i$ by splitting $\{A_i \le r_i\}$ (contributing $\le \frac{3}{c_0} f_i(r_i)^2$ using Lemma D's deterministic middle bound $\frac{12}{v+\gamma\Lambda}$) and $\{A_i > r_i\}$ (contributing $\le \frac{1}{16c_0} f_i(r_i)^2$ via $\frac{x}{(1+x)^2} \le \frac{1}{4}$), giving $\mathrm{Var}(f_i(A_i)) \le \frac{4}{c_0} f_i(r_i)^2 \le \frac{32}{c_0}(\mathbb{E}[Z_i])^2$. Fixed a single constant **$c_0 = 2048$** throughout Algorithm 2, its proof ($\frac{32}{2048} = \frac{1}{64}$, Chebyshev $\le 4/64 + o(1) < 0.10$), and `verify.py`. Also made $\tau_B = \frac{1}{324}\frac{m_2^2\alpha^2}{k}$ fully explicit.
- **P1-3 (Theorem 3 $H_1$ variance recursion & single $c_0$):** Retained the exact cross term $\eta_{1,i}\eta_{2,j} T_{i,j}$ in $\Delta_{i,j}^+ H_{\mathrm{prod}}$ and closed the Poisson Poincaré recursion across all three levels $(V_H, V_K, V_T)$ where $V_T = \sum_{i,j}\mathrm{Var}(T_{i,j})$, using Lemma D on both $H_i, K_j$ and $T_{i,j}$ together with $\sum_{i,j}(\mathbb{E}[T_{i,j}])^2 \le \mu^2$ (Lemma B). Fixed a single constant **$c_0 = 8192$** throughout Algorithm 3, its proof ($\mathrm{Var}(H_{\mathrm{prod}}) \le 5 S_{\mathrm{base}} + \frac{1}{50}\mu^2$), and `verify.py`, with explicit $\tau_B = \frac{1}{408}\frac{n^2\alpha^2}{k_1 k_2}$.
- **P1-4 (Lemma D restriction & drafting residue):** Restricted Lemma D to **$\gamma \in (0, 1]$** (stating both $(\gamma\Lambda)\mathbb{E}[(v+\gamma A)^{-3}] \le \frac{12}{v+\gamma\Lambda} \le 12\mathbb{E}[(v+\gamma A)^{-1}]$), deleted the `"Wait — check γ > 1..."` residue, and verified both the $\gamma \in (0, 1]$ bound and the $\gamma = 100$ counterexample in `verify.py` (Suite 3).
- **P1-5 (`verify.py` overhaul):** Completely overhauled `verify.py` into 10 suites running **literal** Algorithms 1–4 (no oracle thresholds; exact stated noise scales `Lap(4/eps)`, `Lap(8/eps)`, `Lap(10/eps)`, `Lap(12/eps)`, two-sided `Lap(2/eps)`; literal $c_0 = 2048$, $c_0 = 8192$, $C_0 = 256$; literal $B$ formula; combined Test A + Test B rule; heavy-bin nulls; joint pan-privacy intruder check; $k=2$ & 2-sparse calibrated vote; Lemma D; Lemma E; Theorem 3 $\alpha$-farness; Theorem 4 Key Lemma; and removed the stale comment on `H_uneq` sensitivity).
- **P1-6 (Shuffle protocol specification & CS24 Cor. 1.4 credit):** Fully specified the $\gamma$-robust multi-message shuffle closeness protocol in §8 (private-coin sub-stream assignment + **every user adds $\mathrm{Poi}(\mu/(\gamma n))$ dummy messages to all $6rB$ histogram cells**, guaranteeing $\mathrm{Poi}(\mu')$ with $\mu' \ge \mu$ per cell under any $(1-\gamma)n$ dropouts) and explicitly credited **Canonne–Sun (ITCS 2024, Corollary 1.4)** for already achieving the same three-term rate (up to $\mathrm{polylog}(1/\delta)$) in public-coin shuffle DP at $\varepsilon_1 = \varepsilon_2$.
- **P1-7 ($\beta$-dependence):** Dropped the claim of "optimal" $\beta$-dependence in Theorem 1, referring accurately to a "high-probability $\beta$-dependent upper bound" and noting in Residual Open Directions that matching $\beta$-dependent private lower bounds remain open.

---

## Point-by-Point Response to P2 Findings

1. **P2-1 (Constant slip in Theorem 2):** Fixed the exhaustive partition of $\sum_i \Delta_i \ge m_2\alpha$ to $\sum_{I_{\mathrm{big}}}\Delta_i \ge \frac{1}{2}m_2\alpha$ or $\sum_{I_{\mathrm{small}}}\Delta_i \ge \frac{1}{2}m_2\alpha$, and verified all downstream constants ($r = 2n/m_2 \implies \sum_{I_{\mathrm{big}}}\Delta_i^{\mathrm{A}} \ge n\alpha$, and $\tau_B = \frac{1}{324}\frac{m_2^2\alpha^2}{k}$).
2. **P2-2 ($\alpha$ ranges):** Standardized $\alpha \in (0, 1/4]$ across Theorems 1–5; extended Lemma E to prove $W_1 \le 2\beta^2(s-1)\sqrt{s}$ for $\beta \in (0, 1/4]$ and $W_1 \le 16\beta^2(s-1)\sqrt{s}$ for $\beta \in (0, 1/2]$ (via a 2-line symmetry bound for $\beta \in (1/4, 1/2]$), covering odd $k \ge 3$ ($\alpha_{\mathrm{eff}} = \frac{k}{2\lfloor k/2\rfloor}\alpha \le \frac{3}{8} < \frac{1}{2}$) and Theorem 3's bias $2\alpha \le \frac{1}{2}$.
3. **P2-3 (Theorem 3 hard instance $\alpha$-farness):** Replaced the loose factor-$3$ triangle inequality with the exact $\pm 1$ block test-function proof: $\mathrm{TV}(P_Z, Q_1\times Q_2) \ge \frac{1}{2}(4\alpha - \|u\|_1\|v\|_1)$ with $\|u\|_1, \|v\|_1 \le 2\,\mathrm{TV}(P_Z, Q_1\times Q_2)$, proving $\inf_{Q_1,Q_2}\mathrm{TV}(P_Z, Q_1\times Q_2) \ge \alpha$ for all $\alpha \in (0, 1/4]$. Also verified numerically in `verify.py` (Suite 4c).
4. **P2-4 (Truncation coupling & small $m_1$ edge case):** Replaced "condition on $\mathcal{E}$ so bins are independent Poissons" with explicit **coupling to the untruncated Poisson process** in Theorems 2, 3, and 5 (additive error $\le \Pr[\mathcal{E}^c]$). In Algorithm 2, skipped Test B whenever $m_2 \ge k$ (since Test A alone handles $m_2 \ge k$), guaranteeing that whenever Test B runs, $m_1 > m_2 \ge 64$ and $\Pr[\mathcal{E}^c] \le 5 e^{-m_2/6} < 0.001$.
5. **P2-5 (AJM20 gap formula):** Corrected the small-$\varepsilon$ AJM20 gap ratio in §2 (item 7) to $\min(\alpha^{1/3}/(k^{1/6}\varepsilon^{1/3}), \sqrt{k})$, reaching $\sqrt{k}$ for $\varepsilon \le \alpha/k^2$.
6. **P2-6 (ASZ18 description):** Corrected §2 (item 2) to state ASZ18's actual closeness bounds: $\Theta(k^{2/3}/\alpha^{4/3} + \sqrt{k}/(\alpha\sqrt{\varepsilon}))$ in the sparse regime and $O(\sqrt{k}/\alpha^2 + 1/(\alpha^2\varepsilon))$ otherwise.
7. **P2-7 (Open problem attribution):** Removed "main open problem of BCJM20"; accurately noted BCJM20's remark on Lemma 4.9 and cited the explicit open questions in **Canonne–Lyu (SOSA 2022)** and **Cheu's survey (`arXiv:2107.11839`)**.
8. **P2-8 (Identity testing quantifier):** Clarified "worst-case identity testing over known $Q$ on $[k]$" (upper bound holds for every known $Q$; matching lower bound is worst-case at $Q = U_k$).
9. **P2-9 (Non-circular $\delta \le c/n$ phrasing):** Restated Theorems 4 and 5 non-circularly ("every tester on $n$ samples with $\delta \le c/n$ must satisfy $n \ge \Omega(\dots)$").
10. **P2-10 (Lemma E binomial mode bound):** Replaced the loose Stirling/Berry–Esseen reference with the standard exact mode bound $\max_t \Pr[\mathrm{Bin}(m, p) = t] \le \frac{1}{\sqrt{2e\, m\, p(1-p)}}$ (verified in `verify.py` Suite 4a to have max ratio $0.9279 \le 1$).
11. **P2-11 (Missing references & erratum notice):** Added **Cheu (`2107.11839`)**, **Cheu–Yan (`2112.10032`)**, **Kim–Schrab (`2310.19043`)**, and **Du–Dwork–Tankala–Zhang (`2604.10819`)**; added the erratum notice on `1905.11947`; added full titles for Chan et al. (2014), Bhattacharya–Valiant (2015), Diakonikolas–Kane (2016), and ADR18 (arXiv vs. ICML title); quoted Canonne–Sun (ITCS 2024, §1.2) on the unequal-sample flattening obstacle.
12. **P2-12 (Tone):** Removed all exclamation marks and "Completely Closed" labels from the theorem table and prose. Also added the monotonicity argument in Theorem 1's lower bound (§4) and generalized Lemma C to $\rho_1, \rho_2 \in [0, 1]$ so $\rho_2 = 0$ in Theorem 2 is literally covered.

---

## Verification Summary

Running `python3 verify.py` synchronously completed with **exit code 0**, passing all 10 suites in ~8 seconds:
- Lemmas A, B, C, D ($\gamma \in (0,1]$ + $\gamma=100$ counterexample), and E ($\beta \le 1/4$ and $\beta \le 1/2$ + binomial mode bound + Theorem 3 $\alpha$-farness): **PASS**
- Replacement sensitivities at literal $c_0$: $\Delta S_1 = 4 \le 4$, $\Delta H_{\mathrm{uneq}}[c_0=2048] = 3.9980 \le 5$, $\Delta H_{\mathrm{prod}}[c_0=8192] = 3.9978 \le 6$: **PASS**
- Literal Algorithm 1 (fixed-$n$, `Lap(4/eps)`, literal $\tau$): Type-I $= 0.000$, Type-II $= 0.000$ across all 3 benchmarks: **PASS**
- Literal Algorithm 2 (Test A + Test B, $c_0=2048$, literal $\tau_A, \tau_B$) + heavy-bin nulls ($k=10^{12}, 10^{18}$: old Type-I $0.406/0.483 \to$ repaired $0.009/0.010$): **PASS**
- Literal Algorithm 3 (Test A + Test B, $c_0=8192$, literal $\tau_A, \tau_B$) + heavy-bin nulls ($k_1=k_2=10^7, 10^9$: old Type-I $0.412/0.484 \to$ repaired $0.000/0.000$): **PASS**
- Literal Algorithm 4: joint pan-privacy intruder check (old 1-sided leak $0.102$ vs. $0$; repaired 2-sided max emp ratio $2.500 \le e^1$, exact density ratio $= e^1$), $k=2$ skip-hashing (Type-I $= 0.000$, Power $= 1.000$), 2-sparse $k=1000, B=2$ calibrated vote (Type-I $= 0.000$, Power $= 1.000$), heavy+light $k=64$, literal $B=54$ (Type-I $= 0.000$, Power $= 1.000$), and AJM20 worst-case $c_h = 1/954$ vote check (Type-I $= 0.0839$, Type-II $= 0.0203$): **PASS**
- Theorem 4 Key Lemma empirical check, $\gamma$-robust shuffle Hoeffding/dilution check, and all algebraic regime identities: **PASS**

---

## Round-2 Polish Summary (Addressing `REFEREE_FABLE_R2.md` N1–N9)

All seven required findings (N1–N7) and both optional items (N8–N9) from `REFEREE_FABLE_R2.md` have been resolved cleanly:

- **N1 (Algorithm 4 vote arithmetic — `SOLUTION.md` L466, L484, L500; `verify.py` L1129–L1141):**
  Tightened the per-repetition Poisson coupling error from $\frac{c_h}{16}$ to $\Pr[\mathcal{E}_{\mathrm{rep}}^c] \le 6e^{-m/6} \le \frac{c_h}{32}$ (for $m \ge 6\ln(192/c_h)$), replacing the false $\frac{c_h}{15} + \frac{c_h}{16} < \frac{c_h}{8}$ line with exact arithmetic $p_0 \le (\frac{5.1}{80} + \frac{1}{32})c_h = 0.095\,c_h < \frac{c_h}{8}$ (and updating $p_1 \ge 0.69 c_h - \frac{c_h}{32} > \frac{c_h}{2}$). Chebyshev now genuinely yields Type-I $\le 1/3$ (exact tail $0.0289$ at $c_h = 1/954$).
- **N2 (Theorem 3 recursion coefficient — `SOLUTION.md` L340–L341; `verify.py` L1212–L1214):**
  Corrected $\frac{195}{c_0}\mu^2 \to \frac{234}{c_0}\mu^2$ and $\frac{200}{8192}\mu^2 \to \frac{239}{8192}\mu^2$ (final coefficient $154.49/8192 < 155/8192 < 1/50$ unchanged).
- **N3 (Zhang's Lemma 15 characterization — `SOLUTION.md` L36, L151; `REVISION_NOTES.md` L13):**
  Corrected all descriptions to state that Zhang's Lemma 15 asserts sensitivity $\le 2$ under **replacement** adjacency (Hamming distance $\le 1$), while the exact replacement sensitivity is $4$ (affecting only constants).
- **N4 (Robust-shuffle closeness lower bound for $\gamma < 1/2$ — `SOLUTION.md` L430, L454; `verify.py` L1195–L1210):**
  Explicitly stated that $\gamma$-robustness in Theorem 5(2) refers to the $2n$ total users (protecting honest sets of size $\ge \lceil 2\gamma n \rceil$), and replaced the insufficient local-simulation sentence with the direct $2n$-user pan-private reduction using all $n$ $Q$-users plus $d_P = \max(0, 2\lceil 2\gamma n \rceil - n)$ $P$-users as $U_k$ dummies ($\ge \lceil 2\gamma n \rceil$ pre-stream and $\ge \lceil 2\gamma n \rceil$ post-stream), leaving $m = \min(n, 2n - 2\lceil 2\gamma n \rceil) \ge (1 - 2\gamma)n = 2\theta n$ real $P$-stream slots and recovering the full $\gamma \in (0, 1/2)$ range.
- **N5 (`verify.py` seed stability, data-driven Test B, & labels — `verify.py` L541–L707, L740–L951, L970–L1021, L1092–L1141; `SOLUTION.md` L531–L536):**
  - Raised $C$ to $300$ in Suites 7a ($k \in \{10^{18}, 10^{22}\}$) and 8a ($k_1 = k_2 \in \{10^9, 10^{11}\}$), driving repaired Type-I error to literal `0.000` (matching §9) while old $\tau$ fails at `0.45–0.50`.
  - Restricted empirical conditional output ratio checks in Suite 9a (`c_cnt_rep = 40`, 25 mid-stream states) to large-count states ($\min(\text{hits}_a, \text{hits}_b) \ge 100$, asserting $\ge 15$ qualified states).
  - Replaced Suite 7c's Gaussian approximation with exact data-driven evaluation of Algorithm 2's literal Test B decision rule ($H_{\mathrm{uneq}} + \mathrm{Lap}(10/\varepsilon) \ge \tau_B$, $c_0 = 2048$) at $k = 10^{12}$ ($m_2 < k$) on both heavy+light (calling `stat_H_uneq` on the 50 heavy bins + exact bin-type Multinomial sampling on light bins) and uniform nulls (Type-I $= 0.000$, Type-II $= 0.000$).
  - Replaced Suite 8c's mean comparison with two explicit data-driven checks of Algorithm 3's literal Test B decision rule ($H_{\mathrm{prod}} + \mathrm{Lap}(12/\varepsilon) \ge \tau_B$, $c_0 = 8192$): raw-Counter `stat_H_prod` ($16\times 16$ support in $[2\times 10^5]^2$, $n = 0.8 k_1 k_2 < k_1 k_2$) and exact row-type Multinomial sampling in the $I_{\mathrm{small}}$ light-cell regime ($[10^{12}]\times[2]$, $n = 2\times 10^{11} < 2\times 10^{12}$; Type-I $= 0.000$, Type-II $= 0.000$).
  - Relabeled Suites 9c–9d transparently as illustrative $c_h \in \{1/8, 1/4\}$ while checking the proved AJM20 constant $c_h = 1/954$ in Suite 9e.
- **N6 (Shuffle upper bound factor-of-2 & de-Poissonization — `SOLUTION.md` L514–L518):**
  Fixed the dummy count per cell from $\mathrm{Poi}(\mu/\gamma)$ to $\mathrm{Poi}(2\mu/\gamma)$ (so the analyzer subtracts **$4\mu/\gamma$** from $\widehat{X}_b^{(j,0)} + \widehat{Y}_b^{(j,0)}$ and per-bucket variance is $\sigma^2 = 4\mu/\gamma$), and added the constant-probability real-message participation step ($q = 1/100$, $r = \lceil 32/c_h \rceil$) with Le Cam's inequality ($\mathrm{TV}(\mathrm{Bin}(n, q), \mathrm{Poi}(nq)) \le q$) to couple all $6rB$ cell counts to independent Poissons up to total error $2q = 0.02$.
- **N7 ($\varepsilon > 1$ discrete Laplace remark — `SOLUTION.md` L417; `verify.py` L1215–L1218):**
  Corrected the variance of $\mathrm{DLap}(e^{-\varepsilon/2})$ from $\Theta(e^{-\varepsilon})$ to $2e^{-\varepsilon/2}/(1 - e^{-\varepsilon/2})^2 = \Theta(e^{-\varepsilon/2})$ ($\sigma = \Theta(e^{-\varepsilon/4})$), updated the resulting pan-private uniformity-testing exponents to $\frac{k^{2/3}}{\alpha^{4/3} e^{\varepsilon/6}}$ and $\frac{k^{1/2}}{\alpha e^{\varepsilon/4}}$, and noted that extending this to Algorithm 4's closeness tester also requires rescaling its denominator shift $C_0/\varepsilon^2$.
- **N8 (Citation lemma numbers — `SOLUTION.md` L434, L438, L516; `REVISION_NOTES.md` L35):**
  Replaced `BCJM20, Lemma 3.6` with `BCJM20, privacy proof of Theorem 4.2 with Lemma 2.4`; replaced `AJM20, Lemma 5` with `Canonne–Sun (ITCS 2024, Lemma 2.11)` (domain compression of ACHST20 via uniformly random partitions) for general $P, Q$, and `AJM20 (2020, Lemma 4, restated as Lemma 10)` for distance from uniform ($c_h \ge 1/954$).
- **N9 (Practical constants note — `SOLUTION.md` L263):**
  Added a brief **Remark on Practical Constants (Algorithms 2 and 3)** explaining that the conservative analytic thresholds $\tau_B$ and $c_0$ make the leading universal constant $C$ large in practice ($C \sim 10^3\text{–}3\times 10^3$, independent of $k$) without affecting the minimax asymptotic rate.
- **Final Verification:**
  - `python3 verify.py` exits **0** in **6.2 s** (all 10 suites pass).
  - **30/30 shifted seeds** (`seed + 1000*s` for $s = 0, \dots, 29$) pass with **0 failures**.
